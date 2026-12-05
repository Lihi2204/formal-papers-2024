module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos, "On
   inhomogeneous Poissonian pair correlations", arXiv:2404.16542v1,
   https://arxiv.org/abs/2404.16542v1, DOI: https://doi.org/10.1017/s0305004125000301. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Defs
public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Basic
public import Papers.arxiv_2404_16542.ProbabilisticPairCorrelationMeasure
public import Papers.arxiv_2404_16542.ProbabilisticPairCorrelation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import TauCeti.Probability.Cdf

/-!
# Separation of $\gamma_1$-PPC and $\gamma_2$-PPC for Distinct Offsets

Formalizes Theorem 4 (`\label{thm3}`) of Manuel Hauke and Agamemnon Zafeiropoulos
(*On inhomogeneous Poissonian pair correlations*, `arXiv:2404.16542`): for any distinct offsets
$\gamma_1, \gamma_2 \in [0, 1/2]$, there exists a sequence $x : \mathbb{N} \to [0, 1]$ that has
$\gamma_1$-PPC (`Real.HasInhomPoissonianPairCorrelations x γ₁`) but fails to have $\gamma_2$-PPC
(`¬ Real.HasInhomPoissonianPairCorrelations x γ₂`).

## Main declarations

- `interleaveShiftSeq`, `interleaveShiftSeq_def`: interleaved sequence $y_{2n-1} = x_n$ and
  $y_{2n} = \{x_n + \gamma_2\} \in [0, 1]$.
- `interleaveShiftSeq_mem_Icc`: membership $y_n \in [0, 1]$ for $n \ge 1$ whenever
  $x_n \in [0, 1]$ for $n \ge 1$.
- `not_hasInhomPoissonianPairCorrelations_interleaveShiftSeq`: failure of $\gamma_2$-PPC for
  `interleaveShiftSeq x γ₂` via $R_2(y, \gamma_2, s, 2N) \ge 1/2$.
- `hasInhomPoissonianPairCorrelations_interleaveShiftSeq`: preservation of $\gamma_1$-PPC for
  `interleaveShiftSeq x γ₂` when $x$ has $\gamma_1$-PPC, $(\gamma_1 - \gamma_2)$-PPC, and
  $(\gamma_1 + \gamma_2)$-PPC with $\gamma_1, \gamma_2 \in [0, 1/2]$ and $\gamma_1 \neq \gamma_2$.
- `exists_inhomPPC_not_inhomPPC`: main theorem for distinct $\gamma_1, \gamma_2 \in [0, 1/2]$
  (Theorem 4).

## Source correspondence

- `main.tex`, Section 1 (`\label{thm3}`) and Section 4
  (lines 327--351).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2404_16542

/-! ### 1. Interleaved shifted sequence and parity decomposition -/

/-- Interleaved sequence $y : \mathbb{N} \to \mathbb{R}$ defined for $n \ge 1$ by
$y_{2k-1} = x_k$ and $y_{2k} = \{x_k + \gamma_2\} \in [0, 1)$. -/
noncomputable def interleaveShiftSeq (x : ℕ → ℝ) (γ₂ : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 1 then x ((n + 1) / 2) else Int.fract (x (n / 2) + γ₂)

/-- Definitional equality for `interleaveShiftSeq`. -/
theorem interleaveShiftSeq_def (x : ℕ → ℝ) (γ₂ : ℝ) (n : ℕ) :
    interleaveShiftSeq x γ₂ n =
      if n % 2 = 1 then x ((n + 1) / 2) else Int.fract (x (n / 2) + γ₂) :=
  rfl

private lemma interleaveShiftSeq_odd (x : ℕ → ℝ) (γ₂ : ℝ) (k : ℕ) :
    interleaveShiftSeq x γ₂ (2 * k + 1) = x (k + 1) := by
  rw [interleaveShiftSeq_def]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [hmod, hdiv, ↓reduceIte]

private lemma interleaveShiftSeq_even (x : ℕ → ℝ) (γ₂ : ℝ) (k : ℕ) :
    interleaveShiftSeq x γ₂ (2 * k + 2) = Int.fract (x (k + 1) + γ₂) := by
  rw [interleaveShiftSeq_def]
  have hmod : (2 * k + 2) % 2 ≠ 1 := by omega
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  simp only [hmod, hdiv, ↓reduceIte]

/-- If $x_n \in [0, 1]$ for all $n \ge 1$, then `interleaveShiftSeq x γ₂ n ∈ [0, 1]` for all
$n \ge 1$. -/
theorem interleaveShiftSeq_mem_Icc {x : ℕ → ℝ} (hx : ∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1)
    (γ₂ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    interleaveShiftSeq x γ₂ n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [interleaveShiftSeq_def]
  split_ifs with hmod
  · exact hx ((n + 1) / 2) (by omega)
  · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private lemma distInt_fract_sub_eq (u v : ℝ) :
    Real.distInt (Int.fract u - v) = Real.distInt (u - v) := by
  rw [Int.fract, show u - (⌊u⌋ : ℝ) - v = (u - v) - (⌊u⌋ : ℤ) by ring,
    Real.distInt_sub_intCast]

private lemma distInt_sub_fract_eq (u v : ℝ) :
    Real.distInt (u - Int.fract v) = Real.distInt (u - v) := by
  rw [Int.fract, show u - (v - (⌊v⌋ : ℝ)) = (u - v) + (⌊v⌋ : ℤ) by ring,
    Real.distInt_add_intCast]

private lemma distInt_fract_sub_sub_eq (u v w : ℝ) :
    Real.distInt (Int.fract u - v - w) = Real.distInt (u - v - w) := by
  rw [sub_sub, distInt_fract_sub_eq, ← sub_sub]

private lemma distInt_sub_fract_sub_eq (u v w : ℝ) :
    Real.distInt (u - Int.fract v - w) = Real.distInt (u - v - w) := by
  rw [sub_right_comm, distInt_sub_fract_eq, sub_right_comm]

private lemma distInt_fract_sub_fract_sub_eq (u v w : ℝ) :
    Real.distInt (Int.fract u - Int.fract v - w) = Real.distInt (u - v - w) := by
  rw [distInt_fract_sub_sub_eq, distInt_sub_fract_sub_eq]

/-- For every $N \ge 1$, the pair-correlation count $R_2(y, \gamma_2, 1/8, 2N)$ of
$y = \mathrm{interleaveShiftSeq}(x, \gamma_2)$ is at least $1/2$, so $y$ does not have
$\gamma_2$-PPC. -/
theorem not_hasInhomPoissonianPairCorrelations_interleaveShiftSeq (x : ℕ → ℝ) (γ₂ : ℝ) :
    ¬ Real.HasInhomPoissonianPairCorrelations (interleaveShiftSeq x γ₂) γ₂ := by
  intro hppc
  rw [Real.hasInhomPoissonianPairCorrelations_iff] at hppc
  have htend : Filter.Tendsto
      (fun k : ℕ ↦
        Real.inhomPairCorrelationCount (interleaveShiftSeq x γ₂) γ₂ (1 / 8) (2 * (k + 1)))
      Filter.atTop (nhds (2 * (1 / 8 : ℝ))) := by
    refine (hppc (1 / 8) (by norm_num)).comp ?_
    exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hge : ∀ k : ℕ, (1 / 2 : ℝ) ≤
      Real.inhomPairCorrelationCount (interleaveShiftSeq x γ₂) γ₂ (1 / 8) (2 * (k + 1)) := by
    intro k
    set M : ℕ := k + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.inhomPairCorrelationCount_def]
    let S := (Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * M)).filter fun p : ℕ × ℕ ↦
      p.1 ≠ p.2 ∧
      Real.distInt (interleaveShiftSeq x γ₂ p.1 - interleaveShiftSeq x γ₂ p.2 - γ₂) ≤
        (1 / 8 : ℝ) / ((2 * M : ℕ) : ℝ)
    let f : ℕ → ℕ × ℕ := fun j ↦ (2 * j + 2, 2 * j + 1)
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
      have h1 : 2 * j₁ + 2 = 2 * j₂ + 2 := (Prod.mk.inj h).1
      omega
    have hsub : (Finset.range M).map ⟨f, hf_inj⟩ ⊆ S := by
      intro p hp
      rw [Finset.mem_map] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only [Function.Embedding.coeFn_mk, M, f]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
      rw [interleaveShiftSeq_even, interleaveShiftSeq_odd]
      have hdist0 : Real.distInt (Int.fract (x (j + 1) + γ₂) - x (j + 1) - γ₂) = 0 := by
        rw [Int.fract, show x (j + 1) + γ₂ - (⌊x (j + 1) + γ₂⌋ : ℝ) - x (j + 1) - γ₂ =
          ((-⌊x (j + 1) + γ₂⌋ : ℤ) : ℝ) by push_cast; ring, Real.distInt_intCast]
      rw [hdist0]
      positivity
    have hcard : M ≤ S.card := by
      calc M = ((Finset.range M).map ⟨f, hf_inj⟩).card := by rw [Finset.card_map, Finset.card_range]
        _ ≤ S.card := Finset.card_le_card hsub
    have hcard_r : (M : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    have hM2_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hM2_pos]
    have hrhs : (1 / 2 : ℝ) * ((2 * M : ℕ) : ℝ) = (M : ℝ) := by
      push_cast
      ring
    linarith
  exact absurd (ge_of_tendsto htend (Filter.Eventually.of_forall hge)) (by norm_num)

private lemma distInt_pos_of_Ioo {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < Real.distInt u := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm, abs_pos]
  intro hsub
  have hum : u = (m : ℝ) := sub_eq_zero.mp hsub
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (hum ▸ hu0)
  have hm1 : m < (1 : ℤ) := by exact_mod_cast (hum ▸ hu1)
  omega

private lemma rawPairCount_interleaveShiftSeq_even (x : ℕ → ℝ) (γ₁ γ₂ r : ℝ) (M : ℕ) :
    (((Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * M)).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧
        Real.distInt (interleaveShiftSeq x γ₂ p.1 - interleaveShiftSeq x γ₂ p.2 - γ₁) ≤ r).card :
      ℝ) =
      2 * (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2 - γ₁) ≤ r).card : ℝ) +
      (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2 - (γ₁ - γ₂)) ≤ r).card : ℝ) +
      (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2 - (γ₁ + γ₂)) ≤ r).card : ℝ) +
      (((Finset.Icc 1 M).filter fun _i : ℕ ↦
        Real.distInt (γ₂ - γ₁) ≤ r).card : ℝ) +
      (((Finset.Icc 1 M).filter fun _i : ℕ ↦
        Real.distInt (-(γ₁ + γ₂)) ≤ r).card : ℝ) := by
  let P : ℕ × ℕ → Prop := fun p ↦
    p.1 ≠ p.2 ∧ Real.distInt (interleaveShiftSeq x γ₂ p.1 - interleaveShiftSeq x γ₂ p.2 - γ₁) ≤ r
  let Q₀₀ : ℕ × ℕ → Prop := fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2 - γ₁) ≤ r
  let Q₁₁ : ℕ × ℕ → Prop := fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2 - γ₁) ≤ r
  let Q₁₀ : ℕ × ℕ → Prop := fun p ↦
    Real.distInt (x p.1 - x p.2 - (γ₁ - γ₂)) ≤ r
  let Q₀₁ : ℕ × ℕ → Prop := fun p ↦
    Real.distInt (x p.1 - x p.2 - (γ₁ + γ₂)) ≤ r
  let A : Finset (ℕ × ℕ) := Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * M)
  let B : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  let φ₀₀ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1 - 1, 2 * p.2 - 1)
  let φ₁₁ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1, 2 * p.2)
  let φ₁₀ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1, 2 * p.2 - 1)
  let φ₀₁ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * p.1 - 1, 2 * p.2)
  have hφ₀₀_inj : Function.Injective φ₀₀ := fun p₁ p₂ h ↦ by
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    rcases eq_or_ne p₁.1 0 with h10 | h10 <;> rcases eq_or_ne p₂.1 0 with h20 | h20 <;>
      rcases eq_or_ne p₁.2 0 with h11 | h11 <;> rcases eq_or_ne p₂.2 0 with h21 | h21 <;>
      ext <;> omega
  have hφ₁₁_inj : Function.Injective φ₁₁ := fun p₁ p₂ h ↦ by
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    ext <;> omega
  have hφ₁₀_inj : Function.Injective φ₁₀ := fun p₁ p₂ h ↦ by
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    rcases eq_or_ne p₁.2 0 with h11 | h11 <;> rcases eq_or_ne p₂.2 0 with h21 | h21 <;>
      ext <;> omega
  have hφ₀₁_inj : Function.Injective φ₀₁ := fun p₁ p₂ h ↦ by
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    rcases eq_or_ne p₁.1 0 with h10 | h10 <;> rcases eq_or_ne p₂.1 0 with h20 | h20 <;>
      ext <;> omega
  let S₀₀ : Finset (ℕ × ℕ) := (B.filter Q₀₀).map ⟨φ₀₀, hφ₀₀_inj⟩
  let S₁₁ : Finset (ℕ × ℕ) := (B.filter Q₁₁).map ⟨φ₁₁, hφ₁₁_inj⟩
  let S₁₀ : Finset (ℕ × ℕ) := (B.filter Q₁₀).map ⟨φ₁₀, hφ₁₀_inj⟩
  let S₀₁ : Finset (ℕ × ℕ) := (B.filter Q₀₁).map ⟨φ₀₁, hφ₀₁_inj⟩
  have hS_eq : A.filter P = (S₀₀ ∪ S₁₁) ∪ (S₁₀ ∪ S₀₁) := by
    ext ⟨m, n⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
      Finset.mem_union, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, hmn, hdist⟩
      rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases Nat.even_or_odd n with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · refine Or.inl (Or.inr (Finset.mem_map.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega, ?_⟩,
          Prod.ext (by dsimp only [Function.Embedding.coeFn_mk, φ₁₁]; omega)
            (by dsimp only [Function.Embedding.coeFn_mk, φ₁₁]; omega)⟩))
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rw [show a' + 1 + (a' + 1) = 2 * a' + 2 by ring,
          show b' + 1 + (b' + 1) = 2 * b' + 2 by ring,
          interleaveShiftSeq_even, interleaveShiftSeq_even,
          distInt_fract_sub_fract_sub_eq,
          show x (a' + 1) + γ₂ - (x (b' + 1) + γ₂) - γ₁ =
            x (a' + 1) - x (b' + 1) - γ₁ by ring] at hdist
        exact hdist
      · refine Or.inr (Or.inl (Finset.mem_map.mpr ⟨(a, b + 1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩,
          Prod.ext (by dsimp only [Function.Embedding.coeFn_mk, φ₁₀]; omega)
            (by dsimp only [Function.Embedding.coeFn_mk, φ₁₀]; omega)⟩))
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [show a' + 1 + (a' + 1) = 2 * a' + 2 by ring,
          interleaveShiftSeq_even, interleaveShiftSeq_odd, distInt_fract_sub_sub_eq,
          show x (a' + 1) + γ₂ - x (b + 1) - γ₁ =
            x (a' + 1) - x (b + 1) - (γ₁ - γ₂) by ring] at hdist
        exact hdist
      · refine Or.inr (Or.inr (Finset.mem_map.mpr ⟨(a + 1, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩,
          Prod.ext (by dsimp only [Function.Embedding.coeFn_mk, φ₀₁]; omega)
            (by dsimp only [Function.Embedding.coeFn_mk, φ₀₁]; omega)⟩))
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rw [show b' + 1 + (b' + 1) = 2 * b' + 2 by ring,
          interleaveShiftSeq_odd, interleaveShiftSeq_even, distInt_sub_fract_sub_eq,
          show x (a + 1) - (x (b' + 1) + γ₂) - γ₁ =
            x (a + 1) - x (b' + 1) - (γ₁ + γ₂) by ring] at hdist
        exact hdist
      · refine Or.inl (Or.inl (Finset.mem_map.mpr ⟨(a + 1, b + 1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega, ?_⟩,
          Prod.ext (by dsimp only [Function.Embedding.coeFn_mk, φ₀₀]; omega)
            (by dsimp only [Function.Embedding.coeFn_mk, φ₀₀]; omega)⟩))
        rw [interleaveShiftSeq_odd, interleaveShiftSeq_odd] at hdist
        exact hdist
    · rintro ((h | h) | (h | h)) <;> rw [Finset.mem_map] at h <;>
        rcases h with ⟨⟨i, j⟩, hij, hij_eq⟩ <;>
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hij <;>
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩ <;>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩ <;>
        dsimp only [Function.Embedding.coeFn_mk, φ₀₀, φ₁₁, φ₁₀, φ₀₁] at hij_eq <;>
        rw [Prod.ext_iff] at hij_eq <;>
        obtain ⟨rfl, rfl⟩ := hij_eq
      · refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
        rw [show 2 * (i' + 1) - 1 = 2 * i' + 1 by omega,
          show 2 * (j' + 1) - 1 = 2 * j' + 1 by omega,
          interleaveShiftSeq_odd, interleaveShiftSeq_odd]
        exact hij.2.2
      · refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
        rw [show 2 * (i' + 1) = 2 * i' + 2 by omega,
          show 2 * (j' + 1) = 2 * j' + 2 by omega,
          interleaveShiftSeq_even, interleaveShiftSeq_even, distInt_fract_sub_fract_sub_eq,
          show x (i' + 1) + γ₂ - (x (j' + 1) + γ₂) - γ₁ =
            x (i' + 1) - x (j' + 1) - γ₁ by ring]
        exact hij.2.2
      · refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
        rw [show 2 * (i' + 1) = 2 * i' + 2 by omega,
          show 2 * (j' + 1) - 1 = 2 * j' + 1 by omega,
          interleaveShiftSeq_even, interleaveShiftSeq_odd, distInt_fract_sub_sub_eq,
          show x (i' + 1) + γ₂ - x (j' + 1) - γ₁ =
            x (i' + 1) - x (j' + 1) - (γ₁ - γ₂) by ring]
        exact hij.2
      · refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
        rw [show 2 * (i' + 1) - 1 = 2 * i' + 1 by omega,
          show 2 * (j' + 1) = 2 * j' + 2 by omega,
          interleaveShiftSeq_odd, interleaveShiftSeq_even, distInt_sub_fract_sub_eq,
          show x (i' + 1) - (x (j' + 1) + γ₂) - γ₁ =
            x (i' + 1) - x (j' + 1) - (γ₁ + γ₂) by ring]
        exact hij.2
  have hd00_11 : Disjoint S₀₀ S₁₁ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_map] at hp1 hp2
    rcases hp1 with ⟨a, ha, rfl⟩
    rcases hp2 with ⟨b, hb, h⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at ha hb
    dsimp only [Function.Embedding.coeFn_mk, φ₀₀, φ₁₁] at h
    have h1 := (Prod.mk.inj h).1
    omega
  have hd10_01 : Disjoint S₁₀ S₀₁ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_map] at hp1 hp2
    rcases hp1 with ⟨a, ha, rfl⟩
    rcases hp2 with ⟨b, hb, h⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at ha hb
    dsimp only [Function.Embedding.coeFn_mk, φ₁₀, φ₀₁] at h
    have h1 := (Prod.mk.inj h).1
    omega
  have hd_left_right : Disjoint (S₀₀ ∪ S₁₁) (S₁₀ ∪ S₀₁) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_union] at hp1 hp2
    rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2 <;>
      rw [Finset.mem_map] at hp1 hp2 <;> rcases hp1 with ⟨a, ha, rfl⟩ <;>
      rcases hp2 with ⟨b, hb, h⟩ <;>
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at ha hb <;>
      dsimp only [Function.Embedding.coeFn_mk, φ₀₀, φ₁₁, φ₁₀, φ₀₁] at h
    · have h1 := (Prod.mk.inj h).1; omega
    · have h2 := (Prod.mk.inj h).2; omega
    · have h2 := (Prod.mk.inj h).2; omega
    · have h1 := (Prod.mk.inj h).1; omega
  have hsplit_diag : ∀ (Q : ℕ × ℕ → Prop) [DecidablePred Q] (Qd : ℕ → Prop) [DecidablePred Qd],
      (∀ i : ℕ, Q (i, i) ↔ Qd i) →
      (B.filter Q).card =
        (B.filter fun p ↦ p.1 ≠ p.2 ∧ Q p).card + ((Finset.Icc 1 M).filter Qd).card := by
    intro Q _ Qd _ hQd
    have hpart : B.filter Q =
        (B.filter fun p ↦ p.1 ≠ p.2 ∧ Q p) ∪ (B.filter fun p ↦ p.1 = p.2 ∧ Q p) := by
      ext p
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (B.filter fun p ↦ p.1 ≠ p.2 ∧ Q p)
        (B.filter fun p ↦ p.1 = p.2 ∧ Q p) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact h1.1 h2.1
    have hdiag : (B.filter fun p ↦ p.1 = p.2 ∧ Q p).card = ((Finset.Icc 1 M).filter Qd).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        refine Finset.mem_filter.mpr ⟨hp.1.1, (hQd p.1).mp ?_⟩
        have heq : (p.1, p.1) = p := Prod.ext rfl hp.2.1
        rw [heq]
        exact hp.2.2
      · intro p₁ hp₁ p₂ hp₂ h
        rw [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.1.symm.trans (h.trans hp₂.2.1))
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨(i, i), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hi.1, hi.1⟩, rfl, (hQd i).mpr hi.2⟩, rfl⟩
    rw [hpart, Finset.card_union_of_disjoint hdisj, hdiag]
  have hQ₁₀_diag : ∀ i : ℕ, Q₁₀ (i, i) ↔ Real.distInt (γ₂ - γ₁) ≤ r := fun i ↦ by
    simp only [Q₁₀, sub_self, zero_sub, show -(γ₁ - γ₂) = γ₂ - γ₁ by ring]
  have hQ₀₁_diag : ∀ i : ℕ, Q₀₁ (i, i) ↔ Real.distInt (-(γ₁ + γ₂)) ≤ r := fun i ↦ by
    simp only [Q₀₁, sub_self, zero_sub]
  have hS_card : (A.filter P).card =
      2 * (B.filter Q₀₀).card +
      (B.filter fun p ↦ p.1 ≠ p.2 ∧ Q₁₀ p).card +
      (B.filter fun p ↦ p.1 ≠ p.2 ∧ Q₀₁ p).card +
      ((Finset.Icc 1 M).filter fun i : ℕ ↦ Real.distInt (γ₂ - γ₁) ≤ r).card +
      ((Finset.Icc 1 M).filter fun i : ℕ ↦ Real.distInt (-(γ₁ + γ₂)) ≤ r).card := by
    rw [hS_eq, Finset.card_union_of_disjoint hd_left_right,
      Finset.card_union_of_disjoint hd00_11, Finset.card_union_of_disjoint hd10_01]
    simp only [S₀₀, S₁₁, S₁₀, S₀₁, Finset.card_map]
    rw [hsplit_diag Q₁₀ (fun _ ↦ Real.distInt (γ₂ - γ₁) ≤ r) hQ₁₀_diag,
      hsplit_diag Q₀₁ (fun _ ↦ Real.distInt (-(γ₁ + γ₂)) ≤ r) hQ₀₁_diag]
    have h00_11 : (B.filter Q₀₀).card = (B.filter Q₁₁).card := rfl
    omega
  exact_mod_cast hS_card

/-- If $\gamma_1, \gamma_2 \in [0, 1/2]$ are distinct and $x : \mathbb{N} \to \mathbb{R}$ has
inhomogeneous Poissonian pair correlations at offsets $\gamma_1$, $\gamma_1 - \gamma_2$, and
$\gamma_1 + \gamma_2$, then `interleaveShiftSeq x γ₂` has $\gamma_1$-PPC. -/
theorem hasInhomPoissonianPairCorrelations_interleaveShiftSeq
    (x : ℕ → ℝ) {γ₁ γ₂ : ℝ} (hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ ≤ 1 / 2)
    (hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ ≤ 1 / 2) (hne : γ₁ ≠ γ₂)
    (hx1 : Real.HasInhomPoissonianPairCorrelations x γ₁)
    (hx_sub : Real.HasInhomPoissonianPairCorrelations x (γ₁ - γ₂))
    (hx_add : Real.HasInhomPoissonianPairCorrelations x (γ₁ + γ₂)) :
    Real.HasInhomPoissonianPairCorrelations (interleaveShiftSeq x γ₂) γ₁ := by
  let f : ℕ → ℕ := fun k ↦ 2 * (k + 1)
  have hf_mono : StrictMono f := fun a b hab ↦ by dsimp only [f]; omega
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by dsimp only [f]; omega
  have hf_ratio : Filter.Tendsto (fun k : ℕ ↦ (f (k + 1) : ℝ) / (f k : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 : (fun k : ℕ ↦ (f (k + 1) : ℝ) / (f k : ℝ)) = fun k : ℕ ↦ 1 + ((k + 1 : ℝ))⁻¹ := by
      ext k
      dsimp only [f]
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hk]
    rw [h1]
    have hnat : Filter.Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun x ↦
        ⟨Nat.ceil x, fun n hn ↦ by
          have hle : x ≤ ((n + 1 : ℕ) : ℝ) := Nat.ceil_le.mp (hn.trans (Nat.le_succ n))
          simpa using hle⟩
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hnat
    simpa using tendsto_const_nhds.add hinv
  refine Real.hasInhomPoissonianPairCorrelations_of_subseq
    (interleaveShiftSeq x γ₂) γ₁ f hf_mono hf_pos hf_ratio ?_
  intro q hq
  set s : ℝ := (q : ℝ)
  have hs : 0 < s := Rat.cast_pos.mpr hq
  have hs2 : 0 < s / 2 := by positivity
  have hd_sub_pos : 0 < Real.distInt (γ₂ - γ₁) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact distInt_pos_of_Ioo (sub_pos.mpr hlt) (by linarith)
    · rw [← Real.distInt_neg, neg_sub]
      exact distInt_pos_of_Ioo (sub_pos.mpr hgt) (by linarith)
  have hd_add_pos : 0 < Real.distInt (-(γ₁ + γ₂)) := by
    rw [Real.distInt_neg]
    have h0 : 0 < γ₁ + γ₂ := by
      rcases eq_or_lt_of_le hγ₁0 with rfl | h1
      · have h2 : 0 < γ₂ := lt_of_le_of_ne hγ₂0 hne
        linarith
      · linarith
    have h1 : γ₁ + γ₂ < 1 := by
      rcases eq_or_lt_of_le hγ₁1 with rfl | h1'
      · have h2 : γ₂ < 1 / 2 := lt_of_le_of_ne hγ₂1 hne.symm
        linarith
      · linarith
    exact distInt_pos_of_Ioo h0 h1
  let δ_min : ℝ := min (Real.distInt (γ₂ - γ₁)) (Real.distInt (-(γ₁ + γ₂)))
  have hδ_pos : 0 < δ_min := lt_min hd_sub_pos hd_add_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((s / 2) / δ_min)
  have hev_eq :
      (fun k : ℕ ↦
        Real.inhomPairCorrelationCount (interleaveShiftSeq x γ₂) γ₁ s (f k)) =ᶠ[Filter.atTop]
      fun k : ℕ ↦
        Real.inhomPairCorrelationCount x γ₁ (s / 2) (k + 1) +
        (1 / 2 : ℝ) * Real.inhomPairCorrelationCount x (γ₁ - γ₂) (s / 2) (k + 1) +
        (1 / 2 : ℝ) * Real.inhomPairCorrelationCount x (γ₁ + γ₂) (s / 2) (k + 1) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici M₀, Filter.Ici_mem_atTop M₀, fun k hk ↦ ?_⟩
    set M : ℕ := k + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_gt : (s / 2) / δ_min < (M : ℝ) := by
      have h1 : (M₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 : (k : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
      exact hM₀.trans (h1.trans_lt h2)
    have hr_lt_δ : (s / 2) / (M : ℝ) < δ_min := (div_lt_comm₀ hδ_pos hM_pos).mp hM_gt
    have hr_sub : ¬ (Real.distInt (γ₂ - γ₁) ≤ (s / 2) / (M : ℝ)) :=
      not_le.mpr (hr_lt_δ.trans_le (min_le_left _ _))
    have hr_add : ¬ (Real.distInt (-(γ₁ + γ₂)) ≤ (s / 2) / (M : ℝ)) :=
      not_le.mpr (hr_lt_δ.trans_le (min_le_right _ _))
    have hdiag1 : ((Finset.Icc 1 M).filter fun _ : ℕ ↦
        Real.distInt (γ₂ - γ₁) ≤ (s / 2) / (M : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro _ _
      exact hr_sub
    have hdiag2 : ((Finset.Icc 1 M).filter fun _ : ℕ ↦
        Real.distInt (-(γ₁ + γ₂)) ≤ (s / 2) / (M : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro _ _
      exact hr_add
    have hr_eq : s / ((2 * M : ℕ) : ℝ) = (s / 2) / (M : ℝ) := by
      push_cast
      ring
    have hsub_rw : ∀ a b : ℝ, a - b - (γ₁ - γ₂) = a - b - γ₁ + γ₂ := fun a b ↦ by ring
    have hadd_rw : ∀ a b : ℝ, a - b - (γ₁ + γ₂) = a - b - γ₁ - γ₂ := fun a b ↦ by ring
    dsimp only [f]
    simp only [Real.inhomPairCorrelationCount_def, hsub_rw, hadd_rw]
    rw [hr_eq, rawPairCount_interleaveShiftSeq_even x γ₁ γ₂ ((s / 2) / (M : ℝ)) M,
      hdiag1, hdiag2, Finset.card_empty, Nat.cast_zero, add_zero, add_zero]
    simp only [hsub_rw, hadd_rw]
    have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by
      push_cast
      ring
    rw [hcast]
    ring
  rw [Filter.tendsto_congr' hev_eq]
  rw [Real.hasInhomPoissonianPairCorrelations_iff] at hx1 hx_sub hx_add
  have h1 := (hx1 (s / 2) hs2).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 := ((hx_sub (s / 2) hs2).comp (Filter.tendsto_add_atTop_nat 1)).const_mul (1 / 2 : ℝ)
  have h3 := ((hx_add (s / 2) hs2).comp (Filter.tendsto_add_atTop_nat 1)).const_mul (1 / 2 : ℝ)
  have hlim := (h1.add h2).add h3
  have hval : 2 * (s / 2) + (1 / 2 : ℝ) * (2 * (s / 2)) + (1 / 2 : ℝ) * (2 * (s / 2)) = 2 * s := by
    ring
  rwa [hval] at hlim

/-! ### 2. Main separation theorem (Theorem 4) -/

private lemma uniformDensity_memLp :
    MeasureTheory.MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hfin : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) :=
    ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ ↦ by norm_num)

private lemma ae_hasInhomPPC_uniform (α : ℝ) :
    ∀ᵐ ω ∂(iidMeasure (fun _ : ℝ ↦ (1 : ℝ))),
      Real.HasInhomPoissonianPairCorrelations ω α := by
  have hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ae_of_all _ fun _ ↦ zero_le_one
  have hg1 : ∫ _x in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have hcorr : ∫ x in (0 : ℝ)..1,
      (1 : ℝ) * Real.periodicModOne (fun _ : ℝ ↦ (1 : ℝ)) (x + α) = 1 := by
    simp [Real.periodicModOne_def]
  filter_upwards [inhomPairCorrelation_ae_tendsto_iidMeasure α (fun _ ↦ 1)
    uniformDensity_memLp hgnn hg1] with ω hω
  rw [Real.hasInhomPoissonianPairCorrelations_iff]
  intro s hs
  simpa only [hcorr, mul_one] using hω s hs

private lemma ae_mem_Icc_uniform :
    ∀ᵐ ω ∂(iidMeasure (fun _ : ℝ ↦ (1 : ℝ))), ∀ n : ℕ, ω n ∈ Set.Icc (0 : ℝ) 1 := by
  have hgL2 := uniformDensity_memLp
  have hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ae_of_all _ fun _ ↦ zero_le_one
  have hg1 : ∫ _x in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have hprob : IsProbabilityMeasure (iidMeasure (fun _ : ℝ ↦ (1 : ℝ))) :=
    isProbabilityMeasure_iidMeasure (fun _ ↦ 1) hgL2 hgnn hg1
  rw [ae_all_iff]
  intro n
  have hlt0 : iidMeasure (fun _ : ℝ ↦ (1 : ℝ)) {ω : ℕ → ℝ | ω n < 0} = 0 := by
    have hr : (iidMeasure (fun _ : ℝ ↦ (1 : ℝ))).real {ω : ℕ → ℝ | ω n < 0} = 0 := by
      rw [iidMeasure_eval_lt (fun _ ↦ 1) hgL2 hgnn hg1 n ⟨le_rfl, zero_le_one⟩,
        intervalIntegral.integral_same]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hr, ENNReal.ofReal_zero]
  have hge0 : ∀ᵐ ω ∂(iidMeasure (fun _ : ℝ ↦ (1 : ℝ))), 0 ≤ ω n := by
    rw [ae_iff]
    simpa only [not_le] using hlt0
  have hlt1 : iidMeasure (fun _ : ℝ ↦ (1 : ℝ)) {ω : ℕ → ℝ | ω n < 1} = 1 := by
    have hr : (iidMeasure (fun _ : ℝ ↦ (1 : ℝ))).real {ω : ℕ → ℝ | ω n < 1} = 1 := by
      rw [iidMeasure_eval_lt (fun _ ↦ 1) hgL2 hgnn hg1 n ⟨zero_le_one, le_rfl⟩, hg1]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hr, ENNReal.ofReal_one]
  have hle1_eq : iidMeasure (fun _ : ℝ ↦ (1 : ℝ)) {ω : ℕ → ℝ | ω n ≤ 1} = 1 := by
    refine le_antisymm prob_le_one ?_
    exact hlt1.symm.trans_le (measure_mono fun ω (hω : ω n < 1) ↦ le_of_lt hω)
  have hgt1 : iidMeasure (fun _ : ℝ ↦ (1 : ℝ)) {ω : ℕ → ℝ | ¬ (ω n ≤ 1)} = 0 := by
    have hmeas : MeasurableSet {ω : ℕ → ℝ | ω n ≤ 1} :=
      measurableSet_le (measurable_pi_apply n) measurable_const
    change iidMeasure (fun _ : ℝ ↦ (1 : ℝ)) ({ω : ℕ → ℝ | ω n ≤ 1}ᶜ) = 0
    rw [measure_compl hmeas (measure_ne_top _ _), hle1_eq, measure_univ, tsub_self 1]
  have hle1 : ∀ᵐ ω ∂(iidMeasure (fun _ : ℝ ↦ (1 : ℝ))), ω n ≤ 1 := ae_iff.mpr hgt1
  filter_upwards [hge0, hle1] with ω h1 h2
  exact ⟨h1, h2⟩

/-- **Theorem 4 (`\label{thm3}`)**: Let $\gamma_1, \gamma_2 \in [0, 1/2]$ with
$\gamma_1 \neq \gamma_2$. Then there exists a sequence $x : \mathbb{N} \to [0, 1]$ that has
$\gamma_1$-PPC (`Real.HasInhomPoissonianPairCorrelations x γ₁`) but not $\gamma_2$-PPC
(`¬ Real.HasInhomPoissonianPairCorrelations x γ₂`). -/
theorem exists_inhomPPC_not_inhomPPC {γ₁ γ₂ : ℝ}
    (hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ ≤ 1 / 2)
    (hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ ≤ 1 / 2) (hne : γ₁ ≠ γ₂) :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1) ∧
      Real.HasInhomPoissonianPairCorrelations x γ₁ ∧
      ¬ Real.HasInhomPoissonianPairCorrelations x γ₂ := by
  have hgL2 := uniformDensity_memLp
  have hgnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ae_of_all _ fun _ ↦ zero_le_one
  have hg1 : ∫ _x in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have hprob : IsProbabilityMeasure (iidMeasure (fun _ : ℝ ↦ (1 : ℝ))) :=
    isProbabilityMeasure_iidMeasure (fun _ ↦ 1) hgL2 hgnn hg1
  have hev := ae_mem_Icc_uniform.and
    ((ae_hasInhomPPC_uniform γ₁).and
      ((ae_hasInhomPPC_uniform (γ₁ - γ₂)).and (ae_hasInhomPPC_uniform (γ₁ + γ₂))))
  obtain ⟨x, hx_mem, hx1, hx_sub, hx_add⟩ := hev.exists
  refine ⟨interleaveShiftSeq x γ₂,
    fun n hn ↦ interleaveShiftSeq_mem_Icc (fun m _ ↦ hx_mem m) γ₂ hn,
    hasInhomPoissonianPairCorrelations_interleaveShiftSeq
      x hγ₁0 hγ₁1 hγ₂0 hγ₂1 hne hx1 hx_sub hx_add,
    not_hasInhomPoissonianPairCorrelations_interleaveShiftSeq x γ₂⟩

end Papers.arxiv_2404_16542
