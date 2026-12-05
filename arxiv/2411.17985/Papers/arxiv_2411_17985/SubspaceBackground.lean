module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "$d$-Degree
   Erd\H{o}s-Ko-Rado theorem for finite vector spaces", arXiv:2411.17985 (v1),
   https://arxiv.org/abs/2411.17985v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.GrassmannIncidence
public import Papers.arxiv_2411_17985.QBinomialIdentities

import PaperLib.LinearAlgebra.Projectivization.FlagKneser

/-!
# Subspace Intersection Preliminaries, Hsieh's EKR Theorem, and `d = 1` Subspace Degree EKR

Unconditional formalization in Lean under standard Lean axioms of the finite-vector-space
preliminary enumerations, Hsieh's vector-space Erdős–Ko–Rado theorem, and the Frankl–Tokushige
`d = 1` subspace minimum-degree Erdős–Ko–Rado theorem recalled in
`main.tex` (`arXiv:2411.17985v1`):

1. **Subspace intersecting predicate bridge and disjoint enumeration**:
   `one_le_finrank_inf_iff_not_disjoint` bridges `1 ≤ Module.finrank F ↥(A ⊓ B)` and
   `¬ Disjoint A B`, and `natCard_subspace_disjoint` / `natCard_subspace_finrank_inf_eq_zero`
   enumerate `l`-dimensional subspaces intersecting an `m`-dimensional subspace trivially,
   generalizing `1 ≤ l` to all `l : ℕ`.
2. **Hsieh's vector-space Erdős–Ko–Rado theorem**:
   `hsieh_subspace_ekr_le` and `hsieh_subspace_ekr_eq_iff` establish the `qBinom` upper bound and
   point-star equality characterization for `1 ≤ k`, while `hsieh_subspace_ekr_qBinomReal_le` and
   `hsieh_subspace_ekr_qBinomReal_eq_iff` extend both the bound and the equality characterization
   to all `k : ℕ` (including `k = 0`) via `qBinomReal`.
3. **Frankl–Tokushige `d = 1` subspace degree Erdős–Ko–Rado theorem**:
   `franklTokushige_subspace_deg_one_le` and `franklTokushige_subspace_deg_one_qBinomReal_le`
   prove the minimum `1`-degree upper bound for `1 ≤ k` and `2 * k + 1 ≤ Module.finrank F V`,
   `franklTokushige_subspace_deg_one_counterexample_k_one` exhibits the `k = 1`, `ℱ = ∅`
   counterexample on `Fin 3 → ZMod 2` to the unguarded point-star equality claim, and
   `franklTokushige_subspace_deg_one_eq_iff`,
   `franklTokushige_subspace_deg_one_qBinomReal_eq_iff`, and
   `franklTokushige_subspace_deg_one_eq_iff_of_two_le` establish the sharp repaired equality
   characterization for `1 ≤ k` and the classical point-star characterization for `2 ≤ k`.

## Main declarations

- `Papers.arxiv_2411_17985.one_le_finrank_inf_iff_not_disjoint`
- `Papers.arxiv_2411_17985.natCard_subspace_disjoint`
- `Papers.arxiv_2411_17985.natCard_subspace_finrank_inf_eq_zero`
- `Papers.arxiv_2411_17985.hsieh_subspace_ekr_le`
- `Papers.arxiv_2411_17985.hsieh_subspace_ekr_eq_iff`
- `Papers.arxiv_2411_17985.hsieh_subspace_ekr_qBinomReal_le`
- `Papers.arxiv_2411_17985.hsieh_subspace_ekr_qBinomReal_eq_iff`
- `Papers.arxiv_2411_17985.franklTokushige_subspace_deg_one_le`
- `Papers.arxiv_2411_17985.franklTokushige_subspace_deg_one_qBinomReal_le`
- `Papers.arxiv_2411_17985.franklTokushige_subspace_deg_one_counterexample_k_one`
- `Papers.arxiv_2411_17985.franklTokushige_subspace_deg_one_eq_iff`
- `Papers.arxiv_2411_17985.franklTokushige_subspace_deg_one_qBinomReal_eq_iff`
- `Papers.arxiv_2411_17985.franklTokushige_subspace_deg_one_eq_iff_of_two_le`

## Source correspondence

From `main.tex` (`arXiv:2411.17985v1`):
- Section 1 (`main.tex:108`): `one_le_finrank_inf_iff_not_disjoint`.
- Section 1, `\ref{3}` (`main.tex:122–128`): `franklTokushige_subspace_deg_one_le`,
  `franklTokushige_subspace_deg_one_qBinomReal_le`,
  `franklTokushige_subspace_deg_one_counterexample_k_one`,
  `franklTokushige_subspace_deg_one_eq_iff`,
  `franklTokushige_subspace_deg_one_qBinomReal_eq_iff`,
  `franklTokushige_subspace_deg_one_eq_iff_of_two_le`.
- Section 2, `\ref{BBC}` (`main.tex:149–155`): `hsieh_subspace_ekr_le`,
  `hsieh_subspace_ekr_eq_iff`, `hsieh_subspace_ekr_qBinomReal_le`,
  `hsieh_subspace_ekr_qBinomReal_eq_iff`.
- Section 2, `\ref{l21}` (`main.tex:160–161`): `natCard_subspace_disjoint`,
  `natCard_subspace_finrank_inf_eq_zero`.

## Formalization Notes

In `main.tex`, the `d = 1` subspace minimum-degree equality
characterization (`\ref{3}`, lines 122–128) allows positive integer `k = 1` (`n ≥ 3`), where the
Gaussian binomial bound is $\binom{n - 2}{-1}_q = 0$. The empty family `ℱ = ∅` is vacuously a
`1`-uniform intersecting family with `δ_1(∅) = 0`, attaining the bound `0` while not being a
point star `{F ∈ [V choose 1] : E ≤ F} = {E}`. This discrepancy is witnessed on `Fin 3 → ZMod 2`
in `franklTokushige_subspace_deg_one_counterexample_k_one` and repaired in
`franklTokushige_subspace_deg_one_eq_iff` and
`franklTokushige_subspace_deg_one_qBinomReal_eq_iff`.
-/

public section

namespace Papers.arxiv_2411_17985

open Finset
open scoped RealInnerProductSpace

/-! ### 1. Subspace intersecting bridge and disjoint subspace enumeration -/

/-- Two subspaces of a finite-dimensional vector space intersect in dimension at least `1` if and
only if they are not disjoint. -/
theorem one_le_finrank_inf_iff_not_disjoint {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (A B : Submodule F V) :
    1 ≤ Module.finrank F ↥(A ⊓ B) ↔ ¬ Disjoint A B := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero, disjoint_iff]

section FiniteSubspaces

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Enumeration of `l`-dimensional subspaces `W ≤ V` disjoint from a fixed `m`-dimensional
subspace `Z ≤ V`, valid for all `l : ℕ`: the count equals
$q^{l m} \binom{\dim_F V - m}{l}_q$. -/
theorem natCard_subspace_disjoint {Z : Submodule F V} {m : ℕ}
    (hZ : Module.finrank F Z = m) (l : ℕ) :
    Nat.card {W : Submodule F V // Module.finrank F W = l ∧ Disjoint Z W} =
      (Nat.card F) ^ (l * m) * qBinom (Nat.card F) (Module.finrank F V - m) l := by
  have hbij : {W : Submodule F V // Module.finrank F W = l ∧ Disjoint Z W} ≃
      {B : Grassmann.Slice F V l // (⊥ : Submodule F V) ≤ B.1 ∧ Disjoint B.1 Z} :=
    { toFun := fun W ↦ ⟨⟨W.1, W.2.1⟩, bot_le, W.2.2.symm⟩
      invFun := fun B ↦ ⟨B.1.1, B.1.2, B.2.2.symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hbij,
    Grassmann.natCard_slice_le_and_disjoint (Nat.zero_le l) (finrank_bot F V) hZ
      disjoint_bot_left, Nat.sub_zero, Nat.sub_zero, mul_comm m l]

/-- Dimension-zero intersection form of `natCard_subspace_disjoint`: for an `m`-dimensional
subspace `Z ≤ V` and any `l : ℕ`, the number of `l`-dimensional subspaces `W ≤ V` with
`Module.finrank F ↥(Z ⊓ W) = 0` equals $q^{l m} \binom{\dim_F V - m}{l}_q$. -/
theorem natCard_subspace_finrank_inf_eq_zero {Z : Submodule F V} {m : ℕ}
    (hZ : Module.finrank F Z = m) (l : ℕ) :
    Nat.card {W : Submodule F V //
        Module.finrank F W = l ∧ Module.finrank F ↥(Z ⊓ W) = 0} =
      (Nat.card F) ^ (l * m) * qBinom (Nat.card F) (Module.finrank F V - m) l := by
  rw [← natCard_subspace_disjoint hZ l]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun W ↦
    and_congr_right fun _ ↦ by rw [Submodule.finrank_eq_zero, disjoint_iff])

/-! ### 2. Hsieh's vector-space Erdős–Ko–Rado theorem -/

/-- **Hsieh's Vector-Space Erdős–Ko–Rado Upper Bound**: for `1 ≤ k` and
`2 * k + 1 ≤ Module.finrank F V`, any pairwise non-disjoint family `ℋ` of `k`-dimensional
subspaces of `V` has cardinality at most `qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1)`. -/
theorem hsieh_subspace_ekr_le {ℋ : Set (Submodule F V)} {k : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℋ : ∀ H ∈ ℋ, Module.finrank F H = k)
    (hInt : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ¬ Disjoint H₁ H₂) :
    Nat.card ℋ ≤ qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) :=
  Submodule.natCard_le_qBinom_of_pairwise_not_disjoint hk (by omega) hℋ hInt

/-- **Hsieh's Vector-Space Erdős–Ko–Rado Equality Characterization**: for `1 ≤ k` and
`2 * k + 1 ≤ Module.finrank F V`, a pairwise non-disjoint family `ℋ` of `k`-dimensional subspaces
attains `qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1)` if and only if `ℋ` is the point
star of some `1`-dimensional subspace `E ≤ V`. -/
theorem hsieh_subspace_ekr_eq_iff {ℋ : Set (Submodule F V)} {k : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℋ : ∀ H ∈ ℋ, Module.finrank F H = k)
    (hInt : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ¬ Disjoint H₁ H₂) :
    Nat.card ℋ = qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) ↔
      ∃ E : Submodule F V, Module.finrank F E = 1 ∧
        ℋ = {H : Submodule F V | Module.finrank F H = k ∧ E ≤ H} :=
  Submodule.natCard_eq_qBinom_pred_iff_exists_pointStar hk hkn hℋ hInt

omit [Finite F] in
private lemma eq_empty_of_finrank_zero_intersecting {ℋ : Set (Submodule F V)}
    (hℋ : ∀ H ∈ ℋ, Module.finrank F H = 0)
    (hInt : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ¬ Disjoint H₁ H₂) : ℋ = ∅ := by
  ext H; simp only [Set.mem_empty_iff_false, iff_false]
  intro hH
  exact hInt H hH H hH (Submodule.finrank_eq_zero.mp (hℋ H hH) ▸ disjoint_bot_left)

/-- Real Gaussian binomial form of Hsieh's vector-space Erdős–Ko–Rado upper bound for all
`k : ℕ` (including `k = 0`) when `2 * k + 1 ≤ Module.finrank F V`. -/
theorem hsieh_subspace_ekr_qBinomReal_le {ℋ : Set (Submodule F V)} {k : ℕ}
    (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℋ : ∀ H ∈ ℋ, Module.finrank F H = k)
    (hInt : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ¬ Disjoint H₁ H₂) :
    (Nat.card ℋ : ℝ) ≤
      qBinomReal (Nat.card F : ℝ) ((Module.finrank F V : ℝ) - 1) ((k : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [eq_empty_of_finrank_zero_intersecting hℋ hInt, Int.ofNat_zero,
      qBinomReal_of_neg _ _ (by decide : (0 : ℤ) - 1 < 0)]
    simp
  · have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
    rw [show (Module.finrank F V : ℝ) - 1 = ((Module.finrank F V - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank F V)]; simp,
      show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, qBinomReal_nat hq2, ← qBinom_natCast]
    exact_mod_cast hsieh_subspace_ekr_le hk hkn hℋ hInt

/-- Real Gaussian binomial form of Hsieh's vector-space Erdős–Ko–Rado equality characterization
for all `k : ℕ` (including `k = 0`) when `2 * k + 1 ≤ Module.finrank F V`. -/
theorem hsieh_subspace_ekr_qBinomReal_eq_iff {ℋ : Set (Submodule F V)} {k : ℕ}
    (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℋ : ∀ H ∈ ℋ, Module.finrank F H = k)
    (hInt : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ¬ Disjoint H₁ H₂) :
    (Nat.card ℋ : ℝ) =
        qBinomReal (Nat.card F : ℝ) ((Module.finrank F V : ℝ) - 1) ((k : ℤ) - 1) ↔
      ∃ E : Submodule F V, Module.finrank F E = 1 ∧
        ℋ = {H : Submodule F V | Module.finrank F H = k ∧ E ≤ H} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [eq_empty_of_finrank_zero_intersecting hℋ hInt, Int.ofNat_zero,
      qBinomReal_of_neg _ _ (by decide : (0 : ℤ) - 1 < 0)]
    simp only [Nat.card_of_isEmpty, Nat.cast_zero, true_iff]
    obtain ⟨E, -, hE⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := 1)
      (by simpa using hkn)
    refine ⟨E, hE, Set.ext fun H ↦ ?_⟩
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred, false_iff, not_and]
    intro hH0 hEH; have hle := Submodule.finrank_mono hEH; omega
  · have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
    rw [show (Module.finrank F V : ℝ) - 1 = ((Module.finrank F V - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank F V)]; simp,
      show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, qBinomReal_nat hq2, ← qBinom_natCast,
      Nat.cast_inj]
    exact hsieh_subspace_ekr_eq_iff hk hkn hℋ hInt

/-! ### 3. Frankl–Tokushige `d = 1` subspace minimum-degree Erdős–Ko–Rado theorem -/

private lemma pow_sub_one_eq_qBinom_one_mul {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (q : ℝ) ^ m - 1 = (qBinom q m 1 : ℝ) * ((q : ℝ) - 1) := by
  have hreal : ((qBinom q m 1 * (q - 1) : ℕ) : ℝ) = ((q ^ m - 1 : ℕ) : ℝ) := by
    exact_mod_cast qBinom_one_right_mul_sub_one q m
  rw [Nat.cast_mul, qBinom_natCast, Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_sub (Nat.one_le_pow m q (by omega)), Nat.cast_pow, Nat.cast_one] at hreal
  exact hreal.symm

private lemma qBinom_one_mul_eq_real {q a b : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (qBinom q b 1 : ℝ) * (qBinom q a b : ℝ) =
      (qBinom q a 1 : ℝ) * (qBinom q (a - 1) (b - 1) : ℝ) := by
  have hstep := qBinom_succ_succ_mul_pow_sub_one q (a - 1) (b - 1)
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at hstep
  have h1 : (qBinom q b 1 * qBinom q a b) * (q - 1) =
      (qBinom q a 1 * qBinom q (a - 1) (b - 1)) * (q - 1) := calc
    _ = qBinom q a b * (qBinom q b 1 * (q - 1)) := by ring
    _ = qBinom q a b * (q ^ b - 1) := by rw [qBinom_one_right_mul_sub_one]
    _ = qBinom q (a - 1) (b - 1) * (q ^ a - 1) := hstep
    _ = qBinom q (a - 1) (b - 1) * (qBinom q a 1 * (q - 1)) := by rw [qBinom_one_right_mul_sub_one]
    _ = (qBinom q a 1 * qBinom q (a - 1) (b - 1)) * (q - 1) := by ring
  have hnat : ((qBinom q b 1 * qBinom q a b : ℕ) : ℝ) =
      ((qBinom q a 1 * qBinom q (a - 1) (b - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) h1
  simpa only [Nat.cast_mul, qBinom_natCast] using hnat

omit [Finite F] in
private lemma exists_finrank_one_disjoint {E : Submodule F V}
    (hE : Module.finrank F E = 1) (hV : 2 ≤ Module.finrank F V) :
    ∃ L : Submodule F V, Module.finrank F L = 1 ∧ Disjoint E L := by
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl E
  have hdimD : Module.finrank F D = Module.finrank F V - 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hD; omega
  obtain ⟨L, hLD, hL⟩ := Submodule.exists_le_and_finrank_eq D (h := 1) (by omega)
  exact ⟨L, hL, hD.disjoint.mono_right hLD⟩

private lemma minDegreeAt_pointStar_one {E : Submodule F V} {k : ℕ}
    (hE : Module.finrank F E = 1) (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V) :
    Submodule.minDegreeAt F {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} 1 =
      qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2) := by
  set 𝒮 : Set (Submodule F V) := {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A}
  have hdeg_disj : ∀ L : Submodule F V, Module.finrank F L = 1 → Disjoint E L →
      Submodule.subspaceDeg 𝒮 L = qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2) :=
      fun L hL hdisj ↦ by
    have hdimEL : Module.finrank F ↥(E ⊔ L) = 2 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E L
      rw [disjoint_iff.mp hdisj, finrank_bot, hE, hL] at hgrass; omega
    have hbij : {A : Submodule F V // A ∈ 𝒮 ∧ L ≤ A} ≃
        {A : Submodule F V // E ⊔ L ≤ A ∧ A ≤ (⊤ : Submodule F V) ∧
          Module.finrank F A = Module.finrank F ↥(E ⊔ L) + (k - 2)} :=
      Equiv.subtypeEquivRight fun A ↦ by
        simp only [𝒮, Set.mem_ofPred, le_top, true_and, hdimEL, sup_le_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2, h3⟩, by omega⟩,
          fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩⟩
    rw [Submodule.subspaceDeg_def, Nat.card_congr hbij,
      Submodule.natCard_le_and_le_and_finrank_eq (le_top : E ⊔ L ≤ ⊤) (k - 2),
      finrank_top, hdimEL]
  obtain ⟨L₀, hL₀, hdisj₀⟩ := exists_finrank_one_disjoint hE (by omega)
  apply le_antisymm
  · exact (Submodule.minDegreeAt_le_subspaceDeg 𝒮 hL₀).trans_eq (hdeg_disj L₀ hL₀ hdisj₀)
  · rw [Submodule.le_minDegreeAt_iff (by omega : 1 ≤ Module.finrank F V)]
    intro S hS
    by_cases hES : E ≤ S
    · have hEq : E = S := Submodule.eq_of_le_of_finrank_eq hES (by rw [hE, hS])
      subst hEq
      have hbij : {A : Submodule F V // A ∈ 𝒮 ∧ E ≤ A} ≃
          {A : Submodule F V // E ≤ A ∧ A ≤ (⊤ : Submodule F V) ∧
            Module.finrank F A = Module.finrank F E + (k - 1)} :=
        Equiv.subtypeEquivRight fun A ↦ by
          simp only [𝒮, Set.mem_ofPred, le_top, true_and, hE]
          exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨by omega, h2⟩, h2⟩⟩
      rw [Submodule.subspaceDeg_def, Nat.card_congr hbij,
        Submodule.natCard_le_and_le_and_finrank_eq (le_top : E ≤ ⊤) (k - 1), finrank_top, hE]
      have hle := qBinom_le_succ_succ (Nat.card F) (Module.finrank F V - 2) (k - 2)
      rwa [show Module.finrank F V - 2 + 1 = Module.finrank F V - 1 by omega,
        show k - 2 + 1 = k - 1 by omega] at hle
    · exact (hdeg_disj S hS (Submodule.disjoint_of_finrank_eq_one_of_not_le hE hES).symm).ge

private lemma minDegreeAt_pointStar_one_eq_zero {E : Submodule F V}
    (hE : Module.finrank F E = 1) (h1n : 2 ≤ Module.finrank F V) :
    Submodule.minDegreeAt F {A : Submodule F V | Module.finrank F A = 1 ∧ E ≤ A} 1 = 0 := by
  obtain ⟨L, hL, hdisj⟩ := exists_finrank_one_disjoint hE h1n
  apply Nat.eq_zero_of_le_zero
  refine (Submodule.minDegreeAt_le_subspaceDeg _ hL).trans_eq ?_
  rw [Submodule.subspaceDeg_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨A, ⟨hA1, hEA⟩, hLA⟩ ↦ ?_⟩
  have hAE : E = A := Submodule.eq_of_le_of_finrank_eq hEA (by rw [hE, hA1])
  have hbot : L ≤ ⊥ := (le_inf (hAE.symm ▸ hLA) le_rfl).trans hdisj.le_bot
  have h0 : Module.finrank F L = 0 := by rw [le_bot_iff.mp hbot, finrank_bot]
  omega

private lemma grassmann_disj_quad_expand_one {ℱ : Set (Submodule F V)} {k : ℕ}
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) :
    let q := Nat.card F
    let n := Module.finrank F V
    let M := qBinom q (n - 2) (k - 2)
    let u := Grassmann.inclOpAdj F V 1 k (Grassmann.sliceIndicator k ℱ)
    ∑ S : Grassmann.Slice F V 1, ∑ T : Grassmann.Slice F V 1,
      @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _)
        ((u S - (M : ℝ)) * (u T - (M : ℝ))) 0 =
      ⟪u, Grassmann.disjOp F V 1 1 u⟫ -
        shanF q n k 1 * (Nat.card ℱ : ℝ) + shanG q n k 1 := by
  classical
  intro q n M u
  have hsum_u : ∑ S : Grassmann.Slice F V 1, u S =
      (qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) := by
    have h1 : ∑ S : Grassmann.Slice F V 1, u S =
        ∑ S : Grassmann.Slice F V 1, (Submodule.subspaceDeg ℱ S.1 : ℝ) :=
      sum_congr rfl fun S _ ↦ Grassmann.inclOpAdj_sliceIndicator_apply hℱ S
    rw [h1, ← qBinom_natCast]; exact_mod_cast Submodule.sum_subspaceDeg_slice (d := 1) hℱ
  have hcard1 : ∀ S : Grassmann.Slice F V 1,
      ∑ T : Grassmann.Slice F V 1,
        @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
        (q : ℝ) * (qBinom q (n - 1) 1 : ℝ) := fun S ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    have hbij : {T : Grassmann.Slice F V 1 // Disjoint S.1 T.1} ≃
        {W : Submodule F V // Module.finrank F W = 1 ∧ Disjoint S.1 W} :=
      { toFun := fun T ↦ ⟨T.1.1, T.1.2, T.2⟩
        invFun := fun W ↦ ⟨⟨W.1, W.2.1⟩, W.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hbij, natCard_subspace_disjoint S.2 1, one_mul, pow_one, Nat.cast_mul,
      qBinom_natCast]
  have hsplit : ∀ S T : Grassmann.Slice F V 1,
      @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _)
        ((u S - (M : ℝ)) * (u T - (M : ℝ))) 0 =
      (u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (u T) 0) -
        (M : ℝ) * u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 -
        (M : ℝ) * u T * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 +
        (M : ℝ) ^ 2 * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 :=
    fun S T ↦ by by_cases hd : Disjoint S.1 T.1 <;> simp [hd]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : ∑ S : Grassmann.Slice F V 1, ∑ T : Grassmann.Slice F V 1,
      u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (u T) 0 =
      ⟪u, Grassmann.disjOp F V 1 1 u⟫ := by
    rw [Grassmann.inner_space_eq]
    exact sum_congr rfl fun S _ ↦ by rw [Grassmann.disjOp_apply, ← Finset.mul_sum]
  have ht2 : ∑ S : Grassmann.Slice F V 1, ∑ T : Grassmann.Slice F V 1,
      (M : ℝ) * u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
      (q : ℝ) * (qBinom q (n - 1) 1 : ℝ) * (M : ℝ) *
        ((qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ)) := by
    have hrow : ∀ S : Grassmann.Slice F V 1, ∑ T : Grassmann.Slice F V 1,
        (M : ℝ) * u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
        (q : ℝ) * (qBinom q (n - 1) 1 : ℝ) * (M : ℝ) * u S := fun S ↦ by
      rw [← Finset.mul_sum, hcard1 S]; ring
    rw [sum_congr rfl fun S _ ↦ hrow S, ← Finset.mul_sum, hsum_u]
  have ht3 : ∑ S : Grassmann.Slice F V 1, ∑ T : Grassmann.Slice F V 1,
      (M : ℝ) * u T * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
      (q : ℝ) * (qBinom q (n - 1) 1 : ℝ) * (M : ℝ) *
        ((qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ)) := by
    rw [Finset.sum_comm]
    have hsymm : ∀ T S : Grassmann.Slice F V 1,
        @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
          @ite ℝ (Disjoint T.1 S.1) (Classical.propDecidable _) (1 : ℝ) 0 := fun T S ↦ by
      by_cases hd : Disjoint S.1 T.1
      · simp [hd, hd.symm]
      · have hnd : ¬ Disjoint T.1 S.1 := fun h ↦ hd h.symm
        simp [hd, hnd]
    simp_rw [hsymm]; exact ht2
  have ht4 : ∑ S : Grassmann.Slice F V 1, ∑ T : Grassmann.Slice F V 1,
      (M : ℝ) ^ 2 * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
      (q : ℝ) * (qBinom q n 1 : ℝ) * (qBinom q (n - 1) 1 : ℝ) * (M : ℝ) ^ 2 := by
    have hrow : ∀ S : Grassmann.Slice F V 1, ∑ T : Grassmann.Slice F V 1,
        (M : ℝ) ^ 2 * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
        (q : ℝ) * (qBinom q (n - 1) 1 : ℝ) * (M : ℝ) ^ 2 := fun S ↦ by
      rw [← Finset.mul_sum, hcard1 S]; ring
    rw [sum_congr rfl fun S _ ↦ hrow S, Finset.sum_const, Finset.card_univ,
      Grassmann.card_slice, nsmul_eq_mul, qBinom_natCast]; ring
  have hM_eq : (M : ℝ) = (qBinom q (n - 2) (k - 2) : ℝ) := qBinom_natCast _ _ _
  rw [ht1, ht2, ht3, ht4, hM_eq, shanF_def, shanG_def]
  simp only [one_pow, pow_one, show n - 1 - 1 = n - 2 from rfl, show k - 1 - 1 = k - 2 from rfl]
  ring

private lemma inclOpAdj_const_one_apply {k : ℕ} (hk : 1 ≤ k) (c : ℝ)
    (S : Grassmann.Slice F V 1) :
    Grassmann.inclOpAdj F V 1 k (WithLp.toLp 2 fun _ ↦ c) S =
      (qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) : ℝ) * c := by
  classical
  rw [Grassmann.inclOpAdj_apply]
  change (∑ A : Grassmann.Slice F V k, if S.1 ≤ A.1 then c else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hbij : {A : Grassmann.Slice F V k // S.1 ≤ A.1} ≃
      {A : Submodule F V // S.1 ≤ A ∧ A ≤ (⊤ : Submodule F V) ∧
        Module.finrank F A = Module.finrank F S.1 + (k - 1)} :=
    { toFun := fun A ↦ ⟨A.1.1, A.2, le_top, by rw [A.1.2, S.2]; omega⟩
      invFun := fun A ↦ ⟨⟨A.1, by rw [A.2.2.2, S.2]; omega⟩, A.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hbij,
    Submodule.natCard_le_and_le_and_finrank_eq (le_top : S.1 ≤ ⊤) (k - 1), finrank_top, S.2,
    qBinom_natCast]

private lemma sum_range_two_add_zero_sub {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 2 ≤ k)
    (f : ℕ → M) (hf : ∀ i ∈ Ico 2 (k + 1), f i = 0) :
    ∑ i ∈ range (k + 1), f i = f 0 + f 1 := by
  rw [← Finset.sum_range_add_sum_Ico f (by omega : 2 ≤ k + 1), Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_eq_zero hf, add_zero]

private lemma franklTokushige_const_contra {ℱ : Set (Submodule F V)} {k M : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) (hF_pos : 0 < Nat.card ℱ)
    (hF_lt : Nat.card ℱ < qBinom (Nat.card F) (Module.finrank F V) k)
    (h : Grassmann.Space F V k) (hh : h = Grassmann.sliceIndicator k ℱ)
    (p : ℕ → Grassmann.Space F V k) (hp_sum : ∑ i ∈ range (k + 1), p i = h)
    (hp0_mem : p 0 ∈ Grassmann.inclSubspace F V k 0)
    (hp1_mem : p 1 ∈ Grassmann.harmonicSubspace F V k 1)
    (hp_tail : ∀ i ∈ Ico 2 (k + 1), p i = 0)
    (hu_const : ∀ S : Grassmann.Slice F V 1, Grassmann.inclOpAdj F V 1 k h S = (M : ℝ)) :
    False := by
  set q := Nat.card F
  set n := Module.finrank F V
  set B := qBinom q (n - 1) (k - 1)
  have hsum_p_01 : h = p 0 + p 1 := hp_sum.symm.trans (sum_range_two_add_zero_sub hk p hp_tail)
  have hu_split : Grassmann.inclOpAdj F V 1 k h =
      Grassmann.inclOpAdj F V 1 k (p 0) + Grassmann.inclOpAdj F V 1 k (p 1) := by
    rw [hsum_p_01, map_add]
  obtain ⟨c₀, hc₀⟩ := Grassmann.mem_inclSubspace_zero_iff.mp hp0_mem
  have hp0_eq : p 0 = WithLp.toLp 2 fun _ ↦ c₀ := by ext A; exact hc₀ A
  have h_incl_p0 : ∀ S : Grassmann.Slice F V 1,
      Grassmann.inclOpAdj F V 1 k (p 0) S = (B : ℝ) * c₀ :=
    fun S ↦ by rw [hp0_eq, inclOpAdj_const_one_apply (by omega) c₀ S, ← qBinom_natCast]
  have h_incl_p1_const : ∀ S : Grassmann.Slice F V 1,
      Grassmann.inclOpAdj F V 1 k (p 1) S = (M : ℝ) - (B : ℝ) * c₀ := fun S ↦ by
    have hS := congrArg (fun v : Grassmann.Space F V 1 ↦ v S) hu_split
    rw [PiLp.add_apply, hu_const S, h_incl_p0 S] at hS; linarith only [hS]
  have h01_p1 : Grassmann.inclOpAdj F V 0 1 (Grassmann.inclOpAdj F V 1 k (p 1)) = 0 := by
    rw [Grassmann.inclOpAdj_comp_inclOpAdj F V (Nat.zero_le 1)]
    have hker0 : Grassmann.inclOpAdj F V 0 k (p 1) = 0 := by
      rw [Grassmann.harmonicSubspace_succ] at hp1_mem
      have hmem : p 1 ∈ (Grassmann.inclSubspace F V k 0)ᗮ := hp1_mem.2
      rw [Grassmann.orthogonal_inclSubspace_eq_ker_inclOpAdj] at hmem
      exact LinearMap.mem_ker.mp hmem
    rw [hker0, smul_zero]
  have hqn1_pos : (0 : ℝ) < (qBinom q n 1 : ℝ) := by
    rw [← qBinom_natCast]; exact_mod_cast Nat.qBinom_pos q (by omega : 1 ≤ n)
  have hc1_zero : (M : ℝ) - (B : ℝ) * c₀ = 0 := by
    have h0 := congrArg
      (fun v : Grassmann.Space F V 0 ↦ v ⟨⊥, finrank_bot F V⟩) h01_p1
    rw [Grassmann.inclOpAdj_apply] at h0
    simp only [bot_le, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] at h0
    have hsum_c : ∑ S : Grassmann.Slice F V 1, Grassmann.inclOpAdj F V 1 k (p 1) S =
        (qBinom q n 1 : ℝ) * ((M : ℝ) - (B : ℝ) * c₀) := by
      rw [Finset.sum_congr rfl fun S _ ↦ h_incl_p1_const S, Finset.sum_const, Finset.card_univ,
        Grassmann.card_slice, nsmul_eq_mul, qBinom_natCast]
    rw [hsum_c] at h0; exact (mul_eq_zero.mp h0).resolve_left hqn1_pos.ne'
  have hp1_zero : p 1 = 0 := by
    have hp1_ker : Grassmann.inclOpAdj F V 1 k (p 1) = 0 := by
      ext S; rw [h_incl_p1_const S, hc1_zero]; rfl
    have hmem : p 1 ∈ Grassmann.inclSubspace F V k 1 ⊓ (Grassmann.inclSubspace F V k 1)ᗮ := by
      refine ⟨Grassmann.harmonicSubspace_le_inclSubspace k 1 hp1_mem, ?_⟩
      rw [Grassmann.orthogonal_inclSubspace_eq_ker_inclOpAdj]
      exact LinearMap.mem_ker.mpr hp1_ker
    rwa [Submodule.inf_orthogonal_eq_bot] at hmem
  have hh_const : ∀ A : Grassmann.Slice F V k, h A = c₀ := fun A ↦ by
    rw [hsum_p_01, hp1_zero, add_zero, hc₀ A]
  have : Finite V := Module.finite_of_finite F
  obtain ⟨⟨A, hAF⟩⟩ := (Nat.card_pos_iff.mp hF_pos).1
  have h1 : h ⟨A, hℱ A hAF⟩ = 1 := by simp [hh, hAF]
  have h_not_all : ¬ ∀ S : Grassmann.Slice F V k, S.1 ∈ ℱ := by
    intro hall
    have hle : Nat.card (Grassmann.Slice F V k) ≤ Nat.card ℱ :=
      Nat.card_le_card_of_injective (fun S : Grassmann.Slice F V k ↦ (⟨S.1, hall S⟩ : ↥ℱ))
        (fun _ _ heq ↦ by injection heq with hval; exact Subtype.ext hval)
    rw [Grassmann.natCard_slice] at hle
    exact Nat.not_le_of_lt hF_lt hle
  push Not at h_not_all; obtain ⟨S₀, hS₀⟩ := h_not_all
  have h0 : h S₀ = 0 := by simp [hh, hS₀]
  have hcontra := (hh_const ⟨A, hℱ A hAF⟩).trans (hh_const S₀).symm
  rw [h1, h0] at hcontra; norm_num at hcontra

private lemma franklTokushige_core {ℱ : Set (Submodule F V)} {k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂)
    (hmin : qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2) ≤ Submodule.minDegreeAt F ℱ 1) :
    Submodule.minDegreeAt F ℱ 1 = qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2) ∧
      ∃ E : Submodule F V, Module.finrank F E = 1 ∧
        ℱ = {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} := by
  set q := Nat.card F
  set n := Module.finrank F V
  set M := qBinom q (n - 2) (k - 2)
  set B := qBinom q (n - 1) (k - 1)
  set N := qBinom q n k
  have hM_eq : (M : ℝ) = (qBinom q (n - 2) (k - 2) : ℝ) := qBinom_natCast _ _ _
  have hB_eq : (B : ℝ) = (qBinom q (n - 1) (k - 1) : ℝ) := qBinom_natCast _ _ _
  have hN_eq : (N : ℝ) = (qBinom q n k : ℝ) := qBinom_natCast _ _ _
  have hq : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqb_pos : ∀ a b, b ≤ a → (0 : ℝ) < (qBinom q a b : ℝ) := fun a b hab ↦ by
    rw [← qBinom_natCast]; exact_mod_cast Nat.qBinom_pos q hab
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.qBinom_pos q (by omega : k ≤ n)
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast Nat.qBinom_pos q (by omega : k - 2 ≤ n - 2)
  have hqk1_pos : (0 : ℝ) < (qBinom q k 1 : ℝ) := hqb_pos k 1 (by omega)
  have hqn1_pos : (0 : ℝ) < (qBinom q n 1 : ℝ) := hqb_pos n 1 (by omega)
  have hqnm1_pos : (0 : ℝ) < (qBinom q (n - 1) 1 : ℝ) := hqb_pos (n - 1) 1 (by omega)
  have hqkm1_pos : (0 : ℝ) < (qBinom q (k - 1) 1 : ℝ) := hqb_pos (k - 1) 1 (by omega)
  obtain ⟨h, hh⟩ : ∃ h : Grassmann.Space F V k, h = Grassmann.sliceIndicator k ℱ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → Grassmann.Space F V k, p = fun i ↦ Grassmann.harmonicProj k i h :=
    ⟨_, rfl⟩
  have hp_apply : ∀ i, p i = Grassmann.harmonicProj k i h := fun i ↦ congrFun hp i
  obtain ⟨u, hu⟩ : ∃ u : Grassmann.Space F V 1, u = Grassmann.inclOpAdj F V 1 k h := ⟨_, rfl⟩
  have hquad : ∑ i ∈ range (k + 1),
      (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
        (qBinom q (n - k - i) (k - i) : ℝ) * ‖p i‖ ^ 2 = 0 := by
    have h0 := Grassmann.inner_sliceIndicator_kneserOp_eq_zero (F := F) (V := V) (k := k) hInt
    rw [← hh, Grassmann.inner_kneserOp_eq_sum_harmonicProj] at h0
    simp_rw [← hp_apply] at h0
    have hmul := congrArg ((q : ℝ) ^ (-((k * k : ℕ) : ℤ)) * ·) h0
    rw [mul_zero, Finset.mul_sum] at hmul; rw [← hmul]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hz : (q : ℝ) ^ (-((k * k : ℕ) : ℤ)) * (q : ℝ) ^ (k * (k - i) + i.choose 2) =
        (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) := by
      rw [← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne']; congr 1; zify [hik]; ring
    calc (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
            (qBinom q (n - k - i) (k - i) : ℝ) * ‖p i‖ ^ 2
        = ((-1 : ℝ) ^ i * ((q : ℝ) ^ (-((k * k : ℕ) : ℤ)) *
            (q : ℝ) ^ (k * (k - i) + i.choose 2)) *
            (qBinom q (n - k - i) (k - i) : ℝ)) * ‖p i‖ ^ 2 := by rw [hz]
      _ = _ := by ring
  have hnorm : ∑ i ∈ range (k + 1), ‖p i‖ ^ 2 = (Nat.card ℱ : ℝ) := by
    rw [hp, ← Grassmann.norm_sq_eq_sum_harmonicProj, hh, Grassmann.norm_sq_sliceIndicator hℱ]
  have hp0 : ‖p 0‖ ^ 2 = (Nat.card ℱ : ℝ) ^ 2 / (N : ℝ) := by
    rw [hp, Grassmann.norm_sq_harmonicProj_zero (by omega), hh, Grassmann.sum_sliceIndicator hℱ,
      hN_eq]
  have hcomb : ∑ i ∈ range (k + 1), shanA q n k 1 i * ‖p i‖ ^ 2 =
      shanC q n k 1 * (Nat.card ℱ : ℝ) := by
    have hsum : ∑ i ∈ range (k + 1), shanA q n k 1 i * ‖p i‖ ^ 2 =
        shanC q n k 1 * (∑ i ∈ range (k + 1), ‖p i‖ ^ 2) +
          ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
            (qBinom q (n - k - i) (k - i) : ℝ) * ‖p i‖ ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [shanA_def, shanC_def]; ring
    rw [hsum, hnorm, hquad, add_zero]
  have htail_pos : ∀ i ∈ Ico 2 (k + 1), 0 < shanA q n k 1 i := fun i hi ↦ by
    have hi2 : 2 ≤ i := (mem_Ico.mp hi).1
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_Ico.mp hi).2
    obtain ⟨hle1, hlt2⟩ := lemma_l200_chain (d := 1) hq le_rfl hi2 hik hkn
    have hlt := hle1.trans_lt hlt2
    have hmag_nonneg : 0 ≤ (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
        (qBinom q (n - k - i) (k - i) : ℝ) :=
      mul_nonneg (zpow_nonneg hqpos.le _) (by rw [← qBinom_natCast]; exact Nat.cast_nonneg _)
    rw [shanA_def]
    rcases neg_one_pow_eq_or ℝ i with hpos | hneg
    · rw [hpos, one_mul]; linarith
    · rw [hneg, neg_one_mul]; linarith
  have ha1_neg : shanA q n k 1 1 < 0 := shanA_one_neg hq le_rfl (by omega) (by omega)
  have hb1_neg : shanB q n k 1 1 < 0 := shanB_one_neg hq le_rfl (by omega) (by omega)
  let r : ℝ := shanB q n k 1 1 / shanA q n k 1 1
  have hr_pos : 0 < r := div_pos_of_neg_of_neg hb1_neg ha1_neg
  let tail : ℝ := ∑ i ∈ Ico 2 (k + 1), shanA q n k 1 i * ‖p i‖ ^ 2
  have htail_nonneg : 0 ≤ tail :=
    sum_nonneg fun i hi ↦ mul_nonneg (htail_pos i hi).le (sq_nonneg _)
  have hp1_elim : shanB q n k 1 1 * ‖p 1‖ ^ 2 =
      -(shanA q n k 1 0 * shanB q n k 1 1 / shanA q n k 1 1) * ‖p 0‖ ^ 2 +
        (shanC q n k 1 * shanB q n k 1 1 / shanA q n k 1 1) * (Nat.card ℱ : ℝ) - r * tail := by
    have hsplit : range (k + 1) = insert 0 (insert 1 (Ico 2 (k + 1))) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hsplit, sum_insert (by simp), sum_insert (by simp)] at hcomb
    dsimp only [r, tail]
    have hmul := congrArg (fun x ↦ shanB q n k 1 1 / shanA q n k 1 1 * x) hcomb
    field_simp [ha1_neg.ne] at hmul ⊢
    linarith only [hmul]
  have hB_N : (qBinom q k 1 : ℝ) * (N : ℝ) = (qBinom q n 1 : ℝ) * (B : ℝ) := by
    rw [hN_eq, hB_eq]; exact qBinom_one_mul_eq_real (q := q) (a := n) (b := k) hq
      (by omega) (by omega)
  have hB_M : (qBinom q (k - 1) 1 : ℝ) * (B : ℝ) = (qBinom q (n - 1) 1 : ℝ) * (M : ℝ) := by
    rw [hB_eq, hM_eq]
    have h1 := qBinom_one_mul_eq_real (q := q) (a := n - 1) (b := k - 1) hq (by omega) (by omega)
    rwa [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega] at h1
  have hdisj_u : ⟪u, Grassmann.disjOp F V 1 1 u⟫ =
      shanB q n k 1 0 * ‖p 0‖ ^ 2 + shanB q n k 1 1 * ‖p 1‖ ^ 2 := by
    rw [Grassmann.inner_disjOp_self_eq_sum_norm_sq_inclOpAdj, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hc0 : Nat.choose 0 2 = 0 := rfl
    have hc1 : Nat.choose 1 2 = 0 := rfl
    simp only [pow_zero, hc0, one_mul, pow_one, hc1, neg_mul, Grassmann.inclOpAdj_self_eq_id]
    have h01 : ‖Grassmann.inclOpAdj F V 0 1 u‖ ^ 2 =
        (qBinom q k 1 : ℝ) ^ 2 * (N : ℝ) * ‖p 0‖ ^ 2 := by
      rw [hu, Grassmann.inclOpAdj_comp_inclOpAdj F V (Nat.zero_le 1), Nat.sub_zero, Nat.sub_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Grassmann.norm_sq_inclOpAdj_eq_sum_harmonicProj (by omega) (Nat.zero_le k) h,
        Finset.sum_range_one]
      simp only [zero_mul, pow_zero, Nat.sub_zero, qBinom_self, one_mul, ← hp_apply 0, hN_eq]
      ring
    have hu_norm : ‖u‖ ^ 2 = (qBinom q k 1 : ℝ) * (B : ℝ) * ‖p 0‖ ^ 2 +
        (q : ℝ) ^ (k - 1) * (qBinom q (n - 2) (k - 1) : ℝ) * ‖p 1‖ ^ 2 := by
      rw [hu, Grassmann.norm_sq_inclOpAdj_eq_sum_harmonicProj (by omega) (by omega : 1 ≤ k) h,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [zero_mul, pow_zero, Nat.sub_zero, one_mul, mul_one, qBinom_self, ← hp_apply 0,
        ← hp_apply 1, hB_eq]
      rw [show Nat.card F = q from rfl, show Module.finrank F V = n from rfl,
        qBinom_symm (q : ℝ) (by omega : 1 ≤ k), show n - 1 - 1 = n - 2 by omega]
    have hn1_succ : (qBinom q n 1 : ℝ) - 1 = (q : ℝ) * (qBinom q (n - 1) 1 : ℝ) := by
      have hs := qBinom_one_right_succ' (q : ℝ) (n - 1)
      rw [show n - 1 + 1 = n by omega] at hs
      linarith only [hs]
    have hb0 : shanB q n k 1 0 =
        (q : ℝ) * (qBinom q k 1 : ℝ) * (qBinom q (n - 1) 1 : ℝ) * (B : ℝ) := by
      have hc1' : Nat.choose 1 2 = 0 := rfl
      rw [shanB_def, hB_eq]
      simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero, zero_add, hc1',
        Nat.cast_one, one_pow, zpow_one, Nat.sub_zero]
    have hb1 : shanB q n k 1 1 = -((q : ℝ) ^ (k - 1) * (qBinom q (n - 2) (k - 1) : ℝ)) := by
      have hc2 : Nat.choose 2 2 = 1 := rfl
      have hexp : (k : ℤ) * 1 + ((1 : ℤ) - 1) ^ 2 - (Nat.choose 2 2 : ℤ) =
          ((k - 1 : ℕ) : ℤ) := by rw [hc2]; omega
      rw [shanB_def]; simp only [pow_one, Nat.cast_one, Nat.sub_self, qBinom_zero_right]
      rw [hexp, zpow_natCast, show n - 1 - 1 = n - 2 from rfl]; ring
    rw [h01, hu_norm, hb0, hb1]
    linear_combination (‖p 0‖ ^ 2 * (qBinom q k 1 : ℝ)) * hB_N +
      (‖p 0‖ ^ 2 * (qBinom q k 1 : ℝ) * (B : ℝ)) * hn1_succ
  have hu_ge : ∀ S : Grassmann.Slice F V 1, (M : ℝ) ≤ u S := fun S ↦ by
    rw [hu, hh, Grassmann.inclOpAdj_sliceIndicator_apply hℱ S]
    exact_mod_cast hmin.trans (Submodule.minDegreeAt_le_subspaceDeg ℱ S.2)
  have hdeg_nonneg : 0 ≤ ∑ S : Grassmann.Slice F V 1, ∑ T : Grassmann.Slice F V 1,
      @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _)
        ((u S - (M : ℝ)) * (u T - (M : ℝ))) 0 :=
    sum_nonneg fun S _ ↦ sum_nonneg fun T _ ↦ by
      by_cases hd : Disjoint S.1 T.1
      · simp only [hd, ↓reduceIte]
        exact mul_nonneg (sub_nonneg.mpr (hu_ge S)) (sub_nonneg.mpr (hu_ge T))
      · simp [hd]
  have hc1 := lemma_c1_elim (q := q) (n := n) (k := k) (d := 1) hq le_rfl (by omega) (by omega)
  have hc2 := lemma_c2_elim (q := q) (n := n) (k := k) (d := 1) hq le_rfl (by omega) (by omega)
  have hc1_simp : (shanB q n k 1 0 - shanA q n k 1 0 * shanB q n k 1 1 / shanA q n k 1 1) /
      (N : ℝ) = (q : ℝ) * (qBinom q k 1 : ℝ) * (qBinom q (k - 1) 1 : ℝ) := by
    rw [hc1, ← hB_eq, one_pow, pow_one, pow_sub_one_eq_qBinom_one_mul hq (k - 1),
      pow_sub_one_eq_qBinom_one_mul hq n, pow_sub_one_eq_qBinom_one_mul hq k,
      pow_sub_one_eq_qBinom_one_mul hq (n - 1)]
    field_simp [hq1_ne, hqk1_pos.ne', hqnm1_pos.ne', hNpos.ne']
    linear_combination -hB_N
  have hc2_simp : shanF q n k 1 - shanC q n k 1 * shanB q n k 1 1 / shanA q n k 1 1 =
      (q : ℝ) * ((qBinom q k 1 : ℝ) * (qBinom q (n - 1) 1 : ℝ) +
        (qBinom q (k - 1) 1 : ℝ) * (qBinom q n 1 : ℝ)) * (M : ℝ) := by
    have hnum_split : 2 * (q : ℝ) ^ (k + n - 1) - (q : ℝ) ^ n - (q : ℝ) ^ (n - 1) -
        (q : ℝ) ^ k - (q : ℝ) ^ (k - 1) + 2 =
        ((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - 1) - 1) +
          ((q : ℝ) ^ (k - 1) - 1) * ((q : ℝ) ^ n - 1) := by
      have hp1 : (q : ℝ) ^ k * (q : ℝ) ^ (n - 1) = (q : ℝ) ^ (k + n - 1) := by
        rw [← pow_add, show k + (n - 1) = k + n - 1 by omega]
      have hp2 : (q : ℝ) ^ (k - 1) * (q : ℝ) ^ n = (q : ℝ) ^ (k + n - 1) := by
        rw [← pow_add, show k - 1 + n = k + n - 1 by omega]
      linear_combination -hp1 - hp2
    rw [hc2, one_pow, pow_one, show n - 1 - 1 = n - 2 from rfl,
      show k - 1 - 1 = k - 2 from rfl, ← hM_eq, hnum_split,
      pow_sub_one_eq_qBinom_one_mul hq (k - 1), pow_sub_one_eq_qBinom_one_mul hq n,
      pow_sub_one_eq_qBinom_one_mul hq k, pow_sub_one_eq_qBinom_one_mul hq (n - 1)]
    field_simp [hq1_ne, hqk1_pos.ne', hqnm1_pos.ne']
  have hfactor : 0 ≤ (q : ℝ) *
      ((qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) - (qBinom q n 1 : ℝ) * (M : ℝ)) *
      ((qBinom q (k - 1) 1 : ℝ) * (Nat.card ℱ : ℝ) - (qBinom q (n - 1) 1 : ℝ) * (M : ℝ)) -
      r * tail := by
    have hquad_exp := grassmann_disj_quad_expand_one hℱ
    dsimp only at hquad_exp
    rw [← hh, ← hu, show Nat.card F = q from rfl,
      show Module.finrank F V = n from rfl] at hquad_exp
    have hr0 := hdeg_nonneg
    rw [hquad_exp, hdisj_u, hp1_elim, hp0] at hr0
    have hg_eq : shanG q n k 1 =
        (q : ℝ) * (qBinom q n 1 : ℝ) * (qBinom q (n - 1) 1 : ℝ) * (M : ℝ) ^ 2 := by
      rw [shanG_def, one_pow, pow_one, show n - 1 - 1 = n - 2 from rfl,
        show k - 1 - 1 = k - 2 from rfl, hM_eq]
    have halg : (shanB q n k 1 0 + -(shanA q n k 1 0 * shanB q n k 1 1 / shanA q n k 1 1)) *
        ((Nat.card ℱ : ℝ) ^ 2 / (N : ℝ)) =
        (q : ℝ) * (qBinom q k 1 : ℝ) * (qBinom q (k - 1) 1 : ℝ) * (Nat.card ℱ : ℝ) ^ 2 := by
      rw [← sub_eq_add_neg, mul_div_left_comm, hc1_simp]; ring
    have hfull : shanB q n k 1 0 * ((Nat.card ℱ : ℝ) ^ 2 / (N : ℝ)) +
        (-(shanA q n k 1 0 * shanB q n k 1 1 / shanA q n k 1 1) *
            ((Nat.card ℱ : ℝ) ^ 2 / (N : ℝ)) +
          shanC q n k 1 * shanB q n k 1 1 / shanA q n k 1 1 * (Nat.card ℱ : ℝ) - r * tail) -
        shanF q n k 1 * (Nat.card ℱ : ℝ) + shanG q n k 1 =
        (q : ℝ) * ((qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) - (qBinom q n 1 : ℝ) * (M : ℝ)) *
          ((qBinom q (k - 1) 1 : ℝ) * (Nat.card ℱ : ℝ) - (qBinom q (n - 1) 1 : ℝ) * (M : ℝ)) -
          r * tail := by
      linear_combination halg - (Nat.card ℱ : ℝ) * hc2_simp + hg_eq
    rwa [hfull] at hr0
  have hEKR : Nat.card ℱ ≤ B := hsieh_subspace_ekr_le (by omega) hkn hℱ hInt
  have hEKR_lin : (qBinom q (k - 1) 1 : ℝ) * (Nat.card ℱ : ℝ) ≤
      (qBinom q (n - 1) 1 : ℝ) * (M : ℝ) := by
    rw [← hB_M]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hEKR) hqkm1_pos.le
  have hdc_real : (qBinom q n 1 : ℝ) * (M : ℝ) ≤
      (qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) := by
    have hdc := Submodule.minDegreeAt_mul_qBinom_le_natCard_mul_qBinom (d := 1) hℱ
    have hm1 := (Nat.mul_le_mul_right (qBinom q n 1) hmin).trans hdc
    rw [mul_comm M] at hm1
    rw [← qBinom_natCast, ← qBinom_natCast]; exact_mod_cast hm1
  have hprod_eq_zero :
      ((qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) - (qBinom q n 1 : ℝ) * (M : ℝ)) *
        ((qBinom q (k - 1) 1 : ℝ) * (Nat.card ℱ : ℝ) -
          (qBinom q (n - 1) 1 : ℝ) * (M : ℝ)) = 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdc_real) (sub_nonpos.mpr hEKR_lin)
    have h1q := mul_nonpos_of_nonneg_of_nonpos hqpos.le h1
    rw [mul_assoc] at hfactor
    have h2 : 0 ≤ r * tail := mul_nonneg hr_pos.le htail_nonneg
    have hqprod : (q : ℝ) *
        (((qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) - (qBinom q n 1 : ℝ) * (M : ℝ)) *
          ((qBinom q (k - 1) 1 : ℝ) * (Nat.card ℱ : ℝ) -
            (qBinom q (n - 1) 1 : ℝ) * (M : ℝ))) = 0 := by linarith only [hfactor, h1q, h2]
    exact (mul_eq_zero.mp hqprod).resolve_left hqpos.ne'
  rcases mul_eq_zero.mp hprod_eq_zero with hdc_eq | hekr_eq
  · have htail_zero : tail = 0 := by
      have hf0 := hfactor; rw [hdc_eq, mul_zero, zero_mul, zero_sub] at hf0
      have hle : r * tail ≤ 0 := by linarith only [hf0]
      exact le_antisymm (by nlinarith only [hle, hr_pos]) htail_nonneg
    have hp_tail_zero : ∀ i ∈ Ico 2 (k + 1), p i = 0 := fun i hi ↦ by
      have hterm0 := (sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (htail_pos j hj).le (sq_nonneg _)).mp htail_zero i hi
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hterm0).resolve_left (htail_pos i hi).ne'))
    have hsum_u : ∑ S : Grassmann.Slice F V 1, u S =
        (qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) := by
      have h1 : ∑ S : Grassmann.Slice F V 1, u S =
          ∑ S : Grassmann.Slice F V 1, (Submodule.subspaceDeg ℱ S.1 : ℝ) :=
        sum_congr rfl fun S _ ↦ by rw [hu, hh, Grassmann.inclOpAdj_sliceIndicator_apply hℱ S]
      rw [h1, ← qBinom_natCast]; exact_mod_cast Submodule.sum_subspaceDeg_slice (d := 1) hℱ
    have hu_const : ∀ S : Grassmann.Slice F V 1, u S = (M : ℝ) := fun S ↦ by
      have hsum_dc : ∑ T : Grassmann.Slice F V 1, u T = (qBinom q n 1 : ℝ) * (M : ℝ) := by
        rw [hsum_u]; linarith only [hdc_eq]
      have hsum_diff : ∑ T : Grassmann.Slice F V 1, (u T - (M : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_dc, Finset.sum_const, Finset.card_univ,
          Grassmann.card_slice, show Nat.card F = q from rfl,
          show Module.finrank F V = n from rfl, nsmul_eq_mul, qBinom_natCast q n 1, sub_self]
      linarith only [(sum_eq_zero_iff_of_nonneg fun T _ ↦
        sub_nonneg.mpr (hu_ge T)).mp hsum_diff S (mem_univ S)]
    have hF_pos : 0 < Nat.card ℱ := by
      have hpos : (0 : ℝ) < (qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) := by
        rw [show (qBinom q k 1 : ℝ) * (Nat.card ℱ : ℝ) = (qBinom q n 1 : ℝ) * (M : ℝ) by
          linarith only [hdc_eq]]
        exact mul_pos hqn1_pos hMpos
      exact_mod_cast pos_of_mul_pos_right hpos hqk1_pos.le
    have hF_lt_N : Nat.card ℱ < N := by
      refine hEKR.trans_lt ?_
      have hsub := qBinom_sub_pred q (v := n) (a := k) (by omega) (by omega)
      have hpos : 0 < q ^ k * qBinom q (n - 1) k :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.qBinom_pos q (by omega : k ≤ n - 1))
      omega
    have hp0_mem : p 0 ∈ Grassmann.inclSubspace F V k 0 := by
      rw [hp_apply 0]
      exact Grassmann.harmonicSubspace_le_inclSubspace k 0 (Grassmann.harmonicProj_mem k 0 h)
    have hp1_mem : p 1 ∈ Grassmann.harmonicSubspace F V k 1 := by
      rw [hp_apply 1]; exact Grassmann.harmonicProj_mem k 1 h
    exact False.elim (franklTokushige_const_contra hk hkn hℱ hF_pos hF_lt_N h hh p
      (by rw [hp]; exact Grassmann.sum_harmonicProj_eq k h) hp0_mem hp1_mem hp_tail_zero
      (fun S ↦ by rw [← hu]; exact hu_const S))
  · have hF_eq_B : Nat.card ℱ = B := by
      have h1 : (qBinom q (k - 1) 1 : ℝ) * (Nat.card ℱ : ℝ) =
          (qBinom q (k - 1) 1 : ℝ) * (B : ℝ) := by
        rw [hB_M]; linarith only [hekr_eq]
      exact_mod_cast mul_left_cancel₀ hqkm1_pos.ne' h1
    obtain ⟨E, hE, rfl⟩ := (hsieh_subspace_ekr_eq_iff (by omega) hkn hℱ hInt).mp hF_eq_B
    exact ⟨minDegreeAt_pointStar_one hE hk hkn, E, hE, rfl⟩

private lemma minDegreeAt_empty_eq_zero {d : ℕ} (hd : d ≤ Module.finrank F V) :
    Submodule.minDegreeAt F (∅ : Set (Submodule F V)) d = 0 := by
  obtain ⟨S, -, hS⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (by simpa using hd)
  apply Nat.eq_zero_of_le_zero
  exact (Submodule.minDegreeAt_le_subspaceDeg _ hS).trans_eq (by simp [Submodule.subspaceDeg_def])

omit [Finite F] in
private lemma eq_pointStar_of_finrank_one_nonempty_intersecting {ℱ : Set (Submodule F V)}
    {E : Submodule F V} (hE_mem : E ∈ ℱ) (hℱ : ∀ A ∈ ℱ, Module.finrank F A = 1)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    ℱ = {A : Submodule F V | Module.finrank F A = 1 ∧ E ≤ A} := by
  have hE : Module.finrank F E = 1 := hℱ E hE_mem
  ext A; simp only [Set.mem_ofPred]; constructor
  · intro hA; refine ⟨hℱ A hA, ?_⟩; by_contra hnot
    exact hInt A hA E hE_mem (Submodule.disjoint_of_finrank_eq_one_of_not_le hE hnot)
  · rintro ⟨hA1, hEA⟩
    exact (Submodule.eq_of_le_of_finrank_eq hEA (by rw [hE, hA1])) ▸ hE_mem

/-- **Frankl–Tokushige `d = 1` Subspace Degree Erdős–Ko–Rado Upper Bound**: for `1 ≤ k` and
`2 * k + 1 ≤ Module.finrank F V`, any pairwise non-disjoint family `ℱ` of `k`-dimensional
subspaces of `V` satisfies
`Submodule.minDegreeAt F ℱ 1 ≤ qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2)` for `2 ≤ k`
and `Submodule.minDegreeAt F ℱ 1 = 0` for `k = 1`. -/
theorem franklTokushige_subspace_deg_one_le {ℱ : Set (Submodule F V)} {k : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    Submodule.minDegreeAt F ℱ 1 ≤
      if 2 ≤ k then qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2) else 0 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [show ¬ 2 ≤ 1 by decide, ↓reduceIte, nonpos_iff_eq_zero]
    rcases ℱ.eq_empty_or_nonempty with rfl | ⟨E, hE_mem⟩
    · exact minDegreeAt_empty_eq_zero (by omega)
    · rw [eq_pointStar_of_finrank_one_nonempty_intersecting hE_mem hℱ hInt]
      exact minDegreeAt_pointStar_one_eq_zero (hℱ E hE_mem) (by omega)
  · have hk2' : 2 ≤ k := hk2
    simp only [hk2', ↓reduceIte]; by_contra! hgt
    obtain ⟨heq, -⟩ := franklTokushige_core hk2' hkn hℱ hInt hgt.le; omega

/-- Real Gaussian binomial form of the Frankl–Tokushige `d = 1` subspace degree Erdős–Ko–Rado
upper bound for `1 ≤ k` and `2 * k + 1 ≤ Module.finrank F V`. -/
theorem franklTokushige_subspace_deg_one_qBinomReal_le {ℱ : Set (Submodule F V)} {k : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    (Submodule.minDegreeAt F ℱ 1 : ℝ) ≤
      qBinomReal (Nat.card F : ℝ) ((Module.finrank F V : ℝ) - 2) ((k : ℤ) - 2) := by
  have hle := franklTokushige_subspace_deg_one_le hk hkn hℱ hInt
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [show ¬ 2 ≤ 1 by decide, ↓reduceIte, nonpos_iff_eq_zero] at hle
    rw [hle, Int.ofNat_one, qBinomReal_of_neg _ _ (by decide : (1 : ℤ) - 2 < 0), Nat.cast_zero]
  · have hk2' : 2 ≤ k := hk2
    have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
    simp only [hk2', ↓reduceIte] at hle
    rw [show (Module.finrank F V : ℝ) - 2 = ((Module.finrank F V - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 ≤ Module.finrank F V)]; norm_num,
      show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega, qBinomReal_nat hq2, ← qBinom_natCast]
    exact_mod_cast hle

/-- **Frankl–Tokushige `d = 1` Subspace Degree Equality Characterization (sharp repaired
statement)**: for `1 ≤ k` and `2 * k + 1 ≤ Module.finrank F V`, a pairwise non-disjoint family `ℱ`
of `k`-dimensional subspaces attains the `d = 1` degree bound if and only if either
`k = 1 ∧ ℱ = ∅` or `ℱ` is the point star of some `1`-dimensional subspace `E ≤ V`. -/
theorem franklTokushige_subspace_deg_one_eq_iff {ℱ : Set (Submodule F V)} {k : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    Submodule.minDegreeAt F ℱ 1 =
        (if 2 ≤ k then qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2) else 0) ↔
      (k = 1 ∧ ℱ = ∅) ∨
        ∃ E : Submodule F V, Module.finrank F E = 1 ∧
          ℱ = {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rcases ℱ.eq_empty_or_nonempty with rfl | ⟨E, hE_mem⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨E, hℱ E hE_mem,
          eq_pointStar_of_finrank_one_nonempty_intersecting hE_mem hℱ hInt⟩
    · have hk2' : 2 ≤ k := hk2
      simp only [hk2', ↓reduceIte] at heq
      exact Or.inr (franklTokushige_core hk2' hkn hℱ hInt heq.ge).2
  · rintro (⟨rfl, rfl⟩ | ⟨E, hE, rfl⟩)
    · simp only [show ¬ 2 ≤ 1 by decide, ↓reduceIte]
      exact minDegreeAt_empty_eq_zero (by omega)
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · simp only [show ¬ 2 ≤ 1 by decide, ↓reduceIte]
        exact minDegreeAt_pointStar_one_eq_zero hE (by omega)
      · have hk2' : 2 ≤ k := hk2
        simp only [hk2', ↓reduceIte]; exact minDegreeAt_pointStar_one hE hk2' hkn

/-- Real Gaussian binomial form of the sharp repaired Frankl–Tokushige `d = 1` subspace degree
equality characterization for `1 ≤ k` and `2 * k + 1 ≤ Module.finrank F V`. -/
theorem franklTokushige_subspace_deg_one_qBinomReal_eq_iff {ℱ : Set (Submodule F V)} {k : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    (Submodule.minDegreeAt F ℱ 1 : ℝ) =
        qBinomReal (Nat.card F : ℝ) ((Module.finrank F V : ℝ) - 2) ((k : ℤ) - 2) ↔
      (k = 1 ∧ ℱ = ∅) ∨
        ∃ E : Submodule F V, Module.finrank F E = 1 ∧
          ℱ = {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} := by
  rw [← franklTokushige_subspace_deg_one_eq_iff hk hkn hℱ hInt]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Int.ofNat_one, qBinomReal_of_neg _ _ (by decide : (1 : ℤ) - 2 < 0)]
    simp
  · have hk2' : 2 ≤ k := hk2
    have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
    simp only [hk2', ↓reduceIte]
    rw [show (Module.finrank F V : ℝ) - 2 = ((Module.finrank F V - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 ≤ Module.finrank F V)]; norm_num,
      show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega, qBinomReal_nat hq2, ← qBinom_natCast,
      Nat.cast_inj]

/-- Classical Frankl–Tokushige `d = 1` subspace degree equality characterization for `2 ≤ k` and
`2 * k + 1 ≤ Module.finrank F V`: equality holds if and only if `ℱ` is the point star of some
`1`-dimensional subspace `E ≤ V`. -/
theorem franklTokushige_subspace_deg_one_eq_iff_of_two_le {ℱ : Set (Submodule F V)} {k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    Submodule.minDegreeAt F ℱ 1 = qBinom (Nat.card F) (Module.finrank F V - 2) (k - 2) ↔
      ∃ E : Submodule F V, Module.finrank F E = 1 ∧
        ℱ = {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} := by
  have heq := franklTokushige_subspace_deg_one_eq_iff (by omega : 1 ≤ k) hkn hℱ hInt
  simp only [hk, ↓reduceIte] at heq
  simpa [show k ≠ 1 by omega] using heq

end FiniteSubspaces

/-- Counterexample on `Fin 3 → ZMod 2` at `k = 1` showing that the empty family `∅` is a
`1`-uniform pairwise non-disjoint family attaining the `d = 1` Gaussian binomial bound
$\binom{3 - 2}{1 - 2}_2 = 0$, yet is not the point star of any `1`-dimensional subspace. -/
theorem franklTokushige_subspace_deg_one_counterexample_k_one :
    2 * 1 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) ∧
      (∀ A ∈ (∅ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))),
        Module.finrank (ZMod 2) A = 1) ∧
      (∀ A₁ ∈ (∅ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))),
        ∀ A₂ ∈ (∅ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))), ¬ Disjoint A₁ A₂) ∧
      Submodule.minDegreeAt (ZMod 2) (∅ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) 1 = 0 ∧
      (Submodule.minDegreeAt (ZMod 2)
          (∅ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) 1 : ℝ) =
        qBinomReal (Nat.card (ZMod 2) : ℝ)
          ((Module.finrank (ZMod 2) (Fin 3 → ZMod 2) : ℝ) - 2) ((1 : ℤ) - 2) ∧
      ¬ ∃ E : Submodule (ZMod 2) (Fin 3 → ZMod 2),
        Module.finrank (ZMod 2) E = 1 ∧
          (∅ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) =
            {A : Submodule (ZMod 2) (Fin 3 → ZMod 2) |
              Module.finrank (ZMod 2) A = 1 ∧ E ≤ A} := by
  have hfin : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hzero : Submodule.minDegreeAt (ZMod 2)
      (∅ : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) 1 = 0 :=
    minDegreeAt_empty_eq_zero (by omega)
  refine ⟨by omega, by simp, by simp, hzero, ?_, ?_⟩
  · rw [hzero, qBinomReal_of_neg _ _ (by decide : (1 : ℤ) - 2 < 0), Nat.cast_zero]
  · rintro ⟨E, hE, hEq⟩
    have hmem : E ∈ ({A : Submodule (ZMod 2) (Fin 3 → ZMod 2) |
        Module.finrank (ZMod 2) A = 1 ∧ E ≤ A} : Set _) := ⟨hE, le_rfl⟩
    rw [← hEq] at hmem
    exact hmem

end Papers.arxiv_2411_17985

end
