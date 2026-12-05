module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Tasbihi, Frank R. Kschischang, "On
   Binary Shadow Codes", arXiv:2408.09287 (v1), https://arxiv.org/abs/2408.09287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2408_09287.ShadowCodeBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shadow Codes of Degree at Most 1 and Theorem 4

This module formalizes Section 4 of Amir Tasbihi and Frank R. Kschischang,
*"On Binary Shadow Codes"* (`arXiv:2408.09287v1`).

## Main declarations

1. **Degree-$\le 1$ basic polynomial sets and complement closure** (Eqs. (14)–(15)):
   - `degreeOneBasicSet`:
     $\mathcal{B}_1 = \{x - \lambda : \lambda \in F \setminus \mathcal{E}\} \cup \{\alpha\}$.
   - `isBasicPolynomialSet_degreeOneBasicSet`: validity for a primitive element $\alpha \in F$,
     cardinality $k = q - |\mathcal{E}| + 1$, and total degree
     $d_{\mathcal{B}_1} = q - |\mathcal{E}|$.
   - `allOnes_mem_degreeOneShadowCode`: inclusion of the all-ones word $\bm{1}$ and closure under
     bitwise complement $c \mapsto c + \bm{1}$.
   - `degreeOneDeltaFormula`, `degreeOne_shadowDelta_eq`, `degreeOne_minDist_ge`: Eq. (15).
2. **Cubic polynomial $S(n, k)$, Cardano root $k_0(n)$, and Theorem 4**:
   - `shadowCubicS`: Eq. (16), $S(n, k) = k^3 + (n - 6)k^2 + (10 - 2n)k + (2n - 5 - n^2)$.
   - `degreeOneDeltaFormula_pos_iff_shadowCubicS_neg`: $\Delta_1(n, k) > 0 \iff S(n, k) < 0$.
   - `shadowCubicS_endpoints_and_exists_root`, `existsUnique_pos_root_shadowCubicS`, and
     `shadowRootK0`: unique positive real root $k_0(n) \in (0, n)$ for $n \ge 3$, with
     `shadowCubicS_neg_iff_lt_shadowRootK0` ($S(n, k) < 0 \iff k < k_0(n)$ for $k \ge 0$) and
     `sqrt_add_half_lt_shadowRootK0` ($\sqrt{n} + 0.5 < k_0(n)$).
   - `cardanoXi`, `cardanoOmegaRadicand`, `cardanoOmegaComplex`: Cardano parameters $\xi(n)$ and
     $\omega(n) \in \mathbb{C}$ (Eqs. (17)–(19)), depressed-cubic reduction
     `shadowCubicS_depressed_eq`, complex Cardano algebraic relation
     `cardanoXi_sq_sub_cardanoOmegaComplex_sq`, complex cube-root representation
     `exists_cube_roots_eq_shadowRootK0` (valid for all $n \ge 3$ even when $\omega(n) \notin
     \mathbb{R}$), and real `Real.cardanoRoot` formula `shadowCardanoRoot` on $3 \le n \le 13$.
   - `thm_k_sqrt_n` and `thm_k_sqrt_n_shadowCode`: **Theorem 4** both analytically for
     $\Delta_1(n, k)$ and directly on `binaryShadowCode ℰ (degreeOneBasicSet ℰ α)`.
3. **Concrete Non-Vacuity Witness**: `nonvacuity_degreeOne_zmod7` over $\mathbb{F}_7$.

## Source correspondence
- Section 4 (`main.tex` lines 392–471), Eqs. (14)–(19), Theorem 4 (`thm:k sqrt n`),
  `arXiv:2408.09287v1`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2408_09287

/-! ### 1. Degree-$\le 1$ Basic Set $\mathcal{B}_1$, Complement Closure, and Equation (15) -/

/-- **Equation (14)**: The basic polynomial set
$\mathcal{B}_1 = \{X - C \lambda : \lambda \in F \setminus \mathcal{E}\} \cup \{C \alpha\}$
of a shadow code of degree at most $1$. -/
def degreeOneBasicSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℰ : Finset F) (α : F) : Finset F[X] :=
  insert (C α) ((Finset.univ \ ℰ).image fun a : F ↦ X - C a)

theorem degreeOneBasicSet_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℰ : Finset F) (α : F) :
    degreeOneBasicSet ℰ α = insert (C α) ((Finset.univ \ ℰ).image fun a : F ↦ X - C a) := by
  rfl

/-- For any primitive element $\alpha \in F$, $\mathcal{B}_1 = \mathrm{degreeOneBasicSet}\,
\mathcal{E}\,\alpha$ is a valid basic polynomial set (`IsBasicPolynomialSet`) of cardinality
$k = q - |\mathcal{E}| + 1$ and total degree $d_{\mathcal{B}_1} = q - |\mathcal{E}|$
(Section 4, lines 403–417). -/
theorem isBasicPolynomialSet_degreeOneBasicSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℰ : Finset F) {α : F} (hα : IsFieldPrimitiveElement α) :
    IsBasicPolynomialSet ℰ (degreeOneBasicSet ℰ α) ∧
      (degreeOneBasicSet ℰ α).card = Fintype.card F - ℰ.card + 1 ∧
      basicTotalDegree (degreeOneBasicSet ℰ α) = Fintype.card F - ℰ.card := by
  classical
  have hα0 : α ≠ 0 := hα.ne_zero
  set L := (Finset.univ \ ℰ).image fun a : F ↦ X - C a
  have hCα_notMem : C α ∉ L := by
    rw [mem_image]
    rintro ⟨a, _, heq⟩
    have := congrArg natDegree heq
    rw [natDegree_X_sub_C, natDegree_C] at this
    exact absurd this (by decide)
  have hL_inj : Function.Injective (fun a : F ↦ (X - C a : F[X])) := fun a₁ a₂ h ↦ by
    have := congrArg (fun p : F[X] ↦ p.coeff 0) h
    simpa using this
  have hdiff_card : (Finset.univ \ ℰ).card = Fintype.card F - ℰ.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ℰ), Finset.card_univ]
  have hL_card : L.card = Fintype.card F - ℰ.card := by
    rw [card_image_of_injective _ hL_inj, hdiff_card]
  have hcard : (degreeOneBasicSet ℰ α).card = Fintype.card F - ℰ.card + 1 := by
    rw [degreeOneBasicSet, card_insert_of_notMem hCα_notMem, hL_card]
  have hbasic : IsBasicPolynomialSet ℰ (degreeOneBasicSet ℰ α) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP
      rw [SetLike.mem_coe, mem_nonVanishingSubmonoid_iff]
      intro β hβ
      rcases mem_insert.mp hP with rfl | hPL
      · simpa using hα0
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hPL
        rw [eval_sub, eval_X, eval_C, sub_ne_zero]
        intro heq; subst heq
        exact (mem_sdiff.mp ha).2 hβ
    · intro P hP hpos
      rcases mem_insert.mp hP with rfl | hPL
      · simp at hpos
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hPL
        exact ⟨monic_X_sub_C a, irreducible_X_sub_C a⟩
    · intro P₁ hP₁ P₂ hP₂ hd₁ hd₂
      rcases mem_insert.mp hP₁ with rfl | hPL₁
      · rcases mem_insert.mp hP₂ with rfl | hPL₂
        · rfl
        · obtain ⟨a, _, rfl⟩ := mem_image.mp hPL₂; simp at hd₂
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hPL₁; simp at hd₁
    · intro P hP hd
      rcases mem_insert.mp hP with rfl | hPL
      · exact ⟨α, hα, rfl⟩
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hPL; simp at hd
  have htot : basicTotalDegree (degreeOneBasicSet ℰ α) = Fintype.card F - ℰ.card := by
    have hne : ∀ P ∈ degreeOneBasicSet ℰ α, P ≠ 0 := fun P hP ↦ by
      rcases mem_insert.mp hP with rfl | hPL
      · exact C_ne_zero.mpr hα0
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hPL
        exact (monic_X_sub_C a).ne_zero
    rw [basicTotalDegree_eq_sum hne, degreeOneBasicSet, sum_insert hCα_notMem, natDegree_C,
      zero_add, sum_image (fun a _ b _ h ↦ hL_inj h)]
    simp [hdiff_card]
  exact ⟨hbasic, hcard, htot⟩

/-- Inclusion of $C \alpha \in \mathcal{B}_1$ (with $\alpha$ a non-square, in particular any
primitive element when $\mathrm{char}(F) \ne 2$) implies that the all-ones word belongs to
$C(\mathcal{E}, \mathcal{B}_1)$, and therefore the bitwise complement $c + \bm{1}$ of every
codeword $c \in C(\mathcal{E}, \mathcal{B}_1)$ is a codeword (Section 4, lines 407–410). -/
theorem allOnes_mem_degreeOneShadowCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℰ : Finset F) {α : F} (hαns : ¬ IsSquare α) :
    (fun _ : ℰ ↦ (1 : ZMod 2)) ∈ binaryShadowCode ℰ (degreeOneBasicSet ℰ α) ∧
      ∀ c ∈ binaryShadowCode ℰ (degreeOneBasicSet ℰ α),
        (c + fun _ : ℰ ↦ (1 : ZMod 2)) ∈ binaryShadowCode ℰ (degreeOneBasicSet ℰ α) := by
  have hev : shadowEval ℰ (C α) = fun _ : ℰ ↦ (1 : ZMod 2) := by
    ext β; simp [shadowEval_apply, lgVal_eq_one_iff.mpr hαns]
  have hmem : (fun _ : ℰ ↦ (1 : ZMod 2)) ∈ binaryShadowCode ℰ (degreeOneBasicSet ℰ α) := by
    rw [binaryShadowCode_def]
    exact hev ▸ Submodule.subset_span ⟨C α, mem_insert_self _ _, rfl⟩
  exact ⟨hmem, fun _ hc ↦ Submodule.add_mem _ hc hmem⟩

/-- Closed-form function $\Delta_1(n, k) = \frac{n - k + 1}{2} - \frac{\sqrt{n + k - 1}}{2}(k - 2)$
for the distance bound of an $(n, k)$ shadow code of degree at most $1$ (Eq. (15)). -/
def degreeOneDeltaFormula (n k : ℝ) : ℝ :=
  (n - k + 1) / 2 - Real.sqrt (n + k - 1) / 2 * (k - 2)

theorem degreeOneDeltaFormula_def (n k : ℝ) :
    degreeOneDeltaFormula n k = (n - k + 1) / 2 - Real.sqrt (n + k - 1) / 2 * (k - 2) := by rfl

/-- **Equation (15)**: For a shadow code of degree at most $1$
with $n = |\mathcal{E}|$ and $k = |\mathcal{B}_1| = q - n + 1$,
$\Delta(\mathcal{E}, \mathcal{B}_1) = \frac{n - k + 1}{2} - \frac{\sqrt{n + k - 1}}{2}(k - 2)$. -/
theorem degreeOne_shadowDelta_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℰ : Finset F) {α : F} (hα : IsFieldPrimitiveElement α) :
    let n : ℝ := ℰ.card
    let k : ℝ := (degreeOneBasicSet ℰ α).card
    shadowDelta ℰ (degreeOneBasicSet ℰ α) = degreeOneDeltaFormula n k := by
  obtain ⟨_, hcard, htot⟩ := isBasicPolynomialSet_degreeOneBasicSet ℰ hα
  have hle : ℰ.card ≤ Fintype.card F := card_le_univ ℰ
  intro n k
  have hk_eq : k = (Fintype.card F : ℝ) - n + 1 := by
    dsimp only [k, n]
    rw [hcard, Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
  have htot_eq : (basicTotalDegree (degreeOneBasicSet ℰ α) : ℝ) = k - 1 := by
    rw [htot, Nat.cast_sub hle]
    linarith
  have hq_eq : (Fintype.card F : ℝ) = n + k - 1 := by linarith
  rw [shadowDelta_def, degreeOneDeltaFormula, htot_eq, hq_eq]
  ring

/-- **Equation (15) minimum-distance bound**: For any nonempty
evaluation set $\mathcal{E} \subseteq F$ over a finite field $F$ of odd characteristic and any
primitive element $\alpha \in F$,
$\mathrm{d}_{\min}(C(\mathcal{E}, \mathcal{B}_1)) \ge \Delta(\mathcal{E}, \mathcal{B}_1) =
\frac{n - k + 1}{2} - \frac{\sqrt{n + k - 1}}{2}(k - 2)$. -/
theorem degreeOne_minDist_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} (hℰ : ℰ.Nonempty) {α : F}
    (hα : IsFieldPrimitiveElement α) :
    let C₁ := binaryShadowCode ℰ (degreeOneBasicSet ℰ α)
    degreeOneDeltaFormula (ℰ.card : ℝ) ((degreeOneBasicSet ℰ α).card : ℝ) ≤
      (Set.hammingMinDist (C₁ : Set (ℰ → ZMod 2)) : ℝ) := by
  have hbasic := (isBasicPolynomialSet_degreeOneBasicSet ℰ hα).1
  have hne : binaryShadowCode ℰ (degreeOneBasicSet ℰ α) ≠ ⊥ := by
    intro hbot
    obtain ⟨η, hη⟩ := hℰ
    have h1 := (allOnes_mem_degreeOneShadowCode ℰ (hα.not_isSquare hchar)).1
    rw [hbot, Submodule.mem_bot] at h1
    have := congrFun h1 ⟨η, hη⟩
    exact one_ne_zero this
  rw [← degreeOne_shadowDelta_eq ℰ hα]
  exact thm_shadow_code_minDist_ge hchar hℰ hbasic hne

/-! ### 2. Cubic $S(n, k)$, Root $k_0(n)$, Cardano Parameters, and Theorem 4 (`thm:k sqrt n`) -/

/-- **Equation (16)**: The cubic polynomial
$S(n, k) = k^3 + (n - 6)k^2 + (10 - 2n)k + (2n - 5 - n^2)$ from the proof of Theorem 4. -/
def shadowCubicS (n k : ℝ) : ℝ :=
  k ^ 3 + (n - 6) * k ^ 2 + (10 - 2 * n) * k + (2 * n - 5 - n ^ 2)

theorem shadowCubicS_def (n k : ℝ) :
    shadowCubicS n k = k ^ 3 + (n - 6) * k ^ 2 + (10 - 2 * n) * k + (2 * n - 5 - n ^ 2) := by
  rfl

/-- Fundamental algebraic identity connecting $\Delta_1(n, k)$ and $S(n, k)$:
$(n - k + 1)^2 - (n + k - 1)(k - 2)^2 = -S(n, k)$. -/
theorem sq_sub_mul_sq_eq_neg_shadowCubicS (n k : ℝ) :
    (n - k + 1) ^ 2 - (n + k - 1) * (k - 2) ^ 2 = -shadowCubicS n k := by
  unfold shadowCubicS; ring

private lemma shadowCubicS_neg_of_le_two {n k : ℝ} (hn : 3 ≤ n) (hk0 : 0 ≤ k) (hk2 : k ≤ 2) :
    shadowCubicS n k < 0 := by
  have hid : -shadowCubicS n k =
      (n - 3) ^ 2 + (n - 3) * ((2 - k) * k + 4) +
        ((2 - k) * (1 / 2 - k) ^ 2 + 7 / 4 * (2 - k) + 4) := by
    unfold shadowCubicS; ring
  have h1 : 0 ≤ (n - 3) * ((2 - k) * k + 4) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 ≤ (2 - k) * (1 / 2 - k) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

private lemma strictMonoOn_shadowCubicS_Ici_two {n : ℝ} (hn : 3 ≤ n) :
    StrictMonoOn (shadowCubicS n) (Set.Ici 2) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [Set.mem_Ici] at hk₁ hk₂
  have hdiff : shadowCubicS n k₂ - shadowCubicS n k₁ =
      (k₂ - k₁) * ((k₁ - 2) ^ 2 + (k₁ - 2) * (k₂ - 2) + (k₂ - 2) ^ 2 +
        n * ((k₁ - 2) + (k₂ - 2)) + (2 * n - 2)) := by
    unfold shadowCubicS; ring
  have hpos_fac : 0 < (k₁ - 2) ^ 2 + (k₁ - 2) * (k₂ - 2) + (k₂ - 2) ^ 2 +
      n * ((k₁ - 2) + (k₂ - 2)) + (2 * n - 2) := by
    have hmul : 0 ≤ (k₁ - 2) * (k₂ - 2) := mul_nonneg (by linarith) (by linarith)
    have hnsum : 0 ≤ n * ((k₁ - 2) + (k₂ - 2)) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (k₁ - 2), sq_nonneg (k₂ - 2)]
  have hsub_pos : 0 < shadowCubicS n k₂ - shadowCubicS n k₁ := by
    rw [hdiff]
    exact mul_pos (by linarith) hpos_fac
  linarith

/-- Equivalence from the proof of Theorem 4 (lines 437–439): for $n \ge 3$ and
$0 \le k \le n + 1$, $\Delta_1(n, k) > 0 \iff S(n, k) < 0$. -/
theorem degreeOneDeltaFormula_pos_iff_shadowCubicS_neg {n k : ℝ} (hn : 3 ≤ n) (hk0 : 0 ≤ k)
    (hkn : k ≤ n + 1) :
    0 < degreeOneDeltaFormula n k ↔ shadowCubicS n k < 0 := by
  have hnk_pos : 0 < n + k - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (n + k - 1) := Real.sqrt_pos.mpr hnk_pos
  have hsq : Real.sqrt (n + k - 1) ^ 2 = n + k - 1 := Real.sq_sqrt hnk_pos.le
  have hdiff : ((n - k + 1) / 2 - Real.sqrt (n + k - 1) / 2 * (k - 2)) *
      ((n - k + 1) / 2 + Real.sqrt (n + k - 1) / 2 * (k - 2)) =
      -shadowCubicS n k / 4 := by
    calc ((n - k + 1) / 2 - Real.sqrt (n + k - 1) / 2 * (k - 2)) *
          ((n - k + 1) / 2 + Real.sqrt (n + k - 1) / 2 * (k - 2))
        = ((n - k + 1) ^ 2 - Real.sqrt (n + k - 1) ^ 2 * (k - 2) ^ 2) / 4 := by ring
      _ = ((n - k + 1) ^ 2 - (n + k - 1) * (k - 2) ^ 2) / 4 := by rw [hsq]
      _ = -shadowCubicS n k / 4 := by rw [sq_sub_mul_sq_eq_neg_shadowCubicS]
  unfold degreeOneDeltaFormula
  by_cases hk2 : k < 2
  · have hΔ_pos : 0 < (n - k + 1) / 2 - Real.sqrt (n + k - 1) / 2 * (k - 2) := by nlinarith
    exact ⟨fun _ ↦ shadowCubicS_neg_of_le_two hn hk0 hk2.le, fun _ ↦ hΔ_pos⟩
  · push Not at hk2
    have hsum_pos : 0 < (n - k + 1) / 2 + Real.sqrt (n + k - 1) / 2 * (k - 2) := by
      rcases eq_or_lt_of_le hk2 with rfl | hgt
      · linarith
      · have : 0 < Real.sqrt (n + k - 1) / 2 * (k - 2) := mul_pos (by linarith) (by linarith)
        linarith
    constructor
    · intro hpos
      have hmul_pos : 0 < -shadowCubicS n k / 4 := hdiff ▸ mul_pos hpos hsum_pos
      linarith
    · intro hneg
      have hmul_pos : 0 < ((n - k + 1) / 2 - Real.sqrt (n + k - 1) / 2 * (k - 2)) *
          ((n - k + 1) / 2 + Real.sqrt (n + k - 1) / 2 * (k - 2)) := by
        rw [hdiff]; linarith
      exact (pos_iff_pos_of_mul_pos hmul_pos).mpr hsum_pos

/-- Endpoint signs and existence of a positive real root $k_0(n) \in (0, n)$ of $S(n, k) = 0$ for
$n \ge 3$ (proof of Theorem 4, lines 440–441). -/
theorem shadowCubicS_endpoints_and_exists_root {n : ℝ} (hn : 3 ≤ n) :
    shadowCubicS n 0 < 0 ∧ 0 < shadowCubicS n n ∧
      ∃ k₀ : ℝ, 0 < k₀ ∧ k₀ < n ∧ shadowCubicS n k₀ = 0 := by
  have h0 : shadowCubicS n 0 < 0 := shadowCubicS_neg_of_le_two hn le_rfl (by norm_num)
  have hn_pos : 0 < shadowCubicS n n := by
    have : shadowCubicS n n = (n - 1) ^ 2 * (2 * n - 5) := by unfold shadowCubicS; ring
    rw [this]; nlinarith
  have hcont : ContinuousOn (fun k : ℝ ↦ shadowCubicS n k) (Set.Icc 0 n) := by
    unfold shadowCubicS; fun_prop
  have hivt : (0 : ℝ) ∈ (fun k : ℝ ↦ shadowCubicS n k) '' Set.Ioo 0 n :=
    intermediate_value_Ioo (by linarith) hcont (Set.mem_Ioo.mpr ⟨h0, hn_pos⟩)
  obtain ⟨k₀, ⟨hk₀_pos, hk₀_lt⟩, hk₀_eq⟩ := hivt
  exact ⟨h0, hn_pos, k₀, hk₀_pos, hk₀_lt, hk₀_eq⟩

/-- For every $n \ge 3$, $S(n, k) = 0$ has a **unique** positive real root $k_0(n) > 0$, which lies
in $(2, n)$. -/
theorem existsUnique_pos_root_shadowCubicS {n : ℝ} (hn : 3 ≤ n) :
    ∃! k₀ : ℝ, 0 < k₀ ∧ shadowCubicS n k₀ = 0 := by
  obtain ⟨_, _, k₀, hk₀_pos, _, hk₀_eq⟩ := shadowCubicS_endpoints_and_exists_root hn
  refine ⟨k₀, ⟨hk₀_pos, hk₀_eq⟩, fun k ⟨hk_pos, hk_eq⟩ ↦ ?_⟩
  have hk₀_gt2 : 2 < k₀ := by
    by_contra hle
    exact (shadowCubicS_neg_of_le_two hn hk₀_pos.le (not_lt.mp hle)).ne hk₀_eq
  have hk_gt2 : 2 < k := by
    by_contra hle
    exact (shadowCubicS_neg_of_le_two hn hk_pos.le (not_lt.mp hle)).ne hk_eq
  exact (strictMonoOn_shadowCubicS_Ici_two hn).injOn hk_gt2.le hk₀_gt2.le (hk_eq.trans hk₀_eq.symm)

/-- The unique positive real zero $k_0(n)$ of $S(n, k)$ for $n \ge 3$ (Section 4, lines 441–458;
totalized to $0$ for $n < 3$). -/
def shadowRootK0 (n : ℝ) : ℝ :=
  if hn : 3 ≤ n then (existsUnique_pos_root_shadowCubicS hn).choose else 0

theorem shadowRootK0_def (n : ℝ) :
    shadowRootK0 n =
      if hn : 3 ≤ n then (existsUnique_pos_root_shadowCubicS hn).choose else 0 := by rfl

/-- Defining properties of $k_0(n)$ (`shadowRootK0 n`) for $n \ge 3$: $2 < k_0(n) < n$ and
$S(n, k_0(n)) = 0$. -/
theorem shadowRootK0_spec {n : ℝ} (hn : 3 ≤ n) :
    2 < shadowRootK0 n ∧ shadowRootK0 n < n ∧ shadowCubicS n (shadowRootK0 n) = 0 := by
  have hspec : 0 < shadowRootK0 n ∧ shadowCubicS n (shadowRootK0 n) = 0 := by
    rw [shadowRootK0, dite_eq_left hn]
    exact (existsUnique_pos_root_shadowCubicS hn).choose_spec.1
  have hgt2 : 2 < shadowRootK0 n := by
    by_contra hle
    exact (shadowCubicS_neg_of_le_two hn hspec.1.le (not_lt.mp hle)).ne hspec.2
  have hn_pos : 0 < shadowCubicS n n := (shadowCubicS_endpoints_and_exists_root hn).2.1
  have hlt_n : shadowRootK0 n < n := by
    by_contra hge
    have hle_S : shadowCubicS n n ≤ shadowCubicS n (shadowRootK0 n) :=
      (strictMonoOn_shadowCubicS_Ici_two hn).monotoneOn
        (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr hgt2.le) (not_lt.mp hge)
    linarith [hspec.2, hle_S, hn_pos]
  exact ⟨hgt2, hlt_n, hspec.2⟩

/-- Exact sign characterization on $[0, \infty)$ from the proof of Theorem 4 (line 458): for
$n \ge 3$ and $k \ge 0$, $S(n, k) < 0 \iff k < k_0(n)$. -/
theorem shadowCubicS_neg_iff_lt_shadowRootK0 {n k : ℝ} (hn : 3 ≤ n) (hk0 : 0 ≤ k) :
    shadowCubicS n k < 0 ↔ k < shadowRootK0 n := by
  obtain ⟨hgt2, _, hroot⟩ := shadowRootK0_spec hn
  by_cases hk2 : k ≤ 2
  · exact ⟨fun _ ↦ lt_of_le_of_lt hk2 hgt2, fun _ ↦ shadowCubicS_neg_of_le_two hn hk0 hk2⟩
  · push Not at hk2
    rw [← hroot]
    exact (strictMonoOn_shadowCubicS_Ici_two hn).lt_iff_lt hk2.le hgt2.le

/-- **Equation (18)**: Cardano parameter $\xi(n) = \frac{-2n^3 + 45n^2 - 72n + 27}{54}$. -/
def cardanoXi (n : ℝ) : ℝ :=
  (-2 * n ^ 3 + 45 * n ^ 2 - 72 * n + 27) / 54

theorem cardanoXi_def (n : ℝ) :
    cardanoXi n = (-2 * n ^ 3 + 45 * n ^ 2 - 72 * n + 27) / 54 := by rfl

/-- Radicand $-12n^3 + 177n^2 - 174n - 15$ inside $\omega(n)$ (Eq. (19)). -/
def cardanoOmegaRadicand (n : ℝ) : ℝ :=
  -12 * n ^ 3 + 177 * n ^ 2 - 174 * n - 15

theorem cardanoOmegaRadicand_def (n : ℝ) :
    cardanoOmegaRadicand n = -12 * n ^ 3 + 177 * n ^ 2 - 174 * n - 15 := by rfl

/-- **Equation (19)**: Complex-valued Cardano parameter
$\omega(n) = \frac{(n - 1)\sqrt{-12n^3 + 177n^2 - 174n - 15}}{18} \in \mathbb{C}$ (Section 4,
lines 455–458: *"Note that although $\omega(n)$ might assume complex values, $k_0(n)$ is a
positive real number"*). -/
def cardanoOmegaComplex (n : ℝ) : ℂ :=
  ((n : ℂ) - 1) * ((cardanoOmegaRadicand n : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) / 18

theorem cardanoOmegaComplex_def (n : ℝ) :
    cardanoOmegaComplex n =
      ((n : ℂ) - 1) * ((cardanoOmegaRadicand n : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) / 18 := by rfl

/-- Depressed-cubic reduction for Eqs. (17)–(19): substituting $k = y - \frac{n - 6}{3}$ into
$S(n, k)$ yields `Real.depressedCubic (-(n^2 - 6n + 6)/3) (-2 * cardanoXi n) y`. -/
theorem shadowCubicS_depressed_eq (n y : ℝ) :
    shadowCubicS n (y - (n - 6) / 3) =
      Real.depressedCubic (-((n ^ 2 - 6 * n + 6) / 3)) (-2 * cardanoXi n) y := by
  rw [Real.depressedCubic_def]
  unfold shadowCubicS cardanoXi
  ring

/-- Complex Cardano identity relating $\xi(n)$ and $\omega(n)$:
$\xi(n)^2 - \omega(n)^2 = \left(\frac{n^2 - 6n + 6}{9}\right)^3$. -/
theorem cardanoXi_sq_sub_cardanoOmegaComplex_sq (n : ℝ) :
    (cardanoXi n : ℂ) ^ 2 - (cardanoOmegaComplex n) ^ 2 =
      (((n : ℂ) ^ 2 - 6 * (n : ℂ) + 6) / 9) ^ 3 := by
  have hsq_half : ((cardanoOmegaRadicand n : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 =
      (cardanoOmegaRadicand n : ℂ) := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  unfold cardanoOmegaComplex
  rw [div_pow, mul_pow, hsq_half]
  unfold cardanoXi cardanoOmegaRadicand
  push_cast
  ring

/-- **Equation (17) over $\mathbb{C}$ for all $n \ge 3$**: Even when
$\omega(n) \in \mathbb{C} \setminus \mathbb{R}$ ($n \ge 14$), there exist complex cube roots
$u, v \in \mathbb{C}$ of $\xi(n) + \omega(n)$ and $\xi(n) - \omega(n)$ with paired product
$u v = \frac{n^2 - 6n + 6}{9}$ such that the unique positive real zero $k_0(n)$ (`shadowRootK0 n`)
equals $u + v - \frac{n - 6}{3}$. -/
theorem exists_cube_roots_eq_shadowRootK0 {n : ℝ} (hn : 3 ≤ n) :
    ∃ u v : ℂ,
      u ^ 3 = (cardanoXi n : ℂ) + cardanoOmegaComplex n ∧
      v ^ 3 = (cardanoXi n : ℂ) - cardanoOmegaComplex n ∧
      u * v = ((n : ℂ) ^ 2 - 6 * (n : ℂ) + 6) / 9 ∧
      (shadowRootK0 n : ℂ) = u + v - ((n : ℂ) - 6) / 3 := by
  have hroot := (shadowRootK0_spec hn).2.2
  set yR : ℝ := shadowRootK0 n + (n - 6) / 3
  have hyR : Real.depressedCubic (-((n ^ 2 - 6 * n + 6) / 3)) (-2 * cardanoXi n) yR = 0 := by
    rw [← shadowCubicS_depressed_eq]
    convert hroot using 2
    dsimp only [yR]; ring
  rw [Real.depressedCubic_def] at hyR
  set y : ℂ := (yR : ℂ)
  set A : ℂ := ((n : ℂ) ^ 2 - 6 * (n : ℂ) + 6) / 9
  have hy_eq : y ^ 3 - 3 * A * y = 2 * (cardanoXi n : ℂ) := by
    have hC : ((yR ^ 3 + -((n ^ 2 - 6 * n + 6) / 3) * yR + -2 * cardanoXi n : ℝ) : ℂ) = 0 := by
      exact_mod_cast hyR
    dsimp only [y, A]
    push_cast at hC ⊢
    linear_combination hC
  set d : ℂ := (y ^ 2 - 4 * A) ^ ((1 / 2 : ℝ) : ℂ)
  have hd_sq : d ^ 2 = y ^ 2 - 4 * A := by
    dsimp only [d]
    rw [← Complex.cpow_nat_mul]
    norm_num
  set u₀ : ℂ := (y + d) / 2
  set v₀ : ℂ := (y - d) / 2
  have huv_sum : u₀ + v₀ = y := by dsimp only [u₀, v₀]; ring
  have huv_mul : u₀ * v₀ = A := by
    calc u₀ * v₀ = (y ^ 2 - d ^ 2) / 4 := by dsimp only [u₀, v₀]; ring
      _ = A := by rw [hd_sq]; ring
  have huv_cubes : u₀ ^ 3 + v₀ ^ 3 = 2 * (cardanoXi n : ℂ) := by
    calc u₀ ^ 3 + v₀ ^ 3 = (u₀ + v₀) ^ 3 - 3 * (u₀ * v₀) * (u₀ + v₀) := by ring
      _ = y ^ 3 - 3 * A * y := by rw [huv_sum, huv_mul]
      _ = 2 * (cardanoXi n : ℂ) := hy_eq
  have hsq_eq : (u₀ ^ 3 - (cardanoXi n : ℂ)) ^ 2 = (cardanoOmegaComplex n) ^ 2 := by
    have hrel := cardanoXi_sq_sub_cardanoOmegaComplex_sq n
    have hA3 : A ^ 3 = (cardanoXi n : ℂ) ^ 2 - (cardanoOmegaComplex n) ^ 2 := hrel.symm
    have hprod3 : u₀ ^ 3 * v₀ ^ 3 = A ^ 3 := by rw [← mul_pow, huv_mul]
    have hv3 : v₀ ^ 3 = 2 * (cardanoXi n : ℂ) - u₀ ^ 3 := eq_sub_of_add_eq' huv_cubes
    calc
      (u₀ ^ 3 - (cardanoXi n : ℂ)) ^ 2
        = (cardanoXi n : ℂ) ^ 2 - u₀ ^ 3 * (2 * (cardanoXi n : ℂ) - u₀ ^ 3) := by ring
      _ = (cardanoXi n : ℂ) ^ 2 - u₀ ^ 3 * v₀ ^ 3 := by rw [← hv3]
      _ = (cardanoXi n : ℂ) ^ 2 - ((cardanoXi n : ℂ) ^ 2 - (cardanoOmegaComplex n) ^ 2) := by
          rw [hprod3, hA3]
      _ = (cardanoOmegaComplex n) ^ 2 := by ring
  have hk0_eq : (shadowRootK0 n : ℂ) = y - ((n : ℂ) - 6) / 3 := by
    dsimp only [y, yR]; push_cast; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
  · refine ⟨u₀, v₀, ?_, ?_, huv_mul, by rw [huv_sum, hk0_eq]⟩
    · linear_combination hpos
    · linear_combination huv_cubes - hpos
  · refine ⟨v₀, u₀, ?_, ?_, by rw [mul_comm, huv_mul], by rw [add_comm, huv_sum, hk0_eq]⟩
    · linear_combination huv_cubes - hneg
    · linear_combination hneg

/-- Canonical real Cardano root $k_0(n) = \mathrm{cardanoRoot}(p(n), q(n)) - \frac{n - 6}{3}$ of
Eq. (17) in the non-negative radicand regime (`0 ≤ cardanoOmegaRadicand n`, e.g.
$3 \le n \le 13$). -/
def shadowCardanoRoot (n : ℝ) : ℝ :=
  Real.cardanoRoot (-((n ^ 2 - 6 * n + 6) / 3)) (-2 * cardanoXi n) - (n - 6) / 3

theorem shadowCardanoRoot_def (n : ℝ) :
    shadowCardanoRoot n =
      Real.cardanoRoot (-((n ^ 2 - 6 * n + 6) / 3)) (-2 * cardanoXi n) - (n - 6) / 3 := by rfl

/-- When `0 ≤ cardanoOmegaRadicand n` (e.g. $3 \le n \le 13$), `shadowCardanoRoot n` is an exact
root of $S(n, k) = 0$ via Cardano's formula (Eq. (17)). -/
theorem shadowCubicS_shadowCardanoRoot {n : ℝ} (hrad : 0 ≤ cardanoOmegaRadicand n) :
    shadowCubicS n (shadowCardanoRoot n) = 0 := by
  unfold shadowCardanoRoot
  rw [shadowCubicS_depressed_eq]
  apply Real.depressedCubic_cardanoRoot
  rw [← Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos,
    Real.depressedCubicRadicand_def]
  have hid : (-2 * cardanoXi n) ^ 2 / 4 + (-((n ^ 2 - 6 * n + 6) / 3)) ^ 3 / 27 =
      (n - 1) ^ 2 * cardanoOmegaRadicand n / 324 := by
    unfold cardanoXi cardanoOmegaRadicand
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (sq_nonneg _) hrad) (by norm_num)

/-- **Theorem 4 (`thm:k sqrt n`, real-analytic form)**: For $n \ge 3$ and
$0 \le k \le \sqrt{n} + 1/2$, we have $S(n, k) < 0$ and $\Delta_1(n, k) > 0$. -/
theorem thm_k_sqrt_n {n k : ℝ} (hn : 3 ≤ n) (hk0 : 0 ≤ k) (hk : k ≤ Real.sqrt n + 1 / 2) :
    shadowCubicS n k < 0 ∧ 0 < degreeOneDeltaFormula n k := by
  set u := Real.sqrt n
  have hu_sq : u ^ 2 = n := Real.sq_sqrt (by linarith)
  have hu_ge : 3 / 2 < u := by
    have hlt : (3 / 2 : ℝ) ^ 2 < u ^ 2 := by rw [hu_sq]; norm_num; linarith
    nlinarith [Real.sqrt_nonneg n]
  have hkn : k ≤ n + 1 := by nlinarith
  have hΔ_pos : 0 < degreeOneDeltaFormula n k := by
    unfold degreeOneDeltaFormula
    by_cases hk2 : k ≤ 2
    · have hnk_nn : 0 ≤ Real.sqrt (n + k - 1) := Real.sqrt_nonneg _
      nlinarith
    · push Not at hk2
      have hsqrt_le : Real.sqrt (n + k - 1) ≤ Real.sqrt (u ^ 2 + u - 1 / 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsub_ge : u ^ 2 - u + 1 / 2 ≤ n - k + 1 := by linarith
      have hk2_le : k - 2 ≤ u - 3 / 2 := by linarith
      have hmul_le : Real.sqrt (n + k - 1) * (k - 2) ≤
          Real.sqrt (u ^ 2 + u - 1 / 2) * (u - 3 / 2) :=
        mul_le_mul hsqrt_le hk2_le (by linarith) (Real.sqrt_nonneg _)
      have hpoly_pos : (u ^ 2 + u - 1 / 2) * (u - 3 / 2) ^ 2 < (u ^ 2 - u + 1 / 2) ^ 2 := by
        have hdiff : (u ^ 2 - u + 1 / 2) ^ 2 - (u ^ 2 + u - 1 / 2) * (u - 3 / 2) ^ 2 =
            (26 * u * (u - 3 / 2) + u + 11) / 8 := by ring
        have hpos : 0 < (26 * u * (u - 3 / 2) + u + 11) / 8 := by nlinarith
        linarith
      have hsq_u : (Real.sqrt (u ^ 2 + u - 1 / 2) * (u - 3 / 2)) ^ 2 <
          (u ^ 2 - u + 1 / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
        exact hpoly_pos
      have hlt_u : Real.sqrt (u ^ 2 + u - 1 / 2) * (u - 3 / 2) < u ^ 2 - u + 1 / 2 := by
        nlinarith [Real.sqrt_nonneg (u ^ 2 + u - 1 / 2)]
      linarith
  exact ⟨(degreeOneDeltaFormula_pos_iff_shadowCubicS_neg hn hk0 hkn).mp hΔ_pos, hΔ_pos⟩

/-- Lower bound $\sqrt{n} + 0.5 < k_0(n)$ from the proof of Theorem 4 (lines 459–460): for every
$n \ge 3$, $\sqrt{n} + 1/2$ is strictly less than the positive real zero $k_0(n)$ of $S(n, k)$. -/
theorem sqrt_add_half_lt_shadowRootK0 {n : ℝ} (hn : 3 ≤ n) :
    Real.sqrt n + 1 / 2 < shadowRootK0 n := by
  have hk0 : 0 ≤ Real.sqrt n + 1 / 2 := by positivity
  exact (shadowCubicS_neg_iff_lt_shadowRootK0 hn hk0).mp (thm_k_sqrt_n hn hk0 le_rfl).1

/-- **Theorem 4 (`thm:k sqrt n`, shadow-code form)**: For any degree-$\le 1$ binary shadow code
$C(\mathcal{E}, \mathcal{B}_1)$ over a finite field $F$ of odd characteristic with primitive
element $\alpha \in F$, length $n = |\mathcal{E}| \ge 3$, and $|\mathcal{B}_1| \le \sqrt{n} + 0.5$,
we have $\Delta(\mathcal{E}, \mathcal{B}_1) > 0$,
$\dim_{\mathbb{F}_2} C(\mathcal{E}, \mathcal{B}_1) = |\mathcal{B}_1| = q - n + 1$, and
$\mathrm{d}_{\min}(C(\mathcal{E}, \mathcal{B}_1)) \ge \Delta(\mathcal{E}, \mathcal{B}_1) > 0$. -/
theorem thm_k_sqrt_n_shadowCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {ℰ : Finset F} (hn : 3 ≤ ℰ.card) {α : F}
    (hα : IsFieldPrimitiveElement α)
    (hk : ((degreeOneBasicSet ℰ α).card : ℝ) ≤ Real.sqrt (ℰ.card : ℝ) + 1 / 2) :
    0 < shadowDelta ℰ (degreeOneBasicSet ℰ α) ∧
      Module.finrank (ZMod 2) (binaryShadowCode ℰ (degreeOneBasicSet ℰ α)) =
        (degreeOneBasicSet ℰ α).card ∧
      shadowDelta ℰ (degreeOneBasicSet ℰ α) ≤
        (Set.hammingMinDist
          (binaryShadowCode ℰ (degreeOneBasicSet ℰ α) : Set (ℰ → ZMod 2)) : ℝ) := by
  obtain ⟨hbasic, _, _⟩ := isBasicPolynomialSet_degreeOneBasicSet ℰ hα
  have hnR : (3 : ℝ) ≤ (ℰ.card : ℝ) := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ ((degreeOneBasicSet ℰ α).card : ℝ) := Nat.cast_nonneg _
  have hΔ_pos : 0 < shadowDelta ℰ (degreeOneBasicSet ℰ α) := by
    rw [degreeOne_shadowDelta_eq ℰ hα]
    exact (thm_k_sqrt_n hnR hk0 hk).2
  have hℬ_ne : (degreeOneBasicSet ℰ α).Nonempty := ⟨C α, mem_insert_self _ _⟩
  obtain ⟨hdim, hdmin⟩ := thm_shadow_code_minDist_ge_of_delta_pos hchar hbasic hℬ_ne hΔ_pos
  exact ⟨hΔ_pos, hdim, hdmin⟩

/-! ### 3. Concrete Non-Vacuity Witness over $\mathbb{F}_7$ (`ZMod 7`) -/

/-- Local primality fact for `7`, used to synthesize `Field (ZMod 7)` in the concrete witness
below without leaking a global instance. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete non-vacuity witness for Section 4 and Theorem 4: over $F = \mathbb{F}_7$ (`ZMod 7`)
with $|\mathcal{E}| = 6 \ge 3$ and primitive element $\alpha = 3$, the degree-$\le 1$ shadow code
$C(\mathcal{E}, \mathcal{B}_1)$ has $|\mathcal{B}_1| = 2 \le \sqrt{6} + 0.5$,
$\Delta(\mathcal{E}, \mathcal{B}_1) = 5/2 > 0$, dimension $2$, and minimum distance $\ge 3$. -/
theorem nonvacuity_degreeOne_zmod7 :
    let ℰ : Finset (ZMod 7) := Finset.univ.erase 0
    let ℬ₁ := degreeOneBasicSet ℰ (3 : ZMod 7)
    IsFieldPrimitiveElement (3 : ZMod 7) ∧
      3 ≤ ℰ.card ∧
      (ℬ₁.card : ℝ) ≤ Real.sqrt (ℰ.card : ℝ) + 1 / 2 ∧
      0 < shadowDelta ℰ ℬ₁ ∧
      Module.finrank (ZMod 2) (binaryShadowCode ℰ ℬ₁) = 2 ∧
      3 ≤ Set.hammingMinDist (binaryShadowCode ℰ ℬ₁ : Set (ℰ → ZMod 2)) := by
  intro ℰ ℬ₁
  have hchar : ringChar (ZMod 7) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 7]; decide
  have h3_prim : IsFieldPrimitiveElement (3 : ZMod 7) := by
    let u3 : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    have hgen_fin : ∀ v : (ZMod 7)ˣ, ∃ k : Fin 6, u3 ^ (k : ℕ) = v := by decide
    refine isFieldPrimitiveElement_iff.mpr ⟨u3, rfl, fun v ↦ ?_⟩
    obtain ⟨k, hk⟩ := hgen_fin v
    exact Subgroup.mem_zpowers_iff.mpr ⟨(k : ℕ), by simpa using hk⟩
  have hℰ_card : ℰ.card = 6 := by decide
  obtain ⟨_, hcard, _⟩ := isBasicPolynomialSet_degreeOneBasicSet ℰ h3_prim
  have hℬ₁_card : ℬ₁.card = 2 := by
    rw [show ℬ₁ = degreeOneBasicSet ℰ 3 from rfl, hcard, ZMod.card 7, hℰ_card]
  have hk_le : (ℬ₁.card : ℝ) ≤ Real.sqrt (ℰ.card : ℝ) + 1 / 2 := by
    rw [hℬ₁_card, hℰ_card]
    push_cast
    have hsqrt : (2 : ℝ) ≤ Real.sqrt 6 := by
      have h2 : (2 : ℝ) = Real.sqrt 4 :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans (by norm_num)
      rw [h2]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hn3 : 3 ≤ ℰ.card := by omega
  obtain ⟨hΔ_pos, hdim, hdmin⟩ := thm_k_sqrt_n_shadowCode hchar hn3 h3_prim hk_le
  have hΔ_val : shadowDelta ℰ ℬ₁ = 5 / 2 := by
    rw [show ℬ₁ = degreeOneBasicSet ℰ 3 from rfl, degreeOne_shadowDelta_eq ℰ h3_prim,
      degreeOneDeltaFormula, hℰ_card, hℬ₁_card]
    push_cast
    norm_num
  refine ⟨h3_prim, hn3, hk_le, hΔ_pos, hdim.trans hℬ₁_card, ?_⟩
  rw [hΔ_val] at hdmin
  have hd_nat : (3 : ℝ) ≤ (Set.hammingMinDist (binaryShadowCode ℰ ℬ₁ : Set (ℰ → ZMod 2)) : ℝ) := by
    set d := Set.hammingMinDist (binaryShadowCode ℰ ℬ₁ : Set (ℰ → ZMod 2))
    have hd3 : 3 ≤ d := by
      by_contra hlt
      have hd2 : d ≤ 2 := by omega
      have hd2R : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
      linarith
    exact_mod_cast hd3
  exact_mod_cast hd_nat

end Papers.arxiv_2408_09287
