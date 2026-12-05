module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.ErrataRandomSquare
public import Papers.arxiv_2412_15160.ErrataDistinguisher
public import Papers.arxiv_2412_15160.KeyRecoverySteps
public import PaperLib.FieldTheory.Finite.PolynomialCoprimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Formalization Notes and Counterexamples for `arXiv:2412.15160v2`

This module formalizes concrete counterexamples and boundary disproof theorems under standard Lean
axioms for eight statements in Couvreur, Pratihar, Tanısalı, and Zappatore, "On the structure of
the Schur squares of Twisted Generalized Reed-Solomon codes and application to cryptanalysis"
(`arXiv:2412.15160v2`, `One_file.tex`), together with sharp arithmetic and code-level witnesses:

1. **Random systematic Schur-square proposition (`prop:randomsquaredim`, `One_file.tex:L367-372`)**:
   `erratum_randomsquaredim_v2_tight_length` shows that for any finite field `F` of cardinality
   `q`, the tight length schedule `n k = (k + 1).choose 2 + 1` satisfies `(k + 1).choose 2 < n k`
   for every `k`, yet for all `k ≥ 2` the proportion of `k × (n k - k)` systematic parity blocks
   with `dim (schurSquare (systematicCode Rmat)) < (k + 1).choose 2` is at least
   `((q - 1) / q ^ 2) ^ 2 > 0` and therefore does not tend to `0` as `k → ∞`.
2. **Monomial-omitted subspace notation (`eq:monCod1Space`, `prop:TGRS=qGRS`,
   `One_file.tex:L315-318, L633-639`)**:
   `erratum_monCod1Space_index_set` disproves the `[n] \ {h_1, ..., h_ℓ}` indexing against
   `Polynomial.monomialOmit`.
3. **Shortened qGRS Schur-square bound (`thm:dimCI2`, `One_file.tex:L845-855`)**:
   `erratum_thm_dimCI2_missing_bound` constructs a `[9, 5]` `4`-qGRS code over `ZMod 11` and a
   `4`-element shortening set `I` with `dim C_I = 1`, where the first bound evaluates to `-1 < 1`
   in `ℤ` because `|I| ≤ k - ℓ` was omitted.
4. **Shortened TGRS Schur-square corollary (`cor:sq_TGRS`, `One_file.tex:L877-887`)**:
   `erratum_cor_sq_TGRS_missing_bound` exhibits the missing `|I| ≤ k - ℓ` hypothesis on the
   `[9, 5]` `4`-TGRS code over `ZMod 11` (satisfying §4's standing `dim C_I = k - |I|`).
5. **Distinguisher parameter ranges (`One_file.tex:L931-936`, `eq:simple_a` at `L923-925`, and
   `L992-997`)**:
   `erratum_distinguisher_range_arith`, `erratum_distinguisher_range_arith_ge`,
   `erratum_distinguisher_range_code`, and `erratum_one_twist_range_small_k` refute the
   arithmetic inequality `(3/2) ℓ^2 + (5/2) ℓ + 4` (even when `2(ℓ + 2) ≤ k` holds), the `[10, 2]`
   `1`-TGRS code over `ZMod 11`, and the `[12, 2]` `1`-TGRS code over `ZMod 13` with `n - k = 10`
   and `k = 2 < 5`.
6. **Step 2 boundary hooks and domain restrictions (`One_file.tex:L1024, L1214-1225, L1306,
   L1347`)**:
   `erratum_step2_hook_zero_and_pred` exhibits `h ∈ {0, k - 1}` giving dimension `7 ≠ 9`;
   `erratum_step2_boundary_n_eq_two_k` refutes Möbius rigidity at `n = 2 * k`;
   `erratum_step2_small_k_two` refutes Möbius rigidity at `k = 2` for `h ∈ {0, 1}`; and
   `erratum_step2_hook_zero_alpha_zero` shows `0 ∈ range α` prevents `GRS` equality at `h = 0`.
7. **Counting boundary identities (`One_file.tex:L1658-1683`)**:
   `erratum_gcd_theorem_zero_deg` (`s = 0`: `1 ≠ 1 - 1 / q`),
   `erratum_counting_lemma_boundary` (`i = min s u`: `(q - 1)^2 q^{max s u}` vs `(q - 1)^3 ...`),
   and `erratum_small_gcd_prob_boundary` (`j = min s u`: `1 ≠ 1 - q ^ (-(j + 1))`).
8. **Section 5.1 shortened codimension diagram (`One_file.tex:L1050-1069`, `One_file-figure1.pdf`
   included at `One_file.tex:L1061`)**:
   `erratum_sec51_shortened_diagram` constructs a `[6, 3]` `1`-TGRS code over `ZMod 7` satisfying
   `k ≤ n / 2` and `dim C_I = k - |I|` (`I = {0}`), where `M_{p_I} = P_{p_I}` (`codim = 0 ≠ 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open CodingTheory Polynomial TauCeti

section PrimeInstances

local instance instFactPrimeTwoErrata : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeSevenErrata : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeElevenErrata : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrimeThirteenErrata : Fact (Nat.Prime 13) := ⟨by decide⟩


/-! ### Item 6: Step 2 missing pathological hooks (`h = 0` and `h = k - 1`) -/

section ErratumStep2Hooks

private theorem squareSubspace_monomialOmit_five_zero {F : Type*} [Field F] :
    Polynomial.squareSubspace (Polynomial.monomialOmit F 5 {0}) =
      Polynomial.monomialOmit F 9 {0, 1} := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.squareSubspace_def, Polynomial.mulSubspace_def, Submodule.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [Polynomial.mem_monomialOmit] at hf hg
    change f * g ∈ Polynomial.monomialOmit F 9 {0, 1}
    rw [Polynomial.mem_monomialOmit]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have hmul : f * g ∈ Polynomial.squareSubspace (Polynomial.degreeLT F 5) :=
        Polynomial.mul_mem_squareSubspace hf.1 hg.1
      rwa [Polynomial.squareSubspace_degreeLT (by decide)] at hmul
    · rw [Polynomial.coeff_mul]
      rcases hj with rfl | rfl
      · simp [hf.2 0 (Set.mem_singleton 0)]
      · simp [Finset.Nat.antidiagonal_succ, hf.2 0 (Set.mem_singleton 0),
          hg.2 0 (Set.mem_singleton 0)]
  · rw [Polynomial.monomialOmit_eq_span, Submodule.span_le]
    rintro _ ⟨m, ⟨hm9, hm01⟩, rfl⟩
    have hm_ge : 2 ≤ m := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm01
      omega
    have hX : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → (X : F[X]) ^ d ∈ Polynomial.monomialOmit F 5 {0} := by
      intro d hd1 hd4
      rw [Polynomial.X_pow_mem_monomialOmit_iff]
      exact ⟨by omega, by simp; omega⟩
    have hex : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 4 ∧ 1 ≤ b ∧ b ≤ 4 ∧ a + b = m := by
      by_cases hm5 : m ≤ 5
      · exact ⟨1, m - 1, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨4, m - 4, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨a, b, ha1, ha4, hb1, hb4, rfl⟩ := hex
    dsimp only
    rw [pow_add]
    exact Polynomial.mul_mem_squareSubspace (hX a ha1 ha4) (hX b hb1 hb4)

private theorem squareSubspace_monomialOmit_five_four {F : Type*} [Field F] :
    Polynomial.squareSubspace (Polynomial.monomialOmit F 5 {4}) = Polynomial.degreeLT F 7 := by
  have hm4 : Polynomial.monomialOmit F 5 {4} = Polynomial.degreeLT F 4 := by
    ext p
    rw [Polynomial.mem_monomialOmit, Polynomial.mem_degreeLT, Polynomial.mem_degreeLT]
    constructor
    · rintro ⟨hp5, hp4⟩
      rcases eq_or_ne p 0 with rfl | hp0
      · exact WithBot.bot_lt_coe 4
      · have hlt5 : p.natDegree < 5 := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp5
        have hne4 : p.natDegree ≠ 4 := by
          intro heq
          have hlc : p.leadingCoeff = 0 := by
            rw [← Polynomial.coeff_natDegree, heq]
            exact hp4 4 (Set.mem_singleton 4)
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hlc
        rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]
        omega
    · intro hp4
      refine ⟨hp4.trans (Nat.cast_lt.mpr (by decide)), fun j hj ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hj]
      exact Polynomial.coeff_eq_zero_of_degree_lt hp4
  rw [hm4, Polynomial.squareSubspace_degreeLT (by decide)]

private theorem step2_hook_zero_and_pred_poly (F : Type*) [Field F] {h : ℕ}
    (hh : h = 0 ∨ h = 4) :
    Module.finrank F (Polynomial.squareSubspace (Polynomial.monomialOmit F 5 {h})) = 7 ∧
      7 ≠ 2 * 5 - 1 ∧
      Polynomial.squareSubspace (Polynomial.monomialOmit F 5 {h}) ≠
        Polynomial.degreeLT F (2 * 5 - 1) := by
  rcases hh with rfl | rfl
  · have hdim :
        Module.finrank F (Polynomial.squareSubspace (Polynomial.monomialOmit F 5 {0})) = 7 := by
      classical
      rw [squareSubspace_monomialOmit_five_zero, Polynomial.finrank_monomialOmit]
      have hfilt : (Finset.range 9).filter (· ∈ ({0, 1} : Set ℕ)) = {0, 1} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hfilt, Finset.card_pair (by decide)]
    have hne := mt (Polynomial.squareSubspace_monomialOmit_singleton_eq_degreeLT_iff
      (F := F) (k := 5) (h := 0) (by decide) (by decide)).mp (by decide)
    exact ⟨hdim, by decide, hne⟩
  · have hdim :
        Module.finrank F (Polynomial.squareSubspace (Polynomial.monomialOmit F 5 {4})) = 7 := by
      rw [squareSubspace_monomialOmit_five_four, Polynomial.finrank_degreeLT]
    have hne := mt (Polynomial.squareSubspace_monomialOmit_singleton_eq_degreeLT_iff
      (F := F) (k := 5) (h := 4) (by decide) (by decide)).mp (by decide)
    exact ⟨hdim, by decide, hne⟩

/-- **Item 6 (`One_file.tex:L1214-1225, L1306, L1347`)**: for `k = 5`, the endpoints `h = 0`
and `h = 4 = k - 1` (omitted alongside `h = 1, k - 2` in Step 2) yield polynomial and evaluation
Schur squares of dimension `7 ≠ 9 = 2 * 5 - 1`. -/
theorem erratum_step2_hook_zero_and_pred :
    (∀ (F : Type*) [Field F], ∀ h : ℕ, h = 0 ∨ h = 4 →
      Module.finrank F (Polynomial.squareSubspace (Polynomial.monomialOmit F 5 {h})) = 7 ∧
        7 ≠ 2 * 5 - 1 ∧
        Polynomial.squareSubspace (Polynomial.monomialOmit F 5 {h}) ≠
          Polynomial.degreeLT F (2 * 5 - 1)) ∧
      (let α : Fin 10 → ZMod 11 := fun i ↦ (i : ZMod 11)
      ∀ h : ℕ, h = 0 ∨ h = 4 →
        Module.finrank (ZMod 11)
            (schurSquare ((Polynomial.monomialOmit (ZMod 11) 5 {h}).map
              (grsFullEvalLinearMap α 1))) = 7 ∧ 7 ≠ 2 * 5 - 1) := by
  refine ⟨fun F _ h hh ↦ step2_hook_zero_and_pred_poly F hh, fun h hh ↦ ?_⟩
  let α : Fin 10 → ZMod 11 := fun i ↦ (i : ZMod 11)
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hle :
      Polynomial.squareSubspace (Polynomial.monomialOmit (ZMod 11) 5 {h}) ≤
        Polynomial.degreeLT (ZMod 11) (Fintype.card (Fin 10)) := by
    calc
      Polynomial.squareSubspace (Polynomial.monomialOmit (ZMod 11) 5 {h})
          ≤ Polynomial.squareSubspace (Polynomial.degreeLT (ZMod 11) 5) :=
            Polynomial.squareSubspace_mono (Polynomial.monomialOmit_le_degreeLT 5 {h})
      _ = Polynomial.degreeLT (ZMod 11) 9 := Polynomial.squareSubspace_degreeLT (by decide)
      _ ≤ Polynomial.degreeLT (ZMod 11) (Fintype.card (Fin 10)) :=
          Polynomial.degreeLT_mono (by simp)
  rw [Polynomial.squareSubspace_def] at hle
  rw [schurSquare_def, finrank_schurCode_map_grsFullEvalLinearMap_eq hα 1 1 hle,
    ← Polynomial.squareSubspace_def]
  exact ⟨(step2_hook_zero_and_pred_poly (ZMod 11) hh).1, by decide⟩

private theorem not_isMobiusEquivalent_of_three_eq {F ι : Type*} [Field F]
    {α α' : ι → F} (i₀ i₁ i₂ i₃ : ι)
    (h01 : α i₀ ≠ α i₁) (h02 : α i₀ ≠ α i₂) (h12 : α i₁ ≠ α i₂)
    (heq₀ : α' i₀ = α i₀) (heq₁ : α' i₁ = α i₁) (heq₂ : α' i₂ = α i₂)
    (hne₃ : α' i₃ ≠ α i₃) :
    ¬ IsMobiusEquivalent α α' := by
  rw [isMobiusEquivalent_def]
  rintro ⟨a, b, c, d, hdet, hmap⟩
  have hrig := mobius_eq_of_three_eq hdet (a₂ := 1) (b₂ := 0) (c₂ := 0) (d₂ := 1)
    (by simp) h01 h02 h12 ?_ (α i₃)
  · have heq3 := hrig.2 (hmap i₃).1
    rw [← (hmap i₃).2] at heq3
    simp only [one_mul, add_zero, zero_mul, zero_add, div_one] at heq3
    exact hne₃ heq3
  · rintro x (rfl | rfl | rfl)
    · exact ⟨(hmap i₀).1, by simp, by rw [← (hmap i₀).2, heq₀]; simp⟩
    · exact ⟨(hmap i₁).1, by simp, by rw [← (hmap i₁).2, heq₁]; simp⟩
    · exact ⟨(hmap i₂).1, by simp, by rw [← (hmap i₂).2, heq₂]; simp⟩

private theorem grsCode_one_eq_of_eval_errata {F ι : Type*} [Field F]
    (α α' : ι → F) (u : ι → Fˣ) :
    grsCode α u 1 = grsCode α' u 1 := by
  have hmem : ∀ (β : ι → F) (x : ι → F),
      x ∈ grsCode β u 1 ↔ ∃ c : F, ∀ i, (u i : F) * c = x i := by
    intro β x
    rw [mem_grsCode]
    constructor
    · rintro ⟨f, hf, hfx⟩
      have hnat : f.natDegree = 0 := by
        by_cases h0 : f = 0
        · simp [h0]
        · have hlt := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
            (Polynomial.mem_degreeLT.mp hf)
          omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hnat
      exact ⟨c, fun i ↦ by simpa [← hc] using hfx i⟩
    · rintro ⟨c, hcx⟩
      exact ⟨Polynomial.C c, Polynomial.mem_degreeLT.mpr
        (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)),
        fun i ↦ by simpa using hcx i⟩
  ext x
  rw [hmem α x, hmem α' x]

/-- **Item 6b (`One_file.tex:L1024, L1214-1221`)**: at the boundary `n = 2 * k` (`k ≤ n / 2`
holds, yet strict `2 * k + 1 ≤ n` fails), the `10`-length `[10, 5]` setup over `ZMod 11` with
`h = 2` (`2 ≤ h` and `h + 3 ≤ 5`) satisfies `schurSquare (M.map ev) = grsCode α' w' (2 * k - 1)`
for injective `α, α'` that are NOT Möbius-equivalent. -/
theorem erratum_step2_boundary_n_eq_two_k :
    let α : Fin 10 → ZMod 11 := fun i ↦ (i.1 : ZMod 11)
    let α' : Fin 10 → ZMod 11 := fun i ↦ if i.1 = 9 then 10 else (i.1 : ZMod 11)
    let hα : Function.Injective α := by
      intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
    let hα' : Function.Injective α' := by
      intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
    let w' : Fin 10 → (ZMod 11)ˣ := fun i ↦ grsNodalUnit hα' i * (grsNodalUnit hα i)⁻¹
    5 ≤ Fintype.card (Fin 10) / 2 ∧
      2 ≤ ((2 : Fin 5) : ℕ) ∧ ((2 : Fin 5) : ℕ) + 3 ≤ 5 ∧
      schurSquare ((Polynomial.monomialOmit (ZMod 11) 5 {2}).map
        (grsFullEvalLinearMap α 1)) = grsCode α' w' (2 * 5 - 1) ∧
      ¬ IsMobiusEquivalent α α' := by
  intro α α' hα hα' w'
  have hsq :
      schurSquare ((Polynomial.monomialOmit (ZMod 11) 5 {2}).map
        (grsFullEvalLinearMap α 1)) = grsCode α 1 (2 * 5 - 1) := by
    have h1 := (step2_square_monomial_subcode_eq hα (1 : Fin 10 → (ZMod 11)ˣ) (k := 5)
      (by decide) (by simp) (2 : Fin 5)).mpr ⟨by decide, by decide⟩
    simpa using h1
  have hgrs : grsCode α 1 (2 * 5 - 1) = grsCode α' w' (2 * 5 - 1) := by
    apply Submodule.euclideanDual_injective
    rw [euclideanDual_grsCode hα 1 (by decide), euclideanDual_grsCode hα' w' (by decide)]
    have hmult : grsDualMultiplier hα' w' = grsDualMultiplier hα 1 := by
      ext i; simp [grsDualMultiplier_def, w', mul_assoc]
    rw [hmult, show Fintype.card (Fin 10) - (2 * 5 - 1) = 1 by simp]
    exact grsCode_one_eq_of_eval_errata α α' (grsDualMultiplier hα 1)
  have hnmob : ¬ IsMobiusEquivalent α α' :=
    not_isMobiusEquivalent_of_three_eq (0 : Fin 10) 1 2 9
      (by decide) (by decide) (by decide) rfl rfl rfl (by decide)
  exact ⟨by simp, by decide, by decide, hsq.trans hgrs, hnmob⟩

/-- **Item 6c (`One_file.tex:L1214-1225`)**: for `k = 2` (even when `2 * k + 1 ≤ n` holds, as
for `[5, 2]` over `ZMod 7`), both `h = 0` (with nonzero `α`) and `h = 1 = k - 1` give
`schurSquare (M.map ev) = grsCode α' w' (2 * k - 3)` (`2 * k - 3 = 1`) for non-Möbius-equivalent
injective evaluation maps `α = ![1, 2, 3, 4, 5]` and `α' = ![1, 2, 3, 5, 4]`. -/
theorem erratum_step2_small_k_two :
    let α : Fin 5 → ZMod 7 := ![1, 2, 3, 4, 5]
    let α' : Fin 5 → ZMod 7 := ![1, 2, 3, 5, 4]
    let hα0 : ∀ i, α i ≠ 0 := fun i ↦ by fin_cases i <;> decide
    let w0' : Fin 5 → (ZMod 7)ˣ := fun i ↦ Units.mk0 (α i) (hα0 i) ^ 2
    Function.Injective α ∧ Function.Injective α' ∧
      2 * 2 + 1 ≤ Fintype.card (Fin 5) ∧ 2 ≤ Fintype.card (Fin 5) / 2 ∧
      schurSquare ((Polynomial.monomialOmit (ZMod 7) 2 {0}).map
        (grsFullEvalLinearMap α 1)) = grsCode α' w0' (2 * 2 - 3) ∧
      schurSquare ((Polynomial.monomialOmit (ZMod 7) 2 {1}).map
        (grsFullEvalLinearMap α 1)) = grsCode α' 1 (2 * 2 - 3) ∧
      ¬ IsMobiusEquivalent α α' := by
  intro α α' hα0 w0'
  have hα : Function.Injective α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hα' : Function.Injective α' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have h0 :
      schurSquare ((Polynomial.monomialOmit (ZMod 7) 2 {0}).map
        (grsFullEvalLinearMap α 1)) = grsCode α' w0' (2 * 2 - 3) := by
    have hs := step2_hook_zero_grs hα0 (1 : Fin 5 → (ZMod 7)ˣ) (k := 2) (by decide) 0 rfl
    simp only [one_mul, Fin.val_zero] at hs
    exact hs.trans (grsCode_one_eq_of_eval_errata α α' w0')
  have h1 :
      schurSquare ((Polynomial.monomialOmit (ZMod 7) 2 {1}).map
        (grsFullEvalLinearMap α 1)) = grsCode α' 1 (2 * 2 - 3) := by
    have hs := step2_hook_pred_grs α (1 : Fin 5 → (ZMod 7)ˣ) (k := 2) (by decide) 1 rfl
    simp only [one_mul, Fin.val_one] at hs
    exact hs.trans (grsCode_one_eq_of_eval_errata α α' 1)
  have hnmob : ¬ IsMobiusEquivalent α α' :=
    not_isMobiusEquivalent_of_three_eq (0 : Fin 5) 1 2 3
      (by decide) (by decide) (by decide) rfl rfl rfl (by decide)
  exact ⟨hα, hα', by simp, by simp, h0, h1, hnmob⟩

private theorem step2_hook_zero_alpha_zero_gen {F ι : Type*} [Field F]
    (α : ι → F) (v : ι → Fˣ) {k : ℕ} (h : Fin k) (hh : (h : ℕ) = 0)
    (hex : ∃ i₀ : ι, α i₀ = 0) (α' : ι → F) (w' : ι → Fˣ) {m : ℕ} (hm : 1 ≤ m) :
    schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map
      (grsFullEvalLinearMap α v)) ≠ grsCode α' w' m := by
  intro heq
  obtain ⟨i₀, hi₀⟩ := hex
  have hker :
      schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map
        (grsFullEvalLinearMap α v)) ≤ LinearMap.ker (LinearMap.proj i₀ : (ι → F) →ₗ[F] F) := by
    rw [schurSquare_def, schurCode_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, _, rfl⟩
    obtain ⟨p, hp, hpa⟩ := Submodule.mem_map.mp ha
    have hp0 : p.coeff 0 = 0 := by
      rw [← hh]; exact (Polynomial.mem_monomialOmit.mp hp).2 (h : ℕ) (Set.mem_singleton _)
    have ha0 : grsFullEvalLinearMap α v p i₀ = 0 := by
      rw [grsFullEvalLinearMap_apply, hi₀, ← Polynomial.coeff_zero_eq_eval_zero, hp0, mul_zero]
    change (a * b) i₀ = 0
    rw [Pi.mul_apply, ← hpa, ha0, zero_mul]
  have h1_mem : grsFullEvalLinearMap α' w' 1 ∈ grsCode α' w' m := by
    rw [grsCode_eq_map_degreeLT]
    refine Submodule.mem_map_of_mem (Polynomial.mem_degreeLT.mpr ?_)
    exact Polynomial.degree_one_le.trans_lt (Nat.cast_lt.mpr hm)
  have h1_zero : grsFullEvalLinearMap α' w' 1 i₀ = 0 := hker (heq ▸ h1_mem)
  rw [grsFullEvalLinearMap_apply, Polynomial.eval_one, mul_one] at h1_zero
  exact (w' i₀).ne_zero h1_zero

/-- **Item 6d (`One_file.tex:L1214-1225`)**: when `h = 0` and `0 ∈ Set.range α`, every
codeword in `schurSquare ((monomialOmit F k {0}).map ev)` vanishes at `i₀`, so it can equal no
`grsCode α' w' m` (`1 ≤ m`) on `ι` (illustrated concretely at `ZMod 7, n = 7, k = 3, h = 0`). -/
theorem erratum_step2_hook_zero_alpha_zero :
    (∀ {F ι : Type*} [Field F] (α : ι → F) (v : ι → Fˣ) {k : ℕ},
      (h : Fin k) → (h : ℕ) = 0 → (∃ i₀ : ι, α i₀ = 0) →
      ∀ (α' : ι → F) (w' : ι → Fˣ) {m : ℕ}, 1 ≤ m →
        schurSquare ((Polynomial.monomialOmit F k {(h : ℕ)}).map
          (grsFullEvalLinearMap α v)) ≠ grsCode α' w' m) ∧
    (let α : Fin 7 → ZMod 7 := fun i ↦ (i.1 : ZMod 7);
      Function.Injective α ∧ 3 ≤ Fintype.card (Fin 7) / 2 ∧
      2 * 3 + 1 ≤ Fintype.card (Fin 7) ∧ α 0 = 0 ∧
      ∀ (α' : Fin 7 → ZMod 7) (w' : Fin 7 → (ZMod 7)ˣ),
        schurSquare ((Polynomial.monomialOmit (ZMod 7) 3 {0}).map
          (grsFullEvalLinearMap α 1)) ≠ grsCode α' w' (2 * 3 - 3)) := by
  refine ⟨?_, ?_⟩
  · intro F ι _ α v k h hh hex α' w' m hm
    exact step2_hook_zero_alpha_zero_gen α v h hh hex α' w' hm
  · let α : Fin 7 → ZMod 7 := fun i ↦ (i.1 : ZMod 7)
    have hα : Function.Injective α := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> revert hij <;> decide
    exact ⟨hα, by simp, by simp, rfl, fun α' w' ↦
      step2_hook_zero_alpha_zero_gen α 1 (0 : Fin 3) rfl ⟨0, rfl⟩ α' w' (by decide)⟩

end ErratumStep2Hooks

/-! ### Item 7: Counting boundary identities (`One_file.tex:L1658-1683`) -/

section ErratumCountingBoundary

/-- **Item 7a (`thm:gcd theorem`, `One_file.tex:L1658-1660`)**: at `s = 0` (even when `u ≥ 1`
so `s` and `u` are not both zero), every degree-`0` polynomial is a nonzero constant unit, so the
coprimality probability is `1 ≠ 1 - 1 / q`. -/
theorem erratum_gcd_theorem_zero_deg (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {u : ℕ} (hu : 1 ≤ u) :
    (0 ≠ 0 ∨ u ≠ 0) ∧
      ((Polynomial.coprimePairsOfExactDegree F 0 u).card : ℝ) /
          ((Polynomial.polysOfExactDegree F 0 ×ˢ Polynomial.polysOfExactDegree F u).card : ℝ) =
        1 ∧
      (1 : ℝ) ≠ 1 - (Fintype.card F : ℝ)⁻¹ :=
  ⟨Or.inr (Nat.ne_of_gt hu), Polynomial.prob_isCoprime_polysOfExactDegree_zero_left F u⟩

/-- **Item 7b (`lem:Counting lemma`, `One_file.tex:L1662-1670`)**: at the boundary
`i = min s u` (for `1 ≤ max s u`), `gcdDegreeEqPairs` has cardinality
`(q - 1) ^ 2 * q ^ max s u`, strictly differing from `(q - 1) ^ 3 * q ^ (s + u - min s u - 1)`. -/
theorem erratum_counting_lemma_boundary (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {s u : ℕ} (hmax : 1 ≤ max s u) :
    (Polynomial.gcdDegreeEqPairs F s u (min s u)).card =
        (Fintype.card F - 1) ^ 2 * Fintype.card F ^ max s u ∧
      (Polynomial.gcdDegreeEqPairs F s u (min s u)).card ≠
        (Fintype.card F - 1) ^ 3 * Fintype.card F ^ (s + u - min s u - 1) :=
  ⟨Polynomial.card_gcdDegreeEqPairs_min F s u, Polynomial.card_gcdDegreeEqPairs_min_ne F hmax⟩

/-- **Item 7c (`lem:small gcd probability lemma`, `One_file.tex:L1679-1683`)**: for positive
integers `s, u ≥ 1` and `j = min s u` (so `j ≤ s`, `j ≤ u`), every pair `(f, g) ∈ A(s, u)` already
has `deg(gcd(f, g)) ≤ j`, so `|B_j(s, u)| / |A(s, u)| = 1 ≠ 1 - q ^ (-(j + 1))` (for instance
`1 ≠ 3 / 4` at `ZMod 2, s = 1, u = 2, j = 1`). -/
theorem erratum_small_gcd_prob_boundary (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {s u : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) :
    (let j := min s u
    j ≤ s ∧ j ≤ u ∧ 1 ≤ j ∧
      ((Polynomial.gcdDegreeLePairs F s u j).card : ℝ) /
          ((Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u).card : ℝ) =
        1 ∧
      ((Polynomial.gcdDegreeLePairs F s u j).card : ℝ) /
          ((Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u).card : ℝ) ≠
        1 - ((Fintype.card F : ℝ)⁻¹) ^ (j + 1)) ∧
    (((Polynomial.gcdDegreeLePairs (ZMod 2) 1 2 1).card : ℝ) /
        ((Polynomial.polysOfExactDegree (ZMod 2) 1 ×ˢ
          Polynomial.polysOfExactDegree (ZMod 2) 2).card : ℝ) = 1 ∧
      (1 : ℝ) - ((Fintype.card (ZMod 2) : ℝ)⁻¹) ^ (1 + 1) = 3 / 4 ∧
      (1 : ℝ) ≠ 3 / 4) := by
  have hgen :
      let j := min s u
      j ≤ s ∧ j ≤ u ∧ 1 ≤ j ∧
        ((Polynomial.gcdDegreeLePairs F s u j).card : ℝ) /
            ((Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u).card : ℝ) =
          1 ∧
        ((Polynomial.gcdDegreeLePairs F s u j).card : ℝ) /
            ((Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u).card : ℝ) ≠
          1 - ((Fintype.card F : ℝ)⁻¹) ^ (j + 1) := by
    intro j
    have hprob := Polynomial.prob_gcdDegreeLePairs_of_min_le F (s := s) (u := u) (j := j) le_rfl
    have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    have hpow : (0 : ℝ) < ((Fintype.card F : ℝ)⁻¹) ^ (j + 1) :=
      pow_pos (inv_pos.mpr hqpos) (j + 1)
    exact ⟨min_le_left s u, min_le_right s u, le_min hs hu, hprob, by linarith⟩
  have hz2 :
      ((Polynomial.gcdDegreeLePairs (ZMod 2) 1 2 1).card : ℝ) /
          ((Polynomial.polysOfExactDegree (ZMod 2) 1 ×ˢ
            Polynomial.polysOfExactDegree (ZMod 2) 2).card : ℝ) = 1 :=
    Polynomial.prob_gcdDegreeLePairs_of_min_le (ZMod 2) (s := 1) (u := 2) (j := 1) (by decide)
  have hval : (1 : ℝ) - ((Fintype.card (ZMod 2) : ℝ)⁻¹) ^ (1 + 1) = 3 / 4 := by
    rw [ZMod.card]; norm_num
  exact ⟨hgen, hz2, hval, by norm_num⟩

end ErratumCountingBoundary

/-! ### Item 8: Section 5.1 shortened codimension diagram (`One_file.tex:L1050-1069`) -/

section ErratumSec51ShortenedDiagram

private theorem shortenedPolySubspace_eq_map_comap_errata {F : Type*} [Field F] (p : F[X])
    (Q : Submodule F F[X]) :
    shortenedPolySubspace p Q =
      (Q.comap (LinearMap.mulLeft F p)).map (LinearMap.mulLeft F p) := by
  ext x
  rw [shortenedPolySubspace_def, Submodule.mem_inf, Submodule.mem_map]
  simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, LinearMap.mem_range]
  exact ⟨fun ⟨hxQ, g, hgx⟩ ↦ ⟨g, hgx.symm ▸ hxQ, hgx⟩,
    fun ⟨g, hg, hgx⟩ ↦ ⟨hgx ▸ hg, g, hgx⟩⟩

/-- **Item 8 (`One_file.tex:L1050-1069`, compiled figure `One_file-figure1.pdf` included at
`One_file.tex:L1061`)**: on the `[6, 3]` `1`-TGRS code over `ZMod 7` with `α = Fin.val`, `v = 1`,
`k = 3`, `t = 1`, `h = 0`, `η = 1`, and `I = {0}`, standing assumptions `k ≤ n / 2` (`3 ≤ 6 / 2`)
and `dim C_I = k - |I| = 2` both hold, yet `M_{p_I} = P_{p_I}` has dimension `2`, so
`codim(M_{p_I} ≤ P_{p_I}) = 0 ≠ 1`. -/
theorem erratum_sec51_shortened_diagram :
    let α : Fin 6 → ZMod 7 := fun i ↦ (i.1 : ZMod 7)
    let C := tgrsCode α 1 (![0] : Fin 1 → Fin 3) ![1] ![1]
    let I : Finset (Fin 6) := {0}
    let M := Polynomial.monomialOmit (ZMod 7) 3 {0}
    let P := tgrsPolySubspace (![0] : Fin 1 → Fin 3) ![1] ![1]
    let p := vanishingPoly α I
    Function.Injective α ∧ 3 ≤ Fintype.card (Fin 6) / 2 ∧
      IsQuasiGRS α 1 3 1 C ∧ Module.finrank (ZMod 7) C = 3 ∧
      I.card = 1 ∧ I.card < 3 ∧
      Module.finrank (ZMod 7) (shorten C {x | x ∉ I}) = 3 - I.card ∧
      shortenedPolySubspace p M = shortenedPolySubspace p P ∧
      Module.finrank (ZMod 7) (shortenedPolySubspace p M) = 2 ∧
      Module.finrank (ZMod 7) (shortenedPolySubspace p P) = 2 ∧
      Module.finrank (ZMod 7) (shortenedPolySubspace p M) + 1 ≠
        Module.finrank (ZMod 7) (shortenedPolySubspace p P) := by
  intro α C I M P p
  have hα : Function.Injective α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hq : IsQuasiGRS α 1 3 1 C :=
    isQuasiGRS_tgrsCode_of_injective hα 1 (k := 3) (by decide)
      (h := (![0] : Fin 1 → Fin 3)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (t := ![1]) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun r ↦ by fin_cases r; decide) (fun r ↦ by fin_cases r; decide)
      (η := ![1]) (fun r ↦ by fin_cases r; decide)
  have hdimC : Module.finrank (ZMod 7) C = 3 := hq.finrank_eq hα (by simp)
  have hp_eq : p = Polynomial.X := by
    dsimp only [p, I]
    rw [vanishingPoly_def, Finset.prod_singleton]
    simp [α]
  have hp0 : p ≠ 0 := vanishingPoly_ne_zero α I
  have hP_comap : P.comap (LinearMap.mulLeft (ZMod 7) p) = Polynomial.degreeLT (ZMod 7) 2 := by
    ext g
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, hp_eq, mem_tgrsPolySubspace]
    constructor
    · rintro ⟨f, hf⟩
      have hc0 : (Polynomial.X * g).coeff 0 = 0 := by simp
      rw [← hf] at hc0
      have hf0 : f 0 = 0 := by
        have hcf := coeff_tgrsTwistedPoly_of_lt (k := 3) (h := ![0]) (t := ![1])
          (fun r ↦ by fin_cases r; decide) ![1] f (0 : Fin 3)
        simpa using hcf.symm.trans hc0
      have hXg : Polynomial.X * g =
          Polynomial.X * (Polynomial.C (f 1) + Polynomial.C (f 2) * Polynomial.X) := by
        rw [← hf, tgrsTwistedPoly_apply, Fin.sum_univ_three, Fin.sum_univ_one]
        simp only [Matrix.cons_val_zero, hf0, mul_zero, map_zero, zero_add, add_zero,
          Fin.val_one, Fin.val_two, ← Polynomial.C_mul_X_pow_eq_monomial]
        ring
      have hgeq := mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : (ZMod 7)[X]) ≠ 0) hXg
      rw [hgeq, Polynomial.mem_degreeLT]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        (Polynomial.degree_C_le.trans_lt (by decide))
        ((Polynomial.degree_mul_le _ _).trans_lt
          ((add_le_add Polynomial.degree_C_le Polynomial.degree_X_le).trans_lt (by decide))))
    · intro hg
      have hlt : ∀ d : ℕ, 2 ≤ d → g.coeff d = 0 := fun d hd ↦
        Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp hg).trans_le (Nat.cast_le.mpr hd))
      have hg_exp : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X := by
        ext n
        rcases lt_or_ge n 2 with hn | hn
        · interval_cases n <;> simp
        · rw [hlt n hn, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
          have hne0 : n ≠ 0 := by omega
          have hne1 : n ≠ 1 := by omega
          simp [hne0, hne1]
      refine ⟨![0, g.coeff 0, g.coeff 1], ?_⟩
      have hv0 : (![0, g.coeff 0, g.coeff 1] : Fin 3 → ZMod 7) 0 = 0 := rfl
      have hv1 : (![0, g.coeff 0, g.coeff 1] : Fin 3 → ZMod 7) 1 = g.coeff 0 := rfl
      have hv2 : (![0, g.coeff 0, g.coeff 1] : Fin 3 → ZMod 7) 2 = g.coeff 1 := rfl
      rw [tgrsTwistedPoly_apply, Fin.sum_univ_three, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, hv0, hv1, hv2, mul_zero, map_zero, zero_add, add_zero,
        Fin.val_one, Fin.val_two, ← Polynomial.C_mul_X_pow_eq_monomial]
      conv_rhs => rw [hg_exp]
      ring
  have hM_comap : M.comap (LinearMap.mulLeft (ZMod 7) p) = Polynomial.degreeLT (ZMod 7) 2 := by
    ext g
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, Polynomial.mem_monomialOmit]
    constructor
    · intro hg
      have h2 := (vanishingPoly_mul_mem_degreeLT_iff α I 3 g).mp hg.1
      simpa [I] using h2
    · intro hg
      refine ⟨(vanishingPoly_mul_mem_degreeLT_iff α I 3 g).mpr (by simpa [I] using hg), ?_⟩
      intro j hj
      rw [Set.mem_singleton_iff.mp hj, hp_eq]
      simp
  have hMp_eq : shortenedPolySubspace p M =
      (Polynomial.degreeLT (ZMod 7) 2).map (LinearMap.mulLeft (ZMod 7) p) := by
    rw [shortenedPolySubspace_eq_map_comap_errata, hM_comap]
  have hPp_eq : shortenedPolySubspace p P =
      (Polynomial.degreeLT (ZMod 7) 2).map (LinearMap.mulLeft (ZMod 7) p) := by
    rw [shortenedPolySubspace_eq_map_comap_errata, hP_comap]
  have hdim2 :
      Module.finrank (ZMod 7)
          ((Polynomial.degreeLT (ZMod 7) 2).map (LinearMap.mulLeft (ZMod 7) p)) = 2 := by
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj
      (fun _ _ hab ↦ Subtype.ext (mul_left_cancel₀ hp0 hab))]
    exact Polynomial.finrank_degreeLT 2
  have hCI_dim : Module.finrank (ZMod 7) (shorten C {x | x ∉ I}) = 3 - I.card := by
    have hCeq : C = P.map (grsFullEvalLinearMap α 1) := tgrsCode_def α 1 ![0] ![1] ![1]
    rw [hCeq, shorten_eval_eq_map_shortenedPolySubspace hα 1 I P]
    change Module.finrank (ZMod 7) ((P.comap (LinearMap.mulLeft (ZMod 7) p)).map
      (grsFullEvalLinearMap (fun j ↦ α j.1) (shortenGRSMultiplier hα 1 I))) = 3 - I.card
    rw [hP_comap, ← grsCode_eq_map_degreeLT]
    have hα' : Function.Injective (fun j : ({x : Fin 6 | x ∉ I} : Set (Fin 6)) ↦ α j.1) :=
      fun j₁ j₂ hij ↦ Subtype.ext (hα hij)
    have hcard_sub : Fintype.card ({x : Fin 6 | x ∉ I} : Set (Fin 6)) = 5 := by
      dsimp only [I]
      decide
    rw [finrank_grsCode hα' _ (by omega)]
    simp [I]
  exact ⟨hα, by simp, hq, hdimC, by decide, by decide, hCI_dim,
    hMp_eq.trans hPp_eq.symm, hMp_eq ▸ hdim2, hPp_eq ▸ hdim2, by rw [hMp_eq, hPp_eq, hdim2]; decide⟩

end ErratumSec51ShortenedDiagram

end PrimeInstances

end Papers.arxiv_2412_15160
