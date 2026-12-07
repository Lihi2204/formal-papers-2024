module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05677.BipartiteUpper
public import PaperLib.Combinatorics.Configuration.AffinePlane

import Papers.arxiv_2403_05677.AffineExamples
import Papers.arxiv_2403_05677.AffineExtensions
import Papers.arxiv_2403_05677.BipartiteLower
import Papers.arxiv_2403_05677.CoordConicArcs
import Papers.arxiv_2403_05677.Multicolor
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summary Bounds, Known Two-Color Values, and Unbalanced Double-Star Examples

Formalization of the summary bipartite bounds, two-color exact Ramsey values, Ruotolo–Song
unbalanced double-star theorems, and Section 4 lower-bound examples in Bal, DeBiasio, and
Oren-Dahan, *On the multicolor Ramsey numbers of balanced double stars* (`arXiv:2403.05677v1`),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Two-color exact values**:
  - `Papers.arxiv_2403_05677.thm_HJ_balanced`: `R_2^{bip}(S_{n,n}) = 2n + 1`.
  - `Papers.arxiv_2403_05677.thm_GHK_balanced`: `R_2(S_{n,n}) = 3n + 2`.
- **Combined bipartite bounds (`main.tex:347–361`)**:
  - `Papers.arxiv_2403_05677.combined_bipartite_bounds_refuted`: counterexample to the literal
    display at `main.tex:356` (writing `R_r^{bip}(G)` for general balanced bipartite `G`).
  - `Papers.arxiv_2403_05677.combined_bipartite_bounds`: repaired combined lower and upper
    bounds for `R_r^{bip}(S_{n,n})` for all `r ≥ 3` and `n ≥ 1`.
- **Ruotolo–Song unbalanced double-star bounds (`main.tex:697–703`)**:
  - `Papers.arxiv_2403_05677.thm_RS_odd`, `Papers.arxiv_2403_05677.thm_RS_even`,
    `Papers.arxiv_2403_05677.thm_RS_exact_condition`.
- **Section 4 unbalanced lower-bound examples (`main.tex:709–727`)**:
  - `Papers.arxiv_2403_05677.example_unbalanced_lower_odd`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_even` (with `r - 1 ∣ n + m`, matching
    the proof's appeal to Example 1.2(i) at `main.tex:725`),
  - `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_uncond`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_even_uncond`,
  - `Papers.arxiv_2403_05677.example_unbalanced_lower_r3`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r4`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r5`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r6`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_cases`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_even_cases`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_coord_mod1`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_even_coord_mod1`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_coord_mod_sub4`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_even_coord_mod_sub4`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_coord_ge_order`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_even_coord_ge_order`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_coord_half_order`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_even_coord_half_order`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_coord_char2_denniston`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_coord_char2_k3`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r8_k3`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r8_zmod7`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r9_k3`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r9_k4`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r9`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r10_k3`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r10_k4`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r10_k5`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r10`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r12_k3`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r12_k5`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_odd_mul_gp`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_even_mul_gp` (divisibility-free
    affine-plane and small-order constructions via `AffineExamples`, `AffineExtensions`, and
    `CoordConicArcs`).

## Source correspondence

`main.tex` (`arXiv:2403.05677v1`):
- Abstract & Section 1 (`L188`, `L225`, `L317`, `L366–368`): `thm_HJ_balanced`, `thm_GHK_balanced`.
- Section 1.3 (`L347–361`): `combined_bipartite_bounds_refuted`, `combined_bipartite_bounds`.
- Section 4 (`L697–703`): `thm_RS_odd`, `thm_RS_even`, `thm_RS_exact_condition`.
- Section 4 (`L709–727`): `example_unbalanced_lower_odd`, `example_unbalanced_lower_even`,
  `example_unbalanced_lower_odd_uncond`, `example_unbalanced_lower_even_uncond`,
  `example_unbalanced_lower_r3`, `example_unbalanced_lower_r4`, `example_unbalanced_lower_r5`,
  `example_unbalanced_lower_r6`, `example_unbalanced_lower_odd_cases`,
  `example_unbalanced_lower_even_cases`, `example_unbalanced_lower_odd_coord_mod1`,
  `example_unbalanced_lower_even_coord_mod1`, `example_unbalanced_lower_odd_coord_mod_sub4`,
  `example_unbalanced_lower_even_coord_mod_sub4`,
  `example_unbalanced_lower_odd_coord_ge_order`,
  `example_unbalanced_lower_even_coord_ge_order`,
  `example_unbalanced_lower_odd_coord_half_order`,
  `example_unbalanced_lower_even_coord_half_order`,
  `example_unbalanced_lower_odd_coord_char2_denniston`,
  `example_unbalanced_lower_odd_coord_char2_k3`, `example_unbalanced_lower_r8_k3`,
  `example_unbalanced_lower_r8_zmod7`, `example_unbalanced_lower_r9_k3`,
  `example_unbalanced_lower_r9_k4`, `example_unbalanced_lower_r9`,
  `example_unbalanced_lower_r10_k3`, `example_unbalanced_lower_r10_k4`,
  `example_unbalanced_lower_r10_k5`, `example_unbalanced_lower_r10`,
  `example_unbalanced_lower_r12_k3`, `example_unbalanced_lower_r12_k5`,
  `example_unbalanced_lower_odd_mul_gp`, `example_unbalanced_lower_even_mul_gp`.

## Formalization notes

See `Papers/arxiv_2403_05677/README.md` (`## Formalization Notes`) for
`combined_bipartite_bounds_refuted` (`main.tex:356` and `main.tex:358`) and the divisibility
condition on the affine-plane term in Section 4 (`main.tex:725`).
-/

public section

namespace Papers.arxiv_2403_05677

open SimpleGraph

/-! ### 1. Known Two-Color Exact Values (`[HJ]` and `[GHK]`) -/

section TwoColorExact

/-- Two-color bipartite Ramsey number of balanced double stars (`[HJ]`, `main.tex:188, 317`):
`R_2^{bip}(S_{n,n}) = 2n + 1` for all `n : ℕ`. -/
theorem thm_HJ_balanced (n : ℕ) :
    bipartiteRamseyNumber (fun _ : Fin 2 ↦ doubleStar n n) = ((2 * n + 1 : ℕ) : ℕ∞) :=
  le_antisymm (thm_bipmain_i_two n) (cor_DS_tight_lower 2 n n (by omega))

/-- Two-color ordinary Ramsey number of balanced double stars (`[GHK]`, `main.tex:188, 225`):
`R_2(S_{n,n}) = 3n + 2` for all `n : ℕ`. -/
theorem thm_GHK_balanced (n : ℕ) :
    edgeRamseyNumber (fun _ : Fin 2 ↦ doubleStar n n) = 3 * n + 2 := by
  have hup : edgeRamseyNumber (fun _ : Fin 2 ↦ doubleStar n n) ≤ 3 * n + 2 := by
    have h := thm_main1 2 n (by omega)
    simpa only [show (2 * 2 - 1) * n + (2 * 2 - 2) = 3 * n + 2 by omega] using h
  have hlo : 3 * n + 2 ≤ edgeRamseyNumber (fun _ : Fin 2 ↦ doubleStar n n) := by
    have h := ruotoloSong_lower_even_le_edgeRamseyNumber_doubleStar
      (k := 2) (n := n) (m := n) (by decide) (by omega) le_rfl
    have hmax : max (2 * n + 1) ((2 - 1) * n + 2 * n + 2) = 3 * n + 2 := by omega
    rw [hmax] at h
    exact h
  exact le_antisymm hup hlo

end TwoColorExact

/-! ### 2. Combined Bipartite Bounds (`main.tex:347–361`) -/

section CombinedBipartite

/-- Counterexample to the literal combined display at `main.tex:347–356` (writing `R_r^{bip}(G)`
instead of `R_r^{bip}(S_{n,n})` for balanced bipartite graphs `G` on `2n + 2` vertices): for
`r = 4`, `n = 1`, and the empty graph `⊥` on `4` vertices, `IsBalancedBipartite (⊥) 2` holds,
yet `R_4^{bip}(⊥) ≤ 2 < 6 = 5 * 1 + 1`. -/
theorem combined_bipartite_bounds_refuted :
    ∃ (r n : ℕ) (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      3 ≤ r ∧ 1 ≤ n ∧ IsBalancedBipartite G (n + 1) ∧
        ¬ ((if r = 3 then
              (Nat.ceil ((2 + Real.sqrt 2) * (n : ℝ) - 2) : ℕ∞)
            else if r = 4 then
              ((5 * n + 1 : ℕ) : ℕ∞)
            else if r = 5 then
              (Nat.ceil ((4 + Real.sqrt 6) * (n : ℝ) - 3) : ℕ∞)
            else
              (((2 * r - 4) * n + 1 : ℕ) : ℕ∞)) ≤
            bipartiteRamseyNumber (fun _ : Fin r ↦ G)) := by
  refine ⟨4, 1, Fin 4, inferInstance, ⊥, by omega, by omega, isBalancedBipartite_bot 2, ?_⟩
  intro hle
  have hup : bipartiteRamseyNumber (fun _ : Fin 4 ↦ (⊥ : SimpleGraph (Fin 4))) ≤ (2 : ℕ∞) := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, bipartiteRamseyNumber_le_coe_iff (by omega),
      isEdgeRamsey_iff]
    intro C
    refine ⟨0, ⟨⟨⟨(Fintype.equivFinOfCardEq (by simp)).symm, fun {a b} h ↦ by simp at h⟩,
      (Fintype.equivFinOfCardEq (by simp)).symm.injective⟩⟩⟩
  have hle' : ((6 : ℕ) : ℕ∞) ≤
      bipartiteRamseyNumber (fun _ : Fin 4 ↦ (⊥ : SimpleGraph (Fin 4))) := by
    simpa using hle
  have hcontra : ((6 : ℕ) : ℕ∞) ≤ (2 : ℕ∞) := hle'.trans hup
  have hnat : (6 : ℕ) ≤ 2 := by exact_mod_cast hcontra
  omega

/-- Repaired combined lower and upper bounds on `R_r^{bip}(S_{n,n})` for all `r ≥ 3` and `n ≥ 1`
(`main.tex:347–361`): replaces `G` by `S_{n,n}` and adds ceiling/unit rounding in the `r = 3`
upper bound (`≤ ⌈3.6678 n⌉`). -/
theorem combined_bipartite_bounds {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) :
    (if r = 3 then
      (Nat.ceil ((2 + Real.sqrt 2) * (n : ℝ) - 2) : ℕ∞)
    else if r = 4 then
      ((5 * n + 1 : ℕ) : ℕ∞)
    else if r = 5 then
      (Nat.ceil ((4 + Real.sqrt 6) * (n : ℝ) - 3) : ℕ∞)
    else
      (((2 * r - 4) * n + 1 : ℕ) : ℕ∞)) ≤
      bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n) ∧
    bipartiteRamseyNumber (fun _ : Fin r ↦ doubleStar n n) ≤
      (if r = 3 then
        (Nat.ceil ((3.6678 : ℝ) * (n : ℝ)) : ℕ∞)
      else
        ((Nat.floor (thmBipmainIBound r * (n : ℝ)) + 1 : ℕ) : ℕ∞)) := by
  constructor
  · split_ifs with hr3 hr4 hr5
    · subst hr3
      have h := example_small (r := 3) (n := n) (by omega)
      have hnot : ¬ Even (3 : ℕ) := by decide
      rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hnot)] at h
      have hsq : Real.sqrt ((3 : ℝ) ^ 2 - 1) / 2 = Real.sqrt 2 := by
        have h8 : (3 : ℝ) ^ 2 - 1 = (2 : ℝ) ^ 2 * 2 := by norm_num
        rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring
      have harg : (((3 : ℕ) : ℝ) - 1 + Real.sqrt (((3 : ℕ) : ℝ) ^ 2 - 1) / 2) * (n : ℝ) -
          (((3 : ℕ) : ℝ) + 1) / 2 = (2 + Real.sqrt 2) * (n : ℝ) - 2 := by
        push_cast; rw [hsq]; ring
      rwa [harg] at h
    · subst hr4
      have h := example_DGKRS_repaired (r := 4) (n := n) (by omega) hn
        (isBalancedBipartite_doubleStar n) (isTree_doubleStar n n).1
      simpa using h
    · subst hr5
      have h := example_small (r := 5) (n := n) (by omega)
      have hnot : ¬ Even (5 : ℕ) := by decide
      rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hnot)] at h
      have hsq : Real.sqrt ((5 : ℝ) ^ 2 - 1) / 2 = Real.sqrt 6 := by
        have h24 : (5 : ℝ) ^ 2 - 1 = (2 : ℝ) ^ 2 * 6 := by norm_num
        rw [h24, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring
      have harg : (((5 : ℕ) : ℝ) - 1 + Real.sqrt (((5 : ℕ) : ℝ) ^ 2 - 1) / 2) * (n : ℝ) -
          (((5 : ℕ) : ℝ) + 1) / 2 = (4 + Real.sqrt 6) * (n : ℝ) - 3 := by
        push_cast; rw [hsq]; ring
      rwa [harg] at h
    · have h := example_DGKRS_repaired (r := r) (n := n) (by omega) hn
        (isBalancedBipartite_doubleStar n) (isTree_doubleStar n n).1
      have hgt3 : ¬ r ≤ 3 := by omega
      rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle hgt3),
        ite_eq_right_iff.mpr (fun h4 ↦ absurd h4 hr4)] at h
      exact h
  · split_ifs with hr3
    · subst hr3
      exact thm_bipmain_ii_repaired n hn
    · exact thm_bipmain_i r n (by omega)

end CombinedBipartite

/-! ### 3. Ruotolo–Song Unbalanced Double-Star Theorems (`main.tex:697–703`) -/

section RuotoloSong

private lemma ruotoloSong_cond_of_sq_mul_le {r n m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hbound : r ^ 2 * m ≤ n) :
    m * ((r - 1) * n + m) < (n + 1) * ⌈((n + 1 : ℚ) / (r - 1 : ℚ))⌉₊ := by
  have hr1_pos : (0 : ℚ) < (r - 1 : ℚ) := by
    have : (1 : ℚ) ≤ (r : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
      linarith
    linarith
  have hceil : ((n + 1 : ℚ) / (r - 1 : ℚ)) ≤ (⌈((n + 1 : ℚ) / (r - 1 : ℚ))⌉₊ : ℚ) :=
    Nat.le_ceil _
  have hq : ((m * ((r - 1) * n + m) : ℕ) : ℚ) <
      ((n + 1 : ℕ) : ℚ) * ((n + 1 : ℚ) / (r - 1 : ℚ)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hr1_pos]
    have hmul : ((m * ((r - 1) * n + m) : ℕ) : ℚ) * (r - 1 : ℚ) <
        ((n + 1 : ℕ) : ℚ) * (n + 1 : ℚ) := by
      have hcast : ((m * ((r - 1) * n + m) : ℕ) : ℚ) =
          (m : ℚ) * (((r : ℚ) - 1) * (n : ℚ) + (m : ℚ)) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
      rw [hcast]
      have hbn : (r : ℚ) ^ 2 * (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hbound
      have hrq : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
      have hmq : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have hnq : (0 : ℚ) ≤ (n : ℚ) := by positivity
      have hmn_nat : m ≤ n := by
        have : m ≤ r ^ 2 * m := Nat.le_mul_of_pos_left m (by positivity)
        omega
      have hrm : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hmn_nat
      have hstep : (r : ℚ) ^ 2 * ((m : ℚ) * (((r : ℚ) - 1) * (n : ℚ) + (m : ℚ)) *
          ((r : ℚ) - 1)) < (r : ℚ) ^ 2 * (((n + 1 : ℕ) : ℚ) * ((n : ℚ) + 1)) := by
        push_cast
        have h1 : (r : ℚ) ^ 2 * (m : ℚ) * (((r : ℚ) - 1) * (n : ℚ) + (m : ℚ)) * ((r : ℚ) - 1) ≤
            (n : ℚ) * (((r : ℚ) - 1) * (n : ℚ) + (n : ℚ)) * ((r : ℚ) - 1) := by
          have hnonneg1 : 0 ≤ (((r : ℚ) - 1) * (n : ℚ) + (m : ℚ)) * ((r : ℚ) - 1) := by
            nlinarith
          have hnonneg2 : 0 ≤ (n : ℚ) * ((r : ℚ) - 1) := by nlinarith
          nlinarith
        have h2 : (n : ℚ) * (((r : ℚ) - 1) * (n : ℚ) + (n : ℚ)) * ((r : ℚ) - 1) =
            (r : ℚ) * ((r : ℚ) - 1) * (n : ℚ) ^ 2 := by ring
        have h3 : (r : ℚ) * ((r : ℚ) - 1) * (n : ℚ) ^ 2 <
            (r : ℚ) ^ 2 * ((n : ℚ) + 1) ^ 2 := by
          nlinarith
        nlinarith
      have hr2_pos : (0 : ℚ) < (r : ℚ) ^ 2 := by positivity
      exact lt_of_mul_lt_mul_left hstep (le_of_lt hr2_pos)
    exact hmul
  have hq2 : ((m * ((r - 1) * n + m) : ℕ) : ℚ) <
      (((n + 1) * ⌈((n + 1 : ℚ) / (r - 1 : ℚ))⌉₊ : ℕ) : ℚ) := by
    push_cast
    exact lt_of_lt_of_le (by simpa using hq)
      (mul_le_mul_of_nonneg_left hceil (by positivity))
  exact_mod_cast hq2

private lemma edgeRamseyNumber_one_doubleStar (n m : ℕ) :
    edgeRamseyNumber (fun _ : Fin 1 ↦ doubleStar n m) = n + m + 2 := by
  apply le_antisymm
  · rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
    intro C
    refine ⟨0, ?_⟩
    have htop : C.labelGraph (0 : Fin 1) = (⊤ : SimpleGraph (Fin (n + m + 2))) := by
      ext u v
      simp only [TopEdgeLabeling.labelGraph_adj, top_adj]
      exact ⟨fun ⟨hne, _⟩ ↦ hne, fun hne ↦ ⟨hne, Subsingleton.elim _ _⟩⟩
    rw [htop]
    have hcard : Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = n + m + 2 := by
      simp; omega
    let e := Fintype.equivFinOfCardEq hcard
    exact ⟨⟨⟨e, fun {u v} huv ↦ e.injective.ne ((doubleStar n m).ne_of_adj huv)⟩, e.injective⟩⟩
  · by_contra hlt
    push Not at hlt
    have hram := edgeRamseyNumber_le_iff.mp (Nat.le_of_lt_succ hlt)
    let C : TopEdgeLabeling (Fin (n + m + 1)) (Fin 1) :=
      EdgeLabeling.mk (fun _ _ _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ rfl)
    obtain ⟨_, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hram C
    have hcard := Fintype.card_le_of_injective f f.injective
    simp at hcard
    omega

/-- Sharp Ruotolo–Song theorem (`main.tex:697–703`) under the exact arithmetic condition
`m * ((r - 1) * n + m) < (n + 1) * ⌈(n + 1) / (r - 1)⌉₊`. -/
theorem thm_RS_exact_condition {r n m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hcond : m * ((r - 1) * n + m) < (n + 1) * ⌈((n + 1 : ℚ) / (r - 1 : ℚ))⌉₊) :
    (Odd r → edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) = r * n + m + 2) ∧
    (Even r → max (r * n + 1) ((r - 1) * n + 2 * m + 2) ≤
        edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) ∧
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) ≤ r * n + m + 2) := by
  have hup := edgeRamseyNumber_doubleStar_le_ruotoloSong hr hm hcond
  refine ⟨fun hodd ↦ le_antisymm hup (ruotoloSong_lower_odd_le_edgeRamseyNumber_doubleStar hodd),
    fun heven ↦ ⟨ruotoloSong_lower_even_le_edgeRamseyNumber_doubleStar heven hr hmn, hup⟩⟩

/-- Ruotolo–Song theorem, odd-`r` case (`main.tex:700`): for odd `r ≥ 1` and `1 ≤ m ≤ n` with
`r^2 * m ≤ n`, `R_r(S_{n,m}) = r * n + m + 2`. -/
theorem thm_RS_odd {r n m : ℕ} (hr : 1 ≤ r) (hodd : Odd r) (hm : 1 ≤ m)
    (hbound : r ^ 2 * m ≤ n) :
    edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) = r * n + m + 2 := by
  by_cases hr1 : r = 1
  · subst hr1; simpa using edgeRamseyNumber_one_doubleStar n m
  · have hr2 : 2 ≤ r := by omega
    have hmn : m ≤ n := by have : m ≤ r ^ 2 * m := Nat.le_mul_of_pos_left m (by positivity); omega
    exact (thm_RS_exact_condition hr2 hm hmn
      (ruotoloSong_cond_of_sq_mul_le hr2 hm hbound)).1 hodd

/-- Ruotolo–Song theorem, even-`r` case (`main.tex:701`): for even `r ≥ 2` and `1 ≤ m ≤ n` with
`r^2 * m ≤ n`, `max (r * n + 1) ((r - 1) * n + 2 * m + 2) ≤ R_r(S_{n,m}) ≤ r * n + m + 2`. -/
theorem thm_RS_even {r n m : ℕ} (hr : 2 ≤ r) (heven : Even r) (hm : 1 ≤ m)
    (hbound : r ^ 2 * m ≤ n) :
    max (r * n + 1) ((r - 1) * n + 2 * m + 2) ≤
        edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) ∧
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) ≤ r * n + m + 2 := by
  have hmn : m ≤ n := by have : m ≤ r ^ 2 * m := Nat.le_mul_of_pos_left m (by positivity); omega
  exact (thm_RS_exact_condition hr hm hmn
    (ruotoloSong_cond_of_sq_mul_le hr hm hbound)).2 heven

end RuotoloSong

/-! ### 4. Section 4 Unbalanced Double-Star Lower-Bound Examples (`main.tex:709–727`) -/

section UnbalancedExamples

private lemma edgeRamseyNumber_doubleStar_mono_left {r n m : ℕ} (hmn : m ≤ n) :
    edgeRamseyNumber (fun _ : Fin r ↦ doubleStar m m) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  rw [edgeRamseyNumber_le_iff]
  exact (isEdgeRamsey_top_edgeRamseyNumber _).mono_target fun _ ↦
    doubleStar_isContained_mono hmn le_rfl

private lemma doubleStar_card_eq (n m : ℕ) :
    Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = n + m + 2 := by
  simp; omega

/-- Divisibility-free lower bound for odd `r ≥ 3` collecting the `[RS]` and `Example 1.2(ii)`
terms (`main.tex:714, 721, 724`). -/
theorem example_unbalanced_lower_odd_uncond {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n) :
    max (r * n + m + 2) (2 * (r - 1) * m + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  refine max_le (ruotoloSong_lower_odd_le_edgeRamseyNumber_doubleStar hodd) ?_
  have h2 := example_path_ii_doubleStar r m hr
  have hmono := edgeRamseyNumber_doubleStar_mono_left (r := r) hmn
  have heq : 2 * (r - 1) * m + 1 = (r - 1) * (2 * m) + 1 := by ring
  omega

/-- Divisibility-free lower bound for even `r ≥ 3` collecting the `[RS]` and `Example 1.2(ii)`
terms (`main.tex:715, 722–724`). -/
theorem example_unbalanced_lower_even_uncond {r n m : ℕ} (hr : 3 ≤ r) (heven : Even r)
    (hmn : m ≤ n) :
    max (max (r * n + 1) ((r - 1) * n + 2 * m + 2)) (2 * (r - 1) * m + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  refine max_le (ruotoloSong_lower_even_le_edgeRamseyNumber_doubleStar heven (by omega) hmn) ?_
  have h2 := example_path_ii_doubleStar r m hr
  have hmono := edgeRamseyNumber_doubleStar_mono_left (r := r) hmn
  have heq : 2 * (r - 1) * m + 1 = (r - 1) * (2 * m) + 1 := by ring
  omega

/-- Section 4 Example (i) (`main.tex:714, 725`): for odd `r ≥ 3`, an affine plane of order `r - 1`,
and `r - 1 ∣ n + m` (matching Example 1.2(i) cited at `main.tex:725`),
`R_r(S_{n,m}) ≥ max {r * n + m + 2, 2 * (r - 1) * m + 1, (r - 1) * (n + m) + 1}`. -/
theorem example_unbalanced_lower_odd {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1) (hdiv : r - 1 ∣ n + m) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_odd_uncond hr hodd hmn) ?_
  have haff := affinePlane_blowup_ramsey_lower (r := r) (k := n + m) hord hdiv
    (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  omega

/-- Section 4 Example (ii) (`main.tex:715, 725`): for even `r ≥ 3`, an affine plane of order
`r - 1`, and `r - 1 ∣ n + m` (matching Example 1.2(i) cited at `main.tex:725`),
`R_r(S_{n,m}) ≥ max {r * n + 1, (r - 1) * n + 2 * m + 2, 2 * (r - 1) * m + 1,
(r - 1) * (n + m) + 1}`. -/
theorem example_unbalanced_lower_even {r n m : ℕ} (hr : 3 ≤ r) (heven : Even r) (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1) (hdiv : r - 1 ∣ n + m) :
    max (max (max (r * n + 1) ((r - 1) * n + 2 * m + 2)) (2 * (r - 1) * m + 1))
        ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond hr heven hmn) ?_
  have haff := affinePlane_blowup_ramsey_lower (r := r) (k := n + m) hord hdiv
    (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  omega

/-- Divisibility-free Section 4 Example (i) for `r = 3` (`main.tex:714`): for all `n ≥ m`,
`R_3(S_{n,m}) ≥ max {3n + m + 2, 4m + 1, 2(n + m) + 1}`. -/
theorem example_unbalanced_lower_r3 {n m : ℕ} (hmn : m ≤ n) :
    max (max (3 * n + m + 2) (2 * (3 - 1) * m + 1)) ((3 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 3 ↦ doubleStar n m) := by
  have h := example_unbalanced_lower_odd_uncond (r := 3) (by omega) (by decide) hmn
  have hle : (3 - 1) * (n + m) + 1 ≤ 3 * n + m + 2 := by omega
  exact max_le h (hle.trans ((le_max_left _ _).trans h))

/-- Divisibility-free Section 4 Example (ii) for `r = 4` (`main.tex:715`): for any affine plane of
order `3` (e.g. `ZMod 3 × ZMod 3`) and all `n ≥ m`,
`R_4(S_{n,m}) ≥ max {4n + 1, 3n + 2m + 2, 6m + 1, 3(n + m) + 1}` with no divisibility assumption
on `n + m`. -/
theorem example_unbalanced_lower_r4 {n m : ℕ} (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = 3) :
    max (max (max (4 * n + 1) ((4 - 1) * n + 2 * m + 2)) (2 * (4 - 1) * m + 1))
        ((4 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 4 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond (r := 4) (by omega) (by decide) hmn) ?_
  have hmod : (n + m) % 3 = 0 ∨ (n + m) % 3 = 1 ∨ (n + m) % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have haff := affinePlane_blowup_ramsey_lower (r := 4) (k := n + m) (by simpa using hord)
      (Nat.dvd_of_mod_eq_zero h0) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    omega
  · exact affinePlane_order3_mod1_ramsey_lower hord h1
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · exact affinePlane_blowup_mod_pred_ramsey_lower (r := 4) (k := n + m)
      (by simpa using hord) (by simpa using h2)
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

/-- Divisibility-free Section 4 Example (i) for `r = 5` (`main.tex:714`): for any affine plane of
order `4` and all `n ≥ m`,
`R_5(S_{n,m}) ≥ max {5n + m + 2, 8m + 1, 4(n + m) + 1}` with no divisibility assumption
on `n + m`. -/
theorem example_unbalanced_lower_r5 {n m : ℕ} (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = 4) :
    max (max (5 * n + m + 2) (2 * (5 - 1) * m + 1)) ((5 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 5 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_odd_uncond (r := 5) (by omega) (by decide) hmn) ?_
  have hmod : (n + m) % 4 = 0 ∨ (n + m) % 4 = 1 ∨ (n + m) % 4 = 2 ∨ (n + m) % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have haff := affinePlane_blowup_ramsey_lower (r := 5) (k := n + m) (by simpa using hord)
      (Nat.dvd_of_mod_eq_zero h0) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    omega
  · exact affinePlane_order4_mod1_ramsey_lower hord h1
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · exact affinePlane_blowup_mod_sub_two_ramsey_lower (r := 5) (by omega)
      (by simpa using hord) (by simpa using h2)
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · exact affinePlane_blowup_mod_pred_ramsey_lower (r := 5) (k := n + m)
      (by simpa using hord) (by simpa using h3)
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

/-- Divisibility-free Section 4 Example (ii) for `r = 6` (`main.tex:715`): for any affine plane of
order `5` and all `n ≥ m`,
`R_6(S_{n,m}) ≥ max {6n + 1, 5n + 2m + 2, 10m + 1, 5(n + m) + 1}` with no divisibility assumption
on `n + m`. -/
theorem example_unbalanced_lower_r6 {n m : ℕ} (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = 5) :
    max (max (max (6 * n + 1) ((6 - 1) * n + 2 * m + 2)) (2 * (6 - 1) * m + 1))
        ((6 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 6 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond (r := 6) (by omega) (by decide) hmn) ?_
  have hmod : (n + m) % 5 = 0 ∨ (n + m) % 5 = 1 ∨ (n + m) % 5 = 2 ∨ (n + m) % 5 = 3 ∨
      (n + m) % 5 = 4 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4
  · have haff := affinePlane_blowup_ramsey_lower (r := 6) (k := n + m) (by simpa using hord)
      (Nat.dvd_of_mod_eq_zero h0) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    omega
  · exact affinePlane_order5_mod1_ramsey_lower hord h1
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · exact affinePlane_order5_mod2_ramsey_lower hord h2
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · exact affinePlane_blowup_mod_sub_two_ramsey_lower (r := 6) (by omega)
      (by simpa using hord) (by simpa using h3)
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · exact affinePlane_blowup_mod_pred_ramsey_lower (r := 6) (k := n + m)
      (by simpa using hord) (by simpa using h4)
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

private lemma affinePlane_doubleStar_of_large_or_sub {r n m : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hcond : r - 1 ≤ (n + m) / (r - 1) + (n + m) % (r - 1) + 1) :
    (r - 1) * (n + m) + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  by_cases h0 : (n + m) % (r - 1) = 0
  · have haff := affinePlane_blowup_ramsey_lower (r := r) (k := n + m) hord
      (Nat.dvd_of_mod_eq_zero h0) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    omega
  · exact affinePlane_blowup_large_ramsey_lower hord h0 hcond
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

private lemma affinePlane_doubleStar_of_general_position {r n m : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hk_ge : r - 1 ≤ n + m)
    (hgp : (((r - 1) - (n + m) % (r - 1)) - 1) *
      (((r - 1) - (n + m) % (r - 1)) - 2) < 2 * (r - 1)) :
    (r - 1) * (n + m) + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  by_cases h0 : (n + m) % (r - 1) = 0
  · have haff := affinePlane_blowup_ramsey_lower (r := r) (k := n + m) hord
      (Nat.dvd_of_mod_eq_zero h0) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    omega
  · exact affinePlane_blowup_general_position_ramsey_lower hord hk_ge h0 hgp
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

/-- Combined Section 4 Example (i) (`main.tex:714`) covering all unconditional cases (`r ≤ 5`,
`m = n`, `(r - 2) * m ≤ n + 1`, `(n + m) % (r - 1) ∈ {0, r - 4, r - 3, r - 2}`, `r - 1 ≤ n + m`
with general-position `(c - 1) * (c - 2) < 2 * (r - 1)` where `c = (r - 1) - (n + m) % (r - 1)`,
and all `n + m` with `r - 1 ≤ (n + m) / (r - 1) + (n + m) % (r - 1) + 1`, in particular
`(r - 1) * (r - 2) ≤ n + m`). -/
theorem example_unbalanced_lower_odd_cases {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hcase : r ≤ 5 ∨ m = n ∨ (r - 2) * m ≤ n + 1 ∨ (n + m) % (r - 1) = 0 ∨
      (n + m) % (r - 1) = r - 4 ∨ (n + m) % (r - 1) = r - 3 ∨ (n + m) % (r - 1) = r - 2 ∨
      (r - 1 ≤ n + m ∧
        (((r - 1) - (n + m) % (r - 1)) - 1) *
          (((r - 1) - (n + m) % (r - 1)) - 2) < 2 * (r - 1)) ∨
      r - 1 ≤ (n + m) / (r - 1) + (n + m) % (r - 1) + 1) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  rcases hcase with hr5 | hmn_eq | hunb | h0 | hsub3 | hsub2 | hpred | ⟨hlge, hgp⟩ | hlarge
  · have hr35 : r = 3 ∨ r = 5 := by
      rcases hodd with ⟨k, rfl⟩; omega
    rcases hr35 with rfl | rfl
    · exact example_unbalanced_lower_r3 hmn
    · exact example_unbalanced_lower_r5 hmn (by simpa using hord)
  · subst hmn_eq
    refine max_le (example_unbalanced_lower_odd_uncond hr hodd le_rfl) ?_
    have h2 := example_path_ii_doubleStar r m hr
    have hle : (r - 1) * (m + m) + 1 = (r - 1) * (2 * m) + 1 := by ring
    rw [hle]
    exact h2
  · have hun := example_unbalanced_lower_odd_uncond hr hodd hmn
    have hle : (r - 1) * (n + m) + 1 ≤ r * n + m + 2 := by
      zify [show 2 ≤ r by omega, show 1 ≤ r by omega] at hunb ⊢
      nlinarith
    exact max_le hun (hle.trans ((le_max_left _ _).trans hun))
  · exact example_unbalanced_lower_odd hr hodd hmn hord (Nat.dvd_of_mod_eq_zero h0)
  · by_cases hr3 : r = 3
    · subst hr3; exact example_unbalanced_lower_r3 hmn
    · have hr5 : 5 ≤ r := by rcases hodd with ⟨k, rfl⟩; omega
      refine max_le (example_unbalanced_lower_odd_uncond hr hodd hmn) ?_
      exact affinePlane_blowup_mod_sub_three_ramsey_lower hr5 hord hsub3
        (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · by_cases hr3 : r = 3
    · subst hr3; exact example_unbalanced_lower_r3 hmn
    · have hr4 : 4 ≤ r := by omega
      refine max_le (example_unbalanced_lower_odd_uncond hr hodd hmn) ?_
      exact affinePlane_blowup_mod_sub_two_ramsey_lower hr4 hord hsub2
        (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · refine max_le (example_unbalanced_lower_odd_uncond hr hodd hmn) ?_
    exact affinePlane_blowup_mod_pred_ramsey_lower hord hpred
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · refine max_le (example_unbalanced_lower_odd_uncond hr hodd hmn) ?_
    exact affinePlane_doubleStar_of_general_position hord hlge hgp
  · refine max_le (example_unbalanced_lower_odd_uncond hr hodd hmn) ?_
    exact affinePlane_doubleStar_of_large_or_sub hord hlarge

/-- Combined Section 4 Example (ii) (`main.tex:715`) covering all unconditional cases (`r ≤ 6`,
`m = n`, `(r - 1) * m ≤ n`, `(n + m) % (r - 1) ∈ {0, r - 4, r - 3, r - 2}`, `r - 1 ≤ n + m` with
general-position `(c - 1) * (c - 2) < 2 * (r - 1)` where `c = (r - 1) - (n + m) % (r - 1)`, and
all `n + m` with `r - 1 ≤ (n + m) / (r - 1) + (n + m) % (r - 1) + 1`, in particular
`(r - 1) * (r - 2) ≤ n + m`). -/
theorem example_unbalanced_lower_even_cases {r n m : ℕ} (hr : 3 ≤ r) (heven : Even r) (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hcase : r ≤ 6 ∨ m = n ∨ (r - 1) * m ≤ n ∨ (n + m) % (r - 1) = 0 ∨
      (n + m) % (r - 1) = r - 4 ∨ (n + m) % (r - 1) = r - 3 ∨ (n + m) % (r - 1) = r - 2 ∨
      (r - 1 ≤ n + m ∧
        (((r - 1) - (n + m) % (r - 1)) - 1) *
          (((r - 1) - (n + m) % (r - 1)) - 2) < 2 * (r - 1)) ∨
      r - 1 ≤ (n + m) / (r - 1) + (n + m) % (r - 1) + 1) :
    max (max (max (r * n + 1) ((r - 1) * n + 2 * m + 2)) (2 * (r - 1) * m + 1))
        ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  rcases hcase with hr6 | hmn_eq | hunb | h0 | hsub3 | hsub2 | hpred | ⟨hlge, hgp⟩ | hlarge
  · have hr46 : r = 4 ∨ r = 6 := by
      rcases heven with ⟨k, rfl⟩; omega
    rcases hr46 with rfl | rfl
    · exact example_unbalanced_lower_r4 hmn (by simpa using hord)
    · exact example_unbalanced_lower_r6 hmn (by simpa using hord)
  · subst hmn_eq
    refine max_le (example_unbalanced_lower_even_uncond hr heven le_rfl) ?_
    have h2 := example_path_ii_doubleStar r m hr
    have hle : (r - 1) * (m + m) + 1 = (r - 1) * (2 * m) + 1 := by ring
    rw [hle]
    exact h2
  · have hun := example_unbalanced_lower_even_uncond hr heven hmn
    have hle : (r - 1) * (n + m) + 1 ≤ r * n + 1 := by
      zify [show 1 ≤ r by omega] at hunb ⊢
      nlinarith
    exact max_le hun (hle.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hun)))
  · exact example_unbalanced_lower_even hr heven hmn hord (Nat.dvd_of_mod_eq_zero h0)
  · by_cases hr4 : r = 4
    · subst hr4; exact example_unbalanced_lower_r4 hmn (by simpa using hord)
    · have hr5 : 5 ≤ r := by rcases heven with ⟨k, rfl⟩; omega
      refine max_le (example_unbalanced_lower_even_uncond hr heven hmn) ?_
      exact affinePlane_blowup_mod_sub_three_ramsey_lower hr5 hord hsub3
        (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · have hr4 : 4 ≤ r := by
      rcases heven with ⟨k, rfl⟩; omega
    refine max_le (example_unbalanced_lower_even_uncond hr heven hmn) ?_
    exact affinePlane_blowup_mod_sub_two_ramsey_lower hr4 hord hsub2
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · refine max_le (example_unbalanced_lower_even_uncond hr heven hmn) ?_
    exact affinePlane_blowup_mod_pred_ramsey_lower hord hpred
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · refine max_le (example_unbalanced_lower_even_uncond hr heven hmn) ?_
    exact affinePlane_doubleStar_of_general_position hord hlge hgp
  · refine max_le (example_unbalanced_lower_even_uncond hr heven hmn) ?_
    exact affinePlane_doubleStar_of_large_or_sub hord hlarge

private lemma coord_affineLine_collinear {K : Type*} [Field K]
    {l : Configuration.AffinePlaneLine K} {p₁ p₂ p : K × K}
    (h12 : p₁ ≠ p₂) (hp1 : p₁ ∈ l) (hp2 : p₂ ∈ l) (hp : p ∈ l) :
    ∃ c : K, c • (p₂ - p₁) = p - p₁ := by
  let m : AffineSubspace K (K × K) := AffineSubspace.mk' p₁ (Submodule.span K {p₂ - p₁})
  have hm_dir : Module.finrank K m.direction = 1 := by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (sub_ne_zero.mpr h12.symm)
  let m' : Configuration.AffinePlaneLine K := ⟨m, hm_dir⟩
  have hm1 : p₁ ∈ m' := by
    change p₁ ∈ m
    exact AffineSubspace.self_mem_mk' p₁ _
  have hm2 : p₂ ∈ m' := by
    change p₂ ∈ m
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    exact Submodule.subset_span rfl
  have hl_eq : l = m' :=
    (Configuration.AffinePlane.existsUnique_line (L := Configuration.AffinePlaneLine K) h12).unique
      ⟨hp1, hp2⟩ ⟨hm1, hm2⟩
  have hpm : p ∈ m := by
    change p ∈ (m' : Configuration.AffinePlaneLine K)
    exact hl_eq ▸ hp
  rw [AffineSubspace.mem_mk', vsub_eq_sub] at hpm
  exact Submodule.mem_span_singleton.mp hpm

/-- Coordinate affine-plane `k % (r - 1) = 1` construction: over any finite field `K` of
cardinality `r - 1`, the parabola `{(x, x ^ 2) | x : K}` forms a `(r - 1, 2)`-arc, giving
`(r - 1) * k + 1 ≤ R_r(G)` for every connected graph `G` on `k + 2` vertices whenever
`k % (r - 1) = 1`. -/
theorem affinePlane_coord_mod1_ramsey_lower {K : Type*} [Field K] [Fintype K]
    {r k : ℕ} (hcard : Fintype.card K = r - 1) (hmod : k % (r - 1) = 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  have hord : Configuration.AffinePlane.order (K × K) (Configuration.AffinePlaneLine K) =
      r - 1 := by
    rw [Configuration.affineOrder_coord_eq_card, Nat.card_eq_fintype_card, hcard]
  have hq2 : 2 ≤ Configuration.AffinePlane.order (K × K) (Configuration.AffinePlaneLine K) :=
    Configuration.AffinePlane.two_le_order
  set q := r - 1
  have hq_ge2 : 2 ≤ q := by omega
  have hk_eq : k = q * (k / q) + 1 := by
    have := Nat.div_add_mod k q
    omega
  let T : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, x ^ 2)
  have hTcard : T.card = q * 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
      Finset.card_univ, hcard, mul_one]
  refine affinePlane_weighted_subset_bound hord rfl hG hW T 1 hk_eq hTcard ?_
  rintro S ⟨l, hl⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨p₁, hp1, p₂, hp2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ T).card)
  have hne3 : (((S ∩ T).erase p₁).erase p₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hp2⟩),
      Finset.card_erase_of_mem hp1]
    omega
  obtain ⟨p₃, hp3'⟩ := hne3
  have h23 : p₂ ≠ p₃ := (Finset.ne_of_mem_erase hp3').symm
  have hp3'' := Finset.mem_of_mem_erase hp3'
  have h13 : p₁ ≠ p₃ := (Finset.ne_of_mem_erase hp3'').symm
  have hp3 := Finset.mem_of_mem_erase hp3''
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hp1).2 with ⟨x₁, -, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hp2).2 with ⟨x₂, -, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hp3).2 with ⟨x₃, -, rfl⟩
  have hx13 : x₁ ≠ x₃ := fun h ↦ h13 (by subst h; rfl)
  have hx23 : x₂ ≠ x₃ := fun h ↦ h23 (by subst h; rfl)
  obtain ⟨c, hc⟩ := coord_affineLine_collinear h12
    ((hl _).mp (Finset.mem_inter.mp hp1).1)
    ((hl _).mp (Finset.mem_inter.mp hp2).1)
    ((hl _).mp (Finset.mem_inter.mp hp3).1)
  have hc1 : c * (x₂ - x₁) = x₃ - x₁ := by simpa using congrArg Prod.fst hc
  have hc2 : c * (x₂ ^ 2 - x₁ ^ 2) = x₃ ^ 2 - x₁ ^ 2 := by simpa using congrArg Prod.snd hc
  have hprod : c * (x₂ - x₁) * (x₂ + x₁) = (x₃ - x₁) * (x₃ + x₁) := by
    calc c * (x₂ - x₁) * (x₂ + x₁)
        = c * (x₂ ^ 2 - x₁ ^ 2) := by ring
      _ = x₃ ^ 2 - x₁ ^ 2 := hc2
      _ = (x₃ - x₁) * (x₃ + x₁) := by ring
  rw [hc1] at hprod
  have hx31 : x₃ - x₁ ≠ 0 := sub_ne_zero.mpr hx13.symm
  have hsum : x₂ + x₁ = x₃ + x₁ := mul_left_cancel₀ hx31 hprod
  exact hx23 (add_right_cancel hsum)

private def zmod7ThreeArc : Finset (ZMod 7 × ZMod 7) :=
  {(0, 3), (0, 5), (1, 1), (1, 6), (2, 0), (2, 1), (2, 3), (2, 5), (3, 0), (3, 1), (3, 3),
   (3, 6), (4, 0), (5, 0), (5, 2), (5, 5), (5, 6), (6, 1), (6, 3), (6, 5), (6, 6)}

private lemma zmod7ThreeArc_card : zmod7ThreeArc.card = 21 := by decide

private lemma zmod7ThreeArc_line_bound :
    ∀ a b d : ZMod 7, a ≠ 0 ∨ b ≠ 0 →
      (zmod7ThreeArc.filter fun p : ZMod 7 × ZMod 7 ↦ a * p.1 + b * p.2 = d).card ≤ 4 := by
  decide

private lemma coord_affineLine_linear_iff {K : Type*} [Field K]
    (l : Configuration.AffinePlaneLine K) :
    ∃ a b d : K, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ p : K × K, p ∈ l ↔ a * p.1 + b * p.2 = d := by
  obtain ⟨p₁, p₂, h12, hp1, hp2⟩ := Configuration.AffinePlane.exists_pair_mem_line l
  let a : K := -(p₂.2 - p₁.2)
  let b : K := p₂.1 - p₁.1
  let d : K := a * p₁.1 + b * p₁.2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    exact h12 (Prod.ext (sub_eq_zero.mp h0.2).symm (sub_eq_zero.mp (neg_eq_zero.mp h0.1)).symm)
  refine ⟨a, b, d, hab, fun p ↦ ⟨fun hp ↦ ?_, fun hlin ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := coord_affineLine_collinear h12 hp1 hp2 hp
    have hx : p.1 = p₁.1 + c * (p₂.1 - p₁.1) := eq_add_of_sub_eq' (congrArg Prod.fst hc).symm
    have hy : p.2 = p₁.2 + c * (p₂.2 - p₁.2) := eq_add_of_sub_eq' (congrArg Prod.snd hc).symm
    dsimp only [a, b, d]; rw [hx, hy]; ring
  · let m : AffineSubspace K (K × K) := AffineSubspace.mk' p₁ (Submodule.span K {p₂ - p₁})
    have hm_dir : Module.finrank K m.direction = 1 := by
      rw [AffineSubspace.direction_mk']; exact finrank_span_singleton (sub_ne_zero.mpr h12.symm)
    let m' : Configuration.AffinePlaneLine K := ⟨m, hm_dir⟩
    have hm1 : p₁ ∈ m' := by change p₁ ∈ m; exact AffineSubspace.self_mem_mk' p₁ _
    have hm2 : p₂ ∈ m' := by
      change p₂ ∈ m; rw [AffineSubspace.mem_mk', vsub_eq_sub]; exact Submodule.subset_span rfl
    have hl_eq : l = m' :=
      (Configuration.AffinePlane.existsUnique_line (L := Configuration.AffinePlaneLine K)
        h12).unique ⟨hp1, hp2⟩ ⟨hm1, hm2⟩
    rw [hl_eq]
    change p ∈ m
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    have hzero : a * (p.1 - p₁.1) + b * (p.2 - p₁.2) = 0 := by
      dsimp only [d] at hlin; linear_combination hlin
    have ha' : p₂.2 - p₁.2 = -a := by dsimp only [a]; ring
    rcases hab with ha | hb
    · refine ⟨(p.2 - p₁.2) * (-a)⁻¹, Prod.ext ?_ ?_⟩
      · change (p.2 - p₁.2) * (-a)⁻¹ * b = p.1 - p₁.1
        have hmul : a * ((p.2 - p₁.2) * (-a)⁻¹ * b) = a * (p.1 - p₁.1) := by
          have ha_ne : -a ≠ 0 := neg_ne_zero.mpr ha
          calc a * ((p.2 - p₁.2) * (-a)⁻¹ * b)
              = ((-a) * (-a)⁻¹) * (-(b * (p.2 - p₁.2))) := by ring
            _ = a * (p.1 - p₁.1) := by rw [mul_inv_cancel₀ ha_ne]; linear_combination -hzero
        exact mul_left_cancel₀ ha hmul
      · change (p.2 - p₁.2) * (-a)⁻¹ * (p₂.2 - p₁.2) = p.2 - p₁.2
        rw [ha', mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr ha), mul_one]
    · refine ⟨(p.1 - p₁.1) * b⁻¹, Prod.ext ?_ ?_⟩
      · change (p.1 - p₁.1) * b⁻¹ * b = p.1 - p₁.1
        rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      · change (p.1 - p₁.1) * b⁻¹ * (p₂.2 - p₁.2) = p.2 - p₁.2
        have hmul : b * ((p.1 - p₁.1) * b⁻¹ * (p₂.2 - p₁.2)) = b * (p.2 - p₁.2) := by
          calc b * ((p.1 - p₁.1) * b⁻¹ * (p₂.2 - p₁.2))
              = (b * b⁻¹) * (-(a * (p.1 - p₁.1))) := by rw [ha']; ring
            _ = b * (p.2 - p₁.2) := by rw [mul_inv_cancel₀ hb]; linear_combination -hzero
        exact mul_left_cancel₀ hb hmul

/-- Coordinate affine-plane `(21, 4)`-arc construction on `ZMod 7 × ZMod 7` (`r = 8`, `k = 3`):
for every connected graph `G` on `5` vertices, `22 ≤ R_8(G)`. -/
theorem affinePlane_zmod7_k3_ramsey_lower {W : Type*} [Fintype W] {G : SimpleGraph W}
    (hG : G.Connected) (hW : Fintype.card W = 5) :
    (8 - 1) * 3 + 1 ≤ edgeRamseyNumber (fun _ : Fin 8 ↦ G) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hord : Configuration.AffinePlane.order (ZMod 7 × ZMod 7)
      (Configuration.AffinePlaneLine (ZMod 7)) = 7 := by
    rw [Configuration.affineOrder_coord_eq_card, Nat.card_eq_fintype_card, ZMod.card]
  refine affinePlane_weighted_subset_bound hord (by omega) hG hW zmod7ThreeArc 3 (by decide)
    (by rw [zmod7ThreeArc_card]) ?_
  rintro S ⟨l, hl⟩
  obtain ⟨a, b, d, hab, hlin⟩ := coord_affineLine_linear_iff l
  have hsub : S ∩ zmod7ThreeArc ⊆
      zmod7ThreeArc.filter fun p : ZMod 7 × ZMod 7 ↦ a * p.1 + b * p.2 = d := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpS, hpA⟩
    exact Finset.mem_filter.mpr ⟨hpA, (hlin p).mp ((hl p).mp hpS)⟩
  exact (Finset.card_le_card hsub).trans (zmod7ThreeArc_line_bound a b d hab)

/-- Coordinate affine-plane Section 4 Example (i) (`main.tex:714`) for odd `r ≥ 3` over any
finite field `K` of size `r - 1` when `(n + m) % (r - 1) = 1`. -/
theorem example_unbalanced_lower_odd_coord_mod1 {K : Type*} [Field K] [Fintype K]
    {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hmod : (n + m) % (r - 1) = 1) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_odd_uncond hr hodd hmn)
    (affinePlane_coord_mod1_ramsey_lower hcard hmod
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Coordinate affine-plane Section 4 Example (ii) (`main.tex:715`) for even `r ≥ 3` over any
finite field `K` of size `r - 1` when `(n + m) % (r - 1) = 1`. -/
theorem example_unbalanced_lower_even_coord_mod1 {K : Type*} [Field K] [Fintype K]
    {r n m : ℕ} (hr : 3 ≤ r) (heven : Even r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hmod : (n + m) % (r - 1) = 1) :
    max (max (max (r * n + 1) ((r - 1) * n + 2 * m + 2)) (2 * (r - 1) * m + 1))
        ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_even_uncond hr heven hmn)
    (affinePlane_coord_mod1_ramsey_lower hcard hmod
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Section 4 Example (ii) (`main.tex:715`) for `r = 8` and `n + m = 3` (including
`(r, n, m) = (8, 2, 1)`), proved unconditionally via the `(21, 4)`-arc on `ZMod 7 × ZMod 7`. -/
theorem example_unbalanced_lower_r8_k3 {n m : ℕ} (hmn : m ≤ n) (hsum : n + m = 3) :
    max (max (max (8 * n + 1) ((8 - 1) * n + 2 * m + 2)) (2 * (8 - 1) * m + 1))
        ((8 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 8 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond (r := 8) (by omega) (by decide) hmn) ?_
  have hcard : Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = 5 := by
    rw [doubleStar_card_eq, hsum]
  simpa [hsum] using affinePlane_zmod7_k3_ramsey_lower (isTree_doubleStar n m).1 hcard

/-- Extended general-position Section 4 Example (i) (`main.tex:714`) covering all `r - 1 ≤ n + m`
with `((r - 1) - (n + m) % (r - 1) - 1) * ((r - 1) - (n + m) % (r - 1) - 2) <
((n + m) / (r - 1) + 1) * ((n + m) / (r - 1)) * (r - 1)` (in particular all `n + m ≥ 2(r - 1)`
for `r ≤ 9`). -/
theorem example_unbalanced_lower_odd_mul_gp {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hlge : r - 1 ≤ n + m)
    (hgp : (((r - 1) - (n + m) % (r - 1)) - 1) *
        (((r - 1) - (n + m) % (r - 1)) - 2) <
      ((n + m) / (r - 1) + 1) * ((n + m) / (r - 1)) * (r - 1)) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_odd_uncond hr hodd hmn) ?_
  by_cases h0 : (n + m) % (r - 1) = 0
  · have haff := affinePlane_blowup_ramsey_lower (r := r) (k := n + m) hord
      (Nat.dvd_of_mod_eq_zero h0) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    omega
  · exact affinePlane_blowup_general_position_mul_ramsey_lower hord hlge h0 hgp
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

/-- Extended general-position Section 4 Example (ii) (`main.tex:715`) covering all `r - 1 ≤ n + m`
with `((r - 1) - (n + m) % (r - 1) - 1) * ((r - 1) - (n + m) % (r - 1) - 2) <
((n + m) / (r - 1) + 1) * ((n + m) / (r - 1)) * (r - 1)` (in particular all `n + m ≥ 2(r - 1)`
for `r ≤ 9`). -/
theorem example_unbalanced_lower_even_mul_gp {r n m : ℕ} (hr : 3 ≤ r) (heven : Even r) (hmn : m ≤ n)
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hlge : r - 1 ≤ n + m)
    (hgp : (((r - 1) - (n + m) % (r - 1)) - 1) *
        (((r - 1) - (n + m) % (r - 1)) - 2) <
      ((n + m) / (r - 1) + 1) * ((n + m) / (r - 1)) * (r - 1)) :
    max (max (max (r * n + 1) ((r - 1) * n + 2 * m + 2)) (2 * (r - 1) * m + 1))
        ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond hr heven hmn) ?_
  by_cases h0 : (n + m) % (r - 1) = 0
  · have haff := affinePlane_blowup_ramsey_lower (r := r) (k := n + m) hord
      (Nat.dvd_of_mod_eq_zero h0) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    omega
  · exact affinePlane_blowup_general_position_mul_ramsey_lower hord hlge h0 hgp
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

/-- Unconditional Section 4 Example (ii) (`main.tex:715`) for `r = 8` and all `1 ≤ m ≤ n`,
realized via `ZMod 7 × ZMod 7`: combines divisibility (`k % 7 = 0`), parabola `(7, 2)`-arcs
(`k % 7 = 1`), `m = n` (`k = 2`), the explicit `(21, 4)`-arc (`k = 3`), the three-line +
three-point blocking complement (`k % 7 = 4`), two-line and one-line complements
(`k % 7 ∈ {5, 6}`), and general-position multi-line subtraction (`k ≥ 9`). -/
theorem example_unbalanced_lower_r8_zmod7 {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    max (max (max (8 * n + 1) ((8 - 1) * n + 2 * m + 2)) (2 * (8 - 1) * m + 1))
        ((8 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 8 ↦ doubleStar n m) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hord : Configuration.AffinePlane.order (ZMod 7 × ZMod 7)
      (Configuration.AffinePlaneLine (ZMod 7)) = 7 := by
    rw [Configuration.affineOrder_coord_eq_card, Nat.card_eq_fintype_card, ZMod.card]
  have hmod : (n + m) % 7 = 0 ∨ (n + m) % 7 = 1 ∨ (n + m) % 7 = 2 ∨ (n + m) % 7 = 3 ∨
      (n + m) % 7 = 4 ∨ (n + m) % 7 = 5 ∨ (n + m) % 7 = 6 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact example_unbalanced_lower_even (r := 8) (by omega) (by decide) hmn (by simpa using hord)
      (Nat.dvd_of_mod_eq_zero h0)
  · exact example_unbalanced_lower_even_coord_mod1 (K := ZMod 7) (r := 8) (by omega) (by decide) hmn
      (by rw [ZMod.card]) h1
  · by_cases hlt : n + m < 7
    · refine example_unbalanced_lower_even_cases (r := 8) (by omega) (by decide) hmn
        (by simpa using hord) (Or.inr (Or.inl (by omega)))
    · refine example_unbalanced_lower_even_mul_gp (r := 8) (by omega) (by decide) hmn
        (by simpa using hord) (by omega) ?_
      have hq : 1 ≤ (n + m) / 7 := Nat.div_pos (by omega) (by decide)
      rw [show (8 : ℕ) - 1 = 7 by rfl, h2]
      norm_num
      nlinarith
  · by_cases hlt : n + m < 7
    · exact example_unbalanced_lower_r8_k3 hmn (by omega)
    · refine example_unbalanced_lower_even_mul_gp (r := 8) (by omega) (by decide) hmn
        (by simpa using hord) (by omega) ?_
      have hq : 1 ≤ (n + m) / 7 := Nat.div_pos (by omega) (by decide)
      rw [show (8 : ℕ) - 1 = 7 by rfl, h3]
      norm_num
      nlinarith
  · refine max_le (example_unbalanced_lower_even_uncond (r := 8) (by omega) (by decide) hmn) ?_
    exact affinePlane_blowup_mod_sub_three_ramsey_lower (r := 8) (by omega)
      (by simpa using hord) (by simpa using h4) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · refine max_le (example_unbalanced_lower_even_uncond (r := 8) (by omega) (by decide) hmn) ?_
    exact affinePlane_blowup_mod_sub_two_ramsey_lower (r := 8) (by omega)
      (by simpa using hord) (by simpa using h5) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
  · refine max_le (example_unbalanced_lower_even_uncond (r := 8) (by omega) (by decide) hmn) ?_
    exact affinePlane_blowup_mod_pred_ramsey_lower (r := 8)
      (by simpa using hord) (by simpa using h6) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

/-- Coordinate affine-plane Section 4 Example (i) (`main.tex:714`) for odd `r ≥ 3` over any
finite field `K` of size `r - 1` (in any characteristic) when `(n + m) % (r - 1) = r - 5`. -/
theorem example_unbalanced_lower_odd_coord_mod_sub4 {K : Type*} [Field K] [Fintype K]
    {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hmod : (n + m) % (r - 1) = r - 5) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_odd_uncond hr hodd hmn)
    (affinePlane_coord_mod_sub_four_ramsey_lower hcard hmod
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Coordinate affine-plane Section 4 Example (ii) (`main.tex:715`) for even `r ≥ 3` over any
finite field `K` of size `r - 1` (in any characteristic) when `(n + m) % (r - 1) = r - 5`. -/
theorem example_unbalanced_lower_even_coord_mod_sub4 {K : Type*} [Field K] [Fintype K]
    {r n m : ℕ} (hr : 3 ≤ r) (heven : Even r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hmod : (n + m) % (r - 1) = r - 5) :
    max (max (max (r * n + 1) ((r - 1) * n + 2 * m + 2)) (2 * (r - 1) * m + 1))
        ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_even_uncond hr heven hmn)
    (affinePlane_coord_mod_sub_four_ramsey_lower hcard hmod
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Unconditional `9`-color lower bound `29 ≤ R_9(S_{n, m})` for `n + m = 3` (including
`(r, n, m) = (9, 2, 1)`), proved via Denniston's `(28, 4)`-arc in `AG(2, 8)`. -/
theorem example_unbalanced_lower_r9_k3 {n m : ℕ} (hmn : m ≤ n) (hsum : n + m = 3) :
    max (max (9 * n + m + 2) (2 * (9 - 1) * m + 1)) ((9 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 9 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_odd_uncond (r := 9) (by omega) (by decide) hmn) ?_
  have hcard : Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = 5 := by
    rw [doubleStar_card_eq, hsum]
  have h := ag28_k3_ramsey_lower (r := 9) le_rfl (isTree_doubleStar n m).1 hcard
  omega

/-- Unconditional `10`-color lower bound `29 ≤ R_{10}(S_{n, m})` for `n + m = 3` (including
`(r, n, m) = (10, 2, 1)`), proved via Denniston's `(28, 4)`-arc in `AG(2, 8)`. -/
theorem example_unbalanced_lower_r10_k3 {n m : ℕ} (hmn : m ≤ n) (hsum : n + m = 3) :
    max (max (max (10 * n + 1) ((10 - 1) * n + 2 * m + 2)) (2 * (10 - 1) * m + 1))
        ((10 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 10 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond (r := 10) (by omega) (by decide) hmn) ?_
  have hcard : Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = 5 := by
    rw [doubleStar_card_eq, hsum]
  have h := ag28_k3_ramsey_lower (r := 10) (by omega) (isTree_doubleStar n m).1 hcard
  omega

/-- Unconditional `9`-color lower bound `33 ≤ R_9(S_{n, m})` for `n + m = 4` (including
`(r, n, m) = (9, 3, 1)`), proved via an explicit `(32, 5)`-arc in `AG(2, 8)`. -/
theorem example_unbalanced_lower_r9_k4 {n m : ℕ} (hmn : m ≤ n) (hsum : n + m = 4) :
    max (max (9 * n + m + 2) (2 * (9 - 1) * m + 1)) ((9 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 9 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_odd_uncond (r := 9) (by omega) (by decide) hmn) ?_
  have hcard : Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = 6 := by
    rw [doubleStar_card_eq, hsum]
  have h := ag28_k4_ramsey_lower (r := 9) le_rfl (isTree_doubleStar n m).1 hcard
  omega

/-- Unconditional `12`-color lower bound `34 ≤ R_{12}(S_{n, m})` for `1 ≤ m ≤ n` and
`n + m = 3` (including `(r, n, m) = (12, 2, 1)`), proved via an `11`-color `2`-subspace
partition of `𝔽_2^5` (`Fin 32`) plus a color-`11` star `K_{1, 32}` on `Option (Fin 32)`. -/
theorem example_unbalanced_lower_r12_k3 {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsum : n + m = 3) :
    max (max (max (12 * n + 1) ((12 - 1) * n + 2 * m + 2)) (2 * (12 - 1) * m + 1))
        ((12 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 12 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond (r := 12) (by omega) (by decide) hmn) ?_
  have hval : (12 - 1) * (n + m) + 1 = 34 := by omega
  rw [hval]
  exact r12_k3_ramsey_lower (by omega) hm hsum

/-- Coordinate affine-plane Section 4 Example (i) (`main.tex:714`) for odd `r ≥ 3` over any
finite field `K` of size `r - 1` whenever `r - 1 ≤ n + m` (no divisibility or characteristic
assumption). -/
theorem example_unbalanced_lower_odd_coord_ge_order {K : Type*} [Field K] [Fintype K]
    {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hge : r - 1 ≤ n + m) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_odd_uncond hr hodd hmn)
    (affinePlane_coord_ge_order_ramsey_lower hcard hge
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Coordinate affine-plane Section 4 Example (ii) (`main.tex:715`) for even `r ≥ 3` over any
finite field `K` of size `r - 1` whenever `r - 1 ≤ n + m` (no divisibility or characteristic
assumption). -/
theorem example_unbalanced_lower_even_coord_ge_order {K : Type*} [Field K] [Fintype K]
    {r n m : ℕ} (hr : 3 ≤ r) (heven : Even r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hge : r - 1 ≤ n + m) :
    max (max (max (r * n + 1) ((r - 1) * n + 2 * m + 2)) (2 * (r - 1) * m + 1))
        ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_even_uncond hr heven hmn)
    (affinePlane_coord_ge_order_ramsey_lower hcard hge
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Unconditional `10`-color lower bound `37 ≤ R_{10}(S_{n, m})` for `n + m = 4` (including
`(r, n, m) = (10, 3, 1)`), proved via an explicit `(36, 5)`-arc in `AG(2, 9)`. -/
theorem example_unbalanced_lower_r10_k4 {n m : ℕ} (hmn : m ≤ n) (hsum : n + m = 4) :
    max (max (max (10 * n + 1) ((10 - 1) * n + 2 * m + 2)) (2 * (10 - 1) * m + 1))
        ((10 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 10 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond (r := 10) (by omega) (by decide) hmn) ?_
  have hcard : Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = 6 := by
    rw [doubleStar_card_eq, hsum]
  have h := ag29_k4_ramsey_lower (r := 10) le_rfl (isTree_doubleStar n m).1 hcard
  omega

/-- Unconditional `10`-color lower bound `46 ≤ R_{10}(S_{n, m})` for `n + m = 5` (including
`(r, n, m) = (10, 4, 1)` and `(10, 3, 2)`), proved via an explicit `(45, 6)`-arc in
`AG(2, 9)`. -/
theorem example_unbalanced_lower_r10_k5 {n m : ℕ} (hmn : m ≤ n) (hsum : n + m = 5) :
    max (max (max (10 * n + 1) ((10 - 1) * n + 2 * m + 2)) (2 * (10 - 1) * m + 1))
        ((10 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 10 ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_even_uncond (r := 10) (by omega) (by decide) hmn) ?_
  have hcard : Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = 7 := by
    rw [doubleStar_card_eq, hsum]
  have h := ag29_k5_ramsey_lower (r := 10) le_rfl (isTree_doubleStar n m).1 hcard
  omega

/-- Unconditional Section 4 Example (i) (`main.tex:714`) for `r = 9` and all `1 ≤ m ≤ n`,
combining `m = n` (`n + m = 2`), `AG(2, 8)` arcs (`n + m ∈ {3, 4}`), modular affine-plane
constructions on `GaloisField 2 3` (`n + m ∈ {5, 6, 7}`), and the dual-conic coordinate bound
(`n + m ≥ 8`). -/
theorem example_unbalanced_lower_r9 {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    max (max (9 * n + m + 2) (2 * (9 - 1) * m + 1)) ((9 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 9 ↦ doubleStar n m) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]; norm_num
  have hord : Configuration.AffinePlane.order (GaloisField 2 3 × GaloisField 2 3)
      (Configuration.AffinePlaneLine (GaloisField 2 3)) = 8 := by
    rw [Configuration.affineOrder_coord_eq_card, GaloisField.card 2 3 (by decide)]; norm_num
  by_cases hge : 8 ≤ n + m
  · exact example_unbalanced_lower_odd_coord_ge_order (K := GaloisField 2 3)
      (r := 9) (by omega) (by decide) hmn hcard hge
  · have hcases : n + m = 2 ∨ n + m = 3 ∨ n + m = 4 ∨ n + m = 5 ∨ n + m = 6 ∨ n + m = 7 := by
      omega
    rcases hcases with h2 | h3 | h4 | h5 | h6 | h7
    · refine example_unbalanced_lower_odd_cases (r := 9) (by omega) (by decide) hmn
        (by simpa using hord) (Or.inr (Or.inl (by omega)))
    · exact example_unbalanced_lower_r9_k3 hmn h3
    · exact example_unbalanced_lower_r9_k4 hmn h4
    · refine example_unbalanced_lower_odd_cases (r := 9) (by omega) (by decide) hmn
        (by simpa using hord) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · refine example_unbalanced_lower_odd_cases (r := 9) (by omega) (by decide) hmn
        (by simpa using hord) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · refine example_unbalanced_lower_odd_cases (r := 9) (by omega) (by decide) hmn
        (by simpa using hord)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))

/-- Unconditional Section 4 Example (ii) (`main.tex:715`) for `r = 10` and all `1 ≤ m ≤ n`
(including `(10, 3, 1)`), combining `m = n` (`n + m = 2`), `AG(2, 8)` / `AG(2, 9)` arcs
(`n + m ∈ {3, 4, 5}`), modular affine-plane constructions on `GaloisField 3 2`
(`n + m ∈ {6, 7, 8}`), and the dual-conic coordinate bound (`n + m ≥ 9`). -/
theorem example_unbalanced_lower_r10 {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    max (max (max (10 * n + 1) ((10 - 1) * n + 2 * m + 2)) (2 * (10 - 1) * m + 1))
        ((10 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 10 ↦ doubleStar n m) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
  have hord : Configuration.AffinePlane.order (GaloisField 3 2 × GaloisField 3 2)
      (Configuration.AffinePlaneLine (GaloisField 3 2)) = 9 := by
    rw [Configuration.affineOrder_coord_eq_card, GaloisField.card 3 2 (by decide)]; norm_num
  by_cases hge : 9 ≤ n + m
  · exact example_unbalanced_lower_even_coord_ge_order (K := GaloisField 3 2)
      (r := 10) (by omega) (by decide) hmn hcard hge
  · have hcases : n + m = 2 ∨ n + m = 3 ∨ n + m = 4 ∨ n + m = 5 ∨
        n + m = 6 ∨ n + m = 7 ∨ n + m = 8 := by
      omega
    rcases hcases with h2 | h3 | h4 | h5 | h6 | h7 | h8
    · refine example_unbalanced_lower_even_cases (r := 10) (by omega) (by decide) hmn
        (by simpa using hord) (Or.inr (Or.inl (by omega)))
    · exact example_unbalanced_lower_r10_k3 hmn h3
    · exact example_unbalanced_lower_r10_k4 hmn h4
    · exact example_unbalanced_lower_r10_k5 hmn h5
    · refine example_unbalanced_lower_even_cases (r := 10) (by omega) (by decide) hmn
        (by simpa using hord) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · refine example_unbalanced_lower_even_cases (r := 10) (by omega) (by decide) hmn
        (by simpa using hord) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · refine example_unbalanced_lower_even_cases (r := 10) (by omega) (by decide) hmn
        (by simpa using hord)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))

/-- Coordinate affine-plane Section 4 Example (i) (`main.tex:714`) for odd `r ≥ 3` over any
finite field `K` of size `r - 1` (in any characteristic) at `n + m = (r - 2) / 2`. -/
theorem example_unbalanced_lower_odd_coord_half_order {K : Type*} [Field K] [Fintype K]
    {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hk : n + m = (r - 2) / 2) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_odd_uncond hr hodd hmn)
    (affinePlane_coord_half_order_ramsey_lower hcard hk
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Coordinate affine-plane Section 4 Example (ii) (`main.tex:715`) for even `r ≥ 3` over any
finite field `K` of size `r - 1` (in any characteristic) at `n + m = (r - 2) / 2`. -/
theorem example_unbalanced_lower_even_coord_half_order {K : Type*} [Field K] [Fintype K]
    {r n m : ℕ} (hr : 3 ≤ r) (heven : Even r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hk : n + m = (r - 2) / 2) :
    max (max (max (r * n + 1) ((r - 1) * n + 2 * m + 2)) (2 * (r - 1) * m + 1))
        ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_even_uncond hr heven hmn)
    (affinePlane_coord_half_order_ramsey_lower hcard hk
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Unconditional `12`-color lower bound `56 ≤ R_{12}(S_{n, m})` for `m ≤ n` and `n + m = 5`
(including `(r, n, m) = (12, 4, 1)` and `(12, 3, 2)`), proved via the complement of all
`11` dual-conic lines on `ZMod 11 × ZMod 11`. -/
theorem example_unbalanced_lower_r12_k5 {n m : ℕ} (hmn : m ≤ n) (hsum : n + m = 5) :
    max (max (max (12 * n + 1) ((12 - 1) * n + 2 * m + 2)) (2 * (12 - 1) * m + 1))
        ((12 - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin 12 ↦ doubleStar n m) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact example_unbalanced_lower_even_coord_half_order (K := ZMod 11)
    (r := 12) (by omega) (by decide) hmn (by rw [ZMod.card]) (by omega)

/-- Coordinate affine-plane characteristic-`2` Denniston Section 4 Example (i) (`main.tex:714`)
for odd `r ≥ 3` over any finite field `K` of characteristic `2` and size `r - 1` when
`n + m = Nat.card H - 1` for an additive subgroup `H : AddSubgroup K` with
`1 < Nat.card H < Fintype.card K` (covering `n + m = 2^a - 1` for all `1 < 2^a < r - 1`). -/
theorem example_unbalanced_lower_odd_coord_char2_denniston {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {r n m : ℕ} (hr : 3 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (H : AddSubgroup K)
    (hH1 : 1 < Nat.card H) (hHq : Nat.card H < Fintype.card K)
    (hk : n + m = Nat.card H - 1) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) :=
  max_le (example_unbalanced_lower_odd_uncond hr hodd hmn)
    (affinePlane_coord_char2_denniston_ramsey_lower h2 hcard H hH1 hHq hk
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m))

/-- Coordinate affine-plane characteristic-`2` Section 4 Example (i) (`main.tex:714`) at
`n + m = 3` (including `(r, n, m) = (17, 2, 1)`, `(33, 2, 1)`, ...) for every finite field `K`
of characteristic `2` and cardinality `r - 1 ≥ 5` (i.e., `|K| = 2^d ≥ 8`). -/
theorem example_unbalanced_lower_odd_coord_char2_k3 {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {r n m : ℕ} (hr : 6 ≤ r) (hodd : Odd r) (hmn : m ≤ n)
    (hcard : Fintype.card K = r - 1) (hsum : n + m = 3) :
    max (max (r * n + m + 2) (2 * (r - 1) * m + 1)) ((r - 1) * (n + m) + 1) ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n m) := by
  refine max_le (example_unbalanced_lower_odd_uncond (by omega) hodd hmn) ?_
  have hcardW : Fintype.card (Option (Fin n) ⊕ Option (Fin m)) = 5 := by
    rw [doubleStar_card_eq, hsum]
  have h := affinePlane_coord_char2_k3_ramsey_lower h2 hcard (by omega)
    (isTree_doubleStar n m).1 hcardW
  simpa [hsum] using h

end UnbalancedExamples

end Papers.arxiv_2403_05677
