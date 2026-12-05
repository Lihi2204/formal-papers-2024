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

public import Papers.arxiv_2403_05677.BipartiteLower
public import Papers.arxiv_2403_05677.BipartiteUpper
public import Papers.arxiv_2403_05677.Multicolor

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
  - `Papers.arxiv_2403_05677.affinePlane_blowup_mod_pred_ramsey_lower`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r3`,
    `Papers.arxiv_2403_05677.example_unbalanced_lower_r4` (divisibility-free affine-plane
    constructions).

## Source correspondence

`main.tex` (`arXiv:2403.05677v1`):
- Abstract & Section 1 (`L188`, `L225`, `L317`, `L366–368`): `thm_HJ_balanced`, `thm_GHK_balanced`.
- Section 1.3 (`L347–361`): `combined_bipartite_bounds_refuted`, `combined_bipartite_bounds`.
- Section 4 (`L697–703`): `thm_RS_odd`, `thm_RS_even`, `thm_RS_exact_condition`.
- Section 4 (`L709–727`): `example_unbalanced_lower_odd`, `example_unbalanced_lower_even`,
  `example_unbalanced_lower_odd_uncond`, `example_unbalanced_lower_even_uncond`,
  `example_unbalanced_lower_r3`, `example_unbalanced_lower_r4`.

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

/-- Counterexample to the literal combined display at `main.tex:356` (writing `R_r^{bip}(G)`
instead of `R_r^{bip}(S_{n,n})` for balanced bipartite graphs `G` on `2n + 2` vertices): for
`r = 4`, `n = 1`, and the empty graph `⊥` on `4` vertices, `IsBalancedBipartite (⊥) 2` holds,
yet `R_4^{bip}(⊥) ≤ 2 < 6 = 5 * 1 + 1`. -/
theorem combined_bipartite_bounds_refuted :
    ∃ (r n : ℕ) (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      3 ≤ r ∧ 1 ≤ n ∧ IsBalancedBipartite G (n + 1) ∧
        ¬ (((5 * n + 1 : ℕ) : ℕ∞) ≤ bipartiteRamseyNumber (fun _ : Fin r ↦ G)) := by
  refine ⟨4, 1, Fin 4, inferInstance, ⊥, by omega, by omega, isBalancedBipartite_bot 2, ?_⟩
  intro hle
  have hup : bipartiteRamseyNumber (fun _ : Fin 4 ↦ (⊥ : SimpleGraph (Fin 4))) ≤ (2 : ℕ∞) := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, bipartiteRamseyNumber_le_coe_iff (by omega),
      isEdgeRamsey_iff]
    intro C
    refine ⟨0, ⟨⟨⟨(Fintype.equivFinOfCardEq (by simp)).symm, fun {a b} h ↦ by simp at h⟩,
      (Fintype.equivFinOfCardEq (by simp)).symm.injective⟩⟩⟩
  have hcontra : ((6 : ℕ) : ℕ∞) ≤ (2 : ℕ∞) := hle.trans hup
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
        ((Nat.floor (thm_bipmain_i_bound r * (n : ℝ)) + 1 : ℕ) : ℕ∞)) := by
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

/-- General weighted affine-plane blowup lower bound: if `w : P → ℕ` assigns a blowup weight to
every point of an affine plane of order `r - 1` such that every line has total weight at most
`k + 1`, then every connected graph `G` on `k + 2` vertices satisfies
`R_r(G) ≥ (∑ p, w p) + 1`. -/
private theorem affinePlane_weighted_blowup_ramsey_lower {r k : ℕ}
    {P L : Type*} [Membership P L] [Fintype P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (w : P → ℕ)
    (hline : ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (∑ p ∈ S, w p) ≤ k + 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (∑ p : P, w p) + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  have hq2 : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  have hr3 : 3 ≤ r := by omega
  have hdir_card : Nat.card (Configuration.Direction P L) = r := by
    rw [Configuration.AffinePlane.card_direction_eq, hord]; omega
  let _ : Fintype (Configuration.Direction P L) := Fintype.ofFinite _
  have hdir_fcard : Fintype.card (Configuration.Direction P L) = r := by
    rw [← Nat.card_eq_fintype_card]; exact hdir_card
  let eDir : Configuration.Direction P L ≃ Fin r := Fintype.equivFinOfCardEq hdir_fcard
  have hdir_ne : Nonempty (Configuration.Direction P L) :=
    Fintype.card_pos_iff.mp (by omega)
  let d₀ : Configuration.Direction P L := Classical.arbitrary _
  let V := Σ p : P, Fin (w p)
  have hVcard : Fintype.card V = ∑ p : P, w p := by
    simp [V, Fintype.card_sigma, Fintype.card_fin]
  let colorFn : V → V → Fin r := fun u v ↦
    if h : u.1 = v.1 then eDir d₀
    else eDir (Configuration.directionOf P
      (Configuration.AffinePlane.existsUnique_line (L := L) h).choose)
  have hcolor_symm : ∀ u v : V, colorFn u v = colorFn v u := by
    intro u v
    by_cases h : u.1 = v.1
    · have h' : v.1 = u.1 := h.symm
      dsimp only [colorFn]
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    · have h' : v.1 ≠ u.1 := Ne.symm h
      dsimp only [colorFn]
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
      congr 2
      have hu := (Configuration.AffinePlane.existsUnique_line (L := L) h).choose_spec.1
      have hv := (Configuration.AffinePlane.existsUnique_line (L := L) h').choose_spec.1
      exact (Configuration.AffinePlane.existsUnique_line (L := L) h).unique hu ⟨hv.2, hv.1⟩
  let C : TopEdgeLabeling V (Fin r) :=
    EdgeLabeling.mk (fun u v _ ↦ colorFn u v) (fun u v _ ↦ (hcolor_symm u v).symm)
  by_contra hlt
  push Not at hlt
  have hle : edgeRamseyNumber (fun _ : Fin r ↦ G) ≤ Fintype.card V := by omega
  have hram : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsEdgeRamsey (fun _ : Fin r ↦ G) :=
    edgeRamseyNumber_le_iff.mp hle
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let C' : TopEdgeLabeling (Fin (Fintype.card V)) (Fin r) := C.pullback eV.toEmbedding
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hram C'
  have hcV : G ⊑ C.labelGraph c := by
    have hpull : C'.labelGraph c ⊑ C.labelGraph c :=
      Copy.isContained_labelGraph_pullback
        ⟨⟨eV, fun {a b} hab ↦ by simpa [top_adj] using eV.injective.ne hab⟩, eV.injective⟩ C c
    exact hc.trans hpull
  obtain ⟨f⟩ := hcV
  have hneW : Nonempty W := hG.nonempty
  obtain ⟨w₀⟩ := hneW
  let d : Configuration.Direction P L := eDir.symm c
  let l₀ : L := Configuration.parallelThrough (f w₀).1 d
  have hstep : ∀ {u v : V}, (C.labelGraph c).Adj u v → u.1 ∈ l₀ → v.1 ∈ l₀ := by
    intro u v huv hu
    obtain ⟨_, hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
    have hc_eq : colorFn u v = c := hcol
    by_cases hEq : u.1 = v.1
    · exact hEq ▸ hu
    · dsimp only [colorFn] at hc_eq
      rw [dite_eq_right_of_eq_false (eq_false hEq)] at hc_eq
      set l := (Configuration.AffinePlane.existsUnique_line (L := L) hEq).choose
      have hl_spec :=
        (Configuration.AffinePlane.existsUnique_line (L := L) hEq).choose_spec.1
      have hdir_l : Configuration.directionOf P l = d := eDir.injective (by simpa [d] using hc_eq)
      have hl_eq : l = Configuration.parallelThrough u.1 d :=
        (Configuration.eq_parallelThrough_iff).mpr ⟨hl_spec.1, hdir_l⟩
      have hl₀_eq : l₀ = Configuration.parallelThrough u.1 d :=
        (Configuration.eq_parallelThrough_iff).mpr
          ⟨hu, Configuration.directionOf_parallelThrough _ _⟩
      rw [hl₀_eq, ← hl_eq]
      exact hl_spec.2
  have hmem : ∀ w : W, (f w).1 ∈ l₀ := by
    intro w
    have hreach : (C.labelGraph c).Reachable (f w₀) (f w) := (hG w₀ w).map f.toHom
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {a b : V}, (C.labelGraph c).Walk a b → a.1 ∈ l₀ → b.1 ∈ l₀ := by
      intro a b p
      induction p with
      | nil => exact fun h ↦ h
      | cons hadj _ ih => exact fun ha ↦ ih (hstep hadj ha)
    exact hwalk p (Configuration.mem_parallelThrough (f w₀).1 d)
  let S : Finset V := Finset.univ.filter fun v : V ↦ v.1 ∈ l₀
  have hsub : Finset.univ.image (f : W → V) ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem w⟩
  let Sl₀ : Finset P := Finset.univ.filter fun p : P ↦ p ∈ l₀
  have hScard : S.card = ∑ p ∈ Sl₀, w p := by
    calc S.card = ∑ v : V, (if v.1 ∈ l₀ then 1 else 0) := by
          rw [Finset.card_filter]
      _ = ∑ p : P, ∑ _i : Fin (w p), (if p ∈ l₀ then 1 else 0) := by
          exact Fintype.sum_sigma _
      _ = ∑ p : P, (if p ∈ l₀ then w p else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp [Finset.sum_const]
      _ = ∑ p ∈ Sl₀, w p := by
          rw [← Finset.sum_filter]
  have himg_card : (Finset.univ.image (f : W → V)).card = Fintype.card W := by
    rw [Finset.card_image_of_injective Finset.univ (show Function.Injective (f : W → V) from
      f.injective), Finset.card_univ]
  have hle_card : k + 2 ≤ k + 1 := by
    calc k + 2 = Fintype.card W := hW.symm
      _ = (Finset.univ.image (f : W → V)).card := himg_card.symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ = ∑ p ∈ Sl₀, w p := hScard
      _ ≤ k + 1 := hline Sl₀ ⟨l₀, fun p ↦ by simp [Sl₀]⟩
  omega

/-- Complement-of-a-line affine-plane blowup: when `k % (r - 1) = r - 2` and an affine plane of
order `r - 1` exists, every connected graph `G` on `k + 2` vertices satisfies
`(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_blowup_mod_pred_ramsey_lower {r k : ℕ}
    {P L : Type*} [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    (hord : Configuration.AffinePlane.order P L = r - 1)
    (hmod : k % (r - 1) = r - 2)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  have hq2 : 2 ≤ Configuration.AffinePlane.order P L := Configuration.AffinePlane.two_le_order
  set q := r - 1
  have hq_eq : Configuration.AffinePlane.order P L = q := hord
  have hq_ge2 : 2 ≤ q := by omega
  set a := k / q
  have hdiv : q * a + k % q = k := Nat.div_add_mod k q
  have hk_eq : k = q * a + (q - 1) := by
    have hq_mod : k % q = q - 1 := by
      have hq_sub : r - 2 = q - 1 := by omega
      simpa [q, hq_sub] using hmod
    rw [hq_mod] at hdiv
    omega
  obtain ⟨l₀⟩ : Nonempty L := (Configuration.AffinePlane.nontrivial_lines P L).to_nonempty
  let w : P → ℕ := fun p ↦ if p ∈ l₀ then a else a + 1
  have hPcard : (Finset.univ : Finset P).card = q ^ 2 := by
    rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hq_eq]
  have hline_card : ∀ l : L, (Finset.univ.filter fun p : P ↦ p ∈ l).card = q := by
    intro l
    have hpc := Configuration.AffinePlane.pointCount_eq (P := P) l
    rw [hq_eq] at hpc
    have hnat : Nat.card {p : P // p ∈ l} = q := hpc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
    exact hnat
  have hsum_w : (∑ p : P, w p) = q * k := by
    have hsplit : (∑ p : P, w p) =
        (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l₀), a) +
        (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∉ l₀), (a + 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : P ↦ p ∈ l₀)]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [w, (Finset.mem_filter.mp hp).2]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [w, (Finset.mem_filter.mp hp).2]
    rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h1 := hline_card l₀
    have h2 : (Finset.univ.filter fun p : P ↦ p ∉ l₀).card = q ^ 2 - q := by
      have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset P)
        (fun p : P ↦ p ∈ l₀) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hPcard, h1] at htot
      omega
    rw [h1, h2, hk_eq]
    zify [show q ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]
    ring
  have hline : ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) → (∑ p ∈ S, w p) ≤ k + 1 := by
    rintro S ⟨l, hl⟩
    have hScard : S.card = q := by
      have hSeq : S = Finset.univ.filter (fun p : P ↦ p ∈ l) := by
        ext p; simp [hl]
      rw [hSeq, hline_card l]
    calc ∑ p ∈ S, w p
        ≤ ∑ _ ∈ S, (a + 1) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          dsimp only [w]; split_ifs <;> omega
      _ = q * (a + 1) := by rw [Finset.sum_const, smul_eq_mul, hScard]
      _ = k + 1 := by
          have hmul : q * (a + 1) = q * a + q := by ring
          omega
  have hmain := affinePlane_weighted_blowup_ramsey_lower hord w hline hG hW
  rwa [hsum_w] at hmain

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
  classical
  refine max_le (example_unbalanced_lower_even_uncond (r := 4) (by omega) (by decide) hmn) ?_
  have hmod : (n + m) % 3 = 0 ∨ (n + m) % 3 = 1 ∨ (n + m) % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have haff := affinePlane_blowup_ramsey_lower (r := 4) (k := n + m) (by simpa using hord)
      (Nat.dvd_of_mod_eq_zero h0) (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    omega
  · let _ : Fintype P := Fintype.ofFinite P
    let _ : Fintype L := Fintype.ofFinite L
    obtain ⟨p₁, p₂, p₃, h12, h13, h23, hnc⟩ :=
      Configuration.AffinePlane.exists_noncollinear (P := P) (L := L)
    set a := (n + m) / 3
    have hnm : n + m = 3 * a + 1 := by
      have hdiv := Nat.div_add_mod (n + m) 3
      rw [h1] at hdiv
      omega
    let T : Finset P := {p₁, p₂, p₃}
    have hTcard : T.card = 3 := by
      have h23' : p₂ ∉ ({p₃} : Finset P) := by simp [h23]
      have h123 : p₁ ∉ ({p₂, p₃} : Finset P) := by simp [h12, h13]
      rw [Finset.card_insert_of_notMem h123, Finset.card_insert_of_notMem h23',
        Finset.card_singleton]
    let w : P → ℕ := fun p ↦ if p ∈ T then a + 1 else a
    have hPcard : (Finset.univ : Finset P).card = 9 := by
      rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L, hord]; norm_num
    have hsum_w : (∑ p : P, w p) = 3 * (n + m) := by
      have hsplit : (∑ p : P, w p) =
          (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ T), (a + 1)) +
          (∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∉ T), a) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : P ↦ p ∈ T)]
        congr 1
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp [w, (Finset.mem_filter.mp hp).2]
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp [w, (Finset.mem_filter.mp hp).2]
      rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h1' : (Finset.univ.filter fun p : P ↦ p ∈ T).card = 3 := by
        have hfeq : (Finset.univ.filter fun p : P ↦ p ∈ T) = T := by ext p; simp
        rw [hfeq, hTcard]
      have h2' : (Finset.univ.filter fun p : P ↦ p ∉ T).card = 6 := by
        have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset P)
          (fun p : P ↦ p ∈ T) (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hPcard, h1'] at htot
        omega
      rw [h1', h2', hnm]; ring
    have hline : ∀ S : Finset P, (∃ l : L, ∀ p : P, p ∈ S ↔ p ∈ l) →
        (∑ p ∈ S, w p) ≤ n + m + 1 := by
      rintro S ⟨l, hl⟩
      have hScard : S.card = 3 := by
        have hSeq : S = Finset.univ.filter (fun p : P ↦ p ∈ l) := by
          ext p; simp [hl]
        have hpc := Configuration.AffinePlane.pointCount_eq (P := P) l
        rw [hord] at hpc
        have hnat : Nat.card {p : P // p ∈ l} = 3 := hpc
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
        simpa [hSeq] using hnat
      have hnot_sub : ¬ T ⊆ S := by
        intro hsub
        exact hnc ⟨l, (hl p₁).mp (hsub (by simp [T])), (hl p₂).mp (hsub (by simp [T])),
          (hl p₃).mp (hsub (by simp [T]))⟩
      have hinter_le : (S ∩ T).card ≤ 2 := by
        have hle3 : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        by_contra hgt
        push Not at hgt
        have heq : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by omega)
        exact hnot_sub (heq ▸ Finset.inter_subset_left)
      have hsum_Sl : ∑ p ∈ S, w p = S.card * a + (S ∩ T).card := by
        have hsplit : ∑ p ∈ S, w p =
            (∑ _ ∈ S.filter (fun p : P ↦ p ∈ T), (a + 1)) +
            (∑ _ ∈ S.filter (fun p : P ↦ p ∉ T), a) := by
          rw [← Finset.sum_filter_add_sum_filter_not S (fun p : P ↦ p ∈ T)]
          congr 1
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            simp [w, (Finset.mem_filter.mp hp).2]
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            simp [w, (Finset.mem_filter.mp hp).2]
        rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have hf1 : (S.filter fun p : P ↦ p ∈ T) = S ∩ T := by
          ext p; simp [Finset.mem_inter]
        have htot := Finset.sum_filter_add_sum_filter_not S (fun p : P ↦ p ∈ T) (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hf1] at htot ⊢
        nlinarith
      rw [hsum_Sl, hScard, hnm]; omega
    have hmain := affinePlane_weighted_blowup_ramsey_lower (r := 4) (k := n + m)
      (by simpa using hord) w hline (isTree_doubleStar n m).1 (doubleStar_card_eq n m)
    rw [hsum_w] at hmain
    simpa using hmain
  · exact affinePlane_blowup_mod_pred_ramsey_lower (r := 4) (k := n + m)
      (by simpa using hord) (by simpa using h2)
      (isTree_doubleStar n m).1 (doubleStar_card_eq n m)

end UnbalancedExamples

end Papers.arxiv_2403_05677
