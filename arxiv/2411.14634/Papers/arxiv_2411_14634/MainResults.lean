module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayok Chakravarty, Dhruv Mubayi, "Combining
   the theorems of Tur\'an and de Bruijn-Erd\H os", arXiv:2411.14634,
   https://arxiv.org/abs/2411.14634. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14634.BaseCase
public import Papers.arxiv_2411_14634.LargeMaxLine
public import Papers.arxiv_2411_14634.SmallMaxLine
public import Papers.arxiv_2411_14634.Tightness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Planar Corollary of Chakravarty–Mubayi

This module assembles the inductive lower bound, the strict strengthening for lines below
`(n - 1)/(s - 1) - 1`, the exact and asymptotic tightness constructions, and the planar
point-line corollary of Sayok Chakravarty and Dhruv Mubayi (*Combining the theorems of Turán and
de Bruijn–Erdős*, `arXiv:2411.14634`).

## Main declarations
* `Papers.arxiv_2411_14634.main_theorem_indHyp`: strong induction on `s ≥ 2` establishing the
  joint inductive hypothesis `IndHyp s n₀`.
* `Papers.arxiv_2411_14634.main_theorem_lower_bound`: Theorem 1 (`\label{mainthm}`, lower bound
  for large `n`).
* `Papers.arxiv_2411_14634.main_theorem_tight_of_dvd`: Theorem 1 (`\label{mainthm}`, exact
  tightness when `(s - 1) ∣ (n - 1)`).
* `Papers.arxiv_2411_14634.main_theorem_asymptotic_tight`: Theorem 1 (`\label{mainthm}`,
  asymptotic tightness as `n → ∞`, including when `(s - 1) ∤ (n - 1)`).
* `Papers.arxiv_2411_14634.main_theorem_strong`: Theorem 2 (`\label{mainthmstrong}`, strict
  inequality for `s ≥ 3` when every line has size at most `(n - 1)/(s - 1) - 1`).
* `Papers.arxiv_2411_14634.corollary_planar_lines`: Corollary 1 on points and lines in
  $\mathbb{R}^2$.

## Source correspondence
* Theorem 1 (`\label{mainthm}`, `scover.tex`, lines 135–137):
  `main_theorem_lower_bound`, `main_theorem_tight_of_dvd`, `main_theorem_asymptotic_tight`.
* Corollary 1 (`scover.tex`, lines 141–143): `corollary_planar_lines`.
* Theorem 2 (`\label{mainthmstrong}`, `scover.tex`, lines 151–153): `main_theorem_strong`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

universe u

section MainTheorems

private lemma indHyp_mono {s n₀ n₁ : ℕ} (hle : n₀ ≤ n₁) (h : IndHyp.{u} s n₀) :
    IndHyp.{u} s n₁ :=
  ⟨fun {_ _ _} hn₁ {_} hn {_} hL hmax ↦ h.1 (le_trans hle hn₁) hn hL hmax,
   fun hs3 {_ _ _} hn₁ {_} hn {_} hL hmax ↦ h.2 hs3 (le_trans hle hn₁) hn hL hmax⟩

/-- **Joint inductive theorem**: for every `s ≥ 2`, there exists `n₀ : ℕ` such that both the
lower bound of Theorem 1 and (when `s ≥ 3`) the strict lower bound of Theorem 2 hold for all
`n ≥ n₀`. -/
theorem main_theorem_indHyp : ∀ {s : ℕ}, 2 ≤ s → ∃ n₀ : ℕ, IndHyp.{u} s n₀ := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs2
    by_cases hs_eq2 : s = 2
    · subst hs_eq2
      refine ⟨3, ?_, fun hs3 ↦ by omega⟩
      intro V _ n hn3 X hn L hL hmax
      have hmax_nat : ∀ A ∈ L, A.card ≤ n - 1 := by
        intro A hA
        have h1 : (A.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have h2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
          have hA' := hmax A hA
          rw [h2, div_one] at hA'
          exact hA'
        exact_mod_cast h1
      have hcard_ge : ((n : ℕ) : ℝ) ≤ (L.card : ℝ) :=
        Nat.cast_le.mpr (twoCover_card_ge hn3 hn hL hmax_nat)
      linarith
    · have hs3 : 3 ≤ s := by omega
      have hprev : ∀ s' ∈ Finset.Icc 2 (s - 1), ∃ n₀' : ℕ, IndHyp.{u} s' n₀' := by
        intro s' hs'
        rw [Finset.mem_Icc] at hs'
        exact ih s' (by omega) hs'.1
      choose n₀_fn hn₀_fn using hprev
      let n₀ : ℕ := (Finset.Icc 2 (s - 1)).attach.sup fun x ↦ n₀_fn x.1 x.2
      have hind_all : ∀ s', 2 ≤ s' → s' ≤ s - 1 → IndHyp.{u} s' n₀ := by
        intro s' hs'1 hs'2
        have hmem : s' ∈ Finset.Icc 2 (s - 1) := Finset.mem_Icc.mpr ⟨hs'1, hs'2⟩
        have hle : n₀_fn s' hmem ≤ n₀ :=
          Finset.le_sup (f := fun x : {x // x ∈ Finset.Icc 2 (s - 1)} ↦ n₀_fn x.1 x.2)
            (Finset.mem_attach _ ⟨s', hmem⟩)
        exact indHyp_mono hle (hn₀_fn s' hmem)
      have hind_prev : IndHyp.{u} (s - 1) n₀ := hind_all (s - 1) (by omega) le_rfl
      let nSmall := n₀Small s n₀
      let nLarge := n₀Large s n₀ nSmall
      refine ⟨nLarge, ?_, ?_⟩
      · intro V _ n hn_large X hn L hL hmax
        exact indStep_lower_bound hs3 hind_all hn hL
          (small_max_line_strict_lower_bound hs3 hind_prev
            (le_trans (le_max_left _ _) hn_large) hn hL)
          hn_large hmax
      · intro _ V _ n hn_large X hn L hL hmax
        exact claim_strict_below_floor hs3 hind_prev hn hL
          (small_max_line_strict_lower_bound hs3 hind_prev
            (le_trans (le_max_left _ _) hn_large) hn hL)
          hn_large hmax

/-- **Theorem 1 (lower bound)** (`\label{mainthm}`, `scover.tex` lines 135–137):
for every fixed `s ≥ 2`, there exists `n₀ : ℕ` such that for every `n ≥ n₀` and every `s`-cover
`L` over a set `X` of size `n` in which each line has size at most `(n - 1)/(s - 1)`,
$$|\mathcal{L}| \ge \frac{n - 1}{s - 1} + s - 1.$$ -/
theorem main_theorem_lower_bound {s : ℕ} (hs : 2 ≤ s) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [DecidableEq V] {n : ℕ}, n₀ ≤ n →
      ∀ {X : Finset V}, X.card = n →
      ∀ {L : Finset (Finset V)}, IsSCover s X L →
      (∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) →
      ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) ≤ (L.card : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := main_theorem_indHyp.{u} hs
  exact ⟨n₀, hn₀.1⟩

/-- **Theorem 1 (exact tightness when `(s - 1) ∣ (n - 1)`)** (`\label{mainthm}`, `scover.tex`
lines 135–137): for every `s ≥ 2` and `n ≥ 2s - 1` with `(s - 1) ∣ (n - 1)`, there exists an
`s`-cover `L` on `n` points with every line of size at most `(n - 1)/(s - 1)` and
`|\mathcal{L}| = (n - 1)/(s - 1) + s - 1`. -/
theorem main_theorem_tight_of_dvd {s n : ℕ} (hs : 2 ≤ s) (hn : 2 * s - 1 ≤ n)
    (hdvd : (s - 1) ∣ (n - 1)) :
    ∃ (X : Finset ℕ) (L : Finset (Finset ℕ)),
      X.card = n ∧
      IsSCover s X L ∧
      (∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) ∧
      (L.card : ℝ) = ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) :=
  exists_tight_sCover_of_dvd hs hn hdvd

/-- **Theorem 1 (asymptotic tightness as `n → ∞`)** (`\label{mainthm}`, `scover.tex` lines
135–137): for every `s ≥ 2` and `ε > 0`, there exists `N₀ : ℕ` such that for every `n ≥ N₀`
(including whenever `(s - 1) ∤ (n - 1)`), there is an `s`-cover `L` on `n` points with every
line of size at most `(n - 1)/(s - 1)` and `|\mathcal{L}| ≤ (1 + ε) · n / (s - 1)`. -/
theorem main_theorem_asymptotic_tight {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (X : Finset ℕ) (L : Finset (Finset ℕ)),
        X.card = n ∧
        IsSCover s X L ∧
        (∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) ∧
        (L.card : ℝ) ≤ (1 + ε) * ((n : ℝ) / ((s : ℝ) - 1)) :=
  exists_asymptotic_tight_sCover hs hε

/-- **Theorem 2 (strict strengthening for `s ≥ 3`)** (`\label{mainthmstrong}`, `scover.tex`
lines 151–153): for every fixed `s ≥ 3`, there exists `n₀ : ℕ` such that for every `n ≥ n₀` and
every `s`-cover `L` over a set `X` of size `n` in which each line has size at most
`(n - 1)/(s - 1) - 1`,
$$|\mathcal{L}| > \frac{n - 1}{s - 1} + s - 1.$$ -/
theorem main_theorem_strong {s : ℕ} (hs : 3 ≤ s) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [DecidableEq V] {n : ℕ}, n₀ ≤ n →
      ∀ {X : Finset V}, X.card = n →
      ∀ {L : Finset (Finset V)}, IsSCover s X L →
      (∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) - 1) →
      ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := main_theorem_indHyp.{u} (by omega : 2 ≤ s)
  exact ⟨n₀, hn₀.2 hs⟩

/-- **Corollary 1 (planar points and lines)** (`scover.tex` lines 141–143):
for every fixed `s ≥ 2`, there exists `n₀ : ℕ` such that for any `n ≥ n₀` points `P` and finite
set `L` of lines (`1`-dimensional affine subspaces) in $\mathbb{R}^2$ such that no line in `L`
contains more than `(n - 1)/(s - 1)` points of `P` and every `s`-subset of `P` has at least two
points lying on a common line in `L`, we have `|L| ≥ (n - 1)/(s - 1) + s - 1`; moreover, for
every `n ≥ s(s - 1) + 1` with `(s - 1) ∣ (n - 1)`, equality is achieved. -/
theorem corollary_planar_lines {s : ℕ} (hs : 2 ≤ s) :
    (∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))), P.card = n →
      ∀ (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) →
      (∀ ℓ ∈ L, ∀ [DecidablePred fun x ↦ x ∈ ℓ],
        ((P.filter (· ∈ ℓ)).card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) →
      (∀ S ⊆ P, S.card = s → ∃ ℓ ∈ L, ∃ (_ : DecidablePred fun x ↦ x ∈ ℓ),
        2 ≤ (S.filter (· ∈ ℓ)).card) →
      ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) ≤ (L.card : ℝ)) ∧
    (∀ {n : ℕ}, s * (s - 1) + 1 ≤ n → (s - 1) ∣ (n - 1) →
      ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
        (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        P.card = n ∧
        (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ ∈ L, ∀ [DecidablePred fun x ↦ x ∈ ℓ],
          ((P.filter (· ∈ ℓ)).card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) ∧
        (∀ S ⊆ P, S.card = s → ∃ ℓ ∈ L, ∃ (_ : DecidablePred fun x ↦ x ∈ ℓ),
          2 ≤ (S.filter (· ∈ ℓ)).card) ∧
        (L.card : ℝ) = ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1)) := by
  obtain ⟨n₀, hn₀⟩ := main_theorem_lower_bound.{0} hs
  exact ⟨⟨n₀, fun hn P hP L hdim hmax hcov ↦
      planar_lines_lower_bound (fun {m} hm {X H} hm_card hcov' hmax' ↦ hn₀ hm hm_card hcov' hmax')
        hn P hP L hdim hmax hcov⟩,
    fun hn hdvd ↦ planar_lines_tight_of_dvd hs hn hdvd⟩

end MainTheorems

end Papers.arxiv_2411_14634
