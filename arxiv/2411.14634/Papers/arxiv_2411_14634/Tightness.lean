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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2411_14634.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_14634.TightnessAux

/-!
# Tightness Constructions and Planar Point-Line Corollary

This module formalizes the extremal and asymptotic tightness constructions for Theorem 1 together
with the planar point-line corollary (Corollary 1) of Chakravarty and Mubayi.

## Main declarations
* `Papers.arxiv_2411_14634.gridApexGround` and `Papers.arxiv_2411_14634.gridApexLines`: the
  $t \times (s - 1)$ grid-plus-apex construction.
* `Papers.arxiv_2411_14634.exists_tight_sCover_of_dvd`: the recursive tight family
  $\mathcal{L}_n(s)$ of size $(n - 1)/(s - 1) + s - 1$ whenever $(s - 1) \mid (n - 1)$.
* `Papers.arxiv_2411_14634.exists_asymptotic_tight_sCover`: asymptotic tightness of size
  $(1 + o(1)) n / (s - 1)$ via finite projective planes $PG(2, q)$ and short prime gaps.
* `Papers.arxiv_2411_14634.planar_lines_lower_bound` and
  `Papers.arxiv_2411_14634.planar_lines_tight_of_dvd`: Corollary 1 on points and lines in
  $\mathbb{R}^2$.

## Source correspondence
* Grid-plus-apex construction (`scover.tex`, lines 97–130,
  Figure `\ref{picture}`): `gridApexGround`, `gridApexLines`, `gridApexLines_card`,
  `gridApexLines_card_le`, `gridApex_isSCover`.
* Corollary 1 (`scover.tex`, lines 141–145): `planar_lines_lower_bound`,
  `planar_lines_tight_of_dvd`.
* Recursive tightness family (`scover.tex`, lines 661–666): `exists_tight_sCover_of_dvd`.
* Asymptotic tightness (`scover.tex`, lines 668–681): `exists_asymptotic_tight_sCover`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

/-! ### 1. Grid-Plus-Apex Construction (Figure `\ref{picture}`) -/

section GridApex

/-- Ground set `([t] × [s - 1]) ⊕ {z}` of cardinality `t * (s - 1) + 1`. -/
def gridApexGround (s t : ℕ) : Finset ((Fin t × Fin (s - 1)) ⊕ Unit) :=
  Finset.univ

/-- The grid-plus-apex ground set has cardinality `t * (s - 1) + 1`. -/
theorem gridApexGround_card (s t : ℕ) :
    (gridApexGround s t).card = t * (s - 1) + 1 := by
  simp [gridApexGround]

/-- The `i`-th column `[t] × {i}` of the grid-plus-apex construction. -/
def gridCol (s t : ℕ) (i : Fin (s - 1)) :
    Finset ((Fin t × Fin (s - 1)) ⊕ Unit) :=
  Finset.univ.image fun j : Fin t ↦ Sum.inl (j, i)

/-- The `j`-th augmented row `({j} × [s - 1]) ∪ {z}` of the grid-plus-apex construction. -/
def gridRowApex (s t : ℕ) (j : Fin t) :
    Finset ((Fin t × Fin (s - 1)) ⊕ Unit) :=
  insert (Sum.inr ()) (Finset.univ.image fun i : Fin (s - 1) ↦ Sum.inl (j, i))

/-- Line family of the grid-plus-apex construction: the `s - 1` columns `c_i = [t] × {i}` of
size `t` together with the `t` augmented rows `r_j ∪ {z}` of size `s`. -/
def gridApexLines (s t : ℕ) : Finset (Finset ((Fin t × Fin (s - 1)) ⊕ Unit)) :=
  (Finset.univ.image (gridCol s t)) ∪ (Finset.univ.image (gridRowApex s t))

private lemma gridCol_card (s t : ℕ) (i : Fin (s - 1)) :
    (gridCol s t i).card = t := by
  rw [gridCol, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact (Prod.mk.inj (Sum.inl.inj h)).1

private lemma gridRowApex_card {s t : ℕ} (hs : 2 ≤ s) (j : Fin t) :
    (gridRowApex s t j).card = s := by
  rw [gridRowApex, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro i₁ i₂ h
    exact (Prod.mk.inj (Sum.inl.inj h)).2
  · simp

private lemma gridCol_injective {s t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (gridCol s t) := by
  intro i₁ i₂ h
  let j₀ : Fin t := ⟨0, by omega⟩
  have hmem : Sum.inl (j₀, i₁) ∈ gridCol s t i₂ := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  exact (Prod.mk.inj (Sum.inl.inj hj)).2.symm

private lemma gridRowApex_injective {s t : ℕ} (hs : 2 ≤ s) :
    Function.Injective (gridRowApex s t) := by
  intro j₁ j₂ h
  let i₀ : Fin (s - 1) := ⟨0, by omega⟩
  have hmem : Sum.inl (j₁, i₀) ∈ gridRowApex s t j₂ := by
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
  simp only [gridRowApex, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, false_or] at hmem
  rcases hmem with ⟨_, hj, _⟩
  exact hj.symm

private lemma gridCol_ne_gridRowApex (s t : ℕ) (i : Fin (s - 1)) (j : Fin t) :
    gridCol s t i ≠ gridRowApex s t j := by
  intro h
  have hmem : (Sum.inr () : (Fin t × Fin (s - 1)) ⊕ Unit) ∈ gridCol s t i := by
    rw [h]
    exact Finset.mem_insert_self _ _
  simp [gridCol] at hmem

/-- For `2 ≤ s` and `s ≤ t`, `gridApexLines s t` has `t + s - 1` lines. -/
theorem gridApexLines_card {s t : ℕ} (hs : 2 ≤ s) (ht : s ≤ t) :
    (gridApexLines s t).card = t + s - 1 := by
  have hdisj : Disjoint (Finset.univ.image (gridCol s t))
      (Finset.univ.image (gridRowApex s t)) := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    rcases Finset.mem_image.mp hA1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hA2 with ⟨j, _, hj⟩
    exact gridCol_ne_gridRowApex s t i j hj.symm
  rw [gridApexLines, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (gridCol_injective (by omega)),
    Finset.card_image_of_injective _ (gridRowApex_injective hs)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

/-- Every line in `gridApexLines s t` has size at most `t` when `2 ≤ s` and `s ≤ t`. -/
theorem gridApexLines_card_le {s t : ℕ} (hs : 2 ≤ s) (ht : s ≤ t)
    {A : Finset ((Fin t × Fin (s - 1)) ⊕ Unit)} (hA : A ∈ gridApexLines s t) :
    A.card ≤ t := by
  rcases Finset.mem_union.mp hA with hA | hA
  · rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rw [gridCol_card]
  · rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
    rw [gridRowApex_card hs]
    exact ht

/-- For `2 ≤ s`, `gridApexLines s t` is an `s`-cover of `gridApexGround s t`. -/
theorem gridApex_isSCover {s t : ℕ} (hs : 2 ≤ s) :
    IsSCover s (gridApexGround s t) (gridApexLines s t) := by
  refine ⟨fun A _ ↦ Finset.subset_univ A, ?_, ?_⟩
  · intro A hA B hB hAB
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter] at hx hy
    rcases Finset.mem_union.mp hA with hA | hA <;>
    rcases Finset.mem_union.mp hB with hB | hB
    · rcases Finset.mem_image.mp hA with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨i₂, _, rfl⟩
      simp only [gridCol, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      rcases hx with ⟨⟨j₁, rfl⟩, ⟨j₂, hj₂⟩⟩
      have hi : i₁ = i₂ := (Prod.mk.inj (Sum.inl.inj hj₂)).2.symm
      exact absurd (congrArg (gridCol s t) hi) hAB
    · rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      simp only [gridCol, gridRowApex, Finset.mem_image, Finset.mem_insert, Finset.mem_univ,
        true_and] at hx hy
      rcases hx with ⟨⟨j₁, rfl⟩, hxj | ⟨i₁, hi₁⟩⟩
      · cases hxj
      · rcases hy with ⟨⟨j₂, rfl⟩, hyj | ⟨i₂, hi₂⟩⟩
        · cases hyj
        · have hj1_eq : j = j₁ := (Prod.mk.inj (Sum.inl.inj hi₁)).1
          have hj2_eq : j = j₂ := (Prod.mk.inj (Sum.inl.inj hi₂)).1
          subst hj1_eq; subst hj2_eq; rfl
    · rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
      simp only [gridCol, gridRowApex, Finset.mem_image, Finset.mem_insert, Finset.mem_univ,
        true_and] at hx hy
      rcases hx with ⟨hxj | ⟨i₁, hi₁⟩, ⟨j₁, rfl⟩⟩
      · cases hxj
      · rcases hy with ⟨hyj | ⟨i₂, hi₂⟩, ⟨j₂, rfl⟩⟩
        · cases hyj
        · have hj1_eq : j = j₁ := (Prod.mk.inj (Sum.inl.inj hi₁)).1
          have hj2_eq : j = j₂ := (Prod.mk.inj (Sum.inl.inj hi₂)).1
          subst hj1_eq; subst hj2_eq; rfl
    · rcases Finset.mem_image.mp hA with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j₂, _, rfl⟩
      have hj : j₁ ≠ j₂ := fun h ↦ hAB (congrArg (gridRowApex s t) h)
      simp only [gridRowApex, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hx hy
      rcases hx with ⟨hx1 | ⟨i₁, rfl⟩, hx2 | ⟨i₁', hi₁'⟩⟩
      · rcases hy with ⟨hy1 | ⟨i₂, rfl⟩, hy2 | ⟨i₂', hi₂'⟩⟩
        · exact hx1.trans hy1.symm
        · rw [hy1] at hi₂'; cases hi₂'
        · cases hy2
        · exact absurd (Prod.mk.inj (Sum.inl.inj hi₂')).1.symm hj
      · rw [hx1] at hi₁'; cases hi₁'
      · cases hx2
      · exact absurd (Prod.mk.inj (Sum.inl.inj hi₁')).1.symm hj
  · intro S _ hScard
    by_cases hapex : (Sum.inr () : (Fin t × Fin (s - 1)) ⊕ Unit) ∈ S
    · have herase_pos : 0 < (S.erase (Sum.inr ())).card := by
        rw [Finset.card_erase_of_mem hapex, hScard]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp herase_pos
      have hxne : x ≠ Sum.inr () := (Finset.mem_erase.mp hx).1
      have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
      rcases x with ⟨j, i⟩ | ⟨⟩
      · refine ⟨gridRowApex s t j,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩
        rw [two_le_card_inter_iff]
        refine ⟨Sum.inr (), hapex, Sum.inl (j, i), hxS, by simp,
          Finset.mem_insert_self _ _, ?_⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact absurd rfl hxne
    · let proj : (Fin t × Fin (s - 1)) ⊕ Unit → Fin (s - 1) := fun u ↦
        match u with
        | Sum.inl p => p.2
        | Sum.inr _ => ⟨0, by omega⟩
      have hlt : (Finset.univ : Finset (Fin (s - 1))).card < S.card := by
        simp only [Finset.card_univ, Fintype.card_fin, hScard]
        omega
      obtain ⟨x, hxS, y, hyS, hxy, hproj⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := proj) hlt (fun _ _ ↦ Finset.mem_univ _)
      rcases x with ⟨j₁, i₁⟩ | ⟨⟩
      · rcases y with ⟨j₂, i₂⟩ | ⟨⟩
        · have hi : i₁ = i₂ := hproj
          subst hi
          refine ⟨gridCol s t i₁,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₁)), ?_⟩
          rw [two_le_card_inter_iff]
          exact ⟨Sum.inl (j₁, i₁), hxS, Sum.inl (j₂, i₁), hyS, hxy,
            Finset.mem_image_of_mem _ (Finset.mem_univ j₁),
            Finset.mem_image_of_mem _ (Finset.mem_univ j₂)⟩
        · exact absurd hyS hapex
      · exact absurd hxS hapex

end GridApex

/-! ### 2. Recursive Tightness Family $\mathcal{L}_n(s)$ -/

section RecursiveTight

/-- **Recursive tightness construction** (`\mathcal{L}_n(s)`, `scover.tex:662–666`):
for every `s ≥ 2` and `n ≥ 2 * s - 1` with `(s - 1) ∣ (n - 1)`, there exists an `s`-cover `L` on
`n` points with every line of size at most `(n - 1) / (s - 1)` and
`|L| = (n - 1) / (s - 1) + (s - 1)`. -/
theorem exists_tight_sCover_of_dvd {s n : ℕ} (hs : 2 ≤ s) (hn : 2 * s - 1 ≤ n)
    (hdvd : (s - 1) ∣ (n - 1)) :
    ∃ (X : Finset ℕ) (L : Finset (Finset ℕ)),
      X.card = n ∧
      IsSCover s X L ∧
      (∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) ∧
      (L.card : ℝ) = ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) := by
  let t := (n - 1) / (s - 1)
  have hmul : (s - 1) * t = n - 1 := Nat.mul_div_cancel' hdvd
  have hn_eq : (s - 1) * t + 1 = n := by omega
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have : t ≤ 1 := by omega
    have : (s - 1) * t ≤ (s - 1) * 1 := Nat.mul_le_mul_left (s - 1) this
    omega
  obtain ⟨hcard, hcov, hmax⟩ := recursiveTightFamily_spec hs ht2
  have hs1_ne : ((s : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have ht_real : (t : ℝ) = ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
    rw [eq_div_iff hs1_ne]
    have hmul_r : (((s - 1) * t : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)] at hmul_r
    linarith
  refine ⟨Finset.range ((s - 1) * t + 1), recursiveTightFamily s t, ?_, hcov, ?_, ?_⟩
  · rw [Finset.card_range, hn_eq]
  · intro A hA
    rw [← ht_real]
    exact_mod_cast hmax A hA
  · rw [← ht_real]
    have hcard_r : ((recursiveTightFamily s t).card : ℝ) = ((t + s - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    push_cast [Nat.cast_sub (by omega : 1 ≤ t + s)] at hcard_r
    linarith

end RecursiveTight

/-! ### 3. Asymptotic Tightness via Projective Planes and Short Prime Gaps -/

section AsymptoticTight

/-- **Asymptotic tightness** (`scover.tex:668–681`): for every `s ≥ 2` and `ε > 0`, there exists
`N₀ : ℕ` such that for every `n ≥ N₀`, there is an `s`-cover `L` on `n` points with every line of
size at most `(n - 1) / (s - 1)` and `|L| ≤ (1 + ε) * (n / (s - 1))`. -/
theorem exists_asymptotic_tight_sCover {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (X : Finset ℕ) (L : Finset (Finset ℕ)),
        X.card = n ∧
        IsSCover s X L ∧
        (∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) ∧
        (L.card : ℝ) ≤ (1 + ε) * ((n : ℝ) / ((s : ℝ) - 1)) := by
  by_cases hs2 : s = 2
  · subst hs2
    refine ⟨3, fun n hn ↦ ⟨Finset.range n, nearPencil n, Finset.card_range n,
      nearPencil_isSCover hn, ?_, ?_⟩⟩
    · intro A hA
      have hle : (A.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast nearPencil_card_le hn hA
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hle
      linarith
    · have hcard : ((nearPencil n).card : ℝ) = (n : ℝ) := by exact_mod_cast nearPencil_card hn
      rw [hcard]
      norm_num
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  · have hs3 : 3 ≤ s := by omega
    obtain ⟨N₀, hN₀⟩ := exists_prime_quad_params hs3 hε
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨q, hq, hfit, hrem_le, hq1_le, hcard_bound⟩ := hN₀ n hn
    let ℓ := (n - 1) / (s - 1)
    let m := q ^ 2 + q + 1
    let offset := (s - 3) * ℓ
    obtain ⟨Lpp, hLpp_card, hLpp_spec, hLpp_lin, hLpp_cov⟩ := exists_projPlane_block q hq offset
    let blocks : Finset (Finset ℕ) :=
      (Finset.range (s - 3)).image fun k ↦ Finset.Ico (k * ℓ) ((k + 1) * ℓ)
    let blast : Finset ℕ := Finset.Ico (offset + m) n
    let L : Finset (Finset ℕ) := insert blast (blocks ∪ Lpp)
    have hℓ_pos : 0 < ℓ := by omega
    have hℓ_real : (ℓ : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
      have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
        linarith
      rw [le_div_iff₀ hs1_pos]
      have hmul : (((s - 1) * ℓ : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_le (n - 1) (s - 1)
      push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)] at hmul
      linarith
    have hblock_disj : ∀ k₁ < s - 3, ∀ k₂ < s - 3, k₁ ≠ k₂ →
        Disjoint (Finset.Ico (k₁ * ℓ) ((k₁ + 1) * ℓ)) (Finset.Ico (k₂ * ℓ) ((k₂ + 1) * ℓ)) := by
      intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Ico] at hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ + 1) * ℓ ≤ k₂ * ℓ := Nat.mul_le_mul_right ℓ (by omega)
        omega
      · have : (k₂ + 1) * ℓ ≤ k₁ * ℓ := Nat.mul_le_mul_right ℓ (by omega)
        omega
    have hblock_Xpp_disj : ∀ k < s - 3,
        Disjoint (Finset.Ico (k * ℓ) ((k + 1) * ℓ)) (Finset.Ico offset (offset + m)) := by
      intro k hk
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Ico] at hx₁ hx₂
      have : (k + 1) * ℓ ≤ offset := Nat.mul_le_mul_right ℓ (by omega)
      omega
    have hXpp_blast_disj : Disjoint (Finset.Ico offset (offset + m)) blast := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Ico] at hx₁ hx₂
      omega
    have hblock_blast_disj : ∀ k < s - 3,
        Disjoint (Finset.Ico (k * ℓ) ((k + 1) * ℓ)) blast := by
      intro k hk
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Ico] at hx₁ hx₂
      have : (k + 1) * ℓ ≤ offset := Nat.mul_le_mul_right ℓ (by omega)
      omega
    refine ⟨Finset.range n, L, Finset.card_range n, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro A hA x hx
        rw [Finset.mem_range]
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact (Finset.mem_Ico.mp hx).2
        · rcases Finset.mem_union.mp hA with hA | hA
          · rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
            have hk_lt : k < s - 3 := Finset.mem_range.mp hk
            have hx_lt : x < (k + 1) * ℓ := (Finset.mem_Ico.mp hx).2
            have : (k + 1) * ℓ ≤ offset := Nat.mul_le_mul_right ℓ (by omega)
            dsimp only [offset, m, ℓ] at *
            omega
          · have hx_lt : x < offset + m := (Finset.mem_Ico.mp ((hLpp_spec A hA).1 hx)).2
            dsimp only [offset, m, ℓ] at *
            omega
      · intro A hA B hB hAB
        rcases Finset.mem_insert.mp hA with rfl | hA <;>
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact absurd rfl hAB
        · rcases Finset.mem_union.mp hB with hB | hB
          · rcases Finset.mem_image.mp hB with ⟨k, hk, rfl⟩
            refine Finset.card_le_one.mpr fun x hx _ _ ↦ False.elim ?_
            exact Finset.disjoint_left.mp (hblock_blast_disj k (Finset.mem_range.mp hk))
              (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
          · refine Finset.card_le_one.mpr fun x hx _ _ ↦ False.elim ?_
            exact Finset.disjoint_left.mp hXpp_blast_disj
              ((hLpp_spec B hB).1 (Finset.mem_inter.mp hx).2) (Finset.mem_inter.mp hx).1
        · rcases Finset.mem_union.mp hA with hA | hA
          · rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
            refine Finset.card_le_one.mpr fun x hx _ _ ↦ False.elim ?_
            exact Finset.disjoint_left.mp (hblock_blast_disj k (Finset.mem_range.mp hk))
              (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
          · refine Finset.card_le_one.mpr fun x hx _ _ ↦ False.elim ?_
            exact Finset.disjoint_left.mp hXpp_blast_disj
              ((hLpp_spec A hA).1 (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2
        · rcases Finset.mem_union.mp hA with hA | hA <;>
          rcases Finset.mem_union.mp hB with hB | hB
          · rcases Finset.mem_image.mp hA with ⟨k₁, hk₁, rfl⟩
            rcases Finset.mem_image.mp hB with ⟨k₂, hk₂, rfl⟩
            have hkne : k₁ ≠ k₂ := fun h ↦ hAB (by subst h; rfl)
            refine Finset.card_le_one.mpr fun x hx _ _ ↦ False.elim ?_
            exact Finset.disjoint_left.mp
              (hblock_disj k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) hkne)
              (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
          · rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
            refine Finset.card_le_one.mpr fun x hx _ _ ↦ False.elim ?_
            exact Finset.disjoint_left.mp (hblock_Xpp_disj k (Finset.mem_range.mp hk))
              (Finset.mem_inter.mp hx).1 ((hLpp_spec B hB).1 (Finset.mem_inter.mp hx).2)
          · rcases Finset.mem_image.mp hB with ⟨k, hk, rfl⟩
            refine Finset.card_le_one.mpr fun x hx _ _ ↦ False.elim ?_
            exact Finset.disjoint_left.mp (hblock_Xpp_disj k (Finset.mem_range.mp hk))
              (Finset.mem_inter.mp hx).2 ((hLpp_spec A hA).1 (Finset.mem_inter.mp hx).1)
          · exact hLpp_lin A hA B hB hAB
      · intro S hS hScard
        let tag : ℕ → Fin (s - 1) := fun x ↦
          if h1 : x < offset then ⟨x / ℓ, by
            have hdiv : x / ℓ < s - 3 := (Nat.div_lt_iff_lt_mul hℓ_pos).mpr h1
            have := hs3
            omega⟩
          else if x < offset + m then ⟨s - 3, by omega⟩
          else ⟨s - 2, by omega⟩
        have hlt : (Finset.univ : Finset (Fin (s - 1))).card < S.card := by
          have := hs3
          rw [Finset.card_univ, Fintype.card_fin, hScard]
          omega
        obtain ⟨x, hxS, y, hyS, hxy, htag⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ ↦ Finset.mem_univ _)
        by_cases hx1 : x < offset
        · have hy1 : y < offset := by
            by_contra hy_ge
            have hval : (tag x).1 = (tag y).1 := congrArg Fin.val htag
            have hdiv_x : x / ℓ < s - 3 := (Nat.div_lt_iff_lt_mul hℓ_pos).mpr hx1
            have := hs3
            by_cases hy2 : y < offset + m
            · simp only [tag, dite_eq_left hx1, dite_eq_right hy_ge, ite_eq_left hy2] at hval
              omega
            · simp only [tag, dite_eq_left hx1, dite_eq_right hy_ge, ite_eq_right hy2] at hval
              omega
          have hdiv_eq : x / ℓ = y / ℓ := by
            have hval : (tag x).1 = (tag y).1 := congrArg Fin.val htag
            simpa only [tag, dite_eq_left hx1, dite_eq_left hy1] using hval
          let k := x / ℓ
          have hk_lt : k < s - 3 := (Nat.div_lt_iff_lt_mul hℓ_pos).mpr hx1
          have hx_ico : x ∈ Finset.Ico (k * ℓ) ((k + 1) * ℓ) := by
            rw [Finset.mem_Ico]
            exact ⟨Nat.div_mul_le_self x ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mp (Nat.lt_succ_self _)⟩
          have hy_ico : y ∈ Finset.Ico (k * ℓ) ((k + 1) * ℓ) := by
            rw [Finset.mem_Ico]
            dsimp only [k]
            rw [hdiv_eq]
            exact ⟨Nat.div_mul_le_self y ℓ, (Nat.div_lt_iff_lt_mul hℓ_pos).mp (Nat.lt_succ_self _)⟩
          refine ⟨Finset.Ico (k * ℓ) ((k + 1) * ℓ), Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk_lt))), ?_⟩
          rw [two_le_card_inter_iff]
          exact ⟨x, hxS, y, hyS, hxy, hx_ico, hy_ico⟩
        · have hy1 : ¬ y < offset := by
            intro hy1
            have hval : (tag x).1 = (tag y).1 := congrArg Fin.val htag
            have hdiv_y : y / ℓ < s - 3 := (Nat.div_lt_iff_lt_mul hℓ_pos).mpr hy1
            have := hs3
            by_cases hx2 : x < offset + m
            · simp only [tag, dite_eq_right hx1, ite_eq_left hx2, dite_eq_left hy1] at hval
              omega
            · simp only [tag, dite_eq_right hx1, ite_eq_right hx2, dite_eq_left hy1] at hval
              omega
          by_cases hx2 : x < offset + m
          · have hy2 : y < offset + m := by
              by_contra hy2
              have hval : (tag x).1 = (tag y).1 := congrArg Fin.val htag
              simp only [tag, dite_eq_right hx1, ite_eq_left hx2,
                dite_eq_right hy1, ite_eq_right hy2] at hval
              omega
            have hsub2 : ({x, y} : Finset ℕ) ⊆ Finset.Ico offset (offset + m) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · rw [Finset.mem_Ico]; omega
              · rcases Finset.mem_singleton.mp hz with rfl
                rw [Finset.mem_Ico]; omega
            obtain ⟨A, hAL, h2⟩ := hLpp_cov {x, y} hsub2 (Finset.card_pair hxy)
            refine ⟨A, Finset.mem_insert_of_mem (Finset.mem_union_right _ hAL), ?_⟩
            exact h2.trans (Finset.card_le_card (Finset.inter_subset_inter_right (by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hxS
              · rcases Finset.mem_singleton.mp hz with rfl
                exact hyS)))
          · have hy2 : ¬ y < offset + m := by
              intro hy2
              have hval : (tag x).1 = (tag y).1 := congrArg Fin.val htag
              simp only [tag, dite_eq_right hx1, ite_eq_right hx2,
                dite_eq_right hy1, ite_eq_left hy2] at hval
              omega
            have hxn : x < n := Finset.mem_range.mp (hS hxS)
            have hyn : y < n := Finset.mem_range.mp (hS hyS)
            refine ⟨blast, Finset.mem_insert_self _ _, ?_⟩
            rw [two_le_card_inter_iff]
            exact ⟨x, hxS, y, hyS, hxy, Finset.mem_Ico.mpr ⟨by omega, hxn⟩,
              Finset.mem_Ico.mpr ⟨by omega, hyn⟩⟩
    · intro A hA
      have hA_le_ℓ : A.card ≤ ℓ := by
        rcases Finset.mem_insert.mp hA with rfl | hA
        · rw [Nat.card_Ico]
          dsimp only [offset, m, ℓ] at *
          omega
        · rcases Finset.mem_union.mp hA with hA | hA
          · rcases Finset.mem_image.mp hA with ⟨k, _, rfl⟩
            rw [Nat.card_Ico]
            have : (k + 1) * ℓ = k * ℓ + ℓ := by ring
            omega
          · rw [(hLpp_spec A hA).2]
            exact hq1_le
      exact (Nat.cast_le.mpr hA_le_ℓ).trans hℓ_real
    · have hL_le : L.card ≤ q ^ 2 + q + s - 1 := by
        have hb : blocks.card ≤ s - 3 := Finset.card_image_le.trans (by simp)
        have h1 : L.card ≤ (blocks ∪ Lpp).card + 1 := Finset.card_insert_le _ _
        have h2 : (blocks ∪ Lpp).card ≤ blocks.card + Lpp.card := Finset.card_union_le _ _
        have := hs3
        omega
      exact (Nat.cast_le.mpr hL_le).trans hcard_bound

end AsymptoticTight

/-! ### 4. Planar Point-Line Corollary (Corollary 1) -/

section PlanarCorollary

/-- **Corollary 1 (lower bound)** (`scover.tex:141–145`): given an `s`-cover lower bound `hlower`
above threshold `n₀`, any configuration of `n ≥ n₀` points and a finite family `L` of lines in
$\mathbb{R}^2$ such that each line contains at most `(n - 1)/(s - 1)` points and every `s`-subset
of points has at least two collinear points satisfies `|L| ≥ (n - 1)/(s - 1) + s - 1`. -/
theorem planar_lines_lower_bound {s n₀ n : ℕ}
    (hlower : ∀ {m : ℕ}, n₀ ≤ m →
      ∀ {X : Finset (EuclideanSpace ℝ (Fin 2))}
        {H : Finset (Finset (EuclideanSpace ℝ (Fin 2)))},
        X.card = m → IsSCover s X H →
        (∀ A ∈ H, (A.card : ℝ) ≤ ((m : ℝ) - 1) / ((s : ℝ) - 1)) →
        ((m : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) ≤ (H.card : ℝ))
    (hn₀ : n₀ ≤ n)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hn : P.card = n)
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hdim : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    (hmax : ∀ ℓ ∈ L, ∀ [DecidablePred fun x ↦ x ∈ ℓ],
      ((P.filter (· ∈ ℓ)).card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    (hcov : ∀ S ⊆ P, S.card = s → ∃ ℓ ∈ L, ∃ (_ : DecidablePred fun x ↦ x ∈ ℓ),
      2 ≤ (S.filter (· ∈ ℓ)).card) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) ≤ (L.card : ℝ) := by
  classical
  let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun ℓ ↦ P.filter (· ∈ ℓ)
  let H : Finset (Finset (EuclideanSpace ℝ (Fin 2))) := L.image f
  have hscov : IsSCover s P H := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨ℓ, _, rfl⟩
      exact Finset.filter_subset _ _
    · intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨ℓ₁, hℓ₁, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨ℓ₂, hℓ₂, rfl⟩
      have hℓ_ne : ℓ₁ ≠ ℓ₂ := fun h ↦ hAB (by subst h; rfl)
      exact affineSubspace_inter_card_le_one (hdim ℓ₁ hℓ₁) (hdim ℓ₂ hℓ₂) hℓ_ne
    · intro S hSP hScard
      obtain ⟨ℓ, hℓL, instDec, h2⟩ := hcov S hSP hScard
      refine ⟨f ℓ, Finset.mem_image_of_mem f hℓL, ?_⟩
      have heq : S ∩ f ℓ = @Finset.filter _ (· ∈ ℓ) instDec S := by
        ext x
        simp only [f, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hSP h.1, h.2⟩⟩
      rw [heq]
      exact h2
  have hmaxH : ∀ A ∈ H, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨ℓ, hℓL, rfl⟩
    exact hmax ℓ hℓL
  have hH_ge := hlower hn₀ hn hscov hmaxH
  have hH_le : (H.card : ℝ) ≤ (L.card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  exact hH_ge.trans hH_le

/-- **Corollary 1 (tight planar realization)** (`scover.tex:141–145`): for `s ≥ 2` and
`n ≥ s * (s - 1) + 1` with `(s - 1) ∣ (n - 1)`, the grid-plus-apex construction can be realized
by `n` points and `t + s - 1 = (n - 1)/(s - 1) + s - 1` lines in $\mathbb{R}^2$. -/
theorem planar_lines_tight_of_dvd {s n : ℕ} (hs : 2 ≤ s) (hn : s * (s - 1) + 1 ≤ n)
    (hdvd : (s - 1) ∣ (n - 1)) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      P.card = n ∧
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
      (∀ ℓ ∈ L, ∀ [DecidablePred fun x ↦ x ∈ ℓ],
        ((P.filter (· ∈ ℓ)).card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) ∧
      (∀ S ⊆ P, S.card = s → ∃ ℓ ∈ L, ∃ (_ : DecidablePred fun x ↦ x ∈ ℓ),
        2 ≤ (S.filter (· ∈ ℓ)).card) ∧
      (L.card : ℝ) = ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) := by
  classical
  let t := (n - 1) / (s - 1)
  have hmul : (s - 1) * t = n - 1 := Nat.mul_div_cancel' hdvd
  have hn_eq : t * (s - 1) + 1 = n := by
    rw [mul_comm]
    omega
  have hst : s ≤ t := by
    by_contra hlt
    have : t ≤ s - 1 := by omega
    have h1 : (s - 1) * t ≤ (s - 1) * (s - 1) := Nat.mul_le_mul_left (s - 1) this
    have h2 : s * (s - 1) = (s - 1) * (s - 1) + (s - 1) := by
      calc s * (s - 1) = ((s - 1) + 1) * (s - 1) := by congr 1; omega
        _ = (s - 1) * (s - 1) + (s - 1) := by ring
    omega
  let φ := planarGridPt (s := s) (t := t)
  have hφ_inj : Function.Injective φ := planarGridPt_injective s t
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := (gridApexGround s t).image φ
  let L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
    (Finset.univ.image (@planarConcLine t)) ∪ (Finset.univ.image (@planarHorizLine s))
  have hconc_filter : ∀ j : Fin t,
      P.filter (· ∈ planarConcLine j) = (gridRowApex s t j).image φ := by
    intro j
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_image, gridApexGround, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, rfl⟩, hp⟩
      rw [mem_planarConcLine_iff] at hp
      rcases u with ⟨j', i'⟩ | ⟨⟩
      · simp only [φ, planarGridPt_inl, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
        have hi_ne : (((i'.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hj_ne : (((j'.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hp' : ((i'.1 + 1 : ℕ) : ℝ) * ((j'.1 + 1 : ℕ) : ℝ) =
            ((j.1 + 1 : ℕ) : ℝ) * ((i'.1 + 1 : ℕ) : ℝ) := by
          calc ((i'.1 + 1 : ℕ) : ℝ) * ((j'.1 + 1 : ℕ) : ℝ)
              = (((j.1 + 1 : ℕ) : ℝ) * (((i'.1 + 1 : ℕ) : ℝ) / ((j'.1 + 1 : ℕ) : ℝ))) *
                  ((j'.1 + 1 : ℕ) : ℝ) := by rw [← hp]
            _ = ((j.1 + 1 : ℕ) : ℝ) * ((i'.1 + 1 : ℕ) : ℝ) := by
                  rw [mul_assoc, div_mul_cancel₀ _ hj_ne]
        have hj_eq : ((j'.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) :=
          mul_left_cancel₀ hi_ne (by linarith)
        have hj : j' = j := Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast hj_eq))
        subst hj
        exact ⟨Sum.inl (j', i'),
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i')), rfl⟩
      · exact ⟨Sum.inr (), Finset.mem_insert_self _ _, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, rfl⟩, ?_⟩
      rw [mem_planarConcLine_iff]
      simp only [gridRowApex, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu
      rcases hu with rfl | ⟨i', rfl⟩
      · simp [φ]
      · simp only [φ, planarGridPt_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hj_ne : (((j.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp
  have hhoriz_filter : ∀ i : Fin (s - 1),
      P.filter (· ∈ planarHorizLine i) = (gridCol s t i).image φ := by
    intro i
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_image, gridApexGround, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, rfl⟩, hp⟩
      rw [mem_planarHorizLine_iff] at hp
      rcases u with ⟨j', i'⟩ | u'
      · simp only [φ, planarGridPt_inl, Matrix.cons_val_one] at hp
        have hi_nat : i'.1 + 1 = i.1 + 1 := by simpa using hp
        have hi : i' = i := Fin.ext (by omega)
        subst hi
        exact ⟨Sum.inl (j', i'), Finset.mem_image_of_mem _ (Finset.mem_univ j'), rfl⟩
      · cases u'
        simp only [φ, planarGridPt_inr, Matrix.cons_val_one, Matrix.cons_val_zero] at hp
        linarith [show (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) by positivity]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, rfl⟩, ?_⟩
      rw [mem_planarHorizLine_iff]
      rcases Finset.mem_image.mp hu with ⟨j', _, rfl⟩
      simp [φ]
  have hconc_inj : Function.Injective (planarConcLine (t := t)) := by
    intro j₁ j₂ h
    let i₀ : Fin (s - 1) := ⟨0, by omega⟩
    have hmem : φ (Sum.inl (j₁, i₀)) ∈ P.filter (· ∈ planarConcLine j₂) := by
      rw [← h, hconc_filter]
      exact Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)))
    rw [hconc_filter] at hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
    have := hφ_inj hu_eq
    subst this
    simp only [gridRowApex, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, false_or] at hu
    rcases hu with ⟨_, hj, _⟩
    exact hj.symm
  have hhoriz_inj : Function.Injective (planarHorizLine (s := s)) := by
    intro i₁ i₂ h
    let j₀ : Fin t := ⟨0, by omega⟩
    have hmem : φ (Sum.inl (j₀, i₁)) ∈ P.filter (· ∈ planarHorizLine i₂) := by
      rw [← h, hhoriz_filter]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₀))
    rw [hhoriz_filter] at hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
    have := hφ_inj hu_eq
    subst this
    rcases Finset.mem_image.mp hu with ⟨_, _, hi⟩
    exact (Prod.mk.inj (Sum.inl.inj hi)).2.symm
  have hL_disj : Disjoint (Finset.univ.image (planarConcLine (t := t)))
      (Finset.univ.image (planarHorizLine (s := s))) := by
    rw [Finset.disjoint_left]
    intro ℓ hℓ1 hℓ2
    rcases Finset.mem_image.mp hℓ1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hℓ2 with ⟨i, _, hi⟩
    have hz : φ (Sum.inr ()) ∈ planarHorizLine i := by
      rw [hi, mem_planarConcLine_iff]
      simp [φ]
    rw [mem_planarHorizLine_iff] at hz
    simp only [φ, planarGridPt_inr, Matrix.cons_val_one, Matrix.cons_val_zero] at hz
    linarith [show (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) by positivity]
  have hs1_ne : ((s : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have ht_real : (t : ℝ) = ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
    rw [eq_div_iff hs1_ne]
    have hmul_r : (((s - 1) * t : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)] at hmul_r
    linarith
  refine ⟨P, L, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hφ_inj, gridApexGround_card, hn_eq]
  · intro ℓ hℓ
    rcases Finset.mem_union.mp hℓ with hℓ | hℓ
    · rcases Finset.mem_image.mp hℓ with ⟨j, _, rfl⟩
      rw [planarConcLine_direction]
      refine finrank_span_singleton fun h0 ↦ ?_
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
      simp at this
    · rcases Finset.mem_image.mp hℓ with ⟨i, _, rfl⟩
      rw [planarHorizLine_direction]
      refine finrank_span_singleton fun h0 ↦ ?_
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
      simp at this
  · intro ℓ hℓ instDec
    rw [← ht_real]
    have hcard_le : (@Finset.filter _ (· ∈ ℓ) instDec P).card ≤ t := by
      rcases Finset.mem_union.mp hℓ with hℓ | hℓ
      · rcases Finset.mem_image.mp hℓ with ⟨j, _, rfl⟩
        rw [Subsingleton.elim instDec (Classical.decPred _), hconc_filter,
          Finset.card_image_of_injective _ hφ_inj, gridRowApex_card hs]
        exact hst
      · rcases Finset.mem_image.mp hℓ with ⟨i, _, rfl⟩
        rw [Subsingleton.elim instDec (Classical.decPred _), hhoriz_filter,
          Finset.card_image_of_injective _ hφ_inj, gridCol_card]
    exact_mod_cast hcard_le
  · intro S hSP hScard
    let S₀ : Finset ((Fin t × Fin (s - 1)) ⊕ Unit) := (gridApexGround s t).filter fun u ↦ φ u ∈ S
    have hS₀_img : S₀.image φ = S := by
      ext p
      simp only [S₀, Finset.mem_image, Finset.mem_filter, gridApexGround, Finset.mem_univ, true_and]
      refine ⟨fun ⟨u, hu, hup⟩ ↦ hup ▸ hu, fun hp ↦ ?_⟩
      rcases Finset.mem_image.mp (hSP hp) with ⟨u, _, rfl⟩
      exact ⟨u, hp, rfl⟩
    have hS₀_card : S₀.card = s := by
      rw [← Finset.card_image_of_injective _ hφ_inj, hS₀_img, hScard]
    obtain ⟨A, hAL, h2⟩ := (gridApex_isSCover (t := t) hs).2.2 S₀ (Finset.subset_univ _) hS₀_card
    have hsub_img : (S₀ ∩ A).image φ ⊆ S.filter fun p ↦ p ∈ A.image φ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      rw [Finset.mem_inter] at hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu.1).2,
        Finset.mem_image_of_mem _ hu.2⟩
    have hcard_img : 2 ≤ (S.filter fun p ↦ p ∈ A.image φ).card := by
      calc 2 ≤ (S₀ ∩ A).card := h2
        _ = ((S₀ ∩ A).image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ (S.filter fun p ↦ p ∈ A.image φ).card := Finset.card_le_card hsub_img
    rcases Finset.mem_union.mp hAL with hAL | hAL
    · rcases Finset.mem_image.mp hAL with ⟨i, _, rfl⟩
      refine ⟨planarHorizLine i,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), inferInstance, ?_⟩
      have hfilt_eq : S.filter (· ∈ planarHorizLine i) =
          S.filter fun p ↦ p ∈ (gridCol s t i).image φ := by
        ext p
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hpS, hpℓ⟩ ↦ ⟨hpS, ?_⟩, fun ⟨hpS, hpA⟩ ↦ ⟨hpS, ?_⟩⟩
        · have : p ∈ P.filter (· ∈ planarHorizLine i) := Finset.mem_filter.mpr ⟨hSP hpS, hpℓ⟩
          rwa [hhoriz_filter] at this
        · have : p ∈ P.filter (· ∈ planarHorizLine i) := by
            rw [hhoriz_filter]
            exact hpA
          exact (Finset.mem_filter.mp this).2
      rw [hfilt_eq]
      exact hcard_img
    · rcases Finset.mem_image.mp hAL with ⟨j, _, rfl⟩
      refine ⟨planarConcLine j,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), inferInstance, ?_⟩
      have hfilt_eq : S.filter (· ∈ planarConcLine j) =
          S.filter fun p ↦ p ∈ (gridRowApex s t j).image φ := by
        ext p
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hpS, hpℓ⟩ ↦ ⟨hpS, ?_⟩, fun ⟨hpS, hpA⟩ ↦ ⟨hpS, ?_⟩⟩
        · have : p ∈ P.filter (· ∈ planarConcLine j) := Finset.mem_filter.mpr ⟨hSP hpS, hpℓ⟩
          rwa [hconc_filter] at this
        · have : p ∈ P.filter (· ∈ planarConcLine j) := by
            rw [hconc_filter]
            exact hpA
          exact (Finset.mem_filter.mp this).2
      rw [hfilt_eq]
      exact hcard_img
  · rw [← ht_real]
    have hL_card : L.card = t + s - 1 := by
      rw [Finset.card_union_of_disjoint hL_disj,
        Finset.card_image_of_injective _ hconc_inj,
        Finset.card_image_of_injective _ hhoriz_inj]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_r : (L.card : ℝ) = ((t + s - 1 : ℕ) : ℝ) := by exact_mod_cast hL_card
    push_cast [Nat.cast_sub (by omega : 1 ≤ t + s)] at hcard_r
    linarith

end PlanarCorollary

end Papers.arxiv_2411_14634
