module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, Andrey Kupavskii,
   "Intersection Problems and a Correlation Inequality for Integer Sequences", arXiv:2408.08221,
   https://arxiv.org/abs/2408.08221, DOI: https://doi.org/10.1137/24m168550x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_08221.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $P$-Complete Correlation Inequality, Kleitman–Harris Specialization, and Splitting Lemma

This module formalizes the correlation inequality for $P$- and $Q$-complete word families, its
Kleitman–Harris specialization on the Boolean cube, and the Splitting Lemma for extremal
$\vec{t}$-intersecting density from Sections 1 and 2 of Peter Frankl and Andrey Kupavskii
(*Intersection Problems and a Correlation Inequality for Integer Sequences*, `arXiv:2408.08221`,
CC BY 4.0). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_08221.pCompleteClosure`, `isPComplete_pCompleteClosure`,
  `isWordTIntersecting_pCompleteClosure`: $P$-complete closures.
- `Papers.arxiv_2408_08221.pComplete_correlation_fin`, `pComplete_correlation`,
  `pComplete_correlation_prob`: correlation inequality (`thm2`, `\eqref{eq5}`).
- `Papers.arxiv_2408_08221.pComplete_correlation_kleitman_harris`,
  `pComplete_correlation_fin_two_iff_kleitman_harris`,
  `pBiasedMeasure_inter_le_of_isUpperSet_isLowerSet`: Boolean Kleitman–Harris specialization.
- `Papers.arxiv_2408_08221.maxTupleTInterCard`, `pMax`, `keepPrefix`, `keepSuffix`,
  `pMax_le_mul_restrict_of_disjoint`, `pMax_le_pMax_keepPrefix_mul_keepSuffix`,
  `pMax_le_prod_single`: extremal density and Splitting Lemma (`\eqref{eq6}`).
- `Papers.arxiv_2408_08221.exists_pComplete_correlation_witness`: witness on `Fin 2 → Fin 3`.

## Source correspondence

From `main.tex`:
- Theorem `\label{thm2}` (`\eqref{eq5}`, L131–140): `pComplete_correlation*`.
- Kleitman–Harris remark (L141): `pComplete_correlation_kleitman_harris`,
  `pComplete_correlation_fin_two_iff_kleitman_harris`.
- Extremal density `p(n, s, t)` and Splitting Lemma (`\eqref{eq6}`, L163–182): `pMax`,
  `pMax_le_pMax_keepPrefix_mul_keepSuffix`, `pMax_le_prod_single`.

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_08221

open Finset

/-! ### 1. $P$-complete closures -/

section PCompleteClosure
variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- The `P`-complete closure `ℱ(P)` of a finite word family `ℱ : Finset (ι → α)`, consisting of
all words `z` with `WordLtP P y z` for some `y ∈ ℱ`. -/
noncomputable def pCompleteClosure (P : Set α) (ℱ : Finset (ι → α)) : Finset (ι → α) :=
  by classical exact Finset.univ.filter fun z ↦ ∃ y ∈ ℱ, WordLtP P y z

/-- Definitional unfolding of `pCompleteClosure`. -/
theorem pCompleteClosure_def (P : Set α) (ℱ : Finset (ι → α)) :
    pCompleteClosure P ℱ =
      by classical exact Finset.univ.filter fun z ↦ ∃ y ∈ ℱ, WordLtP P y z := rfl

/-- Membership characterization for `pCompleteClosure`. -/
@[simp, grind =] theorem mem_pCompleteClosure {P : Set α} {ℱ : Finset (ι → α)} {z : ι → α} :
    z ∈ pCompleteClosure P ℱ ↔ ∃ y ∈ ℱ, WordLtP P y z := by
  classical simp [pCompleteClosure_def]

/-- Every family `ℱ` is contained in its `P`-complete closure. -/
theorem subset_pCompleteClosure (P : Set α) (ℱ : Finset (ι → α)) :
    ℱ ⊆ pCompleteClosure P ℱ :=
  fun y hy ↦ mem_pCompleteClosure.mpr ⟨y, hy, wordLtP_refl P y⟩

/-- `pCompleteClosure P ℱ` is `P`-complete. -/
theorem isPComplete_pCompleteClosure (P : Set α) (ℱ : Finset (ι → α)) :
    IsPComplete P (pCompleteClosure P ℱ : Set (ι → α)) := by
  rw [isPComplete_iff]
  intro x z hxz hx
  obtain ⟨y, hy, hyx⟩ := mem_pCompleteClosure.mp (mem_coe.mp hx)
  exact mem_coe.mpr (mem_pCompleteClosure.mpr ⟨y, hy, wordLtP_trans hyx hxz⟩)

/-- If `ℱ` is `t`-intersecting, then `pCompleteClosure P ℱ` is
`(fun a ↦ if a ∈ P then t a else 0)`-intersecting. -/
theorem isWordTIntersecting_pCompleteClosure (P : Set α) [DecidablePred (· ∈ P)]
    {t : α → ℕ} {ℱ : Finset (ι → α)} (hℱ : IsWordTIntersecting t (ℱ : Set (ι → α))) :
    IsWordTIntersecting (fun a ↦ if a ∈ P then t a else 0)
      (pCompleteClosure P ℱ : Set (ι → α)) := by
  classical
  rw [isWordTIntersecting_iff]
  intro y' hy' z' hz' a
  by_cases ha : a ∈ P
  · simp only [ha, ↓reduceIte]
    obtain ⟨y, hy, hyy'⟩ := mem_pCompleteClosure.mp (mem_coe.mp hy')
    obtain ⟨z, hz, hzz'⟩ := mem_pCompleteClosure.mp (mem_coe.mp hz')
    refine (isWordTIntersecting_iff.mp hℱ hy hz a).trans (Finset.card_le_card fun i hi ↦ ?_)
    obtain ⟨hya, hza⟩ := Finset.mem_inter.mp hi
    rw [mem_coordLetterSet] at hya hza
    have hy'i : y' i = a :=
      ((wordLtP_iff.mp hyy' i).resolve_right (fun hnot ↦ hnot (hya ▸ ha))).symm.trans hya
    have hz'i : z' i = a :=
      ((wordLtP_iff.mp hzz' i).resolve_right (fun hnot ↦ hnot (hza ▸ ha))).symm.trans hza
    exact Finset.mem_inter.mpr ⟨mem_coordLetterSet.mpr hy'i, mem_coordLetterSet.mpr hz'i⟩
  · simp [ha]

end PCompleteClosure

/-! ### 2. Correlation inequality for $P$- and $Q$-complete families -/

section CorrelationTheorem

private noncomputable def snocSlice {n : ℕ} {α : Type*} [Fintype α]
    (ℱ : Finset (Fin (n + 1) → α)) (a : α) : Finset (Fin n → α) :=
  by classical exact Finset.univ.filter fun x ↦ Fin.snoc x a ∈ ℱ

private lemma mem_snocSlice {n : ℕ} {α : Type*} [Fintype α]
    {ℱ : Finset (Fin (n + 1) → α)} {a : α} {x : Fin n → α} :
    x ∈ snocSlice ℱ a ↔ Fin.snoc x a ∈ ℱ := by
  classical simp [snocSlice]

private lemma card_eq_sum_snocSlice {n : ℕ} {α : Type*} [Fintype α]
    (ℱ : Finset (Fin (n + 1) → α)) :
    #ℱ = ∑ a : α, #(snocSlice ℱ a) := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun y _ ↦ (⟨y (Fin.last n), Fin.init y⟩ : Σ _ : α, Fin n → α))
    (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_univ, mem_snocSlice, true_and]
    simpa [Fin.snoc_init_self] using hy
  · have h1 : y₁ (Fin.last n) = y₂ (Fin.last n) := (Sigma.mk.inj_iff.mp h).1
    have h2 : Fin.init y₁ = Fin.init y₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [← Fin.snoc_init_self y₁, ← Fin.snoc_init_self y₂, h1, h2]
  · simp only [Finset.mem_sigma, Finset.mem_univ, mem_snocSlice, true_and] at hp
    exact ⟨Fin.snoc p.2 p.1, hp, Sigma.ext (by simp) (by simp)⟩

private lemma snocSlice_inter {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ℱ 𝒢 : Finset (Fin (n + 1) → α)) (a : α) :
    snocSlice (ℱ ∩ 𝒢) a = snocSlice ℱ a ∩ snocSlice 𝒢 a := by
  ext x; simp [mem_snocSlice]

private lemma snocSlice_isPComplete {n : ℕ} {α : Type*} [Fintype α] {P : Set α}
    {ℱ : Finset (Fin (n + 1) → α)} (hℱ : IsPComplete P (ℱ : Set (Fin (n + 1) → α)))
    (a : α) : IsPComplete P (snocSlice ℱ a : Set (Fin n → α)) := by
  rw [isPComplete_iff]; intro x y hxy hx; rw [mem_coe, mem_snocSlice] at hx ⊢
  refine isPComplete_iff.mp hℱ (wordLtP_iff.mpr fun i ↦ ?_) hx
  induction i using Fin.lastCases with
  | last => simp [Fin.snoc_last]
  | cast j => simpa [Fin.snoc_castSucc] using wordLtP_iff.mp hxy j

private lemma snocSlice_subset_of_notMem {n : ℕ} {α : Type*} [Fintype α] {P : Set α}
    {ℱ : Finset (Fin (n + 1) → α)} (hℱ : IsPComplete P (ℱ : Set (Fin (n + 1) → α)))
    {a b : α} (ha : a ∉ P) : snocSlice ℱ a ⊆ snocSlice ℱ b := by
  intro x hx; rw [mem_snocSlice] at hx ⊢
  refine isPComplete_iff.mp hℱ (wordLtP_iff.mpr fun i ↦ ?_) hx
  induction i using Fin.lastCases with
  | last => exact Or.inr (by simpa [Fin.snoc_last] using ha)
  | cast j => exact Or.inl (by simp [Fin.snoc_castSucc])

/-- **Correlation inequality for $P$- and $Q$-complete families** on `Fin n → α`: if `P, Q ⊆ α`
are nonempty and disjoint, `ℱ` is `P`-complete, and `𝒢` is `Q`-complete, then
`Fintype.card α ^ n * #(ℱ ∩ 𝒢) ≤ #ℱ * #𝒢`. -/
theorem pComplete_correlation_fin {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Set α} (hP : P.Nonempty) (hQ : Q.Nonempty) (hPQ : Disjoint P Q)
    {ℱ 𝒢 : Finset (Fin n → α)}
    (hℱ : IsPComplete P (ℱ : Set (Fin n → α)))
    (h𝒢 : IsPComplete Q (𝒢 : Set (Fin n → α))) :
    Fintype.card α ^ n * #(ℱ ∩ 𝒢) ≤ #ℱ * #𝒢 := by
  classical
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases hFG : (ℱ ∩ 𝒢).Nonempty
    · obtain ⟨x, hx⟩ := hFG
      have full : ∀ {R : Set α} {ℋ : Finset (Fin 0 → α)},
          IsPComplete R (ℋ : Set (Fin 0 → α)) → x ∈ ℋ → ℋ = Finset.univ := fun hℋ hxH ↦ by
        ext y; simp only [Finset.mem_univ, iff_true]
        exact mem_coe.mp (isPComplete_iff.mp hℋ (wordLtP_iff.mpr fun i ↦ Fin.elim0 i)
          (mem_coe.mpr hxH))
      rw [full hℱ (Finset.mem_inter.mp hx).1, full h𝒢 (Finset.mem_inter.mp hx).2,
        Finset.inter_self, Finset.card_univ, Fintype.card_unique, mul_one]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFG, Finset.card_empty]; exact Nat.zero_le _
  | succ n ih =>
    let f : α → ℤ := fun a ↦ (#(snocSlice ℱ a) : ℤ)
    let g : α → ℤ := fun a ↦ (#(snocSlice 𝒢 a) : ℤ)
    obtain ⟨a₀, ha₀P⟩ := hP; obtain ⟨b₀, hb₀Q⟩ := hQ
    have ha₀Q : a₀ ∉ Q := Set.disjoint_left.mp hPQ ha₀P
    have hb₀P : b₀ ∉ P := Set.disjoint_right.mp hPQ hb₀Q
    let f₀ : ℤ := f b₀; let g₀ : ℤ := g a₀
    have hf_eq : ∀ a ∉ P, f a = f₀ := fun a haP ↦ le_antisymm
      (Int.ofNat_le.mpr (Finset.card_le_card (snocSlice_subset_of_notMem hℱ haP (b := b₀))))
      (Int.ofNat_le.mpr (Finset.card_le_card (snocSlice_subset_of_notMem hℱ hb₀P (b := a))))
    have hg_eq : ∀ a ∉ Q, g a = g₀ := fun a haQ ↦ le_antisymm
      (Int.ofNat_le.mpr (Finset.card_le_card (snocSlice_subset_of_notMem h𝒢 haQ (b := a₀))))
      (Int.ofNat_le.mpr (Finset.card_le_card (snocSlice_subset_of_notMem h𝒢 ha₀Q (b := a))))
    have hf_le : ∀ a : α, f₀ ≤ f a := fun a ↦
      Int.ofNat_le.mpr (Finset.card_le_card (snocSlice_subset_of_notMem hℱ hb₀P (b := a)))
    have hg_le : ∀ a : α, g₀ ≤ g a := fun a ↦
      Int.ofNat_le.mpr (Finset.card_le_card (snocSlice_subset_of_notMem h𝒢 ha₀Q (b := a)))
    have hdisj_fg : ∀ a : α, (f a - f₀) * (g a - g₀) = 0 := fun a ↦ by
      by_cases haP : a ∈ P
      · rw [hg_eq a (Set.disjoint_left.mp hPQ haP), sub_self, mul_zero]
      · rw [hf_eq a haP, sub_self, zero_mul]
    have hih : ∀ a : α, ((Fintype.card α : ℤ) ^ n) * (#(snocSlice (ℱ ∩ 𝒢) a) : ℤ) ≤
        f a * g a := fun a ↦ by
      rw [snocSlice_inter]
      have hnat := ih (snocSlice_isPComplete hℱ a) (snocSlice_isPComplete h𝒢 a)
      dsimp only [f, g]; exact_mod_cast hnat
    have hsum_F : (#ℱ : ℤ) = ∑ a : α, f a := by
      dsimp only [f]; exact_mod_cast card_eq_sum_snocSlice ℱ
    have hsum_G : (#𝒢 : ℤ) = ∑ a : α, g a := by
      dsimp only [g]; exact_mod_cast card_eq_sum_snocSlice 𝒢
    have hsum_FG : (#(ℱ ∩ 𝒢) : ℤ) = ∑ a : α, (#(snocSlice (ℱ ∩ 𝒢) a) : ℤ) := by
      exact_mod_cast card_eq_sum_snocSlice (ℱ ∩ 𝒢)
    have hsum_fg_eq : ∑ a : α, f a * g a =
        (Fintype.card α : ℤ) * f₀ * g₀ +
          f₀ * (∑ a : α, (g a - g₀)) + g₀ * (∑ a : α, (f a - f₀)) := by
      have hterm : ∀ a : α, f a * g a = f₀ * g₀ + f₀ * (g a - g₀) + g₀ * (f a - f₀) :=
        fun a ↦ by linear_combination hdisj_fg a
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
    have hF_split : (#ℱ : ℤ) = (Fintype.card α : ℤ) * f₀ + ∑ a : α, (f a - f₀) := by
      rw [hsum_F, show (Fintype.card α : ℤ) * f₀ = ∑ _a : α, f₀ by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hG_split : (#𝒢 : ℤ) = (Fintype.card α : ℤ) * g₀ + ∑ a : α, (g a - g₀) := by
      rw [hsum_G, show (Fintype.card α : ℤ) * g₀ = ∑ _a : α, g₀ by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnonneg : 0 ≤ (∑ a : α, (f a - f₀)) * (∑ a : α, (g a - g₀)) :=
      mul_nonneg (Finset.sum_nonneg fun a _ ↦ sub_nonneg.mpr (hf_le a))
        (Finset.sum_nonneg fun a _ ↦ sub_nonneg.mpr (hg_le a))
    have hle_int : (Fintype.card α : ℤ) ^ (n + 1) * (#(ℱ ∩ 𝒢) : ℤ) ≤ (#ℱ : ℤ) * (#𝒢 : ℤ) := by
      calc (Fintype.card α : ℤ) ^ (n + 1) * (#(ℱ ∩ 𝒢) : ℤ)
          = (Fintype.card α : ℤ) * ∑ a : α,
              ((Fintype.card α : ℤ) ^ n * (#(snocSlice (ℱ ∩ 𝒢) a) : ℤ)) := by
            rw [hsum_FG, pow_succ', mul_assoc, Finset.mul_sum]
        _ ≤ (Fintype.card α : ℤ) * ∑ a : α, f a * g a :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hih a) (Int.natCast_nonneg _)
        _ ≤ (#ℱ : ℤ) * (#𝒢 : ℤ) := by
            rw [hsum_fg_eq, hF_split, hG_split]
            nlinarith [hnonneg]
    exact_mod_cast hle_int

/-- **Correlation inequality for $P$- and $Q$-complete families** over an arbitrary finite
coordinate type `ι`. -/
theorem pComplete_correlation {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {P Q : Set α} (hP : P.Nonempty) (hQ : Q.Nonempty) (hPQ : Disjoint P Q)
    {ℱ 𝒢 : Finset (ι → α)}
    (hℱ : IsPComplete P (ℱ : Set (ι → α)))
    (h𝒢 : IsPComplete Q (𝒢 : Set (ι → α))) :
    Fintype.card α ^ Fintype.card ι * #(ℱ ∩ 𝒢) ≤ #ℱ * #𝒢 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eFun : (ι → α) ≃ (Fin (Fintype.card ι) → α) :=
    ⟨fun y i ↦ y (e.symm i), fun z j ↦ z (e j),
     fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  have map_comp : ∀ {R : Set α} {ℋ : Finset (ι → α)},
      IsPComplete R (ℋ : Set (ι → α)) →
        IsPComplete R ((ℋ.map eFun.toEmbedding) : Set (Fin (Fintype.card ι) → α)) := by
    intro R ℋ hℋ
    rw [isPComplete_iff]
    intro x y hxy hx
    rw [mem_coe, mem_map] at hx ⊢
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    refine ⟨eFun.symm y, mem_coe.mp (isPComplete_iff.mp hℋ (wordLtP_iff.mpr fun j ↦ ?_)
      (mem_coe.mpr hx₀)), by simp⟩
    simpa [eFun] using wordLtP_iff.mp hxy (e j)
  have heq : ℱ.map eFun.toEmbedding ∩ 𝒢.map eFun.toEmbedding = (ℱ ∩ 𝒢).map eFun.toEmbedding := by
    ext z; simp
  simpa [heq] using pComplete_correlation_fin hP hQ hPQ (map_comp hℱ) (map_comp h𝒢)

/-- Probabilistic negative-correlation form of `pComplete_correlation`: under the uniform
distribution on `ι → α`,
`#(ℱ ∩ 𝒢) / |α| ^ |ι| ≤ (#ℱ / |α| ^ |ι|) * (#𝒢 / |α| ^ |ι|)`. -/
theorem pComplete_correlation_prob {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {P Q : Set α} (hP : P.Nonempty) (hQ : Q.Nonempty) (hPQ : Disjoint P Q)
    {ℱ 𝒢 : Finset (ι → α)}
    (hℱ : IsPComplete P (ℱ : Set (ι → α)))
    (h𝒢 : IsPComplete Q (𝒢 : Set (ι → α))) :
    (#(ℱ ∩ 𝒢) : ℝ) / (Fintype.card α : ℝ) ^ Fintype.card ι ≤
      ((#ℱ : ℝ) / (Fintype.card α : ℝ) ^ Fintype.card ι) *
        ((#𝒢 : ℝ) / (Fintype.card α : ℝ) ^ Fintype.card ι) := by
  obtain ⟨a₀, _⟩ := hP
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hs_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ Fintype.card ι := by positivity
  have hcast : (Fintype.card α : ℝ) ^ Fintype.card ι * (#(ℱ ∩ 𝒢) : ℝ) ≤
      (#ℱ : ℝ) * (#𝒢 : ℝ) := by
    exact_mod_cast pComplete_correlation ⟨a₀, ‹_›⟩ hQ hPQ hℱ h𝒢
  rw [div_mul_div_comm, div_le_div_iff₀ hs_pos (mul_pos hs_pos hs_pos)]
  nlinarith [hs_pos]

end CorrelationTheorem

/-! ### 3. Kleitman–Harris specialization on binary words -/

section KleitmanHarris

private def binarySupport {α : Type*} [Fintype α] (y : α → Fin 2) : Finset α :=
  Finset.univ.filter fun i ↦ y i = 1

private lemma mem_binarySupport {α : Type*} [Fintype α] {y : α → Fin 2} {i : α} :
    i ∈ binarySupport y ↔ y i = 1 := by
  simp [binarySupport]

private noncomputable def binaryWord {α : Type*} (A : Finset α) : α → Fin 2 :=
  by classical exact fun i ↦ if i ∈ A then 1 else 0

private lemma binarySupport_binaryWord {α : Type*} [Fintype α] (A : Finset α) :
    binarySupport (binaryWord A) = A := by
  classical ext i; simp [binarySupport, binaryWord]

private lemma binaryWord_binarySupport {α : Type*} [Fintype α] (y : α → Fin 2) :
    binaryWord (binarySupport y) = y := by
  classical
  ext i
  simp only [binaryWord, mem_binarySupport]
  have hy : y i = 0 ∨ y i = 1 := by omega
  rcases hy with hy | hy <;> simp [hy]

private lemma wordLtP_singleton_one_iff {α : Type*} [Fintype α] {x y : α → Fin 2} :
    WordLtP ({1} : Set (Fin 2)) x y ↔ binarySupport x ⊆ binarySupport y := by
  rw [wordLtP_iff, Finset.subset_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [mem_binarySupport] at hi ⊢; exact ((by simpa [hi] using h i) : x i = y i).symm.trans hi
  · rcases (by omega : x i = 0 ∨ x i = 1) with hx0 | hx1
    · exact Or.inr (by simp [hx0])
    · exact Or.inl (hx1.trans (mem_binarySupport.mp (h (mem_binarySupport.mpr hx1))).symm)

private lemma wordLtP_singleton_zero_iff {α : Type*} [Fintype α] {x y : α → Fin 2} :
    WordLtP ({0} : Set (Fin 2)) x y ↔ binarySupport y ⊆ binarySupport x := by
  rw [wordLtP_iff, Finset.subset_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [mem_binarySupport] at hi ⊢
    rcases (by omega : x i = 0 ∨ x i = 1) with hx0 | hx1
    · have hi' := h i; rw [hx0] at hi'
      exact absurd ((hi'.resolve_right (by simp)).trans hi) (by decide)
    · exact hx1
  · rcases (by omega : x i = 0 ∨ x i = 1) with hx0 | hx1
    · refine Or.inl ?_
      rcases (by omega : y i = 0 ∨ y i = 1) with hy0 | hy1
      · exact hx0.trans hy0.symm
      · exact absurd (hx0.symm.trans (mem_binarySupport.mp (h (mem_binarySupport.mpr hy1))))
          (by decide)
    · exact Or.inr (by simp [hx1])

private noncomputable def toBinaryFinset {α : Type*} [Fintype α] (ℱ : Set (Finset α)) :
    Finset (α → Fin 2) :=
  by classical exact Finset.univ.filter fun y ↦ binarySupport y ∈ ℱ

private lemma mem_toBinaryFinset {α : Type*} [Fintype α] {ℱ : Set (Finset α)} {y : α → Fin 2} :
    y ∈ toBinaryFinset ℱ ↔ binarySupport y ∈ ℱ := by
  classical simp [toBinaryFinset]

private lemma toBinaryFinset_inter {α : Type*} [Fintype α] (ℱ 𝒢 : Set (Finset α)) :
    toBinaryFinset ℱ ∩ toBinaryFinset 𝒢 = toBinaryFinset (ℱ ∩ 𝒢) := by
  ext y; simp [mem_toBinaryFinset]

private lemma isPComplete_toBinaryFinset_one {α : Type*} [Fintype α] {ℱ : Set (Finset α)} :
    IsPComplete ({1} : Set (Fin 2)) (toBinaryFinset ℱ : Set (α → Fin 2)) ↔ IsUpperSet ℱ := by
  rw [isPComplete_iff]
  refine ⟨fun h A B hAB hA ↦ ?_, fun h x y hxy hx ↦ ?_⟩
  · have hlt : WordLtP ({1} : Set (Fin 2)) (binaryWord A) (binaryWord B) := by
      rw [wordLtP_singleton_one_iff, binarySupport_binaryWord, binarySupport_binaryWord]
      exact hAB
    simpa [mem_toBinaryFinset, binarySupport_binaryWord] using
      h hlt (by simpa [mem_toBinaryFinset, binarySupport_binaryWord] using hA)
  · rw [mem_coe, mem_toBinaryFinset] at hx ⊢; exact h (wordLtP_singleton_one_iff.mp hxy) hx

private lemma isPComplete_toBinaryFinset_zero {α : Type*} [Fintype α] {𝒢 : Set (Finset α)} :
    IsPComplete ({0} : Set (Fin 2)) (toBinaryFinset 𝒢 : Set (α → Fin 2)) ↔ IsLowerSet 𝒢 := by
  rw [isPComplete_iff]
  refine ⟨fun h A B hBA hA ↦ ?_, fun h x y hxy hx ↦ ?_⟩
  · have hlt : WordLtP ({0} : Set (Fin 2)) (binaryWord A) (binaryWord B) := by
      rw [wordLtP_singleton_zero_iff, binarySupport_binaryWord, binarySupport_binaryWord]
      exact hBA
    simpa [mem_toBinaryFinset, binarySupport_binaryWord] using
      h hlt (by simpa [mem_toBinaryFinset, binarySupport_binaryWord] using hA)
  · rw [mem_coe, mem_toBinaryFinset] at hx ⊢; exact h (wordLtP_singleton_zero_iff.mp hxy) hx

private lemma pBiasedMeasure_half_eq_binary_card_div {α : Type*} [Fintype α]
    (ℱ : Set (Finset α)) (ℱ' : Finset (α → Fin 2))
    (hℱ' : ∀ y : α → Fin 2, y ∈ ℱ' ↔ binarySupport y ∈ ℱ) :
    BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℱ =
      (#ℱ' : ℝ) / (Fintype.card (Fin 2) : ℝ) ^ Fintype.card α := by
  classical
  rw [BooleanFunction.pBiasedMeasure_half, Fintype.card_fin]
  have hcard : #ℱ' = #(Finset.univ.filter (· ∈ ℱ)) := by
    refine Finset.card_bij (fun y _ ↦ binarySupport y)
      (fun y hy ↦ by simpa using (hℱ' y).mp hy)
      (fun _ _ _ _ h ↦ by simpa [binaryWord_binarySupport] using congrArg binaryWord h)
      (fun A hA ↦ ⟨binaryWord A, (hℱ' (binaryWord A)).mpr (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        simpa [binarySupport_binaryWord] using hA), binarySupport_binaryWord A⟩)
  rw [hcard]; norm_num

/-- **Kleitman–Harris correlation inequality** obtained as the binary specialization
(`α → Fin 2`, `P = {1}`, `Q = {0}`) of `pComplete_correlation_prob`: under
`BooleanFunction.pBiasedMeasure (1 / 2)`, every upper set `ℱ` and lower set `𝒢` are negatively
correlated. -/
theorem pComplete_correlation_kleitman_harris {α : Type*} [Fintype α]
    {ℱ 𝒢 : Set (Finset α)} (hℱ : IsUpperSet ℱ) (h𝒢 : IsLowerSet 𝒢) :
    BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (ℱ ∩ 𝒢) ≤
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℱ *
        BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒢 := by
  have hPQ : Disjoint ({1} : Set (Fin 2)) {0} := by
    rw [Set.disjoint_left]; intro x h1 h0
    rw [Set.mem_singleton_iff] at h1 h0; exact absurd (h1.symm.trans h0) (by decide)
  have hprob := pComplete_correlation_prob ⟨1, rfl⟩ ⟨0, rfl⟩ hPQ
    (isPComplete_toBinaryFinset_one.mpr hℱ) (isPComplete_toBinaryFinset_zero.mpr h𝒢)
  rw [pBiasedMeasure_half_eq_binary_card_div (ℱ ∩ 𝒢) (toBinaryFinset ℱ ∩ toBinaryFinset 𝒢)
      (fun y ↦ by rw [toBinaryFinset_inter, mem_toBinaryFinset]),
    pBiasedMeasure_half_eq_binary_card_div ℱ (toBinaryFinset ℱ) (fun _ ↦ mem_toBinaryFinset),
    pBiasedMeasure_half_eq_binary_card_div 𝒢 (toBinaryFinset 𝒢) (fun _ ↦ mem_toBinaryFinset)]
  exact hprob

/-- Equivalence between the binary (`α → Fin 2`, `P = {1}`, `Q = {0}`) instance of
`pComplete_correlation` and the Kleitman–Harris correlation inequality for upper and lower
sets under `BooleanFunction.pBiasedMeasure (1 / 2)`. -/
theorem pComplete_correlation_fin_two_iff_kleitman_harris (α : Type*) [Fintype α] :
    (∀ ℱ' 𝒢' : Finset (α → Fin 2),
      IsPComplete ({1} : Set (Fin 2)) (ℱ' : Set (α → Fin 2)) →
      IsPComplete ({0} : Set (Fin 2)) (𝒢' : Set (α → Fin 2)) →
      2 ^ Fintype.card α * #(ℱ' ∩ 𝒢') ≤ #ℱ' * #𝒢') ↔
    (∀ ℱ 𝒢 : Set (Finset α), IsUpperSet ℱ → IsLowerSet 𝒢 →
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (ℱ ∩ 𝒢) ≤
        BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℱ *
          BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒢) := by
  constructor
  · intro hcorr ℱ 𝒢 hℱ h𝒢
    have hnat := hcorr (toBinaryFinset ℱ) (toBinaryFinset 𝒢)
      (isPComplete_toBinaryFinset_one.mpr hℱ) (isPComplete_toBinaryFinset_zero.mpr h𝒢)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
    have hcast : (2 : ℝ) ^ Fintype.card α *
        (#(toBinaryFinset ℱ ∩ toBinaryFinset 𝒢) : ℝ) ≤
        (#(toBinaryFinset ℱ) : ℝ) * (#(toBinaryFinset 𝒢) : ℝ) := by exact_mod_cast hnat
    rw [pBiasedMeasure_half_eq_binary_card_div (ℱ ∩ 𝒢) (toBinaryFinset ℱ ∩ toBinaryFinset 𝒢)
        (fun y ↦ by rw [toBinaryFinset_inter, mem_toBinaryFinset]),
      pBiasedMeasure_half_eq_binary_card_div ℱ (toBinaryFinset ℱ) (fun _ ↦ mem_toBinaryFinset),
      pBiasedMeasure_half_eq_binary_card_div 𝒢 (toBinaryFinset 𝒢) (fun _ ↦ mem_toBinaryFinset),
      Fintype.card_fin]; push_cast
    rw [div_mul_div_comm, div_le_div_iff₀ hden_pos (mul_pos hden_pos hden_pos)]
    nlinarith [hden_pos]
  · intro hkh ℱ' 𝒢' hℱ' h𝒢'
    let ℱ : Set (Finset α) := {A | binaryWord A ∈ ℱ'}
    let 𝒢 : Set (Finset α) := {A | binaryWord A ∈ 𝒢'}
    have hF_eq : toBinaryFinset ℱ = ℱ' := by
      ext y; simp [ℱ, mem_toBinaryFinset, binaryWord_binarySupport]
    have hG_eq : toBinaryFinset 𝒢 = 𝒢' := by
      ext y; simp [𝒢, mem_toBinaryFinset, binaryWord_binarySupport]
    have hprob := hkh ℱ 𝒢 (isPComplete_toBinaryFinset_one.mp (by simpa [hF_eq] using hℱ'))
      (isPComplete_toBinaryFinset_zero.mp (by simpa [hG_eq] using h𝒢'))
    rw [pBiasedMeasure_half_eq_binary_card_div (ℱ ∩ 𝒢) (ℱ' ∩ 𝒢')
        (fun y ↦ by simp [ℱ, 𝒢, binaryWord_binarySupport]),
      pBiasedMeasure_half_eq_binary_card_div ℱ ℱ' (fun y ↦ by simp [ℱ, binaryWord_binarySupport]),
      pBiasedMeasure_half_eq_binary_card_div 𝒢 𝒢' (fun y ↦ by simp [𝒢, binaryWord_binarySupport]),
      Fintype.card_fin] at hprob
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
    push_cast at hprob
    rw [div_mul_div_comm, div_le_div_iff₀ hden_pos (mul_pos hden_pos hden_pos)] at hprob
    exact_mod_cast (show (2 : ℝ) ^ Fintype.card α * (#(ℱ' ∩ 𝒢') : ℝ) ≤ (#ℱ' : ℝ) * (#𝒢' : ℝ) by
      nlinarith [hden_pos])

/-- General `$p$-biased` Kleitman–Harris inequality for `p ∈ [0, 1]` derived directly from
`BooleanFunction.pBiasedMeasure_mul_le_pBiasedMeasure_inter`. -/
theorem pBiasedMeasure_inter_le_of_isUpperSet_isLowerSet {α : Type*} [Fintype α]
    {ℱ 𝒢 : Set (Finset α)} (hℱ : IsUpperSet ℱ) (h𝒢 : IsLowerSet 𝒢)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    BooleanFunction.pBiasedMeasure p (ℱ ∩ 𝒢) ≤
      BooleanFunction.pBiasedMeasure p ℱ * BooleanFunction.pBiasedMeasure p 𝒢 := by
  have hhar := BooleanFunction.pBiasedMeasure_mul_le_pBiasedMeasure_inter hℱ
    (show IsUpperSet 𝒢ᶜ from fun _ _ hab ha hmem ↦ ha (h𝒢 hab hmem)) hp
  rw [BooleanFunction.pBiasedMeasure_compl p 𝒢, mul_sub, mul_one] at hhar
  have hunion : (ℱ ∩ 𝒢) ∪ (ℱ ∩ 𝒢ᶜ) = ℱ := by
    ext A; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hinter : (ℱ ∩ 𝒢) ∩ (ℱ ∩ 𝒢ᶜ) = ∅ := by
    ext A; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    tauto
  have hie := BooleanFunction.pBiasedMeasure_union_add_inter p (ℱ ∩ 𝒢) (ℱ ∩ 𝒢ᶜ)
  rw [hunion, hinter, BooleanFunction.pBiasedMeasure_empty, add_zero] at hie
  linarith

end KleitmanHarris

/-! ### 4. Extremal word density $p(n, s, \vec{t})$ and the Splitting Lemma -/

section ExtremalDensityAndSplitting

/-- Maximum cardinality `#ℱ` over all `t`-intersecting families `ℱ ⊆ [s]^n`
(`Fin n → Fin s`). -/
noncomputable def maxTupleTInterCard (n s : ℕ) (t : Fin s → ℕ) : ℕ :=
  by classical exact
    (Finset.univ.filter fun ℱ : Finset (Fin n → Fin s) ↦
      IsWordTIntersecting t (ℱ : Set (Fin n → Fin s))).sup Finset.card

/-- Definitional unfolding of `maxTupleTInterCard`. -/
theorem maxTupleTInterCard_def (n s : ℕ) (t : Fin s → ℕ) :
    maxTupleTInterCard n s t =
      by classical exact
        (Finset.univ.filter fun ℱ : Finset (Fin n → Fin s) ↦
          IsWordTIntersecting t (ℱ : Set (Fin n → Fin s))).sup Finset.card := rfl

/-- Any `t`-intersecting family `ℱ ⊆ [s]^n` satisfies `#ℱ ≤ maxTupleTInterCard n s t`. -/
theorem card_le_maxTupleTInterCard {n s : ℕ} {t : Fin s → ℕ} {ℱ : Finset (Fin n → Fin s)}
    (hℱ : IsWordTIntersecting t (ℱ : Set (Fin n → Fin s))) : #ℱ ≤ maxTupleTInterCard n s t := by
  classical
  rw [maxTupleTInterCard_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ ℱ, hℱ⟩)

/-- Existence of a `t`-intersecting family achieving `maxTupleTInterCard n s t`. -/
theorem exists_maxTupleTInterCard (n s : ℕ) (t : Fin s → ℕ) :
    ∃ ℱ : Finset (Fin n → Fin s),
      IsWordTIntersecting t (ℱ : Set (Fin n → Fin s)) ∧ #ℱ = maxTupleTInterCard n s t := by
  classical
  let S := Finset.univ.filter fun ℱ : Finset (Fin n → Fin s) ↦
    IsWordTIntersecting t (ℱ : Set (Fin n → Fin s))
  obtain ⟨ℱ, hℱS, hℱeq⟩ := Finset.exists_mem_eq_sup S
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ Finset.card
  exact ⟨ℱ, (Finset.mem_filter.mp hℱS).2, hℱeq.symm⟩

/-- Antitonicity of `maxTupleTInterCard` in `t`. -/
theorem maxTupleTInterCard_mono_anti {n s : ℕ} {t₁ t₂ : Fin s → ℕ} (ht : t₁ ≤ t₂) :
    maxTupleTInterCard n s t₂ ≤ maxTupleTInterCard n s t₁ := by
  obtain ⟨ℱ, hℱ, heq⟩ := exists_maxTupleTInterCard n s t₂
  exact heq ▸ card_le_maxTupleTInterCard (hℱ.anti_left ht)

/-- For the zero requirement `t = 0`, `maxTupleTInterCard n s 0 = s ^ n`. -/
@[simp] theorem maxTupleTInterCard_zero (n s : ℕ) : maxTupleTInterCard n s 0 = s ^ n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, _, heq⟩ := exists_maxTupleTInterCard n s 0
    have hle := ℱ.card_le_univ
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle; exact heq ▸ hle
  · simpa [Fintype.card_fun, Fintype.card_fin] using
      card_le_maxTupleTInterCard (n := n) (s := s) (t := 0) (ℱ := Finset.univ) (by simp)

/-- Extremal uniform density `p(n, s, t) = maxTupleTInterCard n s t / s ^ n`. -/
noncomputable def pMax (n s : ℕ) (t : Fin s → ℕ) : ℝ :=
  (maxTupleTInterCard n s t : ℝ) / (s : ℝ) ^ n

/-- Definitional unfolding of `pMax`. -/
theorem pMax_def (n s : ℕ) (t : Fin s → ℕ) :
    pMax n s t = (maxTupleTInterCard n s t : ℝ) / (s : ℝ) ^ n := rfl

/-- Nonnegativity of `pMax`. -/
theorem pMax_nonneg (n s : ℕ) (t : Fin s → ℕ) : 0 ≤ pMax n s t := by rw [pMax_def]; positivity

/-- Upper bound `pMax n s t ≤ 1`. -/
theorem pMax_le_one (n s : ℕ) (t : Fin s → ℕ) : pMax n s t ≤ 1 := by
  rw [pMax_def]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨ℱ, _, heq⟩ := exists_maxTupleTInterCard 0 0 t
      have hle : #ℱ ≤ 1 := by simpa [Fintype.card_fun, Fintype.card_fin] using ℱ.card_le_univ
      have hcard : (maxTupleTInterCard 0 0 t : ℝ) ≤ 1 := by exact_mod_cast (heq ▸ hle)
      simpa using hcard
    · simp [zero_pow hn.ne']
  · have hs_pos : (0 : ℝ) < (s : ℝ) ^ n := by positivity
    rw [div_le_one hs_pos]
    obtain ⟨ℱ, _, heq⟩ := exists_maxTupleTInterCard n s t
    have hle := ℱ.card_le_univ
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle; exact_mod_cast (heq ▸ hle)

/-- For `t = 0` and `1 ≤ s`, `pMax n s 0 = 1`. -/
@[simp] theorem pMax_zero (n : ℕ) {s : ℕ} (hs : 1 ≤ s) : pMax n s 0 = 1 := by
  rw [pMax_def, maxTupleTInterCard_zero]
  have hs_pos : (0 : ℝ) < (s : ℝ) ^ n := by positivity
  push_cast; exact div_self hs_pos.ne'

/-- Density upper bound for any `t`-intersecting family `ℱ ⊆ [s]^n`. -/
theorem card_div_pow_le_pMax {n s : ℕ} {t : Fin s → ℕ} {ℱ : Finset (Fin n → Fin s)}
    (hℱ : IsWordTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    (#ℱ : ℝ) / (s : ℝ) ^ n ≤ pMax n s t := by
  rw [pMax_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast card_le_maxTupleTInterCard hℱ) (by positivity)

/-- Antitonicity of `pMax` in `t`. -/
theorem pMax_anti {n s : ℕ} {t₁ t₂ : Fin s → ℕ} (ht : t₁ ≤ t₂) :
    pMax n s t₂ ≤ pMax n s t₁ := by
  rw [pMax_def, pMax_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast maxTupleTInterCard_mono_anti ht)
    (by positivity)

/-- Prefix restriction `(t_1, ..., t_r, 0, ..., 0)` of `t : Fin s → ℕ`. -/
def keepPrefix (r : ℕ) {s : ℕ} (t : Fin s → ℕ) (i : Fin s) : ℕ :=
  if i.val < r then t i else 0

/-- Definitional unfolding of `keepPrefix`. -/
theorem keepPrefix_def (r : ℕ) {s : ℕ} (t : Fin s → ℕ) :
    keepPrefix r t = fun i ↦ if i.val < r then t i else 0 := rfl

/-- Evaluation of `keepPrefix`. -/
@[simp, grind =] theorem keepPrefix_apply (r : ℕ) {s : ℕ} (t : Fin s → ℕ) (i : Fin s) :
    keepPrefix r t i = if i.val < r then t i else 0 := rfl

/-- At `r = 0`, `keepPrefix 0 t = 0`. -/
@[simp] theorem keepPrefix_zero {s : ℕ} (t : Fin s → ℕ) : keepPrefix 0 t = 0 := by ext i; simp

/-- At `r = s`, `keepPrefix s t = t`. -/
@[simp] theorem keepPrefix_self {s : ℕ} (t : Fin s → ℕ) : keepPrefix s t = t := by
  ext i; simp [i.isLt]

/-- Suffix restriction `(0, ..., 0, t_{r+1}, ..., t_s)` of `t : Fin s → ℕ`. -/
def keepSuffix (r : ℕ) {s : ℕ} (t : Fin s → ℕ) (i : Fin s) : ℕ :=
  if r ≤ i.val then t i else 0

/-- Definitional unfolding of `keepSuffix`. -/
theorem keepSuffix_def (r : ℕ) {s : ℕ} (t : Fin s → ℕ) :
    keepSuffix r t = fun i ↦ if r ≤ i.val then t i else 0 := rfl

/-- Evaluation of `keepSuffix`. -/
@[simp, grind =] theorem keepSuffix_apply (r : ℕ) {s : ℕ} (t : Fin s → ℕ) (i : Fin s) :
    keepSuffix r t i = if r ≤ i.val then t i else 0 := rfl

/-- At `r = 0`, `keepSuffix 0 t = t`. -/
@[simp] theorem keepSuffix_zero {s : ℕ} (t : Fin s → ℕ) : keepSuffix 0 t = t := by ext i; simp

/-- At `r = s`, `keepSuffix s t = 0`. -/
@[simp] theorem keepSuffix_self {s : ℕ} (t : Fin s → ℕ) : keepSuffix s t = 0 := by
  ext i; simp [i.isLt.not_ge]

/-- General splitting inequality for nonempty disjoint subsets `P, Q : Finset (Fin s)`:
`pMax n s t ≤ pMax n s (if ∈ P then t else 0) * pMax n s (if ∈ Q then t else 0)`. -/
theorem pMax_le_mul_restrict_of_disjoint {n s : ℕ} (t : Fin s → ℕ)
    {P Q : Finset (Fin s)} (hP : P.Nonempty) (hQ : Q.Nonempty) (hPQ : Disjoint P Q) :
    pMax n s t ≤
      pMax n s (fun i ↦ if i ∈ P then t i else 0) *
        pMax n s (fun i ↦ if i ∈ Q then t i else 0) := by
  classical
  obtain ⟨ℱ, hℱt, hℱeq⟩ := exists_maxTupleTInterCard n s t
  let ℱP := pCompleteClosure (P : Set (Fin s)) ℱ
  let ℱQ := pCompleteClosure (Q : Set (Fin s)) ℱ
  have hℱP_t : IsWordTIntersecting (fun i ↦ if i ∈ P then t i else 0)
      (ℱP : Set (Fin n → Fin s)) := by
    simpa only [Finset.mem_coe] using isWordTIntersecting_pCompleteClosure (P : Set (Fin s)) hℱt
  have hℱQ_t : IsWordTIntersecting (fun i ↦ if i ∈ Q then t i else 0)
      (ℱQ : Set (Fin n → Fin s)) := by
    simpa only [Finset.mem_coe] using isWordTIntersecting_pCompleteClosure (Q : Set (Fin s)) hℱt
  have hcorr := pComplete_correlation_prob (P := (P : Set (Fin s))) (Q := (Q : Set (Fin s)))
    (by exact_mod_cast hP) (by exact_mod_cast hQ) (by exact_mod_cast hPQ)
    (isPComplete_pCompleteClosure (P : Set (Fin s)) ℱ)
    (isPComplete_pCompleteClosure (Q : Set (Fin s)) ℱ)
  rw [Fintype.card_fin, Fintype.card_fin] at hcorr
  have hsub : ℱ ⊆ ℱP ∩ ℱQ :=
    Finset.subset_inter (subset_pCompleteClosure _ ℱ) (subset_pCompleteClosure _ ℱ)
  have hleft : pMax n s t ≤ (#(ℱP ∩ ℱQ) : ℝ) / (s : ℝ) ^ n := by
    rw [pMax_def, ← hℱeq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  exact hleft.trans (hcorr.trans (mul_le_mul (card_div_pow_le_pMax hℱP_t)
    (card_div_pow_le_pMax hℱQ_t) (by positivity) (pMax_nonneg _ _ _)))

/-- **Splitting Lemma**: for `1 ≤ r < s`,
`pMax n s t ≤ pMax n s (keepPrefix r t) * pMax n s (keepSuffix r t)`. -/
theorem pMax_le_pMax_keepPrefix_mul_keepSuffix {n s r : ℕ} (hr1 : 1 ≤ r) (hrs : r < s)
    (t : Fin s → ℕ) :
    pMax n s t ≤ pMax n s (keepPrefix r t) * pMax n s (keepSuffix r t) := by
  let P : Finset (Fin s) := Finset.univ.filter fun i ↦ i.val < r
  let Q : Finset (Fin s) := Finset.univ.filter fun i ↦ r ≤ i.val
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro i hiP hiQ
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hiP hiQ; omega
  have hmain := pMax_le_mul_restrict_of_disjoint (n := n) t
    ⟨⟨0, by omega⟩, by simp [P]; omega⟩ ⟨⟨r, hrs⟩, by simp [Q]⟩ hPQ
  rwa [show (fun i : Fin s ↦ if i ∈ P then t i else 0) = keepPrefix r t by
      ext i; simp [P, keepPrefix_apply],
    show (fun i : Fin s ↦ if i ∈ Q then t i else 0) = keepSuffix r t by
      ext i; simp [Q, keepSuffix_apply]] at hmain

private lemma pMax_keepPrefix_le_prod {n s : ℕ} (t : Fin s → ℕ) (k : ℕ) (hk : k ≤ s) :
    pMax n s (keepPrefix k t) ≤
      ∏ i ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < k), pMax n s (Pi.single i (t i)) := by
  classical
  induction k with
  | zero =>
    have hem : (Finset.univ.filter (fun j : Fin s ↦ j.val < 0)) = ∅ := by ext j; simp
    rw [keepPrefix_zero, hem, Finset.prod_empty]; exact pMax_le_one n s 0
  | succ k ih =>
    have hk_le : k ≤ s := Nat.le_of_succ_le hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hsingle : keepPrefix 1 t = Pi.single (⟨0, hk⟩ : Fin s) (t ⟨0, hk⟩) := by
        ext j; by_cases hj : j = ⟨0, hk⟩
        · subst hj; simp
        · have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          simp [hj, show ¬ j.val < 1 by omega]
      have hall : Finset.univ.filter (fun j : Fin s ↦ j.val < 1) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
          Fin.ext_iff, true_and]; omega
      rw [hall, Finset.prod_singleton, hsingle]
    · have hsplit : Finset.univ.filter (fun j : Fin s ↦ j.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin s ↦ j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
          Fin.ext_iff, true_and]; omega
      have hnot : (⟨k, hk⟩ : Fin s) ∉ Finset.univ.filter (fun j : Fin s ↦ j.val < k) := by simp
      let P : Finset (Fin s) := Finset.univ.filter fun j ↦ j.val < k
      let Q : Finset (Fin s) := {⟨k, hk⟩}
      have hPQ : Disjoint P Q := by rw [Finset.disjoint_singleton_right]; simp [P]
      have hdisj := pMax_le_mul_restrict_of_disjoint (n := n) (keepPrefix (k + 1) t)
        ⟨⟨0, by omega⟩, by simp [P, hkpos]⟩ ⟨⟨k, hk⟩, by simp [Q]⟩ hPQ
      have h1 : (fun i ↦ if i ∈ P then keepPrefix (k + 1) t i else 0) = keepPrefix k t := by
        ext j; by_cases hjk : j.val < k
        · simp [P, hjk, show j.val < k + 1 by omega]
        · simp [P, hjk]
      have h2 : (fun i ↦ if i ∈ Q then keepPrefix (k + 1) t i else 0) =
          Pi.single (⟨k, hk⟩ : Fin s) (t ⟨k, hk⟩) := by
        ext j; by_cases hj : j = ⟨k, hk⟩ <;> simp [Q, hj]
      rw [h1, h2] at hdisj
      rw [hsplit, Finset.prod_insert hnot, mul_comm]
      exact hdisj.trans (mul_le_mul_of_nonneg_right (ih hk_le) (pMax_nonneg _ _ _))

/-- **Iterated Splitting Bound**: `pMax n s t ≤ ∏ i : Fin s, pMax n s (Pi.single i (t i))`. -/
theorem pMax_le_prod_single (n s : ℕ) (t : Fin s → ℕ) :
    pMax n s t ≤ ∏ i : Fin s, pMax n s (Pi.single i (t i)) := by
  have h := pMax_keepPrefix_le_prod (n := n) t s le_rfl
  rw [keepPrefix_self] at h
  rwa [show Finset.univ.filter (fun j : Fin s ↦ j.val < s) = Finset.univ by ext j; simp] at h

end ExtremalDensityAndSplitting

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness on `Fin 2 → Fin 3`:
- With `P = {0}`, `Q = {1}`, `ℱ = {y | y 0 = 0}` (`{0}`-complete and `(1, 0, 0)`-intersecting),
  and `𝒢 = {y | ∃ i, y i = 1}` (`{1}`-complete), we have `(ℱ ∩ 𝒢).Nonempty` and strict negative
  correlation `3 ^ 2 * #(ℱ ∩ 𝒢) < #ℱ * #𝒢` (`9 * 1 < 3 * 5`);
- Without `P`-completeness, `ℱnc = {(0, 0), (1, 1)}` violates the correlation bound
  (`3 ^ 2 * #(ℱnc ∩ ℱnc) > #ℱnc * #ℱnc`). -/
theorem exists_pComplete_correlation_witness :
    let P : Set (Fin 3) := {0}
    let Q : Set (Fin 3) := {1}
    let ℱ : Finset (Fin 2 → Fin 3) := Finset.univ.filter fun y ↦ y 0 = 0
    let 𝒢 : Finset (Fin 2 → Fin 3) := Finset.univ.filter fun y ↦ ∃ i : Fin 2, y i = 1
    let ℱnc : Finset (Fin 2 → Fin 3) := {![0, 0], ![1, 1]}
    Nontrivial (Fin 2 → Fin 3) ∧ P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
      IsPComplete P (ℱ : Set (Fin 2 → Fin 3)) ∧ IsPComplete Q (𝒢 : Set (Fin 2 → Fin 3)) ∧
      IsWordTIntersecting (Pi.single 0 1) (ℱ : Set (Fin 2 → Fin 3)) ∧ (ℱ ∩ 𝒢).Nonempty ∧
      3 ^ 2 * #(ℱ ∩ 𝒢) < #ℱ * #𝒢 ∧
      (#(ℱ ∩ 𝒢) : ℝ) / (3 : ℝ) ^ 2 < ((#ℱ : ℝ) / (3 : ℝ) ^ 2) * ((#𝒢 : ℝ) / (3 : ℝ) ^ 2) ∧
      ¬ IsPComplete P (ℱnc : Set (Fin 2 → Fin 3)) ∧ #ℱnc * #ℱnc < 3 ^ 2 * #(ℱnc ∩ ℱnc) := by
  dsimp only
  let P : Set (Fin 3) := {0}; let Q : Set (Fin 3) := {1}
  let ℱ : Finset (Fin 2 → Fin 3) := Finset.univ.filter fun y ↦ y 0 = 0
  let 𝒢 : Finset (Fin 2 → Fin 3) := Finset.univ.filter fun y ↦ ∃ i : Fin 2, y i = 1
  let ℱnc : Finset (Fin 2 → Fin 3) := {![0, 0], ![1, 1]}
  have hdisj : Disjoint P Q := by
    rw [Set.disjoint_left]; intro x hx hx1
    rw [Set.mem_singleton_iff] at hx hx1; exact absurd (hx.symm.trans hx1) (by decide)
  have hFP : IsPComplete P (ℱ : Set (Fin 2 → Fin 3)) := by
    rw [isPComplete_iff]; intro x y hxy hx; rw [mem_coe, mem_filter] at hx ⊢
    refine ⟨mem_univ y, ?_⟩
    have h0 := wordLtP_iff.mp hxy 0; rw [hx.2] at h0; exact (h0.resolve_right (by simp [P])).symm
  have hGQ : IsPComplete Q (𝒢 : Set (Fin 2 → Fin 3)) := by
    rw [isPComplete_iff]; intro x y hxy hx; rw [mem_coe, mem_filter] at hx ⊢
    obtain ⟨i, hi⟩ := hx.2; refine ⟨mem_univ y, i, ?_⟩
    have hi' := wordLtP_iff.mp hxy i; rw [hi] at hi'; exact (hi'.resolve_right (by simp [Q])).symm
  have hFt : IsWordTIntersecting (Pi.single 0 1) (ℱ : Set (Fin 2 → Fin 3)) := by
    rw [isWordTIntersecting_iff]; intro y hy z hz a
    fin_cases a
    · rw [mem_coe, mem_filter] at hy hz
      simpa using Finset.card_pos.mpr ⟨(0 : Fin 2),
        mem_inter.mpr ⟨mem_coordLetterSet.mpr hy.2, mem_coordLetterSet.mpr hz.2⟩⟩
    · simp
    · simp
  have hcards : #ℱ = 3 ∧ #𝒢 = 5 ∧ #(ℱ ∩ 𝒢) = 1 := by decide
  have hstrict_nat : 3 ^ 2 * #(ℱ ∩ 𝒢) < #ℱ * #𝒢 := by
    rw [hcards.1, hcards.2.1, hcards.2.2]; norm_num
  have hstrict_real :
      (#(ℱ ∩ 𝒢) : ℝ) / (3 : ℝ) ^ 2 < ((#ℱ : ℝ) / (3 : ℝ) ^ 2) * ((#𝒢 : ℝ) / (3 : ℝ) ^ 2) := by
    simp only [hcards.1, hcards.2.1, hcards.2.2]; norm_num
  have hnot_comp : ¬ IsPComplete P (ℱnc : Set (Fin 2 → Fin 3)) := by
    intro hcomp; rw [isPComplete_iff] at hcomp
    have hmem : (![1, 0] : Fin 2 → Fin 3) ∈ (ℱnc : Set (Fin 2 → Fin 3)) := by
      refine hcomp (x := ![1, 1]) (wordLtP_iff.mpr fun i ↦ ?_) (by simp [ℱnc])
      fin_cases i <;> exact Or.inr (by simp [P])
    revert hmem; decide
  exact ⟨inferInstance, ⟨0, rfl⟩, ⟨1, rfl⟩, hdisj, hFP, hGQ, hFt, ⟨![0, 1], by decide⟩,
    hstrict_nat, hstrict_real, hnot_comp, by decide⟩

end Witnesses

end Papers.arxiv_2408_08221
