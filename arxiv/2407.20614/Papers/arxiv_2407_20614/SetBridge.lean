module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "On cover-free
   families of finite vector spaces", arXiv:2407.20614, https://arxiv.org/abs/2407.20614, DOI:
   https://doi.org/10.1016/j.jcta.2025.106131. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UniformCoverFree
public import Papers.arxiv_2407_20614.UpperBound

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Set Cover-Free Bridge and Literal-Weight Counterexample

This module bridges the finite-set Erdős–Frankl–Füredi theorem (Theorem 1.1) and
set-theoretic intersection-union equivalence (`main.tex` line 120) of *On cover-free families of
finite vector spaces* (`arXiv:2407.20614`) to
`PaperLib.Combinatorics.SetFamily.UniformCoverFree`, and provides a machine-checked symbolic
counterexample to `\eqref{eq11}` (`main.tex` line 767) for the unaveraged literal weight function
(`main.tex` line 695).

## Main declarations

- `subset_union_iff_subset_inter_union_inter`: set-theoretic equivalence
  $F_0 \subseteq F_1 \cup F_2 \iff F_0 \subseteq (F_0 \cap F_1) \cup (F_0 \cap F_2)$ motivating the
  vector-space cover-free definition $F_0 \not\le (F_0 \sqcap F_1) \sqcup (F_0 \sqcap F_2)$.
- `isCoverFree_two_iff_forall_ne_not_subset_union`,
  `isCoverFree_two_iff_forall_ne_not_subset_inter_union_inter_of_subset_powersetCard`:
  equivalence between `Finset.IsCoverFree 2 ℱ` and pairwise-distinct triple non-covering on
  nonempty Sperner families and $k$-uniform subfamilies of `X.powersetCard k`.
- `erdos_frankl_furedi_even_real_of_forall_ne_not_subset_union`,
  `erdos_frankl_furedi_odd_real_of_forall_ne_not_subset_union`: Theorem 1.1(i)–(ii) stated over
  $\mathbb{R}$ directly from the pairwise-distinct triple condition.
- `rawCoverFreeWeight`, `rawCoverFreeWeight_def`,
  `rawCoverFreeWeight_of_notMem`, `rawCoverFreeWeight_empty`,
  `rawCoverFreeWeight_nonneg`,
  `sum_containingSubfamily_rawCoverFreeWeight_eq_of_gt_of_ne_of_exists`: literal
  unaveraged weight function from `main.tex` lines 668–699 and its third-branch fiber sum.
- `rawCoverFreeWeight_col_gt_one_counterexample_zmod_two`: symbolic $4$-uniform
  cover-free counterexample in $(\mathbb{Z}/2\mathbb{Z})^{12}$ ($q = 2, t = 2, n = 12$) refuting
  `\eqref{eq11}` (`main.tex` line 767) for `rawCoverFreeWeight` while confirming
  `\eqref{eq11}` for the multiplicity-averaged `coverFreeWeight`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 66–68` and `line 120`): pairwise-distinct triple cover-free condition on
    $\mathcal{F} \subseteq \binom{X}{k}$ and equivalence
    $F_0 \subseteq F_1 \cup F_2 \iff F_0 \subseteq (F_0 \cap F_1) \cup (F_0 \cap F_2)$
    (`subset_union_iff_subset_inter_union_inter`,
    `isCoverFree_two_iff_forall_ne_not_subset_union`,
    `isCoverFree_two_iff_forall_ne_not_subset_inter_union_inter_of_subset_powersetCard`).
  - Theorem 1.1 (`\label{sc}`, `lines 82–99`): part (i) ($k = 2t$) is
    `erdos_frankl_furedi_even_real_of_forall_ne_not_subset_union`; part (ii) ($k = 2t - 1$)
    is `erdos_frankl_furedi_odd_real_of_forall_ne_not_subset_union`.
  - Section 3.1 (`lines 668–699` and `\eqref{eq11}`, `line 767`): literal third-branch weight
    definition (`rawCoverFreeWeight`, `rawCoverFreeWeight_def`,
    `rawCoverFreeWeight_of_notMem`, `rawCoverFreeWeight_empty`,
    `rawCoverFreeWeight_nonneg`,
    `sum_containingSubfamily_rawCoverFreeWeight_eq_of_gt_of_ne_of_exists`) and
    refutation (`rawCoverFreeWeight_col_gt_one_counterexample_zmod_two`).

## Formalization Notes

1. **Symbolic refutation of `\eqref{eq11}` (`main.tex` line 767) under the literal weight formula on
   `main.tex` line 695**:
   In `main.tex` line 695, when $|\mathcal{F}_T| > (q^{n - t} - 1) / (q^t - 1)$ and $A \ne T$ lies
   in $\mathcal{A}(F', T)$ for some $F' \in \mathcal{F}_T$, the printed formula sets
   $\omega_{(F_0, T)}(A) = \bigl(q^{t(t - 1)} \binom{t + 1}{1}_q t_0\bigr)^{-1}$ for *every*
   $F_0 \in \mathcal{F}_T$ (`rawCoverFreeWeight`). Summing over $F_0 \in \mathcal{F}_T$
   multiplies this constant by $|\mathcal{F}_T|$ rather than by the incidence multiplicity
   $|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}| \le t_0$. Over $\mathbb{Z}/2\mathbb{Z}$
   with $t = 2$, $2t = 4$, and $n = 12$, lifting the $511$ lines of a $9$-dimensional subspace
   $W_0$ along a disjoint line $E_0$ and a disjoint $2$-plane $T_0$ yields a $4$-uniform cover-free
   family $\mathcal{F}$ with $|\mathcal{F}_{T_0}| = 511 > 341 = (2^{10} - 1)/(2^2 - 1)$ and
   nonempty $\bigcup_{F' \in \mathcal{F}_{T_0}} \mathcal{A}(F', T_0)$, giving column sum at least
   $511 / 84 > 1$ for `rawCoverFreeWeight`
   (`rawCoverFreeWeight_col_gt_one_counterexample_zmod_two`), whereas the repaired weight
   `coverFreeWeight` satisfies column sum $\le 1$.
-/

@[expose] public section

namespace Papers.arxiv_2407_20614

section SetPart
open Finset

/-! ### 1. Set-Theoretic Cover-Free Bridge and Theorem 1.1 -/

section SetCoverFreeBridge

variable {α : Type*} [DecidableEq α]

/-- Set-theoretic motivation for the $q$-analog of cover-freeness:
$F_0 \subseteq F_1 \cup F_2$ iff $F_0 \subseteq (F_0 \cap F_1) \cup (F_0 \cap F_2)$. -/
theorem subset_union_iff_subset_inter_union_inter (F₀ F₁ F₂ : Finset α) :
    F₀ ⊆ F₁ ∪ F₂ ↔ F₀ ⊆ (F₀ ∩ F₁) ∪ (F₀ ∩ F₂) := by
  rw [← inter_union_distrib_left]
  exact ⟨subset_inter Subset.rfl, fun h ↦ h.trans inter_subset_right⟩

/-- For any finite family `ℱ` of nonempty sets forming an antichain under `⊆`, `ℱ.IsCoverFree 2`
holds if and only if no three pairwise distinct members `F₀, F₁, F₂ ∈ ℱ` satisfy `F₀ ⊆ F₁ ∪ F₂`. -/
theorem isCoverFree_two_iff_forall_ne_not_subset_union {ℱ : Finset (Finset α)}
    (hne : ∀ F ∈ ℱ, F.Nonempty) (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α))) :
    ℱ.IsCoverFree 2 ↔
      ∀ F₀ ∈ ℱ, ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ F₀ ⊆ F₁ ∪ F₂ := by
  rw [isCoverFree_iff]
  refine ⟨fun ⟨_, hcov⟩ F₀ hF₀ F₁ hF₁ F₂ hF₂ h01 h02 _ hsub ↦ ?_,
    fun h3 ↦ ⟨hne, fun F₀ hF₀ ℬ hℬ hℬcard hsub ↦ ?_⟩⟩
  · have hℬsub : ({F₁, F₂} : Finset (Finset α)) ⊆ ℱ.erase F₀ := fun B hB ↦ by
      rcases mem_insert.mp hB with rfl | hB₂
      · exact mem_erase.mpr ⟨h01.symm, hF₁⟩
      · rw [mem_singleton.mp hB₂]; exact mem_erase.mpr ⟨h02.symm, hF₂⟩
    exact hcov F₀ hF₀ {F₁, F₂} hℬsub (card_insert_le F₁ {F₂}) (by simpa using hsub)
  · rcases (by omega : #ℬ = 0 ∨ #ℬ = 1 ∨ #ℬ = 2) with h0 | h1 | h2
    · rw [card_eq_zero.mp h0, biUnion_empty, subset_empty] at hsub
      exact (hne F₀ hF₀).ne_empty hsub
    · obtain ⟨F₁, rfl⟩ := card_eq_one.mp h1
      obtain ⟨h10, hF₁⟩ := mem_erase.mp (hℬ (mem_singleton_self F₁))
      exact hanti hF₀ hF₁ h10.symm (by simpa using hsub)
    · obtain ⟨F₁, F₂, h12, rfl⟩ := card_eq_two.mp h2
      obtain ⟨h10, hF₁⟩ := mem_erase.mp (hℬ (mem_insert_self F₁ {F₂}))
      obtain ⟨h20, hF₂⟩ := mem_erase.mp (hℬ (mem_insert_of_mem (mem_singleton_self F₂)))
      exact h3 F₀ hF₀ F₁ hF₁ F₂ hF₂ h10.symm h20.symm h12 (by simpa using hsub)

/-- Uniform-family equivalence between `ℱ.IsCoverFree 2` and the intersection-union non-covering
condition $F_0 \not\subseteq (F_0 \cap F_1) \cup (F_0 \cap F_2)$. -/
theorem isCoverFree_two_iff_forall_ne_not_subset_inter_union_inter_of_subset_powersetCard
    {X : Finset α} {k : ℕ} (hk : 1 ≤ k) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard k) :
    ℱ.IsCoverFree 2 ↔ ∀ F₀ ∈ ℱ, ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ,
      F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ F₀ ⊆ (F₀ ∩ F₁) ∪ (F₀ ∩ F₂) := by
  have hunif : ∀ F ∈ ℱ, #F = k := fun F hF ↦ (mem_powersetCard.mp (hsub hF)).2
  rw [isCoverFree_two_iff_of_uniform hk hunif]
  refine forall₂_congr fun F₀ _ ↦ forall₂_congr fun F₁ _ ↦ forall₂_congr fun F₂ _ ↦ ?_
  simp only [← subset_union_iff_subset_inter_union_inter]

/-- **Erdős–Frankl–Füredi Set Cover-Free Theorem, Even Uniformity**: for `1 ≤ t`, `2 * t + 1 < #X`,
and `ℱ ⊆ X.powersetCard (2 * t)` having no three pairwise distinct members with `F₀ ⊆ F₁ ∪ F₂`,
`(#ℱ : ℝ) ≤ (#X - 1).choose t / (2 * t - 1).choose t`, with equality iff `ℱ = 𝒮.image (insert x)`
for some `x ∈ X` and Steiner system `S(t, 2 * t - 1, #X - 1)` on `X.erase x`. -/
theorem erdos_frankl_furedi_even_real_of_forall_ne_not_subset_union {X : Finset α} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 < #X) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t))
    (hcf : ∀ F₀ ∈ ℱ, ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ F₀ ⊆ F₁ ∪ F₂) :
    ((#ℱ : ℝ) ≤ ((#X - 1).choose t : ℝ) / ((2 * t - 1).choose t : ℝ)) ∧
      ((#ℱ : ℝ) = ((#X - 1).choose t : ℝ) / ((2 * t - 1).choose t : ℝ) ↔
        ∃ x ∈ X, ∃ 𝒮 : Finset (Finset α),
          IsSteinerSystemOn t (2 * t - 1) (X.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x)) := by
  have hunif : ∀ F ∈ ℱ, #F = 2 * t := fun F hF ↦ (mem_powersetCard.mp (hsub hF)).2
  have hcf2 : ℱ.IsCoverFree 2 := (isCoverFree_two_iff_of_uniform (by omega) hunif).mpr hcf
  exact ⟨cast_card_le_choose_div_of_even_isCoverFree_two ℝ ht (Or.inl hn) rfl hsub hcf2,
    cast_card_eq_choose_div_iff_of_even_isCoverFree_two ℝ ht (Or.inl hn) rfl hsub hcf2⟩

/-- **Erdős–Frankl–Füredi Set Cover-Free Theorem, Odd Uniformity**: for `1 ≤ t`, `2 * t < #X`,
and `ℱ ⊆ X.powersetCard (2 * t - 1)` having no three pairwise distinct members with `F₀ ⊆ F₁ ∪ F₂`,
`(#ℱ : ℝ) ≤ (#X).choose t / (2 * t - 1).choose t`, with equality iff `ℱ` is a Steiner system
`S(t, 2 * t - 1, #X)` on `X`. -/
theorem erdos_frankl_furedi_odd_real_of_forall_ne_not_subset_union {X : Finset α} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t < #X) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t - 1))
    (hcf : ∀ F₀ ∈ ℱ, ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ F₀ ⊆ F₁ ∪ F₂) :
    ((#ℱ : ℝ) ≤ ((#X).choose t : ℝ) / ((2 * t - 1).choose t : ℝ)) ∧
      ((#ℱ : ℝ) = ((#X).choose t : ℝ) / ((2 * t - 1).choose t : ℝ) ↔
        IsSteinerSystemOn t (2 * t - 1) X ℱ) := by
  have hunif : ∀ F ∈ ℱ, #F = 2 * t - 1 := fun F hF ↦ (mem_powersetCard.mp (hsub hF)).2
  have hcf2 : ℱ.IsCoverFree 2 := (isCoverFree_two_iff_of_uniform (by omega) hunif).mpr hcf
  exact ⟨cast_card_le_choose_div_of_odd_isCoverFree_two ℝ ht (Or.inl hn) rfl hsub hcf2,
    cast_card_eq_choose_div_iff_of_odd_isCoverFree_two ℝ ht (Or.inl hn) rfl hsub hcf2⟩

end SetCoverFreeBridge

end SetPart

section SubspacePart
open Submodule

/-! ### 2. Literal Weight Function (`main.tex` Line 695) and Symbolic Counterexample -/

section RawCoverFreeWeight

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Unaveraged weight function whose third branch
($|\mathcal{F}_T| > (q^{n - t} - 1) / (q^t - 1)$, $A \ne T$) assigns constant weight
$\bigl(q^{t(t - 1)} \binom{t + 1}{1}_q t_0\bigr)^{-1}$ to every $F_0 \in \mathcal{F}_T$ whenever
$\exists F' \in \mathcal{F}_T,\ A \in \mathcal{A}(F', T)$, omitting the multiplicity ratio
$|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}| / |\mathcal{F}_T|$. -/
noncomputable def rawCoverFreeWeight (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ T A : Submodule F V) : ℝ :=
  have := Classical.propDecidable (∃ F' ∈ containingSubfamily ℱ T, A ∈ auxSubspaces ℱ t F' T)
  if F₀ ∈ containingSubfamily ℱ T then
    if (containingSubfamily ℱ T).card = 1 then
      if A = T then 1 else 0
    else if ((containingSubfamily ℱ T).card : ℝ) ≤
        ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) then
      if A = T then
        ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)
      else 0
    else
      if A = T then ((containingSubfamily ℱ T).card : ℝ)⁻¹
      else if ∃ F' ∈ containingSubfamily ℱ T, A ∈ auxSubspaces ℱ t F' T then
        ((Nat.card F : ℝ) ^ (t * (t - 1)) * (qBinom (Nat.card F) (t + 1) 1 : ℝ) *
          auxDegreeBound (Nat.card F) (Module.finrank F V) t)⁻¹
      else 0
  else 0

/-- Definitional unfolding of `rawCoverFreeWeight`. -/
theorem rawCoverFreeWeight_def (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ T A : Submodule F V) :
    rawCoverFreeWeight ℱ t F₀ T A =
      (have := Classical.propDecidable (∃ F' ∈ containingSubfamily ℱ T, A ∈ auxSubspaces ℱ t F' T)
       if F₀ ∈ containingSubfamily ℱ T then
         if (containingSubfamily ℱ T).card = 1 then if A = T then 1 else 0
         else if ((containingSubfamily ℱ T).card : ℝ) ≤
             ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) then
           if A = T then
             ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)
           else 0
         else if A = T then ((containingSubfamily ℱ T).card : ℝ)⁻¹
         else if ∃ F' ∈ containingSubfamily ℱ T, A ∈ auxSubspaces ℱ t F' T then
           ((Nat.card F : ℝ) ^ (t * (t - 1)) * (qBinom (Nat.card F) (t + 1) 1 : ℝ) *
             auxDegreeBound (Nat.card F) (Module.finrank F V) t)⁻¹
         else 0
       else 0) := rfl

/-- Outside $F_0 \in \mathcal{F}_T$, `rawCoverFreeWeight ℱ t F₀ T A` vanishes. -/
@[simp, grind =]
theorem rawCoverFreeWeight_of_notMem {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T A : Submodule F V} (hF₀ : F₀ ∉ containingSubfamily ℱ T) :
    rawCoverFreeWeight ℱ t F₀ T A = 0 := by simp [rawCoverFreeWeight_def, hF₀]

/-- On the empty family, `rawCoverFreeWeight` is identically zero. -/
@[grind =]
theorem rawCoverFreeWeight_empty (t : ℕ) (F₀ T A : Submodule F V) :
    rawCoverFreeWeight (∅ : Finset (Submodule F V)) t F₀ T A = 0 := by simp

/-- `rawCoverFreeWeight` is nonnegative for all arguments. -/
theorem rawCoverFreeWeight_nonneg (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ T A : Submodule F V) : 0 ≤ rawCoverFreeWeight ℱ t F₀ T A := by
  rw [rawCoverFreeWeight_def]
  have hFintype : Fintype F := Fintype.ofFinite F
  have hq1 : (1 : ℝ) ≤ (Nat.card F : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Nat.le_of_lt Fintype.one_lt_card
  have hq0 : (0 : ℝ) ≤ (Nat.card F : ℝ) := zero_le_one.trans hq1
  have ht0 : 0 ≤ auxDegreeBound (Nat.card F) (Module.finrank F V) t := by
    rw [auxDegreeBound_def, le_min_iff]
    exact ⟨qBinom_nonneg hq0 _ _, mul_nonneg (zpow_nonneg hq0 _) (qBinom_nonneg hq0 _ _)⟩
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hq1)) (sub_nonneg.mpr (one_le_pow₀ hq1))
  · norm_num
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact inv_nonneg.mpr
      (mul_nonneg (mul_nonneg (pow_nonneg hq0 _) (qBinom_nonneg hq0 _ _)) ht0)
  · norm_num
  · norm_num

/-- In the third branch ($|\mathcal{F}_T| > (q^{n - t} - 1) / (q^t - 1)$) at $A \ne T$ with
$\exists F' \in \mathcal{F}_T,\ A \in \mathcal{A}(F', T)$, summing `rawCoverFreeWeight` over
$F_0 \in \mathcal{F}_T$ scales by the full fiber size $|\mathcal{F}_T|$. -/
theorem sum_containingSubfamily_rawCoverFreeWeight_eq_of_gt_of_ne_of_exists
    {ℱ : Finset (Submodule F V)} {t : ℕ} {T A : Submodule F V}
    (hd1 : (containingSubfamily ℱ T).card ≠ 1)
    (hgt : ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) <
      ((containingSubfamily ℱ T).card : ℝ))
    (hAT : A ≠ T) (hex : ∃ F' ∈ containingSubfamily ℱ T, A ∈ auxSubspaces ℱ t F' T) :
    ∑ F₀ ∈ containingSubfamily ℱ T, rawCoverFreeWeight ℱ t F₀ T A =
      ((containingSubfamily ℱ T).card : ℝ) /
        ((Nat.card F : ℝ) ^ (t * (t - 1)) * (qBinom (Nat.card F) (t + 1) 1 : ℝ) *
          auxDegreeBound (Nat.card F) (Module.finrank F V) t) := by
  have hnot_le : ¬ ((containingSubfamily ℱ T).card : ℝ) ≤
      ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) :=
    not_le.mpr hgt
  have hterm : ∀ F₀ ∈ containingSubfamily ℱ T, rawCoverFreeWeight ℱ t F₀ T A =
      ((Nat.card F : ℝ) ^ (t * (t - 1)) * (qBinom (Nat.card F) (t + 1) 1 : ℝ) *
        auxDegreeBound (Nat.card F) (Module.finrank F V) t)⁻¹ := fun F₀ hF₀ ↦ by
    rw [rawCoverFreeWeight_def]
    simp only [hF₀, hd1, hnot_le, hAT, hex, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end RawCoverFreeWeight

section CounterexampleZModTwo

private def embedT : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 12 → ZMod 2) where
  toFun u i := if h : i.val < 2 then u ⟨i.val, h⟩ else 0
  map_add' u v := by ext i; dsimp; split_ifs <;> simp
  map_smul' c u := by ext i; dsimp; split_ifs <;> simp

private def embedE : ZMod 2 →ₗ[ZMod 2] (Fin 12 → ZMod 2) where
  toFun c i := if i.val = 2 then c else 0
  map_add' a b := by ext i; dsimp; split_ifs <;> simp
  map_smul' c a := by ext i; dsimp; split_ifs <;> simp

private def embedW : (Fin 9 → ZMod 2) →ₗ[ZMod 2] (Fin 12 → ZMod 2) where
  toFun w i := if h : 3 ≤ i.val then w ⟨i.val - 3, by omega⟩ else 0
  map_add' u v := by ext i; dsimp; split_ifs <;> simp
  map_smul' c u := by ext i; dsimp; split_ifs <;> simp

private lemma injective_embedT : Function.Injective embedT := fun u v huv ↦ by
  ext ⟨j, hj⟩
  have h := congrFun huv ⟨j, by omega⟩
  dsimp [embedT] at h
  simp only [hj, ↓reduceDIte] at h
  exact h

private lemma injective_embedE : Function.Injective embedE := fun a b hab ↦ by
  have h := congrFun hab ⟨2, by decide⟩
  simpa [embedE] using h

private lemma injective_embedW : Function.Injective embedW := fun u v huv ↦ by
  ext ⟨j, hj⟩
  have h := congrFun huv ⟨j + 3, by omega⟩
  dsimp [embedW] at h
  exact h

/-- **Symbolic counterexample to the column-sum bound for `rawCoverFreeWeight`**:
over $\mathbb{Z}/2\mathbb{Z}$ in dimension $n = 12$ at rank $2t = 4$ ($t = 2$), there exist a
$4$-uniform cover-free subspace family $\mathcal{F}$ and a $2$-dimensional subspace $A$ such that
the unaveraged weight function `rawCoverFreeWeight` violates the column bound
$\sum_T \sum_{F_0 \in \mathcal{F}_T} \omega_{(F_0, T)}(A) \le 1$, whereas the multiplicity-averaged
weight `coverFreeWeight` satisfies it. -/
theorem rawCoverFreeWeight_col_gt_one_counterexample_zmod_two :
    ∃ (ℱ : Finset (Submodule (ZMod 2) (Fin 12 → ZMod 2)))
      (A : Submodule (ZMod 2) (Fin 12 → ZMod 2)),
      ℱ ⊆ grassmannian (ZMod 2) (Fin 12 → ZMod 2) 4 ∧
      IsSubspaceCoverFree ℱ ∧
      A ∈ grassmannian (ZMod 2) (Fin 12 → ZMod 2) 2 ∧
      1 < ∑ T ∈ grassmannian (ZMod 2) (Fin 12 → ZMod 2) 2,
        ∑ F₀ ∈ containingSubfamily ℱ T, rawCoverFreeWeight ℱ 2 F₀ T A ∧
      ∑ T ∈ grassmannian (ZMod 2) (Fin 12 → ZMod 2) 2,
        ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ 2 F₀ T A ≤ 1 := by
  classical
  let T₀ : Submodule (ZMod 2) (Fin 12 → ZMod 2) := LinearMap.range embedT
  let E₀ : Submodule (ZMod 2) (Fin 12 → ZMod 2) := LinearMap.range embedE
  let W₀ : Submodule (ZMod 2) (Fin 12 → ZMod 2) := LinearMap.range embedW
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hn : Module.finrank (ZMod 2) (Fin 12 → ZMod 2) = 12 := Module.finrank_fin_fun (ZMod 2)
  have hT₀_dim : Module.finrank (ZMod 2) T₀ = 2 := by
    rw [LinearMap.finrank_range_of_inj injective_embedT, Module.finrank_fin_fun]
  have hE₀_dim : Module.finrank (ZMod 2) E₀ = 1 := by
    rw [LinearMap.finrank_range_of_inj injective_embedE, Module.finrank_self]
  have hW₀_dim : Module.finrank (ZMod 2) W₀ = 9 := by
    rw [LinearMap.finrank_range_of_inj injective_embedW, Module.finrank_fin_fun]
  have hT₀_zero : ∀ v ∈ T₀, ∀ i : Fin 12, 2 ≤ i.val → v i = 0 := by
    rintro _ ⟨u, rfl⟩ i hi
    have hnot : ¬ i.val < 2 := by omega
    dsimp [embedT]; simp only [hnot, ↓reduceDIte]
  have hE₀_zero : ∀ v ∈ E₀, ∀ i : Fin 12, i.val ≠ 2 → v i = 0 := by
    rintro _ ⟨c, rfl⟩ i hi; dsimp [embedE]; simp only [hi, ↓reduceIte]
  have hW₀_zero : ∀ v ∈ W₀, ∀ i : Fin 12, i.val < 3 → v i = 0 := by
    rintro _ ⟨w, rfl⟩ i hi
    have hnot : ¬ 3 ≤ i.val := by omega
    dsimp [embedW]; simp only [hnot, ↓reduceDIte]
  have hEW_disj : Disjoint E₀ W₀ := by
    rw [disjoint_iff, eq_bot_iff]
    rintro v ⟨hvE, hvW⟩; rw [mem_bot]; ext i; simp only [Pi.zero_apply]
    by_cases hi : i.val = 2
    · exact hW₀_zero v hvW i (by omega)
    · exact hE₀_zero v hvE i hi
  have hTEW_disj : Disjoint T₀ (E₀ ⊔ W₀) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro v ⟨hvT, hvEW⟩; rw [mem_bot]
    rcases mem_sup.mp hvEW with ⟨e, he, w, hw, hew⟩
    ext i; simp only [Pi.zero_apply]
    by_cases hi : i.val < 2
    · rw [← hew, Pi.add_apply, hE₀_zero e he i (by omega), hW₀_zero w hw i (by omega), add_zero]
    · exact hT₀_zero v hvT i (by omega)
  let 𝒮₀ : Finset (Submodule (ZMod 2) (Fin 12 → ZMod 2)) := grassmannianLe W₀ 1
  have h𝒮₀ : IsQSteinerSystemOn 1 (2 * 1 - 1) W₀ 𝒮₀ :=
    isQSteinerSystemOn_grassmannianLe_self le_rfl (by omega)
  obtain ⟨h𝒢_unif, h𝒢_cf, h𝒢_card⟩ := h𝒮₀.isSubspaceCoverFree_image_sup hEW_disj hE₀_dim
  let 𝒢 : Finset (Submodule (ZMod 2) (Fin 12 → ZMod 2)) := 𝒮₀.image (fun L ↦ E₀ ⊔ L)
  have h𝒢_card_511 : 𝒢.card = 511 := by
    change (𝒮₀.image (fun L ↦ E₀ ⊔ L)).card = 511
    rw [h𝒢_card, hq, hW₀_dim]; decide
  have h𝒢_le : ∀ G ∈ 𝒢, G ≤ E₀ ⊔ W₀ := by
    intro G hG; rcases Finset.mem_image.mp hG with ⟨L, hL, rfl⟩
    exact sup_le_sup_left (mem_grassmannianLe_iff.mp hL).1 E₀
  let ℱ : Finset (Submodule (ZMod 2) (Fin 12 → ZMod 2)) := 𝒢.image (fun G ↦ T₀ ⊔ G)
  have hℱ_cf : IsSubspaceCoverFree ℱ :=
    (isSubspaceCoverFree_image_sup_iff_of_disjoint hTEW_disj h𝒢_le).mpr h𝒢_cf
  have hℱ_card : ℱ.card = 511 := by
    rw [card_image_sup_of_disjoint hTEW_disj h𝒢_le, h𝒢_card_511]
  have hℱ_unif : ℱ ⊆ grassmannian (ZMod 2) (Fin 12 → ZMod 2) 4 := by
    intro F₀ hF₀; rcases Finset.mem_image.mp hF₀ with ⟨G, hG, rfl⟩
    have hTG_disj : Disjoint T₀ G := hTEW_disj.mono_right (h𝒢_le G hG)
    have hG_dim : Module.finrank (ZMod 2) G = 2 := mem_grassmannian_iff.mp (h𝒢_unif hG)
    have hm := finrank_sup_add_finrank_inf_eq T₀ G
    rw [hTG_disj.eq_bot, finrank_bot, add_zero, hT₀_dim, hG_dim] at hm
    exact mem_grassmannian_iff.mpr hm
  have hT₀_grass : T₀ ∈ grassmannian (ZMod 2) (Fin 12 → ZMod 2) 2 :=
    mem_grassmannian_iff.mpr hT₀_dim
  have hcont_eq : containingSubfamily ℱ T₀ = ℱ := by
    ext F₀; simp only [mem_containingSubfamily_iff, and_iff_left_iff_imp]
    intro hF₀; rcases Finset.mem_image.mp hF₀ with ⟨G, -, rfl⟩; exact le_sup_left
  have hcont_card : (containingSubfamily ℱ T₀).card = 511 := by rw [hcont_eq, hℱ_card]
  have hsum_aux := le_sum_card_auxSubspaces (ℱ := ℱ) (t := 2) le_rfl (by omega) hℱ_unif hT₀_grass
  have hqb8 : qBinom 2 8 1 = 255 := by decide
  have hqb2 : qBinom 2 2 1 = 3 := by decide
  have hqb10 : qBinom 2 10 1 = 1023 := by decide
  have hqb3 : qBinom 2 3 1 = 7 := by decide
  have hsum_pos : 0 < ∑ F₀ ∈ containingSubfamily ℱ T₀, ((auxSubspaces ℱ 2 F₀ T₀).card : ℝ) := by
    rw [hq, hn, hcont_card, ← qBinom_natCast, ← qBinom_natCast, ← qBinom_natCast] at hsum_aux
    change (2 : ℝ) ^ (2 ^ 2 + 1) * ((qBinom 2 8 1 : ℕ) : ℝ) *
        (((qBinom 2 2 1 : ℕ) : ℝ) * (511 : ℝ) - ((qBinom 2 10 1 : ℕ) : ℝ)) ≤ _ at hsum_aux
    rw [hqb8, hqb2, hqb10] at hsum_aux
    norm_num at hsum_aux
    linarith
  have hex_aux : ∃ F₁ ∈ containingSubfamily ℱ T₀, (auxSubspaces ℱ 2 F₁ T₀).Nonempty := by
    by_contra! hemp
    have hz : ∑ F₀ ∈ containingSubfamily ℱ T₀, ((auxSubspaces ℱ 2 F₀ T₀).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun F₀ hF₀ ↦ by simp [hemp F₀ hF₀]
    linarith
  obtain ⟨F₁, hF₁_mem, A, hA_aux⟩ := hex_aux
  have hA_grass : A ∈ grassmannian (ZMod 2) (Fin 12 → ZMod 2) 2 :=
    auxSubspaces_subset_grassmannian ℱ 2 F₁ T₀ hA_aux
  have hAT₀_ne : A ≠ T₀ := ne_of_mem_auxSubspaces (by decide : 1 ≤ 2) hA_aux
  refine ⟨ℱ, A, hℱ_unif, hℱ_cf, hA_grass, ?_,
    sum_coverFreeWeight_col_le_one (by decide : 1 ≤ 2) hℱ_unif hℱ_cf hA_grass⟩
  have hd_gt : ((Nat.card (ZMod 2) : ℝ) ^ (Module.finrank (ZMod 2) (Fin 12 → ZMod 2) - 2) - 1) /
      ((Nat.card (ZMod 2) : ℝ) ^ 2 - 1) < ((containingSubfamily ℱ T₀).card : ℝ) := by
    rw [hq, hn, hcont_card]; norm_num
  have hT₀_sum := sum_containingSubfamily_rawCoverFreeWeight_eq_of_gt_of_ne_of_exists
    (by omega : (containingSubfamily ℱ T₀).card ≠ 1) hd_gt hAT₀_ne ⟨F₁, hF₁_mem, hA_aux⟩
  have ht0_val :
      auxDegreeBound (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 12 → ZMod 2)) 2 = 3 := by
    rw [hq, hn, auxDegreeBound_eq_of_ge (by decide) (by decide), ← qBinom_natCast, hqb2]
    norm_num
  rw [ht0_val, hq, hcont_card, ← qBinom_natCast, hqb3] at hT₀_sum
  have hT₀_gt1 : 1 < ∑ F₀ ∈ containingSubfamily ℱ T₀, rawCoverFreeWeight ℱ 2 F₀ T₀ A := by
    rw [hT₀_sum]; norm_num
  exact hT₀_gt1.trans_le <| Finset.single_le_sum
    (fun T _ ↦ Finset.sum_nonneg fun F₀ _ ↦ rawCoverFreeWeight_nonneg ℱ 2 F₀ T A) hT₀_grass

end CounterexampleZModTwo

end SubspacePart

end Papers.arxiv_2407_20614
