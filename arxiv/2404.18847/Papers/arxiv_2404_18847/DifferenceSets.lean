module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v4), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.GreedySidon
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.Additive.SidonDiscrepancy.Singer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Positivity

/-!
# Modular Difference Sets, Mian–Chowla Sequence, and Paley Skew-Hadamard Matrices

This module formalizes the combinatorial and number-theoretic constructions underlying cyclic
quantum $2$-designs in Gonzalez Avella, Czartowski, Goyeneche, and Życzkowski
(`arXiv:2404.18847v4`), bridging to the canonical `PaperLib` carriers `Nat.mianChowlaSeq`,
`Set.IsAddSidon`, `Finset.IsDifferenceSet`, and `Finset.IsPlanarDiffSet`:

In `Papers.arxiv_2404_18847`:
1. **Modular $(\nu, K, \lambda)$-difference sets, Golomb bound, and canonical bridges**:
   `diffMultiset`, `IsDifferenceSet`, `IsLambdaOneDifferenceSet`, their bridges to
   `Set.IsAddSidon`, `Finset.IsDifferenceSet`, `Finset.IsPlanarDiffSet`, the Golomb bound
   `K * (K - 1) + 1 ≤ ν` (`card_mul_pred_add_one_le_of_isDifferenceSet_one`), the $(7, 3, 1)$
   benchmark `{1, 2, 4} ⊂ ZMod 7` (`isDifferenceSet_seven_three_one` via
   `Finset.isDifferenceSet_paleySevenDiffSet`), and Singer planar witnesses
   (`exists_singerDifferenceSet` via `ZMod.exists_singerPlanarDiffSet`).
2. **Explicit dyadic $(2^d, d, 1)$-difference sets**:
   `twoPowDiffSet` and `isLambdaOneDifferenceSet_twoPowDiffSet` showing that
   `{2^i}_{i=0}^{d-1} ⊂ ZMod (2^d)` has `λ = 1` for every `d : ℕ`.
3. **Mian–Chowla greedy sequence**:
   Upper bounds on `Nat.mianChowlaSeq` (`mianChowlaSeq_le_two_pow`, the combinatorial cubic bound
   `mianChowlaSeq_le_choose_three`, and `mianChowlaSeq_cast_le_cubic`) together with the induced
   `(ν, d, 1)`-difference set for `ν ≥ 2 * Nat.mianChowlaSeq (d - 1) + 1`
   (`isLambdaOneDifferenceSet_mianChowlaSeq`).
4. **Infinitely many primes $p \equiv 3 \pmod 4$ and Paley skew-Hadamard matrices**:
   Euclid's infinitude theorem for primes congruent to $3 \pmod 4$
   (`exists_gt_prime_mod_four_eq_three`), the Paley Type I matrix `paleyMatrix` of order $p + 1$,
   its $\pm 1$-entry, skew-symmetry ($H + H^T = 2I$), and orthogonality ($H H^T = (p + 1)I$)
   properties, and its transfer to `Fin (p + 1)` (`optionZModEquivFin`, `paleyMatrixFin`).

## Main declarations

- `diffMultiset`, `IsDifferenceSet`, `IsLambdaOneDifferenceSet`,
  `isDifferenceSet_one_iff_isAddSidon`, `isLambdaOneDifferenceSet_iff_inj_and_isAddSidon`,
  `isDifferenceSet_one_iff_isLambdaOneDifferenceSet`, `isDifferenceSet_of_finsetIsDifferenceSet`,
  `card_mul_pred_add_one_le_of_isDifferenceSet_one`,
  `isDifferenceSet_one_sat_iff_diffMultiset_eq`, `finsetIsPlanarDiffSet_iff_isDifferenceSet`,
  `isDifferenceSet_seven_three_one`, `exists_singerDifferenceSet`.
- `twoPowDiffSet`, `isLambdaOneDifferenceSet_twoPowDiffSet`.
- `mianChowlaSeq_le_two_pow`, `mianChowlaSeq_le_choose_three`, `mianChowlaSeq_cast_le_cubic`,
  `isLambdaOneDifferenceSet_mianChowlaSeq`.
- `exists_gt_prime_mod_four_eq_three`, `paleyMatrix`, `paleyMatrix_entry_sq`,
  `abs_paleyMatrix_entry`, `paleyMatrix_add_transpose`, `paleyMatrix_mul_transpose`,
  `optionZModEquivFin`, `paleyMatrixFin`.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2404.18847v4`):
- `def:diff_set`, Golomb bound, Singer sets, and Table 1: `diffMultiset`, `IsDifferenceSet`,
  `card_mul_pred_add_one_le_of_isDifferenceSet_one`, `exists_singerDifferenceSet`,
  `isDifferenceSet_seven_three_one`.
- `eq:mian_chowla` and Section `res1`: `mianChowlaSeq_le_two_pow`, `mianChowlaSeq_le_choose_three`,
  `mianChowlaSeq_cast_le_cubic`, `isLambdaOneDifferenceSet_mianChowlaSeq`.
- Appendix `app:cd_anyD_proof`: `IsLambdaOneDifferenceSet`,
  `isDifferenceSet_one_iff_isLambdaOneDifferenceSet`, `twoPowDiffSet`,
  `isLambdaOneDifferenceSet_twoPowDiffSet`.
- Lemma `lem:rob_had` and Theorem `thm:inf_dim`: `exists_gt_prime_mod_four_eq_three`,
  `paleyMatrix`, `paleyMatrix_entry_sq`, `abs_paleyMatrix_entry`, `paleyMatrix_add_transpose`,
  `paleyMatrix_mul_transpose`, `optionZModEquivFin`, `paleyMatrixFin`.

## Formalization Notes

None.
-/

public section

namespace Finset
export PaperLib.Finset (IsPlanarDiffSet)
end Finset

namespace Papers.arxiv_2404_18847

/-! ### Section 1: Modular Difference Sets, Golomb Bound, and Canonical Bridges -/

/-- The support of the multiset of nonzero differences
$\{x - x' \bmod \nu \mid x, x' \in D, x \ne x'\}$ of a subset $D \subseteq \mathbb{Z}_\nu$. -/
def diffMultiset (ν : ℕ) (D : Finset (ZMod ν)) : Finset (ZMod ν) :=
  (D.offDiag).image (fun p ↦ p.1 - p.2)

theorem diffMultiset_def (ν : ℕ) (D : Finset (ZMod ν)) :
    diffMultiset ν D = (D.offDiag).image (fun p ↦ p.1 - p.2) := by
  rfl

theorem mem_diffMultiset_iff {ν : ℕ} {D : Finset (ZMod ν)} {g : ZMod ν} :
    g ∈ diffMultiset ν D ↔ ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ x - y = g := by
  simp only [diffMultiset, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  grind

/-- A $K$-element subset $D \subseteq \mathbb{Z}_\nu$ is a $(\nu, K, \lambda)$-difference set if
every nonzero difference $g \in \mathcal{D}_D$ has multiplicity $\lambda$ among ordered pairs
$(x, x') \in D \times D$ with $x \ne x'$. -/
def IsDifferenceSet (ν K lam : ℕ) (D : Finset (ZMod ν)) : Prop :=
  D.card = K ∧
    ∀ g ∈ diffMultiset ν D, ((D.offDiag).filter (fun p ↦ p.1 - p.2 = g)).card = lam

theorem isDifferenceSet_def (ν K lam : ℕ) (D : Finset (ZMod ν)) :
    IsDifferenceSet ν K lam D ↔
      D.card = K ∧
        ∀ g ∈ diffMultiset ν D, ((D.offDiag).filter (fun p ↦ p.1 - p.2 = g)).card = lam := by
  rfl

@[simp, grind =]
theorem isDifferenceSet_iff (ν K lam : ℕ) (D : Finset (ZMod ν)) :
    IsDifferenceSet ν K lam D ↔
      D.card = K ∧
        ∀ g ∈ diffMultiset ν D, ((D.offDiag).filter (fun p ↦ p.1 - p.2 = g)).card = lam := by
  rfl

/-- An indexed family $N : \mathrm{Fin}\,d \to \mathbb{Z}_\nu$ forms a $\lambda = 1$ modular
difference set (modular Sidon tuple) when $N$ is injective and $N_\alpha + N_\beta =
N_{\alpha'} + N_{\beta'}$ holds only for trivial permutations of indices. -/
def IsLambdaOneDifferenceSet (ν d : ℕ) (N : Fin d → ZMod ν) : Prop :=
  Function.Injective N ∧
    ∀ α β α' β' : Fin d, N α + N β = N α' + N β' → (α = α' ∧ β = β') ∨ (α = β' ∧ β = α')

theorem isLambdaOneDifferenceSet_def (ν d : ℕ) (N : Fin d → ZMod ν) :
    IsLambdaOneDifferenceSet ν d N ↔
      Function.Injective N ∧
        ∀ α β α' β' : Fin d, N α + N β = N α' + N β' →
          (α = α' ∧ β = β') ∨ (α = β' ∧ β = α') := by
  rfl

@[simp, grind =]
theorem isLambdaOneDifferenceSet_iff (ν d : ℕ) (N : Fin d → ZMod ν) :
    IsLambdaOneDifferenceSet ν d N ↔
      Function.Injective N ∧
        ∀ α β α' β' : Fin d, N α + N β = N α' + N β' →
          (α = α' ∧ β = β') ∨ (α = β' ∧ β = α') := by
  rfl

/-- A subset $D \subseteq \mathbb{Z}_\nu$ is a $(\nu, |D|, 1)$-difference set if and only if
$D$ is an additive Sidon set (`Set.IsAddSidon`). -/
theorem isDifferenceSet_one_iff_isAddSidon {ν : ℕ} (D : Finset (ZMod ν)) :
    IsDifferenceSet ν D.card 1 D ↔ Set.IsAddSidon (D : Set (ZMod ν)) := by
  rw [isDifferenceSet_iff, Set.isAddSidon_iff, and_iff_right rfl]
  constructor
  · intro hdiff a ha b hb c hc d hd hadd
    by_cases hac : a = c
    · left
      refine ⟨hac, ?_⟩
      subst hac
      exact add_left_cancel hadd
    · right
      have hdb : d ≠ b := by
        intro heq
        apply hac
        subst heq
        exact add_right_cancel hadd
      have hsub : a - c = d - b := by
        rw [sub_eq_sub_iff_add_eq_add, hadd, add_comm]
      have hg : a - c ∈ diffMultiset ν D :=
        mem_diffMultiset_iff.mpr ⟨a, ha, c, hc, hac, rfl⟩
      have h1 := hdiff (a - c) hg
      have hp1 : (a, c) ∈ (D.offDiag).filter (fun p ↦ p.1 - p.2 = a - c) := by
        simp [Finset.mem_coe.mp ha, Finset.mem_coe.mp hc, hac]
      have hp2 : (d, b) ∈ (D.offDiag).filter (fun p ↦ p.1 - p.2 = a - c) := by
        simp [Finset.mem_coe.mp hd, Finset.mem_coe.mp hb, hdb, hsub]
      have heq := Finset.card_le_one.mp h1.le _ hp1 _ hp2
      exact ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2.symm⟩
  · intro hsidon g hg
    rcases mem_diffMultiset_iff.mp hg with ⟨x₀, hx₀, y₀, hy₀, hxy₀, rfl⟩
    refine Finset.card_eq_one.mpr ⟨(x₀, y₀), ?_⟩
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy, hxy⟩, hsub⟩
      have hadd : x + y₀ = x₀ + y := by
        rw [← sub_eq_sub_iff_add_eq_add, hsub]
      rcases hsidon hx hy₀ hx₀ hy hadd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.symm⟩
      · exact False.elim (hxy₀ h2.symm)
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hx₀, hy₀, hxy₀⟩, rfl⟩

/-- `IsLambdaOneDifferenceSet ν d N` holds if and only if $N$ is injective and its range is an
additive Sidon set (`Set.IsAddSidon`). -/
theorem isLambdaOneDifferenceSet_iff_inj_and_isAddSidon {ν d : ℕ} (N : Fin d → ZMod ν) :
    IsLambdaOneDifferenceSet ν d N ↔ Function.Injective N ∧ Set.IsAddSidon (Set.range N) := by
  rw [isLambdaOneDifferenceSet_iff, Set.isAddSidon_iff]
  refine and_congr_right fun hN ↦
    ⟨fun h a ha b hb c hc d' hd' hadd ↦ ?_, fun h α β α' β' hadd ↦ ?_⟩
  · rcases ha with ⟨α, rfl⟩
    rcases hb with ⟨β, rfl⟩
    rcases hc with ⟨α', rfl⟩
    rcases hd' with ⟨β', rfl⟩
    rcases h α β α' β' hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rcases h ⟨α, rfl⟩ ⟨β, rfl⟩ ⟨α', rfl⟩ ⟨β', rfl⟩ hadd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hN h1, hN h2⟩
    · exact Or.inr ⟨hN h1, hN h2⟩

private lemma offDiag_image_eq {ν d : ℕ} {N : Fin d → ZMod ν} (hN : Function.Injective N) :
    (Finset.univ.image N).offDiag =
      (Finset.univ : Finset (Fin d)).offDiag.image (fun p ↦ (N p.1, N p.2)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨α, rfl⟩, ⟨β, rfl⟩, hne⟩
    exact ⟨⟨α, β⟩, fun h ↦ hne (congrArg N h), rfl, rfl⟩
  · rintro ⟨⟨α, β⟩, hne, rfl, rfl⟩
    exact ⟨⟨α, rfl⟩, ⟨β, rfl⟩, fun h ↦ hne (hN h)⟩

private lemma filter_offDiag_image_card {ν d : ℕ} {N : Fin d → ZMod ν}
    (hN : Function.Injective N) (g : ZMod ν) :
    (((Finset.univ.image N).offDiag).filter (fun p ↦ p.1 - p.2 = g)).card =
      (((Finset.univ : Finset (Fin d)).offDiag).filter (fun p ↦ N p.1 - N p.2 = g)).card := by
  rw [offDiag_image_eq hN, Finset.filter_image]
  apply Finset.card_image_of_injective
  intro p q h
  exact Prod.ext (hN (Prod.mk.inj h).1) (hN (Prod.mk.inj h).2)

/-- For an injective family $N : \mathrm{Fin}\,d \to \mathbb{Z}_\nu$ with image $D$, $D$ is a
$(\nu, d, 1)$-difference set if and only if $N$ satisfies the $\lambda = 1$ Sidon condition. -/
theorem isDifferenceSet_one_iff_isLambdaOneDifferenceSet {ν d : ℕ}
    {N : Fin d → ZMod ν} (hN : Function.Injective N)
    {D : Finset (ZMod ν)} (hD : D = Finset.univ.image N) :
    IsDifferenceSet ν d 1 D ↔ IsLambdaOneDifferenceSet ν d N := by
  subst hD
  have hcard : (Finset.univ.image N).card = d := by
    rw [Finset.card_image_of_injective _ hN, Finset.card_fin]
  have hset : (Finset.univ.image N : Set (ZMod ν)) = Set.range N := by
    ext x
    simp
  calc IsDifferenceSet ν d 1 (Finset.univ.image N)
      ↔ IsDifferenceSet ν (Finset.univ.image N).card 1 (Finset.univ.image N) := by
          simp only [isDifferenceSet_iff, hcard]
    _ ↔ Set.IsAddSidon (Set.range N) := by
          rw [isDifferenceSet_one_iff_isAddSidon, hset]
    _ ↔ IsLambdaOneDifferenceSet ν d N := by
          rw [isLambdaOneDifferenceSet_iff_inj_and_isAddSidon, and_iff_right hN]

/-- Every canonical group difference set `Finset.IsDifferenceSet ν K lam D` in `ZMod ν` satisfies
`IsDifferenceSet ν K lam D`. -/
theorem isDifferenceSet_of_finsetIsDifferenceSet {ν K lam : ℕ} [NeZero ν]
    {D : Finset (ZMod ν)} (hD : D.IsDifferenceSet ν K lam) :
    IsDifferenceSet ν K lam D := by
  rw [isDifferenceSet_iff]
  refine ⟨hD.card, fun g hg ↦ ?_⟩
  rcases mem_diffMultiset_iff.mp hg with ⟨x, _, y, _, hxy, rfl⟩
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hfilter : (D.offDiag).filter (fun p ↦ p.1 - p.2 = x - y) =
      (D ×ˢ D).filter (fun p ↦ p.1 - p.2 = x - y) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb, _⟩, h⟩
      exact ⟨⟨ha, hb⟩, h⟩
    · rintro ⟨⟨ha, hb⟩, h⟩
      refine ⟨⟨ha, hb, ?_⟩, h⟩
      intro hab
      subst hab
      rw [sub_self] at h
      exact hne h.symm
  rw [hfilter]
  exact hD.card_filter_sub_eq hne

/-- **Golomb bound**: for $\nu \ge 1$, every $(\nu, K, 1)$-difference set in $\mathbb{Z}_\nu$
satisfies $\nu \ge K(K - 1) + 1$. -/
theorem card_mul_pred_add_one_le_of_isDifferenceSet_one {ν K : ℕ} [NeZero ν]
    {D : Finset (ZMod ν)} (hD : IsDifferenceSet ν K 1 D) :
    K * (K - 1) + 1 ≤ ν := by
  rcases (isDifferenceSet_iff _ _ _ _).mp hD with ⟨rfl, hdiff⟩
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp only [Finset.card_empty, zero_mul, zero_add]
    exact Nat.pos_of_ne_zero (NeZero.ne ν)
  · have hsidon : Set.IsAddSidon (D : Set (ZMod ν)) :=
      (isDifferenceSet_one_iff_isAddSidon D).mp ((isDifferenceSet_iff _ _ _ _).mpr ⟨rfl, hdiff⟩)
    simpa [ZMod.card] using Finset.card_mul_pred_add_one_le_card_of_isAddSidon hDne hsidon

/-- A $(\nu, K, 1)$-difference set in $\mathbb{Z}_\nu$ ($\nu \ge 1$) saturates the Golomb bound
$\nu = K(K - 1) + 1$ (perfect circular Golomb ruler) if and only if its difference support equals
$\mathbb{Z}_\nu \setminus \{0\}$. -/
theorem isDifferenceSet_one_sat_iff_diffMultiset_eq {ν K : ℕ} [NeZero ν]
    {D : Finset (ZMod ν)} (hD : IsDifferenceSet ν K 1 D) :
    K * (K - 1) + 1 = ν ↔ diffMultiset ν D = (Finset.univ : Finset (ZMod ν)).erase 0 := by
  have hK : D.card = K := (isDifferenceSet_iff _ _ _ _).mp hD |>.1
  subst hK
  have hinj :
      Set.InjOn (fun p : ZMod ν × ZMod ν ↦ p.1 - p.2) (D.offDiag : Set (ZMod ν × ZMod ν)) := by
    intro p hp q hq hpq
    have hg : p.1 - p.2 ∈ diffMultiset ν D :=
      Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have h1 := ((isDifferenceSet_iff _ _ _ _).mp hD).2 _ hg
    have hp1 : p ∈ D.offDiag.filter (fun r ↦ r.1 - r.2 = p.1 - p.2) :=
      Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hq1 : q ∈ D.offDiag.filter (fun r ↦ r.1 - r.2 = p.1 - p.2) :=
      Finset.mem_filter.mpr ⟨hq, hpq.symm⟩
    exact Finset.card_le_one.mp h1.le _ hp1 _ hq1
  have hsub : diffMultiset ν D ⊆ (Finset.univ : Finset (ZMod ν)).erase 0 := by
    intro g hg
    rcases mem_diffMultiset_iff.mp hg with ⟨x, _, y, _, hxy, rfl⟩
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy, Finset.mem_univ _⟩
  have hcard_diff : (diffMultiset ν D).card = D.card * (D.card - 1) := by
    rw [diffMultiset_def, Finset.card_image_of_injOn hinj, Finset.offDiag_card,
      Nat.mul_sub_left_distrib, mul_one]
  have hcard_erase : ((Finset.univ : Finset (ZMod ν)).erase 0).card = ν - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hν_pos : 1 ≤ ν := Nat.pos_of_ne_zero (NeZero.ne ν)
  constructor
  · intro hsat
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard_diff, hcard_erase]
    omega
  · intro heq
    have hce := congrArg Finset.card heq
    rw [hcard_diff, hcard_erase] at hce
    omega

/-- A subset $D \subseteq \mathbb{Z}_\nu$ ($\nu \ge 1$) is a planar difference set
(`Finset.IsPlanarDiffSet`) if and only if it is a canonical `Finset.IsDifferenceSet ν D.card 1`. -/
theorem finsetIsPlanarDiffSet_iff_isDifferenceSet {ν : ℕ} [NeZero ν]
    {D : Finset (ZMod ν)} :
    D.IsPlanarDiffSet ↔ D.IsDifferenceSet ν D.card 1 := by
  rw [PaperLib.Finset.isPlanarDiffSet_iff_card_filter_eq_one,
    Finset.isDifferenceSet_iff, ZMod.card]
  simp

/-- The set $\{1, 2, 4\} \subset \mathbb{Z}_7$ is a $(7, 3, 1)$-difference set (Table 1 of
`arXiv:2404.18847v4`), proved via `Finset.isDifferenceSet_paleySevenDiffSet`. -/
theorem isDifferenceSet_seven_three_one : IsDifferenceSet 7 3 1 {1, 2, 4} := by
  have hpal : ({1, 2, 4} : Finset (ZMod 7)) = Finset.paleySevenDiffSet := by
    rw [Finset.paleySevenDiffSet_def]
  rw [hpal]
  exact isDifferenceSet_of_finsetIsDifferenceSet Finset.isDifferenceSet_paleySevenDiffSet

/-- For every prime $q$, Singer's construction (`ZMod.exists_singerPlanarDiffSet`) provides a
$(q^2 + q + 1, q + 1, 1)$-difference set in $\mathbb{Z}_{q^2 + q + 1}$ saturating the Golomb
bound. -/
theorem exists_singerDifferenceSet {q : ℕ} (hq : q.Prime) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)),
      D.card = q + 1 ∧ D.IsPlanarDiffSet ∧ IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 D := by
  obtain ⟨D, hcard, hplanar, _, _⟩ := PaperLib.ZMod.exists_singerPlanarDiffSet hq
  have : NeZero (q ^ 2 + q + 1) := ⟨by positivity⟩
  have hdiff : D.IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 := by
    rw [← hcard]
    exact finsetIsPlanarDiffSet_iff_isDifferenceSet.mp hplanar
  exact ⟨D, hcard, hplanar, isDifferenceSet_of_finsetIsDifferenceSet hdiff⟩

/-! ### Section 2: Explicit `{2^i}` Construction in $\mathbb{Z}_{2^d}$ -/

/-- The dyadic difference set family $i \mapsto 2^i \bmod 2^d$ for $i \in \mathrm{Fin}\,d$. -/
def twoPowDiffSet (d : ℕ) : Fin d → ZMod (2 ^ d) :=
  fun i : Fin d ↦ (2 ^ (i : ℕ) : ZMod (2 ^ d))

theorem twoPowDiffSet_def (d : ℕ) :
    twoPowDiffSet d = fun i : Fin d ↦ (2 ^ (i : ℕ) : ZMod (2 ^ d)) := by
  rfl

@[simp, grind =]
theorem twoPowDiffSet_apply (d : ℕ) (i : Fin d) :
    twoPowDiffSet d i = (2 ^ (i : ℕ) : ZMod (2 ^ d)) := by
  rfl

private lemma two_pow_add_eq_two_pow_add {a : ℕ} :
    ∀ {b c e : ℕ}, 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ e → (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  induction a with
  | zero =>
    intro b c e h
    rcases b with _ | b
    · rcases c with _ | c <;> rcases e with _ | e
      · exact Or.inl ⟨rfl, rfl⟩
      · have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
        simp only [pow_zero, pow_succ] at h
        omega
      · have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
        simp only [pow_zero, pow_succ] at h
        omega
      · have hc : 1 ≤ 2 ^ c := Nat.one_le_two_pow
        have he : 1 ≤ 2 ^ e := Nat.one_le_two_pow
        simp only [pow_zero, pow_succ] at h
        omega
    · rcases c with _ | c <;> rcases e with _ | e
      · have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        simp only [pow_zero, pow_succ] at h
        omega
      · simp only [pow_zero, add_right_inj] at h
        exact Or.inl ⟨rfl, Nat.pow_right_injective le_rfl h⟩
      · simp only [pow_zero] at h
        have h' : 2 ^ (b + 1) = 2 ^ (c + 1) := by omega
        exact Or.inr ⟨rfl, Nat.pow_right_injective le_rfl h'⟩
      · simp only [pow_zero, pow_succ] at h
        omega
  | succ a ih =>
    intro b c e h
    rcases b with _ | b
    · rcases c with _ | c <;> rcases e with _ | e
      · have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        simp only [pow_zero, pow_succ] at h
        omega
      · simp only [pow_zero] at h
        have h' : 2 ^ (a + 1) = 2 ^ (e + 1) := by omega
        exact Or.inr ⟨Nat.pow_right_injective le_rfl h', rfl⟩
      · simp only [pow_zero, add_left_inj] at h
        exact Or.inl ⟨Nat.pow_right_injective le_rfl h, rfl⟩
      · simp only [pow_zero, pow_succ] at h
        omega
    · rcases c with _ | c <;> rcases e with _ | e
      · have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        simp only [pow_zero, pow_succ] at h
        omega
      · simp only [pow_zero, pow_succ] at h
        omega
      · simp only [pow_zero, pow_succ] at h
        omega
      · simp only [pow_succ] at h
        have h' : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ e := by omega
        rcases ih h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩

private lemma mod_eq_imp_eq_of_pos_le {x y M : ℕ} (hx1 : 1 ≤ x) (hxM : x ≤ M)
    (hy1 : 1 ≤ y) (hyM : y ≤ M) (hmod : x % M = y % M) : x = y := by
  rcases lt_or_eq_of_le hxM with hxlt | rfl <;> rcases lt_or_eq_of_le hyM with hylt | rfl
  · rwa [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmod
  · rw [Nat.mod_eq_of_lt hxlt, Nat.mod_self] at hmod
    omega
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hylt] at hmod
    omega
  · rfl

/-- For every $d \in \mathbb{N}$, the family $\{2^i\}_{i=0}^{d-1} \subset \mathbb{Z}_{2^d}$ forms a
$(2^d, d, 1)$-difference set. -/
theorem isLambdaOneDifferenceSet_twoPowDiffSet (d : ℕ) :
    IsLambdaOneDifferenceSet (2 ^ d) d (twoPowDiffSet d) := by
  rw [isLambdaOneDifferenceSet_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hi : 2 ^ (i : ℕ) < 2 ^ d := Nat.pow_lt_pow_right one_lt_two i.2
    have hj : 2 ^ (j : ℕ) < 2 ^ d := Nat.pow_lt_pow_right one_lt_two j.2
    have hval := congrArg ZMod.val hij
    simp only [twoPowDiffSet_apply] at hval
    have hcast : ∀ k : ℕ, ((2 : ZMod (2 ^ d)) ^ k).val = (2 ^ k) % (2 ^ d) := by
      intro k
      have hk : ((2 ^ k : ℕ) : ZMod (2 ^ d)) = (2 : ZMod (2 ^ d)) ^ k := by
        push_cast
        rfl
      rw [← hk, ZMod.val_natCast]
    rw [hcast, hcast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (Nat.pow_right_injective le_rfl hval)
  · intro α β α' β' hadd
    have hval := congrArg ZMod.val hadd
    simp only [twoPowDiffSet_apply] at hval
    have hcast_sum : ∀ a b : ℕ,
        ((2 : ZMod (2 ^ d)) ^ a + (2 : ZMod (2 ^ d)) ^ b).val = (2 ^ a + 2 ^ b) % (2 ^ d) := by
      intro a b
      have h1 : ((2 ^ a + 2 ^ b : ℕ) : ZMod (2 ^ d)) =
          (2 : ZMod (2 ^ d)) ^ a + (2 : ZMod (2 ^ d)) ^ b := by
        push_cast
        rfl
      rw [← h1, ZMod.val_natCast]
    rw [hcast_sum, hcast_sum] at hval
    have hle : ∀ i : Fin d, 2 ^ (i : ℕ) ≤ 2 ^ (d - 1) := by
      intro i
      exact Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_pred_of_lt i.2)
    have hsum_le : ∀ i j : Fin d, 2 ^ (i : ℕ) + 2 ^ (j : ℕ) ≤ 2 ^ d := by
      intro i j
      have hd1 : 1 ≤ d := Nat.zero_lt_of_lt i.2
      calc
        2 ^ (i : ℕ) + 2 ^ (j : ℕ) ≤ 2 ^ (d - 1) + 2 ^ (d - 1) := Nat.add_le_add (hle i) (hle j)
        _ = 2 ^ (d - 1 + 1) := by ring
        _ = 2 ^ d := by rw [Nat.sub_add_cancel hd1]
    have hsum_pos : ∀ i j : Fin d, 1 ≤ 2 ^ (i : ℕ) + 2 ^ (j : ℕ) :=
      fun _ _ ↦ Nat.le_add_right_of_le Nat.one_le_two_pow
    have heq_nat : 2 ^ (α : ℕ) + 2 ^ (β : ℕ) = 2 ^ (α' : ℕ) + 2 ^ (β' : ℕ) :=
      mod_eq_imp_eq_of_pos_le (hsum_pos α β) (hsum_le α β) (hsum_pos α' β') (hsum_le α' β') hval
    rcases two_pow_add_eq_two_pow_add heq_nat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

/-! ### Section 3: The Mian–Chowla Greedy Sequence -/

/-- Every term of `Nat.mianChowlaSeq` satisfies $a_n \le 2^n$. -/
theorem mianChowlaSeq_le_two_pow (n : ℕ) : Nat.mianChowlaSeq n ≤ 2 ^ n := by
  induction n with
  | zero => simp [Nat.mianChowlaSeq_zero]
  | succ n ih =>
    have hpos : 0 < Nat.mianChowlaSeq n := Nat.isPosSidonSeq_mianChowlaSeq.pos n
    have hmono := Nat.isPosSidonSeq_mianChowlaSeq.strictMono.monotone
    have hext : Nat.IsSidonExt Nat.mianChowlaSeq (n + 1) (2 * Nat.mianChowlaSeq n) := by
      rw [Nat.isSidonExt_iff]
      refine ⟨fun i hi ↦ ?_, by omega, fun i hi j hj k hk ↦ ?_⟩
      · have hle : Nat.mianChowlaSeq i ≤ Nat.mianChowlaSeq n := hmono (Nat.lt_succ_iff.mp hi)
        omega
      · have hile : Nat.mianChowlaSeq i ≤ Nat.mianChowlaSeq n := hmono (Nat.lt_succ_iff.mp hi)
        have hjle : Nat.mianChowlaSeq j ≤ Nat.mianChowlaSeq n := hmono (Nat.lt_succ_iff.mp hj)
        have hkpos : 0 < Nat.mianChowlaSeq k := Nat.isPosSidonSeq_mianChowlaSeq.pos k
        omega
    have hstep : Nat.mianChowlaSeq (n + 1) ≤ 2 * Nat.mianChowlaSeq n := by
      rw [Nat.mianChowlaSeq_eq_greedySidonNext]
      exact Nat.greedySidonNext_le hext
    calc
      Nat.mianChowlaSeq (n + 1) ≤ 2 * Nat.mianChowlaSeq n := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

/-- Combinatorial upper bound on the Mian–Chowla greedy Sidon sequence:
$a_n \le \binom{n + 1}{3} + n + 1$ for all $n \in \mathbb{N}$. -/
theorem mianChowlaSeq_le_choose_three (n : ℕ) :
    Nat.mianChowlaSeq n ≤ Nat.choose (n + 1) 3 + n + 1 := by
  let a := Nat.mianChowlaSeq
  let T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter
      (fun t ↦ t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2)
  have hsub : Finset.Ico 1 (a n) ⊆
      (Finset.range n).image a ∪ T.image (fun t ↦ a t.2.1 + a t.2.2 - a t.1) := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rcases hx with ⟨hx1, hxlt⟩
    by_cases him : x ∈ (Finset.range n).image a
    · exact Finset.mem_union_left _ him
    · refine Finset.mem_union_right _ ?_
      have hex : ∃ m, x < a m := ⟨n, hxlt⟩
      classical
      let m := Nat.find hex
      have hm_le : m ≤ n := Nat.find_min' hex hxlt
      have hm_lt : x < a m := Nat.find_spec hex
      have hprev_lt : ∀ r < m, a r < x := by
        intro r hr
        have hle : a r ≤ x := Nat.not_lt.mp (Nat.find_min hex hr)
        have hne : a r ≠ x := fun heq ↦
          him (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (lt_of_lt_of_le hr hm_le), heq⟩)
        omega
      have hnot : ¬ Nat.IsSidonExt a m x := by
        apply Nat.lt_greedySidonNext_imp_not_isSidonExt
        simpa only [a, ← Nat.mianChowlaSeq_eq_greedySidonNext] using hm_lt
      rw [Nat.isSidonExt_iff] at hnot
      have hfail : ∃ i < m, ∃ j < m, ∃ k < m, a i + a j = a k + x := by
        by_contra hnone
        push Not at hnone
        exact hnot ⟨hprev_lt, hx1, hnone⟩
      rcases hfail with ⟨i, hi, j, hj, k, hk, hsum⟩
      have hmono := Nat.isPosSidonSeq_mianChowlaSeq.strictMono.monotone
      have hki : k < i := by
        by_contra hik
        have hik' : i ≤ k := Nat.not_lt.mp hik
        have ha_ik : a i ≤ a k := hmono hik'
        have ha_jx : a j < x := hprev_lt j hj
        omega
      have hkj : k < j := by
        by_contra hjk
        have hjk' : j ≤ k := Nat.not_lt.mp hjk
        have ha_jk : a j ≤ a k := hmono hjk'
        have ha_ix : a i < x := hprev_lt i hi
        omega
      rw [Finset.mem_image]
      rcases le_total i j with hij | hji
      · refine ⟨(k, i, j), Finset.mem_filter.mpr ⟨?_, hki, hij⟩, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]
          exact ⟨lt_of_lt_of_le hk hm_le, lt_of_lt_of_le hi hm_le, lt_of_lt_of_le hj hm_le⟩
        · dsimp only
          omega
      · refine ⟨(k, j, i), Finset.mem_filter.mpr ⟨?_, hkj, hji⟩, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]
          exact ⟨lt_of_lt_of_le hk hm_le, lt_of_lt_of_le hj hm_le, lt_of_lt_of_le hi hm_le⟩
        · dsimp only
          omega
  let S3 := (Finset.range (n + 1)).powersetCard 3
  let g : ℕ × ℕ × ℕ → Finset ℕ := fun t ↦ {t.1, t.2.1, t.2.2 + 1}
  have hg_maps : ∀ t ∈ (T : Set (ℕ × ℕ × ℕ)), g t ∈ S3 := by
    rintro ⟨k, i, j⟩ ht
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    rcases ht with ⟨⟨hk, hi, hj⟩, hki, hij⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [g, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_range]
      rcases hz with rfl | rfl | rfl <;> omega
    · have h1 : k ∉ ({i, j + 1} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h2 : i ∉ ({j + 1} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        omega
      simp only [g]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hg_inj : Set.InjOn g (T : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨k₁, i₁, j₁⟩ ht₁ ⟨k₂, i₂, j₂⟩ ht₂ heq
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at ht₁ ht₂
    rcases ht₁ with ⟨_, hk₁, hi₁⟩
    rcases ht₂ with ⟨_, hk₂, hi₂⟩
    have hmem1 : ∀ z, z ∈ g (k₁, i₁, j₁) ↔ z ∈ g (k₂, i₂, j₂) := fun z ↦ by rw [heq]
    have hk_eq : k₁ = k₂ := by
      have h1 := (hmem1 k₁).mp (by simp [g])
      have h2 := (hmem1 k₂).mpr (by simp [g])
      simp only [g, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      omega
    have hi_eq : i₁ = i₂ := by
      have h1 := (hmem1 i₁).mp (by simp [g])
      have h2 := (hmem1 i₂).mpr (by simp [g])
      simp only [g, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      omega
    have hj_eq : j₁ = j₂ := by
      have h1 := (hmem1 (j₁ + 1)).mp (by simp [g])
      simp only [g, Finset.mem_insert, Finset.mem_singleton] at h1
      omega
    exact Prod.ext hk_eq (Prod.ext hi_eq hj_eq)
  have hT_le : T.card ≤ Nat.choose (n + 1) 3 := by
    have h := Finset.card_le_card_of_injOn g hg_maps hg_inj
    simpa only [S3, Finset.card_powersetCard, Finset.card_range] using h
  have hIco_le : a n - 1 ≤ n + Nat.choose (n + 1) 3 := by
    calc
      a n - 1 = (Finset.Ico 1 (a n)).card := (Nat.card_Ico 1 (a n)).symm
      _ ≤ ((Finset.range n).image a ∪ T.image (fun t ↦ a t.2.1 + a t.2.2 - a t.1)).card :=
        Finset.card_le_card hsub
      _ ≤ ((Finset.range n).image a).card +
            (T.image (fun t ↦ a t.2.1 + a t.2.2 - a t.1)).card := Finset.card_union_le _ _
      _ ≤ (Finset.range n).card + T.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ n + Nat.choose (n + 1) 3 := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left hT_le n
  have hpos : 1 ≤ a n := Nat.isPosSidonSeq_mianChowlaSeq.pos n
  change a n ≤ Nat.choose (n + 1) 3 + n + 1
  omega

private lemma six_mul_choose_add_one_three_le (n : ℕ) : 6 * Nat.choose (n + 1) 3 ≤ n ^ 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hbinom : Nat.choose (n + 2) 3 = Nat.choose (n + 1) 3 + Nat.choose (n + 1) 2 := by
      rw [Nat.choose_succ_succ (n + 1) 2, add_comm]
    have h2 : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hdvd : 2 ∣ (n + 1) * n := by
        rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨(n + 1) * m, by rw [hm]; ring⟩
        · exact ⟨(m + 1) * n, by rw [hm]; ring⟩
      exact Nat.mul_div_cancel' hdvd
    nlinarith

/-- Cubic asymptotic upper bound on `Nat.mianChowlaSeq` cited in Section 2 of
`arXiv:2404.18847v4`: $a_n \le \frac{n^3}{6} + n + 1$. -/
theorem mianChowlaSeq_cast_le_cubic (n : ℕ) :
    (Nat.mianChowlaSeq n : ℝ) ≤ (n : ℝ) ^ 3 / 6 + (n : ℝ) + 1 := by
  have hnat := mianChowlaSeq_le_choose_three n
  have h6 : (6 * Nat.choose (n + 1) 3 : ℝ) ≤ ((n : ℝ) ^ 3) := by
    exact_mod_cast six_mul_choose_add_one_three_le n
  have hreal : (Nat.mianChowlaSeq n : ℝ) ≤ (Nat.choose (n + 1) 3 : ℝ) + (n : ℝ) + 1 := by
    exact_mod_cast hnat
  linarith

/-- For every $d \ge 1$ and $\nu \ge 2 a_{d-1} + 1$, the first $d$ terms of `Nat.mianChowlaSeq`
modulo $\nu$ form a $(\nu, d, 1)$-difference set. -/
theorem isLambdaOneDifferenceSet_mianChowlaSeq (d ν : ℕ) (hd : 1 ≤ d)
    (hν : 2 * Nat.mianChowlaSeq (d - 1) + 1 ≤ ν) :
    IsLambdaOneDifferenceSet ν d (fun i ↦ (Nat.mianChowlaSeq i : ZMod ν)) := by
  rw [isLambdaOneDifferenceSet_iff]
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hmono := Nat.isPosSidonSeq_mianChowlaSeq.strictMono
  have hle : ∀ i : Fin d, Nat.mianChowlaSeq i ≤ Nat.mianChowlaSeq (d - 1) := by
    intro i
    have hi_lt : (i : ℕ) < d - 1 + 1 := by
      rw [hd_eq]
      exact i.2
    exact hmono.monotone (Nat.lt_succ_iff.mp hi_lt)
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hi : Nat.mianChowlaSeq i < ν := by
      have := hle i
      omega
    have hj : Nat.mianChowlaSeq j < ν := by
      have := hle j
      omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext (hmono.injective hval)
  · intro α β α' β' hadd
    have hval := congrArg ZMod.val hadd
    have hcast_sum : ∀ x y : Fin d,
        ((Nat.mianChowlaSeq x : ZMod ν) + (Nat.mianChowlaSeq y : ZMod ν)).val =
          Nat.mianChowlaSeq x + Nat.mianChowlaSeq y := by
      intro x y
      have h1 : (Nat.mianChowlaSeq x : ZMod ν) + (Nat.mianChowlaSeq y : ZMod ν) =
          ((Nat.mianChowlaSeq x + Nat.mianChowlaSeq y : ℕ) : ZMod ν) := by
        push_cast
        rfl
      have hlt : Nat.mianChowlaSeq x + Nat.mianChowlaSeq y < ν := by
        have hx := hle x
        have hy := hle y
        omega
      rw [h1, ZMod.val_natCast_of_lt hlt]
    rw [hcast_sum, hcast_sum] at hval
    rcases le_total (α : ℕ) (β : ℕ) with hαβ | hβα <;>
        rcases le_total (α' : ℕ) (β' : ℕ) with hα'β' | hβ'α'
    · rcases Nat.isPosSidonSeq_mianChowlaSeq.ordered_add_eq hαβ hα'β' hval with ⟨h1, h2⟩
      exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · rcases Nat.isPosSidonSeq_mianChowlaSeq.ordered_add_eq hαβ hβ'α'
        (hval.trans (Nat.add_comm _ _)) with ⟨h1, h2⟩
      exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
    · rcases Nat.isPosSidonSeq_mianChowlaSeq.ordered_add_eq hβα hα'β'
        ((Nat.add_comm _ _).trans hval) with ⟨h1, h2⟩
      exact Or.inr ⟨Fin.ext h2, Fin.ext h1⟩
    · rcases Nat.isPosSidonSeq_mianChowlaSeq.ordered_add_eq hβα hβ'α'
        ((Nat.add_comm _ _).trans (hval.trans (Nat.add_comm _ _))) with ⟨h1, h2⟩
      exact Or.inl ⟨Fin.ext h2, Fin.ext h1⟩

/-! ### Section 4: Infinitely Many Primes $p \equiv 3 \pmod 4$ and Paley Skew-Hadamard Matrices -/

private lemma exists_prime_dvd_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    ∃ p, p ∣ m ∧ Nat.Prime p ∧ p % 4 = 3 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm2 : 2 ≤ m := by omega
    let p := m.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
      have hp2 : p ≠ 2 := by
        intro hp2
        rw [hp2] at hpdvd
        omega
      have hp_odd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
      omega
    rcases hp_mod with hp1 | hp3
    · have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' hpdvd).symm
      have hdiv_mod : (m / p) % 4 = 3 := by
        have hmul := congrArg (· % 4) hm_eq
        rw [hm, Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmul
        exact hmul.symm
      have hdiv_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
      rcases ih (m / p) hdiv_lt hdiv_mod with ⟨q, hqdvd, hq, hq3⟩
      exact ⟨q, dvd_trans hqdvd (Nat.div_dvd_of_dvd hpdvd), hq, hq3⟩
    · exact ⟨p, hpdvd, hp, hp3⟩

/-- Euclid's infinitude of primes congruent to $3 \pmod 4$: for every $n \in \mathbb{N}$, there
exists a prime $p > n$ with $p \equiv 3 \pmod 4$. -/
theorem exists_gt_prime_mod_four_eq_three (n : ℕ) :
    ∃ p > n, Nat.Prime p ∧ p % 4 = 3 := by
  let M := 4 * Nat.factorial n - 1
  have hfact : 1 ≤ Nat.factorial n := Nat.factorial_pos n
  have hM : M % 4 = 3 := by omega
  rcases exists_prime_dvd_mod_four_eq_three hM with ⟨p, hpdvd, hp, hp3⟩
  refine ⟨p, ?_, hp, hp3⟩
  by_contra hle
  push Not at hle
  have hpfact : p ∣ Nat.factorial n := hp.dvd_factorial.mpr hle
  have hp4fact : p ∣ 4 * Nat.factorial n := dvd_mul_of_dvd_right hpfact 4
  have hp1 : p ∣ 1 := by
    have hsub : 4 * Nat.factorial n - M = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp4fact hpdvd
  exact hp.not_dvd_one hp1

/-- The Paley Type I matrix of order $p + 1$ indexed by `Option (ZMod p)`, with bordering row
$(1, 1, \dots, 1)$, bordering column $(1, -1, \dots, -1)^T$, diagonal entries $1$, and off-diagonal
core entries given by the Legendre symbol $\left(\frac{a - b}{p}\right)$. -/
def paleyMatrix (p : ℕ) : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ :=
  Matrix.of fun u v ↦
    u.elim (v.elim 1 (fun _ ↦ 1)) fun a ↦
      v.elim (-1) fun b ↦
        if a = b then 1
        else if hp : p.Prime then
          (@legendreSym p ⟨hp⟩ ((a - b).val : ℤ) : ℝ)
        else 0

@[simp, grind =]
theorem paleyMatrix_none_none (p : ℕ) : paleyMatrix p none none = 1 := by
  rfl

@[simp, grind =]
theorem paleyMatrix_none_some (p : ℕ) (b : ZMod p) : paleyMatrix p none (some b) = 1 := by
  rfl

@[simp, grind =]
theorem paleyMatrix_some_none (p : ℕ) (a : ZMod p) : paleyMatrix p (some a) none = -1 := by
  rfl

@[simp, grind =]
theorem paleyMatrix_some_some_self (p : ℕ) (a : ZMod p) :
    paleyMatrix p (some a) (some a) = 1 := by
  simp [paleyMatrix]

private lemma paleyMatrix_some_some_of_ne {p : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (hab : a ≠ b) :
    paleyMatrix p (some a) (some b) = (legendreSym p ((a - b).val : ℤ) : ℝ) := by
  simp [paleyMatrix, hab, hp.out]

private lemma legendreSym_val_eq_quadraticChar {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    legendreSym p (y.val : ℤ) = quadraticChar (ZMod p) y := by
  simp only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma paleyMatrix_some_some_eq_quadraticChar {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hab : a ≠ b) :
    paleyMatrix p (some a) (some b) = (quadraticChar (ZMod p) (a - b) : ℝ) := by
  rw [paleyMatrix_some_some_of_ne hab, legendreSym_val_eq_quadraticChar]

/-- Every entry of `paleyMatrix p` has square $1$ when $p$ is prime. -/
theorem paleyMatrix_entry_sq {p : ℕ} [Fact p.Prime] (u v : Option (ZMod p)) :
    (paleyMatrix p u v) ^ 2 = 1 := by
  rcases u with _ | a <;> rcases v with _ | b
  · simp
  · simp
  · simp
  · by_cases hab : a = b
    · subst hab
      simp
    · rw [paleyMatrix_some_some_eq_quadraticChar hab]
      have hsq : quadraticChar (ZMod p) (a - b) ^ 2 = 1 :=
        quadraticChar_sq_one (sub_ne_zero.mpr hab)
      exact_mod_cast hsq

/-- Every entry of `paleyMatrix p` has absolute value $1$ when $p$ is prime. -/
theorem abs_paleyMatrix_entry {p : ℕ} [Fact p.Prime] (u v : Option (ZMod p)) :
    |paleyMatrix p u v| = 1 := by
  have hsq : |paleyMatrix p u v| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, paleyMatrix_entry_sq u v, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq

private lemma quadraticChar_neg_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3)
    (y : ZMod p) :
    quadraticChar (ZMod p) (-y) = -quadraticChar (ZMod p) y := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    have h1 := legendreSym.at_neg_one (p := p) hp2
    rw [legendreSym, Int.cast_neg, Int.cast_one, ZMod.χ₄_nat_three_mod_four hp3] at h1
    exact h1
  rw [← neg_one_mul, map_mul, hneg1, neg_one_mul]

/-- The Paley matrix of a prime $p \equiv 3 \pmod 4$ is skew-Hadamard: $H + H^T = 2I$. -/
theorem paleyMatrix_add_transpose {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    paleyMatrix p + (paleyMatrix p).transpose = (2 : ℝ) • 1 := by
  ext u v
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases u with _ | a <;> rcases v with _ | b
  · simp [one_add_one_eq_two]
  · simp
  · simp
  · by_cases hab : a = b
    · subst hab
      simp [one_add_one_eq_two]
    · simp only [Option.some.injEq, hab, ↓reduceIte]
      rw [paleyMatrix_some_some_eq_quadraticChar hab,
        paleyMatrix_some_some_eq_quadraticChar (Ne.symm hab)]
      have hneg : b - a = -(a - b) := (neg_sub a b).symm
      rw [hneg, quadraticChar_neg_of_mod_four_eq_three hp3]
      push_cast
      ring

private lemma sum_quadraticChar_mul_shift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {d : ZMod p}
    (hd : d ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (x + d) = -1 := by
  let χ := quadraticChar (ZMod p)
  have h0 : ∑ x : ZMod p, χ x * χ (x + d) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), χ x * χ (x + d) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    simp [χ]
  rw [h0]
  have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
      χ x * χ (x + d) = χ (1 + d * x⁻¹) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hmul : x * (1 + d * x⁻¹) = x + d := by
      rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hx0, mul_one]
    calc
      χ x * χ (x + d) = χ x * χ (x * (1 + d * x⁻¹)) := by rw [hmul]
      _ = χ x * (χ x * χ (1 + d * x⁻¹)) := by rw [map_mul]
      _ = (χ x) ^ 2 * χ (1 + d * x⁻¹) := by ring
      _ = 1 * χ (1 + d * x⁻¹) := by rw [quadraticChar_sq_one hx0]
      _ = χ (1 + d * x⁻¹) := one_mul _
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ x ∈ Finset.univ.erase (0 : ZMod p), χ (1 + d * x⁻¹) =
      ∑ y ∈ Finset.univ.erase (1 : ZMod p), χ y := by
    refine Finset.sum_nbij' (fun x ↦ 1 + d * x⁻¹) (fun y ↦ d * (y - 1)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h1
      have hdx : d * x⁻¹ = 0 := by
        have := congrArg (· - 1) h1
        simpa using this
      rcases mul_eq_zero.mp hdx with hd0 | hxinv0
      · exact hd hd0
      · exact inv_ne_zero hx0 hxinv0
    · intro y hy
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      rw [Finset.mem_erase]
      refine ⟨mul_ne_zero hd (inv_ne_zero (sub_ne_zero.mpr hy1)), Finset.mem_univ _⟩
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp only [add_sub_cancel_left]
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    · intro y hy
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel]
    · intro _ _
      rfl
  rw [hbij]
  have hsum_all : ∑ y : ZMod p, χ y = 0 :=
    quadraticChar_sum_zero ((ZMod.ringChar_zmod_n p).substr hp)
  have h1 := Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (1 : ZMod p))
  rw [hsum_all] at h1
  have hχ1 : χ 1 = 1 := map_one χ
  omega

private lemma sum_quadraticChar_sub_mul_sub {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b : ZMod p}
    (hab : a ≠ b) :
    ∑ c : ZMod p, quadraticChar (ZMod p) (a - c) * quadraticChar (ZMod p) (b - c) = -1 := by
  have heq : ∑ x : ZMod p,
        quadraticChar (ZMod p) x * quadraticChar (ZMod p) (x + (b - a)) =
      ∑ c : ZMod p, quadraticChar (ZMod p) (a - c) * quadraticChar (ZMod p) (b - c) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun x ↦ ?_)
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    congr 2
    ring
  rw [← heq]
  exact sum_quadraticChar_mul_shift hp (sub_ne_zero.mpr hab.symm)

private lemma sum_paleyMatrix_row_some {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    ∑ c : ZMod p, paleyMatrix p (some a) (some c) = 1 := by
  have hterm : ∀ c : ZMod p, paleyMatrix p (some a) (some c) =
      (if c = a then (1 : ℝ) else 0) + (quadraticChar (ZMod p) (a - c) : ℝ) := by
    intro c
    by_cases hca : c = a
    · subst hca
      simp
    · rw [paleyMatrix_some_some_eq_quadraticChar (Ne.symm hca)]
      simp [hca]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq' Finset.univ a, Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ c : ZMod p, quadraticChar (ZMod p) (a - c) = 0 := by
    have heq : ∑ x : ZMod p, quadraticChar (ZMod p) x =
        ∑ c : ZMod p, quadraticChar (ZMod p) (a - c) :=
      Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun x ↦ by simp)
    rw [← heq]
    exact quadraticChar_sum_zero ((ZMod.ringChar_zmod_n p).substr hp2)
  have hsumR : ∑ c : ZMod p, (quadraticChar (ZMod p) (a - c) : ℝ) = 0 := by
    exact_mod_cast hsum
  rw [hsumR, add_zero]

/-- The Paley matrix $H$ of a prime $p \equiv 3 \pmod 4$ is a real Hadamard matrix of order
$p + 1$: $H H^T = (p + 1)I$. -/
theorem paleyMatrix_mul_transpose {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    paleyMatrix p * (paleyMatrix p).transpose = ((p + 1 : ℕ) : ℝ) • 1 := by
  have hp2 : p ≠ 2 := by omega
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rcases u with _ | a <;> rcases v with _ | b
  · simp [ZMod.card, add_comm]
  · simp [sum_paleyMatrix_row_some hp2 b]
  · simp [sum_paleyMatrix_row_some hp2 a]
  · by_cases hab : a = b
    · subst hab
      simp only [paleyMatrix_some_none, neg_mul_neg, mul_one, ↓reduceIte]
      have hterm : ∀ c : ZMod p,
          paleyMatrix p (some a) (some c) * paleyMatrix p (some a) (some c) = 1 := by
        intro c
        rw [← sq, paleyMatrix_entry_sq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast
      ring
    · simp only [paleyMatrix_some_none, neg_mul_neg, mul_one, Option.some.injEq, hab, ↓reduceIte]
      have hterm : ∀ c : ZMod p,
          paleyMatrix p (some a) (some c) * paleyMatrix p (some b) (some c) =
            (if c = a then (quadraticChar (ZMod p) (b - a) : ℝ) else 0) +
              (if c = b then (quadraticChar (ZMod p) (a - b) : ℝ) else 0) +
              (quadraticChar (ZMod p) (a - c) : ℝ) * (quadraticChar (ZMod p) (b - c) : ℝ) := by
        intro c
        by_cases hca : c = a
        · subst hca
          have hba : b ≠ c := Ne.symm hab
          simp [paleyMatrix_some_some_eq_quadraticChar hba, hab]
        · by_cases hcb : c = b
          · subst hcb
            simp [paleyMatrix_some_some_eq_quadraticChar hab, Ne.symm hab]
          · rw [paleyMatrix_some_some_eq_quadraticChar (Ne.symm hca),
              paleyMatrix_some_some_eq_quadraticChar (Ne.symm hcb)]
            simp [hca, hcb]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq' Finset.univ a, Finset.sum_ite_eq' Finset.univ b,
        Finset.mem_univ, ↓reduceIte]
      have hneg : b - a = -(a - b) := (neg_sub a b).symm
      have hsymm : (quadraticChar (ZMod p) (b - a) : ℝ) +
          (quadraticChar (ZMod p) (a - b) : ℝ) = 0 := by
        rw [hneg, quadraticChar_neg_of_mod_four_eq_three hp3]
        push_cast
        ring
      have hchar : ∑ c : ZMod p,
          (quadraticChar (ZMod p) (a - c) : ℝ) * (quadraticChar (ZMod p) (b - c) : ℝ) = -1 := by
        exact_mod_cast sum_quadraticChar_sub_mul_sub hp2 hab
      rw [hsymm, hchar]
      ring

/-- Canonical equivalence between `Option (ZMod p)` and `Fin (p + 1)` for `p ≠ 0`, sending
`none` to `0` and `some a` to `((ZMod.finEquiv p).symm a).succ`. -/
def optionZModEquivFin (p : ℕ) [NeZero p] : Option (ZMod p) ≃ Fin (p + 1) :=
  (Equiv.optionCongr (ZMod.finEquiv p).toEquiv.symm).trans (finSuccEquiv p).symm

theorem optionZModEquivFin_def (p : ℕ) [NeZero p] :
    optionZModEquivFin p =
      (Equiv.optionCongr (ZMod.finEquiv p).toEquiv.symm).trans (finSuccEquiv p).symm := by
  rfl

@[simp, grind =]
theorem optionZModEquivFin_none (p : ℕ) [NeZero p] :
    optionZModEquivFin p none = 0 := by
  dsimp [optionZModEquivFin]
  rw [← Equiv.optionCongr_symm, Equiv.optionCongr_apply, Option.map_none, finSuccEquiv_symm_none]

@[simp, grind =]
theorem optionZModEquivFin_some (p : ℕ) [NeZero p] (a : ZMod p) :
    optionZModEquivFin p (some a) = ((ZMod.finEquiv p).symm a).succ := by
  dsimp [optionZModEquivFin]
  rw [← Equiv.optionCongr_symm, Equiv.optionCongr_apply, Option.map_some, finSuccEquiv_symm_some]
  rfl

@[simp, grind =]
theorem optionZModEquivFin_symm_zero (p : ℕ) [NeZero p] :
    (optionZModEquivFin p).symm 0 = none := by
  apply (optionZModEquivFin p).injective
  simp

@[simp, grind =]
theorem optionZModEquivFin_symm_succ (p : ℕ) [NeZero p] (i : Fin p) :
    (optionZModEquivFin p).symm i.succ = some (ZMod.finEquiv p i) := by
  apply (optionZModEquivFin p).injective
  simp

/-- The Paley Type I skew-Hadamard matrix of order $p + 1$ indexed by `Fin (p + 1)`. -/
def paleyMatrixFin (p : ℕ) [NeZero p] : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.reindex (optionZModEquivFin p) (optionZModEquivFin p) (paleyMatrix p)

theorem paleyMatrixFin_def (p : ℕ) [NeZero p] :
    paleyMatrixFin p =
      Matrix.reindex (optionZModEquivFin p) (optionZModEquivFin p) (paleyMatrix p) := by
  rfl

@[simp, grind =]
theorem paleyMatrixFin_apply (p : ℕ) [NeZero p] (i j : Fin (p + 1)) :
    paleyMatrixFin p i j =
      paleyMatrix p ((optionZModEquivFin p).symm i) ((optionZModEquivFin p).symm j) := by
  rfl

/-- Every entry of `paleyMatrixFin p` has square $1$ when $p$ is prime. -/
theorem paleyMatrixFin_entry_sq {p : ℕ} [Fact p.Prime] (i j : Fin (p + 1)) :
    (paleyMatrixFin p i j) ^ 2 = 1 :=
  paleyMatrix_entry_sq ((optionZModEquivFin p).symm i) ((optionZModEquivFin p).symm j)

/-- Every entry of `paleyMatrixFin p` has absolute value $1$ when $p$ is prime. -/
theorem abs_paleyMatrixFin_entry {p : ℕ} [Fact p.Prime] (i j : Fin (p + 1)) :
    |paleyMatrixFin p i j| = 1 :=
  abs_paleyMatrix_entry ((optionZModEquivFin p).symm i) ((optionZModEquivFin p).symm j)

/-- `paleyMatrixFin p` is skew-Hadamard for every prime $p \equiv 3 \pmod 4$. -/
theorem paleyMatrixFin_add_transpose {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    paleyMatrixFin p + (paleyMatrixFin p).transpose = (2 : ℝ) • 1 := by
  ext i j
  have h := congrFun (congrFun (paleyMatrix_add_transpose hp3)
    ((optionZModEquivFin p).symm i)) ((optionZModEquivFin p).symm j)
  simpa [paleyMatrixFin_apply, Matrix.one_apply] using h

/-- `paleyMatrixFin p` is a real Hadamard matrix of order $p + 1$ for every prime
$p \equiv 3 \pmod 4$. -/
theorem paleyMatrixFin_mul_transpose {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    paleyMatrixFin p * (paleyMatrixFin p).transpose = ((p + 1 : ℕ) : ℝ) • 1 := by
  rw [paleyMatrixFin_def, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, paleyMatrix_mul_transpose hp3]
  ext i j
  simp [Matrix.one_apply]

end Papers.arxiv_2404_18847
