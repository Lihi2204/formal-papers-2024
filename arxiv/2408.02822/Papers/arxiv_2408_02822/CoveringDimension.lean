module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Alan Christopherson, Jack Baretz,
   "When do the Kahn-Kalai Bounds Provide Nontrivial Information?", arXiv:2408.02822,
   https://arxiv.org/abs/2408.02822, DOI: https://doi.org/10.1186/s13660-025-03272-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from Bryce Alan Christopherson and Jack Baretz, "When do the Kahn-Kalai Bounds Provide
Nontrivial Information?", arXiv:2408.02822 (https://arxiv.org/abs/2408.02822), J. Inequal. Appl.
2025, 23 (2025), https://doi.org/10.1186/s13660-025-03272-z. Copyright (c) 2024-2025 Bryce Alan
Christopherson and Jack Baretz. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
-/

public import Papers.arxiv_2408_02822.Background

import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

/-!
# Covering Dimension, Lattice Elementary Symmetric Polynomials, and Dispersion

Formalization of Section 5 of Christopherson and Baretz (`arXiv:2408.02822`): the covering
dimension $\mathrm{dim}(\mathcal{F})$ of an upper set $\mathcal{F} \subseteq \mathcal{P}(X)$, its
dimension-$1$ and hitting-family characterizations, two-sided expectation-threshold estimates in
terms of $\mathrm{dim}(\mathcal{F})$ and $\ell(\mathcal{F})$, covering-dimension sufficient
conditions for nontrivial and asymptotically perfect Kahn–Kalai bounds, divergence of
$\mathrm{dim}(\mathcal{F}_n)$ and $|(\mathcal{F}_n)_0|$ when $\ell(\mathcal{F}_n) \to \infty$ and
`BooleanFunction.ProvidesNontrivialInfo` holds, Ellis's lattice-theoretic elementary symmetric
polynomials $\sigma_k$, upper bounds on $\mathrm{dim}(\mathcal{F})$ from nonvanishing $\sigma_m$ on
the minimal elements, and the eventual vanishing of $\sigma_{|(\mathcal{F}_n)_0| - t}$ on minimal
elements for every fixed $t \in \mathbb{N}$ (the wedge-dispersion necessary condition).

## Main declarations

- `BooleanFunction.IsNontrivialCover`, `BooleanFunction.isNontrivialCover_iff_empty_notMem`,
  `BooleanFunction.isNontrivialCover_minimalElements`
- `BooleanFunction.coveringDim`, `BooleanFunction.coveringDim_le_of_isNontrivialCover`,
  `BooleanFunction.exists_isNontrivialCover_card_eq_coveringDim`,
  `BooleanFunction.one_le_coveringDim`, `BooleanFunction.coveringDim_le_card_minimalElements`,
  `BooleanFunction.coveringDim_eq_one_iff_exists_singleton_cover`,
  `BooleanFunction.coveringDim_eq_one_iff_exists_mem_forall_minimalElements`,
  `BooleanFunction.two_le_coveringDim_iff_forall_exists_notMem_minimalElements`,
  `BooleanFunction.coveringDim_principalUpper`, `BooleanFunction.coveringDim_hittingFamily`
- `BooleanFunction.inv_two_mul_coveringDim_le_expectationThreshold`,
  `BooleanFunction.expectationThreshold_le_two_mul_coveringDim_rpow_neg_inv_ellParam`,
  `BooleanFunction.expectationThreshold_mem_Icc_coveringDim`,
  `BooleanFunction.one_div_expectationThreshold_le_two_mul_coveringDim`,
  `BooleanFunction.rpow_inv_ellParam_two_mul_coveringDim_le_one_div_expectationThreshold`
- `BooleanFunction.providesNontrivialInfo_of_eventually_coveringDim_gt`,
  `BooleanFunction.providesNontrivialInfo_of_isParkPhamConstant_of_eventually_coveringDim_gt`,
  `BooleanFunction.logb_ellParam_isLittleO_inv_expectationThreshold_of_coveringDim`
- `BooleanFunction.tendsto_coveringDim_atTop_of_providesNontrivialInfo_of_pos`,
  `BooleanFunction.tendsto_coveringDim_atTop_of_providesNontrivialInfo`,
  `BooleanFunction.tendsto_card_minimalElements_atTop_of_providesNontrivialInfo_of_pos`,
  `BooleanFunction.tendsto_card_minimalElements_atTop_of_providesNontrivialInfo`
- `BooleanFunction.latticeElemSymm`, `BooleanFunction.finsetElemSymm`,
  `BooleanFunction.mem_finsetElemSymm_iff`, `BooleanFunction.finsetElemSymm_subset_of_le`,
  `BooleanFunction.finsetElemSymm_one_nonempty`,
  `BooleanFunction.finsetElemSymm_minimalElements_eq_empty_of_coveringDim_gt`,
  `BooleanFunction.finsetElemSymm_sub_one_eq_empty_of_three_le_coveringDim`,
  `BooleanFunction.maxNonemptyElemSymmDeg`, `BooleanFunction.isGreatest_maxNonemptyElemSymmDeg`,
  `BooleanFunction.coveringDim_le_card_minimalElements_add_one_sub`
- `BooleanFunction.eventually_lt_card_and_finsetElemSymm_sub_eq_empty_of_pos`,
  `BooleanFunction.eventually_lt_card_and_finsetElemSymm_sub_eq_empty`,
  `BooleanFunction.eventually_finsetElemSymm_minimalElements_sub_eq_empty_of_pos`,
  `BooleanFunction.eventually_finsetElemSymm_minimalElements_sub_eq_empty`,
  `BooleanFunction.not_providesNontrivialInfo_of_not_eventually_finsetElemSymm_sub_eq_empty_of_pos`,
  `BooleanFunction.not_providesNontrivialInfo_of_not_eventually_finsetElemSymm_sub_eq_empty`
- `BooleanFunction.exists_eq_coveringDim_card_minimalElements_sub`,
  `BooleanFunction.exists_strict_lt_coveringDim_card_minimalElements_sub`,
  `BooleanFunction.exists_tendsto_ellParam_and_providesNontrivialInfo`

## Source correspondence

- `newmain.tex`, Section 5 ("A Less Simple Case Where We Do Not Get
  New Information", lines 226–292; the connected-graph example on lines 252–254 is formalized in
  `Papers/arxiv_2408_02822/ConnectedGraphs.lean`):
  - Covering dimension definition and dimension-$1$ / disjoint-minimal-intersection /
    all-but-one-intersection characterizations (lines 229–235): `IsNontrivialCover`, `coveringDim`,
    `coveringDim_eq_one_iff_exists_singleton_cover`,
    `coveringDim_eq_one_iff_exists_mem_forall_minimalElements`,
    `two_le_coveringDim_iff_forall_exists_notMem_minimalElements`,
    `finsetElemSymm_sub_one_eq_empty_of_three_le_coveringDim`,
    `exists_strict_lt_coveringDim_card_minimalElements_sub`, `coveringDim_principalUpper`.
  - Lemma  (lines 237–246):
    `inv_two_mul_coveringDim_le_expectationThreshold`,
    `expectationThreshold_le_two_mul_coveringDim_rpow_neg_inv_ellParam`,
    `expectationThreshold_mem_Icc_coveringDim`.
  - Sufficient-condition remark (lines 248–250):
    `providesNontrivialInfo_of_eventually_coveringDim_gt`,
    `providesNontrivialInfo_of_isParkPhamConstant_of_eventually_coveringDim_gt`,
    `logb_ellParam_isLittleO_inv_expectationThreshold_of_coveringDim`.
  - Remark  and Corollary  (lines 256–261):
    `tendsto_coveringDim_atTop_of_providesNontrivialInfo`,
    `tendsto_card_minimalElements_atTop_of_providesNontrivialInfo`.
  - Lattice-theoretic elementary symmetric polynomials $\sigma_k$, Theorem ,
    Corollary , Corollary , and contrapositive
    restatement (lines 263–292): `latticeElemSymm`, `finsetElemSymm`,
    `finsetElemSymm_minimalElements_eq_empty_of_coveringDim_gt`, `maxNonemptyElemSymmDeg`,
    `coveringDim_le_card_minimalElements_add_one_sub`,
    `eventually_finsetElemSymm_minimalElements_sub_eq_empty`,
    `not_providesNontrivialInfo_of_not_eventually_finsetElemSymm_sub_eq_empty`.

## Formalization Notes

- In the opening paragraph of Section 5 (line 229), the first observation
  ($\bigcap_{S \in (\mathcal{F}_n)_0} S = \emptyset \iff \mathrm{dim}(\mathcal{F}_n) \ge 2$) holds
  (`BooleanFunction.two_le_coveringDim_iff_forall_exists_notMem_minimalElements`), whereas the
  second motivating sentence states that if the intersections of all-but-one minimal elements are
  empty ($\sigma_{|\mathcal{F}_0| - 1}(\mathcal{F}_0) = \emptyset$), then every nontrivial cover
  has at least three elements ($\mathrm{dim}(\mathcal{F}) \ge 3$). That forward implication does
  not hold in general: for the $4$-cycle edge upper set on `Fin 4`, $|\mathcal{F}_0| = 4$ and
  $\sigma_3(\mathcal{F}_0) = \emptyset$, yet $\{\{0\}, \{3\}\}$ is a nontrivial cover of size $2$,
  so $\mathrm{dim}(\mathcal{F}) = 2 < 3$
  (`BooleanFunction.exists_strict_lt_coveringDim_card_minimalElements_sub`). The converse
  implication $\mathrm{dim}(\mathcal{F}) \ge 3 \implies
  \sigma_{|\mathcal{F}_0| - 1}(\mathcal{F}_0) = \emptyset$ holds for every nontrivial upper set
  (`BooleanFunction.finsetElemSymm_sub_one_eq_empty_of_three_le_coveringDim`, the
  $m = |\mathcal{F}_0| - 1$ case of Theorem ).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Covering Dimension of Set Families -/

section CoveringDimensionGeneral
variable {X : Type*}

/-- A finite family $\mathcal{G} \subseteq \mathcal{P}(X)$ is a nontrivial cover of
$\mathcal{F} \subseteq \mathcal{P}(X)$ if $\mathcal{F} \subseteq \langle \mathcal{G} \rangle$ and
$\langle \mathcal{G} \rangle \ne \mathcal{P}(X)$. -/
def IsNontrivialCover (ℱ : Set (Finset X)) (𝒢 : Finset (Finset X)) : Prop :=
  ℱ ⊆ upperClosureFamily 𝒢 ∧ upperClosureFamily 𝒢 ≠ Set.univ
/-- Definitional characterization of `BooleanFunction.IsNontrivialCover`. -/
lemma isNontrivialCover_def (ℱ : Set (Finset X)) (𝒢 : Finset (Finset X)) :
    IsNontrivialCover ℱ 𝒢 ↔ ℱ ⊆ upperClosureFamily 𝒢 ∧ upperClosureFamily 𝒢 ≠ Set.univ := Iff.rfl
/-- Simp characterization of `BooleanFunction.IsNontrivialCover`. -/
@[simp, grind =] lemma isNontrivialCover_iff {ℱ : Set (Finset X)} {𝒢 : Finset (Finset X)} :
    IsNontrivialCover ℱ 𝒢 ↔ ℱ ⊆ upperClosureFamily 𝒢 ∧ upperClosureFamily 𝒢 ≠ Set.univ := Iff.rfl

private lemma upperClosureFamily_eq_univ_iff {𝒢 : Finset (Finset X)} :
    upperClosureFamily 𝒢 = Set.univ ↔ ∅ ∈ 𝒢 := by
  refine ⟨fun hEq ↦ ?_, fun hE ↦ Set.eq_univ_iff_forall.mpr fun A ↦
    mem_upperClosureFamily_iff.mpr ⟨∅, hE, Finset.empty_subset A⟩⟩
  obtain ⟨S, hS, hSub⟩ := mem_upperClosureFamily_iff.mp (hEq ▸ Set.mem_univ ∅)
  exact Finset.subset_empty.mp hSub ▸ hS

/-- A finite family $\mathcal{G}$ is a nontrivial cover of $\mathcal{F}$ if and only if
$\mathcal{F} \subseteq \langle \mathcal{G} \rangle$ and $\emptyset \notin \mathcal{G}$. -/
theorem isNontrivialCover_iff_empty_notMem {ℱ : Set (Finset X)} {𝒢 : Finset (Finset X)} :
    IsNontrivialCover ℱ 𝒢 ↔ ℱ ⊆ upperClosureFamily 𝒢 ∧ ∅ ∉ 𝒢 := by
  rw [isNontrivialCover_def, Ne, upperClosureFamily_eq_univ_iff]

/-- The covering dimension $\mathrm{dim}(\mathcal{F})$ of $\mathcal{F} \subseteq \mathcal{P}(X)$,
defined as the minimum cardinality of a nontrivial cover $\mathcal{G}$ of $\mathcal{F}$. -/
def coveringDim (ℱ : Set (Finset X)) : ℕ :=
  sInf {k : ℕ | ∃ 𝒢 : Finset (Finset X), IsNontrivialCover ℱ 𝒢 ∧ 𝒢.card = k}
/-- Definitional unfolding of `BooleanFunction.coveringDim`. -/
lemma coveringDim_def (ℱ : Set (Finset X)) :
    coveringDim ℱ =
      sInf {k : ℕ | ∃ 𝒢 : Finset (Finset X), IsNontrivialCover ℱ 𝒢 ∧ 𝒢.card = k} := rfl
/-- Every nontrivial cover $\mathcal{G}$ of $\mathcal{F}$ has cardinality at least
$\mathrm{dim}(\mathcal{F})$. -/
theorem coveringDim_le_of_isNontrivialCover {ℱ : Set (Finset X)} {𝒢 : Finset (Finset X)}
    (h𝒢 : IsNontrivialCover ℱ 𝒢) : coveringDim ℱ ≤ 𝒢.card :=
  Nat.sInf_le ⟨𝒢, h𝒢, rfl⟩

/-- Every principal upper set generated by a nonempty subset $S \subseteq X$ has covering
dimension $1$. -/
theorem coveringDim_principalUpper {S : Finset X} (hS : S.Nonempty) :
    coveringDim (principalUpper S) = 1 := by
  have hSingle : IsNontrivialCover (principalUpper S) ({S} : Finset (Finset X)) := by
    rw [isNontrivialCover_iff_empty_notMem]
    exact ⟨fun A hA ↦ mem_upperClosureFamily_iff.mpr
      ⟨S, Finset.mem_singleton_self S, mem_principalUpper_iff.mp hA⟩,
      fun hMem ↦ hS.ne_empty (Finset.mem_singleton.mp hMem).symm⟩
  refine le_antisymm ((coveringDim_le_of_isNontrivialCover hSingle).trans_eq
    (Finset.card_singleton S)) ?_
  have hSetNe :
      {k : ℕ |
        ∃ 𝒢 : Finset (Finset X), IsNontrivialCover (principalUpper S) 𝒢 ∧ 𝒢.card = k}.Nonempty :=
    ⟨1, {S}, hSingle, Finset.card_singleton S⟩
  obtain ⟨𝒢, h𝒢, hCard⟩ := Nat.sInf_mem hSetNe
  obtain ⟨T, hT, -⟩ := mem_upperClosureFamily_iff.mp (h𝒢.1 (mem_principalUpper_iff.mpr subset_rfl))
  rw [coveringDim_def, ← hCard]
  exact Finset.card_pos.mpr ⟨T, hT⟩

/-- Exact covering dimension of any hitting family:
$\mathrm{dim}(\mathcal{H}_T) = |T|$. -/
theorem coveringDim_hittingFamily (T : Finset X) :
    coveringDim (hittingFamily T) = T.card := by
  classical
  let 𝒢₀ : Finset (Finset X) := T.image fun t ↦ ({t} : Finset X)
  have hCard₀ : 𝒢₀.card = T.card :=
    Finset.card_image_of_injective _ fun _ _ hEq ↦ Finset.singleton_injective hEq
  have hCov₀ : IsNontrivialCover (hittingFamily T) 𝒢₀ := by
    rw [isNontrivialCover_iff_empty_notMem]
    refine ⟨fun A hA ↦ ?_, fun hEmpty ↦ ?_⟩
    · obtain ⟨t, htT, htA⟩ := mem_hittingFamily_iff.mp hA
      exact mem_upperClosureFamily_iff.mpr
        ⟨{t}, Finset.mem_image_of_mem _ htT, Finset.singleton_subset_iff.mpr htA⟩
    · obtain ⟨t, -, hEq⟩ := Finset.mem_image.mp hEmpty
      exact (Finset.singleton_ne_empty t) hEq
  refine le_antisymm ((coveringDim_le_of_isNontrivialCover hCov₀).trans_eq hCard₀) ?_
  have hSetNe :
      {k : ℕ |
        ∃ 𝒢 : Finset (Finset X), IsNontrivialCover (hittingFamily T) 𝒢 ∧ 𝒢.card = k}.Nonempty :=
    ⟨T.card, 𝒢₀, hCov₀, hCard₀⟩
  obtain ⟨𝒢, h𝒢, hCard⟩ := Nat.sInf_mem hSetNe
  obtain ⟨hCov, hEmpty⟩ := isNontrivialCover_iff_empty_notMem.mp h𝒢
  have hSub : 𝒢₀ ⊆ 𝒢 := fun S hS ↦ by
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hS
    have htMem : ({t} : Finset X) ∈ hittingFamily T :=
      mem_hittingFamily_iff.mpr ⟨t, htT, Finset.mem_singleton_self t⟩
    obtain ⟨U, hU, hUt⟩ := mem_upperClosureFamily_iff.mp (hCov htMem)
    rcases Finset.subset_singleton_iff.mp hUt with rfl | rfl
    · exact absurd hU hEmpty
    · exact hU
  rw [coveringDim_def, ← hCard, ← hCard₀]
  exact Finset.card_le_card hSub

end CoveringDimensionGeneral

section CoveringDimensionFinite
variable {X : Type*} [Fintype X] {ℱ : Set (Finset X)}

/-- For every nontrivial upper set $\mathcal{F}$, its minimal-element family
`BooleanFunction.minimalElements` is a nontrivial cover of $\mathcal{F}$. -/
theorem isNontrivialCover_minimalElements (hℱ : IsNontrivialUpperSet ℱ) :
    IsNontrivialCover ℱ (minimalElements ℱ) := by
  rw [isNontrivialCover_def, upperClosureFamily_minimalElements hℱ.isUpperSet]
  exact ⟨subset_rfl, hℱ.ne_univ⟩

/-- Every nontrivial upper set $\mathcal{F}$ admits a nontrivial cover of cardinality equal to
$\mathrm{dim}(\mathcal{F})$. -/
theorem exists_isNontrivialCover_card_eq_coveringDim (hℱ : IsNontrivialUpperSet ℱ) :
    ∃ 𝒢 : Finset (Finset X), IsNontrivialCover ℱ 𝒢 ∧ 𝒢.card = coveringDim ℱ := by
  have hSetNe :
      {k : ℕ | ∃ 𝒢 : Finset (Finset X), IsNontrivialCover ℱ 𝒢 ∧ 𝒢.card = k}.Nonempty :=
    ⟨(minimalElements ℱ).card, minimalElements ℱ, isNontrivialCover_minimalElements hℱ, rfl⟩
  exact Nat.sInf_mem hSetNe

/-- Every nontrivial upper set $\mathcal{F}$ has covering dimension at least $1$. -/
theorem one_le_coveringDim (hℱ : IsNontrivialUpperSet ℱ) : 1 ≤ coveringDim ℱ := by
  obtain ⟨𝒢, h𝒢, hCard⟩ := exists_isNontrivialCover_card_eq_coveringDim hℱ
  obtain ⟨S, hS, -⟩ := mem_upperClosureFamily_iff.mp (h𝒢.1 hℱ.univ_mem)
  exact hCard ▸ Finset.card_pos.mpr ⟨S, hS⟩

/-- Every nontrivial upper set $\mathcal{F}$ has strictly positive covering dimension. -/
lemma coveringDim_pos (hℱ : IsNontrivialUpperSet ℱ) : 0 < coveringDim ℱ := one_le_coveringDim hℱ

/-- The covering dimension of a nontrivial upper set $\mathcal{F}$ is at most the number of minimal
elements of $\mathcal{F}$. -/
theorem coveringDim_le_card_minimalElements (hℱ : IsNontrivialUpperSet ℱ) :
    coveringDim ℱ ≤ (minimalElements ℱ).card :=
  coveringDim_le_of_isNontrivialCover (isNontrivialCover_minimalElements hℱ)

/-- A nontrivial upper set $\mathcal{F}$ has covering dimension $1$ if and only if $\mathcal{F}$ is
contained in the principal upper set generated by some nonempty subset $S \subseteq X$. -/
theorem coveringDim_eq_one_iff_exists_singleton_cover (hℱ : IsNontrivialUpperSet ℱ) :
    coveringDim ℱ = 1 ↔ ∃ S : Finset X, S.Nonempty ∧ ℱ ⊆ principalUpper S := by
  refine ⟨fun hDim ↦ ?_, fun ⟨S, hS, hSub⟩ ↦ ?_⟩
  · obtain ⟨𝒢, h𝒢, hCard⟩ := exists_isNontrivialCover_card_eq_coveringDim hℱ
    obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp (hCard.trans hDim)
    obtain ⟨hCov, hEmpty⟩ := isNontrivialCover_iff_empty_notMem.mp h𝒢
    have hSNe : S.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hEq ↦ hEmpty (hEq ▸ Finset.mem_singleton_self _)
    refine ⟨S, hSNe, fun A hA ↦ ?_⟩
    obtain ⟨T, hT, hTA⟩ := mem_upperClosureFamily_iff.mp (hCov hA)
    exact mem_principalUpper_iff.mpr ((Finset.mem_singleton.mp hT) ▸ hTA)
  · refine le_antisymm ?_ (one_le_coveringDim hℱ)
    refine (coveringDim_le_of_isNontrivialCover ?_).trans_eq (Finset.card_singleton S)
    rw [isNontrivialCover_iff_empty_notMem]
    exact ⟨fun A hA ↦ mem_upperClosureFamily_iff.mpr
      ⟨S, Finset.mem_singleton_self S, mem_principalUpper_iff.mp (hSub hA)⟩,
      fun hMem ↦ hS.ne_empty (Finset.mem_singleton.mp hMem).symm⟩

/-- A nontrivial upper set $\mathcal{F}$ has covering dimension $1$ if and only if its minimal
elements have a common element $x \in X$. -/
theorem coveringDim_eq_one_iff_exists_mem_forall_minimalElements
    (hℱ : IsNontrivialUpperSet ℱ) :
    coveringDim ℱ = 1 ↔ ∃ x : X, ∀ M ∈ minimalElements ℱ, x ∈ M := by
  rw [coveringDim_eq_one_iff_exists_singleton_cover hℱ]
  refine ⟨fun ⟨S, ⟨x, hxS⟩, hSub⟩ ↦ ⟨x, fun M hM ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · exact mem_principalUpper_iff.mp (hSub (mem_minimalElements_iff.mp hM).1) hxS
  · refine ⟨{x}, Finset.singleton_nonempty x, fun A hA ↦ ?_⟩
    have hMem : A ∈ upperClosureFamily (minimalElements ℱ) := by
      rwa [upperClosureFamily_minimalElements hℱ.isUpperSet]
    obtain ⟨M, hM, hMA⟩ := mem_upperClosureFamily_iff.mp hMem
    exact mem_principalUpper_iff.mpr (Finset.singleton_subset_iff.mpr (hMA (hx M hM)))

/-- A nontrivial upper set $\mathcal{F}$ has covering dimension at least $2$ if and only if the
intersection of all its minimal elements is empty. -/
theorem two_le_coveringDim_iff_forall_exists_notMem_minimalElements
    (hℱ : IsNontrivialUpperSet ℱ) :
    2 ≤ coveringDim ℱ ↔ ∀ x : X, ∃ M ∈ minimalElements ℱ, x ∉ M := by
  have hOne : 1 ≤ coveringDim ℱ := one_le_coveringDim hℱ
  rw [show (2 ≤ coveringDim ℱ ↔ coveringDim ℱ ≠ 1) by omega, Ne,
    coveringDim_eq_one_iff_exists_mem_forall_minimalElements hℱ]
  push Not; rfl

end CoveringDimensionFinite

/-! ### Expectation Threshold Estimates via Covering Dimension -/

section ExpectationThresholdBounds
variable {X : Type*} [Fintype X] {ℱ : Set (Finset X)}

/-- Lower bound on the expectation threshold from the covering dimension:
$(2\,\mathrm{dim}(\mathcal{F}))^{-1} \le q(\mathcal{F})$ for every nontrivial upper set
$\mathcal{F} \subseteq \mathcal{P}(X)$. -/
theorem inv_two_mul_coveringDim_le_expectationThreshold (hℱ : IsNontrivialUpperSet ℱ) :
    (2 * (coveringDim ℱ : ℝ))⁻¹ ≤ expectationThreshold ℱ := by
  obtain ⟨𝒢, h𝒢, hCard⟩ := exists_isNontrivialCover_card_eq_coveringDim hℱ
  obtain ⟨hCov, hEmpty⟩ := isNontrivialCover_iff_empty_notMem.mp h𝒢
  have hDimGe : (1 : ℝ) ≤ (coveringDim ℱ : ℝ) := by exact_mod_cast one_le_coveringDim hℱ
  let p₀ : ℝ := (2 * (coveringDim ℱ : ℝ))⁻¹
  have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  refine le_expectationThreshold_of_isPSmall hp₀Icc ((isPSmall_def p₀ ℱ).mpr ⟨𝒢, hCov, ?_⟩)
  calc ∑ S ∈ 𝒢, p₀ ^ S.card
      ≤ ∑ _S ∈ 𝒢, p₀ := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hSNe : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hEq ↦ hEmpty (hEq ▸ hS)
        exact (pow_le_pow_of_le_one hp₀Icc.1 hp₀Icc.2 hSNe.card_pos).trans_eq (pow_one p₀)
    _ = (coveringDim ℱ : ℝ) * p₀ := by
        rw [Finset.sum_const, nsmul_eq_mul, hCard]
    _ = 1 / 2 := by
        dsimp only [p₀]
        field_simp

/-- Upper bound on the expectation threshold from the covering dimension:
$q(\mathcal{F}) \le (2\,\mathrm{dim}(\mathcal{F}))^{-1/\ell(\mathcal{F})}$ for every nontrivial
upper set $\mathcal{F} \subseteq \mathcal{P}(X)$. -/
theorem expectationThreshold_le_two_mul_coveringDim_rpow_neg_inv_ellParam
    (hℱ : IsNontrivialUpperSet ℱ) :
    expectationThreshold ℱ ≤ (2 * (coveringDim ℱ : ℝ)) ^ (-(1 / (ellParam ℱ : ℝ))) := by
  classical
  set q : ℝ := expectationThreshold ℱ
  obtain ⟨hqIcc, hqSmall⟩ := (isGreatest_expectationThreshold hℱ).1
  obtain ⟨𝒢, hCov, hSum⟩ := (isPSmall_def q ℱ).mp hqSmall
  let 𝒢' : Finset (Finset X) := 𝒢.filter fun S ↦ ∃ M ∈ minimalElements ℱ, S ⊆ M
  have hCov' : ℱ ⊆ upperClosureFamily 𝒢' := fun A hA ↦ by
    have hAMin : A ∈ upperClosureFamily (minimalElements ℱ) := by
      rwa [upperClosureFamily_minimalElements hℱ.isUpperSet]
    obtain ⟨M, hM, hMA⟩ := mem_upperClosureFamily_iff.mp hAMin
    obtain ⟨S, hS, hSM⟩ := mem_upperClosureFamily_iff.mp (hCov (mem_minimalElements_iff.mp hM).1)
    exact mem_upperClosureFamily_iff.mpr
      ⟨S, Finset.mem_filter.mpr ⟨hS, M, hM, hSM⟩, hSM.trans hMA⟩
  have hEmpty' : (∅ : Finset X) ∉ 𝒢' := fun hMem ↦ by
    have hMem𝒢 : (∅ : Finset X) ∈ 𝒢 := (Finset.mem_filter.mp hMem).1
    have hOneLe : (1 : ℝ) ≤ ∑ S ∈ 𝒢, q ^ S.card := by
      simpa using Finset.single_le_sum (f := fun S : Finset X ↦ q ^ S.card)
        (fun S _ ↦ pow_nonneg hqIcc.1 S.card) hMem𝒢
    linarith
  have hDimLe : (coveringDim ℱ : ℝ) ≤ (𝒢'.card : ℝ) := by
    exact_mod_cast coveringDim_le_of_isNontrivialCover
      (isNontrivialCover_iff_empty_notMem.mpr ⟨hCov', hEmpty'⟩)
  have hCardBound : ∀ S ∈ 𝒢', S.card ≤ ellParam ℱ := fun S hS ↦ by
    obtain ⟨_, M, hM, hSM⟩ := Finset.mem_filter.mp hS
    calc S.card ≤ M.card := Finset.card_le_card hSM
      _ ≤ maxMinimalCard ℱ := by
          rw [maxMinimalCard_def]
          exact Finset.le_sup (f := Finset.card) hM
      _ ≤ ellParam ℱ := by
          rw [ellParam_def]
          exact le_max_left _ _
  have hProdLe : (coveringDim ℱ : ℝ) * q ^ ellParam ℱ ≤ 1 / 2 := calc
    (coveringDim ℱ : ℝ) * q ^ ellParam ℱ
        ≤ (𝒢'.card : ℝ) * q ^ ellParam ℱ :=
          mul_le_mul_of_nonneg_right hDimLe (pow_nonneg hqIcc.1 _)
    _ = ∑ _S ∈ 𝒢', q ^ ellParam ℱ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ 𝒢', q ^ S.card :=
          Finset.sum_le_sum fun S hS ↦ pow_le_pow_of_le_one hqIcc.1 hqIcc.2 (hCardBound S hS)
    _ ≤ ∑ S ∈ 𝒢, q ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun S _ _ ↦ pow_nonneg hqIcc.1 S.card
    _ ≤ 1 / 2 := hSum
  have hTwoDimPos : (0 : ℝ) < 2 * (coveringDim ℱ : ℝ) := by
    have hDimPos : 0 < coveringDim ℱ := coveringDim_pos hℱ
    positivity
  have hPowLe : q ^ ellParam ℱ ≤ (2 * (coveringDim ℱ : ℝ))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hTwoDimPos]
    linarith
  have hEllPos : (0 : ℝ) < (ellParam ℱ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) (two_le_ellParam ℱ)
  have hRpow := Real.rpow_le_rpow (pow_nonneg hqIcc.1 (ellParam ℱ)) hPowLe
    (by positivity : (0 : ℝ) ≤ 1 / (ellParam ℱ : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hqIcc.1,
    mul_one_div_cancel hEllPos.ne', Real.rpow_one,
    Real.inv_rpow hTwoDimPos.le, ← Real.rpow_neg hTwoDimPos.le] at hRpow
  exact hRpow

/-- Two-sided estimate on the expectation threshold via the covering dimension:
$(2\,\mathrm{dim}(\mathcal{F}))^{-1} \le q(\mathcal{F}) \le
(2\,\mathrm{dim}(\mathcal{F}))^{-1/\ell(\mathcal{F})}$ for every nontrivial upper set
$\mathcal{F} \subseteq \mathcal{P}(X)$. -/
theorem expectationThreshold_mem_Icc_coveringDim (hℱ : IsNontrivialUpperSet ℱ) :
    (2 * (coveringDim ℱ : ℝ))⁻¹ ≤ expectationThreshold ℱ ∧
      expectationThreshold ℱ ≤ (2 * (coveringDim ℱ : ℝ)) ^ (-(1 / (ellParam ℱ : ℝ))) :=
  ⟨inv_two_mul_coveringDim_le_expectationThreshold hℱ,
    expectationThreshold_le_two_mul_coveringDim_rpow_neg_inv_ellParam hℱ⟩

/-- Reciprocal upper bound $1 / q(\mathcal{F}) \le 2\,\mathrm{dim}(\mathcal{F})$ for every
nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$. -/
theorem one_div_expectationThreshold_le_two_mul_coveringDim (hℱ : IsNontrivialUpperSet ℱ) :
    1 / expectationThreshold ℱ ≤ 2 * (coveringDim ℱ : ℝ) := by
  have hqPos : 0 < expectationThreshold ℱ := expectationThreshold_pos hℱ
  have hTwoDimPos : (0 : ℝ) < 2 * (coveringDim ℱ : ℝ) := by
    have hDimPos : 0 < coveringDim ℱ := coveringDim_pos hℱ
    positivity
  rw [div_le_iff₀ hqPos]
  have hLe := inv_two_mul_coveringDim_le_expectationThreshold hℱ
  have hMul := mul_le_mul_of_nonneg_left hLe hTwoDimPos.le
  rwa [mul_inv_cancel₀ hTwoDimPos.ne'] at hMul

/-- Reciprocal lower bound $(2\,\mathrm{dim}(\mathcal{F}))^{1/\ell(\mathcal{F})} \le
1 / q(\mathcal{F})$ for every nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$. -/
theorem rpow_inv_ellParam_two_mul_coveringDim_le_one_div_expectationThreshold
    (hℱ : IsNontrivialUpperSet ℱ) :
    (2 * (coveringDim ℱ : ℝ)) ^ (1 / (ellParam ℱ : ℝ)) ≤ 1 / expectationThreshold ℱ := by
  have hqPos : 0 < expectationThreshold ℱ := expectationThreshold_pos hℱ
  have hTwoDimPos : (0 : ℝ) < 2 * (coveringDim ℱ : ℝ) := by
    have hDimPos : 0 < coveringDim ℱ := coveringDim_pos hℱ
    positivity
  have hUpper := expectationThreshold_le_two_mul_coveringDim_rpow_neg_inv_ellParam hℱ
  rw [Real.rpow_neg hTwoDimPos.le, inv_eq_one_div] at hUpper
  have hRpowPos : 0 < (2 * (coveringDim ℱ : ℝ)) ^ (1 / (ellParam ℱ : ℝ)) :=
    Real.rpow_pos_of_pos hTwoDimPos _
  rw [le_div_iff₀ hqPos]
  linarith [(le_div_iff₀ hRpowPos).mp hUpper]

end ExpectationThresholdBounds

/-! ### Covering-Dimension Sufficient Conditions -/

section CoveringDimSufficiency

/-- If $K > 0$ and
$\mathrm{dim}(\mathcal{F}_n) > \frac{1}{2}(K \log_2 \ell(\mathcal{F}_n))^{\ell(\mathcal{F}_n)}$
for all sufficiently large $n$, then the Kahn–Kalai bounds with constant $K$ provide nontrivial
information for the sequence of nontrivial upper sets $\mathcal{F}_n$. -/
theorem providesNontrivialInfo_of_eventually_coveringDim_gt.{u} {K : ℝ} (hK : 0 < K)
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hDim : ∃ N : ℕ, ∀ n ≥ N,
      (1 / 2 : ℝ) * (K * Real.logb 2 (ellParam (ℱ n) : ℝ)) ^ ellParam (ℱ n) <
        (coveringDim (ℱ n) : ℝ)) :
    ProvidesNontrivialInfo K ℱ := by
  obtain ⟨N, hN⟩ := hDim
  rw [providesNontrivialInfo_def]
  refine ⟨N, fun n hn ↦ ?_⟩
  set ℓ : ℕ := ellParam (ℱ n)
  set L : ℝ := K * Real.logb 2 (ℓ : ℝ)
  have hLPos : 0 < L := mul_pos hK (logb_two_ellParam_pos (ℱ n))
  have hEllPos : (0 : ℝ) < (ℓ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) (two_le_ellParam (ℱ n))
  have hPowLt : L ^ ℓ < 2 * (coveringDim (ℱ n) : ℝ) := by linarith [hN n hn]
  have hRpowLt : L < (2 * (coveringDim (ℱ n) : ℝ)) ^ (1 / (ℓ : ℝ)) := by
    have hLt := Real.rpow_lt_rpow (pow_nonneg hLPos.le ℓ) hPowLt
      (by positivity : (0 : ℝ) < 1 / (ℓ : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hLPos.le,
      mul_one_div_cancel hEllPos.ne', Real.rpow_one] at hLt
  have hLtInv : L < 1 / expectationThreshold (ℱ n) :=
    hRpowLt.trans_le (rpow_inv_ellParam_two_mul_coveringDim_le_one_div_expectationThreshold (hℱ n))
  have hqPos : 0 < expectationThreshold (ℱ n) := expectationThreshold_pos (hℱ n)
  have hProdLt : L * expectationThreshold (ℱ n) < 1 := (lt_div_iff₀ hqPos).mp hLtInv
  rw [kahnKalaiBound_def]
  linarith [show K * expectationThreshold (ℱ n) * Real.logb 2 (ℓ : ℝ) =
    L * expectationThreshold (ℱ n) by dsimp only [L]; ring]

/-- For every universal Park–Pham constant $K$, if
$\mathrm{dim}(\mathcal{F}_n) > \frac{1}{2}(K \log_2 \ell(\mathcal{F}_n))^{\ell(\mathcal{F}_n)}$
for all sufficiently large $n$, then the Kahn–Kalai bounds provide nontrivial information for the
sequence of nontrivial upper sets $\mathcal{F}_n$. -/
theorem providesNontrivialInfo_of_isParkPhamConstant_of_eventually_coveringDim_gt.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hDim : ∃ N : ℕ, ∀ n ≥ N,
      (1 / 2 : ℝ) * (K * Real.logb 2 (ellParam (ℱ n) : ℝ)) ^ ellParam (ℱ n) <
        (coveringDim (ℱ n) : ℝ)) :
    ProvidesNontrivialInfo K ℱ :=
  providesNontrivialInfo_of_eventually_coveringDim_gt (pos_of_isParkPhamConstant hK) hℱ hDim

/-- For any sequence of nontrivial upper sets $\mathcal{F}_n$, if
$\log_2 \ell(\mathcal{F}_n) = o\bigl((2\,\mathrm{dim}(\mathcal{F}_n))^{1/\ell(\mathcal{F}_n)}\bigr)$
as $n \to \infty$, then $\log_2 \ell(\mathcal{F}_n) = o(1 / q(\mathcal{F}_n))$ as $n \to \infty$. -/
theorem logb_ellParam_isLittleO_inv_expectationThreshold_of_coveringDim.{u}
    {X : ℕ → Type u} [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hLittleO : Asymptotics.IsLittleO Filter.atTop
      (fun n ↦ Real.logb 2 (ellParam (ℱ n) : ℝ))
      (fun n ↦ (2 * (coveringDim (ℱ n) : ℝ)) ^ (1 / (ellParam (ℱ n) : ℝ)))) :
    Asymptotics.IsLittleO Filter.atTop
      (fun n ↦ Real.logb 2 (ellParam (ℱ n) : ℝ))
      (fun n ↦ 1 / expectationThreshold (ℱ n)) := by
  rw [Asymptotics.isLittleO_iff] at hLittleO ⊢
  intro c hc
  refine (hLittleO hc).mono fun n hn ↦ hn.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  have hTwoDimPos : (0 : ℝ) < 2 * (coveringDim (ℱ n) : ℝ) := by
    have hDimPos : 0 < coveringDim (ℱ n) := coveringDim_pos (hℱ n)
    positivity
  have hRpowNonneg : 0 ≤ (2 * (coveringDim (ℱ n) : ℝ)) ^ (1 / (ellParam (ℱ n) : ℝ)) :=
    Real.rpow_nonneg hTwoDimPos.le _
  have hLe := rpow_inv_ellParam_two_mul_coveringDim_le_one_div_expectationThreshold (hℱ n)
  rw [Real.norm_of_nonneg hRpowNonneg, Real.norm_of_nonneg (hRpowNonneg.trans hLe)]
  exact hLe

end CoveringDimSufficiency

/-! ### Divergence of Covering Dimension and Minimal-Element Count -/

section CoveringDimDivergence

/-- If $K > 0$, $\ell(\mathcal{F}_n) \to \infty$, and the Kahn–Kalai bounds with constant $K$
provide nontrivial information for a sequence of nontrivial upper sets $\mathcal{F}_n$, then
$\mathrm{dim}(\mathcal{F}_n) \to \infty$ as $n \to \infty$. -/
theorem tendsto_coveringDim_atTop_of_providesNontrivialInfo_of_pos.{u} {K : ℝ}
    (hK : 0 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) :
    Filter.Tendsto (fun n ↦ coveringDim (ℱ n)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  let m : ℕ := Nat.ceil ((2 * (B : ℝ)) / K) + 1
  have hEvInfo : ∀ᶠ n in Filter.atTop, kahnKalaiBound K (ℱ n) < 1 :=
    providesNontrivialInfo_iff_eventually.mp hInfo
  have hEvEll : ∀ᶠ n in Filter.atTop, 2 ^ m ≤ ellParam (ℱ n) :=
    Filter.tendsto_atTop.mp hEll (2 ^ m)
  refine (hEvInfo.and hEvEll).mono fun n ⟨hBound, hEllGe⟩ ↦ ?_
  have hLogGe : (m : ℝ) ≤ Real.logb 2 (ellParam (ℱ n) : ℝ) := by
    calc (m : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ m) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ Real.logb 2 (ellParam (ℱ n) : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast hEllGe)
  have hqPos : 0 < expectationThreshold (ℱ n) := expectationThreshold_pos (hℱ n)
  have hInvLe : 1 / expectationThreshold (ℱ n) ≤ 2 * (coveringDim (ℱ n) : ℝ) :=
    one_div_expectationThreshold_le_two_mul_coveringDim (hℱ n)
  have hKmLt : K * (m : ℝ) < 1 / expectationThreshold (ℱ n) := by
    rw [lt_div_iff₀ hqPos]
    have hLe : K * (m : ℝ) * expectationThreshold (ℱ n) ≤ kahnKalaiBound K (ℱ n) := by
      rw [kahnKalaiBound_def, show K * (m : ℝ) * expectationThreshold (ℱ n) =
        K * expectationThreshold (ℱ n) * (m : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hLogGe (mul_nonneg hK.le hqPos.le)
    exact hLe.trans_lt hBound
  have hCeil : (2 * (B : ℝ)) / K < (m : ℝ) := by
    have hLe : (2 * (B : ℝ)) / K ≤ (Nat.ceil ((2 * (B : ℝ)) / K) : ℝ) := Nat.le_ceil _
    have hCast : (m : ℝ) = (Nat.ceil ((2 * (B : ℝ)) / K) : ℝ) + 1 := by
      dsimp only [m]; push_cast; rfl
    linarith
  have hTwoBLt : 2 * (B : ℝ) < K * (m : ℝ) := by linarith [(div_lt_iff₀ hK).mp hCeil]
  have hBLt : (B : ℝ) < (coveringDim (ℱ n) : ℝ) := by linarith
  exact (Nat.cast_lt.mp hBLt).le

/-- For every universal Park–Pham constant $K$, if $\ell(\mathcal{F}_n) \to \infty$ and the
Kahn–Kalai bounds provide nontrivial information for a sequence of nontrivial upper sets
$\mathcal{F}_n$, then $\mathrm{dim}(\mathcal{F}_n) \to \infty$ as $n \to \infty$. -/
theorem tendsto_coveringDim_atTop_of_providesNontrivialInfo.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) :
    Filter.Tendsto (fun n ↦ coveringDim (ℱ n)) Filter.atTop Filter.atTop :=
  tendsto_coveringDim_atTop_of_providesNontrivialInfo_of_pos
    (pos_of_isParkPhamConstant hK) hℱ hEll hInfo

/-- If $K > 0$, $\ell(\mathcal{F}_n) \to \infty$, and the Kahn–Kalai bounds with constant $K$
provide nontrivial information for a sequence of nontrivial upper sets $\mathcal{F}_n$, then the
number of minimal elements $|(\mathcal{F}_n)_0|$ diverges to $\infty$ as $n \to \infty$. -/
theorem tendsto_card_minimalElements_atTop_of_providesNontrivialInfo_of_pos.{u} {K : ℝ}
    (hK : 0 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) :
    Filter.Tendsto (fun n ↦ (minimalElements (ℱ n)).card) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun n ↦ coveringDim_le_card_minimalElements (hℱ n))
    (tendsto_coveringDim_atTop_of_providesNontrivialInfo_of_pos hK hℱ hEll hInfo)

/-- For every universal Park–Pham constant $K$, if $\ell(\mathcal{F}_n) \to \infty$ and the
Kahn–Kalai bounds provide nontrivial information for a sequence of nontrivial upper sets
$\mathcal{F}_n$, then the number of minimal elements $|(\mathcal{F}_n)_0|$ diverges to $\infty$ as
$n \to \infty$. -/
theorem tendsto_card_minimalElements_atTop_of_providesNontrivialInfo.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) :
    Filter.Tendsto (fun n ↦ (minimalElements (ℱ n)).card) Filter.atTop Filter.atTop :=
  tendsto_card_minimalElements_atTop_of_providesNontrivialInfo_of_pos
    (pos_of_isParkPhamConstant hK) hℱ hEll hInfo

end CoveringDimDivergence

/-! ### Lattice-Theoretic Elementary Symmetric Polynomials and Covering-Dimension Bounds -/

section LatticeElemSymm

/-- Ellis's $k$-th lattice-theoretic elementary symmetric polynomial
$\sigma_k(\mathcal{A}) := \bigsqcup_{\mathcal{I} \subseteq \mathcal{A},\, |\mathcal{I}| = k}
\bigsqcap_{a \in \mathcal{I}} a$ of a finite subset $\mathcal{A}$ in a bounded lattice $L$. -/
def latticeElemSymm {L : Type*} [Lattice L] [BoundedOrder L] (𝒜 : Finset L) (k : ℕ) : L :=
  (𝒜.powersetCard k).sup fun ℐ ↦ ℐ.inf id
/-- Definitional unfolding of `BooleanFunction.latticeElemSymm`. -/
lemma latticeElemSymm_def {L : Type*} [Lattice L] [BoundedOrder L] (𝒜 : Finset L) (k : ℕ) :
    latticeElemSymm 𝒜 k = (𝒜.powersetCard k).sup fun ℐ ↦ ℐ.inf id := rfl
@[simp, grind =] lemma latticeElemSymm_zero {L : Type*} [Lattice L] [BoundedOrder L]
    (𝒜 : Finset L) : latticeElemSymm 𝒜 0 = ⊤ := by
  rw [latticeElemSymm_def, Finset.powersetCard_zero, Finset.sup_singleton, Finset.inf_empty]
/-- For $k > |\mathcal{A}|$, the $k$-th lattice elementary symmetric polynomial evaluates to
$\bot$. -/
lemma latticeElemSymm_of_card_lt {L : Type*} [Lattice L] [BoundedOrder L] {𝒜 : Finset L}
    {k : ℕ} (hk : 𝒜.card < k) : latticeElemSymm 𝒜 k = ⊥ := by
  rw [latticeElemSymm_def, Finset.powersetCard_eq_empty.mpr hk, Finset.sup_empty]
/-- At $k = |\mathcal{A}|$, $\sigma_{|\mathcal{A}|}(\mathcal{A})$ equals the full meet
$\bigsqcap_{a \in \mathcal{A}} a$. -/
lemma latticeElemSymm_card {L : Type*} [Lattice L] [BoundedOrder L] (𝒜 : Finset L) :
    latticeElemSymm 𝒜 𝒜.card = 𝒜.inf id := by
  rw [latticeElemSymm_def, Finset.powersetCard_self, Finset.sup_singleton]

/-- Antitonicity of `BooleanFunction.latticeElemSymm` in the degree $k$: if $k_1 \le k_2$, then
$\sigma_{k_2}(\mathcal{A}) \le \sigma_{k_1}(\mathcal{A})$. -/
theorem latticeElemSymm_anti_deg {L : Type*} [Lattice L] [BoundedOrder L] (𝒜 : Finset L)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : latticeElemSymm 𝒜 k₂ ≤ latticeElemSymm 𝒜 k₁ := by
  rw [latticeElemSymm_def, latticeElemSymm_def]
  refine Finset.sup_le fun ℐ₂ hℐ₂ ↦ ?_
  obtain ⟨hSub₂, hCard₂⟩ := Finset.mem_powersetCard.mp hℐ₂
  obtain ⟨ℐ₁, hSub₁₂, hCard₁⟩ := Finset.exists_subset_card_eq (hCard₂ ▸ hk)
  have hMem₁ : ℐ₁ ∈ 𝒜.powersetCard k₁ :=
    Finset.mem_powersetCard.mpr ⟨hSub₁₂.trans hSub₂, hCard₁⟩
  exact (Finset.inf_mono hSub₁₂).trans (Finset.le_sup (f := fun ℐ ↦ ℐ.inf id) hMem₁)

/-- Specialization of the $k$-th lattice-theoretic elementary symmetric polynomial to finite set
families $\mathcal{A} \subseteq \mathcal{P}(X)$:
$\sigma_k(\mathcal{A}) = \bigcup_{\mathcal{I} \subseteq \mathcal{A},\, |\mathcal{I}| = k}
\bigcap_{S \in \mathcal{I}} S$. -/
def finsetElemSymm {X : Type*} [Fintype X] (𝒜 : Finset (Finset X)) (k : ℕ) : Finset X :=
  by classical exact latticeElemSymm 𝒜 k
/-- Under `[DecidableEq X]`, `BooleanFunction.finsetElemSymm` coincides with
`BooleanFunction.latticeElemSymm`. -/
lemma finsetElemSymm_def {X : Type*} [Fintype X] [DecidableEq X]
    (𝒜 : Finset (Finset X)) (k : ℕ) :
    finsetElemSymm 𝒜 k = latticeElemSymm 𝒜 k := by
  simp only [finsetElemSymm]; convert rfl
@[simp, grind =] lemma mem_finsetElemSymm_iff {X : Type*} [Fintype X]
    {𝒜 : Finset (Finset X)} {k : ℕ} {x : X} :
    x ∈ finsetElemSymm 𝒜 k ↔ ∃ ℐ ⊆ 𝒜, ℐ.card = k ∧ ∀ S ∈ ℐ, x ∈ S := by
  classical
  rw [finsetElemSymm_def, latticeElemSymm_def, Finset.mem_sup]
  simp only [Finset.mem_powersetCard, Finset.mem_inf, id_eq, and_assoc]
@[simp, grind =] lemma finsetElemSymm_zero {X : Type*} [Fintype X] (𝒜 : Finset (Finset X)) :
    finsetElemSymm 𝒜 0 = Finset.univ := by
  classical rw [finsetElemSymm_def, latticeElemSymm_zero]; rfl
/-- For $k > |\mathcal{A}|$, $\sigma_k(\mathcal{A}) = \emptyset$. -/
lemma finsetElemSymm_eq_empty_of_card_lt {X : Type*} [Fintype X] {𝒜 : Finset (Finset X)}
    {k : ℕ} (hk : 𝒜.card < k) : finsetElemSymm 𝒜 k = ∅ := by
  classical rw [finsetElemSymm_def, latticeElemSymm_of_card_lt hk]; rfl
/-- Antitonicity of `BooleanFunction.finsetElemSymm` in the degree $k$: if $k_1 \le k_2$, then
$\sigma_{k_2}(\mathcal{A}) \subseteq \sigma_{k_1}(\mathcal{A})$. -/
theorem finsetElemSymm_subset_of_le {X : Type*} [Fintype X] (𝒜 : Finset (Finset X))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : finsetElemSymm 𝒜 k₂ ⊆ finsetElemSymm 𝒜 k₁ := by
  classical rw [finsetElemSymm_def, finsetElemSymm_def]; exact latticeElemSymm_anti_deg 𝒜 hk

/-- For every nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$, the degree-$1$
elementary symmetric union $\sigma_1(\mathcal{F}_0) = \bigcup_{S \in \mathcal{F}_0} S$ of its
minimal elements is nonempty. -/
theorem finsetElemSymm_one_nonempty {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) :
    (finsetElemSymm (minimalElements ℱ) 1).Nonempty := by
  have hUnivMem : (Finset.univ : Finset X) ∈ upperClosureFamily (minimalElements ℱ) := by
    rw [upperClosureFamily_minimalElements hℱ.isUpperSet]
    exact hℱ.univ_mem
  obtain ⟨M, hM, -⟩ := mem_upperClosureFamily_iff.mp hUnivMem
  have hMNe : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hEq ↦
    hℱ.empty_notMem (hEq ▸ (mem_minimalElements_iff.mp hM).1)
  obtain ⟨x, hxM⟩ := hMNe
  refine ⟨x, mem_finsetElemSymm_iff.mpr ⟨{M}, Finset.singleton_subset_iff.mpr hM,
    Finset.card_singleton M, fun S hS ↦ (Finset.mem_singleton.mp hS) ▸ hxM⟩⟩

private lemma coveringDim_le_card_minimalElements_add_one_sub_of_nonempty {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) {m : ℕ} (hm1 : 1 ≤ m)
    (hNe : (finsetElemSymm (minimalElements ℱ) m).Nonempty) :
    coveringDim ℱ ≤ (minimalElements ℱ).card + 1 - m := by
  classical
  obtain ⟨x, hx⟩ := hNe
  obtain ⟨ℐ, hℐSub, hCard, hxℐ⟩ := mem_finsetElemSymm_iff.mp hx
  have hℐNe : ℐ.Nonempty := Finset.card_pos.mp (hm1.trans_eq hCard.symm)
  let T : Finset X := ℐ.inf' hℐNe id
  have hxT : x ∈ T := (Finset.mem_inf' hℐNe).mpr fun S hS ↦ hxℐ S hS
  let 𝒢 : Finset (Finset X) := insert T (minimalElements ℱ \ ℐ)
  have hCov : IsNontrivialCover ℱ 𝒢 := by
    rw [isNontrivialCover_iff_empty_notMem]
    refine ⟨fun A hA ↦ ?_, fun hEmpty ↦ ?_⟩
    · have hAMin : A ∈ upperClosureFamily (minimalElements ℱ) := by
        rwa [upperClosureFamily_minimalElements hℱ.isUpperSet]
      obtain ⟨M, hM, hMA⟩ := mem_upperClosureFamily_iff.mp hAMin
      by_cases hMℐ : M ∈ ℐ
      · refine mem_upperClosureFamily_iff.mpr ⟨T, Finset.mem_insert_self _ _, ?_⟩
        exact (Finset.inf'_le id hMℐ).trans hMA
      · refine mem_upperClosureFamily_iff.mpr
          ⟨M, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hM, hMℐ⟩), hMA⟩
    · rcases Finset.mem_insert.mp hEmpty with hEq | hRest
      · exact Finset.notMem_empty x (hEq ▸ hxT)
      · exact hℱ.empty_notMem ((mem_minimalElements_iff.mp (Finset.mem_sdiff.mp hRest).1).1)
  have hCardAdd : (minimalElements ℱ \ ℐ).card + m = (minimalElements ℱ).card := by
    rw [← hCard, Finset.card_sdiff_add_card_eq_card hℐSub]
  have hCard𝒢 : 𝒢.card ≤ (minimalElements ℱ).card + 1 - m := by
    have hIns : 𝒢.card ≤ (minimalElements ℱ \ ℐ).card + 1 := Finset.card_insert_le _ _
    omega
  exact (coveringDim_le_of_isNontrivialCover hCov).trans hCard𝒢

/-- For a nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$ and any integer
$1 \le m \le |\mathcal{F}_0|$, if $\mathrm{dim}(\mathcal{F}) > |\mathcal{F}_0| - m + 1$, then
$\sigma_m(\mathcal{F}_0) = \emptyset$. -/
theorem finsetElemSymm_minimalElements_eq_empty_of_coveringDim_gt {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ (minimalElements ℱ).card)
    (hDim : (minimalElements ℱ).card - m + 1 < coveringDim ℱ) :
    finsetElemSymm (minimalElements ℱ) m = ∅ := by
  by_contra hNeEmpty
  have hLe := coveringDim_le_card_minimalElements_add_one_sub_of_nonempty hℱ hm1
    (Finset.nonempty_iff_ne_empty.mpr hNeEmpty)
  rw [Nat.sub_add_comm hm2] at hLe; exact not_lt_of_ge hLe hDim

/-- If a nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$ has covering dimension at
least $3$, then the intersection of every all-but-one subcollection of $\mathcal{F}_0$ is empty
($\sigma_{|\mathcal{F}_0| - 1}(\mathcal{F}_0) = \emptyset$). -/
theorem finsetElemSymm_sub_one_eq_empty_of_three_le_coveringDim {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) (hDim : 3 ≤ coveringDim ℱ) :
    finsetElemSymm (minimalElements ℱ) ((minimalElements ℱ).card - 1) = ∅ := by
  have hCardGe : 3 ≤ (minimalElements ℱ).card :=
    hDim.trans (coveringDim_le_card_minimalElements hℱ)
  exact finsetElemSymm_minimalElements_eq_empty_of_coveringDim_gt hℱ (by omega)
    (Nat.sub_le _ _) (by omega)

/-- The maximum degree $m \in \{1, \dots, |\mathcal{F}_0|\}$ for which the elementary symmetric
subset $\sigma_m(\mathcal{F}_0)$ of the minimal elements of $\mathcal{F}$ is nonempty. -/
def maxNonemptyElemSymmDeg {X : Type*} [Fintype X] (ℱ : Set (Finset X)) : ℕ :=
  ((Finset.Icc 1 (minimalElements ℱ).card).filter fun m ↦
    (finsetElemSymm (minimalElements ℱ) m).Nonempty).sup id
/-- Definitional unfolding of `BooleanFunction.maxNonemptyElemSymmDeg`. -/
lemma maxNonemptyElemSymmDeg_def {X : Type*} [Fintype X] (ℱ : Set (Finset X)) :
    maxNonemptyElemSymmDeg ℱ =
      ((Finset.Icc 1 (minimalElements ℱ).card).filter fun m ↦
        (finsetElemSymm (minimalElements ℱ) m).Nonempty).sup id := rfl

/-- For every nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$,
`BooleanFunction.maxNonemptyElemSymmDeg` is the greatest integer $m$ satisfying
$1 \le m \le |\mathcal{F}_0|$ and $\sigma_m(\mathcal{F}_0) \ne \emptyset$. -/
theorem isGreatest_maxNonemptyElemSymmDeg {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) :
    IsGreatest
      {m : ℕ | 1 ≤ m ∧ m ≤ (minimalElements ℱ).card ∧
        (finsetElemSymm (minimalElements ℱ) m).Nonempty}
      (maxNonemptyElemSymmDeg ℱ) := by
  let S : Finset ℕ := (Finset.Icc 1 (minimalElements ℱ).card).filter fun m ↦
    (finsetElemSymm (minimalElements ℱ) m).Nonempty
  have hOneMem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨le_rfl, (one_le_coveringDim hℱ).trans (coveringDim_le_card_minimalElements hℱ)⟩,
    finsetElemSymm_one_nonempty hℱ⟩
  obtain ⟨m₀, hm₀Mem, hm₀Eq⟩ := Finset.exists_mem_eq_sup S ⟨1, hOneMem⟩ id
  have hSupMem : maxNonemptyElemSymmDeg ℱ ∈ S := by
    rw [maxNonemptyElemSymmDeg_def]; simpa only [S, id_eq] using hm₀Eq.symm ▸ hm₀Mem
  rw [Finset.mem_filter, Finset.mem_Icc] at hSupMem
  refine ⟨⟨hSupMem.1.1, hSupMem.1.2, hSupMem.2⟩, fun m hm ↦ ?_⟩
  rw [maxNonemptyElemSymmDeg_def]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩, hm.2.2⟩)

/-- Upper bound on the covering dimension of a nontrivial upper set $\mathcal{F}$ from the maximum
nonvanishing elementary symmetric degree of its minimal elements:
$\mathrm{dim}(\mathcal{F}) \le |\mathcal{F}_0| + 1 -
\max\{1 \le m \le |\mathcal{F}_0| \mid \sigma_m(\mathcal{F}_0) \ne \emptyset\}$. -/
theorem coveringDim_le_card_minimalElements_add_one_sub {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) :
    coveringDim ℱ ≤ (minimalElements ℱ).card + 1 - maxNonemptyElemSymmDeg ℱ := by
  obtain ⟨⟨hm1, hm2, hNe⟩, -⟩ := isGreatest_maxNonemptyElemSymmDeg hℱ
  by_contra hNotLe
  have hGt : (minimalElements ℱ).card - maxNonemptyElemSymmDeg ℱ + 1 < coveringDim ℱ := by
    rw [← Nat.sub_add_comm hm2]; omega
  exact hNe.ne_empty (finsetElemSymm_minimalElements_eq_empty_of_coveringDim_gt hℱ hm1 hm2 hGt)

end LatticeElemSymm

/-! ### Eventual Dispersion of Minimal Elements -/

section MinimalElementDispersion

/-- Strengthened non-truncated dispersion condition under $K > 0$: if
$\ell(\mathcal{F}_n) \to \infty$ and `BooleanFunction.ProvidesNontrivialInfo` holds at $K$, then
for every fixed $t \in \mathbb{N}$ there exists $N$ such that for all $n \ge N$,
$t < |(\mathcal{F}_n)_0|$ and every subcollection of $|(\mathcal{F}_n)_0| - t$ minimal elements of
$\mathcal{F}_n$ has empty intersection. -/
theorem eventually_lt_card_and_finsetElemSymm_sub_eq_empty_of_pos.{u} {K : ℝ}
    (hK : 0 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      t < (minimalElements (ℱ n)).card ∧
        finsetElemSymm (minimalElements (ℱ n)) ((minimalElements (ℱ n)).card - t) = ∅ := by
  have hTendsto := tendsto_coveringDim_atTop_of_providesNontrivialInfo_of_pos hK hℱ hEll hInfo
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hTendsto (t + 2))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hDimGe : t + 2 ≤ coveringDim (ℱ n) := hN n hn
  have hCardGe : t + 2 ≤ (minimalElements (ℱ n)).card :=
    hDimGe.trans (coveringDim_le_card_minimalElements (hℱ n))
  refine ⟨by omega, ?_⟩
  refine finsetElemSymm_minimalElements_eq_empty_of_coveringDim_gt (hℱ n) (by omega)
    (Nat.sub_le _ _) ?_
  omega

/-- Strengthened non-truncated dispersion condition for any universal Park–Pham constant $K$: if
$\ell(\mathcal{F}_n) \to \infty$ and `BooleanFunction.ProvidesNontrivialInfo` holds at $K$, then
for every fixed $t \in \mathbb{N}$ there exists $N$ such that for all $n \ge N$,
$t < |(\mathcal{F}_n)_0|$ and $\sigma_{|(\mathcal{F}_n)_0| - t}((\mathcal{F}_n)_0) = \emptyset$. -/
theorem eventually_lt_card_and_finsetElemSymm_sub_eq_empty.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      t < (minimalElements (ℱ n)).card ∧
        finsetElemSymm (minimalElements (ℱ n)) ((minimalElements (ℱ n)).card - t) = ∅ :=
  eventually_lt_card_and_finsetElemSymm_sub_eq_empty_of_pos
    (pos_of_isParkPhamConstant hK) hℱ hEll hInfo t

/-- Necessary dispersion condition under $K > 0$: if $\ell(\mathcal{F}_n) \to \infty$ and the
Kahn–Kalai bounds with constant $K$ provide nontrivial information for a sequence of nontrivial
upper sets $\mathcal{F}_n$, then for every $t \in \mathbb{N}$ there exists $N$ such that
$\sigma_{|(\mathcal{F}_n)_0| - t}((\mathcal{F}_n)_0) = \emptyset$ for all $n \ge N$. -/
theorem eventually_finsetElemSymm_minimalElements_sub_eq_empty_of_pos.{u} {K : ℝ}
    (hK : 0 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      finsetElemSymm (minimalElements (ℱ n)) ((minimalElements (ℱ n)).card - t) = ∅ := by
  obtain ⟨N, hN⟩ := eventually_lt_card_and_finsetElemSymm_sub_eq_empty_of_pos hK hℱ hEll hInfo t
  exact ⟨N, fun n hn ↦ (hN n hn).2⟩

/-- Necessary dispersion condition for any universal Park–Pham constant $K$: if
$\ell(\mathcal{F}_n) \to \infty$ and `ProvidesNontrivialInfo K` holds for nontrivial upper sets
$\mathcal{F}_n$, then for every $t \in \mathbb{N}$ there exists $N$ such that
$\sigma_{|(\mathcal{F}_n)_0| - t}((\mathcal{F}_n)_0) = \emptyset$ for all $n \ge N$. -/
theorem eventually_finsetElemSymm_minimalElements_sub_eq_empty.{u} {K : ℝ}
    (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop)
    (hInfo : ProvidesNontrivialInfo K ℱ) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      finsetElemSymm (minimalElements (ℱ n)) ((minimalElements (ℱ n)).card - t) = ∅ :=
  eventually_finsetElemSymm_minimalElements_sub_eq_empty_of_pos
    (pos_of_isParkPhamConstant hK) hℱ hEll hInfo t

/-- Contrapositive obstruction under $K > 0$: if $\ell(\mathcal{F}_n) \to \infty$ and for some
$t \in \mathbb{N}$ the sets $\sigma_{|(\mathcal{F}_n)_0| - t}((\mathcal{F}_n)_0)$ do not eventually
vanish, then the Kahn–Kalai bounds with constant $K$ do not provide nontrivial information. -/
theorem not_providesNontrivialInfo_of_not_eventually_finsetElemSymm_sub_eq_empty_of_pos.{u}
    {K : ℝ} (hK : 0 < K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop) {t : ℕ}
    (hNot : ¬ ∃ N : ℕ, ∀ n ≥ N,
      finsetElemSymm (minimalElements (ℱ n)) ((minimalElements (ℱ n)).card - t) = ∅) :
    ¬ ProvidesNontrivialInfo K ℱ :=
  fun hInfo ↦
    hNot (eventually_finsetElemSymm_minimalElements_sub_eq_empty_of_pos hK hℱ hEll hInfo t)

/-- Contrapositive obstruction for any universal Park–Pham constant $K$: if
$\ell(\mathcal{F}_n) \to \infty$ and for some $t \in \mathbb{N}$ the sets
$\sigma_{|(\mathcal{F}_n)_0| - t}((\mathcal{F}_n)_0)$ do not eventually vanish, then the
Kahn–Kalai bounds do not provide nontrivial information. -/
theorem not_providesNontrivialInfo_of_not_eventually_finsetElemSymm_sub_eq_empty.{u}
    {K : ℝ} (hK : IsParkPhamConstant.{u} K) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop) {t : ℕ}
    (hNot : ¬ ∃ N : ℕ, ∀ n ≥ N,
      finsetElemSymm (minimalElements (ℱ n)) ((minimalElements (ℱ n)).card - t) = ∅) :
    ¬ ProvidesNontrivialInfo K ℱ :=
  fun hInfo ↦ hNot (eventually_finsetElemSymm_minimalElements_sub_eq_empty hK hℱ hEll hInfo t)

end MinimalElementDispersion

/-! ### Sharpness and Non-Vacuity Witnesses -/

section SanityAndSharpnessWitnesses

/-- Equality witness for `BooleanFunction.coveringDim_le_card_minimalElements_add_one_sub` on
`Fin 3`: the full-ground hitting family attains
$\mathrm{dim}(\mathcal{F}) = 3 = |\mathcal{F}_0| + 1 - 1$. -/
theorem exists_eq_coveringDim_card_minimalElements_sub :
    ∃ ℱ : Set (Finset (Fin 3)), IsNontrivialUpperSet ℱ ∧
      2 ≤ coveringDim ℱ ∧
      coveringDim ℱ = (minimalElements ℱ).card + 1 - maxNonemptyElemSymmDeg ℱ := by
  let T : Finset (Fin 3) := Finset.univ
  let ℱ : Set (Finset (Fin 3)) := hittingFamily T
  have hℱ : IsNontrivialUpperSet ℱ := isNontrivialUpperSet_hittingFamily Finset.univ_nonempty
  have hDim : coveringDim ℱ = 3 := by
    rw [coveringDim_hittingFamily, Finset.card_univ, Fintype.card_fin]
  have hMinSub : minimalElements ℱ ⊆ T.image fun t ↦ ({t} : Finset (Fin 3)) := fun S hS ↦ by
    obtain ⟨hSℱ, hSMin⟩ := mem_minimalElements_iff.mp hS
    obtain ⟨t, htT, htS⟩ := mem_hittingFamily_iff.mp hSℱ
    exact Finset.mem_image.mpr ⟨t, htT,
      hSMin {t} (mem_hittingFamily_iff.mpr ⟨t, htT, Finset.mem_singleton_self t⟩)
        (Finset.singleton_subset_iff.mpr htS)⟩
  have hCardLe : (minimalElements ℱ).card ≤ 3 :=
    (Finset.card_le_card hMinSub).trans (Finset.card_image_le.trans (by simp [T]))
  have hDimLeCard := coveringDim_le_card_minimalElements hℱ
  have hCardEq : (minimalElements ℱ).card = 3 := by omega
  have hGe : 1 ≤ maxNonemptyElemSymmDeg ℱ := (isGreatest_maxNonemptyElemSymmDeg hℱ).1.1
  have hFormula := coveringDim_le_card_minimalElements_add_one_sub hℱ
  exact ⟨ℱ, hℱ, by omega, by omega⟩

/-- Strict-inequality witness for `BooleanFunction.coveringDim_le_card_minimalElements_add_one_sub`
on `Fin 4`: for the $4$-cycle edge upper set generated by
$\{\{0, 1\}, \{0, 2\}, \{1, 3\}, \{2, 3\}\}$, every $3$-fold intersection of minimal elements is
empty while $\mathrm{dim}(\mathcal{F}) = 2 < 3 = |\mathcal{F}_0| + 1 - 2$. -/
theorem exists_strict_lt_coveringDim_card_minimalElements_sub :
    ∃ ℱ : Set (Finset (Fin 4)), IsNontrivialUpperSet ℱ ∧
      (minimalElements ℱ).card = 4 ∧
      finsetElemSymm (minimalElements ℱ) 3 = ∅ ∧
      coveringDim ℱ = 2 ∧
      coveringDim ℱ < (minimalElements ℱ).card + 1 - maxNonemptyElemSymmDeg ℱ := by
  let ℋ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 3}, {2, 3}}
  let ℱ : Set (Finset (Fin 4)) := upperClosureFamily ℋ
  have hℋCard : ℋ.card = 4 := by decide
  have hℱ : IsNontrivialUpperSet ℱ :=
    isNontrivialUpperSet_upperClosureFamily (Finset.card_pos.mp (by omega)) (by decide)
  have hMinEq : minimalElements ℱ = ℋ := by
    ext S; rw [mem_minimalElements_iff]
    refine ⟨fun ⟨hSℱ, hSMin⟩ ↦ ?_, fun hSℋ ↦ ?_⟩
    · obtain ⟨M, hMℋ, hMS⟩ := mem_upperClosureFamily_iff.mp hSℱ
      exact (hSMin M (mem_upperClosureFamily_iff.mpr ⟨M, hMℋ, subset_rfl⟩) hMS) ▸ hMℋ
    · refine ⟨mem_upperClosureFamily_iff.mpr ⟨S, hSℋ, subset_rfl⟩, fun T hTℱ hTS ↦ ?_⟩
      obtain ⟨M, hMℋ, hMT⟩ := mem_upperClosureFamily_iff.mp hTℱ
      have hM2 : ∀ A ∈ ℋ, A.card = 2 := by decide
      have hMS : M = S :=
        Finset.eq_of_subset_of_card_le (hMT.trans hTS) (by rw [hM2 M hMℋ, hM2 S hSℋ])
      exact Finset.Subset.antisymm hTS (hMS ▸ hMT)
  have hDimLe : coveringDim ℱ ≤ 2 := by
    let 𝒢 : Finset (Finset (Fin 4)) := {{0}, {3}}
    have hCov : IsNontrivialCover ℱ 𝒢 := by
      rw [isNontrivialCover_iff_empty_notMem]; refine ⟨fun A hA ↦ ?_, by decide⟩
      obtain ⟨M, hMℋ, hMA⟩ := mem_upperClosureFamily_iff.mp hA
      have h03 : ∀ B ∈ ℋ, ({0} : Finset (Fin 4)) ⊆ B ∨ ({3} : Finset (Fin 4)) ⊆ B := by decide
      rcases h03 M hMℋ with h0 | h3
      · exact mem_upperClosureFamily_iff.mpr ⟨{0}, by decide, h0.trans hMA⟩
      · exact mem_upperClosureFamily_iff.mpr ⟨{3}, by decide, h3.trans hMA⟩
    exact (coveringDim_le_of_isNontrivialCover hCov).trans (by decide : 𝒢.card ≤ 2)
  have hDimGe : 2 ≤ coveringDim ℱ := by
    rw [two_le_coveringDim_iff_forall_exists_notMem_minimalElements hℱ, hMinEq]; decide
  have hSymm3 : finsetElemSymm ℋ 3 = ∅ := by
    ext x; simp only [mem_finsetElemSymm_iff, Finset.notMem_empty, iff_false]
    rintro ⟨ℐ, hℐSub, hℐCard, hxℐ⟩
    have hSubFilt : ℐ ⊆ ℋ.filter (fun S ↦ x ∈ S) :=
      fun S hS ↦ Finset.mem_filter.mpr ⟨hℐSub hS, hxℐ S hS⟩
    have hFiltLe : (ℋ.filter (fun S ↦ x ∈ S)).card ≤ 2 := by fin_cases x <;> decide
    have hCardLe := (Finset.card_le_card hSubFilt).trans hFiltLe
    omega
  have hSymm2Ne : (finsetElemSymm ℋ 2).Nonempty :=
    ⟨0, mem_finsetElemSymm_iff.mpr ⟨{{0, 1}, {0, 2}}, by decide, by decide, by decide⟩⟩
  have hCard4 : (minimalElements ℱ).card = 4 := hMinEq ▸ hℋCard
  have hDim2 : coveringDim ℱ = 2 := le_antisymm hDimLe hDimGe
  have hDegEq : maxNonemptyElemSymmDeg ℱ = 2 := by
    obtain ⟨⟨-, -, hNe⟩, hMax⟩ := isGreatest_maxNonemptyElemSymmDeg hℱ
    have hGe2 : 2 ≤ maxNonemptyElemSymmDeg ℱ :=
      hMax ⟨by omega, by omega, hMinEq ▸ hSymm2Ne⟩
    by_contra hNe2
    have hSub3 := finsetElemSymm_subset_of_le (minimalElements ℱ)
      (by omega : 3 ≤ maxNonemptyElemSymmDeg ℱ)
    rw [hMinEq, hSymm3, Finset.subset_empty] at hSub3
    exact (hMinEq ▸ hNe).ne_empty hSub3
  exact ⟨ℱ, hℱ, hCard4, hMinEq ▸ hSymm3, hDim2, by omega⟩

/-- Intended-domain non-vacuity witness for the hypothesis bundle of
`BooleanFunction.tendsto_coveringDim_atTop_of_providesNontrivialInfo` and
`BooleanFunction.eventually_finsetElemSymm_minimalElements_sub_eq_empty`: for every
$K \in \mathbb{R}$, the coupon-collector sequence $\mathcal{F}_n = \mathcal{F}_{2^{n+1}, (n+2)^2}$
satisfies `IsNontrivialUpperSet`, $\ell(\mathcal{F}_n) \to \infty$, and
`ProvidesNontrivialInfo K`. -/
theorem exists_tendsto_ellParam_and_providesNontrivialInfo (K : ℝ) :
    ∃ ℱ : ∀ n, Set (Finset (Fin (2 ^ (n + 1)) × Fin ((n + 2) ^ 2))),
      (∀ n, IsNontrivialUpperSet (ℱ n)) ∧
      Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop ∧
      ProvidesNontrivialInfo K ℱ := by
  let ℱ : ∀ n, Set (Finset (Fin (2 ^ (n + 1)) × Fin ((n + 2) ^ 2))) :=
    fun n ↦ couponCollectorFamily (2 ^ (n + 1)) ((n + 2) ^ 2)
  have hm1 : ∀ n : ℕ, 1 ≤ (n + 2) ^ 2 := fun n ↦ Nat.one_le_pow _ _ (by omega)
  have hℱ : ∀ n, IsNontrivialUpperSet (ℱ n) :=
    fun n ↦ isNontrivialUpperSet_couponCollectorFamily Nat.one_le_two_pow (hm1 n)
  have hEllEq : ∀ n, ellParam (ℱ n) = 2 ^ (n + 1) := fun n ↦ by
    dsimp only [ℱ]; rw [ellParam_couponCollectorFamily (hm1 n)]
    exact max_eq_left ((show 2 = 2 ^ 1 by norm_num).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hEll : Filter.Tendsto (fun n ↦ ellParam (ℱ n)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun n hn ↦ ?_⟩
    rw [hEllEq n]; exact (hn.trans (Nat.le_succ n)).trans Nat.lt_two_pow_self.le
  refine ⟨ℱ, hℱ, hEll, providesNontrivialInfo_def K ℱ |>.mpr ⟨Nat.ceil |K|, fun n hn ↦ ?_⟩⟩
  have hqPos : 0 < expectationThreshold (ℱ n) := expectationThreshold_pos (hℱ n)
  have hqLe : expectationThreshold (ℱ n) ≤ 1 / (((n + 2) ^ 2 : ℕ) : ℝ) :=
    expectationThreshold_couponCollectorFamily_le (hm1 n)
  have hLogEq : Real.logb 2 (ellParam (ℱ n) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    rw [hEllEq n, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  have hn2Pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hRatioLe : ((n + 1 : ℕ) : ℝ) / (((n + 2) ^ 2 : ℕ) : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn2Pos]; push_cast; nlinarith
  have hBoundLe : kahnKalaiBound K (ℱ n) ≤ |K| / ((n + 2 : ℕ) : ℝ) := by
    rw [kahnKalaiBound_def, hLogEq]
    have hKLe : K * expectationThreshold (ℱ n) ≤ |K| * (1 / (((n + 2) ^ 2 : ℕ) : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) hqPos.le).trans
        (mul_le_mul_of_nonneg_left hqLe (abs_nonneg K))
    refine (mul_le_mul_of_nonneg_right hKLe (by positivity)).trans ?_
    rw [show |K| * (1 / (((n + 2) ^ 2 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) =
      |K| * (((n + 1 : ℕ) : ℝ) / (((n + 2) ^ 2 : ℕ) : ℝ)) by ring, ← mul_one_div |K|]
    exact mul_le_mul_of_nonneg_left hRatioLe (abs_nonneg K)
  have hCeil : |K| ≤ (n : ℝ) := (Nat.le_ceil |K|).trans (by exact_mod_cast hn)
  refine hBoundLe.trans_lt ((div_lt_one hn2Pos).mpr ?_)
  push_cast; linarith

end SanityAndSharpnessWitnesses

end BooleanFunction
