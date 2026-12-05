module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Subadditive
public import Papers.arxiv_2404_10867.NaturalCover

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Conditional Topological Entropy for Piecewise Continuous Maps

Formalization of Section 7.2 (`main.tex:1080-1158`) of *Unifying topological entropy notions for
piecewise continuous maps on the interval* (`arXiv:2404.10867`), covering conditional minimal
subcover cardinalities $\aleph_{\widetilde X}(\mathcal{C} \mid \mathcal{B})$, subadditivity and
Fekete convergence of conditional cover entropy $h_{\mathrm{top}}(f; \mathcal{C} \mid \mathcal{B})$,
conditional entropy $h_{\mathrm{top}}(f \mid \mathcal{B})$, `Lemma \ref{COVER.B.N.}`,
`Remark \ref{REMARK.TECH}`, and `Lemma \ref{TECH.C.E}` ($h_{\mathrm{top}}(f \mid \mathcal{D}) = 0$
for piecewise strictly monotone maps).

## Main declarations

- `Papers.arxiv_2404_10867.condMincard`,
  `Papers.arxiv_2404_10867.pcCondMincard`:
  conditional minimal subcover cardinality $\aleph_F(\mathcal{C} \mid \mathcal{B})$ with the
  empty-intersection convention $\aleph_\emptyset(\mathcal{C}) = 1$ (`main.tex:1083-1088`).
- `Papers.arxiv_2404_10867.condMincard_pcJoin_le`,
  `Papers.arxiv_2404_10867.pcCondMincard_pcJoin_le`:
  `Lemma \ref{COVER.B.N.}` (`main.tex:1098-1113`).
- `Papers.arxiv_2404_10867.condCoverEntropyOf`,
  `Papers.arxiv_2404_10867.pcCondCoverEntropy`,
  `Papers.arxiv_2404_10867.pcCondEntropy`,
  `Papers.arxiv_2404_10867.pcCondEntropy_eq_iSup_finset`:
  conditional cover entropy and conditional topological entropy (`main.tex:1089-1096`).
- `Papers.arxiv_2404_10867.pcCoverEntropy_le_add_pcCondCoverEntropy`,
  `Papers.arxiv_2404_10867.pcEntropy_le_add_pcCondEntropy`:
  `Remark \ref{REMARK.TECH}` (`main.tex:1115-1125`).
- `Papers.arxiv_2404_10867.exists_pair_iInter_eq_of_ordConnected`,
  `Papers.arxiv_2404_10867.pcCondCoverEntropy_naturalCover_eq_zero`,
  `Papers.arxiv_2404_10867.pcCondEntropy_naturalCover_eq_zero`:
  `Lemma \ref{TECH.C.E}` (`main.tex:1129-1158`).

## Source correspondence

- `main.tex:1083-1096`: `condMincard`, `pcCondMincard`, `condCoverEntropyOf`,
  `pcCondCoverEntropy`, `pcCondEntropy`, `pcCondEntropy_eq_iSup_finset`.
- `main.tex:1098-1113`: `condMincard_pcJoin_le`,
  `pcCondMincard_pcJoin_le`.
- `main.tex:1115-1125`: `pcCoverEntropy_le_add_pcCondCoverEntropy`,
  `pcEntropy_le_add_pcCondEntropy`.
- `main.tex:1129-1158`: `exists_pair_iInter_eq_of_ordConnected`,
  `pcCondCoverEntropy_naturalCover_eq_zero`, `pcCondEntropy_naturalCover_eq_zero`.

## Formalization Notes

In `main.tex:1135-1152` (`Lemma \ref{TECH.C.E}`), the bound $\#\{E \in \mathcal{C}^n :
E \cap D \neq \emptyset\} \le 4(2n\#\mathcal{C})^2$ conflates ambient members $E \in \mathcal{C}^n$
with their intersections $E \cap D$ inside $D$, and replaces $C$ by $I(C) = (\inf C, \sup C)$
without checking convexity/openness of $C$. Here we refine any open cover $\mathcal{C}$ to a
finite cover $\mathcal{B}$ by metric balls (which are open and order-connected in $[a, b]$) and
prove `exists_pair_iInter_eq_of_ordConnected` to show every non-empty intersection $E \cap D$
equals a pairwise intersection of two preimage atoms $(f^{[j]})^{-1}(U) \cap D$, bounding the
distinct restrictions $E \cap D$ and hence $\aleph_{D \cap \widetilde X}(\mathcal{B}^n) \le
(n \cdot \#\mathcal{B})^2$.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section CondMincardSection

variable {α : Type*}

/-- Conditional minimal subcover cardinality `ℵ_F(𝒞 | ℬ) := max 1 (⨆ B ∈ ℬ, ℵ_{B ∩ F}(𝒞))`,
incorporating the convention `ℵ_∅(𝒞) = 1` (`main.tex:1085-1088`). -/
noncomputable def condMincard (F : Set α) (𝒞 ℬ : Set (Set α)) : ℕ∞ :=
  max 1 (⨆ B ∈ ℬ, Dynamics.subcoverMincard (B ∩ F) 𝒞)

/-- Definitional expansion of `condMincard`. -/
theorem condMincard_def (F : Set α) (𝒞 ℬ : Set (Set α)) :
    condMincard F 𝒞 ℬ = max 1 (⨆ B ∈ ℬ, Dynamics.subcoverMincard (B ∩ F) 𝒞) := by rfl

/-- Conditional minimal subcover cardinality `ℵ_{X̃_f}(𝒞 | ℬ)` for a `PcMap` `f`
(`main.tex:1085`). -/
noncomputable def pcCondMincard {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (𝒞 ℬ : Set (Set (Set.Icc a b))) : ℕ∞ :=
  condMincard f.regularPoints 𝒞 ℬ

/-- Definitional expansion of `pcCondMincard`. -/
theorem pcCondMincard_def {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (𝒞 ℬ : Set (Set (Set.Icc a b))) :
    pcCondMincard f 𝒞 ℬ = condMincard f.regularPoints 𝒞 ℬ := by rfl

/-- `1 ≤ condMincard F 𝒞 ℬ`. -/
theorem one_le_condMincard (F : Set α) (𝒞 ℬ : Set (Set α)) : 1 ≤ condMincard F 𝒞 ℬ :=
  le_max_left _ _

/-- `1 ≤ pcCondMincard f 𝒞 ℬ`. -/
theorem one_le_pcCondMincard {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (𝒞 ℬ : Set (Set (Set.Icc a b))) : 1 ≤ pcCondMincard f 𝒞 ℬ :=
  one_le_condMincard _ _ _

/-- Upper bound `condMincard F 𝒞 ℬ ≤ k` from `1 ≤ k` and a uniform bound on all `B ∈ ℬ`. -/
theorem condMincard_le_of_forall {F : Set α} {𝒞 ℬ : Set (Set α)} {k : ℕ∞} (hk : 1 ≤ k)
    (hB : ∀ B ∈ ℬ, Dynamics.subcoverMincard (B ∩ F) 𝒞 ≤ k) :
    condMincard F 𝒞 ℬ ≤ k :=
  max_le hk (iSup₂_le hB)

/-- Every conditioning set `B ∈ ℬ` satisfies `ℵ_{B ∩ F}(𝒞) ≤ condMincard F 𝒞 ℬ`. -/
theorem subcoverMincard_inter_le_condMincard {F : Set α} {𝒞 ℬ : Set (Set α)} {B : Set α}
    (hB : B ∈ ℬ) : Dynamics.subcoverMincard (B ∩ F) 𝒞 ≤ condMincard F 𝒞 ℬ :=
  (le_iSup₂ (f := fun B _ ↦ Dynamics.subcoverMincard (B ∩ F) 𝒞) B hB).trans (le_max_right _ _)

/-- Conditioning never increases the minimal subcover cardinality on non-empty `F`. -/
theorem condMincard_le_subcoverMincard {F : Set α} (hF : F.Nonempty) (𝒞 ℬ : Set (Set α)) :
    condMincard F 𝒞 ℬ ≤ Dynamics.subcoverMincard F 𝒞 :=
  condMincard_le_of_forall (Dynamics.one_le_subcoverMincard_iff.mpr hF) fun _ _ ↦
    Dynamics.subcoverMincard_mono_subset Set.inter_subset_right 𝒞

/-- If `ℵ_F(𝒞) < ⊤`, then `condMincard F 𝒞 ℬ < ⊤` for any collection `ℬ`. -/
theorem condMincard_lt_top {F : Set α} {𝒞 : Set (Set α)}
    (h𝒞 : Dynamics.subcoverMincard F 𝒞 < ⊤) (ℬ : Set (Set α)) :
    condMincard F 𝒞 ℬ < ⊤ := by
  refine (condMincard_le_of_forall (le_max_left 1 (Dynamics.subcoverMincard F 𝒞)) fun _ _ ↦
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_right 𝒞).trans
      (le_max_right _ _)).trans_lt ?_
  exact max_lt (by simp) h𝒞

/-- `ℵ_F(𝒞 | {Set.univ}) = ℵ_F(𝒞)` when `F.Nonempty` (`main.tex:1088`). -/
@[simp]
theorem condMincard_singleton_univ {F : Set α} (hF : F.Nonempty) (𝒞 : Set (Set α)) :
    condMincard F 𝒞 ({Set.univ} : Set (Set α)) = Dynamics.subcoverMincard F 𝒞 := by
  refine le_antisymm (condMincard_le_subcoverMincard hF 𝒞 {Set.univ}) ?_
  simpa using subcoverMincard_inter_le_condMincard (F := F) (𝒞 := 𝒞) (ℬ := {Set.univ})
    (Set.mem_singleton Set.univ)

/-- When `F = ∅`, `condMincard ∅ 𝒞 ℬ = 1` (`main.tex:1087`). -/
@[simp]
theorem condMincard_empty (𝒞 ℬ : Set (Set α)) : condMincard (∅ : Set α) 𝒞 ℬ = 1 :=
  le_antisymm (condMincard_le_of_forall le_rfl fun _ _ ↦ by simp) (one_le_condMincard _ _ _)

/-- Refinement monotonicity in the target cover `𝒞`: if `𝒞'` refines `𝒞`, then
`condMincard F 𝒞 ℬ ≤ condMincard F 𝒞' ℬ`. -/
theorem condMincard_antitone_left (F : Set α) {𝒞 𝒞' : Set (Set α)}
    (href : Dynamics.IsCoverRefinement 𝒞' 𝒞) (ℬ : Set (Set α)) :
    condMincard F 𝒞 ℬ ≤ condMincard F 𝒞' ℬ :=
  condMincard_le_of_forall (one_le_condMincard F 𝒞' ℬ) fun B hB ↦
    (href.subcoverMincard_le (B ∩ F)).trans (subcoverMincard_inter_le_condMincard hB)

/-- Refinement monotonicity in the conditioning cover `ℬ`: if `ℬ'` refines `ℬ`, then
`condMincard F 𝒞 ℬ' ≤ condMincard F 𝒞 ℬ`. -/
theorem condMincard_antitone_right (F : Set α) (𝒞 : Set (Set α)) {ℬ ℬ' : Set (Set α)}
    (href : Dynamics.IsCoverRefinement ℬ' ℬ) :
    condMincard F 𝒞 ℬ' ≤ condMincard F 𝒞 ℬ :=
  condMincard_le_of_forall (one_le_condMincard F 𝒞 ℬ) fun B' hB' ↦ by
    obtain ⟨B, hB, hBB'⟩ := href B' hB'
    exact (Dynamics.subcoverMincard_mono_subset (Set.inter_subset_inter_left F hBB') 𝒞).trans
      (subcoverMincard_inter_le_condMincard hB)

/-- Pullback bound: if `MapsTo g F F`, then
`condMincard F (pcPreimage g m 𝒞) (pcPreimage g m ℬ) ≤ condMincard F 𝒞 ℬ`. -/
theorem condMincard_pcPreimage_le {g : α → α} {F : Set α} (hg : MapsTo g F F) (m : ℕ)
    (𝒞 ℬ : Set (Set α)) :
    condMincard F (pcPreimage g m 𝒞) (pcPreimage g m ℬ) ≤ condMincard F 𝒞 ℬ := by
  refine condMincard_le_of_forall (one_le_condMincard F 𝒞 ℬ) fun E hE ↦ ?_
  rcases mem_pcPreimage_iff.mp hE with ⟨_, B, hBℬ, rfl⟩
  rw [pcPreimage_def, subcoverMincard_sdiffEmpty, Dynamics.subcoverMincard_coverPreimage]
  have himg : g^[m] '' ((g^[m]) ⁻¹' B ∩ F) ⊆ B ∩ F := by
    rintro _ ⟨x, ⟨hxB, hxF⟩, rfl⟩
    exact ⟨hxB, (hg.iterate m) hxF⟩
  exact (Dynamics.subcoverMincard_mono_subset himg 𝒞).trans
    (subcoverMincard_inter_le_condMincard hBℬ)

/-- `Lemma \ref{COVER.B.N.}` (`main.tex:1098-1113`):
`ℵ_F((ℬ ∨ 𝒞) | ℰ) ≤ ℵ_F(ℬ | ℰ) * ℵ_F(𝒞 | (ℬ ∨ ℰ))`. -/
theorem condMincard_pcJoin_le (F : Set α) (ℬ 𝒞 ℰ : Set (Set α)) :
    condMincard F (pcJoin ℬ 𝒞) ℰ ≤
      condMincard F ℬ ℰ * condMincard F 𝒞 (pcJoin ℬ ℰ) := by
  classical
  rcases eq_top_or_lt_top (condMincard F ℬ ℰ) with hBtop | hBfin
  · have hCpos : condMincard F 𝒞 (pcJoin ℬ ℰ) ≠ 0 :=
      ne_of_gt (zero_lt_one.trans_le (one_le_condMincard _ _ _))
    rw [hBtop, ENat.top_mul hCpos]
    exact le_top
  rcases eq_top_or_lt_top (condMincard F 𝒞 (pcJoin ℬ ℰ)) with hCtop | hCfin
  · have hBpos : condMincard F ℬ ℰ ≠ 0 :=
      ne_of_gt (zero_lt_one.trans_le (one_le_condMincard _ _ _))
    rw [hCtop, ENat.mul_top hBpos]
    exact le_top
  have hprod1 : 1 ≤ condMincard F ℬ ℰ * condMincard F 𝒞 (pcJoin ℬ ℰ) :=
    one_le_mul_of_one_le_of_one_le (one_le_condMincard _ _ _) (one_le_condMincard _ _ _)
  refine condMincard_le_of_forall hprod1 fun E hE ↦ ?_
  rcases (E ∩ F).eq_empty_or_nonempty with hEF0 | _
  · simp [hEF0]
  have hEB : Dynamics.subcoverMincard (E ∩ F) ℬ < ⊤ :=
    (subcoverMincard_inter_le_condMincard hE).trans_lt hBfin
  obtain ⟨ℳ, hℳℬ, hEℳ, hℳcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hEB
  let ℳ' : Finset (Set α) := ℳ.filter fun M ↦ (M ∩ (E ∩ F)).Nonempty
  have hM' : ∀ M : ℳ', ∃ 𝒞M : Finset (Set α),
      (𝒞M : Set (Set α)) ⊆ 𝒞 ∧
      (M.1 ∩ E) ∩ F ⊆ ⋃ C ∈ 𝒞M, C ∧
      (𝒞M.card : ℕ∞) ≤ condMincard F 𝒞 (pcJoin ℬ ℰ) := by
    rintro ⟨M, hMℳ'⟩
    have hMmem : M ∈ ℳ := (Finset.mem_filter.mp hMℳ').1
    obtain ⟨y, hyM, hyE, _⟩ := (Finset.mem_filter.mp hMℳ').2
    have hME_mem : M ∩ E ∈ pcJoin ℬ ℰ :=
      mem_pcJoin_iff.mpr ⟨⟨y, hyM, hyE⟩, M, hℳℬ hMmem, E, hE, rfl⟩
    have hMEC_lt : Dynamics.subcoverMincard ((M ∩ E) ∩ F) 𝒞 < ⊤ :=
      (subcoverMincard_inter_le_condMincard hME_mem).trans_lt hCfin
    obtain ⟨𝒞M, h𝒞M_sub, h𝒞M_cov, h𝒞M_card⟩ :=
      (Dynamics.subcoverMincard_finite_iff _ _).mp hMEC_lt
    exact ⟨𝒞M, h𝒞M_sub, h𝒞M_cov, h𝒞M_card ▸ subcoverMincard_inter_le_condMincard hME_mem⟩
  choose 𝒞M h𝒞M_sub h𝒞M_cov h𝒞M_card using hM'
  let ℱ : Finset (Set α) := (ℳ'.attach.biUnion fun M ↦ (𝒞M M).image fun C ↦ M.1 ∩ C).erase ∅
  have hℱsub : (ℱ : Set (Set α)) ⊆ pcJoin ℬ 𝒞 := by
    intro A hA
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_attach,
      Finset.mem_image, true_and, ℱ] at hA
    rcases hA with ⟨hAne, M, C, hC, rfl⟩
    have hMmem : M.1 ∈ ℳ := (Finset.mem_filter.mp M.2).1
    exact mem_pcJoin_iff.mpr
      ⟨Set.nonempty_iff_ne_empty.mpr hAne, M.1, hℳℬ hMmem, C, h𝒞M_sub M hC, rfl⟩
  have hℱcov : E ∩ F ⊆ ⋃ A ∈ ℱ, A := by
    intro x ⟨hxE, hxF⟩
    obtain ⟨M, hMℳ, hxM⟩ := Set.mem_iUnion₂.mp (hEℳ ⟨hxE, hxF⟩)
    have hMℳ' : M ∈ ℳ' := Finset.mem_filter.mpr ⟨hMℳ, ⟨x, hxM, hxE, hxF⟩⟩
    obtain ⟨C, hCM, hxC⟩ := Set.mem_iUnion₂.mp (h𝒞M_cov ⟨M, hMℳ'⟩ ⟨⟨hxM, hxE⟩, hxF⟩)
    have hMC_ne : M ∩ C ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hxM, hxC⟩
    refine Set.mem_iUnion₂.mpr ⟨M ∩ C, Finset.mem_erase.mpr ⟨hMC_ne, ?_⟩, hxM, hxC⟩
    exact Finset.mem_biUnion.mpr ⟨⟨M, hMℳ'⟩, Finset.mem_attach ℳ' _, Finset.mem_image_of_mem _ hCM⟩
  refine (Dynamics.subcoverMincard_le_card hℱsub hℱcov).trans ?_
  have hℱcard : (ℱ.card : ℕ∞) ≤ ∑ M ∈ ℳ'.attach, ((𝒞M M).card : ℕ∞) := by
    have h1 : ℱ.card ≤ (ℳ'.attach.biUnion fun M ↦ (𝒞M M).image fun C ↦ M.1 ∩ C).card :=
      Finset.card_erase_le
    have h2 : (ℳ'.attach.biUnion fun M ↦ (𝒞M M).image fun C ↦ M.1 ∩ C).card ≤
        ∑ M ∈ ℳ'.attach, ((𝒞M M).image fun C ↦ M.1 ∩ C).card := Finset.card_biUnion_le
    have h3 : (∑ M ∈ ℳ'.attach, ((𝒞M M).image fun C ↦ M.1 ∩ C).card) ≤
        ∑ M ∈ ℳ'.attach, (𝒞M M).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    exact_mod_cast h1.trans (h2.trans h3)
  calc
    (ℱ.card : ℕ∞) ≤ ∑ M ∈ ℳ'.attach, ((𝒞M M).card : ℕ∞) := hℱcard
    _ ≤ ∑ _M ∈ ℳ'.attach, condMincard F 𝒞 (pcJoin ℬ ℰ) :=
        Finset.sum_le_sum fun M _ ↦ h𝒞M_card M
    _ = (ℳ'.card : ℕ∞) * condMincard F 𝒞 (pcJoin ℬ ℰ) := by simp
    _ ≤ (ℳ.card : ℕ∞) * condMincard F 𝒞 (pcJoin ℬ ℰ) := by
        have hM'_le : ℳ'.card ≤ ℳ.card := Finset.card_filter_le _ _
        gcongr
    _ ≤ condMincard F ℬ ℰ * condMincard F 𝒞 (pcJoin ℬ ℰ) := by
        rw [hℳcard]
        gcongr
        exact subcoverMincard_inter_le_condMincard hE

/-- `Lemma \ref{COVER.B.N.}` (`main.tex:1099`) specialized to `PcMap`s (`pcCondMincard`). -/
theorem pcCondMincard_pcJoin_le {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (ℬ 𝒞 ℰ : Set (Set (Set.Icc a b))) :
    pcCondMincard f (pcJoin ℬ 𝒞) ℰ ≤
      pcCondMincard f ℬ ℰ * pcCondMincard f 𝒞 (pcJoin ℬ ℰ) :=
  condMincard_pcJoin_le f.regularPoints ℬ 𝒞 ℰ

end CondMincardSection

section CondEntropyDefs

variable {α : Type*}

/-- Submultiplicativity of `condMincard` for dynamical covers (`main.tex:1090`). -/
theorem condMincard_pcDynCover_add_le {g : α → α} {Δ F : Set α} (hg : MapsTo g F F)
    (𝒞 ℬ : Set (Set α)) (m n : ℕ) :
    condMincard F (pcDynCover g Δ 𝒞 (m + n)) (pcDynCover g Δ ℬ (m + n)) ≤
      condMincard F (pcDynCover g Δ 𝒞 m) (pcDynCover g Δ ℬ m) *
        condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have h0 : condMincard F (pcDynCover g Δ 𝒞 0) (pcDynCover g Δ ℬ 0) = 1 := by
      refine le_antisymm (condMincard_le_of_forall le_rfl fun B hB ↦ ?_) (one_le_condMincard _ _ _)
      rw [pcDynCover_zero] at hB
      rcases mem_sdiffEmpty_iff.mp hB with ⟨rfl, _⟩
      rcases (Set.univ ∩ F).eq_empty_or_nonempty with h0 | hne
      · rw [Set.univ_inter] at h0
        rw [h0, Set.inter_empty, Dynamics.subcoverMincard_empty]
        exact zero_le_one
      · rw [pcDynCover_zero, subcoverMincard_sdiffEmpty,
          Dynamics.subcoverMincard_singleton_univ hne]
    rw [zero_add, h0, one_mul]
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : condMincard F (pcDynCover g Δ 𝒞 0) (pcDynCover g Δ ℬ 0) = 1 := by
      refine le_antisymm (condMincard_le_of_forall le_rfl fun B hB ↦ ?_) (one_le_condMincard _ _ _)
      rw [pcDynCover_zero] at hB
      rcases mem_sdiffEmpty_iff.mp hB with ⟨rfl, _⟩
      rcases (Set.univ ∩ F).eq_empty_or_nonempty with h0 | hne
      · rw [Set.univ_inter] at h0
        rw [h0, Set.inter_empty, Dynamics.subcoverMincard_empty]
        exact zero_le_one
      · rw [pcDynCover_zero, subcoverMincard_sdiffEmpty,
          Dynamics.subcoverMincard_singleton_univ hne]
    rw [add_zero, h0, mul_one]
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rw [pcDynCover_add_eq g Δ 𝒞 hm hn]
  refine (condMincard_pcJoin_le F (pcDynCover g Δ 𝒞 m) (pcPreimage g m (pcDynCover g Δ 𝒞 n))
    (pcDynCover g Δ ℬ (m + n))).trans ?_
  have hrefL : Dynamics.IsCoverRefinement (pcDynCover g Δ ℬ (m + n)) (pcDynCover g Δ ℬ m) := by
    rw [pcDynCover_add_eq g Δ ℬ hm hn]
    exact isCoverRefinement_pcJoin_left _ _
  have hrefR : Dynamics.IsCoverRefinement
      (pcJoin (pcDynCover g Δ 𝒞 m) (pcDynCover g Δ ℬ (m + n)))
      (pcPreimage g m (pcDynCover g Δ ℬ n)) := by
    refine (isCoverRefinement_pcJoin_right _ _).trans ?_
    rw [pcDynCover_add_eq g Δ ℬ hm hn]
    exact isCoverRefinement_pcJoin_right _ _
  have hleft := condMincard_antitone_right F (pcDynCover g Δ 𝒞 m) hrefL
  have hright := (condMincard_antitone_right F (pcPreimage g m (pcDynCover g Δ 𝒞 n)) hrefR).trans
    (condMincard_pcPreimage_le hg m (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n))
  exact mul_le_mul' hleft hright

/-- Conditional cover entropy `h_top(g|_F; 𝒞 | ℬ) = inf_{n ≥ 1} (log ℵ_F(𝒞_g^n | ℬ_g^n)) / n`
(`main.tex:1090`), realized via Fekete's infimum formula. -/
noncomputable def condCoverEntropyOf (g : α → α) (Δ F : Set α)
    (𝒞 ℬ : Set (Set α)) : ℝ :=
  sInf ((fun n : ℕ ↦
    Real.log ((condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat : ℝ) /
      (n : ℝ)) '' Set.Ici 1)

/-- Definitional expansion of `condCoverEntropyOf`. -/
theorem condCoverEntropyOf_def (g : α → α) (Δ F : Set α) (𝒞 ℬ : Set (Set α)) :
    condCoverEntropyOf g Δ F 𝒞 ℬ =
      sInf ((fun n : ℕ ↦
        Real.log ((condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat : ℝ) /
          (n : ℝ)) '' Set.Ici 1) := by rfl

/-- Conditional cover entropy `h_top(f; 𝒞 | ℬ)` for a `PcMap` `f` (`main.tex:1090`). -/
noncomputable def pcCondCoverEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (𝒞 ℬ : Set (Set (Set.Icc a b))) : ℝ :=
  condCoverEntropyOf f f.boundarySet f.regularPoints 𝒞 ℬ

/-- Definitional expansion of `pcCondCoverEntropy`. -/
theorem pcCondCoverEntropy_def {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (𝒞 ℬ : Set (Set (Set.Icc a b))) :
    pcCondCoverEntropy f 𝒞 ℬ = condCoverEntropyOf f f.boundarySet f.regularPoints 𝒞 ℬ := by rfl

/-- Nonnegativity of `condCoverEntropyOf`. -/
theorem condCoverEntropyOf_nonneg (g : α → α) (Δ F : Set α) (𝒞 ℬ : Set (Set α)) :
    0 ≤ condCoverEntropyOf g Δ F 𝒞 ℬ := by
  rw [condCoverEntropyOf_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  rcases eq_or_ne (condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat 0 with h0 | hne
  · simp [h0]
  · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)))
      (Nat.cast_nonneg n)

/-- Nonnegativity of `pcCondCoverEntropy`. -/
theorem pcCondCoverEntropy_nonneg {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (𝒞 ℬ : Set (Set (Set.Icc a b))) : 0 ≤ pcCondCoverEntropy f 𝒞 ℬ :=
  condCoverEntropyOf_nonneg f f.boundarySet f.regularPoints 𝒞 ℬ

private lemma condMincard_pcDynCover_lt_top {g : α → α} {Δ F : Set α}
    (hFsub : F ⊆ regularPointsOf g Δ) (hg : MapsTo g F F) {𝒞 : Set (Set α)}
    (h𝒞 : Dynamics.subcoverMincard F 𝒞 < ⊤) (ℬ : Set (Set α)) (n : ℕ) :
    condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n) < ⊤ := by
  refine condMincard_lt_top ?_ _
  rw [subcoverMincard_pcDynCover_eq_dynSetCover hFsub]
  exact Dynamics.subcoverMincard_dynSetCover_lt_top hg h𝒞 n

/-- Subadditivity of `n ↦ log ℵ_F(𝒞_g^n | ℬ_g^n)` (`main.tex:1090`). -/
theorem subadditive_log_condMincard {g : α → α} {Δ F : Set α}
    (hFsub : F ⊆ regularPointsOf g Δ) (hg : MapsTo g F F) {𝒞 : Set (Set α)}
    (h𝒞 : Dynamics.subcoverMincard F 𝒞 < ⊤) (ℬ : Set (Set α)) :
    Subadditive (fun n : ℕ ↦
      Real.log ((condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat : ℝ)) := by
  intro m n
  have hlt_m := condMincard_pcDynCover_lt_top hFsub hg h𝒞 ℬ m
  have hlt_n := condMincard_pcDynCover_lt_top hFsub hg h𝒞 ℬ n
  have hlt_mn := condMincard_pcDynCover_lt_top hFsub hg h𝒞 ℬ (m + n)
  have hpos_m : (0 : ℝ) <
      ((condMincard F (pcDynCover g Δ 𝒞 m) (pcDynCover g Δ ℬ m)).toNat : ℝ) :=
    Nat.cast_pos.mpr (ENat.toNat_pos
      (ne_of_gt (zero_lt_one.trans_le (one_le_condMincard _ _ _))) hlt_m.ne)
  have hpos_n : (0 : ℝ) <
      ((condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat : ℝ) :=
    Nat.cast_pos.mpr (ENat.toNat_pos
      (ne_of_gt (zero_lt_one.trans_le (one_le_condMincard _ _ _))) hlt_n.ne)
  have hpos_mn : (0 : ℝ) <
      ((condMincard F (pcDynCover g Δ 𝒞 (m + n)) (pcDynCover g Δ ℬ (m + n))).toNat : ℝ) :=
    Nat.cast_pos.mpr (ENat.toNat_pos
      (ne_of_gt (zero_lt_one.trans_le (one_le_condMincard _ _ _))) hlt_mn.ne)
  have hmul_ne : condMincard F (pcDynCover g Δ 𝒞 m) (pcDynCover g Δ ℬ m) *
      condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n) ≠ ⊤ :=
    (WithTop.mul_lt_top hlt_m hlt_n).ne
  have hnat_le :
      (condMincard F (pcDynCover g Δ 𝒞 (m + n)) (pcDynCover g Δ ℬ (m + n))).toNat ≤
        (condMincard F (pcDynCover g Δ 𝒞 m) (pcDynCover g Δ ℬ m)).toNat *
          (condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat := by
    have h1 := ENat.toNat_le_toNat (condMincard_pcDynCover_add_le hg 𝒞 ℬ m n) hmul_ne
    rwa [ENat.toNat_mul] at h1
  rw [← Real.log_mul hpos_m.ne' hpos_n.ne']
  exact Real.log_le_log hpos_mn (by exact_mod_cast hnat_le)

/-- Fekete convergence of conditional cover entropy (`main.tex:1090`). -/
theorem tendsto_condCoverEntropyOf {g : α → α} {Δ F : Set α}
    (hFsub : F ⊆ regularPointsOf g Δ) (hg : MapsTo g F F) {𝒞 : Set (Set α)}
    (h𝒞 : Dynamics.subcoverMincard F 𝒞 < ⊤) (ℬ : Set (Set α)) :
    Tendsto (fun n : ℕ ↦
      Real.log ((condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat : ℝ) /
        (n : ℝ)) atTop (𝓝 (condCoverEntropyOf g Δ F 𝒞 ℬ)) := by
  have hbdd : BddBelow (Set.range fun n : ℕ ↦
      Real.log ((condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat : ℝ) /
        (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hlt := condMincard_pcDynCover_lt_top hFsub hg h𝒞 ℬ n
    have h1 : 1 ≤ (condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat :=
      ENat.toNat_pos (ne_of_gt (zero_lt_one.trans_le (one_le_condMincard _ _ _))) hlt.ne
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr h1)) (Nat.cast_nonneg n)
  have hlim := (subadditive_log_condMincard hFsub hg h𝒞 ℬ).tendsto_lim hbdd
  rwa [Subadditive.lim] at hlim

/-- Fekete convergence of `pcCondCoverEntropy` for a `PcMap` `f` and `X`-open cover `𝒞`
(`main.tex:1090`). -/
theorem tendsto_pcCondCoverEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {𝒞 : Set (Set (Set.Icc a b))} (h𝒞 : IsRelOpenCover Set.univ Set.univ 𝒞)
    (ℬ : Set (Set (Set.Icc a b))) :
    Tendsto (fun n : ℕ ↦
      Real.log ((pcCondMincard f (pcDynCover f f.boundarySet 𝒞 n)
        (pcDynCover f f.boundarySet ℬ n)).toNat : ℝ) / (n : ℝ)) atTop
      (𝓝 (pcCondCoverEntropy f 𝒞 ℬ)) := by
  have h𝒞fin : Dynamics.subcoverMincard f.regularPoints 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset (Set.subset_univ _) 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top isCompact_univ)
  exact tendsto_condCoverEntropyOf (fun _ hx ↦ f.regularPoints_eq ▸ hx)
    f.mapsTo_regularPoints h𝒞fin ℬ

/-- Refinement monotonicity of `condCoverEntropyOf` in the numerator cover. -/
theorem condCoverEntropyOf_le_of_isCoverRefinement {g : α → α} {Δ F : Set α}
    (hFsub : F ⊆ regularPointsOf g Δ) (hg : MapsTo g F F) {𝒞 𝒟 : Set (Set α)}
    (h𝒞fin : Dynamics.subcoverMincard F 𝒞 < ⊤)
    (h𝒟fin : Dynamics.subcoverMincard F 𝒟 < ⊤)
    (href : Dynamics.IsCoverRefinement 𝒟 𝒞) (ℬ : Set (Set α)) :
    condCoverEntropyOf g Δ F 𝒞 ℬ ≤ condCoverEntropyOf g Δ F 𝒟 ℬ := by
  refine le_of_tendsto_of_tendsto (tendsto_condCoverEntropyOf hFsub hg h𝒞fin ℬ)
    (tendsto_condCoverEntropyOf hFsub hg h𝒟fin ℬ) (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have href_n := isCoverRefinement_pcDynCover (f := g) (Δ := Δ) href n
  have hle := condMincard_antitone_left F href_n (pcDynCover g Δ ℬ n)
  have h𝒟n := condMincard_pcDynCover_lt_top hFsub hg h𝒟fin ℬ n
  have h𝒞n := condMincard_pcDynCover_lt_top hFsub hg h𝒞fin ℬ n
  have hpos : (0 : ℝ) <
      ((condMincard F (pcDynCover g Δ 𝒞 n) (pcDynCover g Δ ℬ n)).toNat : ℝ) :=
    Nat.cast_pos.mpr (ENat.toNat_pos
      (ne_of_gt (zero_lt_one.trans_le (one_le_condMincard _ _ _))) h𝒞n.ne)
  exact Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat hle h𝒟n.ne))

/-- Conditional topological entropy `h_top(f | ℬ)` of `f` conditioned to `ℬ`
(`main.tex:1094`): supremum of `pcCondCoverEntropy f 𝒞 ℬ` over all `X`-open covers `𝒞`. -/
noncomputable def pcCondEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (ℬ : Set (Set (Set.Icc a b))) : EReal :=
  ⨆ (𝒞 : Set (Set (Set.Icc a b))) (_ : IsRelOpenCover Set.univ Set.univ 𝒞),
    ((pcCondCoverEntropy f 𝒞 ℬ : ℝ) : EReal)

/-- Definitional expansion of `pcCondEntropy`. -/
theorem pcCondEntropy_def {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (ℬ : Set (Set (Set.Icc a b))) :
    pcCondEntropy f ℬ =
      ⨆ (𝒞 : Set (Set (Set.Icc a b))) (_ : IsRelOpenCover Set.univ Set.univ 𝒞),
        ((pcCondCoverEntropy f 𝒞 ℬ : ℝ) : EReal) := by rfl

/-- Nonnegativity of `pcCondEntropy` (`main.tex:1094`). -/
theorem pcCondEntropy_nonneg {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (ℬ : Set (Set (Set.Icc a b))) : 0 ≤ pcCondEntropy f ℬ := by
  have hcov : IsRelOpenCover (Set.univ : Set (Set.Icc a b)) Set.univ {Set.univ} := by
    rw [isRelOpenCover_univ_iff, isPcCover_iff, isCollection_iff]
    refine ⟨⟨?_, Set.singleton_nonempty _, by simp [Dynamics.isSetCover_iff]⟩,
      fun C hC ↦ (Set.mem_singleton_iff.mp hC) ▸ isOpen_univ⟩
    intro h0
    have hmem : PcMap.leftEnd (hab := hab) ∈ (∅ : Set (Set.Icc a b)) :=
      (Set.mem_singleton_iff.mp h0).symm ▸ Set.mem_univ _
    exact hmem
  refine le_trans (EReal.coe_nonneg.mpr (pcCondCoverEntropy_nonneg f {Set.univ} ℬ)) ?_
  exact le_iSup₂ (f := fun (𝒞 : Set (Set (Set.Icc a b)))
    (_ : IsRelOpenCover Set.univ Set.univ 𝒞) ↦ ((pcCondCoverEntropy f 𝒞 ℬ : ℝ) : EReal))
    {Set.univ} hcov

/-- `main.tex:1096`: by compactness of `[a, b]`, `pcCondEntropy f ℬ` can be computed over finite
`X`-open covers `ℳ`. -/
theorem pcCondEntropy_eq_iSup_finset {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (ℬ : Set (Set (Set.Icc a b))) :
    pcCondEntropy f ℬ =
      ⨆ (ℳ : Finset (Set (Set.Icc a b)))
        (_ : IsRelOpenCover Set.univ Set.univ (ℳ : Set (Set (Set.Icc a b)))),
        ((pcCondCoverEntropy f (ℳ : Set (Set (Set.Icc a b))) ℬ : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun 𝒞 h𝒞 ↦ ?_) (iSup₂_le fun ℳ hℳ ↦
    le_iSup₂ (f := fun (𝒞 : Set (Set (Set.Icc a b)))
      (_ : IsRelOpenCover Set.univ Set.univ 𝒞) ↦ ((pcCondCoverEntropy f 𝒞 ℬ : ℝ) : EReal))
      (ℳ : Set (Set (Set.Icc a b))) hℳ)
  have h𝒞' := isRelOpenCover_iff.mp h𝒞
  have h𝒞pc := isPcCover_iff.mp h𝒞'.1
  obtain ⟨ℳ, hℳ𝒞, hUℳ⟩ := h𝒞.exists_finite_subcover isCompact_univ
  have hℳne : (ℳ : Set (Set (Set.Icc a b))).Nonempty := by
    obtain ⟨C, hCℳ, _⟩ := Set.mem_iUnion₂.mp (hUℳ (Set.mem_univ (PcMap.leftEnd (hab := hab))))
    exact ⟨C, hCℳ⟩
  have hℳcov : IsRelOpenCover Set.univ Set.univ (ℳ : Set (Set (Set.Icc a b))) := by
    rw [isRelOpenCover_iff, isPcCover_iff, isCollection_iff]
    refine ⟨⟨fun h0 ↦ (isCollection_iff.mp h𝒞pc.1) (hℳ𝒞 h0), hℳne, fun x _ ↦ ?_⟩,
      fun C hC ↦ h𝒞'.2 C (hℳ𝒞 hC)⟩
    obtain ⟨C, hCℳ, hxC⟩ := Set.mem_iUnion₂.mp (hUℳ (Set.mem_univ x))
    exact Set.mem_sUnion.mpr ⟨C, hCℳ, hxC⟩
  have h𝒞fin : Dynamics.subcoverMincard f.regularPoints 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset (Set.subset_univ _) 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top isCompact_univ)
  have hℳfin : Dynamics.subcoverMincard f.regularPoints (ℳ : Set (Set (Set.Icc a b))) < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset (Set.subset_univ _) _).trans_lt
      (hℳcov.subcoverMincard_lt_top isCompact_univ)
  have hle := condCoverEntropyOf_le_of_isCoverRefinement (fun _ hx ↦ f.regularPoints_eq ▸ hx)
    f.mapsTo_regularPoints h𝒞fin hℳfin (Dynamics.IsCoverRefinement.of_subset hℳ𝒞) ℬ
  exact (EReal.coe_le_coe_iff.mpr hle).trans
    (le_iSup₂ (f := fun (ℳ : Finset (Set (Set.Icc a b)))
      (_ : IsRelOpenCover Set.univ Set.univ (ℳ : Set (Set (Set.Icc a b)))) ↦
        ((pcCondCoverEntropy f (ℳ : Set (Set (Set.Icc a b))) ℬ : ℝ) : EReal)) ℳ hℳcov)

end CondEntropyDefs

section RemarkTechAndTechCE

/-- `Remark \ref{REMARK.TECH}` (`main.tex:1115-1125`), cover inequality:
`pcCoverEntropy f Set.univ 𝒞 ≤ pcCoverEntropy f Set.univ ℬ + pcCondCoverEntropy f 𝒞 ℬ`
whenever `𝒞` is an `X`-open cover and `ℵ_{X̃}(ℬ) < ∞`. -/
theorem pcCoverEntropy_le_add_pcCondCoverEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {𝒞 ℬ : Set (Set (Set.Icc a b))} (h𝒞 : IsRelOpenCover Set.univ Set.univ 𝒞)
    (hℬfin : Dynamics.subcoverMincard f.regularPoints ℬ < ⊤) :
    pcCoverEntropy f Set.univ 𝒞 ≤
      pcCoverEntropy f Set.univ ℬ + pcCondCoverEntropy f 𝒞 ℬ := by
  have h𝒞fin : Dynamics.subcoverMincard f.regularPoints 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset (Set.subset_univ _) 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top isCompact_univ)
  have hne_reg : (Set.univ ∩ regularPointsOf f f.boundarySet).Nonempty := by
    simpa [f.regularPoints_eq] using f.nonempty_regularPoints
  have hmap_reg : MapsTo f (Set.univ ∩ regularPointsOf f f.boundarySet)
      (Set.univ ∩ regularPointsOf f f.boundarySet) := by
    simpa using mapsTo_regularPointsOf f f.boundarySet
  have h𝒞fin' : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒞 < ⊤ := by
    simpa [f.regularPoints_eq] using h𝒞fin
  have hℬfin' : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) ℬ < ⊤ := by
    simpa [f.regularPoints_eq] using hℬfin
  have htend_𝒞 := tendsto_coverEntropyOf hne_reg hmap_reg h𝒞fin'
  have htend_ℬ := tendsto_coverEntropyOf hne_reg hmap_reg hℬfin'
  have htend_cond := tendsto_pcCondCoverEntropy f h𝒞 ℬ
  have htend_sum := htend_ℬ.add htend_cond
  rw [pcCoverEntropy_def, pcCoverEntropy_def]
  refine le_of_tendsto_of_tendsto htend_𝒞 htend_sum (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hstep : Dynamics.subcoverMincard f.regularPoints (pcDynCover f f.boundarySet 𝒞 n) ≤
      Dynamics.subcoverMincard f.regularPoints (pcDynCover f f.boundarySet ℬ n) *
        pcCondMincard f (pcDynCover f f.boundarySet 𝒞 n) (pcDynCover f f.boundarySet ℬ n) := by
    have h1 : Dynamics.subcoverMincard f.regularPoints (pcDynCover f f.boundarySet 𝒞 n) ≤
        Dynamics.subcoverMincard f.regularPoints
          (pcJoin (pcDynCover f f.boundarySet ℬ n) (pcDynCover f f.boundarySet 𝒞 n)) :=
      (isCoverRefinement_pcJoin_right _ _).subcoverMincard_le f.regularPoints
    have h3 := condMincard_pcJoin_le f.regularPoints (pcDynCover f f.boundarySet ℬ n)
      (pcDynCover f f.boundarySet 𝒞 n) ({Set.univ} : Set (Set (Set.Icc a b)))
    have hjoin_eq :
        pcJoin (pcDynCover f f.boundarySet ℬ n) ({Set.univ} : Set (Set (Set.Icc a b))) =
          pcDynCover f f.boundarySet ℬ n := by
      ext E
      simp only [mem_pcJoin_iff, Set.mem_singleton_iff, exists_eq_left, Set.inter_univ]
      exact ⟨fun ⟨_, _, hB, rfl⟩ ↦ hB, fun hE ↦ by
        refine ⟨?_, E, hE, rfl⟩
        rw [pcDynCover_def] at hE
        exact (mem_sdiffEmpty_iff.mp hE).2⟩
    rw [condMincard_singleton_univ f.nonempty_regularPoints,
      condMincard_singleton_univ f.nonempty_regularPoints, hjoin_eq] at h3
    rw [pcCondMincard_def]
    exact h1.trans h3
  have hlt_𝒞n : Dynamics.subcoverMincard f.regularPoints (pcDynCover f f.boundarySet 𝒞 n) < ⊤ := by
    have h := subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := f.boundarySet) hmap_reg h𝒞fin' n
    have hsub : Set.univ ∩ regularPointsOf f f.boundarySet ⊆
        (Set.univ ∩ regularPointsOf f f.boundarySet) ∩ regularPointsOf f f.boundarySet :=
      fun _ hx ↦ ⟨hx, hx.2⟩
    simpa [f.regularPoints_eq] using
      (Dynamics.subcoverMincard_mono_subset hsub _).trans_lt h
  have hlt_ℬn : Dynamics.subcoverMincard f.regularPoints (pcDynCover f f.boundarySet ℬ n) < ⊤ := by
    have h := subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := f.boundarySet) hmap_reg hℬfin' n
    have hsub : Set.univ ∩ regularPointsOf f f.boundarySet ⊆
        (Set.univ ∩ regularPointsOf f f.boundarySet) ∩ regularPointsOf f f.boundarySet :=
      fun _ hx ↦ ⟨hx, hx.2⟩
    simpa [f.regularPoints_eq] using
      (Dynamics.subcoverMincard_mono_subset hsub _).trans_lt h
  have hlt_cond : pcCondMincard f (pcDynCover f f.boundarySet 𝒞 n)
      (pcDynCover f f.boundarySet ℬ n) < ⊤ :=
    condMincard_pcDynCover_lt_top (fun _ hx ↦ f.regularPoints_eq ▸ hx)
      f.mapsTo_regularPoints h𝒞fin ℬ n
  have hmul_lt : Dynamics.subcoverMincard f.regularPoints (pcDynCover f f.boundarySet ℬ n) *
      pcCondMincard f (pcDynCover f f.boundarySet 𝒞 n) (pcDynCover f f.boundarySet ℬ n) < ⊤ :=
    WithTop.mul_lt_top hlt_ℬn hlt_cond
  have hnat_le :
      (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 n)).toNat ≤
        (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
          (pcDynCover f f.boundarySet ℬ n)).toNat *
          (pcCondMincard f (pcDynCover f f.boundarySet 𝒞 n)
            (pcDynCover f f.boundarySet ℬ n)).toNat := by
    have h1 : (Dynamics.subcoverMincard f.regularPoints (pcDynCover f f.boundarySet 𝒞 n)).toNat ≤
        (Dynamics.subcoverMincard f.regularPoints (pcDynCover f f.boundarySet ℬ n) *
          pcCondMincard f (pcDynCover f f.boundarySet 𝒞 n)
            (pcDynCover f f.boundarySet ℬ n)).toNat :=
      ENat.toNat_le_toNat hstep hmul_lt.ne
    rw [ENat.toNat_mul] at h1
    simpa only [Set.univ_inter, f.regularPoints_eq] using h1
  have hpos_𝒞 : (0 : ℝ) <
      ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 n)).toNat : ℝ) := by
    refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ (by simpa [f.regularPoints_eq] using hlt_𝒞n.ne))
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne_reg))
  have hpos_ℬ : (0 : ℝ) <
      ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet ℬ n)).toNat : ℝ) := by
    refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ (by simpa [f.regularPoints_eq] using hlt_ℬn.ne))
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne_reg))
  have hpos_cond : (0 : ℝ) <
      ((pcCondMincard f (pcDynCover f f.boundarySet 𝒞 n)
        (pcDynCover f f.boundarySet ℬ n)).toNat : ℝ) :=
    Nat.cast_pos.mpr (ENat.toNat_pos
      (ne_of_gt (zero_lt_one.trans_le (one_le_pcCondMincard _ _ _))) hlt_cond.ne)
  have hlog := Real.log_le_log hpos_𝒞 (Nat.cast_le.mpr hnat_le)
  push_cast at hlog
  rw [Real.log_mul hpos_ℬ.ne' hpos_cond.ne'] at hlog
  exact hlog

/-- `Remark \ref{REMARK.TECH}` (`main.tex:1122`, `\eqref{FRANCISCA}`):
`pcEntropy f Set.univ ≤ ((pcCoverEntropy f Set.univ ℬ : ℝ) : EReal) + pcCondEntropy f ℬ`
whenever `ℵ_{X̃}(ℬ) < ∞`. -/
theorem pcEntropy_le_add_pcCondEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {ℬ : Set (Set (Set.Icc a b))} (hℬfin : Dynamics.subcoverMincard f.regularPoints ℬ < ⊤) :
    pcEntropy f Set.univ ≤
      ((pcCoverEntropy f Set.univ ℬ : ℝ) : EReal) + pcCondEntropy f ℬ := by
  rw [pcEntropy_def, entropyOf_def]
  refine iSup₂_le fun 𝒞 h𝒞 ↦ ?_
  have h1 : ((coverEntropyOf f f.boundarySet Set.univ 𝒞 : ℝ) : EReal) ≤
      ((pcCoverEntropy f Set.univ ℬ + pcCondCoverEntropy f 𝒞 ℬ : ℝ) : EReal) := by
    rw [← pcCoverEntropy_def]
    exact EReal.coe_le_coe_iff.mpr (pcCoverEntropy_le_add_pcCondCoverEntropy f h𝒞 hℬfin)
  rw [EReal.coe_add] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  exact le_iSup₂ (f := fun (𝒞 : Set (Set (Set.Icc a b)))
    (_ : IsRelOpenCover Set.univ Set.univ 𝒞) ↦ ((pcCondCoverEntropy f 𝒞 ℬ : ℝ) : EReal)) 𝒞 h𝒞

private lemma exists_min_subset_of_chain {ι β : Type*} {T : Finset ι} (hT : T.Nonempty)
    {F : ι → Set β} (hchain : ∀ a ∈ T, ∀ b ∈ T, F a ⊆ F b ∨ F b ⊆ F a) :
    ∃ m ∈ T, ∀ a ∈ T, F m ⊆ F a := by
  classical
  induction T using Finset.induction with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert x s hxs ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hms⟩ := ih hs fun a ha b hb ↦
        hchain a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      rcases hchain x (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hm) with hxm | hmx
      · refine ⟨x, Finset.mem_insert_self _ _, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact Subset.rfl
        · exact hxm.trans (hms a has)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact hmx
        · exact hms a has
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨x, Finset.mem_insert_self _ _, fun a ha ↦
        (Finset.mem_singleton.mp ha) ▸ Subset.rfl⟩

/-- Any non-empty finite intersection of order-connected subsets of a linear order coincides with
the intersection of just two of its factors. -/
theorem exists_pair_iInter_eq_of_ordConnected {ι α : Type*} [Finite ι] [Nonempty ι]
    [LinearOrder α] {S : ι → Set α} (hord : ∀ i, (S i).OrdConnected)
    (hne : (⋂ i, S i).Nonempty) :
    ∃ iL iR : ι, (⋂ i, S i) = S iL ∩ S iR := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := hne
  let L : ι → Set α := fun i ↦ {y ∈ S i | y ≤ x₀}
  let R : ι → Set α := fun i ↦ {y ∈ S i | x₀ ≤ y}
  have hLchain : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, L i ⊆ L j ∨ L j ⊆ L i := by
    intro i _ j _
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    obtain ⟨⟨y₁, hy1L, hy1n⟩, ⟨y₂, hy2L, hy2n⟩⟩ := hnot
    rcases le_total y₁ y₂ with h12 | h21
    · exact hy2n ⟨(hord i).out hy1L.1 (Set.mem_iInter.mp hx₀ i) ⟨h12, hy2L.2⟩, hy2L.2⟩
    · exact hy1n ⟨(hord j).out hy2L.1 (Set.mem_iInter.mp hx₀ j) ⟨h21, hy1L.2⟩, hy1L.2⟩
  have hRchain : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, R i ⊆ R j ∨ R j ⊆ R i := by
    intro i _ j _
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    obtain ⟨⟨y₁, hy1R, hy1n⟩, ⟨y₂, hy2R, hy2n⟩⟩ := hnot
    rcases le_total y₁ y₂ with h12 | h21
    · exact hy1n ⟨(hord j).out (Set.mem_iInter.mp hx₀ j) hy2R.1 ⟨hy1R.2, h12⟩, hy1R.2⟩
    · exact hy2n ⟨(hord i).out (Set.mem_iInter.mp hx₀ i) hy1R.1 ⟨hy2R.2, h21⟩, hy2R.2⟩
  obtain ⟨iL, _, hiL⟩ := exists_min_subset_of_chain Finset.univ_nonempty hLchain
  obtain ⟨iR, _, hiR⟩ := exists_min_subset_of_chain Finset.univ_nonempty hRchain
  refine ⟨iL, iR, Set.Subset.antisymm
    (fun y hy ↦ ⟨Set.mem_iInter.mp hy iL, Set.mem_iInter.mp hy iR⟩)
    fun y hy ↦ Set.mem_iInter.mpr fun i ↦ ?_⟩
  rcases le_total y x₀ with hyx | hxy
  · exact (hiL i (Finset.mem_univ i) ⟨hy.1, hyx⟩).1
  · exact (hiR i (Finset.mem_univ i) ⟨hy.2, hxy⟩).1

private lemma isOpen_and_ordConnected_ball_Icc {a b : ℝ} (x : Set.Icc a b) (r : ℝ) :
    IsOpen (Metric.ball x r) ∧ (Metric.ball x r).OrdConnected := by
  refine ⟨Metric.isOpen_ball, ⟨fun u hu v hv w hw ↦ ?_⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hu hv ⊢
  have hu' := abs_lt.mp hu
  have hv' := abs_lt.mp hv
  have hwu : (u : ℝ) ≤ w := Subtype.coe_le_coe.mpr hw.1
  have hwv : (w : ℝ) ≤ v := Subtype.coe_le_coe.mpr hw.2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_log_nat_mul_sq_div {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ Real.log (((n * k) ^ 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst_div : Tendsto (fun n : ℕ ↦ (2 * Real.log (k : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      2 * (Real.log (n : ℝ) / (n : ℝ)) + (2 * Real.log (k : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul hlog_div).add hconst_div
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmulpos : (0 : ℝ) < (n : ℝ) * (k : ℝ) := mul_pos hnpos hkpos
  push_cast
  rw [Real.log_pow, Real.log_mul hnpos.ne' hkpos.ne']
  ring

private lemma mem_pcDynCover_of_iInter {α : Type*} {g : α → α} {Δ : Set α} {𝒞 : Set (Set α)}
    {n : ℕ} (hn : 1 ≤ n) {C : Fin n → Set α} (hC : ∀ j, C j ∈ 𝒞)
    (hne : (⋂ j : Fin n, (g^[j.1]) ⁻¹' (C j \ Δ)).Nonempty) :
    (⋂ j : Fin n, (g^[j.1]) ⁻¹' (C j \ Δ)) ∈ pcDynCover g Δ 𝒞 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
  refine ⟨hne, fun j ↦ (g^[j.1]) ⁻¹' (C j \ Δ), fun j ↦ ?_, rfl⟩
  obtain ⟨x, hx⟩ := hne
  have hxj := Set.mem_iInter.mp hx j
  exact mem_pcPreimage_iff.mpr ⟨⟨x, hxj⟩, C j \ Δ,
    mem_pcSdiff_iff.mpr ⟨⟨g^[j.1] x, hxj⟩, C j, hC j, rfl⟩, rfl⟩

/-- `Lemma \ref{TECH.C.E}` (`main.tex:1129-1158`), cover version: for a piecewise strictly
monotone `PcMap` `f` and any `X`-open cover `𝒞`, `pcCondCoverEntropy f 𝒞 f.naturalCover = 0`. -/
theorem pcCondCoverEntropy_naturalCover_eq_zero {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseStrictMono f)
    {𝒞 : Set (Set (Set.Icc a b))} (h𝒞 : IsRelOpenCover Set.univ Set.univ 𝒞) :
    pcCondCoverEntropy f 𝒞 f.naturalCover = 0 := by
  classical
  obtain ⟨δ, hδ, hleb⟩ := exists_lebesgue_number_relOpenCover isCompact_univ h𝒞
  have hball_cov : IsRelOpenCover Set.univ Set.univ
      (Set.range fun x : Set.Icc a b ↦ Metric.ball x (δ / 2)) := by
    rw [isRelOpenCover_univ_iff, isPcCover_iff, isCollection_iff]
    refine ⟨⟨?_, ?_, fun x _ ↦ ?_⟩, ?_⟩
    · rintro ⟨x, hx⟩
      exact Set.notMem_empty x (hx ▸ Metric.mem_ball_self (half_pos hδ))
    · exact ⟨Metric.ball (PcMap.leftEnd (hab := hab)) (δ / 2), PcMap.leftEnd (hab := hab), rfl⟩
    · exact Set.mem_sUnion.mpr
        ⟨Metric.ball x (δ / 2), ⟨x, rfl⟩, Metric.mem_ball_self (half_pos hδ)⟩
    · rintro _ ⟨x, rfl⟩
      exact Metric.isOpen_ball
  obtain ⟨ℬ, hℬsub, hℬcov⟩ := hball_cov.exists_finite_subcover isCompact_univ
  have hℬne : ℬ.Nonempty := by
    obtain ⟨B, hBℬ, _⟩ := Set.mem_iUnion₂.mp (hℬcov (Set.mem_univ (PcMap.leftEnd (hab := hab))))
    exact ⟨B, hBℬ⟩
  have hℬcard : 1 ≤ ℬ.card := Finset.card_pos.mpr hℬne
  have href : Dynamics.IsCoverRefinement (ℬ : Set (Set (Set.Icc a b))) 𝒞 := by
    intro B hB
    obtain ⟨x, rfl⟩ := hℬsub hB
    obtain ⟨C, hC𝒞, hball⟩ := hleb x (Set.mem_univ x)
    exact ⟨C, hC𝒞, (Metric.ball_subset_ball (half_le_self hδ.le)).trans hball⟩
  have hℬord : ∀ B ∈ ℬ, IsOpen B ∧ B.OrdConnected := fun B hB ↦ by
    obtain ⟨x, rfl⟩ := hℬsub hB
    exact isOpen_and_ordConnected_ball_Icc x (δ / 2)
  have hℬfin_sub : Dynamics.subcoverMincard f.regularPoints (ℬ : Set (Set (Set.Icc a b))) < ⊤ := by
    refine (Dynamics.subcoverMincard_le_card (Set.Subset.refl _) ?_).trans_lt (WithTop.coe_lt_top _)
    exact fun x _ ↦ hℬcov (Set.mem_univ x)
  have h𝒞fin : Dynamics.subcoverMincard f.regularPoints 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset (Set.subset_univ _) 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top isCompact_univ)
  have hle_cond : pcCondCoverEntropy f 𝒞 f.naturalCover ≤
      pcCondCoverEntropy f (ℬ : Set (Set (Set.Icc a b))) f.naturalCover :=
    condCoverEntropyOf_le_of_isCoverRefinement (fun _ hx ↦ f.regularPoints_eq ▸ hx)
      f.mapsTo_regularPoints h𝒞fin hℬfin_sub href f.naturalCover
  have hbound : ∀ n : ℕ, 1 ≤ n →
      pcCondMincard f (pcDynCover f f.boundarySet (ℬ : Set (Set (Set.Icc a b))) n)
        (pcDynCover f f.boundarySet f.naturalCover n) ≤ (((n * ℬ.card) ^ 2 : ℕ) : ℕ∞) := by
    intro n hn
    have hn_pos : 0 < n := hn
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hpow_ge : 1 ≤ (n * ℬ.card) ^ 2 :=
      Nat.one_le_pow 2 (n * ℬ.card) (Nat.mul_pos hn_pos hℬcard)
    refine condMincard_le_of_forall (by exact_mod_cast hpow_ge) fun D hD ↦ ?_
    have hD_open := isOpen_mem_pcDynCover_naturalCover f hn hD
    have hD_ord := hf.ordConnected_mem_pcDynCover_naturalCover hn hD
    have hD_sub : D ⊆ (f.iterBoundarySet n)ᶜ := by
      rw [← sUnion_pcDynCover_naturalCover f hn]
      exact Set.subset_sUnion_of_mem hD
    have hD_reg : ∀ x ∈ D, ∀ j : Fin n, f^[j.1] x ∉ f.boundarySet := fun x hxD j hbd ↦
      hD_sub hxD (f.mem_iterBoundarySet_iff.mpr ⟨j.1, j.isLt, hbd⟩)
    let pairSet : (Fin n × ℬ) × (Fin n × ℬ) → Set (Set.Icc a b) := fun p ↦
      ((f^[p.1.1.1]) ⁻¹' p.1.2.1 ∩ D) ∩ ((f^[p.2.1.1]) ⁻¹' p.2.2.1 ∩ D)
    let goodPairs : Finset ((Fin n × ℬ) × (Fin n × ℬ)) :=
      Finset.univ.filter fun p ↦
        ∃ E ∈ pcDynCover f f.boundarySet (ℬ : Set (Set (Set.Icc a b))) n, pairSet p = E ∩ D
    have hgood : ∀ p : goodPairs,
        ∃ E ∈ pcDynCover f f.boundarySet (ℬ : Set (Set (Set.Icc a b))) n,
          pairSet p.1 = E ∩ D := fun p ↦ (Finset.mem_filter.mp p.2).2
    choose E_of hE_mem hE_eq using hgood
    let ℋ : Finset (Set (Set.Icc a b)) := goodPairs.attach.image E_of
    have hℋ_sub : (ℋ : Set (Set (Set.Icc a b))) ⊆
        pcDynCover f f.boundarySet (ℬ : Set (Set (Set.Icc a b))) n := by
      intro E hE
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hE) with ⟨p, _, rfl⟩
      exact hE_mem p
    have hℋ_cov : D ∩ f.regularPoints ⊆ ⋃ E ∈ ℋ, E := by
      intro x ⟨hxD, hxreg⟩
      have hx_piece : ∀ j : Fin n, ∃ B ∈ ℬ, f^[j.1] x ∈ B := fun j ↦ by
        obtain ⟨B, hBℬ, hxB⟩ := Set.mem_iUnion₂.mp (hℬcov (Set.mem_univ (f^[j.1] x)))
        exact ⟨B, hBℬ, hxB⟩
      choose B_x hB_x hxB_x using hx_piece
      let E_x : Set (Set.Icc a b) := ⋂ j : Fin n, (f^[j.1]) ⁻¹' (B_x j \ f.boundarySet)
      have hEx_mem : E_x ∈ pcDynCover f f.boundarySet (ℬ : Set (Set (Set.Icc a b))) n :=
        mem_pcDynCover_of_iInter hn hB_x ⟨x, Set.mem_iInter.mpr fun j ↦
          ⟨hxB_x j, f.mem_regularPoints_iff.mp hxreg j.1⟩⟩
      let S : Fin n → Set (Set.Icc a b) := fun j ↦ (f^[j.1]) ⁻¹' (B_x j) ∩ D
      have hS_ord : ∀ j : Fin n, (S j).OrdConnected := fun j ↦
        (hf.isOpen_and_ordConnected_preimage_inter (Nat.le_of_lt j.isLt)
          (hℬord _ (hB_x j)).1 (hℬord _ (hB_x j)).2 hD_open hD_ord hD_sub).2
      have hEx_inter : E_x ∩ D = ⋂ j : Fin n, S j := by
        ext y
        simp only [E_x, S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff]
        constructor
        · rintro ⟨hyE, hyD⟩ j
          exact ⟨(hyE j).1, hyD⟩
        · intro hy
          have hyD : y ∈ D := (hy ⟨0, hn_pos⟩).2
          exact ⟨fun j ↦ ⟨(hy j).1, hD_reg y hyD j⟩, hyD⟩
      have hSne : (⋂ j : Fin n, S j).Nonempty := by
        rw [← hEx_inter]
        exact ⟨x, Set.mem_iInter.mpr fun j ↦ ⟨hxB_x j, f.mem_regularPoints_iff.mp hxreg j.1⟩, hxD⟩
      obtain ⟨jL, jR, hpair_eq⟩ := exists_pair_iInter_eq_of_ordConnected hS_ord hSne
      let p : (Fin n × ℬ) × (Fin n × ℬ) :=
        ((jL, ⟨B_x jL, hB_x jL⟩), (jR, ⟨B_x jR, hB_x jR⟩))
      have hp_eq : pairSet p = E_x ∩ D := by
        rw [hEx_inter, hpair_eq]
      have hp_good : p ∈ goodPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, E_x, hEx_mem, hp_eq⟩
      have hx_pair : x ∈ pairSet p := by
        rw [hp_eq]
        exact ⟨Set.mem_iInter.mpr fun j ↦ ⟨hxB_x j, f.mem_regularPoints_iff.mp hxreg j.1⟩, hxD⟩
      have hx_Eof : x ∈ E_of ⟨p, hp_good⟩ := by
        have hx' : x ∈ E_of ⟨p, hp_good⟩ ∩ D := (hE_eq ⟨p, hp_good⟩) ▸ hx_pair
        exact hx'.1
      exact Set.mem_iUnion₂.mpr
        ⟨E_of ⟨p, hp_good⟩, Finset.mem_image_of_mem E_of (Finset.mem_attach goodPairs _), hx_Eof⟩
    refine (Dynamics.subcoverMincard_le_card hℋ_sub hℋ_cov).trans ?_
    have hcard : ℋ.card ≤ (n * ℬ.card) ^ 2 := by
      calc
        ℋ.card ≤ goodPairs.attach.card := Finset.card_image_le
        _ = goodPairs.card := by simp
        _ ≤ (Finset.univ : Finset ((Fin n × ℬ) × (Fin n × ℬ))).card := Finset.card_filter_le _ _
        _ = (n * ℬ.card) ^ 2 := by simp [sq]
    exact_mod_cast hcard
  have hzero : pcCondCoverEntropy f (ℬ : Set (Set (Set.Icc a b))) f.naturalCover ≤ 0 := by
    have htend_ℬ := tendsto_condCoverEntropyOf (fun _ hx ↦ f.regularPoints_eq ▸ hx)
      f.mapsTo_regularPoints hℬfin_sub f.naturalCover
    refine le_of_tendsto_of_tendsto htend_ℬ (tendsto_log_nat_mul_sq_div hℬcard)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hlt_n := condMincard_pcDynCover_lt_top (fun _ hx ↦ f.regularPoints_eq ▸ hx)
      f.mapsTo_regularPoints hℬfin_sub f.naturalCover n
    have hpos_n : (0 : ℝ) < ((pcCondMincard f
        (pcDynCover f f.boundarySet (ℬ : Set (Set (Set.Icc a b))) n)
        (pcDynCover f f.boundarySet f.naturalCover n)).toNat : ℝ) :=
      Nat.cast_pos.mpr (ENat.toNat_pos
        (ne_of_gt (zero_lt_one.trans_le (one_le_pcCondMincard _ _ _))) hlt_n.ne)
    have hnat_le : (pcCondMincard f
        (pcDynCover f f.boundarySet (ℬ : Set (Set (Set.Icc a b))) n)
        (pcDynCover f f.boundarySet f.naturalCover n)).toNat ≤ (n * ℬ.card) ^ 2 :=
      ENat.toNat_le_of_le_natCast (hbound n hn)
    exact Real.log_le_log hpos_n (Nat.cast_le.mpr hnat_le)
  exact le_antisymm (hle_cond.trans hzero) (pcCondCoverEntropy_nonneg f 𝒞 f.naturalCover)

/-- `Lemma \ref{TECH.C.E}` (`main.tex:1129-1158`), conditional-entropy version:
for every piecewise strictly monotone `PcMap` `f`, `pcCondEntropy f f.naturalCover = 0`. -/
theorem pcCondEntropy_naturalCover_eq_zero {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseStrictMono f) :
    pcCondEntropy f f.naturalCover = 0 := by
  refine le_antisymm ?_ (pcCondEntropy_nonneg f f.naturalCover)
  refine iSup₂_le fun 𝒞 h𝒞 ↦ ?_
  rw [pcCondCoverEntropy_naturalCover_eq_zero hf h𝒞]
  rfl

end RemarkTechAndTechCE

end Papers.arxiv_2404_10867
