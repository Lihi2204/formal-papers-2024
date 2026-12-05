module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert P. Streit, Vijay K. Garg, "The
   Polymatroid Representation of a Greedoid, and Associated Galois Connections",
   arXiv:2411.15363, https://arxiv.org/abs/2411.15363. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15363.AlignmentOptimism
public import Papers.arxiv_2411_15363.GreedyTheory
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup

/-!
# Greedy Representation and Main Result 1 (arXiv:2411.15363)

This module formalizes the greedy representation `greedyRep` (`ρ̈`) and proves Main Result 1
(`thm:lp-greedy=>pm-greedoid` / `mr:lp-greedy=>pm-greedoid`) of Streit–Garg (`arXiv:2411.15363`)
under standard Lean axioms:

- Proposition `prop:greedy-aligned-rep`: evaluation of `greedyRep` on feasible supports and its
  continuation/marginal-return characterization (`greedyRep_toFinset`,
  `mem_cont_iff_marginalReturn_greedyRep_eq_one`, `marginalReturn_greedyRep_eq_zero_or_ge_one`).
- Lemma `lem:opt-min-floor`: `⌊greedyRep G X⌋ = G.basisRank X` and every `greedyRep G X`-optimal
  flat minimizes `F ↦ G.flatRank F + minorBasisRank G F X` over all flats.
- Lemma `lem:floor-psi-min-lattice`: submodularity of `F ↦ G.flatRank F + minorBasisRank G F X`
  and sublattice closure of its minimizers.
- Lemma `lem:big-stick`: uniqueness, monotonicity, continuation disjointness, and quotient-word
  factorization of the unique `greedyRep G X`-optimal flat `greedyRepOptFlat G X`.
- Proposition `prop:gr-monotonicity`: monotonicity of `greedyRep G`.
- Step-increment lemma for `r(F_X) + b_{F_X}(X)` and Lemma `lem:key-lemma`: rank-increment
  superadditivity along subsets via contraction minors and greedy optimization.
- Main Result 1 (`isPolymatroidFn_greedyRep`, `isPolymatroidRep_greedyRep`,
  `isAlignedRep_greedyRep`, `exists_isAlignedRep_of_isLocalPoset_of_greedyOptimal`): every local
  poset greedoid on which the greedy algorithm solves all linear optimizations admits an aligned
  polymatroid representation.
-/

public section

namespace Papers.arxiv_2411_15363

open PaperLib.Greedoid PaperLib.Greedoid.LanguageGreedoid

variable {α : Type*} [DecidableEq α]

/-! ### Private Flat-Lattice and `psiFn` Helpers -/

private theorem flatInf_le_left [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : hI.flatInf F₁ F₂ ≤ F₁ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  have h1 := hI.kernelClosure_mono
    (Finset.inter_subset_left (s₁ := G.flatKappa F₁) (s₂ := G.flatKappa F₂))
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F₁), hI.kappaInv_flatKappa] at h1

private theorem flatInf_le_right [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : hI.flatInf F₁ F₂ ≤ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  have h1 := hI.kernelClosure_mono
    (Finset.inter_subset_right (s₁ := G.flatKappa F₁) (s₂ := G.flatKappa F₂))
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F₂), hI.kappaInv_flatKappa] at h1

private theorem le_flatInf [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {F F₁ F₂ : G.Flat} (h1 : F ≤ F₁) (h2 : F ≤ F₂) : F ≤ hI.flatInf F₁ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  exact (G.isPartialAlphabet_flatKappa F).subset_kernelClosure.trans
    (hI.kernelClosure_mono (Finset.subset_inter (hI.flat_le_iff_flatKappa_subset.mp h1)
      (hI.flat_le_iff_flatKappa_subset.mp h2)))

private theorem le_flatSup_left [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : F₁ ≤ hI.flatSup F₁ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatSup]
  exact (G.isPartialAlphabet_flatKappa F₁).subset_kernelClosure.trans
    (hI.kernelClosure_mono Finset.subset_union_left)

private theorem le_flatSup_right [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : F₂ ≤ hI.flatSup F₁ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatSup]
  exact (G.isPartialAlphabet_flatKappa F₂).subset_kernelClosure.trans
    (hI.kernelClosure_mono Finset.subset_union_right)

private theorem flatSup_le [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {F F₁ F₂ : G.Flat} (h1 : F₁ ≤ F) (h2 : F₂ ≤ F) : hI.flatSup F₁ F₂ ≤ F := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatSup]
  have hmono := hI.kernelClosure_mono (Finset.union_subset (hI.flat_le_iff_flatKappa_subset.mp h1)
    (hI.flat_le_iff_flatKappa_subset.mp h2))
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F), hI.kappaInv_flatKappa] at hmono

private theorem flat_eq_of_le_of_flatRank_eq [Finite α] {G : LanguageGreedoid α} {F₁ F₂ : G.Flat}
    (hle : F₁ ≤ F₂) (hr : G.flatRank F₁ = G.flatRank F₂) : F₁ = F₂ := by
  by_contra hne
  have hlt := G.flatRank_strictMono (lt_of_le_of_ne hle hne)
  omega

private theorem mem_flatCont_of_covBy_not_le [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {F : G.Flat} {u : List α} {x : α} (hu : u ∈ G.words)
    (hux : u ++ [x] ∈ G.words) (hle : G.toFlat u hu ≤ F)
    (hnot : ¬ G.toFlat (u ++ [x]) hux ≤ F) : x ∈ G.flatCont F := by
  have hcov : G.toFlat u hu ⋖ G.toFlat (u ++ [x]) hux := by
    rw [G.covBy_iff_le_and_flatRank_eq, G.flatRank_toFlat hu, G.flatRank_toFlat hux]
    exact ⟨G.toFlat_le_append hux, by simp⟩
  have hmeet : G.toFlat u hu = hI.flatInf F (G.toFlat (u ++ [x]) hux) := by
    rcases hcov.eq_or_eq (le_flatInf hI hle hcov.le) (flatInf_le_right hI F _) with heq | heq
    · exact heq.symm
    · exfalso; exact hnot (heq ▸ flatInf_le_left hI F _)
  exact forking_lemma hI hu hmeet hux le_rfl

private theorem psiFn_eq_floor_add_frac [Fintype α] (G : LanguageGreedoid α) (F : G.Flat)
    (X : Finset α) :
    psiFn G F X =
      ((G.flatRank F + minorBasisRank G F X : ℕ) : ℝ) +
        (minorBasisRank G F X : ℝ) / ((G.greedoidRank : ℝ) + 1) := by
  rw [psiFn_def, Nat.cast_add]; ring

private theorem psiFn_lt_of_floor_lt [Fintype α] (G : LanguageGreedoid α)
    {F₁ F₂ : G.Flat} {X₁ X₂ : Finset α}
    (hlt : G.flatRank F₁ + minorBasisRank G F₁ X₁ < G.flatRank F₂ + minorBasisRank G F₂ X₂) :
    psiFn G F₁ X₁ < psiFn G F₂ X₂ := by
  have hlt1 : psiFn G F₁ X₁ < (Int.floor (psiFn G F₁ X₁) : ℝ) + 1 := Int.lt_floor_add_one _
  have hle2 : (Int.floor (psiFn G F₂ X₂) : ℝ) ≤ psiFn G F₂ X₂ := Int.floor_le _
  rw [floor_psiFn] at hlt1 hle2
  have hcast : ((G.flatRank F₁ + minorBasisRank G F₁ X₁ : ℤ) : ℝ) + 1 ≤
      ((G.flatRank F₂ + minorBasisRank G F₂ X₂ : ℤ) : ℝ) := by
    exact_mod_cast (show (G.flatRank F₁ + minorBasisRank G F₁ X₁ : ℤ) + 1 ≤
      (G.flatRank F₂ + minorBasisRank G F₂ X₂ : ℤ) by omega)
  linarith

private theorem floor_le_of_psiFn_le [Fintype α] (G : LanguageGreedoid α)
    {F₁ F₂ : G.Flat} {X₁ X₂ : Finset α} (hle : psiFn G F₁ X₁ ≤ psiFn G F₂ X₂) :
    G.flatRank F₁ + minorBasisRank G F₁ X₁ ≤ G.flatRank F₂ + minorBasisRank G F₂ X₂ := by
  by_contra hgt; push Not at hgt
  exact absurd hle (not_le_of_gt (psiFn_lt_of_floor_lt G hgt))

private theorem minorBasisRank_toFlat_toFinset [Fintype α] (G : LanguageGreedoid α)
    {w : List α} (hw : w ∈ G.words) : minorBasisRank G (G.toFlat w hw) w.toFinset = 0 := by
  rw [minorBasisRank_def]
  obtain ⟨s, hs, hcard⟩ :=
    (G.flatMinor (G.toFlat w hw)).exists_basic_card_inter_eq_basisRank w.toFinset
  rw [← hcard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxs, hxw⟩ := Finset.mem_inter.mp hx
  exact (List.nodup_append.mp (G.nodup ((G.mem_flatMinor_iff hw).mp hs.mem))).2.2 x
    (List.mem_toFinset.mp hxw) x (List.mem_toFinset.mp hxs) rfl

private theorem minorBasisRank_mono [Fintype α] (G : LanguageGreedoid α) (F : G.Flat) :
    Monotone (minorBasisRank G F) := fun _ _ hXY ↦ by
  rw [minorBasisRank_def, minorBasisRank_def]; exact (G.flatMinor F).basisRank_mono hXY

private theorem minorBasisRank_insert_le [Fintype α] (G : LanguageGreedoid α) (F : G.Flat)
    (X : Finset α) (x : α) : minorBasisRank G F (insert x X) ≤ minorBasisRank G F X + 1 := by
  rw [minorBasisRank_def, minorBasisRank_def]; exact (G.flatMinor F).basisRank_insert_le X x

private theorem basisRank_union_flatKappa_eq [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {F₁ F₂ : G.Flat} :
    G.basisRank (G.flatKappa F₁ ∪ G.flatKappa F₂) =
      G.basisRank (G.flatKappa (hI.flatSup F₁ F₂)) := by
  have hpa := G.isPartialAlphabet_union (G.isPartialAlphabet_flatKappa F₁)
    (G.isPartialAlphabet_flatKappa F₂)
  apply le_antisymm
  · exact G.basisRank_mono (hI.flatKappa_flatSup F₁ F₂ ▸ hpa.subset_kernelClosure)
  · rw [hI.basisRank_flatKappa]
    have hflat_eq : hI.flatSup F₁ F₂ = hI.kappaInv (G.flatKappa F₁ ∪ G.flatKappa F₂) :=
      hI.flatKappa_injective (by
        rw [hI.flatKappa_flatSup, hI.flatKappa_kappaInv_eq_kernelClosure])
    rw [hflat_eq, hI.flatRank_kappaInv]; exact G.rank_le_basisRank _

/-! ### Proposition `prop:greedy-aligned-rep` -/

/-- For any feasible word `w`, `ψ_{[w]}(w.toFinset) = |w|`. -/
theorem psiFn_toFlat_toFinset [Fintype α] (G : LanguageGreedoid α) {w : List α}
    (hw : w ∈ G.words) : psiFn G (G.toFlat w hw) w.toFinset = (w.length : ℝ) := by
  rw [psiFn_def, G.flatRank_toFlat hw, minorBasisRank_toFlat_toFinset G hw]; simp

/-- Proposition `prop:greedy-aligned-rep` (evaluation on feasible supports):
for every feasible word `w ∈ G.words`, `greedyRep G w.toFinset = |w|`. -/
theorem greedyRep_toFinset [Fintype α] (G : LanguageGreedoid α) {w : List α} (hw : w ∈ G.words) :
    greedyRep G w.toFinset = (w.length : ℝ) := by
  apply le_antisymm
  · rw [← psiFn_toFlat_toFinset G hw]
    exact greedyRep_le G ((isGreedyRepFeasible_def G _ _).mpr ⟨w, hw, rfl, Finset.Subset.rfl⟩)
  · obtain ⟨F, hF_feas, hF_eq⟩ := exists_greedyRep_optimal G w.toFinset
    rw [hF_eq]
    obtain ⟨β, hβ, rfl, hβ_sub⟩ := (isGreedyRepFeasible_def G _ _).mp hF_feas
    have hβ_le : β.length ≤ w.length := by
      rw [G.length_eq_card_toFinset hβ, G.length_eq_card_toFinset hw]
      exact Finset.card_le_card hβ_sub
    obtain ⟨γ, hγ_sub, hβγ, hlen⟩ := G.exists_append_of_length_le hw hβ hβ_le
    have hγ_minor : γ ∈ (G.flatMinor (G.toFlat β hβ)).words := (G.mem_flatMinor_iff hβ).mpr hβγ
    have hb_ge : w.length - β.length ≤ minorBasisRank G (G.toFlat β hβ) w.toFinset := by
      rw [minorBasisRank_def]
      have h1 := (G.flatMinor (G.toFlat β hβ)).card_inter_le_basisRank hγ_minor w.toFinset
      rw [Finset.inter_eq_left.mpr (hγ_sub.trans Finset.sdiff_subset),
        ← (G.flatMinor (G.toFlat β hβ)).length_eq_card_toFinset hγ_minor] at h1
      simp only [List.length_append] at hlen; omega
    rw [psiFn_def, G.flatRank_toFlat hβ]
    have h1 : (0 : ℝ) < 1 / ((G.greedoidRank : ℝ) + 1) := by positivity
    have hb_real : (w.length : ℝ) - (β.length : ℝ) ≤
        (minorBasisRank G (G.toFlat β hβ) w.toFinset : ℝ) := by
      rw [← Nat.cast_sub hβ_le]; exact Nat.cast_le.mpr hb_ge
    have hnonneg : (0 : ℝ) ≤ (minorBasisRank G (G.toFlat β hβ) w.toFinset : ℝ) := by positivity
    nlinarith

/-- Helper for `prop:greedy-aligned-rep`: if `x ∉ G.cont w`, then `[w]` is also
`greedyRep G (insert x w.toFinset)`-optimal. -/
private theorem greedyRep_insert_toFinset_of_notMem_cont [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) {w : List α} (hw : w ∈ G.words)
    {x : α} (hx : x ∉ G.cont w) :
    greedyRep G (insert x w.toFinset) = psiFn G (G.toFlat w hw) (insert x w.toFinset) := by
  apply le_antisymm
    (greedyRep_le G ((isGreedyRepFeasible_def G _ _).mpr ⟨w, hw, rfl, Finset.subset_insert x _⟩))
  obtain ⟨F, hF_feas, hF_eq⟩ := exists_greedyRep_optimal G (insert x w.toFinset)
  rw [hF_eq]
  by_cases hxK : x ∈ G.flatKappa (G.toFlat w hw)
  · have hminor0 : minorBasisRank G (G.toFlat w hw) (insert x w.toFinset) = 0 := by
      rw [minorBasisRank_eq_sub_flatRank hI,
        Finset.union_eq_left.mpr (Finset.insert_subset hxK (G.toFinset_subset_flatKappa hw)),
        hI.basisRank_flatKappa, Nat.sub_self]
    rw [psiFn_def, G.flatRank_toFlat hw, hminor0, psiFn_eq_floor_add_frac,
      flatRank_add_minorBasisRank hI]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hble : (w.length : ℝ) ≤ (G.basisRank (G.flatKappa F ∪ insert x w.toFinset) : ℝ) :=
      Nat.cast_le.mpr (G.basisRank_toFinset hw ▸
        G.basisRank_mono ((Finset.subset_insert x _).trans Finset.subset_union_right))
    have hfrac : (0 : ℝ) ≤ (minorBasisRank G F (insert x w.toFinset) : ℝ) /
        ((G.greedoidRank : ℝ) + 1) := by positivity
    linarith
  · obtain ⟨β, hβ, rfl, hβ_sub⟩ := (isGreedyRepFeasible_def G _ _).mp hF_feas
    have hx_not_β : x ∉ β := by
      intro hxβ
      obtain ⟨β₁, β₂, rfl⟩ := List.append_of_mem hxβ
      have hβ₁x : β₁ ++ [x] ∈ G.words := G.prefix_closed (by simpa [List.append_assoc] using hβ)
      have hβ₁ : β₁ ∈ G.words := G.prefix_closed hβ₁x
      have hβ₁_sub : β₁.toFinset ⊆ w.toFinset := fun a ha ↦
        (Finset.mem_insert.mp (hβ_sub (List.mem_toFinset.mpr
          (List.mem_append_left (x :: β₂) (List.mem_toFinset.mp ha))))).resolve_left
          (fun h ↦ G.notMem_of_append_singleton_mem hβ₁x (h ▸ List.mem_toFinset.mp ha))
      have hle := hI.toFlat_le_of_support_subset_flatKappa hβ₁
        (hβ₁_sub.trans (G.toFinset_subset_flatKappa hw))
      have hnot : ¬ G.toFlat (β₁ ++ [x]) hβ₁x ≤ G.toFlat w hw := fun h ↦
        hxK (hI.flat_le_iff_flatKappa_subset.mp h (G.toFinset_subset_flatKappa hβ₁x (by simp)))
      have hcont := mem_flatCont_of_covBy_not_le hI hβ₁ hβ₁x hle hnot
      rw [G.flatCont_toFlat hw] at hcont; exact hx hcont
    have hβ_sub_w : β.toFinset ⊆ w.toFinset := fun a ha ↦
      (Finset.mem_insert.mp (hβ_sub ha)).resolve_left
        (fun h ↦ hx_not_β (h ▸ List.mem_toFinset.mp ha))
    have hβ_le_w := hI.toFlat_le_of_support_subset_flatKappa hβ
      (hβ_sub_w.trans (G.toFinset_subset_flatKappa hw))
    have hb_pm := ((greedyOptimal_iff_basisRank_matroid_and_closed G).mp hGO).1
    have hmr_le := hb_pm.marginalReturn_le_of_subset
      (Finset.union_subset_union_left (t := w.toFinset)
        (hI.flat_le_iff_flatKappa_subset.mp hβ_le_w)) x
    rw [marginalReturn_def, marginalReturn_def, ← Finset.union_insert, ← Finset.union_insert]
      at hmr_le
    have hmr_minor :
        (minorBasisRank G (G.toFlat w hw) (insert x w.toFinset) : ℝ) -
            (minorBasisRank G (G.toFlat w hw) w.toFinset : ℝ) ≤
          (minorBasisRank G (G.toFlat β hβ) (insert x w.toFinset) : ℝ) -
            (minorBasisRank G (G.toFlat β hβ) w.toFinset : ℝ) := by
      have hc1 : (G.flatRank (G.toFlat β hβ) : ℝ) +
          (minorBasisRank G (G.toFlat β hβ) w.toFinset : ℝ) =
          (G.basisRank (G.flatKappa (G.toFlat β hβ) ∪ w.toFinset) : ℝ) := by
        exact_mod_cast flatRank_add_minorBasisRank hI (G.toFlat β hβ) w.toFinset
      have hc2 : (G.flatRank (G.toFlat β hβ) : ℝ) +
          (minorBasisRank G (G.toFlat β hβ) (insert x w.toFinset) : ℝ) =
          (G.basisRank (G.flatKappa (G.toFlat β hβ) ∪ insert x w.toFinset) : ℝ) := by
        exact_mod_cast flatRank_add_minorBasisRank hI (G.toFlat β hβ) (insert x w.toFinset)
      have hc3 : (G.flatRank (G.toFlat w hw) : ℝ) +
          (minorBasisRank G (G.toFlat w hw) w.toFinset : ℝ) =
          (G.basisRank (G.flatKappa (G.toFlat w hw) ∪ w.toFinset) : ℝ) := by
        exact_mod_cast flatRank_add_minorBasisRank hI (G.toFlat w hw) w.toFinset
      have hc4 : (G.flatRank (G.toFlat w hw) : ℝ) +
          (minorBasisRank G (G.toFlat w hw) (insert x w.toFinset) : ℝ) =
          (G.basisRank (G.flatKappa (G.toFlat w hw) ∪ insert x w.toFinset) : ℝ) := by
        exact_mod_cast flatRank_add_minorBasisRank hI (G.toFlat w hw) (insert x w.toFinset)
      linarith
    have hpsi_w_le : psiFn G (G.toFlat w hw) w.toFinset ≤ psiFn G (G.toFlat β hβ) w.toFinset := by
      rw [psiFn_toFlat_toFinset G hw, ← greedyRep_toFinset G hw]
      exact greedyRep_le G ((isGreedyRepFeasible_def G _ _).mpr ⟨β, hβ, rfl, hβ_sub_w⟩)
    have hc_nonneg : (0 : ℝ) ≤ 1 + 1 / ((G.greedoidRank : ℝ) + 1) := by positivity
    rw [psiFn_def, psiFn_def] at hpsi_w_le ⊢
    nlinarith

private theorem marginalReturn_greedyRep_of_notMem_cont [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) {w : List α} (hw : w ∈ G.words)
    {x : α} (hx : x ∉ G.cont w) :
    marginalReturn (greedyRep G) x w.toFinset = 0 ∨
      marginalReturn (greedyRep G) x w.toFinset = 1 + 1 / ((G.greedoidRank : ℝ) + 1) := by
  rw [marginalReturn_def, greedyRep_insert_toFinset_of_notMem_cont hI hGO hw hx,
    greedyRep_toFinset G hw, ← psiFn_toFlat_toFinset G hw, psiFn_def, psiFn_def,
    minorBasisRank_toFlat_toFinset G hw]
  simp only [Nat.cast_zero, mul_zero, add_zero, add_sub_cancel_left]
  have hb_le : minorBasisRank G (G.toFlat w hw) (insert x w.toFinset) ≤ 1 := by
    have h := minorBasisRank_insert_le G (G.toFlat w hw) w.toFinset x
    rwa [minorBasisRank_toFlat_toFinset G hw] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb_le with h0 | h1
  · left; rw [h0]; norm_num
  · right; rw [h1]; simp

/-- Proposition `prop:greedy-aligned-rep` (continuation characterization):
for an interval greedoid with linear greedy optimality, `x ∈ G.cont w` iff the marginal return of
`greedyRep G` at `(x, w.toFinset)` equals `1`. -/
theorem mem_cont_iff_marginalReturn_greedyRep_eq_one [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) {w : List α} (hw : w ∈ G.words) (x : α) :
    x ∈ G.cont w ↔ marginalReturn (greedyRep G) x w.toFinset = 1 := by
  constructor
  · intro hx
    have hwx : w ++ [x] ∈ G.words := G.mem_cont_iff.mp hx
    have hsupp : insert x w.toFinset = (w ++ [x]).toFinset := by ext a; simp
    rw [marginalReturn_def, hsupp, greedyRep_toFinset G hwx, greedyRep_toFinset G hw]; simp
  · intro hmr
    by_contra hx
    have hfrac_pos : (0 : ℝ) < 1 / ((G.greedoidRank : ℝ) + 1) := by positivity
    rcases marginalReturn_greedyRep_of_notMem_cont hI hGO hw hx with h0 | h1 <;> linarith

/-- Proposition `prop:greedy-aligned-rep` (marginal return range):
for every feasible word `w` and letter `x`, `marginalReturn (greedyRep G) x w.toFinset` is either
`0` or at least `1`. -/
theorem marginalReturn_greedyRep_eq_zero_or_ge_one [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) {w : List α} (hw : w ∈ G.words) (x : α) :
    marginalReturn (greedyRep G) x w.toFinset = 0 ∨
      1 ≤ marginalReturn (greedyRep G) x w.toFinset := by
  by_cases hx : x ∈ G.cont w
  · exact Or.inr (le_of_eq ((mem_cont_iff_marginalReturn_greedyRep_eq_one hI hGO hw x).mp hx).symm)
  · rcases marginalReturn_greedyRep_of_notMem_cont hI hGO hw hx with h0 | h1
    · exact Or.inl h0
    · right
      have : (0 : ℝ) ≤ 1 / ((G.greedoidRank : ℝ) + 1) := by positivity
      linarith

/-! ### Lemma `lem:opt-min-floor` and Lemma `lem:floor-psi-min-lattice` -/

/-- Lemma `lem:opt-min-floor` (bottom-flat lower bound): for every flat `F` in an interval
greedoid, `r(⊥) + b_⊥(X) ≤ r(F) + b_F(X)`. -/
theorem flatRank_add_minorBasisRank_bot_le [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F : G.Flat) (X : Finset α) :
    G.flatRank ⊥ + minorBasisRank G ⊥ X ≤ G.flatRank F + minorBasisRank G F X := by
  rw [flatRank_add_minorBasisRank hI ⊥ X, flatRank_add_minorBasisRank hI F X,
    G.flatKappa_bot, Finset.empty_union]
  exact G.basisRank_mono Finset.subset_union_right

/-- Every `greedyRep G X`-optimal flat achieves `r(F) + b_F(X) = G.basisRank X`. -/
theorem flatRank_add_minorBasisRank_eq_basisRank_of_optimal [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {X : Finset α} {F : G.Flat}
    (hopt : greedyRep G X = psiFn G F X) :
    G.flatRank F + minorBasisRank G F X = G.basisRank X := by
  have hle_bot : psiFn G F X ≤ psiFn G ⊥ X := by
    rw [← hopt]
    exact greedyRep_le G (isGreedyRepFeasible_bot G X)
  have h1 := floor_le_of_psiFn_le G hle_bot
  have h2 := flatRank_add_minorBasisRank_bot_le hI F X
  have hbot : G.flatRank ⊥ + minorBasisRank G ⊥ X = G.basisRank X := by
    rw [flatRank_add_minorBasisRank hI ⊥ X, G.flatKappa_bot, Finset.empty_union]
  omega

/-- Lemma `lem:opt-min-floor`: `⌊greedyRep G X⌋ = G.basisRank X`. -/
theorem floor_greedyRep_eq_basisRank [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (X : Finset α) : Int.floor (greedyRep G X) = (G.basisRank X : ℤ) := by
  obtain ⟨F, -, hF_eq⟩ := exists_greedyRep_optimal G X
  rw [hF_eq, floor_psiFn]
  exact_mod_cast flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI hF_eq

/-- Lemma `lem:floor-psi-min-lattice` (submodularity over `L(G)`):
`F ↦ r(F) + b_F(X)` is submodular on the flat lattice of an interval greedoid with linear greedy
optimality. -/
theorem flatRank_add_minorBasisRank_submodular [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) (F₁ F₂ : G.Flat) (X : Finset α) :
    (G.flatRank (hI.flatInf F₁ F₂) + minorBasisRank G (hI.flatInf F₁ F₂) X) +
        (G.flatRank (hI.flatSup F₁ F₂) + minorBasisRank G (hI.flatSup F₁ F₂) X) ≤
      (G.flatRank F₁ + minorBasisRank G F₁ X) + (G.flatRank F₂ + minorBasisRank G F₂ X) := by
  have hb_pm := ((greedyOptimal_iff_basisRank_matroid_and_closed G).mp hGO).1
  have hsubmod := (TauCeti.isSubmodular_def _).mp hb_pm.submodular
    (G.flatKappa F₁ ∪ X) (G.flatKappa F₂ ∪ X)
  have hunion_eq : (G.flatKappa F₁ ∪ X) ∪ (G.flatKappa F₂ ∪ X) =
      (G.flatKappa F₁ ∪ G.flatKappa F₂) ∪ X := by ext a; simp only [Finset.mem_union]; tauto
  have hinter_eq : (G.flatKappa F₁ ∪ X) ∩ (G.flatKappa F₂ ∪ X) =
      (G.flatKappa F₁ ∩ G.flatKappa F₂) ∪ X := by
    ext a; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  rw [hunion_eq, hinter_eq] at hsubmod
  have hsup_eq : G.basisRank (G.flatKappa (hI.flatSup F₁ F₂) ∪ X) =
      G.basisRank ((G.flatKappa F₁ ∪ G.flatKappa F₂) ∪ X) := by
    have hsub : G.flatKappa F₁ ∪ G.flatKappa F₂ ⊆ G.flatKappa (hI.flatSup F₁ F₂) := by
      rw [hI.flatKappa_flatSup]
      exact (G.isPartialAlphabet_union (G.isPartialAlphabet_flatKappa F₁)
        (G.isPartialAlphabet_flatKappa F₂)).subset_kernelClosure
    refine le_antisymm ?_ (G.basisRank_mono (Finset.union_subset_union_left hsub))
    have hsm := (TauCeti.isSubmodular_def _).mp hb_pm.submodular
      (G.flatKappa (hI.flatSup F₁ F₂)) ((G.flatKappa F₁ ∪ G.flatKappa F₂) ∪ X)
    have hu : G.flatKappa (hI.flatSup F₁ F₂) ∪ ((G.flatKappa F₁ ∪ G.flatKappa F₂) ∪ X) =
        G.flatKappa (hI.flatSup F₁ F₂) ∪ X := by
      rw [← Finset.union_assoc, Finset.union_eq_left.mpr hsub]
    have hi_le : (G.basisRank (G.flatKappa F₁ ∪ G.flatKappa F₂) : ℝ) ≤
        (G.basisRank (G.flatKappa (hI.flatSup F₁ F₂) ∩
          ((G.flatKappa F₁ ∪ G.flatKappa F₂) ∪ X)) : ℝ) :=
      Nat.cast_le.mpr (G.basisRank_mono (Finset.subset_inter hsub Finset.subset_union_left))
    have hbeq : (G.basisRank (G.flatKappa F₁ ∪ G.flatKappa F₂) : ℝ) =
        (G.basisRank (G.flatKappa (hI.flatSup F₁ F₂)) : ℝ) :=
      Nat.cast_inj.mpr (basisRank_union_flatKappa_eq hI)
    rw [hu] at hsm; exact Nat.cast_le.mp (show (_ : ℝ) ≤ _ by linarith)
  have hinf_le : G.basisRank (G.flatKappa (hI.flatInf F₁ F₂) ∪ X) ≤
      G.basisRank ((G.flatKappa F₁ ∩ G.flatKappa F₂) ∪ X) :=
    G.basisRank_mono (Finset.union_subset_union_left (Finset.subset_inter
      (hI.flat_le_iff_flatKappa_subset.mp (flatInf_le_left hI F₁ F₂))
      (hI.flat_le_iff_flatKappa_subset.mp (flatInf_le_right hI F₁ F₂))))
  rw [flatRank_add_minorBasisRank hI (hI.flatInf F₁ F₂),
    flatRank_add_minorBasisRank hI (hI.flatSup F₁ F₂),
    flatRank_add_minorBasisRank hI F₁, flatRank_add_minorBasisRank hI F₂, hsup_eq]
  have hnat : G.basisRank ((G.flatKappa F₁ ∪ G.flatKappa F₂) ∪ X) +
      G.basisRank ((G.flatKappa F₁ ∩ G.flatKappa F₂) ∪ X) ≤
      G.basisRank (G.flatKappa F₁ ∪ X) + G.basisRank (G.flatKappa F₂ ∪ X) := by
    exact_mod_cast hsubmod
  omega

/-- Lemma `lem:floor-psi-min-lattice` (sublattice closure): the minimizers of
`F ↦ r(F) + b_F(X)` (i.e. flats attaining `G.basisRank X`) are closed under `flatInf` and
`flatSup`. -/
theorem floor_psiFn_min_closed_inf_sup [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) {F₁ F₂ : G.Flat} {X : Finset α}
    (h1 : G.flatRank F₁ + minorBasisRank G F₁ X = G.basisRank X)
    (h2 : G.flatRank F₂ + minorBasisRank G F₂ X = G.basisRank X) :
    G.flatRank (hI.flatInf F₁ F₂) + minorBasisRank G (hI.flatInf F₁ F₂) X = G.basisRank X ∧
      G.flatRank (hI.flatSup F₁ F₂) + minorBasisRank G (hI.flatSup F₁ F₂) X = G.basisRank X := by
  have hsub := flatRank_add_minorBasisRank_submodular hI hGO F₁ F₂ X
  have hbot_eq : G.flatRank ⊥ + minorBasisRank G ⊥ X = G.basisRank X := by
    rw [flatRank_add_minorBasisRank hI ⊥ X, G.flatKappa_bot, Finset.empty_union]
  have hinf_ge := flatRank_add_minorBasisRank_bot_le hI (hI.flatInf F₁ F₂) X
  have hsup_ge := flatRank_add_minorBasisRank_bot_le hI (hI.flatSup F₁ F₂) X
  omega

/-! ### Lemma `lem:big-stick` and the Unique Optimal Flat `greedyRepOptFlat` -/

private theorem minorBasisRank_ge_of_flatQuot [Fintype α] {G : LanguageGreedoid α}
    {F₁ F₂ : G.Flat} {s : List α} {X : Finset α}
    (hs : s ∈ G.flatQuot F₂ F₁) (hsX : s.toFinset ⊆ X) :
    s.length + minorBasisRank G F₂ X ≤ minorBasisRank G F₁ X := by
  obtain ⟨u, hu, hu_flat, hus, hus_flat⟩ := G.mem_flatQuot_iff.mp hs
  obtain ⟨γ, hγ_bas, hγ_card⟩ := (G.flatMinor F₂).exists_basic_card_inter_eq_basisRank X
  have husγ : u ++ (s ++ γ) ∈ G.words := by
    rw [← List.append_assoc]
    have h1 : γ ∈ (G.flatMinor (G.toFlat (u ++ s) hus)).words := hus_flat ▸ hγ_bas.mem
    exact (G.mem_flatMinor_iff hus).mp h1
  have hsγ_minor : s ++ γ ∈ (G.flatMinor F₁).words := by
    rw [← hu_flat, G.mem_flatMinor_iff hu]; exact husγ
  have hnd : (s ++ γ).Nodup := (G.flatMinor F₁).nodup hsγ_minor
  have hdisj : Disjoint s.toFinset γ.toFinset := Finset.disjoint_left.mpr (fun z hzs hzγ ↦
    (List.nodup_append.mp hnd).2.2 z (List.mem_toFinset.mp hzs) z (List.mem_toFinset.mp hzγ) rfl)
  have hinter : (s ++ γ).toFinset ∩ X = s.toFinset ∪ (γ.toFinset ∩ X) := by
    ext z
    simp only [List.toFinset_append, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hzX⟩ ↦ h.elim Or.inl (fun hzγ ↦ Or.inr ⟨hzγ, hzX⟩),
      fun h ↦ h.elim (fun hzs ↦ ⟨Or.inl hzs, hsX hzs⟩) (fun ⟨hzγ, hzX⟩ ↦ ⟨Or.inr hzγ, hzX⟩)⟩
  have hs_nodup : s.Nodup := (List.nodup_append.mp hnd).1
  have hcard_eq : ((s ++ γ).toFinset ∩ X).card = s.length + minorBasisRank G F₂ X := by
    rw [hinter, Finset.card_union_of_disjoint (hdisj.mono_right Finset.inter_subset_left),
      List.toFinset_card_of_nodup hs_nodup, hγ_card, minorBasisRank_def]
  rw [← hcard_eq, minorBasisRank_def]
  exact (G.flatMinor F₁).card_inter_le_basisRank hsγ_minor X

private theorem exists_flatQuot_flatSup_of_feasible [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {X : Finset α} {F₁ F₂ : G.Flat}
    (hF₁ : IsGreedyRepFeasible G X F₁) :
    ∃ s' : List α, s'.toFinset ⊆ X ∧ s' ∈ G.flatQuot (hI.flatSup F₁ F₂) F₂ := by
  obtain ⟨β, hβ, hβ_flat, hβ_sub⟩ := (isGreedyRepFeasible_def G _ _).mp hF₁
  obtain ⟨u, hu, hu_flat⟩ := G.exists_rep_toFlat (hI.flatInf F₁ F₂)
  have hu_le : G.toFlat u hu ≤ F₁ := hu_flat ▸ flatInf_le_left hI F₁ F₂
  have hlen_le : u.length ≤ β.length := by
    have := G.flatRank_mono hu_le
    rwa [G.flatRank_toFlat hu, ← hβ_flat, G.flatRank_toFlat hβ] at this
  obtain ⟨s, hs_sub, hus, hus_len⟩ := G.exists_append_of_length_le hβ hu hlen_le
  have hs_sub_β : s.toFinset ⊆ β.toFinset := hs_sub.trans Finset.sdiff_subset
  have hus_supp : (u ++ s).toFinset ⊆ G.flatKappa F₁ := by
    intro a ha
    rw [List.toFinset_append, Finset.mem_union] at ha
    rcases ha with hau | has
    · exact hI.flat_le_iff_flatKappa_subset.mp hu_le (G.toFinset_subset_flatKappa hu hau)
    · rw [← hβ_flat]; exact G.toFinset_subset_flatKappa hβ (hs_sub_β has)
  have hus_le : G.toFlat (u ++ s) hus ≤ F₁ :=
    hI.toFlat_le_of_support_subset_flatKappa hus hus_supp
  have hus_eq : G.toFlat (u ++ s) hus = F₁ := by
    by_contra hne
    have hlt := G.flatRank_strictMono (lt_of_le_of_ne hus_le hne)
    rw [G.flatRank_toFlat hus, ← hβ_flat, G.flatRank_toFlat hβ] at hlt
    omega
  have hs_quot : s ∈ G.flatQuot F₁ (hI.flatInf F₁ F₂) :=
    G.mem_flatQuot_iff.mpr ⟨u, hu, hu_flat, hus, hus_eq⟩
  obtain ⟨s', hs'_sub, hs'_quot⟩ := amplified_forking_lemma hI F₁ F₂ hs_quot
  refine ⟨s', ?_, hs'_quot⟩
  intro a ha
  exact hβ_sub (hs_sub_β (List.mem_toFinset.mpr (hs'_sub.subset (List.mem_toFinset.mp ha))))

private theorem isGreedyRepFeasible_flatSup [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {X Y : Finset α} {F₁ F₂ : G.Flat}
    (hXY : X ⊆ Y) (hF₁ : IsGreedyRepFeasible G X F₁) (hF₂ : IsGreedyRepFeasible G Y F₂) :
    IsGreedyRepFeasible G Y (hI.flatSup F₁ F₂) := by
  obtain ⟨s', hs'_sub, hs'_quot⟩ := exists_flatQuot_flatSup_of_feasible hI hF₁
  obtain ⟨αw, hαw, hαw_flat, hαw_sub⟩ := (isGreedyRepFeasible_def G _ _).mp hF₂
  obtain ⟨hαs, hαs_flat⟩ := G.mem_flatQuot_iff_forall.mp hs'_quot αw hαw hαw_flat
  refine (isGreedyRepFeasible_def G _ _).mpr ⟨αw ++ s', hαs, hαs_flat, ?_⟩
  intro a ha
  rw [List.toFinset_append, Finset.mem_union] at ha
  exact ha.elim (fun h ↦ hαw_sub h) (fun h ↦ hXY (hs'_sub h))

private theorem flatMinor_disjoint_flatKappa_aux [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {F : G.Flat} {s : List α} (hs : s ∈ (G.flatMinor F).words) :
    Disjoint s.toFinset (G.flatKappa F) := by
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  have hus : u ++ s ∈ G.words := (G.mem_flatMinor_iff hu).mp hs
  rw [Finset.disjoint_left]
  intro x hxs hxK
  let i : ℕ := s.idxOf x
  have hi : i < s.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hxs)
  have hpref : u ++ s.take i ∈ G.words :=
    G.mem_of_prefix ⟨s.drop i, by rw [List.append_assoc, List.take_append_drop]⟩ hus
  have hx_cont : x ∈ G.cont (u ++ s.take i) := by
    rw [G.mem_cont_iff, List.append_assoc, ← List.getElem_idxOf hi]
    have htake : s.take i ++ [s[i]] = s.take (i + 1) := by simp
    rw [htake]
    exact G.mem_of_prefix ⟨s.drop (i + 1), by rw [List.append_assoc, List.take_append_drop]⟩ hus
  have hle : G.toFlat u hu ≤ G.toFlat (u ++ s.take i) hpref := G.toFlat_le_append hpref
  have hxK' : x ∈ G.flatKappa (G.toFlat (u ++ s.take i) hpref) :=
    hI.flat_le_iff_flatKappa_subset.mp hle hxK
  have hdisj := hI.flatKappa_disjoint_flatCont (G.toFlat (u ++ s.take i) hpref)
  rw [G.flatCont_toFlat hpref] at hdisj
  exact Finset.disjoint_left.mp hdisj hxK' hx_cont

private theorem minorBasisRank_le_of_psiFn_le_eq_floor [Fintype α] {G : LanguageGreedoid α}
    {F₁ F₂ : G.Flat} {X : Finset α}
    (hpsi : psiFn G F₁ X ≤ psiFn G F₂ X)
    (hf : G.flatRank F₁ + minorBasisRank G F₁ X = G.flatRank F₂ + minorBasisRank G F₂ X) :
    minorBasisRank G F₁ X ≤ minorBasisRank G F₂ X := by
  rw [psiFn_eq_floor_add_frac, psiFn_eq_floor_add_frac, hf] at hpsi
  have hr_pos : (0 : ℝ) < (G.greedoidRank : ℝ) + 1 := by positivity
  exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hr_pos).mp (by linarith))

/-- Lemma `lem:big-stick` (Part 1): the `greedyRep G X`-optimal flat is unique. -/
theorem greedyRep_optimal_unique [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (hGO : GreedyOptimal G) {X : Finset α} {F₁ F₂ : G.Flat}
    (h1 : IsGreedyRepFeasible G X F₁ ∧ greedyRep G X = psiFn G F₁ X)
    (h2 : IsGreedyRepFeasible G X F₂ ∧ greedyRep G X = psiFn G F₂ X) :
    F₁ = F₂ := by
  have hfl1 := flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI h1.2
  have hfl2 := flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI h2.2
  have hfl_sup := (floor_psiFn_min_closed_inf_sup hI hGO hfl1 hfl2).2
  have hsup_eq : ∀ A B : G.Flat, IsGreedyRepFeasible G X A → IsGreedyRepFeasible G X B →
      greedyRep G X = psiFn G A X → G.flatRank A + minorBasisRank G A X = G.basisRank X →
      G.flatRank (hI.flatSup B A) + minorBasisRank G (hI.flatSup B A) X = G.basisRank X →
      hI.flatSup B A = A := by
    intro A B hA hB hoptA hfA hfS
    obtain ⟨s', hs'_sub, hs'_quot⟩ := exists_flatQuot_flatSup_of_feasible hI (F₂ := A) hB
    have hb_le := minorBasisRank_le_of_psiFn_le_eq_floor
      (hoptA ▸ greedyRep_le G (isGreedyRepFeasible_flatSup hI Finset.Subset.rfl hB hA))
      (hfA.trans hfS.symm)
    have hb_ge := minorBasisRank_ge_of_flatQuot hs'_quot hs'_sub
    have hlen_eq := G.flatQuot_length_eq hs'_quot
    exact (flat_eq_of_le_of_flatRank_eq (le_flatSup_right hI B A) (by omega)).symm
  have hcomm : hI.flatSup F₁ F₂ = hI.flatSup F₂ F₁ :=
    le_antisymm (flatSup_le hI (le_flatSup_right hI F₂ F₁) (le_flatSup_left hI F₂ F₁))
      (flatSup_le hI (le_flatSup_right hI F₁ F₂) (le_flatSup_left hI F₁ F₂))
  rw [← hsup_eq F₁ F₂ h1.1 h2.1 h1.2 hfl1 (by rwa [← hcomm]), ← hcomm,
    hsup_eq F₂ F₁ h2.1 h1.1 h2.2 hfl2 hfl_sup]

/-- The canonical `greedyRep G X`-optimal flat `F_X` (unique when `G` is an interval greedoid with
linear greedy optimality). -/
noncomputable def greedyRepOptFlat [Fintype α] (G : LanguageGreedoid α) (X : Finset α) : G.Flat :=
  (exists_greedyRep_optimal G X).choose

theorem greedyRepOptFlat_def [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    greedyRepOptFlat G X = (exists_greedyRep_optimal G X).choose := by rfl

theorem greedyRepOptFlat_feasible [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    IsGreedyRepFeasible G X (greedyRepOptFlat G X) := (exists_greedyRep_optimal G X).choose_spec.1

theorem greedyRepOptFlat_eq [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    greedyRep G X = psiFn G (greedyRepOptFlat G X) X := (exists_greedyRep_optimal G X).choose_spec.2

theorem greedyRepOptFlat_unique [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (hGO : GreedyOptimal G) {X : Finset α} {F : G.Flat}
    (hF : IsGreedyRepFeasible G X F) (hopt : greedyRep G X = psiFn G F X) :
    F = greedyRepOptFlat G X :=
  greedyRep_optimal_unique hI hGO ⟨hF, hopt⟩
    ⟨greedyRepOptFlat_feasible G X, greedyRepOptFlat_eq G X⟩

private theorem exists_cons_flatQuot_of_lt [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {X Y : Finset α} (hlt : greedyRepOptFlat G X < greedyRepOptFlat G Y) :
    ∃ (a : α) (s : List α), (a :: s).toFinset ⊆ Y ∧ a ∈ G.flatCont (greedyRepOptFlat G X) ∧
      (a :: s) ∈ G.flatQuot (greedyRepOptFlat G Y) (greedyRepOptFlat G X) := by
  set F_X := greedyRepOptFlat G X
  set F_Y := greedyRepOptFlat G Y
  have hsup : hI.flatSup F_Y F_X = F_Y :=
    le_antisymm (flatSup_le hI le_rfl hlt.le) (le_flatSup_left hI F_Y F_X)
  obtain ⟨t, ht_sub, ht_quot⟩ :=
    exists_flatQuot_flatSup_of_feasible hI (F₂ := F_X) (greedyRepOptFlat_feasible G Y)
  rw [hsup] at ht_quot
  have ht_pos : 0 < t.length := by
    have hlen := G.flatQuot_length_eq ht_quot
    have hrlt : G.flatRank F_X < G.flatRank F_Y := G.flatRank_strictMono hlt
    omega
  cases ht : t with
  | nil => simp [ht] at ht_pos
  | cons a s =>
    subst ht
    refine ⟨a, s, ht_sub, ?_, ht_quot⟩
    obtain ⟨u, hu, hu_flat, huas, -⟩ := G.mem_flatQuot_iff.mp ht_quot
    rw [← hu_flat, G.flatCont_toFlat hu, G.mem_cont_iff]
    exact G.mem_of_prefix ⟨s, by simp [List.append_assoc]⟩ huas

/-- Lemma `lem:big-stick` (Part 2): the optimal flat map `X ↦ F_X` is monotone. -/
theorem greedyRepOptFlat_mono [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (hGO : GreedyOptimal G) {X Y : Finset α} (hXY : X ⊆ Y) :
    greedyRepOptFlat G X ≤ greedyRepOptFlat G Y := by
  set F_X := greedyRepOptFlat G X
  set F_Y := greedyRepOptFlat G Y
  set S := hI.flatSup F_X F_Y
  obtain ⟨s', hs'_sub, hs'_quot⟩ :=
    exists_flatQuot_flatSup_of_feasible hI (F₂ := F_Y) (greedyRepOptFlat_feasible G X)
  have hS_feas := isGreedyRepFeasible_flatSup hI hXY (greedyRepOptFlat_feasible G X)
    (greedyRepOptFlat_feasible G Y)
  have hb_ge : s'.length + minorBasisRank G S Y ≤ minorBasisRank G F_Y Y :=
    minorBasisRank_ge_of_flatQuot hs'_quot (hs'_sub.trans hXY)
  have hlen_eq : s'.length + G.flatRank F_Y = G.flatRank S := G.flatQuot_length_eq hs'_quot
  have hFY_fl : G.flatRank F_Y + minorBasisRank G F_Y Y = G.basisRank Y :=
    flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI (greedyRepOptFlat_eq G Y)
  have hS_fl_ge : G.basisRank Y ≤ G.flatRank S + minorBasisRank G S Y := by
    have hbot : G.flatRank ⊥ + minorBasisRank G ⊥ Y = G.basisRank Y := by
      rw [flatRank_add_minorBasisRank hI ⊥ Y, G.flatKappa_bot, Finset.empty_union]
    rw [← hbot]; exact flatRank_add_minorBasisRank_bot_le hI S Y
  have hS_fl : G.flatRank S + minorBasisRank G S Y = G.basisRank Y := by omega
  have hpsi_le : psiFn G S Y ≤ psiFn G F_Y Y := by
    rw [psiFn_eq_floor_add_frac, psiFn_eq_floor_add_frac, hS_fl, hFY_fl]
    have hr_pos : (0 : ℝ) < (G.greedoidRank : ℝ) + 1 := by positivity
    have hdiv := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (show minorBasisRank G S Y ≤ minorBasisRank G F_Y Y by omega)) hr_pos.le
    linarith
  have hS_opt : greedyRep G Y = psiFn G S Y :=
    le_antisymm (greedyRep_le G hS_feas) (greedyRepOptFlat_eq G Y ▸ hpsi_le)
  exact (le_flatSup_left hI F_X F_Y).trans (greedyRepOptFlat_unique hI hGO hS_feas hS_opt).le

/-- Lemma `lem:big-stick` (Part 3): `X` is disjoint from the continuations `Γ(F_X)`. -/
theorem disjoint_flatCont_greedyRepOptFlat [Fintype α] {G : LanguageGreedoid α}
    (X : Finset α) : Disjoint X (G.flatCont (greedyRepOptFlat G X)) := by
  rw [Finset.disjoint_left]
  intro y hyX hyCont
  obtain ⟨u, hu, hu_flat, hu_sub⟩ :=
    (isGreedyRepFeasible_def G _ _).mp (greedyRepOptFlat_feasible G X)
  have huy : u ++ [y] ∈ G.words := by
    rw [← G.mem_cont_iff, ← G.flatCont_toFlat hu, hu_flat]; exact hyCont
  let F₀ : G.Flat := G.toFlat (u ++ [y]) huy
  have hF₀_feas : IsGreedyRepFeasible G X F₀ :=
    (isGreedyRepFeasible_def G _ _).mpr ⟨u ++ [y], huy, rfl, fun a ha ↦ by
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at ha
      exact ha.elim (fun h ↦ hu_sub h) (fun h ↦ h ▸ hyX)⟩
  have hb_ge : 1 + minorBasisRank G F₀ X ≤ minorBasisRank G (greedyRepOptFlat G X) X := by
    simpa using minorBasisRank_ge_of_flatQuot
      (G.mem_flatQuot_iff.mpr ⟨u, hu, hu_flat, huy, rfl⟩) (by simpa using hyX)
  have hrank : G.flatRank F₀ = G.flatRank (greedyRepOptFlat G X) + 1 := by
    rw [← hu_flat, G.flatRank_toFlat hu, G.flatRank_toFlat huy]; simp
  have hle : psiFn G (greedyRepOptFlat G X) X ≤ psiFn G F₀ X :=
    greedyRepOptFlat_eq G X ▸ greedyRep_le G hF₀_feas
  rw [psiFn_def, psiFn_def, hrank] at hle
  have hfrac_pos : (0 : ℝ) < 1 / ((G.greedoidRank : ℝ) + 1) := by positivity
  have hb_real : (1 : ℝ) + (minorBasisRank G F₀ X : ℝ) ≤
      (minorBasisRank G (greedyRepOptFlat G X) X : ℝ) := by exact_mod_cast hb_ge
  push_cast at hle; nlinarith

/-- Lemma `lem:big-stick` (Part 4): if `F_X < F_{X+z}`, then there is a word `s` supported in
`X \ κ(F_X)` such that `z :: s ∈ F_{X+z} / F_X`. -/
theorem exists_quot_cons_of_greedyRepOptFlat_lt [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {X : Finset α} {z : α}
    (hlt : greedyRepOptFlat G X < greedyRepOptFlat G (insert z X)) :
    ∃ s : List α, s.toFinset ⊆ X \ G.flatKappa (greedyRepOptFlat G X) ∧
      (z :: s) ∈ G.flatQuot (greedyRepOptFlat G (insert z X)) (greedyRepOptFlat G X) := by
  obtain ⟨a, s, ht_sub, ha_cont, ht_quot⟩ := exists_cons_flatQuot_of_lt hI hlt
  have ha_eq : a = z := (Finset.mem_insert.mp (ht_sub (by simp))).resolve_right
    (fun haX ↦ Finset.disjoint_left.mp (disjoint_flatCont_greedyRepOptFlat X) haX ha_cont)
  subst ha_eq
  refine ⟨s, fun c hc ↦ ?_, ht_quot⟩
  have hminor := G.flatQuot_subset_flatMinor ht_quot
  have hc_mem : c ∈ s := List.mem_toFinset.mp hc
  have hca : c ≠ a := fun h ↦ (List.nodup_cons.mp ((G.flatMinor _).nodup hminor)).1 (h ▸ hc_mem)
  exact Finset.mem_sdiff.mpr
    ⟨(Finset.mem_insert.mp
        (ht_sub (List.mem_toFinset.mpr (List.mem_cons_of_mem a hc_mem)))).resolve_left hca,
     Finset.disjoint_left.mp (flatMinor_disjoint_flatKappa_aux hI hminor)
       (List.mem_toFinset.mpr (List.mem_cons_of_mem a hc_mem))⟩

/-! ### Proposition `prop:gr-monotonicity` and the Floor-Step Lemma -/

private theorem rankClosure_idemp_of_mem_aux [Fintype α] (G : LanguageGreedoid α)
    {u : List α} (hu : u ∈ G.words) :
    G.rankClosure (G.rankClosure u.toFinset) = G.rankClosure u.toFinset := by
  set C : Finset α := G.rankClosure u.toFinset
  have hrank_C : G.rank C = u.length := by
    apply le_antisymm _ (G.length_le_rank hu (G.subset_rankClosure u.toFinset))
    by_contra hgt; push Not at hgt; change u.length < G.rank C at hgt
    obtain ⟨δ, hδ_mem, hδ_sub, hδ_len⟩ := G.exists_word_length_eq_rank C
    obtain ⟨x, hx_δ, _, hux⟩ := G.exchange_notMem hδ_mem hu (by omega)
    exact (G.mem_rankClosure_toFinset_iff hu x).mp (hδ_sub (List.mem_toFinset.mpr hx_δ))
      (G.mem_cont_iff.mpr hux)
  apply Finset.Subset.antisymm _ (G.subset_rankClosure C)
  intro y hy
  rw [G.mem_rankClosure_iff] at hy ⊢
  have hle1 := G.rank_mono (Finset.subset_insert y u.toFinset)
  have hle2 := G.rank_mono (Finset.insert_subset_insert y (G.subset_rankClosure u.toFinset))
  rw [hy, hrank_C] at hle2; rw [G.rank_toFinset hu] at hle1 ⊢; omega

private theorem flatRank_greedyRepOptFlat_eq_rank [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) (X : Finset α) :
    G.flatRank (greedyRepOptFlat G X) = G.rank X := by
  apply le_antisymm
  · obtain ⟨u, hu, hu_flat, hu_sub⟩ :=
      (isGreedyRepFeasible_def G _ _).mp (greedyRepOptFlat_feasible G X)
    rw [← hu_flat, G.flatRank_toFlat hu]; exact G.length_le_rank hu hu_sub
  · obtain ⟨γ, hγ, hγ_sub, hγ_len⟩ := G.exists_word_length_eq_rank X
    let Fγ : G.Flat := G.toFlat γ hγ
    have hb_pm := ((greedyOptimal_iff_basisRank_matroid_and_closed G).mp hGO).1
    have hsubmod := (TauCeti.isSubmodular_def _).mp hb_pm.submodular (G.flatKappa Fγ) X
    have hinter_le : (G.basisRank γ.toFinset : ℝ) ≤ (G.basisRank (G.flatKappa Fγ ∩ X) : ℝ) :=
      Nat.cast_le.mpr
        (G.basisRank_mono (Finset.subset_inter (G.toFinset_subset_flatKappa hγ) hγ_sub))
    have hbeq_r : (G.basisRank (G.flatKappa Fγ) : ℝ) = (G.basisRank γ.toFinset : ℝ) :=
      Nat.cast_inj.mpr
        (by rw [hI.basisRank_flatKappa, G.flatRank_toFlat hγ, G.basisRank_toFinset hγ])
    have hb_union_eq : G.basisRank (G.flatKappa Fγ ∪ X) = G.basisRank X :=
      le_antisymm (Nat.cast_le.mp (show (_ : ℝ) ≤ _ by linarith))
        (G.basisRank_mono Finset.subset_union_right)
    have hfγ : G.flatRank Fγ + minorBasisRank G Fγ X = G.basisRank X := by
      rw [flatRank_add_minorBasisRank hI Fγ X, hb_union_eq]
    have hfX := flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI (greedyRepOptFlat_eq G X)
    have hb_le := minorBasisRank_le_of_psiFn_le_eq_floor
      (greedyRepOptFlat_eq G X ▸
        greedyRep_le G ((isGreedyRepFeasible_def G _ _).mpr ⟨γ, hγ, rfl, hγ_sub⟩))
      (hfX.trans hfγ.symm)
    have hrγ : G.flatRank Fγ = G.rank X := by rw [G.flatRank_toFlat hγ, hγ_len]
    omega

private theorem basisRank_lt_of_greedyRepOptFlat_lt [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) {X Y : Finset α}
    (hXY : X ⊆ Y) (hlt : greedyRepOptFlat G X < greedyRepOptFlat G Y) :
    G.basisRank X < G.basisRank Y := by
  obtain ⟨z, s, ht_sub, hz_cont, -⟩ := exists_cons_flatQuot_of_lt hI hlt
  obtain ⟨u, hu, hu_flat, hu_sub⟩ :=
    (isGreedyRepFeasible_def G _ _).mp (greedyRepOptFlat_feasible G X)
  have hu_len : u.length = G.rank X := by
    rw [← G.flatRank_toFlat hu, hu_flat]; exact flatRank_greedyRepOptFlat_eq_rank hI hGO X
  let C : Finset α := G.rankClosure u.toFinset
  have hX_sub_C : X ⊆ C := fun y hyX ↦ by
    rw [G.mem_rankClosure_iff]
    have h1 := G.rank_mono (Finset.subset_insert y u.toFinset)
    have h2 := G.rank_mono (Finset.insert_subset hyX hu_sub)
    rw [G.rank_toFinset hu, hu_len] at h1 ⊢; omega
  have hz_not_C : z ∉ C := by
    rw [G.mem_rankClosure_toFinset_iff hu z]; push Not; rwa [← G.flatCont_toFlat hu, hu_flat]
  obtain ⟨hb_pm, hclosed⟩ := (greedyOptimal_iff_basisRank_matroid_and_closed G).mp hGO
  have hmr := hb_pm.marginalReturn_le_of_subset hX_sub_C z
  rw [marginalReturn_def, marginalReturn_def,
    hclosed C (rankClosure_idemp_of_mem_aux G hu) z hz_not_C, Nat.cast_add, Nat.cast_one] at hmr
  have hins_ge : G.basisRank X + 1 ≤ G.basisRank (insert z X) :=
    Nat.cast_le.mp (show ((G.basisRank X + 1 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  have hins_le := G.basisRank_mono
    (Finset.insert_subset (ht_sub (List.mem_toFinset.mpr List.mem_cons_self)) hXY)
  omega

/-- Proposition `prop:gr-monotonicity`: for an interval greedoid with linear greedy optimality,
`greedyRep G` is monotone. -/
theorem monotone_greedyRep [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (hGO : GreedyOptimal G) : Monotone (greedyRep G) := by
  intro X Y hXY
  rcases (greedyRepOptFlat_mono hI hGO hXY).eq_or_lt with heq | hlt
  · rw [greedyRepOptFlat_eq G X, greedyRepOptFlat_eq G Y, heq, psiFn_def, psiFn_def]
    have hc : (0 : ℝ) ≤ 1 + 1 / ((G.greedoidRank : ℝ) + 1) := by positivity
    have hb : (minorBasisRank G (greedyRepOptFlat G Y) X : ℝ) ≤
        (minorBasisRank G (greedyRepOptFlat G Y) Y : ℝ) :=
      Nat.cast_le.mpr (minorBasisRank_mono G _ hXY)
    nlinarith
  · rw [greedyRepOptFlat_eq G X, greedyRepOptFlat_eq G Y]
    apply le_of_lt (psiFn_lt_of_floor_lt G ?_)
    rw [flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI (greedyRepOptFlat_eq G X),
      flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI (greedyRepOptFlat_eq G Y)]
    exact basisRank_lt_of_greedyRepOptFlat_lt hI hGO hXY hlt

/-- Step-increment lemma (`main.tex:2059`): if `F_X < F_{X+z}`, then
`r(F_X) + b_{F_X}(X) + 1 = r(F_{X+z}) + b_{F_{X+z}}(X + z)`. -/
theorem flatRank_add_minorBasisRank_insert_eq_succ_of_lt [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hGO : GreedyOptimal G) {X : Finset α} {z : α}
    (hlt : greedyRepOptFlat G X < greedyRepOptFlat G (insert z X)) :
    G.flatRank (greedyRepOptFlat G X) + minorBasisRank G (greedyRepOptFlat G X) X + 1 =
      G.flatRank (greedyRepOptFlat G (insert z X)) +
        minorBasisRank G (greedyRepOptFlat G (insert z X)) (insert z X) := by
  rw [flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI (greedyRepOptFlat_eq G X),
    flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI (greedyRepOptFlat_eq G (insert z X))]
  have hlt_b := basisRank_lt_of_greedyRepOptFlat_lt hI hGO (Finset.subset_insert z X) hlt
  have hle_b := G.basisRank_insert_le X z
  omega

/-! ### Lemma `lem:key-lemma` -/

/-- The local poset property is preserved under contraction minors by any flat. -/
theorem isLocalPoset_flatMinor {G : LanguageGreedoid α} (hLP : G.IsLocalPoset) (F : G.Flat) :
    (G.flatMinor F).IsLocalPoset := by
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  have hwords : (G.flatMinor (G.toFlat u hu)).words = (G.contract u hu).words := by
    ext s; rw [G.mem_flatMinor_iff hu, G.mem_contract_iff]
  have heq : G.flatMinor (G.toFlat u hu) = G.contract u hu := by
    cases h1 : G.flatMinor (G.toFlat u hu)
    cases h2 : G.contract u hu
    simp only [h1, h2] at hwords
    subst hwords
    rfl
  rw [heq]
  exact hLP.contract hu

private theorem idxOf_getElem_of_nodup_aux {u : List α} (hnd : u.Nodup) {i : ℕ}
    (hi : i < u.length) : u.idxOf u[i] = i :=
  (hnd.getElem_inj_iff (i := u.idxOf u[i]) (j := i)
    (hi := List.idxOf_lt_length_of_mem (List.getElem_mem hi)) (hj := hi)).mp
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem hi)))

private theorem le_idxOf_of_notMem_take_aux {u : List α} {i : ℕ} {y : α}
    (hy_mem : y ∈ u) (hy_not : y ∉ u.take i) : i ≤ u.idxOf y := by
  by_contra hlt; push Not at hlt
  have hlen := List.idxOf_lt_length_of_mem hy_mem
  have hmem : (u.take i)[u.idxOf y]'(by simp [List.length_take]; omega) ∈ u.take i :=
    List.getElem_mem _
  rw [List.getElem_take, List.getElem_idxOf hlen] at hmem
  exact hy_not hmem

private theorem isBasic_flatMinor_iff_aux (G : LanguageGreedoid α) {u : List α} (hu : u ∈ G.words)
    {v : List α} : (G.flatMinor (G.toFlat u hu)).IsBasic v ↔ G.IsBasic (u ++ v) := by
  rw [isBasic_iff, isBasic_iff, G.mem_flatMinor_iff hu]
  constructor
  · rintro ⟨huv, hmax⟩
    refine ⟨huv, fun w hw ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨a, _, _, huva⟩ := G.exchange_notMem hw huv hlt
    have hmem : v ++ [a] ∈ (G.flatMinor (G.toFlat u hu)).words := by
      rw [G.mem_flatMinor_iff hu, ← List.append_assoc]; exact huva
    have := hmax (v ++ [a]) hmem
    simp only [List.length_append, List.length_singleton] at this; omega
  · rintro ⟨huv, hmax⟩
    refine ⟨huv, fun s hs ↦ ?_⟩
    have := hmax (u ++ s) ((G.mem_flatMinor_iff hu).mp hs)
    simp only [List.length_append] at this; omega

/-- Helper for `lem:key-lemma`: Equation `eq:cant-use-x` showing no prefix of `y ∈ F_Y / F_X`
can be extended in `G / F_X` by any letter of `β ++ [x]`. -/
private theorem key_lemma_cant_use_x [Fintype α] {G : LanguageGreedoid α} (hLP : G.IsLocalPoset)
    {X Y : Finset α} (hXY : X ⊆ Y) {z x : α} {β y : List α}
    (hβx_sub : (β ++ [x]).toFinset ⊆ X)
    (hzβx : (z :: (β ++ [x])) ∈ (G.flatMinor (greedyRepOptFlat G X)).words)
    (hzβ_Y : (z :: β) ∈ (G.flatMinor (greedyRepOptFlat G Y)).words)
    (hy : y ∈ G.flatQuot (greedyRepOptFlat G Y) (greedyRepOptFlat G X)) :
    ∀ x' ∈ β ++ [x], ∀ i ≤ y.length,
      (y.take i) ++ [x'] ∉ (G.flatMinor (greedyRepOptFlat G X)).words := by
  have hI : G.IsInterval := hLP.isInterval
  set F_X := greedyRepOptFlat G X; set F_Y := greedyRepOptFlat G Y
  obtain ⟨u, hu, hu_flat, huy, huy_flat⟩ := G.mem_flatQuot_iff.mp hy
  intro x' hx' i _ htake_mem
  have hx'Y : x' ∈ Y := hXY (hβx_sub (List.mem_toFinset.mpr hx'))
  have hutake : u ++ y.take i ∈ G.words :=
    G.mem_of_prefix ⟨y.drop i, by rw [List.append_assoc, List.take_append_drop]⟩ huy
  have hutake_x' : (u ++ y.take i) ++ [x'] ∈ G.words := by
    rw [List.append_assoc]; exact (G.mem_flatMinor_iff hu).mp (hu_flat.symm ▸ htake_mem)
  have hle_FY : G.toFlat (u ++ y.take i) hutake ≤ F_Y := by
    rw [← huy_flat]
    have heq : u ++ y = (u ++ y.take i) ++ y.drop i := by
      rw [List.append_assoc, List.take_append_drop]
    exact (G.toFlat_le_append (heq ▸ huy)).trans_eq
      ((G.toFlat_eq_iff _ _).mpr (by rw [← heq]; exact FlatEquiv.refl G _))
  by_cases hflat_le : G.toFlat ((u ++ y.take i) ++ [x']) hutake_x' ≤ F_Y
  · have hx'K : x' ∈ G.flatKappa F_Y :=
      hI.flat_le_iff_flatKappa_subset.mp hflat_le (G.toFinset_subset_flatKappa hutake_x' (by simp))
    have hdisj_zβ := flatMinor_disjoint_flatKappa_aux hI hzβ_Y
    simp only [List.mem_append, List.mem_singleton] at hx'
    rcases hx' with hx'β | rfl
    · exact Finset.disjoint_left.mp hdisj_zβ
        (List.mem_toFinset.mpr (List.mem_cons_of_mem z hx'β)) hx'K
    · obtain ⟨v, hv, hv_flat⟩ := G.exists_rep_toFlat F_Y
      obtain ⟨t, hux't, hfe⟩ := (G.toFlat_le_iff hutake_x' hv).mp (hv_flat ▸ hflat_le)
      have hflat_t : G.toFlat (((u ++ y.take i) ++ [x']) ++ t) hux't = F_Y :=
        ((G.toFlat_eq_iff hux't hv).mpr hfe).trans hv_flat
      have hminor_t : ((u ++ y.take i) ++ [x'] ++ t) ++ (z :: β) ∈ G.words :=
        (G.mem_flatMinor_iff hux't).mp (hflat_t.symm ▸ hzβ_Y)
      set M := G.flatMinor F_X
      have hw₃ : ((y.take i ++ [x'] ++ t) ++ (z :: β)) ∈ M.words := by
        change ((y.take i ++ [x'] ++ t) ++ (z :: β)) ∈ (G.flatMinor F_X).words
        rw [← hu_flat, G.mem_flatMinor_iff hu]; simpa [List.append_assoc] using hminor_t
      have hsub : (z :: (β ++ [x'])).toFinset ∪ (y.take i ++ [x']).toFinset ⊆
          ((y.take i ++ [x'] ++ t) ++ (z :: β)).toFinset := fun a ha ↦ by
        simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_append,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at ha ⊢; tauto
      have hinter : (z :: (β ++ [x'])).toFinset ∩ (y.take i ++ [x']).toFinset = {x'} := by
        ext a
        simp only [Finset.mem_inter, List.toFinset_cons, List.toFinset_append,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false,
          Finset.mem_union, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩⟩
        rintro ⟨ha1, ha2 | rfl⟩
        · exfalso
          have haK : a ∈ G.flatKappa F_Y := hI.flat_le_iff_flatKappa_subset.mp hle_FY
            (G.toFinset_subset_flatKappa hutake (by simp [ha2]))
          rcases ha1 with rfl | haβ | rfl
          · exact Finset.disjoint_left.mp hdisj_zβ (by simp) haK
          · exact Finset.disjoint_left.mp hdisj_zβ
              (List.mem_toFinset.mpr (List.mem_cons_of_mem z (List.mem_toFinset.mp haβ))) haK
          · exact M.notMem_of_append_singleton_mem htake_mem (List.mem_toFinset.mp ha2)
        · rfl
      have hfeas := ((M.isLocalPoset_def).mp (isLocalPoset_flatMinor hLP F_X)
        hzβx htake_mem hw₃ hsub).2
      rw [hinter] at hfeas
      obtain ⟨w', hw'_mem, hw'_supp⟩ := M.mem_feasibleSupports_iff.mp hfeas
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp
        (by rw [M.length_eq_card_toFinset hw'_mem, hw'_supp, Finset.card_singleton])
      have ha_eq : a = x' := Finset.mem_singleton.mp (hw'_supp ▸ (by simp))
      rw [ha_eq] at hw'_mem
      have hx'_cont : x' ∈ G.flatCont F_X := by
        rw [← hu_flat, G.flatCont_toFlat hu, G.mem_cont_iff]
        exact (G.mem_flatMinor_iff hu).mp (hu_flat.symm ▸ hw'_mem)
      exact Finset.disjoint_left.mp (disjoint_flatCont_greedyRepOptFlat X)
        (hβx_sub (by simp)) hx'_cont
  · exact Finset.disjoint_left.mp (disjoint_flatCont_greedyRepOptFlat Y) hx'Y
      (mem_flatCont_of_covBy_not_le hI hutake hutake_x' hle_FY hflat_le)

/-- Helper for `lem:key-lemma`: greedy-weighting contradiction showing `(z :: (β ++ [x]))` belongs
to `G / F_Y`. -/
private theorem key_lemma_step [Fintype α] {G : LanguageGreedoid α} (hLP : G.IsLocalPoset)
    (hGO : GreedyOptimal G) {X Y : Finset α} (hXY : X ⊆ Y) {z x : α} {β : List α}
    (hFX_lt : greedyRepOptFlat G X < greedyRepOptFlat G Y)
    (hβx_sub : (β ++ [x]).toFinset ⊆ X)
    (hzβx : (z :: (β ++ [x])) ∈ (G.flatMinor (greedyRepOptFlat G X)).words)
    (hzβ_Y : (z :: β) ∈ (G.flatMinor (greedyRepOptFlat G Y)).words) :
    (z :: (β ++ [x])) ∈ (G.flatMinor (greedyRepOptFlat G Y)).words := by
  have hI : G.IsInterval := hLP.isInterval
  set F_X := greedyRepOptFlat G X; set F_Y := greedyRepOptFlat G Y; set M := G.flatMinor F_X
  by_contra hnot
  obtain ⟨u, hu, hu_flat⟩ := G.exists_rep_toFlat F_X
  obtain ⟨v, hv, hv_flat⟩ := G.exists_rep_toFlat F_Y
  obtain ⟨y, huy, hfe_y⟩ := (G.toFlat_le_iff hu hv).mp (hu_flat.symm ▸ hv_flat.symm ▸ hFX_lt.le)
  have huy_flat : G.toFlat (u ++ y) huy = F_Y := ((G.toFlat_eq_iff huy hv).mpr hfe_y).trans hv_flat
  have hy_quot : y ∈ G.flatQuot F_Y F_X := G.mem_flatQuot_iff.mpr ⟨u, hu, hu_flat, huy, huy_flat⟩
  have hcant := key_lemma_cant_use_x hLP hXY hβx_sub hzβx hzβ_Y hy_quot
  have huyzβ : (u ++ y) ++ (z :: β) ∈ G.words :=
    (G.mem_flatMinor_iff huy).mp (huy_flat.symm ▸ hzβ_Y)
  set F₀ : G.Flat := G.toFlat ((u ++ y) ++ (z :: β)) huyzβ
  obtain ⟨π, hπ_bas⟩ := (G.flatMinor F₀).exists_basic
  have hg_bas_G : G.IsBasic (((u ++ y) ++ (z :: β)) ++ π) :=
    (isBasic_flatMinor_iff_aux G huyzβ).mp hπ_bas
  let g : List α := y ++ [z] ++ β ++ π
  have hgu_eq : u ++ g = ((u ++ y) ++ (z :: β)) ++ π := by simp [g, List.append_assoc]
  have hg_bas : M.IsBasic g := by
    change (G.flatMinor F_X).IsBasic g
    rw [← hu_flat, isBasic_flatMinor_iff_aux G hu, hgu_eq]; exact hg_bas_G
  have hg_nd : g.Nodup := M.nodup hg_bas.mem
  have hx_in_F₀ : x ∈ G.flatKappa F₀ := by
    have huzβx : u ++ (z :: (β ++ [x])) ∈ G.words :=
      (G.mem_flatMinor_iff hu).mp (hu_flat.symm ▸ hzβx)
    have huzβx' : (u ++ (z :: β)) ++ [x] ∈ G.words := by simpa [List.append_assoc] using huzβx
    have huzβ : u ++ (z :: β) ∈ G.words := G.prefix_closed huzβx'
    have hFa_le : G.toFlat (u ++ (z :: β)) huzβ ≤ F₀ :=
      hI.toFlat_le_of_support_subset_flatKappa huzβ (fun a ha ↦ G.toFinset_subset_flatKappa huyzβ
        (by simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union,
          Finset.mem_insert] at ha ⊢; tauto))
    have hFb_le : G.toFlat ((u ++ (z :: β)) ++ [x]) huzβx' ≤ F₀ := by
      by_contra hnot_le
      have hx_cont := mem_flatCont_of_covBy_not_le hI huzβ huzβx' hFa_le hnot_le
      rw [G.flatCont_toFlat huyzβ, G.mem_cont_iff] at hx_cont
      apply hnot; rw [← huy_flat, G.mem_flatMinor_iff huy]
      simpa [List.append_assoc] using hx_cont
    exact hI.flat_le_iff_flatKappa_subset.mp hFb_le (G.toFinset_subset_flatKappa huzβx' (by simp))
  have hx_not_y : x ∉ y := fun hxy ↦ by
    have hi := List.idxOf_lt_length_of_mem hxy
    have htake : y.take (y.idxOf x) ++ [x] = y.take (y.idxOf x + 1) := by
      rw [List.take_succ_eq_append_getElem hi, List.getElem_idxOf hi]
    exact hcant x (by simp) (y.idxOf x) hi.le
      (htake ▸ M.mem_of_prefix (List.take_prefix _ y) (G.flatQuot_subset_flatMinor hy_quot))
  have hx_not_zβ : x ∉ z :: β := fun hmem ↦ by
    have hnd : ((z :: β) ++ [x]).Nodup := by simpa [List.cons_append] using M.nodup hzβx
    exact (List.nodup_append.mp hnd).2.2 x hmem x (by simp) rfl
  have hx_ne_z : x ≠ z := fun h ↦ hx_not_zβ (by simp [h])
  have hx_not_β : x ∉ β := fun h ↦ hx_not_zβ (List.mem_cons_of_mem z h)
  have hx_not_π : x ∉ π := fun h ↦
    Finset.disjoint_left.mp (flatMinor_disjoint_flatKappa_aux hI hπ_bas.mem)
      (List.mem_toFinset.mpr h) hx_in_F₀
  have hx_not_g : x ∉ g := by simp [g, hx_not_y, hx_ne_z, hx_not_β, hx_not_π]
  rcases List.nodup_append.mp hg_nd with ⟨hg1_nd, hπ_nd, hdisj_π⟩
  rcases List.nodup_append.mp hg1_nd with ⟨hg0_nd, hβ_nd, hdisj_β⟩
  rcases List.nodup_append.mp hg0_nd with ⟨hy_nd, _, hdisj_z⟩
  have hdisj_y_z : z ∉ y := fun h ↦ hdisj_z z h z (by simp) rfl
  have hdisj_y_β : ∀ a, a ∈ y → a ∉ β := fun a hay haβ ↦
    hdisj_β a (List.mem_append_left [z] hay) a haβ rfl
  have hdisj_y_π : ∀ a, a ∈ y → a ∉ π := fun a hay haπ ↦
    hdisj_π a (List.mem_append_left β (List.mem_append_left [z] hay)) a haπ rfl
  have hz_not_β : z ∉ β := fun h ↦ hdisj_β z (by simp) z h rfl
  have hz_not_π : z ∉ π := fun h ↦ hdisj_π z (by simp) z h rfl
  have hdisj_β_π : ∀ a, a ∈ β → a ∉ π := fun a haβ haπ ↦
    hdisj_π a (List.mem_append_right (y ++ [z]) haβ) a haπ rfl
  let k : ℕ := y.length; let k' : ℕ := β.length; let m : ℕ := π.length
  let δ : ℝ := 1 / (2 * ((k + k' + 2 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_bound : ((k + k' + 1 : ℕ) : ℝ) * δ < 1 / 2 := by
    dsimp only [δ]
    have hden : (0 : ℝ) < 2 * ((k + k' + 2 : ℕ) : ℝ) := by positivity
    rw [mul_one_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    have : ((k + k' + 1 : ℕ) : ℝ) < ((k + k' + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hkδ_lt : (k : ℝ) * δ < 1 / 2 := by
    have : (k : ℝ) ≤ ((k + k' + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ k + k' + 1 by omega)
    nlinarith
  have hk'δ_lt : ((k' + 1 : ℕ) : ℝ) * δ < 1 / 2 := by
    have : ((k' + 1 : ℕ) : ℝ) ≤ ((k + k' + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k' + 1 ≤ k + k' + 1 by omega)
    nlinarith
  let w : α → ℝ := fun a ↦
    if a ∈ y then 1 - ((k - y.idxOf a : ℕ) : ℝ) * δ
    else if a ∈ β then ((β.idxOf a + 1 : ℕ) : ℝ) * δ
    else if a = x then ((k' + 1 : ℕ) : ℝ) * δ
    else if a = z then 1
    else if a ∈ π then 2 + ((π.idxOf a + 1 : ℕ) : ℝ) * δ
    else 3 + ((m + 1 : ℕ) : ℝ) * δ
  have hπ_nonneg : ∀ a, (0 : ℝ) ≤ ((π.idxOf a + 1 : ℕ) : ℝ) * δ := fun _ ↦ by positivity
  have hm_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * δ := by positivity
  have hg_greedy : IsGreedyWord M w g := by
    rw [isGreedyWord_def]
    refine ⟨hg_bas, fun j hj a ha_cont ↦ ?_⟩
    have ha_not_take : a ∉ g.take j :=
      M.notMem_of_append_singleton_mem (M.mem_cont_iff.mp ha_cont)
    have hg_len : g.length = k + 1 + k' + m := by simp [g, k, k', m]; omega
    by_cases h1 : j < k
    · have htake_eq : g.take j = y.take j := by
        dsimp only [g]
        rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega)]
      have hget_eq : g[j] = y[j]'h1 := by
        dsimp only [g]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left h1]
      have ha_not_βx : a ∉ β ++ [x] := fun hmem ↦
        hcant a hmem j h1.le (htake_eq ▸ M.mem_cont_iff.mp ha_cont)
      have ha_not_β : a ∉ β := fun h ↦ ha_not_βx (List.mem_append_left [x] h)
      have ha_ne_x : a ≠ x := fun h ↦ ha_not_βx (by simp [h])
      rw [hget_eq]
      simp only [w, List.getElem_mem h1, ↓reduceIte, idxOf_getElem_of_nodup_aux hy_nd h1]
      by_cases hay : a ∈ y
      · have hle_idx := le_idxOf_of_notMem_take_aux hay (htake_eq ▸ ha_not_take)
        have : ((k - y.idxOf a : ℕ) : ℝ) ≤ ((k - j : ℕ) : ℝ) := by
          exact_mod_cast (show k - y.idxOf a ≤ k - j by omega)
        simp only [hay, ↓reduceIte]; nlinarith
      · have : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - j by omega)
        simp only [hay, ha_not_β, ha_ne_x, ↓reduceIte]
        split_ifs <;> nlinarith [hπ_nonneg a, hm_nonneg]
    · by_cases h2 : j = k
      · subst h2
        have htake_eq : g.take k = y := by
          dsimp only [g, k]; rw [List.append_assoc, List.append_assoc, List.take_left]
        have hget_eq : g[k] = z := by
          dsimp only [g]
          rw [List.getElem_append_left (by simp [k]), List.getElem_append_left (by simp [k]),
            List.getElem_append_right (by dsimp [k]; omega)]
          simp [k]
        have ha_not_y : a ∉ y := htake_eq ▸ ha_not_take
        have ha_not_βx : a ∉ β ++ [x] := fun hmem ↦
          hcant a hmem k le_rfl
            (by rw [List.take_length, ← htake_eq]; exact M.mem_cont_iff.mp ha_cont)
        have ha_not_β : a ∉ β := fun h ↦ ha_not_βx (List.mem_append_left [x] h)
        have ha_ne_x : a ≠ x := fun h ↦ ha_not_βx (by simp [h])
        rw [hget_eq]
        simp only [w, hdisj_y_z, hz_not_β, hx_ne_z.symm, ha_not_y, ha_not_β, ha_ne_x, ↓reduceIte]
        split_ifs <;> linarith [hπ_nonneg a, hm_nonneg]
      · by_cases h3 : j < k + 1 + k'
        · let r : ℕ := j - (k + 1)
          have hr_lt : r < k' := by dsimp only [r]; omega
          have htake_eq : g.take j = y ++ [z] ++ β.take r := by
            dsimp only [g, r]
            rw [List.take_append_of_le_length (by simp; omega),
              List.take_append, List.take_of_length_le (by simp; omega)]
            simp [k]
          have hget_eq : g[j] = β[r]'hr_lt := by
            dsimp only [g, r]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [k]
          have ha_not_y : a ∉ y := fun h ↦ ha_not_take (by rw [htake_eq]; simp [h])
          have ha_ne_z : a ≠ z := fun h ↦ ha_not_take (by rw [htake_eq, h]; simp)
          have hβm : β[r] ∈ β := List.getElem_mem hr_lt
          have hny : β[r] ∉ y := fun h ↦ hdisj_y_β _ h hβm
          rw [hget_eq]
          simp only [w, hny, hβm, ha_not_y, ha_ne_z, ↓reduceIte,
            idxOf_getElem_of_nodup_aux hβ_nd hr_lt]
          by_cases haβ : a ∈ β
          · have hle_idx : r ≤ β.idxOf a :=
              le_idxOf_of_notMem_take_aux haβ (fun h ↦ ha_not_take (by rw [htake_eq]; simp [h]))
            have : ((r + 1 : ℕ) : ℝ) ≤ ((β.idxOf a + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show r + 1 ≤ β.idxOf a + 1 by omega)
            simp only [haβ, ↓reduceIte]; nlinarith
          · have : ((r + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show r + 1 ≤ k' + 1 by omega)
            simp only [haβ, ↓reduceIte]
            split_ifs <;> nlinarith [hπ_nonneg a, hm_nonneg]
        · let r : ℕ := j - (k + 1 + k')
          have hr_lt : r < m := by dsimp only [r]; omega
          have htake_eq : g.take j = y ++ [z] ++ β ++ π.take r := by
            dsimp only [g, r]
            rw [List.take_append, List.take_of_length_le (by simp; omega)]
            congr 2; simp [k, k']; omega
          have hget_eq : g[j] = π[r]'hr_lt := by
            dsimp only [g, r]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp [k, k']; omega
          have ha_not_y : a ∉ y := fun h ↦ ha_not_take (by rw [htake_eq]; simp [h])
          have ha_ne_z : a ≠ z := fun h ↦ ha_not_take (by rw [htake_eq, h]; simp)
          have ha_not_β : a ∉ β := fun h ↦ ha_not_take (by rw [htake_eq]; simp [h])
          have ha_ne_x : a ≠ x := fun hax ↦ by
            have htake_G : u ++ g.take j ∈ G.words := (G.mem_flatMinor_iff hu).mp
              (hu_flat.symm ▸ M.mem_of_prefix (List.take_prefix j g) hg_bas.mem)
            have hF₀_le : F₀ ≤ G.toFlat (u ++ g.take j) htake_G := by
              have heq : u ++ g.take j = ((u ++ y) ++ (z :: β)) ++ π.take r := by
                rw [htake_eq]; simp [List.append_assoc]
              exact (G.toFlat_le_append (heq ▸ htake_G)).trans_eq
                ((G.toFlat_eq_iff _ _).mpr (by rw [heq]; exact FlatEquiv.refl G _))
            have hx_cont' : x ∈ G.cont (u ++ g.take j) := by
              rw [G.mem_cont_iff, List.append_assoc]
              exact (G.mem_flatMinor_iff hu).mp (hu_flat.symm ▸ M.mem_cont_iff.mp (hax ▸ ha_cont))
            have hdisj := hI.flatKappa_disjoint_flatCont (G.toFlat (u ++ g.take j) htake_G)
            rw [G.flatCont_toFlat htake_G] at hdisj
            exact Finset.disjoint_left.mp hdisj
              (hI.flat_le_iff_flatKappa_subset.mp hF₀_le hx_in_F₀) hx_cont'
          have hπm : π[r] ∈ π := List.getElem_mem hr_lt
          have hny : π[r] ∉ y := fun h ↦ hdisj_y_π _ h hπm
          have hnβ : π[r] ∉ β := fun h ↦ hdisj_β_π _ h hπm
          have hnx : π[r] ≠ x := fun h ↦ hx_not_π (h ▸ hπm)
          have hnz : π[r] ≠ z := fun h ↦ hz_not_π (h ▸ hπm)
          rw [hget_eq]
          simp only [w, hny, hnβ, hnx, hnz, hπm, ha_not_y, ha_not_β, ha_ne_x, ha_ne_z, ↓reduceIte,
            idxOf_getElem_of_nodup_aux hπ_nd hr_lt]
          by_cases haπ : a ∈ π
          · have hle_idx : r ≤ π.idxOf a :=
              le_idxOf_of_notMem_take_aux haπ (fun h ↦ ha_not_take (by rw [htake_eq]; simp [h]))
            have : ((r + 1 : ℕ) : ℝ) ≤ ((π.idxOf a + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show r + 1 ≤ π.idxOf a + 1 by omega)
            simp only [haπ, ↓reduceIte]; nlinarith
          · have : ((r + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show r + 1 ≤ m + 1 by omega)
            simp only [haπ, ↓reduceIte]; nlinarith
  let w₁ : List α := z :: (β ++ [x])
  have hw₁_le : w₁.length ≤ g.length := by
    rw [hg_bas.length_eq_greedoidRank]; exact M.length_le_greedoidRank hzβx
  obtain ⟨γ, hγ_sub, hw₁γ_mem, hw₁γ_len⟩ := M.exists_append_of_length_le hg_bas.mem hzβx hw₁_le
  have hw₁γ_bas : M.IsBasic (w₁ ++ γ) := (M.isBasic_iff_length_eq_greedoidRank).mpr
    ⟨hw₁γ_mem, by rw [hw₁γ_len, hg_bas.length_eq_greedoidRank]⟩
  have hdiff_eq : g.toFinset \ w₁.toFinset = y.toFinset ∪ π.toFinset := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, g, w₁, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨(((hay | rfl) | haβ) | haπ), hnot1⟩
      · exact Or.inl hay
      · exact (hnot1 (Or.inl rfl)).elim
      · exact (hnot1 (Or.inr (Or.inl haβ))).elim
      · exact Or.inr haπ
    · rintro (hay | haπ)
      · refine ⟨Or.inl (Or.inl (Or.inl hay)), ?_⟩
        rintro (rfl | haβ | rfl)
        · exact hdisj_y_z (List.mem_toFinset.mp hay)
        · exact hdisj_y_β a (List.mem_toFinset.mp hay) (List.mem_toFinset.mp haβ)
        · exact hx_not_y (List.mem_toFinset.mp hay)
      · refine ⟨Or.inr haπ, ?_⟩
        rintro (rfl | haβ | rfl)
        · exact hz_not_π (List.mem_toFinset.mp haπ)
        · exact hdisj_β_π a (List.mem_toFinset.mp haβ) (List.mem_toFinset.mp haπ)
        · exact hx_not_π (List.mem_toFinset.mp haπ)
  have hγ_sub_yπ : γ.toFinset ⊆ y.toFinset ∪ π.toFinset := hdiff_eq ▸ hγ_sub
  have hcard_yπ : (y.toFinset ∪ π.toFinset).card = k + m := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a hay haπ ↦
      hdisj_y_π a (List.mem_toFinset.mp hay) (List.mem_toFinset.mp haπ)),
      List.toFinset_card_of_nodup hy_nd, List.toFinset_card_of_nodup hπ_nd]
  have hcard_γ : γ.toFinset.card + 1 = k + m := by
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp (M.nodup hw₁γ_mem)).2.1]
    simp only [List.length_append, g, List.length_cons] at hw₁γ_len
    dsimp only [k, k', m] at hw₁γ_len ⊢; omega
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp
    (show ((y.toFinset ∪ π.toFinset) \ γ.toFinset).card = 1 by
      have := Finset.card_sdiff_add_card_eq_card hγ_sub_yπ; omega)
  have hd_mem : d ∈ (y.toFinset ∪ π.toFinset) \ γ.toFinset := hd_eq ▸ Finset.mem_singleton_self d
  have hd_yπ : d ∈ y.toFinset ∪ π.toFinset := (Finset.mem_sdiff.mp hd_mem).1
  have hd_g : d ∈ g.toFinset := by
    simp only [g, List.toFinset_append, Finset.mem_union]
    exact (Finset.mem_union.mp hd_yπ).imp (fun h ↦ Or.inl (Or.inl h)) id
  have hv_supp : (w₁ ++ γ).toFinset = insert x (g.toFinset.erase d) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun ha ↦ ?_, ?_⟩
    · rw [List.toFinset_append, Finset.mem_union] at ha
      rcases ha with haw₁ | haγ
      · simp only [w₁, List.toFinset_cons, List.toFinset_append, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at haw₁
        rcases haw₁ with rfl | haβ | rfl
        · refine Or.inr ⟨fun h ↦ (Finset.mem_union.mp (h ▸ hd_yπ)).elim
            (fun h' ↦ hdisj_y_z (List.mem_toFinset.mp h'))
            (fun h' ↦ hz_not_π (List.mem_toFinset.mp h')), by simp [g]⟩
        · refine Or.inr ⟨fun h ↦ (Finset.mem_union.mp (h ▸ hd_yπ)).elim
            (fun h' ↦ hdisj_y_β a (List.mem_toFinset.mp h') (List.mem_toFinset.mp haβ))
            (fun h' ↦ hdisj_β_π a (List.mem_toFinset.mp haβ) (List.mem_toFinset.mp h')),
            by simp [g, haβ]⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨fun h ↦ (Finset.mem_sdiff.mp hd_mem).2 (h ▸ haγ),
          (Finset.mem_sdiff.mp (hγ_sub haγ)).1⟩
    · rintro (rfl | ⟨had, hag⟩)
      · simp [w₁]
      · by_cases haw₁ : a ∈ w₁.toFinset
        · simp [haw₁]
        · have ha_γ : a ∈ γ.toFinset := by
            by_contra hnotγ
            exact had (Finset.mem_singleton.mp
              (hd_eq ▸ Finset.mem_sdiff.mpr ⟨hdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hag, haw₁⟩, hnotγ⟩))
          simp [ha_γ]
  have hwx : w x = ((k' + 1 : ℕ) : ℝ) * δ := by simp [w, hx_not_y, hx_not_β]
  have hwd_gt : (1 / 2 : ℝ) < w d := by
    rcases Finset.mem_union.mp hd_yπ with hdy | hdπ
    · have hdy' : d ∈ y := List.mem_toFinset.mp hdy
      have : ((k - y.idxOf d : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show k - y.idxOf d ≤ k by omega)
      simp only [w, hdy', ↓reduceIte]; nlinarith
    · have hdπ' : d ∈ π := List.mem_toFinset.mp hdπ
      have hdny : d ∉ y := fun h ↦ hdisj_y_π d h hdπ'
      have hdnβ : d ∉ β := fun h ↦ hdisj_β_π d h hdπ'
      have hdnx : d ≠ x := fun h ↦ hx_not_π (h ▸ hdπ')
      have hdnz : d ≠ z := fun h ↦ hz_not_π (h ▸ hdπ')
      simp only [w, hdny, hdnβ, hdnx, hdnz, hdπ', ↓reduceIte]
      linarith [hπ_nonneg d]
  have hsum_lt : ∑ a ∈ (w₁ ++ γ).toFinset, w a < ∑ a ∈ g.toFinset, w a := by
    rw [hv_supp, Finset.sum_insert (fun h ↦
      hx_not_g (List.mem_toFinset.mp (Finset.mem_of_mem_erase h))),
      ← Finset.add_sum_erase g.toFinset w hd_g]
    linarith
  have hopt := (greedyOptimal_def M).mp (greedyOptimal_flatMinor hGO F_X) w g hg_greedy (w₁ ++ γ)
    hw₁γ_bas
  linarith

/-- Lemma `lem:key-lemma`: in a local poset greedoid with linear greedy optimality, if `X ⊆ Y`,
`z ∉ Y`, and `(greedyRep G / Y)(z) ≠ 0`, then `r(F_{X+z}) - r(F_X) ≤ r(F_{Y+z}) - r(F_Y)`. -/
theorem flatRank_sub_le_of_subset [Fintype α] {G : LanguageGreedoid α} (hLP : G.IsLocalPoset)
    (hGO : GreedyOptimal G) {X Y : Finset α} (hXY : X ⊆ Y) {z : α} (_hz : z ∉ Y)
    (hne : marginalReturn (greedyRep G) z Y ≠ 0) :
    G.flatRank (greedyRepOptFlat G (insert z X)) - G.flatRank (greedyRepOptFlat G X) ≤
      G.flatRank (greedyRepOptFlat G (insert z Y)) - G.flatRank (greedyRepOptFlat G Y) := by
  have hI : G.IsInterval := hLP.isInterval
  set F_X := greedyRepOptFlat G X; set F_Xz := greedyRepOptFlat G (insert z X)
  set F_Y := greedyRepOptFlat G Y; set F_Yz := greedyRepOptFlat G (insert z Y)
  have hFX_le_FXz : F_X ≤ F_Xz := greedyRepOptFlat_mono hI hGO (Finset.subset_insert z X)
  rcases hFX_le_FXz.eq_or_lt with heq | hFX_lt_FXz
  · rw [heq, Nat.sub_self]; exact Nat.zero_le _
  · obtain ⟨αw, hαw_sub, hαw_quot⟩ := exists_quot_cons_of_greedyRepOptFlat_lt hI hFX_lt_FXz
    have hFX_le_FY : F_X ≤ F_Y := greedyRepOptFlat_mono hI hGO hXY
    have hzα_in_FY : (z :: αw) ∈ (G.flatMinor F_Y).words := by
      rcases hFX_le_FY.eq_or_lt with hXY_eq | hFX_lt_FY
      · rw [← hXY_eq]; exact G.flatQuot_subset_flatMinor hαw_quot
      · suffices hind : ∀ α' : List α, α' <+: αw → (z :: α') ∈ (G.flatMinor F_Y).words from
          hind αw (List.prefix_refl αw)
        intro α'
        induction α' using List.reverseRecOn with
        | nil =>
          intro _
          have hz_not_KY : z ∉ G.flatKappa F_Y := fun hzK ↦ by
            have hunion : G.flatKappa F_Y ∪ insert z Y = G.flatKappa F_Y ∪ Y := by
              ext a; simp only [Finset.mem_union, Finset.mem_insert]
              exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun h'' ↦ Or.inl (h'' ▸ hzK)) Or.inr),
                fun h ↦ h.elim Or.inl (fun h' ↦ Or.inr (Or.inr h'))⟩
            have hb_eq : minorBasisRank G F_Y (insert z Y) = minorBasisRank G F_Y Y := by
              rw [minorBasisRank_eq_sub_flatRank hI, minorBasisRank_eq_sub_flatRank hI, hunion]
            have hFY_feas_ins : IsGreedyRepFeasible G (insert z Y) F_Y := by
              obtain ⟨w, hw, hw_flat, hw_sub⟩ :=
                (isGreedyRepFeasible_def G _ _).mp (greedyRepOptFlat_feasible G Y)
              exact (isGreedyRepFeasible_def G _ _).mpr
                ⟨w, hw, hw_flat, hw_sub.trans (Finset.subset_insert z Y)⟩
            have hle1 : greedyRep G (insert z Y) ≤ greedyRep G Y := by
              rw [greedyRepOptFlat_eq G Y, psiFn_def, ← hb_eq, ← psiFn_def]
              exact greedyRep_le G hFY_feas_ins
            have hle2 := monotone_greedyRep hI hGO (Finset.subset_insert z Y)
            rw [marginalReturn_def] at hne
            exact hne (sub_eq_zero.mpr (le_antisymm hle1 hle2))
          obtain ⟨u, hu, hu_flat, huzα, -⟩ := G.mem_flatQuot_iff.mp hαw_quot
          have huz : u ++ [z] ∈ G.words :=
            G.mem_of_prefix ⟨αw, by simp [List.append_assoc]⟩ huzα
          have hnot_le : ¬ G.toFlat (u ++ [z]) huz ≤ F_Y := fun hle ↦
            hz_not_KY (hI.flat_le_iff_flatKappa_subset.mp hle
              (G.toFinset_subset_flatKappa huz (by simp)))
          have hz_cont : z ∈ G.flatCont F_Y :=
            mem_flatCont_of_covBy_not_le hI hu huz (hu_flat.symm ▸ hFX_le_FY) hnot_le
          obtain ⟨v, hv, hv_flat⟩ := G.exists_rep_toFlat F_Y
          rw [← hv_flat, G.mem_flatMinor_iff hv, ← G.mem_cont_iff, ← G.flatCont_toFlat hv, hv_flat]
          exact hz_cont
        | append_singleton β x ih =>
          intro hpref
          have hzβ_Y := ih ((List.prefix_append β [x]).trans hpref)
          have hβx_sub : (β ++ [x]).toFinset ⊆ X := fun a ha ↦
            (Finset.mem_sdiff.mp (hαw_sub
              (List.mem_toFinset.mpr (hpref.subset (List.mem_toFinset.mp ha))))).1
          have hzβx_X : (z :: (β ++ [x])) ∈ (G.flatMinor F_X).words :=
            (G.flatMinor F_X).mem_of_prefix (List.cons_prefix_cons.mpr ⟨rfl, hpref⟩)
              (G.flatQuot_subset_flatMinor hαw_quot)
          exact key_lemma_step hLP hGO hXY hFX_lt_FY hβx_sub hzβx_X hzβ_Y
    obtain ⟨v, hv, hv_flat⟩ := G.exists_rep_toFlat F_Y
    have hvzα : v ++ (z :: αw) ∈ G.words := (G.mem_flatMinor_iff hv).mp (hv_flat.symm ▸ hzα_in_FY)
    have hFY_le_FYz : F_Y ≤ F_Yz := greedyRepOptFlat_mono hI hGO (Finset.subset_insert z Y)
    have hFXz_le_FYz : F_Xz ≤ F_Yz :=
      greedyRepOptFlat_mono hI hGO (Finset.insert_subset_insert z hXY)
    have hsupp : (v ++ (z :: αw)).toFinset ⊆ G.flatKappa F_Yz := fun a ha ↦ by
      rw [List.toFinset_append, Finset.mem_union] at ha
      rcases ha with hav | hazα
      · exact hI.flat_le_iff_flatKappa_subset.mp hFY_le_FYz
          (hv_flat ▸ G.toFinset_subset_flatKappa hv hav)
      · obtain ⟨u, -, -, huzα, huzα_flat⟩ := G.mem_flatQuot_iff.mp hαw_quot
        have huzα_eq : G.toFlat (u ++ z :: αw) huzα = F_Xz := huzα_flat
        exact hI.flat_le_iff_flatKappa_subset.mp hFXz_le_FYz
          (huzα_eq ▸ G.toFinset_subset_flatKappa huzα
            (List.mem_toFinset.mpr (List.mem_append_right u (List.mem_toFinset.mp hazα))))
    have hrank_le : G.flatRank (G.toFlat (v ++ (z :: αw)) hvzα) ≤ G.flatRank F_Yz :=
      G.flatRank_mono (hI.toFlat_le_of_support_subset_flatKappa hvzα hsupp)
    rw [G.flatRank_toFlat hvzα, List.length_append, ← G.flatRank_toFlat hv, hv_flat] at hrank_le
    have hquot_len : (z :: αw).length + G.flatRank F_X = G.flatRank F_Xz :=
      G.flatQuot_length_eq hαw_quot
    omega

/-! ### Main Result 1 (`mr:lp-greedy=>pm-greedoid` / `thm:lp-greedy=>pm-greedoid`) -/

/-- For a local poset greedoid with linear greedy optimality, `greedyRep G` is a polymatroid
rank function. -/
theorem isPolymatroidFn_greedyRep [Fintype α] {G : LanguageGreedoid α} (hLP : G.IsLocalPoset)
    (hGO : GreedyOptimal G) : IsPolymatroidFn (greedyRep G) := by
  have hI : G.IsInterval := hLP.isInterval
  have hmono : Monotone (greedyRep G) := monotone_greedyRep hI hGO
  rw [isPolymatroidFn_iff]
  refine ⟨by simpa using greedyRep_toFinset G G.nil_mem, hmono, ?_⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro X Y hXY z hz
  by_cases hzero : marginalReturn (greedyRep G) z Y = 0
  · rw [hzero]; exact hmono.marginalReturn_nonneg z X
  · set F_X := greedyRepOptFlat G X; set F_Xz := greedyRepOptFlat G (insert z X)
    set F_Y := greedyRepOptFlat G Y; set F_Yz := greedyRepOptFlat G (insert z Y)
    have hFX_le : F_X ≤ F_Xz := greedyRepOptFlat_mono hI hGO (Finset.subset_insert z X)
    have hFY_le : F_Y ≤ F_Yz := greedyRepOptFlat_mono hI hGO (Finset.subset_insert z Y)
    have hfl : ∀ S, G.flatRank (greedyRepOptFlat G S) +
        minorBasisRank G (greedyRepOptFlat G S) S = G.basisRank S := fun S ↦
      flatRank_add_minorBasisRank_eq_basisRank_of_optimal hI (greedyRepOptFlat_eq G S)
    have hfl_X : G.flatRank F_X + minorBasisRank G F_X X = G.basisRank X := hfl X
    have hfl_Xz : G.flatRank F_Xz + minorBasisRank G F_Xz (insert z X) = G.basisRank (insert z X) :=
      hfl (insert z X)
    have hfl_Y : G.flatRank F_Y + minorBasisRank G F_Y Y = G.basisRank Y := hfl Y
    have hfl_Yz : G.flatRank F_Yz + minorBasisRank G F_Yz (insert z Y) = G.basisRank (insert z Y) :=
      hfl (insert z Y)
    have hbY_inc : G.basisRank (insert z Y) = G.basisRank Y + 1 := by
      rcases hFY_le.eq_or_lt with hFY_eq | hFY_lt
      · have hne_b : minorBasisRank G F_Y (insert z Y) ≠ minorBasisRank G F_Y Y := fun heq ↦ by
          apply hzero
          rw [marginalReturn_def, greedyRepOptFlat_eq G (insert z Y), greedyRepOptFlat_eq G Y]
          change psiFn G F_Yz (insert z Y) - psiFn G F_Y Y = 0
          rw [← hFY_eq, psiFn_def, psiFn_def, heq, sub_self]
        have := minorBasisRank_mono G F_Y (Finset.subset_insert z Y)
        have := minorBasisRank_insert_le G F_Y Y z
        rw [← hfl_Yz, ← hfl_Y, ← hFY_eq]; omega
      · have hsucc := flatRank_add_minorBasisRank_insert_eq_succ_of_lt hI hGO
          (show greedyRepOptFlat G Y < greedyRepOptFlat G (insert z Y) from hFY_lt)
        change G.flatRank F_Y + minorBasisRank G F_Y Y + 1 =
          G.flatRank F_Yz + minorBasisRank G F_Yz (insert z Y) at hsucc
        omega
    have hbX_inc : G.basisRank (insert z X) = G.basisRank X + 1 := by
      have hb_pm := ((greedyOptimal_iff_basisRank_matroid_and_closed G).mp hGO).1
      have hmr := hb_pm.marginalReturn_le_of_subset hXY z
      rw [marginalReturn_def, marginalReturn_def, hbY_inc, Nat.cast_add, Nat.cast_one] at hmr
      have hge : G.basisRank X + 1 ≤ G.basisRank (insert z X) :=
        Nat.cast_le.mp (show ((G.basisRank X + 1 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
      have := G.basisRank_insert_le X z; omega
    have hkey : G.flatRank F_Xz - G.flatRank F_X ≤ G.flatRank F_Yz - G.flatRank F_Y :=
      flatRank_sub_le_of_subset hLP hGO hXY hz hzero
    have hbdiff : (minorBasisRank G F_Yz (insert z Y) : ℝ) - (minorBasisRank G F_Y Y : ℝ) ≤
        (minorBasisRank G F_Xz (insert z X) : ℝ) - (minorBasisRank G F_X X : ℝ) := by
      have h1 : (G.flatRank F_Xz : ℝ) + (minorBasisRank G F_Xz (insert z X) : ℝ) =
          (G.flatRank F_X : ℝ) + (minorBasisRank G F_X X : ℝ) + 1 := by
        exact_mod_cast (show G.flatRank F_Xz + minorBasisRank G F_Xz (insert z X) =
          G.flatRank F_X + minorBasisRank G F_X X + 1 by omega)
      have h2 : (G.flatRank F_Yz : ℝ) + (minorBasisRank G F_Yz (insert z Y) : ℝ) =
          (G.flatRank F_Y : ℝ) + (minorBasisRank G F_Y Y : ℝ) + 1 := by
        exact_mod_cast (show G.flatRank F_Yz + minorBasisRank G F_Yz (insert z Y) =
          G.flatRank F_Y + minorBasisRank G F_Y Y + 1 by omega)
      have h3 : (G.flatRank F_Xz : ℝ) - (G.flatRank F_X : ℝ) ≤
          (G.flatRank F_Yz : ℝ) - (G.flatRank F_Y : ℝ) := by
        rw [← Nat.cast_sub (G.flatRank_mono hFX_le), ← Nat.cast_sub (G.flatRank_mono hFY_le)]
        exact Nat.cast_le.mpr hkey
      linarith
    have hr_pos : (0 : ℝ) < (G.greedoidRank : ℝ) + 1 := by positivity
    rw [marginalReturn_def, marginalReturn_def, greedyRepOptFlat_eq G (insert z Y),
      greedyRepOptFlat_eq G Y, greedyRepOptFlat_eq G (insert z X), greedyRepOptFlat_eq G X]
    change psiFn G F_Yz (insert z Y) - psiFn G F_Y Y ≤ psiFn G F_Xz (insert z X) - psiFn G F_X X
    rw [psiFn_eq_floor_add_frac, psiFn_eq_floor_add_frac, psiFn_eq_floor_add_frac,
      psiFn_eq_floor_add_frac, hfl_Yz, hfl_Y, hfl_Xz, hfl_X, hbY_inc, hbX_inc]
    have hdiv := div_le_div_of_nonneg_right hbdiff hr_pos.le
    push_cast
    linarith [sub_div (minorBasisRank G F_Yz (insert z Y) : ℝ) (minorBasisRank G F_Y Y : ℝ)
        ((G.greedoidRank : ℝ) + 1),
      sub_div (minorBasisRank G F_Xz (insert z X) : ℝ) (minorBasisRank G F_X X : ℝ)
        ((G.greedoidRank : ℝ) + 1)]

/-- For a local poset greedoid with linear greedy optimality, `greedyRep G` is a polymatroid
representation of `G`. -/
theorem isPolymatroidRep_greedyRep [Fintype α] {G : LanguageGreedoid α} (hLP : G.IsLocalPoset)
    (hGO : GreedyOptimal G) : IsPolymatroidRep G (greedyRep G) := by
  rw [isPolymatroidRep_iff_step (isPolymatroidFn_greedyRep hLP hGO)]
  intro w hw x
  rw [← G.mem_cont_iff]
  exact mem_cont_iff_marginalReturn_greedyRep_eq_one hLP.isInterval hGO hw x

/-- Main Result 1 (`thm:lp-greedy=>pm-greedoid`, explicit witness): for a local poset greedoid
with linear greedy optimality, `greedyRep G` is an aligned polymatroid representation of `G`. -/
theorem isAlignedRep_greedyRep [Fintype α] {G : LanguageGreedoid α} (hLP : G.IsLocalPoset)
    (hGO : GreedyOptimal G) : IsAlignedRep G (greedyRep G) := by
  have hI : G.IsInterval := hLP.isInterval
  have hrep : IsPolymatroidRep G (greedyRep G) := isPolymatroidRep_greedyRep hLP hGO
  have hpm : IsPolymatroidFn (greedyRep G) := hrep.isPolymatroidFn
  rw [isAlignedRep_def]; refine ⟨hrep, ?_⟩; rw [isAligned_def]
  let φ : G.Flat → PolymatroidCloseds (greedyRep G) hpm :=
    fun F ↦ (polymatroidSpan (greedyRep G) hpm).toCloseds (G.flatKappa F)
  have hmono : Monotone φ := fun F₁ F₂ hle ↦
    (polymatroidSpan (greedyRep G) hpm).monotone (hI.flat_le_iff_flatKappa_subset.mp hle)
  have hagree : ∀ (w : List α) (hw : w ∈ G.words),
      greedyRep G w.toFinset = greedyRep G (φ (G.toFlat w hw) : Finset α) := by
    intro w hw
    change greedyRep G w.toFinset =
      greedyRep G (polymatroidSpan (greedyRep G) hpm (G.flatKappa (G.toFlat w hw)))
    rw [rho_polymatroidSpan hpm,
      ← Finset.union_eq_right.mpr (G.toFinset_subset_flatKappa hw)]
    refine (rho_union_eq_of_forall_insert_eq hpm fun x hx ↦ ?_).symm
    have hx_not_cont : x ∉ G.cont w := by
      have hdisj := hI.flatKappa_disjoint_flatCont (G.toFlat w hw)
      rw [G.flatCont_toFlat hw] at hdisj; exact Finset.disjoint_left.mp hdisj hx
    rw [greedyRep_insert_toFinset_of_notMem_cont hI hGO hw hx_not_cont, greedyRep_toFinset G hw,
      psiFn_def, G.flatRank_toFlat hw, minorBasisRank_eq_sub_flatRank hI,
      Finset.union_eq_left.mpr (Finset.insert_subset hx (G.toFinset_subset_flatKappa hw)),
      hI.basisRank_flatKappa, Nat.sub_self]; simp
  have hrho_φ : ∀ F : G.Flat, greedyRep G (φ F : Finset α) = (G.flatRank F : ℝ) := fun F ↦ by
    obtain ⟨w, hw, rfl⟩ := G.exists_rep_toFlat F
    rw [← hagree w hw, greedyRep_toFinset G hw, G.flatRank_toFlat hw]
  refine ⟨φ, (isAlignedWith_def G (greedyRep G) hpm φ).mpr ⟨hmono, hagree, ?_, ?_⟩⟩
  · exact fun w hw ↦
      (G.toFinset_subset_flatKappa hw).trans ((polymatroidSpan (greedyRep G) hpm).le_closure _)
  · intro F₁ F₂ hcov
    obtain ⟨hle, hrank⟩ := G.covBy_iff_le_and_flatRank_eq.mp hcov
    have hφ_lt : φ F₁ < φ F₂ := by
      rw [polymatroidCloseds_lt_iff_rho_lt hpm (hmono hle), hrho_φ F₁, hrho_φ F₂, hrank]
      push_cast; linarith
    refine ⟨hφ_lt, fun C hlt1 hlt2 ↦ ?_⟩
    have h2 : greedyRep G (C : Finset α) < greedyRep G (φ F₂ : Finset α) :=
      (polymatroidCloseds_lt_iff_rho_lt hpm hlt2.le).mp hlt2
    rw [hrho_φ F₂, hrank] at h2
    obtain ⟨x, hxC, hxφ⟩ := Finset.exists_of_ssubset (hlt1 : (φ F₁ : Finset α) ⊂ (C : Finset α))
    have hmr_φ_pos : 0 < marginalReturn (greedyRep G) x (φ F₁ : Finset α) := by
      have hne : greedyRep G (insert x (φ F₁ : Finset α)) ≠ greedyRep G (φ F₁ : Finset α) :=
        fun heq ↦ hxφ ((φ F₁).2.closure_eq ▸ (mem_polymatroidSpan_iff hpm _ _).mpr heq)
      rw [marginalReturn_def]
      exact sub_pos.mpr (lt_of_le_of_ne (hpm.monotone (Finset.subset_insert _ _)) (Ne.symm hne))
    have hmr_φ_lt : marginalReturn (greedyRep G) x (φ F₁ : Finset α) < 1 := by
      have hle := hpm.monotone (Finset.insert_subset hxC hlt1.le)
      rw [marginalReturn_def, hrho_φ F₁]; push_cast at h2; linarith
    obtain ⟨w₁, hw₁, rfl⟩ := G.exists_rep_toFlat F₁
    have hw₁_sub : w₁.toFinset ⊆ (φ (G.toFlat w₁ hw₁) : Finset α) :=
      (G.toFinset_subset_flatKappa hw₁).trans ((polymatroidSpan (greedyRep G) hpm).le_closure _)
    have hmr_eq : marginalReturn (greedyRep G) x w₁.toFinset =
        marginalReturn (greedyRep G) x (φ (G.toFlat w₁ hw₁) : Finset α) := by
      have hle1 := hpm.marginalReturn_le_of_subset hw₁_sub x
      have hle2 := hpm.monotone (Finset.insert_subset_insert x hw₁_sub)
      rw [marginalReturn_def, marginalReturn_def, ← hagree w₁ hw₁] at hle1 ⊢; linarith
    rcases marginalReturn_greedyRep_eq_zero_or_ge_one hI hGO hw₁ x with h0 | hge <;> linarith

/-- Main Result 1 (`mr:lp-greedy=>pm-greedoid` / `thm:lp-greedy=>pm-greedoid`): every local poset
greedoid on which the greedy algorithm solves every linear optimization over basic words admits an
aligned polymatroid representation. -/
theorem exists_isAlignedRep_of_isLocalPoset_of_greedyOptimal [Fintype α]
    {G : LanguageGreedoid α} (hLP : G.IsLocalPoset) (hGO : GreedyOptimal G) :
    ∃ ρ : Finset α → ℝ, IsAlignedRep G ρ :=
  ⟨greedyRep G, isAlignedRep_greedyRep hLP hGO⟩

end Papers.arxiv_2411_15363
