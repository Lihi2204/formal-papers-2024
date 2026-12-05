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

public import Papers.arxiv_2411_15363.Defs

/-!
# Polymatroid Representations, Alignment, Optimism, and the Forking Lemma

This module formalizes the foundational structural results of Streit–Garg (`arXiv:2411.15363`)
connecting polymatroid representations, integral and aligned representations, optimism, and the
Forking Lemma for interval greedoids under standard Lean axioms:

- Proposition `prop:int` (`isInterval_of_isPolymatroidRep`): every polymatroid-representable
  greedoid has the interval property.
- Lemma `lem:std` (`card_le_rho_of_subset_feasible`, `rho_eq_card_iff_feasible`): for any subset
  `X` of a feasible support `Y`, `|X| ≤ ρ(X)` with equality iff `X` is a feasible support.
- Proposition `prop:representation->local-poset` (`isLocalPoset_of_isPolymatroidRep`): every
  polymatroid-representable greedoid is a local poset greedoid.
- Lemma `lem:pa-rank` (`integralRep_eq_rank_of_isPartialAlphabet`): integral representations agree
  with greedoid rank on all partial alphabets.
- Proposition `prop:int->aligned` (`isAligned_of_isIntegralRep`, `isAlignedRep_of_isIntegralRep`):
  every integral representation is aligned.
- Theorem `thm:pm->optimism` (`isOptimistic_of_isAlignedRep`): every greedoid admitting an aligned
  representation is optimistic.
- Lemma `lem:inner-forking` (`inner_forking`) and Lemma `lem:forking` (`forking_lemma`).
- Proposition `prop:amplified-forking` (`amplified_forking_lemma` and
  `amplified_forking_literal_counterexample`): the repaired Amplified Forking Lemma for
  `(F ⊔ F') / F'` together with a counterexample to the literal typo `(F ⊔ F') / F` in the paper.
- Proposition `prop:strong-opt` (`exists_suffix_mem_of_notMem_flatKappa`,
  `exists_suffix_append_singleton_of_notMem_flatKappa`, and
  `isStronglyOptimistic_of_isInterval_of_isOptimistic`): optimism plus the interval property yields
  eventual continuation for every non-loop outside `κ[u]` and strong optimism.
-/

public section

namespace Papers.arxiv_2411_15363

open PaperLib.Greedoid PaperLib.Greedoid.LanguageGreedoid

variable {α : Type*} [DecidableEq α]

/-! ### Private Order Helpers for `hI.flatInf` and `hI.flatSup` -/

private theorem flatInf_le_left [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : hI.flatInf F₁ F₂ ≤ F₁ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  have h1 := hI.kernelClosure_mono (Finset.inter_subset_left (s₁ := G.flatKappa F₁)
    (s₂ := G.flatKappa F₂))
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F₁), hI.kappaInv_flatKappa] at h1

private theorem flatInf_le_right [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : hI.flatInf F₁ F₂ ≤ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  have h1 := hI.kernelClosure_mono (Finset.inter_subset_right (s₁ := G.flatKappa F₁)
    (s₂ := G.flatKappa F₂))
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F₂), hI.kappaInv_flatKappa] at h1

private theorem le_flatInf [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {F F₁ F₂ : G.Flat} (h1 : F ≤ F₁) (h2 : F ≤ F₂) : F ≤ hI.flatInf F₁ F₂ := by
  rw [hI.flat_le_iff_flatKappa_subset, hI.flatKappa_flatInf]
  have hsub : G.flatKappa F ⊆ G.flatKappa F₁ ∩ G.flatKappa F₂ :=
    Finset.subset_inter ((hI.flat_le_iff_flatKappa_subset).mp h1)
      ((hI.flat_le_iff_flatKappa_subset).mp h2)
  exact (G.isPartialAlphabet_flatKappa F).subset_kernelClosure.trans (hI.kernelClosure_mono hsub)

private theorem flatInf_comm [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : hI.flatInf F₁ F₂ = hI.flatInf F₂ F₁ :=
  le_antisymm (le_flatInf hI (flatInf_le_right hI F₁ F₂) (flatInf_le_left hI F₁ F₂))
    (le_flatInf hI (flatInf_le_right hI F₂ F₁) (flatInf_le_left hI F₂ F₁))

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
  have hsub : G.flatKappa F₁ ∪ G.flatKappa F₂ ⊆ G.flatKappa F :=
    Finset.union_subset ((hI.flat_le_iff_flatKappa_subset).mp h1)
      ((hI.flat_le_iff_flatKappa_subset).mp h2)
  have hmono := hI.kernelClosure_mono hsub
  rwa [← hI.flatKappa_kappaInv_eq_kernelClosure (G.flatKappa F), hI.kappaInv_flatKappa] at hmono

private theorem flatSup_covBy_of_flatInf_covBy [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {F₁ F₂ : G.Flat} (hcov : hI.flatInf F₁ F₂ ⋖ F₁) :
    F₂ ⋖ hI.flatSup F₁ F₂ := by
  have hrank_cov := (G.covBy_iff_le_and_flatRank_eq.mp hcov).2
  have hnot_le : ¬ F₁ ≤ F₂ := by
    intro hle
    have heq : hI.flatInf F₁ F₂ = F₁ :=
      le_antisymm (flatInf_le_left hI F₁ F₂) (le_flatInf hI le_rfl hle)
    rw [heq] at hrank_cov
    omega
  have hlt : F₂ < hI.flatSup F₁ F₂ := by
    refine lt_of_le_of_ne (le_flatSup_right hI F₁ F₂) ?_
    intro heq
    exact hnot_le ((le_flatSup_left hI F₁ F₂).trans heq.symm.le)
  have hrank_lt : G.flatRank F₂ < G.flatRank (hI.flatSup F₁ F₂) := G.flatRank_strictMono hlt
  have hsubmod := hI.flatRank_submodular F₁ F₂
  rw [G.covBy_iff_le_and_flatRank_eq]
  exact ⟨le_flatSup_right hI F₁ F₂, by omega⟩

/-! ### Interval and Local Poset Properties of Polymatroid Representations -/

/-- Every greedoid admitting a polymatroid representation has the interval property. -/
theorem isInterval_of_isPolymatroidRep {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) : G.IsInterval := by
  rw [G.isInterval_iff_isSetInterval, G.isSetInterval_def]
  intro X Y Z hXY hYZ hX hY hZ x hxZ hxX hxZ'
  obtain ⟨u, hu, rfl⟩ := G.mem_feasibleSupports_iff.mp hX
  obtain ⟨v, hv, rfl⟩ := G.mem_feasibleSupports_iff.mp hY
  obtain ⟨w, hw, rfl⟩ := G.mem_feasibleSupports_iff.mp hZ
  have hxw : x ∉ w := fun h ↦ hxZ (List.mem_toFinset.mpr h)
  have hxu : x ∉ u := fun h ↦ hxZ (hYZ (hXY (List.mem_toFinset.mpr h)))
  have hux : u ++ [x] ∈ G.words :=
    (G.append_singleton_mem_iff_insert_mem_feasibleSupports hu hxu).mpr hxX
  have hwx : w ++ [x] ∈ G.words :=
    (G.append_singleton_mem_iff_insert_mem_feasibleSupports hw hxw).mpr hxZ'
  have hmr_u : marginalReturn ρ x u.toFinset = 1 :=
    (hrep.append_singleton_mem_iff hu x).mp hux
  have hmr_w : marginalReturn ρ x w.toFinset = 1 :=
    (hrep.append_singleton_mem_iff hw x).mp hwx
  have hle1 : marginalReturn ρ x v.toFinset ≤ marginalReturn ρ x u.toFinset :=
    hrep.isPolymatroidFn.marginalReturn_le_of_subset hXY x
  have hle2 : marginalReturn ρ x w.toFinset ≤ marginalReturn ρ x v.toFinset :=
    hrep.isPolymatroidFn.marginalReturn_le_of_subset hYZ x
  have hmr_v : marginalReturn ρ x v.toFinset = 1 := by linarith
  have hvx : v ++ [x] ∈ G.words := (hrep.append_singleton_mem_iff hv x).mpr hmr_v
  have hsupp : (v ++ [x]).toFinset = insert x v.toFinset := by ext a; simp
  exact G.mem_feasibleSupports_iff.mpr ⟨v ++ [x], hvx, hsupp⟩

/-- Helper for `card_le_rho_of_subset_feasible` and `rho_eq_card_iff_feasible`: given a nonempty
subset `X` of a feasible support `Y`, there is a feasible word `u` inside `Y` and `z ∈ X \ u` such
that `u ++ [z]` is feasible and `X ⊆ insert z u.toFinset`. -/
private theorem exists_max_word_not_superset {G : LanguageGreedoid α} {X Y : Finset α}
    (hXY : X ⊆ Y) (hY : Y ∈ G.feasibleSupports) (hXne : X.Nonempty) :
    ∃ u ∈ G.words, ∃ z ∈ X, z ∉ u ∧ u ++ [z] ∈ G.words ∧
      X.erase z ⊆ u.toFinset ∧ X ∩ u.toFinset = X.erase z ∧
      X ∪ u.toFinset = (u ++ [z]).toFinset := by
  classical
  obtain ⟨w, hw, hwY⟩ := G.mem_feasibleSupports_iff.mp hY
  let P : ℕ → Prop := fun k ↦
    ∃ u ∈ G.words, u.toFinset ⊆ Y ∧ ¬ X ⊆ u.toFinset ∧ u.length = k
  let S : Finset ℕ := (Finset.range (Y.card + 1)).filter P
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      [], G.nil_mem, by simp, ?_, rfl⟩
    intro hsub
    obtain ⟨a, ha⟩ := hXne
    exact absurd (hsub ha) (by simp)
  let m : ℕ := S.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  obtain ⟨u, hu, huY, hnot_sub, hulen⟩ := (Finset.mem_filter.mp hm_mem).2
  have hu_lt_w : u.length < w.length := by
    rw [G.length_eq_card_toFinset hu, G.length_eq_card_toFinset hw, hwY]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨huY, ?_⟩)
    intro heq
    exact hnot_sub (heq ▸ hXY)
  obtain ⟨z, hzw, hzu, huz⟩ := G.exchange_notMem hw hu hu_lt_w
  have hzY : z ∈ Y := hwY ▸ List.mem_toFinset.mpr hzw
  have huzY : (u ++ [z]).toFinset ⊆ Y := by
    intro a ha
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at ha
    rcases ha with ha | rfl
    · exact huY ha
    · exact hzY
  have hX_sub_uz : X ⊆ (u ++ [z]).toFinset := by
    by_contra hnot
    have hlen_le : (u ++ [z]).length ≤ Y.card := by
      rw [G.length_eq_card_toFinset huz]
      exact Finset.card_le_card huzY
    have hmem_S : (u ++ [z]).length ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), u ++ [z], huz, huzY, hnot, rfl⟩
    have hle : (u ++ [z]).length ≤ m := Finset.le_max' S _ hmem_S
    simp [hulen] at hle
  have hzX : z ∈ X := by
    by_contra hzX
    apply hnot_sub
    intro a ha
    have ha_uz := hX_sub_uz ha
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at ha_uz
    rcases ha_uz with ha_u | rfl
    · exact ha_u
    · exact absurd ha hzX
  have herase_sub : X.erase z ⊆ u.toFinset := by
    intro a ha
    obtain ⟨hane, haX⟩ := Finset.mem_erase.mp ha
    have ha_uz := hX_sub_uz haX
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at ha_uz
    rcases ha_uz with ha_u | rfl
    · exact ha_u
    · exact absurd rfl hane
  have hinter : X ∩ u.toFinset = X.erase z := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨haX, hau⟩
      exact ⟨fun h ↦ hzu (h ▸ List.mem_toFinset.mp hau), haX⟩
    · rintro ⟨hane, haX⟩
      exact ⟨haX, herase_sub (Finset.mem_erase.mpr ⟨hane, haX⟩)⟩
  have hunion : X ∪ u.toFinset = (u ++ [z]).toFinset := by
    ext a
    simp only [Finset.mem_union, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false]
    constructor
    · rintro (haX | hau)
      · have ha_uz := hX_sub_uz haX
        simpa only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] using ha_uz
      · exact Or.inl hau
    · rintro (hau | rfl)
      · exact Or.inr hau
      · exact Or.inl hzX
  exact ⟨u, hu, z, hzX, hzu, huz, herase_sub, hinter, hunion⟩

/-- For any polymatroid representation `ρ` and any subset `X` of a feasible support `Y`,
`|X| ≤ ρ(X)`. -/
theorem card_le_rho_of_subset_feasible {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) {X Y : Finset α}
    (hXY : X ⊆ Y) (hY : Y ∈ G.feasibleSupports) : (X.card : ℝ) ≤ ρ X := by
  induction hn : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · simp only [Finset.card_empty] at hn
      subst hn
      simp [hrep.isPolymatroidFn.map_empty]
    · obtain ⟨u, hu, z, hzX, -, huz, -, hinter, hunion⟩ :=
        exists_max_word_not_superset hXY hY hXne
      have hcard_inter : (X ∩ u.toFinset).card + 1 = X.card := by
        rw [hinter]
        exact Finset.card_erase_add_one hzX
      have hlt : (X ∩ u.toFinset).card < n := by omega
      have hih : ((X ∩ u.toFinset).card : ℝ) ≤ ρ (X ∩ u.toFinset) :=
        ih _ hlt (Finset.inter_subset_left.trans hXY) rfl
      have hsubmod : ρ (X ∪ u.toFinset) + ρ (X ∩ u.toFinset) ≤ ρ X + ρ u.toFinset :=
        (TauCeti.isSubmodular_def ρ).mp hrep.isPolymatroidFn.submodular X u.toFinset
      have hrho_u : ρ u.toFinset = (u.length : ℝ) := hrep.rho_toFinset hu
      have hrho_uz : ρ (X ∪ u.toFinset) = (u.length : ℝ) + 1 := by
        rw [hunion, hrep.rho_toFinset huz]
        simp
      have hcard_cast : ((X ∩ u.toFinset).card : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (hcard_inter.trans hn)
      linarith

/-- For any polymatroid representation `ρ` and any subset `X` of a feasible support `Y`,
`ρ(X) = |X|` if and only if `X` is a feasible support. -/
theorem rho_eq_card_iff_feasible {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) {X Y : Finset α}
    (hXY : X ⊆ Y) (hY : Y ∈ G.feasibleSupports) :
    ρ X = (X.card : ℝ) ↔ X ∈ G.feasibleSupports := by
  constructor
  · intro heq
    induction hn : X.card using Nat.strong_induction_on generalizing X with
    | _ n ih =>
      rcases X.eq_empty_or_nonempty with rfl | hXne
      · exact G.mem_feasibleSupports_iff.mpr ⟨[], G.nil_mem, by simp⟩
      · obtain ⟨u, hu, z, hzX, -, huz, herase_sub, -, -⟩ :=
          exists_max_word_not_superset hXY hY hXne
        have hmr_u : marginalReturn ρ z u.toFinset = 1 :=
          (hrep.append_singleton_mem_iff hu z).mp huz
        have hmr_le : marginalReturn ρ z u.toFinset ≤ marginalReturn ρ z (X.erase z) :=
          hrep.isPolymatroidFn.marginalReturn_le_of_subset herase_sub z
        have hins : insert z (X.erase z) = X := Finset.insert_erase hzX
        rw [hmr_u, marginalReturn_def, hins] at hmr_le
        have herase_le : ((X.erase z).card : ℝ) ≤ ρ (X.erase z) :=
          card_le_rho_of_subset_feasible hrep ((Finset.erase_subset z X).trans hXY) hY
        have hcard_erase : (X.erase z).card + 1 = X.card := Finset.card_erase_add_one hzX
        have hcard_cast : ((X.erase z).card : ℝ) + 1 = (X.card : ℝ) := by
          exact_mod_cast hcard_erase
        have hrho_erase : ρ (X.erase z) = ((X.erase z).card : ℝ) := by linarith
        have hlt : (X.erase z).card < n := by omega
        have herase_feas : X.erase z ∈ G.feasibleSupports :=
          ih _ hlt ((Finset.erase_subset z X).trans hXY) hrho_erase rfl
        obtain ⟨v, hv, hv_supp⟩ := G.mem_feasibleSupports_iff.mp herase_feas
        have hmr_v : marginalReturn ρ z v.toFinset = 1 := by
          rw [marginalReturn_def, hv_supp, hins]
          linarith
        have hvz : v ++ [z] ∈ G.words := (hrep.append_singleton_mem_iff hv z).mpr hmr_v
        refine G.mem_feasibleSupports_iff.mpr ⟨v ++ [z], hvz, ?_⟩
        ext a
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, hv_supp]
        conv_rhs => rw [← hins]
        rw [Finset.mem_insert]
        tauto
  · intro hX
    obtain ⟨w, hw, rfl⟩ := G.mem_feasibleSupports_iff.mp hX
    rw [hrep.rho_toFinset hw, G.length_eq_card_toFinset hw]

/-- Every greedoid admitting a polymatroid representation is a local poset greedoid. -/
theorem isLocalPoset_of_isPolymatroidRep {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (hrep : IsPolymatroidRep G ρ) : G.IsLocalPoset := by
  rw [G.isLocalPoset_iff_isInterval_and_isLocalInter]
  refine ⟨isInterval_of_isPolymatroidRep hrep, ?_⟩
  rw [G.isLocalInter_def]
  intro X hX y z hy hz hXy hXz
  by_cases hyz : y = z
  · subst hyz
    simpa [Finset.erase_idem] using hXy
  · have hunion : X.erase y ∪ X.erase z = X := by
      ext a
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨-, ha⟩ | ⟨-, ha⟩) <;> exact ha
      · intro ha
        by_cases hay : a = y
        · exact Or.inr ⟨hay ▸ hyz, ha⟩
        · exact Or.inl ⟨hay, ha⟩
    have hinter : X.erase y ∩ X.erase z = (X.erase y).erase z := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    have hsub : (X.erase y).erase z ⊆ X :=
      (Finset.erase_subset z _).trans (Finset.erase_subset y X)
    have hrhoX : ρ X = (X.card : ℝ) :=
      (rho_eq_card_iff_feasible hrep Finset.Subset.rfl hX).mpr hX
    have hrhoXy : ρ (X.erase y) = ((X.erase y).card : ℝ) :=
      (rho_eq_card_iff_feasible hrep (Finset.erase_subset y X) hX).mpr hXy
    have hrhoXz : ρ (X.erase z) = ((X.erase z).card : ℝ) :=
      (rho_eq_card_iff_feasible hrep (Finset.erase_subset z X) hX).mpr hXz
    have hle : (((X.erase y).erase z).card : ℝ) ≤ ρ ((X.erase y).erase z) :=
      card_le_rho_of_subset_feasible hrep hsub hX
    have hsubmod : ρ (X.erase y ∪ X.erase z) + ρ (X.erase y ∩ X.erase z) ≤
        ρ (X.erase y) + ρ (X.erase z) :=
      (TauCeti.isSubmodular_def ρ).mp hrep.isPolymatroidFn.submodular (X.erase y) (X.erase z)
    rw [hunion, hinter] at hsubmod
    have hcard_y : (X.erase y).card + 1 = X.card := Finset.card_erase_add_one hy
    have hcard_z : (X.erase z).card + 1 = X.card := Finset.card_erase_add_one hz
    have hz_in : z ∈ X.erase y := Finset.mem_erase.mpr ⟨Ne.symm hyz, hz⟩
    have hcard_yz : ((X.erase y).erase z).card + 1 = (X.erase y).card :=
      Finset.card_erase_add_one hz_in
    have hcy : ((X.erase y).card : ℝ) + 1 = (X.card : ℝ) := by exact_mod_cast hcard_y
    have hcz : ((X.erase z).card : ℝ) + 1 = (X.card : ℝ) := by exact_mod_cast hcard_z
    have hcyz : (((X.erase y).erase z).card : ℝ) + 1 = ((X.erase y).card : ℝ) := by
      exact_mod_cast hcard_yz
    have hrho_yz : ρ ((X.erase y).erase z) = (((X.erase y).erase z).card : ℝ) := by linarith
    exact (rho_eq_card_iff_feasible hrep hsub hX).mp hrho_yz

/-! ### Integral Representations and Alignment -/

/-- Any integral polymatroid representation agrees with greedoid rank on every partial alphabet. -/
theorem integralRep_eq_rank_of_isPartialAlphabet [Fintype α] {G : LanguageGreedoid α}
    {ρ : Finset α → ℝ} (hint : IsIntegralRep G ρ) {X : Finset α}
    (hX : G.IsPartialAlphabet X) : ρ X = (G.rank X : ℝ) := by
  have hrep := hint.isPolymatroidRep
  have hρ := hrep.isPolymatroidFn
  obtain ⟨w, hw, hw_sub, hw_len⟩ := G.exists_word_length_eq_rank X
  have hword : ∀ v : List α, v ∈ G.words → v.toFinset ⊆ X →
      ρ (w.toFinset ∪ v.toFinset) = ρ w.toFinset := by
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      intro _ _
      simp
    | append_singleton u a ih =>
      intro hua hua_sub
      have hu : u ∈ G.words := G.prefix_closed hua
      have hu_sub : u.toFinset ⊆ X := fun b hb ↦ hua_sub (by simp [hb])
      have ha_X : a ∈ X := hua_sub (by simp)
      have hih : ρ (w.toFinset ∪ u.toFinset) = ρ w.toFinset := ih hu hu_sub
      have hsupp : w.toFinset ∪ (u ++ [a]).toFinset = insert a (w.toFinset ∪ u.toFinset) := by
        ext b; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]; tauto
      rw [hsupp]
      have hmr_u : marginalReturn ρ a u.toFinset = 1 :=
        (hrep.append_singleton_mem_iff hu a).mp hua
      have hmr_le : marginalReturn ρ a (w.toFinset ∪ u.toFinset) ≤ 1 := by
        have h := hρ.marginalReturn_le_of_subset
          (Finset.subset_union_right (s₁ := w.toFinset) (s₂ := u.toFinset)) a
        linarith
      have hmr_nonneg : 0 ≤ marginalReturn ρ a (w.toFinset ∪ u.toFinset) :=
        hρ.marginalReturn_nonneg a _
      obtain ⟨n₁, hn₁⟩ := hint.exists_int (insert a (w.toFinset ∪ u.toFinset))
      obtain ⟨n₂, hn₂⟩ := hint.exists_int (w.toFinset ∪ u.toFinset)
      rw [marginalReturn_def, hn₁, hn₂] at hmr_le hmr_nonneg
      have hdiff_nonneg : (0 : ℤ) ≤ n₁ - n₂ := by
        have : ((0 : ℤ) : ℝ) ≤ ((n₁ - n₂ : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hdiff_le : n₁ - n₂ ≤ 1 := by
        have : ((n₁ - n₂ : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hcases : n₁ = n₂ ∨ n₁ = n₂ + 1 := by omega
      rcases hcases with rfl | rfl
      · linarith
      · exfalso
        have hmr_ge : marginalReturn ρ a (w.toFinset ∪ u.toFinset) ≤
            marginalReturn ρ a w.toFinset :=
          hρ.marginalReturn_le_of_subset Finset.subset_union_left a
        have hmono : ρ (insert a w.toFinset) ≤ ρ (insert a (w.toFinset ∪ u.toFinset)) :=
          hρ.monotone (Finset.insert_subset_insert a Finset.subset_union_left)
        have hmr_w : marginalReturn ρ a w.toFinset = 1 := by
          simp only [marginalReturn_def] at hmr_ge ⊢
          push_cast at hn₁
          linarith
        have hwa : w ++ [a] ∈ G.words := (hrep.append_singleton_mem_iff hw a).mpr hmr_w
        have hwa_sub : (w ++ [a]).toFinset ⊆ X := by
          intro b hb
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hb
          rcases hb with hb | rfl
          · exact hw_sub hb
          · exact ha_X
        have hle_rank := G.length_le_rank hwa hwa_sub
        simp [hw_len] at hle_rank
  have hinsert : ∀ y ∈ X, ρ (insert y w.toFinset) = ρ w.toFinset := by
    intro y hy
    rw [G.isPartialAlphabet_def] at hX
    obtain ⟨v, hv, hv_sub, hyv⟩ := hX y hy
    have h1 : ρ w.toFinset ≤ ρ (insert y w.toFinset) :=
      hρ.monotone (Finset.subset_insert y _)
    have h2 : ρ (insert y w.toFinset) ≤ ρ (w.toFinset ∪ v.toFinset) :=
      hρ.monotone (Finset.insert_subset
        (Finset.mem_union_right _ (List.mem_toFinset.mpr hyv)) Finset.subset_union_left)
    have h3 : ρ (w.toFinset ∪ v.toFinset) = ρ w.toFinset := hword v hv hv_sub
    linarith
  have hunion : w.toFinset ∪ X = X := Finset.union_eq_right.mpr hw_sub
  conv_lhs => rw [← hunion]
  rw [rho_union_eq_of_forall_insert_eq hρ hinsert, hrep.rho_toFinset hw, hw_len]

/-- Every integral polymatroid representation is aligned. -/
theorem isAligned_of_isIntegralRep [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (hint : IsIntegralRep G ρ) : IsAligned G ρ hint.isPolymatroidRep.isPolymatroidFn := by
  have hrep := hint.isPolymatroidRep
  have hρ := hrep.isPolymatroidFn
  have hI : G.IsInterval := isInterval_of_isPolymatroidRep hrep
  let φ : G.Flat → PolymatroidCloseds ρ hρ :=
    fun F ↦ (polymatroidSpan ρ hρ).toCloseds (G.flatKappa F)
  have hmono : Monotone φ := by
    intro F₁ F₂ hle
    exact (polymatroidSpan ρ hρ).monotone ((hI.flat_le_iff_flatKappa_subset).mp hle)
  have hrho_φ : ∀ F : G.Flat, ρ (φ F : Finset α) = (G.flatRank F : ℝ) := by
    intro F
    change ρ (polymatroidSpan ρ hρ (G.flatKappa F)) = (G.flatRank F : ℝ)
    rw [rho_polymatroidSpan hρ,
      integralRep_eq_rank_of_isPartialAlphabet hint (G.isPartialAlphabet_flatKappa F),
      hI.rank_flatKappa F]
  rw [isAligned_def]
  refine ⟨φ, (isAlignedWith_def G ρ hρ φ).mpr ⟨hmono, ?_, ?_, ?_⟩⟩
  · intro w hw
    rw [hrho_φ (G.toFlat w hw), G.flatRank_toFlat hw, hrep.rho_toFinset hw]
  · intro w hw
    exact (G.toFinset_subset_flatKappa hw).trans ((polymatroidSpan ρ hρ).le_closure _)
  · intro F₁ F₂ hcov
    obtain ⟨hle, hrank⟩ := G.covBy_iff_le_and_flatRank_eq.mp hcov
    have hφ_le : φ F₁ ≤ φ F₂ := hmono hle
    have hφ_lt : φ F₁ < φ F₂ := by
      rw [polymatroidCloseds_lt_iff_rho_lt hρ hφ_le, hrho_φ F₁, hrho_φ F₂, hrank]
      push_cast
      linarith
    refine ⟨hφ_lt, fun C hlt1 hlt2 ↦ ?_⟩
    have h1 : ρ (φ F₁ : Finset α) < ρ (C : Finset α) :=
      (polymatroidCloseds_lt_iff_rho_lt hρ hlt1.le).mp hlt1
    have h2 : ρ (C : Finset α) < ρ (φ F₂ : Finset α) :=
      (polymatroidCloseds_lt_iff_rho_lt hρ hlt2.le).mp hlt2
    rw [hrho_φ F₁] at h1
    rw [hrho_φ F₂, hrank] at h2
    obtain ⟨n, hn⟩ := hint.exists_int (C : Finset α)
    rw [hn] at h1 h2
    have hlt_int1 : (G.flatRank F₁ : ℤ) < n := by
      have : ((G.flatRank F₁ : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hlt_int2 : n < (G.flatRank F₁ : ℤ) + 1 := by
      have : (n : ℝ) < ((G.flatRank F₁ + 1 : ℤ) : ℝ) := by push_cast at h2 ⊢; linarith
      exact_mod_cast this
    omega

/-- Every integral representation of a greedoid is an aligned representation. -/
theorem isAlignedRep_of_isIntegralRep [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (hint : IsIntegralRep G ρ) : IsAlignedRep G ρ :=
  (isAlignedRep_def G ρ).mpr ⟨hint.isPolymatroidRep, isAligned_of_isIntegralRep hint⟩

/-! ### Optimism from Aligned Representations -/

/-- Every greedoid admitting an aligned polymatroid representation is optimistic. -/
theorem isOptimistic_of_isAlignedRep [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (halign : IsAlignedRep G ρ) : IsOptimistic G := by
  classical
  rw [isAlignedRep_def] at halign
  obtain ⟨hrep, halign'⟩ := halign
  rw [isAligned_def] at halign'
  obtain ⟨φ, hφ⟩ := halign'
  have hρ := hrep.isPolymatroidFn
  rw [isOptimistic_def]
  intro y hy_loop w hw
  have hy_exists : ∃ v ∈ G.words, y ∈ v := by
    by_contra h
    push Not at h
    exact hy_loop (G.isLoop_iff.mpr h)
  obtain ⟨v, hv, hyv⟩ := hy_exists
  have hy_top : y ∈ (φ (G.toFlat w hw.mem) : Finset α) := by
    obtain ⟨t, hvt⟩ := G.exists_extend_basic hv
    have hflat_eq : G.toFlat (v ++ t) hvt.mem = G.toFlat w hw.mem := by
      rw [← G.top_eq_toFlat_of_isBasic hvt, G.top_eq_toFlat_of_isBasic hw]
    rw [← hflat_eq]
    exact hφ.inclusion hvt.mem (List.mem_toFinset.mpr (List.mem_append_left t hyv))
  have hy_bot : y ∉ (φ (G.toFlat [] G.nil_mem) : Finset α) := by
    intro hyb
    have hrho_bot : ρ (φ (G.toFlat [] G.nil_mem) : Finset α) = 0 := by
      rw [← hφ.agreement G.nil_mem]
      simpa using hρ.map_empty
    have hrho_y_le : ρ {y} ≤ 0 := by
      calc ρ {y} ≤ ρ (φ (G.toFlat [] G.nil_mem) : Finset α) :=
            hρ.monotone (Finset.singleton_subset_iff.mpr hyb)
        _ = 0 := hrho_bot
    obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem hyv
    have hv₁y : v₁ ++ [y] ∈ G.words := by
      have hpref : (v₁ ++ [y]) ++ v₂ ∈ G.words := by simpa [List.append_assoc] using hv
      exact G.prefix_closed hpref
    have hv₁ : v₁ ∈ G.words := G.prefix_closed hv₁y
    have hmr : marginalReturn ρ y v₁.toFinset = 1 :=
      (hrep.append_singleton_mem_iff hv₁ y).mp hv₁y
    have hmr_le : marginalReturn ρ y v₁.toFinset ≤ marginalReturn ρ y ∅ :=
      hρ.marginalReturn_le_of_subset (Finset.empty_subset _) y
    rw [marginalReturn_empty_of_map_empty hρ.map_empty] at hmr_le
    linarith
  let P : ℕ → Prop := fun k ↦
    ∃ hk : k ≤ w.length,
      y ∈ (φ (G.toFlat (w.take k) (G.mem_of_prefix (List.take_prefix k w) hw.mem)) : Finset α)
  have hP_len : P w.length := ⟨le_rfl, by simpa [List.take_length] using hy_top⟩
  let m : ℕ := Nat.find ⟨w.length, hP_len⟩
  obtain ⟨hm_le, hm_mem⟩ := Nat.find_spec ⟨w.length, hP_len⟩
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have hfe : G.toFlat (w.take m) (G.mem_of_prefix (List.take_prefix m w) hw.mem) =
        G.toFlat [] G.nil_mem := by
      apply (G.toFlat_eq_iff _ _).mpr
      have htake : w.take m = [] := by simp [hm0]
      simpa [htake] using FlatEquiv.refl G []
    exact hy_bot (hfe ▸ hm_mem)
  obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
  have hi_lt : i < w.length := by omega
  have hi_le : i ≤ w.length := by omega
  have hy_not_i :
      y ∉ (φ (G.toFlat (w.take i) (G.mem_of_prefix (List.take_prefix i w) hw.mem)) : Finset α) := by
    intro hmem_i
    have hlt_m : i < m := by omega
    exact Nat.find_min ⟨w.length, hP_len⟩ hlt_m ⟨hi_le, hmem_i⟩
  let u : List α := w.take i
  have hu : u ∈ G.words := G.mem_of_prefix (List.take_prefix i w) hw.mem
  have htake_succ : w.take (i + 1) = u ++ [w[i]] := List.take_succ_eq_append_getElem hi_lt
  have hux : u ++ [w[i]] ∈ G.words := by
    rw [← htake_succ]
    exact G.mem_of_prefix (List.take_prefix (i + 1) w) hw.mem
  have hy_in_ux : y ∈ (φ (G.toFlat (u ++ [w[i]]) hux) : Finset α) := by
    have h1 : G.toFlat (w.take m) (G.mem_of_prefix (List.take_prefix m w) hw.mem) =
        G.toFlat (u ++ [w[i]]) hux := by
      apply (G.toFlat_eq_iff _ _).mpr
      rw [hi_eq, htake_succ]
      exact FlatEquiv.refl G _
    rwa [← h1]
  have hcov : G.toFlat u hu ⋖ G.toFlat (u ++ [w[i]]) hux := by
    rw [G.covBy_iff_le_and_flatRank_eq, G.flatRank_toFlat hu, G.flatRank_toFlat hux]
    exact ⟨G.toFlat_le_append hux, by simp⟩
  have hφ_cov : φ (G.toFlat u hu) ⋖ φ (G.toFlat (u ++ [w[i]]) hux) := hφ.covBy hcov
  let C : PolymatroidCloseds ρ hρ :=
    (polymatroidSpan ρ hρ).toCloseds (insert y (φ (G.toFlat u hu) : Finset α))
  have hC_ge : φ (G.toFlat u hu) ≤ C :=
    (Finset.subset_insert y _).trans ((polymatroidSpan ρ hρ).le_closure _)
  have hC_gt : φ (G.toFlat u hu) < C := by
    refine lt_of_le_of_ne hC_ge ?_
    intro heq
    have hyC : y ∈ (C : Finset α) :=
      (polymatroidSpan ρ hρ).le_closure _ (Finset.mem_insert_self y _)
    rw [← heq] at hyC
    exact hy_not_i hyC
  have hC_le : C ≤ φ (G.toFlat (u ++ [w[i]]) hux) := by
    have hsub : insert y (φ (G.toFlat u hu) : Finset α) ⊆
        (φ (G.toFlat (u ++ [w[i]]) hux) : Finset α) :=
      Finset.insert_subset hy_in_ux hφ_cov.le
    exact (polymatroidSpan ρ hρ).closure_min hsub (φ (G.toFlat (u ++ [w[i]]) hux)).2
  have hC_eq : C = φ (G.toFlat (u ++ [w[i]]) hux) := by
    by_contra hne
    exact hφ_cov.2 hC_gt (lt_of_le_of_ne hC_le hne)
  have hrho_ins_φ : ρ (insert y (φ (G.toFlat u hu) : Finset α)) = (u.length : ℝ) + 1 := by
    calc ρ (insert y (φ (G.toFlat u hu) : Finset α))
        = ρ (C : Finset α) := (rho_polymatroidSpan hρ _).symm
      _ = ρ (φ (G.toFlat (u ++ [w[i]]) hux) : Finset α) := by rw [hC_eq]
      _ = ρ (u ++ [w[i]]).toFinset := (hφ.agreement hux).symm
      _ = (u.length : ℝ) + 1 := by rw [hrep.rho_toFinset hux]; simp
  have hrho_φu : ρ (φ (G.toFlat u hu) : Finset α) = (u.length : ℝ) := by
    rw [← hφ.agreement hu, hrep.rho_toFinset hu]
  have hu_sub_φ : u.toFinset ⊆ (φ (G.toFlat u hu) : Finset α) := hφ.inclusion hu
  have hmr_ge : marginalReturn ρ y (φ (G.toFlat u hu) : Finset α) ≤ marginalReturn ρ y u.toFinset :=
    hρ.marginalReturn_le_of_subset hu_sub_φ y
  have hmr_le : ρ (insert y u.toFinset) ≤ ρ (insert y (φ (G.toFlat u hu) : Finset α)) :=
    hρ.monotone (Finset.insert_subset_insert y hu_sub_φ)
  have hmr_u : marginalReturn ρ y u.toFinset = 1 := by
    rw [marginalReturn_def, marginalReturn_def, hrho_ins_φ, hrho_φu, hrep.rho_toFinset hu] at hmr_ge
    rw [marginalReturn_def, hrep.rho_toFinset hu]
    linarith
  have huy : u ++ [y] ∈ G.words := (hrep.append_singleton_mem_iff hu y).mpr hmr_u
  exact ⟨i, hi_le, G.mem_cont_iff.mpr huy⟩

/-! ### The Forking Lemma and Amplified Forking Lemma -/

/-- Helper for `inner_forking`: if `u ++ [x] ++ s` admits a continuation `z` that is not a
continuation of `u ++ [y] ++ s`, then `u ++ [y] ++ s ++ [x]` is feasible. -/
private theorem inner_forking_of_exists_cont_diff [Fintype α] {G : LanguageGreedoid α}
    {u s : List α} {x y : α}
    (huxs : u ++ [x] ++ s ∈ G.words) (huys : u ++ [y] ++ s ∈ G.words)
    (hz : ∃ z ∈ G.cont (u ++ [x] ++ s), z ∉ G.cont (u ++ [y] ++ s)) :
    u ++ [y] ++ s ++ [x] ∈ G.words := by
  obtain ⟨z, hzx, hzy⟩ := hz
  have huxsz : u ++ [x] ++ s ++ [z] ∈ G.words := G.mem_cont_iff.mp hzx
  have huysz : u ++ [y] ++ s ++ [z] ∉ G.words := fun h ↦ hzy (G.mem_cont_iff.mpr h)
  have hlt : (u ++ [y] ++ s).length < (u ++ [x] ++ s ++ [z]).length := by simp
  obtain ⟨a, ha_in, ha_not, huya⟩ := G.exchange_notMem huxsz huys hlt
  simp only [List.mem_append, List.mem_singleton] at ha_in ha_not
  have ha_eq : a = x := by
    rcases ha_in with ((hau | rfl) | has) | rfl
    · exact absurd (Or.inl (Or.inl hau)) ha_not
    · rfl
    · exact absurd (Or.inr has) ha_not
    · exact absurd huya huysz
  rwa [ha_eq] at huya

/-- Inner Forking Lemma: in an interval greedoid, if `u ++ [x] ++ s` and `u ++ [y] ++ s` are
feasible words lying in distinct flats, then `u ++ [y] ++ s ++ [x]` is feasible. -/
theorem inner_forking [Finite α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {u s : List α} {x y : α}
    (huxs : u ++ [x] ++ s ∈ G.words) (huys : u ++ [y] ++ s ∈ G.words)
    (hne : ¬ G.FlatEquiv (u ++ [x] ++ s) (u ++ [y] ++ s)) :
    u ++ [y] ++ s ++ [x] ∈ G.words := by
  have : Fintype α := Fintype.ofFinite α
  have hcont_ne : G.cont (u ++ [x] ++ s) ≠ G.cont (u ++ [y] ++ s) :=
    fun heq ↦ hne ((hI.flatEquiv_iff_cont_eq huxs huys).mpr heq)
  by_cases hsub : G.cont (u ++ [x] ++ s) ⊆ G.cont (u ++ [y] ++ s)
  · have hnot_sub : ¬ G.cont (u ++ [y] ++ s) ⊆ G.cont (u ++ [x] ++ s) :=
      fun h ↦ hcont_ne (Finset.Subset.antisymm hsub h)
    obtain ⟨z, hzy, hzx⟩ := Finset.not_subset.mp hnot_sub
    have huxsy : u ++ [x] ++ s ++ [y] ∈ G.words :=
      inner_forking_of_exists_cont_diff huys huxs ⟨z, hzy, hzx⟩
    have hlt : (u ++ [y] ++ s).length < (u ++ [x] ++ s ++ [y]).length := by simp
    obtain ⟨a, ha_in, ha_not, huya⟩ := G.exchange_notMem huxsy huys hlt
    simp only [List.mem_append, List.mem_singleton] at ha_in ha_not
    have ha_eq : a = x := by
      rcases ha_in with ((hau | rfl) | has) | rfl
      · exact absurd (Or.inl (Or.inl hau)) ha_not
      · rfl
      · exact absurd (Or.inr has) ha_not
      · exact absurd (Or.inl (Or.inr rfl)) ha_not
    rwa [ha_eq] at huya
  · obtain ⟨z, hzx, hzy⟩ := Finset.not_subset.mp hsub
    exact inner_forking_of_exists_cont_diff huxs huys ⟨z, hzx, hzy⟩

/-- Forking Lemma: in an interval greedoid, if `u` represents `F ⊓ F'` and `x` is a continuation
of `u` with `[u ++ [x]] ≤ F'`, then `x` is a continuation of `F`. -/
theorem forking_lemma [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {F F' : G.Flat} {u : List α} (hu : u ∈ G.words) (hmeet : G.toFlat u hu = hI.flatInf F F')
    {x : α} (hux : u ++ [x] ∈ G.words) (hle : G.toFlat (u ++ [x]) hux ≤ F') :
    x ∈ G.flatCont F := by
  induction hd : G.flatRank F - G.flatRank (G.toFlat u hu)
      using Nat.strong_induction_on generalizing F F' u with
  | _ d ih =>
    have hu_le_F : G.toFlat u hu ≤ F := by
      rw [hmeet]
      exact flatInf_le_left hI F F'
    have hrank_le : G.flatRank (G.toFlat u hu) ≤ G.flatRank F := G.flatRank_mono hu_le_F
    have hux_not_le_F : ¬ G.toFlat (u ++ [x]) hux ≤ F := by
      intro huxF
      have hux_le_meet : G.toFlat (u ++ [x]) hux ≤ G.toFlat u hu := by
        rw [hmeet]
        exact le_flatInf hI huxF hle
      have hrank := G.flatRank_mono hux_le_meet
      simp only [G.flatRank_toFlat] at hrank
      simp at hrank
    by_cases hd0 : d = 0
    · have hrank_eq : G.flatRank (G.toFlat u hu) = G.flatRank F := by omega
      have hFeq : G.toFlat u hu = F := by
        by_contra hne
        have hlt := G.flatRank_strictMono (lt_of_le_of_ne hu_le_F hne)
        omega
      rw [← hFeq, G.flatCont_toFlat hu]
      exact G.mem_cont_iff.mpr hux
    · obtain ⟨wF, hwF, rfl⟩ := G.exists_rep_toFlat F
      obtain ⟨t, hut, hfe⟩ := (G.toFlat_le_iff hu hwF).mp hu_le_F
      have hflat_t : G.toFlat (u ++ t) hut = G.toFlat wF hwF := (G.toFlat_eq_iff hut hwF).mpr hfe
      have ht_ne : t ≠ [] := by
        intro ht0
        subst ht0
        have h1 : G.flatRank (G.toFlat wF hwF) = G.flatRank (G.toFlat u hu) := by
          rw [← hflat_t, G.flatRank_toFlat hut, G.flatRank_toFlat hu]
          simp
        omega
      cases ht : t with
      | nil => exact absurd ht ht_ne
      | cons y rest =>
        subst ht
        have huyrest : u ++ [y] ++ rest ∈ G.words := by
          simpa [List.append_assoc] using hut
        have hflat_yr : G.toFlat (u ++ [y] ++ rest) huyrest = G.toFlat wF hwF := by
          rw [← hflat_t]
          apply (G.toFlat_eq_iff _ _).mpr
          simpa [List.append_assoc] using FlatEquiv.refl G (u ++ y :: rest)
        cases hrest : rest with
        | nil =>
          subst hrest
          have hux0 : u ++ [x] ++ [] ∈ G.words := by simpa using hux
          have huy0 : u ++ [y] ++ [] ∈ G.words := by simpa using huyrest
          have hne_fe : ¬ G.FlatEquiv (u ++ [x] ++ []) (u ++ [y] ++ []) := by
            intro heq
            apply hux_not_le_F
            have heq' : G.toFlat (u ++ [x]) hux = G.toFlat (u ++ [y] ++ []) huy0 := by
              apply (G.toFlat_eq_iff _ _).mpr
              simpa using heq
            rw [heq', hflat_yr]
          have huyx : u ++ [y] ++ [] ++ [x] ∈ G.words := inner_forking hI hux0 huy0 hne_fe
          rw [← hflat_yr, G.flatCont_toFlat huyrest]
          exact G.mem_cont_iff.mpr (by simpa using huyx)
        | cons a rest' =>
          have hlen_lt : (u ++ [x]).length < (u ++ [y] ++ rest).length := by
            simp [hrest]
          have hI' := hI
          rw [G.isInterval_def] at hI'
          obtain ⟨v', hv'_sub, hv'_len, huxv'⟩ := hI' hux huyrest hlen_lt
          have hv'_disj_u : ∀ c ∈ v', c ∉ u := by
            intro c hcv hcu
            have hnd := G.nodup huxv'
            have hdisj := (List.nodup_append.mp hnd).2.2
            exact hdisj c (List.mem_append_left [x] hcu) c hcv rfl
          have hv'_sub_yr : v'.Sublist (y :: rest) := by
            have hsub' : v'.Sublist (u ++ (y :: rest)) := by
              simpa [List.append_assoc] using hv'_sub
            obtain ⟨s₁, s₂, hv'_eq, hs₁, hs₂⟩ := List.sublist_append_iff.mp hsub'
            have hs₁_nil : s₁ = [] := by
              cases hs₁_eq : s₁ with
              | nil => rfl
              | cons c cs =>
                exfalso
                have hc_v' : c ∈ v' := by rw [hv'_eq, hs₁_eq]; simp
                have hc_u : c ∈ u := hs₁.subset (by rw [hs₁_eq]; simp)
                exact hv'_disj_u c hc_v' hc_u
            subst hs₁_nil
            simpa [hv'_eq] using hs₂
          by_cases hyv' : y ∈ v'
          · have hy_not_rest : y ∉ rest := by
              have hnd := G.nodup huyrest
              have hnd_yr : (y :: rest).Nodup :=
                (List.nodup_append.mp (by simpa [List.append_assoc] using hnd)).2.1
              exact (List.nodup_cons.mp hnd_yr).1
            have hhead : ∃ v'', v' = y :: v'' := by
              cases hv'_sub_yr with
              | cons _ hsub_rest => exact absurd (hsub_rest.subset hyv') hy_not_rest
              | cons_cons _ _ => exact ⟨_, rfl⟩
            obtain ⟨v'', rfl⟩ := hhead
            have huxy : u ++ [x] ++ [y] ∈ G.words := by
              have hpref : (u ++ [x] ++ [y]) ++ v'' ∈ G.words := by
                simpa [List.append_assoc] using huxv'
              exact G.prefix_closed hpref
            have huy : u ++ [y] ∈ G.words := G.prefix_closed huyrest
            have hlt_xy : (u ++ [y]).length < (u ++ [x] ++ [y]).length := by simp
            obtain ⟨c, hc_in, hc_not, huyc⟩ := G.exchange_notMem huxy huy hlt_xy
            simp only [List.mem_append, List.mem_singleton] at hc_in hc_not
            have hc_eq : c = x := by
              rcases hc_in with (hcu | rfl) | rfl
              · exact absurd (Or.inl hcu) hc_not
              · rfl
              · exact absurd (Or.inr rfl) hc_not
            have huyx : (u ++ [y]) ++ [x] ∈ G.words := hc_eq ▸ huyc
            have huy_le_F : G.toFlat (u ++ [y]) huy ≤ G.toFlat wF hwF := by
              rw [← hflat_yr]
              exact G.toFlat_le_append huyrest
            have huxy_eq_uyx :
                G.toFlat (u ++ [x] ++ [y]) huxy = G.toFlat ((u ++ [y]) ++ [x]) huyx := by
              apply (G.toFlat_eq_iff _ _).mpr
              apply G.flatEquiv_of_toFinset_eq huxy huyx
              ext c
              simp [or_left_comm]
            have hux_le_uyx :
                G.toFlat (u ++ [x]) hux ≤ G.toFlat ((u ++ [y]) ++ [x]) huyx := by
              rw [← huxy_eq_uyx]
              exact G.toFlat_le_append huxy
            have huyx_not_le_F : ¬ G.toFlat ((u ++ [y]) ++ [x]) huyx ≤ G.toFlat wF hwF :=
              fun h ↦ hux_not_le_F (hux_le_uyx.trans h)
            have hcov_uy :
                G.toFlat (u ++ [y]) huy ⋖ G.toFlat ((u ++ [y]) ++ [x]) huyx := by
              rw [G.covBy_iff_le_and_flatRank_eq, G.flatRank_toFlat huy, G.flatRank_toFlat huyx]
              exact ⟨G.toFlat_le_append huyx, by simp⟩
            have hmeet' :
                G.toFlat (u ++ [y]) huy =
                  hI.flatInf (G.toFlat wF hwF) (G.toFlat ((u ++ [y]) ++ [x]) huyx) := by
              have h1 : G.toFlat (u ++ [y]) huy ≤
                  hI.flatInf (G.toFlat wF hwF) (G.toFlat ((u ++ [y]) ++ [x]) huyx) :=
                le_flatInf hI huy_le_F hcov_uy.le
              have h2 : hI.flatInf (G.toFlat wF hwF) (G.toFlat ((u ++ [y]) ++ [x]) huyx) ≤
                  G.toFlat ((u ++ [y]) ++ [x]) huyx := flatInf_le_right hI _ _
              rcases hcov_uy.eq_or_eq h1 h2 with heq | heq
              · exact heq.symm
              · exfalso
                apply huyx_not_le_F
                rw [← heq]
                exact flatInf_le_left hI _ _
            have hd_lt :
                G.flatRank (G.toFlat wF hwF) - G.flatRank (G.toFlat (u ++ [y]) huy) < d := by
              rw [← hd, G.flatRank_toFlat hu, G.flatRank_toFlat huy, ← hflat_yr,
                G.flatRank_toFlat huyrest]
              simp only [List.length_append, hrest, List.length_cons]
              omega
            exact ih _ hd_lt huy hmeet' huyx le_rfl rfl
          · have hv'_sub_rest : v'.Sublist rest := by
              cases hv'_sub_yr with
              | cons _ hsub_rest => exact hsub_rest
              | cons_cons _ _ => exact absurd List.mem_cons_self hyv'
            have hv'_len_ge : rest.length ≤ v'.length := by
              simp only [List.length_append, List.length_singleton] at hv'_len
              omega
            have hv'_eq_rest : v' = rest :=
              hv'_sub_rest.eq_of_length (Nat.le_antisymm hv'_sub_rest.length_le hv'_len_ge)
            have huxr : u ++ [x] ++ rest ∈ G.words := by
              rw [hv'_eq_rest] at huxv'
              simpa [List.append_assoc] using huxv'
            have hne_fe : ¬ G.FlatEquiv (u ++ [x] ++ rest) (u ++ [y] ++ rest) := by
              intro heq
              apply hux_not_le_F
              have h1 : G.toFlat (u ++ [x]) hux ≤ G.toFlat (u ++ [x] ++ rest) huxr :=
                G.toFlat_le_append huxr
              have h2 : G.toFlat (u ++ [x] ++ rest) huxr = G.toFlat (u ++ [y] ++ rest) huyrest :=
                (G.toFlat_eq_iff _ _).mpr heq
              rw [h2, hflat_yr] at h1
              exact h1
            have huyrx : u ++ [y] ++ rest ++ [x] ∈ G.words :=
              inner_forking hI huxr huyrest hne_fe
            rw [← hflat_yr, G.flatCont_toFlat huyrest]
            exact G.mem_cont_iff.mpr huyrx

/-- Amplified Forking Lemma (repaired statement): in an interval greedoid, every word
`s ∈ F / (F ⊓ F')` has a sublist `s' ∈ (F ⊔ F') / F'`. -/
theorem amplified_forking_lemma [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F F' : G.Flat) {s : List α} (hs : s ∈ G.flatQuot F (hI.flatInf F F')) :
    ∃ s' : List α, s'.Sublist s ∧ s' ∈ G.flatQuot (hI.flatSup F F') F' := by
  induction s using List.reverseRecOn generalizing F with
  | nil =>
    obtain ⟨u, hu, hu_flat, hnil, hF⟩ := G.mem_flatQuot_iff.mp hs
    have hF_eq_inf : F = hI.flatInf F F' := by
      calc F = G.toFlat (u ++ []) hnil := hF.symm
        _ = G.toFlat u hu := (G.toFlat_eq_iff _ _).mpr (by simpa using FlatEquiv.refl G u)
        _ = hI.flatInf F F' := hu_flat
    have hF_le : F ≤ F' := by
      rw [hF_eq_inf]
      exact flatInf_le_right hI F F'
    have hsup : hI.flatSup F F' = F' :=
      le_antisymm (flatSup_le hI hF_le le_rfl) (le_flatSup_right hI F F')
    refine ⟨[], List.Sublist.slnil, ?_⟩
    obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F'
    refine G.mem_flatQuot_iff.mpr ⟨v, hv, rfl, by simpa using hv, ?_⟩
    rw [hsup]
    apply (G.toFlat_eq_iff _ _).mpr
    simpa using FlatEquiv.refl G v
  | append_singleton b x ih =>
    obtain ⟨u, hu, hu_flat, hubx, hF⟩ := G.mem_flatQuot_iff.mp hs
    have hubx' : (u ++ b) ++ [x] ∈ G.words := by simpa [List.append_assoc] using hubx
    have hub : u ++ b ∈ G.words := G.prefix_closed hubx'
    let F₀ : G.Flat := G.toFlat (u ++ b) hub
    have hinf_le_F₀ : hI.flatInf F F' ≤ F₀ := by
      rw [← hu_flat]
      exact G.toFlat_le_append hub
    have hF₀_le_F : F₀ ≤ F := by
      rw [← hF]
      have h1 : G.toFlat (u ++ b) hub ≤ G.toFlat ((u ++ b) ++ [x]) hubx' :=
        G.toFlat_le_append hubx'
      have h2 : G.toFlat ((u ++ b) ++ [x]) hubx' = G.toFlat (u ++ (b ++ [x])) hubx := by
        apply (G.toFlat_eq_iff _ _).mpr
        simpa [List.append_assoc] using FlatEquiv.refl G ((u ++ b) ++ [x])
      rwa [h2] at h1
    have hinf_eq : hI.flatInf F₀ F' = hI.flatInf F F' :=
      le_antisymm
        (le_flatInf hI ((flatInf_le_left hI F₀ F').trans hF₀_le_F) (flatInf_le_right hI F₀ F'))
        (le_flatInf hI hinf_le_F₀ (flatInf_le_right hI F F'))
    have hb_quot : b ∈ G.flatQuot F₀ (hI.flatInf F₀ F') :=
      G.mem_flatQuot_iff.mpr ⟨u, hu, hu_flat.trans hinf_eq.symm, hub, rfl⟩
    obtain ⟨b', hb'_sub, hb'_quot⟩ := ih F₀ hb_quot
    by_cases hsup_eq : hI.flatSup F₀ F' = hI.flatSup F F'
    · refine ⟨b', hb'_sub.trans (List.sublist_append_left b [x]), ?_⟩
      rwa [← hsup_eq]
    · have hF₀_cov_F : F₀ ⋖ F := by
        rw [G.covBy_iff_le_and_flatRank_eq]
        refine ⟨hF₀_le_F, ?_⟩
        rw [← hF, G.flatRank_toFlat hubx, G.flatRank_toFlat hub]
        simp [Nat.add_assoc]
      have hF_not_le : ¬ F ≤ hI.flatSup F₀ F' := by
        intro hle
        apply hsup_eq
        exact le_antisymm
          (flatSup_le hI (hF₀_le_F.trans (le_flatSup_left hI F F')) (le_flatSup_right hI F F'))
          (flatSup_le hI hle (le_flatSup_right hI F₀ F'))
      have hmeet_eq : hI.flatInf F (hI.flatSup F₀ F') = F₀ := by
        have h1 : F₀ ≤ hI.flatInf F (hI.flatSup F₀ F') :=
          le_flatInf hI hF₀_le_F (le_flatSup_left hI F₀ F')
        have h2 : hI.flatInf F (hI.flatSup F₀ F') ≤ F := flatInf_le_left hI _ _
        rcases hF₀_cov_F.eq_or_eq h1 h2 with heq | heq
        · exact heq
        · exfalso
          apply hF_not_le
          rw [← heq]
          exact flatInf_le_right hI _ _
      have hsup_eq' : hI.flatSup F (hI.flatSup F₀ F') = hI.flatSup F F' :=
        le_antisymm
          (flatSup_le hI (le_flatSup_left hI F F')
            (flatSup_le hI (hF₀_le_F.trans (le_flatSup_left hI F F')) (le_flatSup_right hI F F')))
          (flatSup_le hI (le_flatSup_left hI F _)
            ((le_flatSup_right hI F₀ F').trans (le_flatSup_right hI F _)))
      have hcov_sup : hI.flatSup F₀ F' ⋖ hI.flatSup F F' := by
        rw [← hsup_eq']
        exact flatSup_covBy_of_flatInf_covBy hI (by rwa [hmeet_eq])
      have hmeet_symm : G.toFlat (u ++ b) hub = hI.flatInf (hI.flatSup F₀ F') F := by
        change F₀ = hI.flatInf (hI.flatSup F₀ F') F
        rw [flatInf_comm, hmeet_eq]
      have hle_F : G.toFlat ((u ++ b) ++ [x]) hubx' ≤ F := by
        rw [← hF]
        have h2 : G.toFlat ((u ++ b) ++ [x]) hubx' = G.toFlat (u ++ (b ++ [x])) hubx := by
          apply (G.toFlat_eq_iff _ _).mpr
          simpa [List.append_assoc] using FlatEquiv.refl G ((u ++ b) ++ [x])
        exact h2.le
      have hx_cont : x ∈ G.flatCont (hI.flatSup F₀ F') :=
        forking_lemma hI hub hmeet_symm hubx' hle_F
      obtain ⟨v, hv, hv_flat, hvb', hvb'_flat⟩ := G.mem_flatQuot_iff.mp hb'_quot
      have hvb'x : (v ++ b') ++ [x] ∈ G.words := by
        rw [← G.mem_cont_iff, ← G.flatCont_toFlat hvb', hvb'_flat]
        exact hx_cont
      have hvb'x_supp : ((v ++ b') ++ [x]).toFinset ⊆ G.flatKappa (hI.flatSup F F') := by
        intro c hc
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hc
        rcases hc with hc | hcx
        · have hc1 : c ∈ G.flatKappa (hI.flatSup F₀ F') := by
            rw [← hvb'_flat]
            exact G.toFinset_subset_flatKappa hvb' (by simpa using hc)
          exact ((hI.flat_le_iff_flatKappa_subset).mp hcov_sup.le) hc1
        · rw [hcx]
          have hxF : x ∈ G.flatKappa F := by
            rw [← hF]
            exact G.toFinset_subset_flatKappa hubx (by simp)
          exact ((hI.flat_le_iff_flatKappa_subset).mp (le_flatSup_left hI F F')) hxF
      have hW_le : G.toFlat ((v ++ b') ++ [x]) hvb'x ≤ hI.flatSup F F' :=
        hI.toFlat_le_of_support_subset_flatKappa hvb'x hvb'x_supp
      have hW_rank :
          G.flatRank (G.toFlat ((v ++ b') ++ [x]) hvb'x) = G.flatRank (hI.flatSup F F') := by
        have hcov_rank := (G.covBy_iff_le_and_flatRank_eq.mp hcov_sup).2
        rw [hcov_rank, ← hvb'_flat, G.flatRank_toFlat hvb', G.flatRank_toFlat hvb'x]
        simp [Nat.add_assoc]
      have hW_eq : G.toFlat ((v ++ b') ++ [x]) hvb'x = hI.flatSup F F' := by
        by_contra hne
        have hlt := G.flatRank_strictMono (lt_of_le_of_ne hW_le hne)
        omega
      refine ⟨b' ++ [x], hb'_sub.append (List.Sublist.refl [x]), ?_⟩
      refine G.mem_flatQuot_iff.mpr ⟨v, hv, hv_flat, by simpa [List.append_assoc] using hvb'x, ?_⟩
      rw [← hW_eq]
      apply (G.toFlat_eq_iff _ _).mpr
      simpa [List.append_assoc] using FlatEquiv.refl G ((v ++ b') ++ [x])

/-- Counterexample showing that the literal statement writing `(F ⊔ F') / F` instead of
`(F ⊔ F') / F'` in the Amplified Forking Lemma is false even for the 1-element free greedoid. -/
theorem amplified_forking_literal_counterexample :
    ∃ (G : LanguageGreedoid (Fin 1)) (hI : G.IsInterval) (F F' : G.Flat) (s : List (Fin 1)),
      s ∈ G.flatQuot F (hI.flatInf F F') ∧
      ¬ ∃ s' : List (Fin 1), s'.Sublist s ∧ s' ∈ G.flatQuot (hI.flatSup F F') F := by
  let G : LanguageGreedoid (Fin 1) := {
    words := {[], [0]}
    nodup := by
      rintro w (rfl | rfl) <;> simp
    nonempty := ⟨[], Or.inl rfl⟩
    prefix_closed := by
      rintro u v (h | h)
      · exact Or.inl (List.append_eq_nil_iff.mp h).1
      · cases u with
        | nil => exact Or.inl rfl
        | cons a u' =>
          simp only [List.cons_append] at h
          rcases List.cons.inj h with ⟨rfl, hu'⟩
          exact Or.inr (by simp [(List.append_eq_nil_iff.mp hu').1])
    exchange := by
      rintro u v (rfl | rfl) (rfl | rfl) hlt
      · simp at hlt
      · simp at hlt
      · exact ⟨0, by simp, Or.inr rfl⟩
      · simp at hlt
  }
  have hI : G.IsInterval := by
    rw [G.isInterval_def]
    rintro u v (rfl | rfl) (rfl | rfl) hlt
    · simp at hlt
    · exact ⟨[0], List.Sublist.refl [0], by simp, Or.inr rfl⟩
    · simp at hlt
    · simp at hlt
  refine ⟨G, hI, ⊥, ⊤, [], ?_, ?_⟩
  · have hinf : hI.flatInf (⊥ : G.Flat) ⊤ = ⊥ :=
      le_antisymm (flatInf_le_left hI ⊥ ⊤) bot_le
    rw [hinf]
    refine G.mem_flatQuot_iff.mpr ⟨[], G.nil_mem, G.bot_eq_toFlat_nil.symm, G.nil_mem,
      G.bot_eq_toFlat_nil.symm⟩
  · rintro ⟨s', hs'_sub, hs'_quot⟩
    have hs'_nil : s' = [] := List.sublist_nil.mp hs'_sub
    subst hs'_nil
    have hsup : hI.flatSup (⊥ : G.Flat) ⊤ = ⊤ :=
      le_antisymm le_top (le_flatSup_right hI ⊥ ⊤)
    rw [hsup] at hs'_quot
    have hlen := G.flatQuot_length_eq hs'_quot
    have hbasic : G.IsBasic [0] := by
      rw [G.isBasic_iff]
      refine ⟨Or.inr rfl, ?_⟩
      rintro u (rfl | rfl) <;> simp
    have htop_rank : G.flatRank (⊤ : G.Flat) = 1 := by
      rw [G.top_eq_toFlat_of_isBasic hbasic, G.flatRank_toFlat hbasic.mem]
      rfl
    rw [G.flatRank_bot, htop_rank] at hlen
    simp at hlen

/-! ### Optimism, Strong Optimism, and Eventual Continuation -/

/-- In an interval greedoid, if `x` is a continuation of a prefix `u'` of `u` and
`x ∉ κ[u]`, then `x` is already a continuation of `u`. -/
theorem mem_cont_of_prefix_notMem_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {u' u : List α} (hpref : u' <+: u) (hu : u ∈ G.words)
    {x : α} (hu'x : u' ++ [x] ∈ G.words) (hx : x ∉ G.flatKappa (G.toFlat u hu)) :
    x ∈ G.cont u := by
  have hu' : u' ∈ G.words := G.mem_of_prefix hpref hu
  obtain ⟨t, rfl⟩ := hpref
  have hu'_le_u : G.toFlat u' hu' ≤ G.toFlat (u' ++ t) hu := G.toFlat_le_append hu
  have hcov : G.toFlat u' hu' ⋖ G.toFlat (u' ++ [x]) hu'x := by
    rw [G.covBy_iff_le_and_flatRank_eq, G.flatRank_toFlat hu', G.flatRank_toFlat hu'x]
    exact ⟨G.toFlat_le_append hu'x, by simp⟩
  have hnot_le : ¬ G.toFlat (u' ++ [x]) hu'x ≤ G.toFlat (u' ++ t) hu := by
    intro hle
    apply hx
    have hsub := (hI.flat_le_iff_flatKappa_subset).mp hle
    exact hsub (G.toFinset_subset_flatKappa hu'x (by simp))
  have hmeet : G.toFlat u' hu' =
      hI.flatInf (G.toFlat (u' ++ t) hu) (G.toFlat (u' ++ [x]) hu'x) := by
    have h1 : G.toFlat u' hu' ≤
        hI.flatInf (G.toFlat (u' ++ t) hu) (G.toFlat (u' ++ [x]) hu'x) :=
      le_flatInf hI hu'_le_u hcov.le
    have h2 : hI.flatInf (G.toFlat (u' ++ t) hu) (G.toFlat (u' ++ [x]) hu'x) ≤
        G.toFlat (u' ++ [x]) hu'x := flatInf_le_right hI _ _
    rcases hcov.eq_or_eq h1 h2 with heq | heq
    · exact heq.symm
    · exfalso
      apply hnot_le
      rw [← heq]
      exact flatInf_le_left hI _ _
  have hcont := forking_lemma hI hu' hmeet hu'x le_rfl
  rwa [G.flatCont_toFlat hu] at hcont

/-- Strong eventual continuation: in an optimistic interval greedoid, for every feasible word `u`
and every non-loop `y ∉ κ[u]`, there exists a suffix `s` such that `u ++ s ++ [y]` is feasible. -/
theorem exists_suffix_append_singleton_of_notMem_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hO : IsOptimistic G) {u : List α} (hu : u ∈ G.words)
    {y : α} (hy_loop : ¬ G.IsLoop y) (hy : y ∉ G.flatKappa (G.toFlat u hu)) :
    ∃ s : List α, u ++ s ++ [y] ∈ G.words := by
  obtain ⟨t, hut⟩ := G.exists_extend_basic hu
  obtain ⟨i, hi_le, hy_cont⟩ := (isOptimistic_def G).mp hO y hy_loop (u ++ t) hut
  have hy_word : (u ++ t).take i ++ [y] ∈ G.words := G.mem_cont_iff.mp hy_cont
  by_cases hiu : u.length ≤ i
  · refine ⟨t.take (i - u.length), ?_⟩
    have htake : (u ++ t).take i = u ++ t.take (i - u.length) := by
      rw [List.take_append, List.take_of_length_le hiu]
    rwa [htake] at hy_word
  · have htake : (u ++ t).take i = u.take i := List.take_append_of_le_length (by omega)
    rw [htake] at hy_word
    have hyu : y ∈ G.cont u :=
      mem_cont_of_prefix_notMem_flatKappa hI (List.take_prefix i u) hu hy_word hy
    exact ⟨[], by simpa using G.mem_cont_iff.mp hyu⟩

/-- In an optimistic interval greedoid, for every feasible word `u` and every non-loop `y ∉ κ[u]`,
there exists a suffix `s` with `u ++ s` feasible and `y ∈ s`. -/
theorem exists_suffix_mem_of_notMem_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hO : IsOptimistic G) {u : List α} (hu : u ∈ G.words)
    {y : α} (hy_loop : ¬ G.IsLoop y) (hy : y ∉ G.flatKappa (G.toFlat u hu)) :
    ∃ s : List α, u ++ s ∈ G.words ∧ y ∈ s := by
  obtain ⟨s, hs⟩ := exists_suffix_append_singleton_of_notMem_flatKappa hI hO hu hy_loop hy
  exact ⟨s ++ [y], by simpa [List.append_assoc] using hs, by simp⟩

/-- Every optimistic interval greedoid is strongly optimistic. -/
theorem isStronglyOptimistic_of_isInterval_of_isOptimistic [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (hO : IsOptimistic G) : IsStronglyOptimistic G := by
  classical
  rw [isStronglyOptimistic_def]
  intro y hy_loop w hw
  have hex : ∃ i, i ≤ w.length ∧ y ∈ G.cont (w.take i) :=
    (isOptimistic_def G).mp hO y hy_loop w hw
  let i₀ : ℕ := Nat.find hex
  obtain ⟨hi₀_le, hy_i₀⟩ := Nat.find_spec hex
  refine ⟨i₀, hi₀_le, hy_i₀, fun j hj ↦ ⟨fun hyj ↦ ?_, fun ⟨hij, hy_not_k⟩ ↦ ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · by_contra hlt
      exact Nat.find_min hex (by omega) ⟨hj, hyj⟩
    · have hdisj := hI.flatKappa_disjoint_flatCont
        (G.toFlat (w.take j) (G.mem_of_prefix (List.take_prefix j w) hw.mem))
      rw [G.flatCont_toFlat] at hdisj
      exact Finset.disjoint_right.mp hdisj hyj
  · have hpref : w.take i₀ <+: w.take j := List.take_prefix_take_left hij
    exact mem_cont_of_prefix_notMem_flatKappa hI hpref
      (G.mem_of_prefix (List.take_prefix j w) hw.mem) (G.mem_cont_iff.mp hy_i₀) hy_not_k

end Papers.arxiv_2411_15363
