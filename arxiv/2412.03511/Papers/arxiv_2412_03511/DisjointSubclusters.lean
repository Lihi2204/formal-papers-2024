module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.ShatteringClusters

/-!
# Disjoint Subcluster Partition of $S_{\mathrm{reg}}(\mathbf{G})$ for General $r \ge 0$ and $R$

Explicit $\mathbf{G}$-measurable partition of the regular configuration set
$S_{\mathrm{reg}}(\mathbf{G})$ into pairwise disjoint, nonempty subclusters
$(\widetilde{\mathcal{C}}_i(\mathbf{G}))_{i < \widetilde{m}(\mathbf{G})}$ without requiring
$2r \le R$ (covering the Remark 4.1 regime $r < R < 2r$ where cluster balls
$C(\sigma) = S_{\mathrm{reg}} \cap B_N(\sigma, r)$ can overlap without coinciding).

Each configuration $\sigma \in S_{\mathrm{reg}}$ is assigned to the lowest binary-rank point in
$S_{\mathrm{reg}} \cap B_N(\sigma, r)$, ensuring every subcluster
$\widetilde{\mathcal{C}}_i(\mathbf{G})$ is contained in a single cluster ball $C(\sigma_0)$
($\sigma_0 \in S_{\mathrm{reg}}$) and therefore has Hamming diameter at most $2rN$ and lies in
$S_{(1-\varepsilon')\beta}(\mathbf{G})$.

## Main declarations

- `Papers.arxiv_2412_03511.shatteringClusterAtDisjCount`,
  `Papers.arxiv_2412_03511.shatteringClusterAtDisj`:
  canonical $\mathbf{G}$-measurable subcluster count and family partitioning
  $S_{\mathrm{reg}}(\mathbf{G})$ for arbitrary $r \ge 0$ and $R$.
- `Papers.arxiv_2412_03511.shatteringClusterAtDisjCount_measurable`,
  `Papers.arxiv_2412_03511.shatteringClusterAtDisjCount_le_two_pow`,
  `Papers.arxiv_2412_03511.measurableSet_mem_shatteringClusterAtDisj`:
  measurability and uniform upper bound $\widetilde{m}(\mathbf{G}) \le 2^N$.
- `Papers.arxiv_2412_03511.shatteringClusterAtDisj_nonempty`,
  `Papers.arxiv_2412_03511.shatteringClusterAtDisj_disjoint`,
  `Papers.arxiv_2412_03511.biUnion_shatteringClusterAtDisj_eq`,
  `Papers.arxiv_2412_03511.exists_shatteringClusterAtDisj_rep`,
  `Papers.arxiv_2412_03511.shatteringClusterAtDisj_diam_le`,
  `Papers.arxiv_2412_03511.shatteringClusterAtDisj_subset_energySuperLevelSet`:
  nonemptiness, pairwise disjointness, full coverage of $S_{\mathrm{reg}}$, cluster-ball inclusion,
  diameter $\le 2rN$, and super-level inclusion.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 4, Remark 4.1 (`rmk:separation`), lines 472–478 (disjoint subcluster partition
    supporting the general-$r < R$ non-separation decay in `ShatteringSeparation.lean`).

## Formalization Notes

None in this module. (Remark 4.1 assumes $r < R$ without $2r \le R$; `ShatteringSeparationErratum`
shows cluster balls can overlap when $r < R < 2r$, and `shatteringClusterAtDisj` restores a
disjoint measurable partition of $S_{\mathrm{reg}}$ in that regime.)
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open MeasureTheory ProbabilityTheory Real Set

/-! ### Rank-minimal representative assignment and finset factorization -/

private def spinRankSep {N : ℕ} (σ : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if σ i then 2 ^ i.1 else 0

private lemma spinRankSep_injective {N : ℕ} : Function.Injective (spinRankSep (N := N)) := by
  intro σ₁ σ₂ h
  by_contra hne
  have hex : ∃ i : Fin N, σ₁ i ≠ σ₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let K : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ σ₁ i ≠ σ₂ i
  have hK : K.Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m : Fin N := K.max' hK
  have hm_ne : σ₁ m ≠ σ₂ m := (Finset.mem_filter.mp (Finset.max'_mem K hK)).2
  have hagree : ∀ j : Fin N, m < j → σ₁ j = σ₂ j := fun j hj ↦ by
    by_contra hne_j
    exact (Finset.le_max' K j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_j⟩)).not_gt hj
  have hlt_pow (σ : Fin N → Bool) :
      (∑ i : Fin N, if i < m then (if σ i then 2 ^ i.1 else 0) else 0) < 2 ^ m.1 := by
    calc (∑ i : Fin N, if i < m then (if σ i then 2 ^ i.1 else 0) else 0)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < m), 2 ^ i.1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ j ∈ Finset.range m.1, 2 ^ j :=
          Finset.sum_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ hij ↦ Fin.ext hij)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans m.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
            (fun _ _ ↦ rfl)
      _ = 2 ^ m.1 - 1 := by simpa using Nat.geomSum_eq (show 1 < 2 by norm_num) m.1
      _ < 2 ^ m.1 := Nat.sub_lt (pow_pos (by norm_num) _) zero_lt_one
  have hsplit (σ : Fin N → Bool) :
      spinRankSep σ =
        (∑ i : Fin N, if i < m then (if σ i then 2 ^ i.1 else 0) else 0) +
          (if σ m then 2 ^ m.1 else 0) +
          (∑ i : Fin N, if m < i then (if σ i then 2 ^ i.1 else 0) else 0) := by
    rw [spinRankSep]
    calc (∑ i : Fin N, if σ i then 2 ^ i.1 else 0)
        = ∑ i : Fin N, ((if i < m then (if σ i then 2 ^ i.1 else 0) else 0) +
            (if i = m then (if σ i then 2 ^ i.1 else 0) else 0) +
            (if m < i then (if σ i then 2 ^ i.1 else 0) else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rcases lt_trichotomy i m with h1 | rfl | h3
            · simp [h1, ne_of_lt h1, not_lt_of_gt h1]
            · simp
            · simp [h3, ne_of_gt h3, not_lt_of_gt h3]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have hhi : (∑ i : Fin N, if m < i then (if σ₁ i then 2 ^ i.1 else 0) else 0) =
      (∑ i : Fin N, if m < i then (if σ₂ i then 2 ^ i.1 else 0) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hjm : m < j <;> simp [hjm, hagree j]
  set lo₁ := ∑ i : Fin N, if i < m then (if σ₁ i then 2 ^ i.1 else 0) else 0
  set lo₂ := ∑ i : Fin N, if i < m then (if σ₂ i then 2 ^ i.1 else 0) else 0
  set hi := ∑ i : Fin N, if m < i then (if σ₂ i then 2 ^ i.1 else 0) else 0
  set pw : ℕ := 2 ^ m.1
  have hl₁ : lo₁ < pw := hlt_pow σ₁
  have hl₂ : lo₂ < pw := hlt_pow σ₂
  have h1 := hsplit σ₁; have h2 := hsplit σ₂
  rw [h1, h2, hhi] at h
  cases hσ₁m : σ₁ m <;> cases hσ₂m : σ₂ m
  · exact hm_ne (hσ₁m.trans hσ₂m.symm)
  · rw [hσ₁m, hσ₂m] at h; change lo₁ + 0 + hi = lo₂ + pw + hi at h; omega
  · rw [hσ₁m, hσ₂m] at h; change lo₁ + pw + hi = lo₂ + 0 + hi at h; omega
  · exact hm_ne (hσ₁m.trans hσ₂m.symm)

private def regFinsetSep {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ) (G : DisorderSpace N P) :
    Finset (Fin N → Bool) :=
  @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
    (Classical.decPred _) Finset.univ

private def disjRepRank? {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool))
    (σ : Fin N → Bool) : Option ℕ :=
  (((@Finset.filter (Fin N → Bool) (fun τ ↦ normHammingDist σ τ ≤ r)
    (Classical.decPred _) S).image spinRankSep).sort (· ≤ ·))[0]?

private def disjRepsFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) :
    Finset (Fin N → Bool) :=
  @Finset.filter (Fin N → Bool)
    (fun τ₀ ↦ ∃ σ ∈ S, disjRepRank? r S σ = some (spinRankSep τ₀))
    (Classical.decPred _) S

private def disjRankListFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) : List ℕ :=
  ((disjRepsFromFinset r S).image spinRankSep).sort (· ≤ ·)

private def disjCountFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) : ℕ :=
  (disjRepsFromFinset r S).card

private def disjClusterAtFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) (i : ℕ) :
    Set (Fin N → Bool) :=
  match (disjRankListFromFinset r S)[i]? with
  | some k => {σ : Fin N → Bool | σ ∈ S ∧ disjRepRank? r S σ = some k}
  | none => ∅

/-! ### Public definitions and measurability / partition API -/

/-- Number of disjoint subclusters partitioning $S_{\mathrm{reg}}(\mathbf{G})$ obtained by
assigning each $\sigma \in S_{\mathrm{reg}}$ to the lowest-rank point in
$S_{\mathrm{reg}} \cap B_N(\sigma, r)$. -/
def shatteringClusterAtDisjCount {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) : ℕ :=
  let rank : (Fin N → Bool) → ℕ := fun σ ↦ ∑ j : Fin N, if σ j then 2 ^ j.1 else 0
  let S := @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
    (Classical.decPred _) Finset.univ
  let rep : (Fin N → Bool) → Option ℕ := fun σ ↦
    (((@Finset.filter (Fin N → Bool) (fun τ ↦ normHammingDist σ τ ≤ r)
      (Classical.decPred _) S).image rank).sort (· ≤ ·))[0]?
  (@Finset.filter (Fin N → Bool)
    (fun τ₀ ↦ ∃ σ ∈ S, rep σ = some (rank τ₀)) (Classical.decPred _) S).card

lemma shatteringClusterAtDisjCount_def {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) :
    shatteringClusterAtDisjCount γ β ε r R G =
      let rank : (Fin N → Bool) → ℕ := fun σ ↦ ∑ j : Fin N, if σ j then 2 ^ j.1 else 0
      let S := @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
        (Classical.decPred _) Finset.univ
      let rep : (Fin N → Bool) → Option ℕ := fun σ ↦
        (((@Finset.filter (Fin N → Bool) (fun τ ↦ normHammingDist σ τ ≤ r)
          (Classical.decPred _) S).image rank).sort (· ≤ ·))[0]?
      (@Finset.filter (Fin N → Bool)
        (fun τ₀ ↦ ∃ σ ∈ S, rep σ = some (rank τ₀)) (Classical.decPred _) S).card := by rfl

/-- $i$-th disjoint subcluster $\widetilde{\mathcal{C}}_i(\mathbf{G})$ in the canonical
subcluster partition of $S_{\mathrm{reg}}(\mathbf{G})$ for arbitrary $r \ge 0$ and $R$. -/
def shatteringClusterAtDisj {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) (i : ℕ) : Set (Fin N → Bool) :=
  let rank : (Fin N → Bool) → ℕ := fun σ ↦ ∑ j : Fin N, if σ j then 2 ^ j.1 else 0
  let S := @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
    (Classical.decPred _) Finset.univ
  let rep : (Fin N → Bool) → Option ℕ := fun σ ↦
    (((@Finset.filter (Fin N → Bool) (fun τ ↦ normHammingDist σ τ ≤ r)
      (Classical.decPred _) S).image rank).sort (· ≤ ·))[0]?
  let reps := @Finset.filter (Fin N → Bool)
    (fun τ₀ ↦ ∃ σ ∈ S, rep σ = some (rank τ₀)) (Classical.decPred _) S
  match ((reps.image rank).sort (· ≤ ·))[i]? with
  | some k => {σ : Fin N → Bool | σ ∈ S ∧ rep σ = some k}
  | none => ∅

lemma shatteringClusterAtDisj_def {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) (i : ℕ) :
    shatteringClusterAtDisj γ β ε r R G i =
      let rank : (Fin N → Bool) → ℕ := fun σ ↦ ∑ j : Fin N, if σ j then 2 ^ j.1 else 0
      let S := @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
        (Classical.decPred _) Finset.univ
      let rep : (Fin N → Bool) → Option ℕ := fun σ ↦
        (((@Finset.filter (Fin N → Bool) (fun τ ↦ normHammingDist σ τ ≤ r)
          (Classical.decPred _) S).image rank).sort (· ≤ ·))[0]?
      let reps := @Finset.filter (Fin N → Bool)
        (fun τ₀ ↦ ∃ σ ∈ S, rep σ = some (rank τ₀)) (Classical.decPred _) S
      match ((reps.image rank).sort (· ≤ ·))[i]? with
      | some k => {σ : Fin N → Bool | σ ∈ S ∧ rep σ = some k}
      | none => ∅ := by rfl

private lemma shatteringClusterAtDisjCount_eq_fromFinset {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) :
    shatteringClusterAtDisjCount γ β ε r R G =
      disjCountFromFinset r (regFinsetSep γ β ε r R G) := by
  dsimp only [shatteringClusterAtDisjCount, disjCountFromFinset, disjRepsFromFinset,
    disjRepRank?, regFinsetSep, spinRankSep]
  rfl

private lemma shatteringClusterAtDisj_eq_fromFinset {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) (i : ℕ) :
    shatteringClusterAtDisj γ β ε r R G i =
      disjClusterAtFromFinset r (regFinsetSep γ β ε r R G) i := by
  dsimp only [shatteringClusterAtDisj, disjClusterAtFromFinset, disjRankListFromFinset,
    disjRepsFromFinset, disjRepRank?, regFinsetSep, spinRankSep]
  rfl

private lemma mem_regFinsetSep_iff {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ regFinsetSep γ β ε r R G ↔ σ ∈ shatteringRegularSet γ β ε r R G := by
  classical
  simp [regFinsetSep]

private lemma measurableSet_regFinsetSep_eq {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (S : Finset (Fin N → Bool)) :
    MeasurableSet {G : DisorderSpace N P | regFinsetSep γ β ε r R G = S} := by
  have heq : {G : DisorderSpace N P | regFinsetSep γ β ε r R G = S} =
      (⋂ σ ∈ S, {G : DisorderSpace N P | σ ∈ shatteringRegularSet γ β ε r R G}) ∩
        (⋂ σ ∈ (Finset.univ \ S),
          ({G : DisorderSpace N P | σ ∈ shatteringRegularSet γ β ε r R G})ᶜ) := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_regFinsetSep_iff, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_compl_iff]
    exact ⟨fun h ↦ ⟨fun σ hσ ↦ (h σ).mpr hσ, fun σ hσ ↦ (h σ).not.mpr hσ⟩,
      fun ⟨h1, h2⟩ σ ↦ ⟨fun hG ↦ by by_contra hS; exact h2 σ hS hG, h1 σ⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun σ _ ↦
      measurableSet_mem_shatteringRegularSet γ β ε r R σ).inter
    (Finset.measurableSet_biInter _ fun σ _ ↦
      (measurableSet_mem_shatteringRegularSet γ β ε r R σ).compl)

private lemma measurableSet_of_factors_regFinsetSep {N P : ℕ} {α : Type*}
    (γ : ℕ → ℝ) (β ε r R : ℝ) (f : Finset (Fin N → Bool) → α) (s : Set α) :
    MeasurableSet {G : DisorderSpace N P | f (regFinsetSep γ β ε r R G) ∈ s} := by
  classical
  have heq : {G : DisorderSpace N P | f (regFinsetSep γ β ε r R G) ∈ s} =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin N → Bool) ↦ f S ∈ s),
        {G : DisorderSpace N P | regFinsetSep γ β ε r R G = S} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    exact ⟨fun h ↦ ⟨regFinsetSep γ β ε r R G, h, rfl⟩, fun ⟨S, hS, heq⟩ ↦ heq ▸ hS⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun S _ ↦ measurableSet_regFinsetSep_eq γ β ε r R S

private lemma length_disjRankListFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) :
    (disjRankListFromFinset r S).length = disjCountFromFinset r S := by
  rw [disjRankListFromFinset, disjCountFromFinset, Finset.length_sort,
    Finset.card_image_of_injective _ spinRankSep_injective]

private lemma nodup_disjRankListFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) :
    (disjRankListFromFinset r S).Nodup := by
  rw [disjRankListFromFinset]; exact Finset.sort_nodup _ _

private lemma mem_disjRankListFromFinset_iff {N : ℕ} {r : ℝ} {S : Finset (Fin N → Bool)}
    {k : ℕ} :
    k ∈ disjRankListFromFinset r S ↔ ∃ τ₀ ∈ disjRepsFromFinset r S, spinRankSep τ₀ = k := by
  rw [disjRankListFromFinset, Finset.mem_sort, Finset.mem_image]

private lemma mem_disjRepsFromFinset_iff {N : ℕ} {r : ℝ} {S : Finset (Fin N → Bool)}
    {τ₀ : Fin N → Bool} :
    τ₀ ∈ disjRepsFromFinset r S ↔
      τ₀ ∈ S ∧ ∃ σ ∈ S, disjRepRank? r S σ = some (spinRankSep τ₀) := by
  classical
  simp [disjRepsFromFinset]

private lemma mem_ball_of_disjRepRank?_eq {N : ℕ} {r : ℝ} {S : Finset (Fin N → Bool)}
    {σ τ₀ : Fin N → Bool} (h : disjRepRank? r S σ = some (spinRankSep τ₀)) :
    τ₀ ∈ S ∧ normHammingDist σ τ₀ ≤ r := by
  classical
  have hk_mem := List.mem_of_getElem? h
  rw [Finset.mem_sort, Finset.mem_image] at hk_mem
  obtain ⟨τ, hτ_mem, hτ_rank⟩ := hk_mem
  have hτ_eq : τ = τ₀ := spinRankSep_injective hτ_rank
  rw [Finset.mem_filter] at hτ_mem
  exact hτ_eq ▸ hτ_mem

theorem shatteringClusterAtDisjCount_measurable {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ) :
    Measurable (shatteringClusterAtDisjCount (N := N) (P := P) γ β ε r R) := fun s _ ↦ by
  change MeasurableSet {G : DisorderSpace N P | shatteringClusterAtDisjCount γ β ε r R G ∈ s}
  simp_rw [shatteringClusterAtDisjCount_eq_fromFinset]
  exact measurableSet_of_factors_regFinsetSep γ β ε r R (disjCountFromFinset r) s

theorem shatteringClusterAtDisjCount_le_two_pow {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) :
    shatteringClusterAtDisjCount γ β ε r R G ≤ 2 ^ N := by
  rw [shatteringClusterAtDisjCount_eq_fromFinset, disjCountFromFinset]
  calc (disjRepsFromFinset r (regFinsetSep γ β ε r R G)).card
      ≤ (Finset.univ : Finset (Fin N → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ N := by simp

theorem measurableSet_mem_shatteringClusterAtDisj {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (i : ℕ) (σ : Fin N → Bool) :
    MeasurableSet {G : DisorderSpace N P | σ ∈ shatteringClusterAtDisj γ β ε r R G i} := by
  simp_rw [shatteringClusterAtDisj_eq_fromFinset]
  exact measurableSet_of_factors_regFinsetSep γ β ε r R
    (fun S ↦ disjClusterAtFromFinset r S i) {A : Set (Fin N → Bool) | σ ∈ A}

private lemma exists_rep_of_disjClusterAt {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    {G : DisorderSpace N P} {i : ℕ} (hi : i < shatteringClusterAtDisjCount γ β ε r R G) :
    ∃ τ₀ ∈ shatteringRegularSet γ β ε r R G,
      τ₀ ∈ disjRepsFromFinset r (regFinsetSep γ β ε r R G) ∧
      (disjRankListFromFinset r (regFinsetSep γ β ε r R G))[i]? = some (spinRankSep τ₀) ∧
      shatteringClusterAtDisj γ β ε r R G i =
        {σ : Fin N → Bool |
          σ ∈ regFinsetSep γ β ε r R G ∧
          disjRepRank? r (regFinsetSep γ β ε r R G) σ = some (spinRankSep τ₀)} := by
  have hlen : i < (disjRankListFromFinset r (regFinsetSep γ β ε r R G)).length := by
    simpa [shatteringClusterAtDisjCount_eq_fromFinset, length_disjRankListFromFinset] using hi
  let k := (disjRankListFromFinset r (regFinsetSep γ β ε r R G))[i]
  have hget : (disjRankListFromFinset r (regFinsetSep γ β ε r R G))[i]? = some k :=
    List.getElem?_eq_getElem hlen
  obtain ⟨τ₀, hτ₀_reps, hτ₀_rank⟩ :=
    mem_disjRankListFromFinset_iff.mp (List.getElem_mem hlen)
  have hτ₀_reg : τ₀ ∈ shatteringRegularSet γ β ε r R G := by
    rw [← mem_regFinsetSep_iff]; exact (mem_disjRepsFromFinset_iff.mp hτ₀_reps).1
  refine ⟨τ₀, hτ₀_reg, hτ₀_reps, hτ₀_rank.symm ▸ hget, ?_⟩
  rw [shatteringClusterAtDisj_eq_fromFinset]
  dsimp only [disjClusterAtFromFinset]
  rw [hget, hτ₀_rank]

theorem shatteringClusterAtDisj_nonempty {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    (G : DisorderSpace N P) {i : ℕ} (hi : i < shatteringClusterAtDisjCount γ β ε r R G) :
    (shatteringClusterAtDisj γ β ε r R G i).Nonempty := by
  obtain ⟨τ₀, -, hτ₀_reps, -, heq⟩ := exists_rep_of_disjClusterAt hi
  obtain ⟨σ, hσ_S, hσ_rep⟩ := (mem_disjRepsFromFinset_iff.mp hτ₀_reps).2
  rw [heq]
  exact ⟨σ, hσ_S, hσ_rep⟩

theorem shatteringClusterAtDisj_disjoint {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) {i j : ℕ}
    (hi : i < shatteringClusterAtDisjCount γ β ε r R G)
    (hj : j < shatteringClusterAtDisjCount γ β ε r R G) (hij : i ≠ j) :
    Disjoint (shatteringClusterAtDisj γ β ε r R G i)
      (shatteringClusterAtDisj γ β ε r R G j) := by
  obtain ⟨τ₁, -, -, hget₁, heq₁⟩ := exists_rep_of_disjClusterAt hi
  obtain ⟨τ₂, -, -, hget₂, heq₂⟩ := exists_rep_of_disjClusterAt hj
  have hlen₁ : i < (disjRankListFromFinset r (regFinsetSep γ β ε r R G)).length := by
    simpa [shatteringClusterAtDisjCount_eq_fromFinset, length_disjRankListFromFinset] using hi
  have hlen₂ : j < (disjRankListFromFinset r (regFinsetSep γ β ε r R G)).length := by
    simpa [shatteringClusterAtDisjCount_eq_fromFinset, length_disjRankListFromFinset] using hj
  have hne : spinRankSep τ₁ ≠ spinRankSep τ₂ := by
    intro heq
    have h1 := Option.some.inj ((List.getElem?_eq_getElem hlen₁).symm.trans hget₁)
    have h2 := Option.some.inj ((List.getElem?_eq_getElem hlen₂).symm.trans hget₂)
    have hinj := List.nodup_iff_injective_getElem.mp
      (nodup_disjRankListFromFinset r (regFinsetSep γ β ε r R G))
    exact hij (congrArg Fin.val (@hinj ⟨i, hlen₁⟩ ⟨j, hlen₂⟩ (by dsimp; rw [h1, h2, heq])))
  rw [heq₁, heq₂, Set.disjoint_left]
  rintro σ ⟨_, h1⟩ ⟨_, h2⟩
  exact hne (Option.some.inj (h1.symm.trans h2))

theorem exists_shatteringClusterAtDisj_rep {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    (G : DisorderSpace N P) {i : ℕ} (hi : i < shatteringClusterAtDisjCount γ β ε r R G) :
    ∃ σ₀ ∈ shatteringRegularSet γ β ε r R G,
      shatteringClusterAtDisj γ β ε r R G i ⊆ shatteringCluster γ β ε r R G σ₀ := by
  obtain ⟨τ₀, hτ₀_reg, -, -, heq⟩ := exists_rep_of_disjClusterAt hi
  refine ⟨τ₀, hτ₀_reg, fun σ hσ ↦ ?_⟩
  rw [heq] at hσ
  rw [mem_shatteringCluster_iff]
  refine ⟨mem_regFinsetSep_iff.mp hσ.1, ?_⟩
  rw [normHammingDist_comm]
  exact (mem_ball_of_disjRepRank?_eq hσ.2).2

theorem shatteringClusterAtDisj_subset_shatteringRegularSet {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) (i : ℕ) :
    shatteringClusterAtDisj γ β ε r R G i ⊆ shatteringRegularSet γ β ε r R G := by
  by_cases hi : i < shatteringClusterAtDisjCount γ β ε r R G
  · obtain ⟨σ₀, -, hsub⟩ := exists_shatteringClusterAtDisj_rep G hi
    exact hsub.trans (shatteringCluster_subset_shatteringRegularSet γ β ε r R G σ₀)
  · have hnone : (disjRankListFromFinset r (regFinsetSep γ β ε r R G))[i]? = none := by
      rw [List.getElem?_eq_none_iff, length_disjRankListFromFinset]
      rw [shatteringClusterAtDisjCount_eq_fromFinset] at hi
      exact le_of_not_gt hi
    rw [shatteringClusterAtDisj_eq_fromFinset]; dsimp only [disjClusterAtFromFinset]; rw [hnone]
    exact Set.empty_subset _

theorem biUnion_shatteringClusterAtDisj_eq {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ} (hr0 : 0 ≤ r)
    (G : DisorderSpace N P) :
    (⋃ i < shatteringClusterAtDisjCount γ β ε r R G, shatteringClusterAtDisj γ β ε r R G i) =
      shatteringRegularSet γ β ε r R G := by
  classical
  ext σ
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, -, hσ⟩
    exact shatteringClusterAtDisj_subset_shatteringRegularSet γ β ε r R G i hσ
  · intro hσ
    let S := regFinsetSep γ β ε r R G
    have hσ_S : σ ∈ S := mem_regFinsetSep_iff.mpr hσ
    let ball := @Finset.filter (Fin N → Bool) (fun τ ↦ normHammingDist σ τ ≤ r)
      (Classical.decPred _) S
    have hball_ne : ball.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨hσ_S, by simpa using hr0⟩⟩
    have hlen_pos : 0 < ((ball.image spinRankSep).sort (· ≤ ·)).length := by
      rw [Finset.length_sort]
      exact Finset.card_pos.mpr (hball_ne.image spinRankSep)
    let k : ℕ := ((ball.image spinRankSep).sort (· ≤ ·))[0]
    have hk_eq : disjRepRank? r S σ = some k := List.getElem?_eq_getElem hlen_pos
    have hk_mem : k ∈ ball.image spinRankSep := by
      rw [← Finset.mem_sort (· ≤ ·)]
      exact List.getElem_mem hlen_pos
    obtain ⟨τ₀, hτ₀_ball, hτ₀_rank⟩ := Finset.mem_image.mp hk_mem
    have hτ₀_S : τ₀ ∈ S := (Finset.mem_filter.mp hτ₀_ball).1
    have hτ₀_reps : τ₀ ∈ disjRepsFromFinset r S :=
      mem_disjRepsFromFinset_iff.mpr ⟨hτ₀_S, σ, hσ_S, hτ₀_rank ▸ hk_eq⟩
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp
      (mem_disjRankListFromFinset_iff.mpr ⟨τ₀, hτ₀_reps, hτ₀_rank⟩)
    have hi_cnt : i < shatteringClusterAtDisjCount γ β ε r R G := by
      simpa [shatteringClusterAtDisjCount_eq_fromFinset, length_disjRankListFromFinset] using hi_len
    obtain ⟨τ₁, -, -, hget, heq⟩ := exists_rep_of_disjClusterAt hi_cnt
    have hτ₁_rank : spinRankSep τ₁ = k :=
      (Option.some.inj ((List.getElem?_eq_getElem hi_len).symm.trans hget)).symm.trans hi_eq
    exact ⟨i, hi_cnt, by rw [heq]; exact ⟨hσ_S, hτ₁_rank ▸ hk_eq⟩⟩

theorem shatteringClusterAtDisj_diam_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} {β ε r R : ℝ}
    (G : DisorderSpace N P) {i : ℕ} (hi : i < shatteringClusterAtDisjCount γ β ε r R G)
    {σ₁ σ₂ : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringClusterAtDisj γ β ε r R G i)
    (h₂ : σ₂ ∈ shatteringClusterAtDisj γ β ε r R G i) :
    (hammingDist σ₁ σ₂ : ℝ) ≤ 2 * r * (N : ℝ) := by
  obtain ⟨σ₀, -, hsub⟩ := exists_shatteringClusterAtDisj_rep G hi
  have hd₁ : normHammingDist σ₁ σ₀ ≤ r := by
    rw [normHammingDist_comm]
    exact (mem_shatteringCluster_iff.mp (hsub h₁)).2
  have hd₂ : normHammingDist σ₀ σ₂ ≤ r := (mem_shatteringCluster_iff.mp (hsub h₂)).2
  have htri : normHammingDist σ₁ σ₂ ≤ 2 * r :=
    (normHammingDist_triangle σ₁ σ₀ σ₂).trans (by linarith)
  rw [hammingDist_eq_mul_normHammingDist hN, mul_comm (2 * r)]
  exact mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg N)

theorem shatteringClusterAtDisj_subset_energySuperLevelSet {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε ε' : ℝ} (hε : ε / 2 ≤ ε')
    (r R : ℝ) (G : DisorderSpace N P) (i : ℕ) :
    shatteringClusterAtDisj γ β ε r R G i ⊆ energySuperLevelSet γ ((1 - ε') * β) G :=
  (shatteringClusterAtDisj_subset_shatteringRegularSet γ β ε r R G i).trans
    (shatteringRegularSet_subset_energySuperLevelSet hN hξ hβ hε r R G)

end Papers.arxiv_2412_03511
