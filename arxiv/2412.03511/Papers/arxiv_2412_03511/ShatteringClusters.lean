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

public import Papers.arxiv_2412_03511.SoftOGP
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics

/-!
# Regular Configurations, Cluster Decomposition, and Cardinality Bounds

Regular configuration set $S_{\mathrm{reg}}$, cluster balls $C(\sigma)$, clustering and separation
dichotomies, canonical $\mathbf{G}$-measurable partition $(\mathcal{C}_i)_{i < m(\mathbf{G})}$,
and Hamming-ball cardinality bounds (under standard Lean axioms) for Section 4 (`sec:shattering`,
Eq. (4.3)–(4.5)) of Ahmed El Alaoui, *Near-optimal shattering in the Ising pure $p$-spin and
rarity of solutions returned by stable algorithms* (`arXiv:2412.03511`).

## Main declarations

- `Papers.arxiv_2412_03511.shatteringRegularSet`,
  `Papers.arxiv_2412_03511.shatteringCluster`:
  regular configuration set $S_{\mathrm{reg}}$ (Eq. (4.3)) and cluster balls $C(\sigma)$.
- `Papers.arxiv_2412_03511.shatteringRegularSet_dichotomy`,
  `Papers.arxiv_2412_03511.shatteringCluster_eq_or_dist_gt`,
  `Papers.arxiv_2412_03511.shatteringCluster_diam_le`,
  `Papers.arxiv_2412_03511.shatteringCluster_separation_gt`:
  clustering dichotomy, cluster equality dichotomy, diameter bound, and pairwise separation.
- `Papers.arxiv_2412_03511.shatteringClusterCount`,
  `Papers.arxiv_2412_03511.shatteringClusterAt`,
  `Papers.arxiv_2412_03511.biUnion_shatteringClusterAt_eq`,
  `Papers.arxiv_2412_03511.shatteringClusterAt_disjoint`,
  `Papers.arxiv_2412_03511.shatteringClusterAt_diam_le`,
  `Papers.arxiv_2412_03511.shatteringClusterAt_setHammingDist_ge`:
  canonical $\mathbf{G}$-measurable partition $(\mathcal{C}_i)_{i < m(\mathbf{G})}$ of
  $S_{\mathrm{reg}}$ into nonempty disjoint clusters contained in $S_{(1-\varepsilon)\beta}$.
- `Papers.arxiv_2412_03511.card_normHammingBall_le`:
  binary-entropy volume bound on closed Hamming balls $B_N(\sigma_0, r)$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 1, line 194 & Section 4 (`sec:shattering`), Eq. (4.3)–(4.5), lines 418–450:
    `shatteringRegularSet`, `shatteringCluster`, `shatteringRegularSet_dichotomy`,
    `shatteringCluster_eq_or_dist_gt`, `shatteringCluster_diam_le`,
    `shatteringCluster_separation_gt`, `shatteringClusterCount`, `shatteringClusterAt`,
    `shatteringClusterAt_subset_energySuperLevelSet`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Regular configurations, cluster balls, and clustering dichotomies (Eq. (4.3)–(4.5)) -/

/-- Set of regular configurations $S_{\mathrm{reg}}$ (Eq. (4.3)): points $\sigma \in
\{-1, +1\}^N$ with near-typical energy $S_{\beta, \varepsilon/2}(\mathbf{G})$ having no point
$\sigma' \in S_{(1 - \varepsilon/2)\beta}(\mathbf{G})$ at normalized Hamming distance
$d_N(\sigma, \sigma') \in [r, R]$. -/
def shatteringRegularSet {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ) (G : DisorderSpace N P) :
    Set (Fin N → Bool) :=
  {σ : Fin N → Bool |
    σ ∈ energyNearLevelSet γ β (ε / 2) G ∧
      ¬ ∃ σ' ∈ energySuperLevelSet γ ((1 - ε / 2) * β) G,
        r ≤ normHammingDist σ σ' ∧ normHammingDist σ σ' ≤ R}

lemma shatteringRegularSet_def {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ) (G : DisorderSpace N P) :
    shatteringRegularSet γ β ε r R G =
      {σ : Fin N → Bool |
        σ ∈ energyNearLevelSet γ β (ε / 2) G ∧
          ¬ ∃ σ' ∈ energySuperLevelSet γ ((1 - ε / 2) * β) G,
            r ≤ normHammingDist σ σ' ∧ normHammingDist σ σ' ≤ R} := by rfl

@[simp, grind =] lemma mem_shatteringRegularSet_iff {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ shatteringRegularSet γ β ε r R G ↔
      σ ∈ energyNearLevelSet γ β (ε / 2) G ∧
        ¬ ∃ σ' ∈ energySuperLevelSet γ ((1 - ε / 2) * β) G,
          r ≤ normHammingDist σ σ' ∧ normHammingDist σ σ' ≤ R := by rfl

theorem shatteringRegularSet_subset_energyNearLevelSet {N P : ℕ} (γ : ℕ → ℝ)
    (β ε r R : ℝ) (G : DisorderSpace N P) :
    shatteringRegularSet γ β ε r R G ⊆ energyNearLevelSet γ β (ε / 2) G := fun _ h ↦
  (mem_shatteringRegularSet_iff.mp h).1

theorem shatteringRegularSet_subset_energySuperLevelSet_half {N P : ℕ} (hN : 1 ≤ N)
    {γ : ℕ → ℝ} (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) (ε r R : ℝ)
    (G : DisorderSpace N P) :
    shatteringRegularSet γ β ε r R G ⊆ energySuperLevelSet γ ((1 - ε / 2) * β) G := by
  intro σ hσ
  rw [mem_energySuperLevelSet_iff]
  have hnear := (mem_shatteringRegularSet_iff.mp hσ).1
  rw [mem_energyNearLevelSet_iff] at hnear
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : 0 < (N : ℝ) * pSpinCovSeries γ 1 * β := mul_pos (mul_pos hNpos hξ) hβ
  have h1 : 1 - ε / 2 ≤ hamiltonian γ G σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) := by
    linarith [(abs_le.mp hnear).1]
  linarith [(le_div_iff₀ hden).mp h1]

theorem shatteringRegularSet_subset_energySuperLevelSet {N P : ℕ} (hN : 1 ≤ N)
    {γ : ℕ → ℝ} (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β)
    {ε ε' : ℝ} (hε : ε / 2 ≤ ε') (r R : ℝ) (G : DisorderSpace N P) :
    shatteringRegularSet γ β ε r R G ⊆ energySuperLevelSet γ ((1 - ε') * β) G :=
  (shatteringRegularSet_subset_energySuperLevelSet_half hN hξ hβ ε r R G).trans
    (energySuperLevelSet_anti hξ.le (mul_le_mul_of_nonneg_right (by linarith) hβ.le) G)

lemma measurableSet_mem_energyNearLevelSet {N P : ℕ} (γ : ℕ → ℝ) (β ε : ℝ)
    (σ : Fin N → Bool) :
    MeasurableSet {G : DisorderSpace N P | σ ∈ energyNearLevelSet γ β ε G} := by
  simp_rw [mem_energyNearLevelSet_iff, hamiltonian_eq_inner_spinFeature]
  exact measurableSet_le (Continuous.measurable ((((innerSL ℝ
    (spinFeature (P := P) γ σ)).continuous.div_const
    ((N : ℝ) * pSpinCovSeries γ 1 * β)).sub continuous_const)).abs) measurable_const

lemma measurableSet_exists_energySuperLevelSet {N P : ℕ} (γ : ℕ → ℝ) (β' : ℝ)
    (pred : (Fin N → Bool) → Prop) :
    MeasurableSet
      {G : DisorderSpace N P | ∃ σ' ∈ energySuperLevelSet γ β' G, pred σ'} := by
  classical
  have heq : {G : DisorderSpace N P | ∃ σ' ∈ energySuperLevelSet γ β' G, pred σ'} =
      ⋃ σ' ∈ Finset.univ.filter pred,
        {G : DisorderSpace N P | β' * pSpinCovSeries γ 1 * (N : ℝ) ≤ hamiltonian γ G σ'} := by
    ext G
    simp only [Set.mem_ofPred_eq, mem_energySuperLevelSet_iff, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨σ', h1, h2⟩ ↦ ⟨σ', h2, h1⟩, fun ⟨σ', h1, h2⟩ ↦ ⟨σ', h2, h1⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun σ' _ ↦ ?_
  simp_rw [hamiltonian_eq_inner_spinFeature]
  exact measurableSet_le measurable_const
    (innerSL ℝ (spinFeature (P := P) γ σ')).continuous.measurable

lemma measurableSet_mem_shatteringRegularSet {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (σ : Fin N → Bool) :
    MeasurableSet {G : DisorderSpace N P | σ ∈ shatteringRegularSet γ β ε r R G} := by
  have heq : {G : DisorderSpace N P | σ ∈ shatteringRegularSet γ β ε r R G} =
      {G : DisorderSpace N P | σ ∈ energyNearLevelSet γ β (ε / 2) G} ∩
        ({G : DisorderSpace N P | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε / 2) * β) G,
          r ≤ normHammingDist σ σ' ∧ normHammingDist σ σ' ≤ R})ᶜ := by ext G; rfl
  rw [heq]
  exact (measurableSet_mem_energyNearLevelSet γ β (ε / 2) σ).inter
    (measurableSet_exists_energySuperLevelSet γ ((1 - ε / 2) * β)
      (fun σ' ↦ r ≤ normHammingDist σ σ' ∧ normHammingDist σ σ' ≤ R)).compl

/-- Cluster ball $C(\sigma) = S_{\mathrm{reg}} \cap B_N(\sigma, r)$ centered at $\sigma$. -/
def shatteringCluster {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ) (G : DisorderSpace N P)
    (σ : Fin N → Bool) : Set (Fin N → Bool) :=
  shatteringRegularSet γ β ε r R G ∩ normHammingBall σ r

lemma shatteringCluster_def {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ) (G : DisorderSpace N P)
    (σ : Fin N → Bool) :
    shatteringCluster γ β ε r R G σ =
      shatteringRegularSet γ β ε r R G ∩ normHammingBall σ r := by rfl

@[simp, grind =] lemma mem_shatteringCluster_iff {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    {G : DisorderSpace N P} {σ σ' : Fin N → Bool} :
    σ' ∈ shatteringCluster γ β ε r R G σ ↔
      σ' ∈ shatteringRegularSet γ β ε r R G ∧ normHammingDist σ σ' ≤ r := by
  simp [shatteringCluster_def, mem_normHammingBall_iff]

theorem mem_shatteringCluster_self {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ} {hr : 0 ≤ r}
    {G : DisorderSpace N P} {σ : Fin N → Bool}
    (hσ : σ ∈ shatteringRegularSet γ β ε r R G) :
    σ ∈ shatteringCluster γ β ε r R G σ :=
  mem_shatteringCluster_iff.mpr ⟨hσ, by simpa using hr⟩

theorem shatteringCluster_subset_shatteringRegularSet {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) (σ : Fin N → Bool) :
    shatteringCluster γ β ε r R G σ ⊆ shatteringRegularSet γ β ε r R G := fun _ h ↦
  (mem_shatteringCluster_iff.mp h).1

/-- Clustering dichotomy (line 424): any two regular points satisfy either
$d_N(\sigma_1, \sigma_2) < r$ or $R < d_N(\sigma_1, \sigma_2)$. -/
theorem shatteringRegularSet_dichotomy {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ}
    {G : DisorderSpace N P} {σ₁ σ₂ : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringRegularSet γ β ε r R G)
    (h₂ : σ₂ ∈ shatteringRegularSet γ β ε r R G) :
    normHammingDist σ₁ σ₂ < r ∨ R < normHammingDist σ₁ σ₂ := by
  have h₂_sup := shatteringRegularSet_subset_energySuperLevelSet_half hN hξ hβ ε r R G h₂
  by_contra hcon; push Not at hcon
  exact (mem_shatteringRegularSet_iff.mp h₁).2 ⟨σ₂, h₂_sup, hcon⟩

/-- Cluster equality dichotomy (line 432): for $\sigma_1, \sigma_2 \in S_{\mathrm{reg}}$,
either $C(\sigma_1) = C(\sigma_2)$ or $R - r < d_N(\sigma_1, \sigma_2)$. -/
theorem shatteringCluster_eq_or_dist_gt {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ}
    {G : DisorderSpace N P} {σ₁ σ₂ : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringRegularSet γ β ε r R G)
    (h₂ : σ₂ ∈ shatteringRegularSet γ β ε r R G) :
    shatteringCluster γ β ε r R G σ₁ = shatteringCluster γ β ε r R G σ₂ ∨
      R - r < normHammingDist σ₁ σ₂ := by
  by_cases hdist : normHammingDist σ₁ σ₂ ≤ R - r
  · left
    have hsub {a b : Fin N → Bool}
        (hb : b ∈ shatteringRegularSet γ β ε r R G) (hab : normHammingDist a b ≤ R - r) :
        shatteringCluster γ β ε r R G a ⊆ shatteringCluster γ β ε r R G b := by
      intro σ hσ; rw [mem_shatteringCluster_iff] at hσ ⊢
      have htri : normHammingDist b σ ≤ R := by
        calc normHammingDist b σ ≤ normHammingDist b a + normHammingDist a σ :=
              normHammingDist_triangle b a σ
          _ ≤ (R - r) + r := by rw [normHammingDist_comm b a]; exact add_le_add hab hσ.2
          _ = R := by ring
      rcases shatteringRegularSet_dichotomy hN hξ hβ hb hσ.1 with hlt | hgt
      · exact ⟨hσ.1, hlt.le⟩
      · exfalso; linarith
    exact Set.Subset.antisymm (hsub h₂ hdist) (hsub h₁ (by rwa [normHammingDist_comm]))
  · right; exact lt_of_not_ge hdist

theorem mem_shatteringCluster_iff_cluster_eq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ} (hr0 : 0 ≤ r)
    (hrR : 2 * r ≤ R) {G : DisorderSpace N P} {σ₁ σ₂ : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringRegularSet γ β ε r R G)
    (h₂ : σ₂ ∈ shatteringRegularSet γ β ε r R G) :
    σ₂ ∈ shatteringCluster γ β ε r R G σ₁ ↔
      shatteringCluster γ β ε r R G σ₁ = shatteringCluster γ β ε r R G σ₂ := by
  constructor
  · intro hmem
    have hle : normHammingDist σ₁ σ₂ ≤ R - r :=
      (mem_shatteringCluster_iff.mp hmem).2.trans (by linarith)
    exact (shatteringCluster_eq_or_dist_gt hN hξ hβ h₁ h₂).resolve_right (by linarith)
  · intro heq; rw [heq]; exact mem_shatteringCluster_self (hr := hr0) h₂

/-- When $2r \le R$, every cluster $C(\sigma_0)$ with $\sigma_0 \in S_{\mathrm{reg}}$ has
$d_N$-diameter at most $r$. -/
theorem shatteringCluster_diam_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ} (hrR : 2 * r ≤ R)
    {G : DisorderSpace N P} {σ₀ σ₁ σ₂ : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringCluster γ β ε r R G σ₀)
    (h₂ : σ₂ ∈ shatteringCluster γ β ε r R G σ₀) :
    normHammingDist σ₁ σ₂ ≤ r := by
  rw [mem_shatteringCluster_iff] at h₁ h₂
  have hle : normHammingDist σ₁ σ₂ ≤ R := by
    calc normHammingDist σ₁ σ₂ ≤ normHammingDist σ₁ σ₀ + normHammingDist σ₀ σ₂ :=
          normHammingDist_triangle σ₁ σ₀ σ₂
      _ ≤ r + r := by rw [normHammingDist_comm σ₁ σ₀]; exact add_le_add h₁.2 h₂.2
      _ ≤ R := by linarith
  exact (shatteringRegularSet_dichotomy hN hξ hβ h₁.1 h₂.1).resolve_right (by linarith) |>.le

/-- When $3r \le R$ ($r \ge 0$), distinct clusters $C(\sigma_1) \neq C(\sigma_2)$ with
$\sigma_1, \sigma_2 \in S_{\mathrm{reg}}$ are separated by $d_N(\sigma, \sigma') > R$. -/
theorem shatteringCluster_separation_gt {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ} (hr0 : 0 ≤ r)
    (hrR : 3 * r ≤ R) {G : DisorderSpace N P} {σ₁ σ₂ σ σ' : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringRegularSet γ β ε r R G)
    (h₂ : σ₂ ∈ shatteringRegularSet γ β ε r R G)
    (hne : shatteringCluster γ β ε r R G σ₁ ≠ shatteringCluster γ β ε r R G σ₂)
    (hσ : σ ∈ shatteringCluster γ β ε r R G σ₁)
    (hσ' : σ' ∈ shatteringCluster γ β ε r R G σ₂) :
    R < normHammingDist σ σ' := by
  rw [mem_shatteringCluster_iff] at hσ hσ'
  have hR_sub : R - r < normHammingDist σ₁ σ₂ :=
    (shatteringCluster_eq_or_dist_gt hN hξ hβ h₁ h₂).resolve_left hne
  have h12 : R < normHammingDist σ₁ σ₂ :=
    (shatteringRegularSet_dichotomy hN hξ hβ h₁ h₂).resolve_left (by linarith)
  have htri : normHammingDist σ₁ σ₂ ≤ normHammingDist σ σ' + 2 * r := by
    calc normHammingDist σ₁ σ₂
        ≤ normHammingDist σ₁ σ + (normHammingDist σ σ' + normHammingDist σ' σ₂) :=
          (normHammingDist_triangle σ₁ σ σ₂).trans
            (add_le_add le_rfl (normHammingDist_triangle σ σ' σ₂))
      _ ≤ r + (normHammingDist σ σ' + r) := by
          rw [normHammingDist_comm σ' σ₂]
          exact add_le_add hσ.2 (add_le_add le_rfl hσ'.2)
      _ = normHammingDist σ σ' + 2 * r := by ring
  exact (shatteringRegularSet_dichotomy hN hξ hβ hσ.1 hσ'.1).resolve_left (by linarith)

/-! ### Canonical $\mathbf{G}$-measurable partition of $S_{\mathrm{reg}}$ -/

private def spinRank {N : ℕ} (σ : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if σ i then 2 ^ i.1 else 0

private lemma spinRank_injective {N : ℕ} : Function.Injective (spinRank (N := N)) := by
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
      spinRank σ =
        (∑ i : Fin N, if i < m then (if σ i then 2 ^ i.1 else 0) else 0) +
          (if σ m then 2 ^ m.1 else 0) +
          (∑ i : Fin N, if m < i then (if σ i then 2 ^ i.1 else 0) else 0) := by
    rw [spinRank]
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

/-- Number $m(\mathbf{G})$ of distinct clusters partitioning $S_{\mathrm{reg}}(\mathbf{G})$. -/
def shatteringClusterCount {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) : ℕ :=
  let rank : (Fin N → Bool) → ℕ := fun σ ↦ ∑ j : Fin N, if σ j then 2 ^ j.1 else 0
  let S := @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
    (Classical.decPred _) Finset.univ
  (@Finset.filter (Fin N → Bool) (fun σ ↦ ∀ τ ∈ S, normHammingDist σ τ ≤ r → rank σ ≤ rank τ)
    (Classical.decPred _) S).card

lemma shatteringClusterCount_def {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) :
    shatteringClusterCount γ β ε r R G =
      let rank : (Fin N → Bool) → ℕ := fun σ ↦ ∑ j : Fin N, if σ j then 2 ^ j.1 else 0
      let S := @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
        (Classical.decPred _) Finset.univ
      (@Finset.filter (Fin N → Bool) (fun σ ↦ ∀ τ ∈ S, normHammingDist σ τ ≤ r → rank σ ≤ rank τ)
        (Classical.decPred _) S).card := by rfl

/-- $i$-th cluster $\mathcal{C}_i(\mathbf{G})$ (for $i < m(\mathbf{G})$, and $\emptyset$
for $m(\mathbf{G}) \le i$) in the canonical partition of $S_{\mathrm{reg}}(\mathbf{G})$. -/
def shatteringClusterAt {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) (i : ℕ) : Set (Fin N → Bool) :=
  let rank : (Fin N → Bool) → ℕ := fun σ ↦ ∑ j : Fin N, if σ j then 2 ^ j.1 else 0
  let S := @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
    (Classical.decPred _) Finset.univ
  let reps := @Finset.filter (Fin N → Bool)
    (fun σ ↦ ∀ τ ∈ S, normHammingDist σ τ ≤ r → rank σ ≤ rank τ) (Classical.decPred _) S
  match ((reps.image rank).sort (· ≤ ·))[i]? with
  | some k => {σ : Fin N → Bool | ∃ σ₀ ∈ reps, rank σ₀ = k ∧ σ ∈ S ∧ normHammingDist σ₀ σ ≤ r}
  | none => ∅

private def regFinset {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ) (G : DisorderSpace N P) :
    Finset (Fin N → Bool) :=
  @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ shatteringRegularSet γ β ε r R G)
    (Classical.decPred _) Finset.univ

private def clusterRepsFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) :
    Finset (Fin N → Bool) :=
  @Finset.filter (Fin N → Bool)
    (fun σ ↦ ∀ τ ∈ S, normHammingDist σ τ ≤ r → spinRank σ ≤ spinRank τ)
    (Classical.decPred _) S

private def clusterRankListFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) : List ℕ :=
  ((clusterRepsFromFinset r S).image spinRank).sort (· ≤ ·)

private def clusterCountFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) : ℕ :=
  (clusterRepsFromFinset r S).card

private def clusterAtFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) (i : ℕ) :
    Set (Fin N → Bool) :=
  match (clusterRankListFromFinset r S)[i]? with
  | some k =>
      {σ : Fin N → Bool |
        ∃ σ₀ ∈ clusterRepsFromFinset r S, spinRank σ₀ = k ∧ σ ∈ S ∧ normHammingDist σ₀ σ ≤ r}
  | none => ∅

private lemma shatteringClusterCount_eq_fromFinset {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) :
    shatteringClusterCount γ β ε r R G =
      clusterCountFromFinset r (regFinset γ β ε r R G) := by
  dsimp only [shatteringClusterCount, clusterCountFromFinset, clusterRepsFromFinset, regFinset,
    spinRank]
  rfl

private lemma shatteringClusterAt_eq_fromFinset {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) (i : ℕ) :
    shatteringClusterAt γ β ε r R G i =
      clusterAtFromFinset r (regFinset γ β ε r R G) i := by
  dsimp only [shatteringClusterAt, clusterAtFromFinset, clusterRankListFromFinset,
    clusterRepsFromFinset, regFinset, spinRank]
  rfl

private lemma mem_regFinset_iff {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ regFinset γ β ε r R G ↔ σ ∈ shatteringRegularSet γ β ε r R G := by
  classical
  simp [regFinset]

private lemma mem_clusterRepsFromFinset_iff {N : ℕ} {r : ℝ} {S : Finset (Fin N → Bool)}
    {σ : Fin N → Bool} :
    σ ∈ clusterRepsFromFinset r S ↔
      σ ∈ S ∧ ∀ τ ∈ S, normHammingDist σ τ ≤ r → spinRank σ ≤ spinRank τ := by
  classical
  simp [clusterRepsFromFinset]

private lemma measurableSet_regFinset_eq {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (S : Finset (Fin N → Bool)) :
    MeasurableSet {G : DisorderSpace N P | regFinset γ β ε r R G = S} := by
  have heq : {G : DisorderSpace N P | regFinset γ β ε r R G = S} =
      (⋂ σ ∈ S, {G : DisorderSpace N P | σ ∈ shatteringRegularSet γ β ε r R G}) ∩
        (⋂ σ ∈ (Finset.univ \ S),
          ({G : DisorderSpace N P | σ ∈ shatteringRegularSet γ β ε r R G})ᶜ) := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_regFinset_iff, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_compl_iff]
    exact ⟨fun h ↦ ⟨fun σ hσ ↦ (h σ).mpr hσ, fun σ hσ ↦ (h σ).not.mpr hσ⟩,
      fun ⟨h1, h2⟩ σ ↦ ⟨fun hG ↦ by by_contra hS; exact h2 σ hS hG, h1 σ⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun σ _ ↦
      measurableSet_mem_shatteringRegularSet γ β ε r R σ).inter
    (Finset.measurableSet_biInter _ fun σ _ ↦
      (measurableSet_mem_shatteringRegularSet γ β ε r R σ).compl)

private lemma measurableSet_of_factors_regFinset {N P : ℕ} {α : Type*}
    (γ : ℕ → ℝ) (β ε r R : ℝ) (f : Finset (Fin N → Bool) → α) (s : Set α) :
    MeasurableSet {G : DisorderSpace N P | f (regFinset γ β ε r R G) ∈ s} := by
  classical
  have heq : {G : DisorderSpace N P | f (regFinset γ β ε r R G) ∈ s} =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin N → Bool) ↦ f S ∈ s),
        {G : DisorderSpace N P | regFinset γ β ε r R G = S} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    exact ⟨fun h ↦ ⟨regFinset γ β ε r R G, h, rfl⟩, fun ⟨S, hS, heq⟩ ↦ heq ▸ hS⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun S _ ↦ measurableSet_regFinset_eq γ β ε r R S

theorem shatteringClusterCount_measurable {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ) :
    Measurable (shatteringClusterCount (N := N) (P := P) γ β ε r R) := fun s _ ↦ by
  change MeasurableSet {G : DisorderSpace N P | shatteringClusterCount γ β ε r R G ∈ s}
  simp_rw [shatteringClusterCount_eq_fromFinset]
  exact measurableSet_of_factors_regFinset γ β ε r R (clusterCountFromFinset r) s

theorem shatteringClusterCount_le_two_pow {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) :
    shatteringClusterCount γ β ε r R G ≤ 2 ^ N := by
  rw [shatteringClusterCount_eq_fromFinset, clusterCountFromFinset]
  calc (clusterRepsFromFinset r (regFinset γ β ε r R G)).card
      ≤ (Finset.univ : Finset (Fin N → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ N := by simp

theorem measurableSet_mem_shatteringClusterAt {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (i : ℕ) (σ : Fin N → Bool) :
    MeasurableSet {G : DisorderSpace N P | σ ∈ shatteringClusterAt γ β ε r R G i} := by
  simp_rw [shatteringClusterAt_eq_fromFinset]
  exact measurableSet_of_factors_regFinset γ β ε r R (fun S ↦ clusterAtFromFinset r S i)
    {A : Set (Fin N → Bool) | σ ∈ A}

private lemma length_clusterRankListFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) :
    (clusterRankListFromFinset r S).length = clusterCountFromFinset r S := by
  rw [clusterRankListFromFinset, clusterCountFromFinset, Finset.length_sort,
    Finset.card_image_of_injective _ spinRank_injective]

private lemma nodup_clusterRankListFromFinset {N : ℕ} (r : ℝ) (S : Finset (Fin N → Bool)) :
    (clusterRankListFromFinset r S).Nodup := by
  rw [clusterRankListFromFinset]; exact Finset.sort_nodup _ _

private lemma mem_clusterRankListFromFinset_iff {N : ℕ} {r : ℝ} {S : Finset (Fin N → Bool)}
    {k : ℕ} :
    k ∈ clusterRankListFromFinset r S ↔ ∃ σ ∈ clusterRepsFromFinset r S, spinRank σ = k := by
  rw [clusterRankListFromFinset, Finset.mem_sort, Finset.mem_image]

private lemma exists_rep_of_clusterAt {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    {G : DisorderSpace N P} {i : ℕ} (hi : i < shatteringClusterCount γ β ε r R G) :
    ∃ σ₀ ∈ shatteringRegularSet γ β ε r R G,
      σ₀ ∈ clusterRepsFromFinset r (regFinset γ β ε r R G) ∧
      (clusterRankListFromFinset r (regFinset γ β ε r R G))[i]? = some (spinRank σ₀) ∧
      shatteringClusterAt γ β ε r R G i = shatteringCluster γ β ε r R G σ₀ := by
  have hlen : i < (clusterRankListFromFinset r (regFinset γ β ε r R G)).length := by
    simpa [shatteringClusterCount_eq_fromFinset, length_clusterRankListFromFinset] using hi
  let k := (clusterRankListFromFinset r (regFinset γ β ε r R G))[i]
  have hget : (clusterRankListFromFinset r (regFinset γ β ε r R G))[i]? = some k :=
    List.getElem?_eq_getElem hlen
  obtain ⟨σ₀, hσ₀_reps, hσ₀_rank⟩ :=
    mem_clusterRankListFromFinset_iff.mp (List.getElem_mem hlen)
  have hσ₀_reg : σ₀ ∈ shatteringRegularSet γ β ε r R G := by
    rw [← mem_regFinset_iff]; exact (mem_clusterRepsFromFinset_iff.mp hσ₀_reps).1
  refine ⟨σ₀, hσ₀_reg, hσ₀_reps, hσ₀_rank.symm ▸ hget, ?_⟩
  rw [shatteringClusterAt_eq_fromFinset]
  dsimp only [clusterAtFromFinset]
  rw [hget]
  ext σ
  simp only [Set.mem_ofPred_eq, mem_shatteringCluster_iff, mem_regFinset_iff]
  constructor
  · rintro ⟨τ₀, -, hτ₀_rank, hσ_reg, hdist⟩
    exact ⟨hσ_reg, (spinRank_injective (hτ₀_rank.trans hσ₀_rank.symm)) ▸ hdist⟩
  · rintro ⟨hσ_reg, hdist⟩
    exact ⟨σ₀, hσ₀_reps, hσ₀_rank, hσ_reg, hdist⟩

theorem exists_shatteringClusterAt_rep {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    (G : DisorderSpace N P) {i : ℕ} (hi : i < shatteringClusterCount γ β ε r R G) :
    ∃ σ₀ ∈ shatteringRegularSet γ β ε r R G,
      shatteringClusterAt γ β ε r R G i = shatteringCluster γ β ε r R G σ₀ := by
  obtain ⟨σ₀, hσ₀, -, -, heq⟩ := exists_rep_of_clusterAt hi
  exact ⟨σ₀, hσ₀, heq⟩

/-- Every regular configuration achieving the minimum binary spin rank in its $r$-ball appears as
a canonical cluster `shatteringClusterAt ... G i` for some `i < shatteringClusterCount ... G`. -/
theorem exists_shatteringClusterAt_of_rep {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ}
    (G : DisorderSpace N P) {σ₀ : Fin N → Bool}
    (hσ₀ : σ₀ ∈ shatteringRegularSet γ β ε r R G)
    (hmin : ∀ τ ∈ shatteringRegularSet γ β ε r R G, normHammingDist σ₀ τ ≤ r →
      (∑ j : Fin N, if σ₀ j then 2 ^ j.1 else 0) ≤
        ∑ j : Fin N, if τ j then 2 ^ j.1 else 0) :
    ∃ i < shatteringClusterCount γ β ε r R G,
      shatteringClusterAt γ β ε r R G i = shatteringCluster γ β ε r R G σ₀ := by
  have hrep : σ₀ ∈ clusterRepsFromFinset r (regFinset γ β ε r R G) :=
    mem_clusterRepsFromFinset_iff.mpr
      ⟨mem_regFinset_iff.mpr hσ₀, fun τ hτ hdist ↦ hmin τ (mem_regFinset_iff.mp hτ) hdist⟩
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp
    (mem_clusterRankListFromFinset_iff.mpr ⟨σ₀, hrep, rfl⟩)
  have hi_cnt : i < shatteringClusterCount γ β ε r R G := by
    simpa [shatteringClusterCount_eq_fromFinset, length_clusterRankListFromFinset] using hi_len
  obtain ⟨τ₀, -, -, hget, heq⟩ := exists_rep_of_clusterAt hi_cnt
  have hτ₀_eq : τ₀ = σ₀ :=
    spinRank_injective
      ((Option.some.inj ((List.getElem?_eq_getElem hi_len).symm.trans hget)).symm.trans hi_eq)
  exact ⟨i, hi_cnt, heq.trans (congrArg (shatteringCluster γ β ε r R G) hτ₀_eq)⟩

theorem shatteringClusterAt_nonempty {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ} (hr0 : 0 ≤ r)
    (G : DisorderSpace N P) {i : ℕ} (hi : i < shatteringClusterCount γ β ε r R G) :
    (shatteringClusterAt γ β ε r R G i).Nonempty := by
  obtain ⟨σ₀, hσ₀, -, -, heq⟩ := exists_rep_of_clusterAt hi
  rw [heq]; exact ⟨σ₀, mem_shatteringCluster_self (hr := hr0) hσ₀⟩

theorem shatteringClusterAt_subset_shatteringRegularSet {N P : ℕ} (γ : ℕ → ℝ) (β ε r R : ℝ)
    (G : DisorderSpace N P) (i : ℕ) :
    shatteringClusterAt γ β ε r R G i ⊆ shatteringRegularSet γ β ε r R G := by
  by_cases hi : i < shatteringClusterCount γ β ε r R G
  · obtain ⟨σ₀, -, -, -, heq⟩ := exists_rep_of_clusterAt hi
    rw [heq]; exact shatteringCluster_subset_shatteringRegularSet γ β ε r R G σ₀
  · have hnone : (clusterRankListFromFinset r (regFinset γ β ε r R G))[i]? = none := by
      rw [List.getElem?_eq_none_iff, length_clusterRankListFromFinset]
      rw [shatteringClusterCount_eq_fromFinset] at hi
      exact le_of_not_gt hi
    rw [shatteringClusterAt_eq_fromFinset]; dsimp only [clusterAtFromFinset]; rw [hnone]
    exact Set.empty_subset _

theorem shatteringClusterAt_subset_energySuperLevelSet {N P : ℕ} (hN : 1 ≤ N)
    {γ : ℕ → ℝ} (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β)
    {ε ε' : ℝ} (hε : ε / 2 ≤ ε') (r R : ℝ) (G : DisorderSpace N P) (i : ℕ) :
    shatteringClusterAt γ β ε r R G i ⊆ energySuperLevelSet γ ((1 - ε') * β) G :=
  (shatteringClusterAt_subset_shatteringRegularSet γ β ε r R G i).trans
    (shatteringRegularSet_subset_energySuperLevelSet hN hξ hβ hε r R G)

private lemma clusterRep_pair_ne {N P : ℕ} {γ : ℕ → ℝ} {β ε r R : ℝ} (hr0 : 0 ≤ r)
    (G : DisorderSpace N P) {i j : ℕ}
    (hi : i < shatteringClusterCount γ β ε r R G)
    (hj : j < shatteringClusterCount γ β ε r R G) (hij : i ≠ j) :
    ∃ σ₁ ∈ shatteringRegularSet γ β ε r R G, ∃ σ₂ ∈ shatteringRegularSet γ β ε r R G,
      shatteringCluster γ β ε r R G σ₁ ≠ shatteringCluster γ β ε r R G σ₂ ∧
      shatteringClusterAt γ β ε r R G i = shatteringCluster γ β ε r R G σ₁ ∧
      shatteringClusterAt γ β ε r R G j = shatteringCluster γ β ε r R G σ₂ := by
  obtain ⟨σ₁, hσ₁, hrep₁, hget₁, heq₁⟩ := exists_rep_of_clusterAt hi
  obtain ⟨σ₂, hσ₂, hrep₂, hget₂, heq₂⟩ := exists_rep_of_clusterAt hj
  have hlen₁ : i < (clusterRankListFromFinset r (regFinset γ β ε r R G)).length := by
    simpa [shatteringClusterCount_eq_fromFinset, length_clusterRankListFromFinset] using hi
  have hlen₂ : j < (clusterRankListFromFinset r (regFinset γ β ε r R G)).length := by
    simpa [shatteringClusterCount_eq_fromFinset, length_clusterRankListFromFinset] using hj
  have hne_rep : σ₁ ≠ σ₂ := by
    intro heq
    have h1 := Option.some.inj ((List.getElem?_eq_getElem hlen₁).symm.trans hget₁)
    have h2 := Option.some.inj ((List.getElem?_eq_getElem hlen₂).symm.trans hget₂)
    have hinj := List.nodup_iff_injective_getElem.mp
      (nodup_clusterRankListFromFinset r (regFinset γ β ε r R G))
    exact hij (congrArg Fin.val (@hinj ⟨i, hlen₁⟩ ⟨j, hlen₂⟩ (by dsimp; rw [h1, h2, heq])))
  have hcluster_ne : shatteringCluster γ β ε r R G σ₁ ≠ shatteringCluster γ β ε r R G σ₂ := by
    intro hceq
    have hm₁₂ := hceq ▸ mem_shatteringCluster_self (hr := hr0) hσ₂
    have hm₂₁ := hceq.symm ▸ mem_shatteringCluster_self (hr := hr0) hσ₁
    have hmin₁ := (mem_clusterRepsFromFinset_iff.mp hrep₁).2 σ₂
      (mem_regFinset_iff.mpr hσ₂) (mem_shatteringCluster_iff.mp hm₁₂).2
    have hmin₂ := (mem_clusterRepsFromFinset_iff.mp hrep₂).2 σ₁
      (mem_regFinset_iff.mpr hσ₁) (mem_shatteringCluster_iff.mp hm₂₁).2
    exact hne_rep (spinRank_injective (le_antisymm hmin₁ hmin₂))
  exact ⟨σ₁, hσ₁, σ₂, hσ₂, hcluster_ne, heq₁, heq₂⟩

theorem shatteringClusterAt_disjoint {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ} (hr0 : 0 ≤ r)
    (hrR : 2 * r ≤ R) (G : DisorderSpace N P) {i j : ℕ}
    (hi : i < shatteringClusterCount γ β ε r R G)
    (hj : j < shatteringClusterCount γ β ε r R G) (hij : i ≠ j) :
    Disjoint (shatteringClusterAt γ β ε r R G i) (shatteringClusterAt γ β ε r R G j) := by
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hcluster_ne, heq₁, heq₂⟩ := clusterRep_pair_ne hr0 G hi hj hij
  rw [heq₁, heq₂, Set.disjoint_left]
  intro σ h₁ h₂
  have hc₁ := (mem_shatteringCluster_iff_cluster_eq hN hξ hβ hr0 hrR hσ₁
    (mem_shatteringCluster_iff.mp h₁).1).mp h₁
  have hc₂ := (mem_shatteringCluster_iff_cluster_eq hN hξ hβ hr0 hrR hσ₂
    (mem_shatteringCluster_iff.mp h₂).1).mp h₂
  exact hcluster_ne (hc₁.trans hc₂.symm)

theorem biUnion_shatteringClusterAt_eq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ} (hr0 : 0 ≤ r)
    (hrR : 2 * r ≤ R) (G : DisorderSpace N P) :
    (⋃ i < shatteringClusterCount γ β ε r R G, shatteringClusterAt γ β ε r R G i) =
      shatteringRegularSet γ β ε r R G := by
  classical
  ext σ
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, -, hσ⟩; exact shatteringClusterAt_subset_shatteringRegularSet γ β ε r R G i hσ
  · intro hσ
    let K := (regFinset γ β ε r R G).filter fun τ ↦ normHammingDist σ τ ≤ r
    have hK_ne : K.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨mem_regFinset_iff.mpr hσ, by
      simpa using hr0⟩⟩
    obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := K.exists_min_image (fun τ ↦ spinRank τ) hK_ne
    have hσ₀_reg : σ₀ ∈ shatteringRegularSet γ β ε r R G :=
      mem_regFinset_iff.mp (Finset.mem_filter.mp hσ₀_mem).1
    have hC_eq : shatteringCluster γ β ε r R G σ = shatteringCluster γ β ε r R G σ₀ :=
      (mem_shatteringCluster_iff_cluster_eq hN hξ hβ hr0 hrR hσ hσ₀_reg).mp
        (mem_shatteringCluster_iff.mpr ⟨hσ₀_reg, (Finset.mem_filter.mp hσ₀_mem).2⟩)
    have hσ₀_rep : σ₀ ∈ clusterRepsFromFinset r (regFinset γ β ε r R G) := by
      refine mem_clusterRepsFromFinset_iff.mpr ⟨mem_regFinset_iff.mpr hσ₀_reg, fun τ hτ hdist ↦ ?_⟩
      have hτ_in_C : τ ∈ shatteringCluster γ β ε r R G σ := by
        rw [hC_eq]; exact mem_shatteringCluster_iff.mpr ⟨mem_regFinset_iff.mp hτ, hdist⟩
      exact hσ₀_min τ (Finset.mem_filter.mpr ⟨hτ, (mem_shatteringCluster_iff.mp hτ_in_C).2⟩)
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp
      (mem_clusterRankListFromFinset_iff.mpr ⟨σ₀, hσ₀_rep, rfl⟩)
    have hi_cnt : i < shatteringClusterCount γ β ε r R G := by
      simpa [shatteringClusterCount_eq_fromFinset, length_clusterRankListFromFinset] using hi_len
    obtain ⟨τ₀, -, -, hget, heq⟩ := exists_rep_of_clusterAt hi_cnt
    have hτ₀_eq : τ₀ = σ₀ :=
      spinRank_injective
        ((Option.some.inj ((List.getElem?_eq_getElem hi_len).symm.trans hget)).symm.trans hi_eq)
    exact ⟨i, hi_cnt, by rw [heq, hτ₀_eq, ← hC_eq]; exact mem_shatteringCluster_self (hr := hr0) hσ⟩

theorem shatteringClusterAt_diam_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ} (hrR : 2 * r ≤ R)
    (G : DisorderSpace N P) {i : ℕ} (hi : i < shatteringClusterCount γ β ε r R G)
    {σ₁ σ₂ : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringClusterAt γ β ε r R G i)
    (h₂ : σ₂ ∈ shatteringClusterAt γ β ε r R G i) :
    (hammingDist σ₁ σ₂ : ℝ) ≤ r * (N : ℝ) := by
  obtain ⟨σ₀, -, -, -, heq⟩ := exists_rep_of_clusterAt hi
  rw [heq] at h₁ h₂
  rw [hammingDist_eq_mul_normHammingDist hN, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (shatteringCluster_diam_le hN hξ hβ hrR h₁ h₂) (Nat.cast_nonneg N)

theorem shatteringClusterAt_setHammingDist_ge {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ} (hr0 : 0 ≤ r)
    (hrR : 3 * r ≤ R) (G : DisorderSpace N P) {i j : ℕ}
    (hi : i < shatteringClusterCount γ β ε r R G)
    (hj : j < shatteringClusterCount γ β ε r R G) (hij : i ≠ j) :
    R * (N : ℝ) ≤ setHammingDist
      (shatteringClusterAt γ β ε r R G i) (shatteringClusterAt γ β ε r R G j) := by
  rw [le_setHammingDist_iff (shatteringClusterAt_nonempty hr0 G hi)
    (shatteringClusterAt_nonempty hr0 G hj)]
  intro σ hσ σ' hσ'
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hcluster_ne, heq₁, heq₂⟩ := clusterRep_pair_ne hr0 G hi hj hij
  rw [heq₁] at hσ; rw [heq₂] at hσ'
  rw [hammingDist_eq_mul_normHammingDist hN, mul_comm R]
  exact mul_le_mul_of_nonneg_left
    (shatteringCluster_separation_gt hN hξ hβ hr0 hrR hσ₁ hσ₂ hcluster_ne hσ hσ').le
    (Nat.cast_nonneg N)

/-! ### Hamming-ball cardinality bound -/

private lemma card_overlapSlice_local {N : ℕ} (σ₀ : Fin N → Bool) {k : ℕ} :
    (overlapSlice σ₀ k).card = N.choose k := by
  rw [show N.choose k = ((Finset.univ : Finset (Fin N)).powersetCard k).card by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  refine Finset.card_bij
    (fun (σ' : Fin N → Bool) (_ : σ' ∈ overlapSlice σ₀ k) ↦
      Finset.univ.filter fun i : Fin N ↦ σ₀ i ≠ σ' i) ?_ ?_ ?_
  · intro σ' hσ'
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    simpa [hammingDist] using mem_overlapSlice_iff.mp hσ'
  · intro σ₁ _ σ₂ _ hset; funext i
    have hiff : (σ₀ i ≠ σ₁ i) ↔ (σ₀ i ≠ σ₂ i) := by
      simpa [Finset.ext_iff] using Finset.ext_iff.mp hset i
    cases h0 : σ₀ i <;> cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
  · intro s hs
    obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hs
    refine ⟨fun i ↦ if i ∈ s then !(σ₀ i) else σ₀ i, mem_overlapSlice_iff.mpr ?_, ?_⟩
    · rw [hammingDist]
      have hfilt : (Finset.univ.filter fun i : Fin N ↦
          σ₀ i ≠ if i ∈ s then !(σ₀ i) else σ₀ i) = s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with his <;> cases σ₀ i <;> simp [his]
      rw [hfilt, hscard]
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with his <;> cases σ₀ i <;> simp [his]

lemma card_normHammingBall_le {N : ℕ} (hN : 1 ≤ N) (σ₀ : Fin N → Bool) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    ((Finset.univ.filter (fun σ : Fin N → Bool ↦ normHammingDist σ₀ σ ≤ r)).card : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy r) := by
  classical
  let B := Finset.univ.filter fun σ : Fin N → Bool ↦ normHammingDist σ₀ σ ≤ r
  have hsub : B ⊆ (Finset.range (N + 1)).biUnion
      (fun k ↦ if (k : ℝ) / (N : ℝ) ≤ r then overlapSlice σ₀ k else ∅) := by
    intro σ hσ
    have hkr : ((hammingDist σ₀ σ : ℕ) : ℝ) / (N : ℝ) ≤ r := by
      simpa [normHammingDist_def] using (Finset.mem_filter.mp hσ).2
    have hk_le : hammingDist σ₀ σ ≤ N := by
      simpa using hammingDist_le_card_fintype (x := σ₀) (y := σ)
    refine Finset.mem_biUnion.mpr ⟨hammingDist σ₀ σ,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), by simp [hkr, mem_overlapSlice_iff]⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (B.card : ℝ)
      ≤ (((Finset.range (N + 1)).biUnion
          (fun k ↦ if (k : ℝ) / (N : ℝ) ≤ r then overlapSlice σ₀ k else ∅)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          ((if (k : ℝ) / (N : ℝ) ≤ r then overlapSlice σ₀ k else ∅).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (N + 1), Real.exp ((N : ℝ) * Real.binEntropy r) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        split_ifs with hkr
        · rw [card_overlapSlice_local]
          have hbin : Real.binEntropy ((k : ℝ) / (N : ℝ)) ≤ Real.binEntropy r :=
            Real.binEntropy_strictMonoOn.monotoneOn
              ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, by linarith⟩ ⟨hr0, by linarith⟩ hkr
          exact (Real.choose_le_exp_mul_binEntropy hN hk_le).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbin hNpos.le))
        · simp [(Real.exp_pos _).le]
    _ = ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * Real.binEntropy r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Papers.arxiv_2412_03511
