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

public import Papers.arxiv_2412_03511.DisjointSubclusters
public import Papers.arxiv_2412_03511.PurePSpinReplicaDecay

/-!
# Cluster Separation and Remark 4.1 Non-Separated Pair Mass Decay

Formalization (under standard Lean axioms) of Remark 4.1 (`rmk:separation`) of Ahmed El Alaoui,
*Near-optimal shattering in the Ising pure $p$-spin and rarity of solutions returned by stable
algorithms* (`arXiv:2412.03511`).

We establish:
- Deterministic cluster separation bounds (`cluster_separation_lt_three_mul` when $2r \le R$, and
  `subset_shatteringCluster_separation_lt_five_mul` / `cluster_separation_lt_five_mul` for general
  $r, R$, complementing the erratum disproof in `ShatteringSeparationErratum.lean`).
- Deterministic bounds on the total Gibbs mass of non-separated cluster pairs
  (`sum_clusterAt_nonsep_le` under $2r \le R$, and `sum_disjoint_subcluster_nonsep_le` for any
  disjoint subcluster family via the $< 5r$ separation bound).
- Exponential decay for pure $p$-spin models ($p \ge 4$) and annealed-phase vanishing for all even
  finite-degree mixtures in both regimes: `expected_sum_cluster_pair_nonsep_le` and
  `tendsto_expected_sum_cluster_pair_nonsep` under $2r \le R, 3r < 1/2$, and
  `expected_sum_cluster_pair_nonsep_lt_five_mul_le` and
  `tendsto_expected_sum_cluster_pair_nonsep_of_even` on `shatteringClusterAtDisj` under
  $5r < 1/2$ without requiring $2r \le R$.

## Main declarations

- `Papers.arxiv_2412_03511.cluster_separation_lt_three_mul`,
  `Papers.arxiv_2412_03511.subset_shatteringCluster_separation_lt_five_mul`,
  `Papers.arxiv_2412_03511.cluster_separation_lt_five_mul`:
  pairwise cluster distance bounds under $2r \le R$ and general $r, R$.
- `Papers.arxiv_2412_03511.sum_disjoint_subcluster_nonsep_le`,
  `Papers.arxiv_2412_03511.sum_clusterAt_nonsep_le`:
  deterministic bounds on non-separated cluster-pair Gibbs mass.
- `Papers.arxiv_2412_03511.expected_sum_cluster_pair_nonsep_le`,
  `Papers.arxiv_2412_03511.tendsto_expected_sum_cluster_pair_nonsep`:
  Remark 4.1 decay under $2r \le R$ and $3r < 1/2$.
- `Papers.arxiv_2412_03511.expected_sum_cluster_pair_nonsep_lt_five_mul_le`,
  `Papers.arxiv_2412_03511.tendsto_expected_sum_cluster_pair_nonsep_of_even`:
  Remark 4.1 decay on `shatteringClusterAtDisj` under $5r < 1/2$ without $2r \le R$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 4, Remark 4.1 (`rmk:separation`), lines 472–478.

## Formalization Notes

None in this module. (Remark 4.1 prints that $r < R$ alone implies $d_N(\sigma_1, \sigma_2) < 3r$
whenever $d_N(\mathcal{C}_i, \mathcal{C}_j) \le R$. `ShatteringSeparationErratum.lean` disproves
this whenever $r < R < 2r$; here `cluster_separation_lt_three_mul` assumes $2r \le R$ while
`cluster_separation_lt_five_mul` and `expected_sum_cluster_pair_nonsep_lt_five_mul_le` establish
the sharp $< 5r$ bound under $5r < 1/2$ without $2r \le R$.)
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Deterministic cluster non-separation bounds (Remark 4.1) -/

/-- Under $2r \le R$ ($0 \le r$), if two canonical clusters $\mathcal{C}_i, \mathcal{C}_j$
satisfy $d_H(\mathcal{C}_i, \mathcal{C}_j) \le R N$, then every $\sigma_1 \in \mathcal{C}_i$ and
$\sigma_2 \in \mathcal{C}_j$ satisfy $d_N(\sigma_1, \sigma_2) < 3r$. -/
theorem cluster_separation_lt_three_mul {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : 2 * r ≤ R) (G : DisorderSpace N P) {i j : ℕ}
    (hi : i < shatteringClusterCount γ β ε r R G)
    (hj : j < shatteringClusterCount γ β ε r R G)
    (hdist : setHammingDist
      (shatteringClusterAt γ β ε r R G i)
      (shatteringClusterAt γ β ε r R G j) ≤ R * (N : ℝ))
    {σ₁ σ₂ : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringClusterAt γ β ε r R G i)
    (h₂ : σ₂ ∈ shatteringClusterAt γ β ε r R G j) :
    normHammingDist σ₁ σ₂ < 3 * r := by
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, hτ_eq⟩ := exists_mem_eq_setHammingDist
    (shatteringClusterAt_nonempty hr0 G hi) (shatteringClusterAt_nonempty hr0 G hj)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_dist : normHammingDist τ₁ τ₂ ≤ R := by
    rw [normHammingDist_def, div_le_iff₀ hNpos, hτ_eq]
    exact hdist
  have hτ₁_reg : τ₁ ∈ shatteringRegularSet γ β ε r R G :=
    shatteringClusterAt_subset_shatteringRegularSet γ β ε r R G i hτ₁
  have hτ₂_reg : τ₂ ∈ shatteringRegularSet γ β ε r R G :=
    shatteringClusterAt_subset_shatteringRegularSet γ β ε r R G j hτ₂
  have hτ_lt : normHammingDist τ₁ τ₂ < r :=
    (shatteringRegularSet_dichotomy hN hξ hβ hτ₁_reg hτ₂_reg).resolve_right (by linarith)
  have hd₁ : normHammingDist σ₁ τ₁ ≤ r := by
    have hmul := shatteringClusterAt_diam_le hN hξ hβ hrR G hi h₁ hτ₁
    rw [hammingDist_eq_mul_normHammingDist hN, mul_comm r] at hmul
    exact le_of_mul_le_mul_left hmul hNpos
  have hd₂ : normHammingDist τ₂ σ₂ ≤ r := by
    have hmul := shatteringClusterAt_diam_le hN hξ hβ hrR G hj hτ₂ h₂
    rw [hammingDist_eq_mul_normHammingDist hN, mul_comm r] at hmul
    exact le_of_mul_le_mul_left hmul hNpos
  calc normHammingDist σ₁ σ₂
      ≤ normHammingDist σ₁ τ₁ + normHammingDist τ₁ σ₂ := normHammingDist_triangle σ₁ τ₁ σ₂
    _ ≤ normHammingDist σ₁ τ₁ + (normHammingDist τ₁ τ₂ + normHammingDist τ₂ σ₂) :=
        add_le_add le_rfl (normHammingDist_triangle τ₁ τ₂ σ₂)
    _ < r + (r + r) := by linarith
    _ = 3 * r := by ring

/-- Without assuming $2r \le R$, if two subsets
$C_1 \subseteq C(\sigma_0), C_2 \subseteq C(\tau_0)$ of cluster balls satisfy
$d_H(C_1, C_2) \le R N$, then every $\sigma_1 \in C_1$ and $\sigma_2 \in C_2$ satisfy
$d_N(\sigma_1, \sigma_2) < 5r$. -/
theorem subset_shatteringCluster_separation_lt_five_mul {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ}
    (G : DisorderSpace N P) {σ₀ τ₀ : Fin N → Bool}
    {C₁ C₂ : Set (Fin N → Bool)}
    (hC₁ : C₁ ⊆ shatteringCluster γ β ε r R G σ₀)
    (hC₂ : C₂ ⊆ shatteringCluster γ β ε r R G τ₀)
    (hdist : setHammingDist C₁ C₂ ≤ R * (N : ℝ))
    {σ₁ σ₂ : Fin N → Bool} (h₁ : σ₁ ∈ C₁) (h₂ : σ₂ ∈ C₂) :
    normHammingDist σ₁ σ₂ < 5 * r := by
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, hτ_eq⟩ := exists_mem_eq_setHammingDist ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_dist : normHammingDist τ₁ τ₂ ≤ R := by
    rw [normHammingDist_def, div_le_iff₀ hNpos, hτ_eq]
    exact hdist
  have hτ₁_c := mem_shatteringCluster_iff.mp (hC₁ hτ₁)
  have hτ₂_c := mem_shatteringCluster_iff.mp (hC₂ hτ₂)
  have hσ₁_c := mem_shatteringCluster_iff.mp (hC₁ h₁)
  have hσ₂_c := mem_shatteringCluster_iff.mp (hC₂ h₂)
  have hτ_lt : normHammingDist τ₁ τ₂ < r :=
    (shatteringRegularSet_dichotomy hN hξ hβ hτ₁_c.1 hτ₂_c.1).resolve_right (by linarith)
  have hd₁ : normHammingDist σ₁ τ₁ ≤ 2 * r := by
    calc normHammingDist σ₁ τ₁
        ≤ normHammingDist σ₁ σ₀ + normHammingDist σ₀ τ₁ := normHammingDist_triangle σ₁ σ₀ τ₁
      _ = normHammingDist σ₀ σ₁ + normHammingDist σ₀ τ₁ := by rw [normHammingDist_comm]
      _ ≤ r + r := add_le_add hσ₁_c.2 hτ₁_c.2
      _ = 2 * r := by ring
  have hd₂ : normHammingDist τ₂ σ₂ ≤ 2 * r := by
    calc normHammingDist τ₂ σ₂
        ≤ normHammingDist τ₂ τ₀ + normHammingDist τ₀ σ₂ := normHammingDist_triangle τ₂ τ₀ σ₂
      _ = normHammingDist τ₀ τ₂ + normHammingDist τ₀ σ₂ := by rw [normHammingDist_comm]
      _ ≤ r + r := add_le_add hτ₂_c.2 hσ₂_c.2
      _ = 2 * r := by ring
  calc normHammingDist σ₁ σ₂
      ≤ normHammingDist σ₁ τ₁ + normHammingDist τ₁ σ₂ := normHammingDist_triangle σ₁ τ₁ σ₂
    _ ≤ normHammingDist σ₁ τ₁ + (normHammingDist τ₁ τ₂ + normHammingDist τ₂ σ₂) :=
        add_le_add le_rfl (normHammingDist_triangle τ₁ τ₂ σ₂)
    _ < 2 * r + (r + 2 * r) := by linarith
    _ = 5 * r := by ring

/-- Without assuming $2r \le R$, if two canonical clusters $\mathcal{C}_i, \mathcal{C}_j$
satisfy $d_H(\mathcal{C}_i, \mathcal{C}_j) \le R N$, then every $\sigma_1 \in \mathcal{C}_i$ and
$\sigma_2 \in \mathcal{C}_j$ satisfy $d_N(\sigma_1, \sigma_2) < 5r$. -/
theorem cluster_separation_lt_five_mul {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ}
    (G : DisorderSpace N P) {i j : ℕ}
    (hi : i < shatteringClusterCount γ β ε r R G)
    (hj : j < shatteringClusterCount γ β ε r R G)
    (hdist : setHammingDist
      (shatteringClusterAt γ β ε r R G i)
      (shatteringClusterAt γ β ε r R G j) ≤ R * (N : ℝ))
    {σ₁ σ₂ : Fin N → Bool}
    (h₁ : σ₁ ∈ shatteringClusterAt γ β ε r R G i)
    (h₂ : σ₂ ∈ shatteringClusterAt γ β ε r R G j) :
    normHammingDist σ₁ σ₂ < 5 * r := by
  obtain ⟨σ₀, -, hCi⟩ := exists_shatteringClusterAt_rep G hi
  obtain ⟨τ₀, -, hCj⟩ := exists_shatteringClusterAt_rep G hj
  exact subset_shatteringCluster_separation_lt_five_mul hN hξ hβ (ε := ε) G
    (σ₀ := σ₀) (τ₀ := τ₀) hCi.subset hCj.subset hdist h₁ h₂

/-! ### Deterministic non-separated cluster-pair mass bounds and measurability -/

private lemma sum_Ioo_nonsep_eq_pairSum {N : ℕ} (m : ℕ) (C : ℕ → Set (Fin N → Bool))
    (R : ℝ) (μ : Measure (Fin N → Bool))
    [DecidablePred fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ (C p.1).Nonempty ∧ (C p.2).Nonempty ∧
      setHammingDist (C p.1) (C p.2) ≤ R * (N : ℝ)] :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m,
        if setHammingDist (C i) (C j) ≤ R * (N : ℝ) then μ.real (C i) * μ.real (C j) else 0) =
      ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter
          (fun p ↦ p.1 < p.2 ∧ (C p.1).Nonempty ∧ (C p.2).Nonempty ∧
            setHammingDist (C p.1) (C p.2) ≤ R * (N : ℝ)),
        μ.real (C p.1) * μ.real (C p.2) := by
  classical
  have hrow (i : ℕ) :
      (∑ j ∈ Finset.Ioo i m,
          if setHammingDist (C i) (C j) ≤ R * (N : ℝ) then μ.real (C i) * μ.real (C j) else 0) =
        ∑ j ∈ Finset.range m,
          if i < j ∧ (C i).Nonempty ∧ (C j).Nonempty ∧
              setHammingDist (C i) (C j) ≤ R * (N : ℝ) then
            μ.real (C i) * μ.real (C j)
          else 0 := by
    have hsplit_empty :
        (∑ j ∈ Finset.Ioo i m,
            if setHammingDist (C i) (C j) ≤ R * (N : ℝ) then
              μ.real (C i) * μ.real (C j)
            else 0) =
          ∑ j ∈ Finset.Ioo i m,
            if (C i).Nonempty ∧ (C j).Nonempty ∧
                setHammingDist (C i) (C j) ≤ R * (N : ℝ) then
              μ.real (C i) * μ.real (C j)
            else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : (C i).Nonempty
      · by_cases h2 : (C j).Nonempty
        · simp [h1, h2]
        · have he : C j = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
          simp [he]
      · have he : C i = ∅ := Set.not_nonempty_iff_eq_empty.mp h1
        simp [he]
    rw [hsplit_empty, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hj ⊢
      exact ⟨hj.1.2, hj.1.1, hj.2⟩
    · intro a _ b _ hab; exact hab
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo] at hj ⊢
      exact ⟨j, ⟨⟨hj.2.1, hj.1⟩, hj.2.2⟩, rfl⟩
  simp_rw [hrow]
  rw [← Finset.sum_product', Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 < p.2 ∧ (C p.1).Nonempty ∧ (C p.2).Nonempty ∧
      setHammingDist (C p.1) (C p.2) ≤ R * (N : ℝ) <;> simp [hp]

private lemma disjoint_pair_prod_of_disjoint {N : ℕ} (m : ℕ) (C : ℕ → Set (Fin N → Bool))
    [DecidablePred fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ (C p.1).Nonempty ∧ (C p.2).Nonempty]
    (hdisj : ∀ i j : ℕ, i < m → j < m → i ≠ j → Disjoint (C i) (C j)) :
    (↑((Finset.range m ×ˢ Finset.range m).filter
        (fun p ↦ p.1 < p.2 ∧ (C p.1).Nonempty ∧ (C p.2).Nonempty)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ C p.1 ×ˢ C p.2) := by
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
  change Disjoint (C p.1 ×ˢ C p.2) (C q.1 ×ˢ C q.2)
  rw [Set.disjoint_left]
  rintro ⟨σ₁, σ₂⟩ ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    exact (Set.disjoint_left.mp (hdisj p.2 q.2 hp.1.2 hq.1.2 h2)) hp2 hq2
  · exact (Set.disjoint_left.mp (hdisj p.1 q.1 hp.1.1 hq.1.1 h1)) hp1 hq1

private lemma sum_nonsep_of_pair_sep {N : ℕ} (m : ℕ) (C : ℕ → Set (Fin N → Bool))
    (R s : ℝ) (μ : Measure (Fin N → Bool)) [IsFiniteMeasure μ]
    (hdisj : ∀ i j : ℕ, i < m → j < m → i ≠ j → Disjoint (C i) (C j))
    (hsep : ∀ i j : ℕ, i < m → j < m → i < j → (C i).Nonempty → (C j).Nonempty →
      setHammingDist (C i) (C j) ≤ R * (N : ℝ) →
      ∀ σ₁ ∈ C i, ∀ σ₂ ∈ C j, normHammingDist σ₁ σ₂ < s) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m,
        if setHammingDist (C i) (C j) ≤ R * (N : ℝ) then μ.real (C i) * μ.real (C j) else 0) ≤
      (μ.prod μ).real {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s} := by
  classical
  let P_ne := (Finset.range m ×ˢ Finset.range m).filter
    (fun p ↦ p.1 < p.2 ∧ (C p.1).Nonempty ∧ (C p.2).Nonempty ∧
      setHammingDist (C p.1) (C p.2) ≤ R * (N : ℝ))
  have hP_sub : (P_ne : Set (ℕ × ℕ)) ⊆
      ↑((Finset.range m ×ˢ Finset.range m).filter
        (fun p ↦ p.1 < p.2 ∧ (C p.1).Nonempty ∧ (C p.2).Nonempty)) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      P_ne] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hpw : (P_ne : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ C p.1 ×ˢ C p.2) :=
    (disjoint_pair_prod_of_disjoint m C hdisj).subset hP_sub
  have hm : ∀ p ∈ P_ne, MeasurableSet (C p.1 ×ˢ C p.2) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have hterm (p : ℕ × ℕ) : (μ.prod μ).real (C p.1 ×ˢ C p.2) = μ.real (C p.1) * μ.real (C p.2) := by
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hbi : (∑ p ∈ P_ne, (μ.prod μ).real (C p.1 ×ˢ C p.2)) =
      (μ.prod μ).real (⋃ p ∈ P_ne, C p.1 ×ˢ C p.2) := by
    rw [Measure.real_def, measure_biUnion_finset hpw hm,
      ENNReal.toReal_sum (fun p _ ↦ measure_ne_top (μ.prod μ) _)]
    rfl
  have hsub_ev : (⋃ p ∈ P_ne, C p.1 ×ˢ C p.2) ⊆
      {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s} := by
    rintro ⟨σ₁, σ₂⟩ hmem
    simp only [Set.mem_iUnion, Set.mem_prod, exists_prop, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, P_ne] at hmem
    obtain ⟨p, ⟨⟨hi, hj⟩, hij, hne1, hne2, hdist⟩, h1, h2⟩ := hmem
    exact hsep p.1 p.2 hi hj hij hne1 hne2 hdist σ₁ h1 σ₂ h2
  rw [sum_Ioo_nonsep_eq_pairSum]
  calc (∑ p ∈ P_ne, μ.real (C p.1) * μ.real (C p.2))
      = ∑ p ∈ P_ne, (μ.prod μ).real (C p.1 ×ˢ C p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ (hterm p).symm
    _ = (μ.prod μ).real (⋃ p ∈ P_ne, C p.1 ×ˢ C p.2) := hbi
    _ ≤ (μ.prod μ).real {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < s} :=
          measureReal_mono hsub_ev (measure_ne_top (μ.prod μ) _)

/-- Deterministic Remark 4.1 bound for any pairwise disjoint subcluster family `(C i)_{i < m}`
such that each `C i ⊆ shatteringCluster γ β ε r R G σ₀` (no `2 * r ≤ R` needed): the total
non-separated cluster-pair mass is at most `μ.prod μ {q | normHammingDist q.1 q.2 < 5 * r}`. -/
theorem sum_disjoint_subcluster_nonsep_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ}
    (G : DisorderSpace N P) (m : ℕ) (C : ℕ → Set (Fin N → Bool))
    (hdisj : ∀ i j : ℕ, i < m → j < m → i ≠ j → Disjoint (C i) (C j))
    (hrep : ∀ i : ℕ, i < m → ∃ σ₀ : Fin N → Bool, C i ⊆ shatteringCluster γ β ε r R G σ₀)
    (μ : Measure (Fin N → Bool)) [IsFiniteMeasure μ] :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioo i m,
        if setHammingDist (C i) (C j) ≤ R * (N : ℝ) then μ.real (C i) * μ.real (C j) else 0) ≤
      (μ.prod μ).real {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < 5 * r} := by
  refine sum_nonsep_of_pair_sep m C R (5 * r) μ hdisj fun i j hi hj _ _ _ hdist σ₁ h₁ σ₂ h₂ ↦ ?_
  obtain ⟨σ₀, hCi⟩ := hrep i hi
  obtain ⟨τ₀, hCj⟩ := hrep j hj
  exact subset_shatteringCluster_separation_lt_five_mul hN hξ hβ G hCi hCj hdist h₁ h₂

/-- Deterministic Remark 4.1 bound under `2 * r ≤ R` for the canonical cluster partition
`shatteringClusterAt`: the total non-separated cluster-pair mass is at most
`μ.prod μ {q | normHammingDist q.1 q.2 < 3 * r}`. -/
theorem sum_clusterAt_nonsep_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hξ : 0 < pSpinCovSeries γ 1) {β : ℝ} (hβ : 0 < β) {ε r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : 2 * r ≤ R) (G : DisorderSpace N P)
    (μ : Measure (Fin N → Bool)) [IsFiniteMeasure μ] :
    (∑ i ∈ Finset.range (shatteringClusterCount γ β ε r R G),
        ∑ j ∈ Finset.Ioo i (shatteringClusterCount γ β ε r R G),
          if setHammingDist
              (shatteringClusterAt γ β ε r R G i)
              (shatteringClusterAt γ β ε r R G j) ≤ R * (N : ℝ) then
            μ.real (shatteringClusterAt γ β ε r R G i) *
              μ.real (shatteringClusterAt γ β ε r R G j)
          else 0) ≤
      (μ.prod μ).real {q : (Fin N → Bool) × (Fin N → Bool) | normHammingDist q.1 q.2 < 3 * r} := by
  refine sum_nonsep_of_pair_sep (shatteringClusterCount γ β ε r R G)
    (shatteringClusterAt γ β ε r R G) R (3 * r) μ
    (fun i j hi hj hij ↦ shatteringClusterAt_disjoint hN hξ hβ hr0 hrR G hi hj hij)
    fun i j hi hj _ _ _ hdist σ₁ h₁ σ₂ h₂ ↦ ?_
  exact cluster_separation_lt_three_mul hN hξ hβ hr0 hrR G hi hj hdist h₁ h₂

private lemma measurableSet_setHammingDist_le {N P : ℕ}
    (C : DisorderSpace N P → ℕ → Set (Fin N → Bool))
    (hC : ∀ i : ℕ, ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ C G i})
    (R : ℝ) (i j : ℕ) :
    MeasurableSet
      {G : DisorderSpace N P | setHammingDist (C G i) (C G j) ≤ R * (N : ℝ)} := by
  classical
  let Cfin : DisorderSpace N P → ℕ → Finset (Fin N → Bool) := fun G k ↦
    @Finset.filter (Fin N → Bool) (fun σ ↦ σ ∈ C G k) (Classical.decPred _) Finset.univ
  have hCfin_coe (G : DisorderSpace N P) (k : ℕ) : (Cfin G k : Set (Fin N → Bool)) = C G k := by
    ext σ; simp [Cfin]
  have hCfin_meas (k : ℕ) (A : Finset (Fin N → Bool)) :
      MeasurableSet {G : DisorderSpace N P | Cfin G k = A} := by
    have heq : {G : DisorderSpace N P | Cfin G k = A} =
        (⋂ σ ∈ A, {G : DisorderSpace N P | σ ∈ C G k}) ∩
          (⋂ σ ∈ (Finset.univ \ A), ({G : DisorderSpace N P | σ ∈ C G k})ᶜ) := by
      ext G
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_compl_iff, Cfin, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨fun σ hσ ↦ (h σ).mpr hσ, fun σ hσ ↦ (h σ).not.mpr hσ⟩,
        fun ⟨h1, h2⟩ σ ↦ ⟨fun hG ↦ by by_contra hA; exact h2 σ hA hG, h1 σ⟩⟩
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun σ _ ↦ hC k σ).inter
      (Finset.measurableSet_biInter _ fun σ _ ↦ (hC k σ).compl)
  have heq : {G : DisorderSpace N P | setHammingDist (C G i) (C G j) ≤ R * (N : ℝ)} =
      ⋃ p ∈ (Finset.univ :
          Finset (Finset (Fin N → Bool) × Finset (Fin N → Bool))).filter
          (fun p ↦ setHammingDist (p.1 : Set (Fin N → Bool)) (p.2 : Set (Fin N → Bool)) ≤
            R * (N : ℝ)),
        ({G : DisorderSpace N P | Cfin G i = p.1} ∩ {G : DisorderSpace N P | Cfin G j = p.2}) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro h
      refine ⟨(Cfin G i, Cfin G j), ?_, rfl, rfl⟩
      simpa [hCfin_coe] using h
    · rintro ⟨p, hp, hp1, hp2⟩
      rw [← hCfin_coe G i, ← hCfin_coe G j, hp1, hp2]
      exact hp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun p _ ↦
    (hCfin_meas i p.1).inter (hCfin_meas j p.2)

private lemma integrable_clusterPairSum {N P : ℕ} (γ : ℕ → ℝ) (β R : ℝ) (M : ℕ)
    (m : DisorderSpace N P → ℕ) (hm : Measurable m) (hm_le : ∀ G : DisorderSpace N P, m G ≤ M)
    (C : DisorderSpace N P → ℕ → Set (Fin N → Bool))
    (hC : ∀ i : ℕ, ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ C G i})
    (hdisj : ∀ G : DisorderSpace N P, ∀ i j : ℕ, i < m G → j < m G → i ≠ j →
      Disjoint (C G i) (C G j)) :
    Integrable (fun G : DisorderSpace N P ↦
      ∑ i ∈ Finset.range (m G), ∑ j ∈ Finset.Ioo i (m G),
        if setHammingDist (C G i) (C G j) ≤ R * (N : ℝ) then
          (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j)
        else 0) (stdGaussian (DisorderSpace N P)) := by
  classical
  have hmeas : Measurable (fun G : DisorderSpace N P ↦
      ∑ i ∈ Finset.range (m G), ∑ j ∈ Finset.Ioo i (m G),
        if setHammingDist (C G i) (C G j) ≤ R * (N : ℝ) then
          (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j)
        else 0) := by
    have heq : (fun G : DisorderSpace N P ↦
        ∑ i ∈ Finset.range (m G), ∑ j ∈ Finset.Ioo i (m G),
          if setHammingDist (C G i) (C G j) ≤ R * (N : ℝ) then
            (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j)
          else 0) =
        fun G ↦ ∑ k ∈ Finset.range (M + 1), if m G = k then
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ioo i k,
            if setHammingDist (C G i) (C G j) ≤ R * (N : ℝ) then
              (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j)
            else 0 else 0 := by
      funext G
      rw [Finset.sum_eq_single (m G) (fun _ _ hk ↦ by simp [hk.symm])
        (fun hnm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hm_le G))) hnm)]
      simp
    rw [heq]
    have hmeas_gibbs (i : ℕ) :
        Measurable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (C G i)) := by
      have hH (σ : Fin N → Bool) :
          Measurable (fun G : DisorderSpace N P ↦ hamiltonian γ G σ) := by
        have hc : Continuous (fun G : DisorderSpace N P ↦
            ⟪spinFeature (N := N) (P := P) γ σ, G⟫) :=
          continuous_const.inner continuous_id
        simpa only [hamiltonian_eq_inner_spinFeature] using hc.measurable
      have hZ : Measurable (fun G : DisorderSpace N P ↦ partitionFn γ β G) := by
        have h : Measurable (fun G : DisorderSpace N P ↦
            ∑ σ : Fin N → Bool, Real.exp (β * hamiltonian γ G σ)) :=
          Finset.measurable_sum Finset.univ fun σ _ ↦ ((hH σ).const_mul β).exp
        simpa only [partitionFn_def] using h
      have hsum : (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (C G i)) =
          fun G ↦ (∑ σ : Fin N → Bool,
            if σ ∈ C G i then Real.exp (β * hamiltonian γ G σ) else 0) / partitionFn γ β G := by
        funext G
        rw [gibbsMeasure_real_apply]
        rfl
      rw [hsum]
      exact (Finset.measurable_sum _ fun σ _ ↦ Measurable.ite (hC i σ)
        (((hH σ).const_mul β).exp) measurable_const).div hZ
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite
      (hm (MeasurableSet.singleton k)) ?_ measurable_const
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    refine Measurable.ite (measurableSet_setHammingDist_le C hC R i j) ?_ measurable_const
    exact (hmeas_gibbs i).mul (hmeas_gibbs j)
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  have hnn : 0 ≤ ∑ i ∈ Finset.range (m G), ∑ j ∈ Finset.Ioo i (m G),
      if setHammingDist (C G i) (C G j) ≤ R * (N : ℝ) then
        (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j)
      else 0 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> [exact mul_nonneg measureReal_nonneg measureReal_nonneg; exact le_rfl]
  have hsum_le1 : ∑ i ∈ Finset.range (m G), (gibbsMeasure γ β G).real (C G i) ≤ 1 := by
    have hpw : (↑(Finset.range (m G)) : Set ℕ).PairwiseDisjoint (fun i ↦ C G i) :=
      fun i hi j hj hij ↦
        hdisj G i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    have hbi : ∑ i ∈ Finset.range (m G), (gibbsMeasure γ β G).real (C G i) =
        (gibbsMeasure γ β G).real (⋃ i ∈ Finset.range (m G), C G i) := by
      rw [Measure.real_def, measure_biUnion_finset hpw (fun _ _ ↦ MeasurableSet.of_discrete),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      rfl
    rw [hbi]
    exact measureReal_le_one
  have hle1 : (∑ i ∈ Finset.range (m G), ∑ j ∈ Finset.Ioo i (m G),
      if setHammingDist (C G i) (C G j) ≤ R * (N : ℝ) then
        (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j)
      else 0) ≤ 1 := by
    calc (∑ i ∈ Finset.range (m G), ∑ j ∈ Finset.Ioo i (m G),
          if setHammingDist (C G i) (C G j) ≤ R * (N : ℝ) then
            (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j)
          else 0)
        ≤ ∑ i ∈ Finset.range (m G), ∑ j ∈ Finset.range (m G),
            (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hIoo_sub : Finset.Ioo i (m G) ⊆ Finset.range (m G) := fun j hj ↦
            Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2
          calc (∑ j ∈ Finset.Ioo i (m G),
                if setHammingDist (C G i) (C G j) ≤ R * (N : ℝ) then
                  (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j)
                else 0)
              ≤ ∑ j ∈ Finset.Ioo i (m G),
                  (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j) :=
                Finset.sum_le_sum fun j _ ↦ by
                  split_ifs <;> [exact le_rfl;
                    exact mul_nonneg measureReal_nonneg measureReal_nonneg]
            _ ≤ ∑ j ∈ Finset.range (m G),
                  (gibbsMeasure γ β G).real (C G i) * (gibbsMeasure γ β G).real (C G j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hIoo_sub
                  fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
      _ = (∑ i ∈ Finset.range (m G), (gibbsMeasure γ β G).real (C G i)) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hsum_le1 2
      _ = 1 := one_pow 2
  rw [Real.norm_of_nonneg hnn]
  exact hle1

/-! ### Expected non-separated cluster-pair decay (Remark 4.1) -/

/-- **Remark 4.1 (`rmk:separation`, pure $p$-spin, $2r \le R$)**: for $p \ge 4$,
$0 < \beta < (1 - 2^{-p})\sqrt{2\log 2}$, $0 \le r$, $2r \le R$, and $3r < 1/2$, the expected total
Gibbs mass of non-separated pairs $(\mathcal{C}_i, \mathcal{C}_j)$ with
$d_H(\mathcal{C}_i, \mathcal{C}_j) \le RN$ decays exponentially in $N$. -/
theorem expected_sum_cluster_pair_nonsep_le {p : ℕ} (hp : 4 ≤ p)
    {β : ℝ} (hβ0 : 0 < β) (hβ_hi : β < (1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2))
    {ε r R : ℝ} (hr0 : 0 ≤ r) (hrR : 2 * r ≤ R) (h3r : 3 * r < 1 / 2) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∫ G : DisorderSpace N p,
        (∑ i ∈ Finset.range (shatteringClusterCount (purePSpinWeights p) β ε r R G),
          ∑ j ∈ Finset.Ioo i (shatteringClusterCount (purePSpinWeights p) β ε r R G),
            if setHammingDist
                (shatteringClusterAt (purePSpinWeights p) β ε r R G i)
                (shatteringClusterAt (purePSpinWeights p) β ε r R G j) ≤ R * (N : ℝ) then
              (gibbsMeasure (purePSpinWeights p) β G).real
                  (shatteringClusterAt (purePSpinWeights p) β ε r R G i) *
                (gibbsMeasure (purePSpinWeights p) β G).real
                  (shatteringClusterAt (purePSpinWeights p) β ε r R G j)
            else 0)
        ∂stdGaussian (DisorderSpace N p) ≤ Real.exp (-c * (N : ℝ)) := by
  have hp2 : 2 ≤ p := by omega
  have hξ : 0 < pSpinCovSeries (purePSpinWeights p) 1 := by simp [hp2]
  obtain ⟨c, hc, N₀, hN₀, hdecay⟩ :=
    expected_gibbsMeasure_prod_normHammingDist_lt_le hp hβ0.le hβ_hi (by linarith) h3r
  refine ⟨c, hc, N₀, hN₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀.trans hN
  have hint_lhs : Integrable (fun G : DisorderSpace N p ↦
      ∑ i ∈ Finset.range (shatteringClusterCount (purePSpinWeights p) β ε r R G),
        ∑ j ∈ Finset.Ioo i (shatteringClusterCount (purePSpinWeights p) β ε r R G),
          if setHammingDist
              (shatteringClusterAt (purePSpinWeights p) β ε r R G i)
              (shatteringClusterAt (purePSpinWeights p) β ε r R G j) ≤ R * (N : ℝ) then
            (gibbsMeasure (purePSpinWeights p) β G).real
                (shatteringClusterAt (purePSpinWeights p) β ε r R G i) *
              (gibbsMeasure (purePSpinWeights p) β G).real
                (shatteringClusterAt (purePSpinWeights p) β ε r R G j)
          else 0) (stdGaussian (DisorderSpace N p)) :=
    integrable_clusterPairSum (purePSpinWeights p) β R (2 ^ N)
      (shatteringClusterCount (purePSpinWeights p) β ε r R)
      (shatteringClusterCount_measurable (purePSpinWeights p) β ε r R)
      (shatteringClusterCount_le_two_pow (purePSpinWeights p) β ε r R)
      (shatteringClusterAt (purePSpinWeights p) β ε r R)
      (measurableSet_mem_shatteringClusterAt (purePSpinWeights p) β ε r R)
      (fun G i j hi hj hij ↦ shatteringClusterAt_disjoint hN1 hξ hβ0 hr0 hrR G hi hj hij)
  have hmono := integral_mono hint_lhs (integrable_gibbsProd_real (purePSpinWeights p) β _)
    fun G ↦ sum_clusterAt_nonsep_le hN1 hξ hβ0 hr0 hrR G (gibbsMeasure (purePSpinWeights p) β G)
  exact hmono.trans (hdecay N hN)

/-- **Remark 4.1 (`rmk:separation`, general even mixtures, $2r \le R$)**: for every even
finite-degree mixture $\gamma$, $0 < \beta < \beta_c$, $0 \le r$, $2r \le R$, and $3r < 1/2$, the
expected non-separated cluster-pair mass converges to $0$ as $N \to \infty$. -/
theorem tendsto_expected_sum_cluster_pair_nonsep {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (heven : ∀ k : ℕ, Odd k → γ k = 0) {β : ℝ} (hβ0 : 0 < β)
    (hβc : β < criticalInvTemp P γ) {ε r R : ℝ} (hr0 : 0 ≤ r) (hrR : 2 * r ≤ R)
    (h3r : 3 * r < 1 / 2) :
    Tendsto (fun N : ℕ ↦
      ∫ G : DisorderSpace N P,
        (∑ i ∈ Finset.range (shatteringClusterCount γ β ε r R G),
          ∑ j ∈ Finset.Ioo i (shatteringClusterCount γ β ε r R G),
            if setHammingDist
                (shatteringClusterAt γ β ε r R G i)
                (shatteringClusterAt γ β ε r R G j) ≤ R * (N : ℝ) then
              (gibbsMeasure γ β G).real (shatteringClusterAt γ β ε r R G i) *
                (gibbsMeasure γ β G).real (shatteringClusterAt γ β ε r R G j)
            else 0)
        ∂stdGaussian (DisorderSpace N P)) atTop (𝓝 0) := by
  have hlim := tendsto_expected_gibbsMeasure_prod_normHammingDist_lt_of_even hγ heven hβ0.le hβc
    (by linarith) h3r
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun N _ ↦ integral_nonneg fun G ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact mul_nonneg measureReal_nonneg measureReal_nonneg; exact le_rfl]⟩)
    ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hint_lhs : Integrable (fun G : DisorderSpace N P ↦
      ∑ i ∈ Finset.range (shatteringClusterCount γ β ε r R G),
        ∑ j ∈ Finset.Ioo i (shatteringClusterCount γ β ε r R G),
          if setHammingDist
              (shatteringClusterAt γ β ε r R G i)
              (shatteringClusterAt γ β ε r R G j) ≤ R * (N : ℝ) then
            (gibbsMeasure γ β G).real (shatteringClusterAt γ β ε r R G i) *
              (gibbsMeasure γ β G).real (shatteringClusterAt γ β ε r R G j)
          else 0) (stdGaussian (DisorderSpace N P)) :=
    integrable_clusterPairSum γ β R (2 ^ N)
      (shatteringClusterCount γ β ε r R)
      (shatteringClusterCount_measurable γ β ε r R)
      (shatteringClusterCount_le_two_pow γ β ε r R)
      (shatteringClusterAt γ β ε r R)
      (measurableSet_mem_shatteringClusterAt γ β ε r R)
      (fun G i j hi hj hij ↦
        shatteringClusterAt_disjoint hN1 hγ.covSeries_one_pos hβ0 hr0 hrR G hi hj hij)
  exact integral_mono hint_lhs (integrable_gibbsProd_real γ β _)
    fun G ↦ sum_clusterAt_nonsep_le hN1 hγ.covSeries_one_pos hβ0 hr0 hrR G (gibbsMeasure γ β G)

/-- **Remark 4.1 (`rmk:separation`, general $r, R$ with $5r < 1/2$)**: without assuming
$2r \le R$ (covering $r < R < 2r$ as refuted for $< 3r$ in `ShatteringSeparationErratum.lean`),
the expected non-separated cluster-pair mass for the disjoint subcluster partition
`shatteringClusterAtDisj` decays exponentially in $N$ for all pure $p$-spin ($p \ge 4$) and
$0 < \beta < (1 - 2^{-p})\sqrt{2\log 2}$. -/
theorem expected_sum_cluster_pair_nonsep_lt_five_mul_le {p : ℕ} (hp : 4 ≤ p)
    {β : ℝ} (hβ0 : 0 < β) (hβ_hi : β < (1 - (2 : ℝ)⁻¹ ^ p) * Real.sqrt (2 * Real.log 2))
    {ε r R : ℝ} (hr0 : 0 ≤ r) (h5r : 5 * r < 1 / 2) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∫ G : DisorderSpace N p,
        (∑ i ∈ Finset.range (shatteringClusterAtDisjCount (purePSpinWeights p) β ε r R G),
          ∑ j ∈ Finset.Ioo i (shatteringClusterAtDisjCount (purePSpinWeights p) β ε r R G),
            if setHammingDist
                (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G i)
                (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G j) ≤ R * (N : ℝ) then
              (gibbsMeasure (purePSpinWeights p) β G).real
                  (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G i) *
                (gibbsMeasure (purePSpinWeights p) β G).real
                  (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G j)
            else 0)
        ∂stdGaussian (DisorderSpace N p) ≤ Real.exp (-c * (N : ℝ)) := by
  have hp2 : 2 ≤ p := by omega
  have hξ : 0 < pSpinCovSeries (purePSpinWeights p) 1 := by simp [hp2]
  obtain ⟨c, hc, N₀, hN₀, hdecay⟩ :=
    expected_gibbsMeasure_prod_normHammingDist_lt_le hp hβ0.le hβ_hi (by linarith) h5r
  refine ⟨c, hc, N₀, hN₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀.trans hN
  have hint_lhs : Integrable (fun G : DisorderSpace N p ↦
      ∑ i ∈ Finset.range (shatteringClusterAtDisjCount (purePSpinWeights p) β ε r R G),
        ∑ j ∈ Finset.Ioo i (shatteringClusterAtDisjCount (purePSpinWeights p) β ε r R G),
          if setHammingDist
              (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G i)
              (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G j) ≤ R * (N : ℝ) then
            (gibbsMeasure (purePSpinWeights p) β G).real
                (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G i) *
              (gibbsMeasure (purePSpinWeights p) β G).real
                (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G j)
          else 0) (stdGaussian (DisorderSpace N p)) :=
    integrable_clusterPairSum (purePSpinWeights p) β R (2 ^ N)
      (shatteringClusterAtDisjCount (purePSpinWeights p) β ε r R)
      (shatteringClusterAtDisjCount_measurable (purePSpinWeights p) β ε r R)
      (shatteringClusterAtDisjCount_le_two_pow (purePSpinWeights p) β ε r R)
      (shatteringClusterAtDisj (purePSpinWeights p) β ε r R)
      (measurableSet_mem_shatteringClusterAtDisj (purePSpinWeights p) β ε r R)
      (fun G _ _ ↦ shatteringClusterAtDisj_disjoint (purePSpinWeights p) β ε r R G)
  have hmono := integral_mono hint_lhs (integrable_gibbsProd_real (purePSpinWeights p) β _)
    fun G ↦ sum_disjoint_subcluster_nonsep_le hN1 hξ hβ0 G
      (shatteringClusterAtDisjCount (purePSpinWeights p) β ε r R G)
      (shatteringClusterAtDisj (purePSpinWeights p) β ε r R G)
      (fun _ _ ↦ shatteringClusterAtDisj_disjoint (purePSpinWeights p) β ε r R G)
      (fun i hi ↦ by
        obtain ⟨σ₀, -, hsub⟩ := exists_shatteringClusterAtDisj_rep G hi
        exact ⟨σ₀, hsub⟩)
      (gibbsMeasure (purePSpinWeights p) β G)
  exact hmono.trans (hdecay N hN)

/-- **Remark 4.1 (`rmk:separation`, general even mixtures without $2r \le R$)**: for every even
finite-degree mixture $\gamma$, $0 < \beta < \beta_c$, $0 \le r$, and $5r < 1/2$, the expected
non-separated cluster-pair mass of the disjoint subcluster partition `shatteringClusterAtDisj`
converges to $0$ as $N \to \infty$. -/
theorem tendsto_expected_sum_cluster_pair_nonsep_of_even {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (heven : ∀ k : ℕ, Odd k → γ k = 0) {β : ℝ} (hβ0 : 0 < β)
    (hβc : β < criticalInvTemp P γ) {ε r R : ℝ} (hr0 : 0 ≤ r) (h5r : 5 * r < 1 / 2) :
    Tendsto (fun N : ℕ ↦
      ∫ G : DisorderSpace N P,
        (∑ i ∈ Finset.range (shatteringClusterAtDisjCount γ β ε r R G),
          ∑ j ∈ Finset.Ioo i (shatteringClusterAtDisjCount γ β ε r R G),
            if setHammingDist
                (shatteringClusterAtDisj γ β ε r R G i)
                (shatteringClusterAtDisj γ β ε r R G j) ≤ R * (N : ℝ) then
              (gibbsMeasure γ β G).real (shatteringClusterAtDisj γ β ε r R G i) *
                (gibbsMeasure γ β G).real (shatteringClusterAtDisj γ β ε r R G j)
            else 0)
        ∂stdGaussian (DisorderSpace N P)) atTop (𝓝 0) := by
  have hlim := tendsto_expected_gibbsMeasure_prod_normHammingDist_lt_of_even hγ heven hβ0.le hβc
    (by linarith) h5r
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun N _ ↦ integral_nonneg fun G ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact mul_nonneg measureReal_nonneg measureReal_nonneg; exact le_rfl]⟩)
    ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hint_lhs : Integrable (fun G : DisorderSpace N P ↦
      ∑ i ∈ Finset.range (shatteringClusterAtDisjCount γ β ε r R G),
        ∑ j ∈ Finset.Ioo i (shatteringClusterAtDisjCount γ β ε r R G),
          if setHammingDist
              (shatteringClusterAtDisj γ β ε r R G i)
              (shatteringClusterAtDisj γ β ε r R G j) ≤ R * (N : ℝ) then
            (gibbsMeasure γ β G).real (shatteringClusterAtDisj γ β ε r R G i) *
              (gibbsMeasure γ β G).real (shatteringClusterAtDisj γ β ε r R G j)
          else 0) (stdGaussian (DisorderSpace N P)) :=
    integrable_clusterPairSum γ β R (2 ^ N)
      (shatteringClusterAtDisjCount γ β ε r R)
      (shatteringClusterAtDisjCount_measurable γ β ε r R)
      (shatteringClusterAtDisjCount_le_two_pow γ β ε r R)
      (shatteringClusterAtDisj γ β ε r R)
      (measurableSet_mem_shatteringClusterAtDisj γ β ε r R)
      (fun G _ _ ↦ shatteringClusterAtDisj_disjoint γ β ε r R G)
  exact integral_mono hint_lhs (integrable_gibbsProd_real γ β _)
    fun G ↦ sum_disjoint_subcluster_nonsep_le hN1 hγ.covSeries_one_pos hβ0 G
      (shatteringClusterAtDisjCount γ β ε r R G)
      (shatteringClusterAtDisj γ β ε r R G)
      (fun _ _ ↦ shatteringClusterAtDisj_disjoint γ β ε r R G)
      (fun i hi ↦ by
        obtain ⟨σ₀, -, hsub⟩ := exists_shatteringClusterAtDisj_rep G hi
        exact ⟨σ₀, hsub⟩)
      (gibbsMeasure γ β G)

end Papers.arxiv_2412_03511
