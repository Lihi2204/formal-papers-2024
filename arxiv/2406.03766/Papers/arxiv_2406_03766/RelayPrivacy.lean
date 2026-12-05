module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Mohamed Seif, Michal Yemini,
   Andrea J. Goldsmith, H. Vincent Poor, "Privacy Preserving Semi-Decentralized Mean Estimation
   over Intermittently-Connected Networks", arXiv:2406.03766 (v1),
   https://arxiv.org/abs/2406.03766. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03766.SystemModel
public import Papers.arxiv_2406_03766.GaussianMechanismVec

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Central Privacy Guarantees at a Relay for PriCER

This module formalizes Subsection IV-B and Appendices B–C of `arXiv:2406.03766v1` under standard
Lean axioms:

1. **Subset participation weights and relay channel laws**: `subsetProb` with total-probability
   (`sum_powerset_subsetProb`) and marginal inclusion/exclusion identities
   (`sum_powerset_mem_subsetProb`, `sum_powerset_notMem_subsetProb`), plus the subset-mixture
   laws `relayAggregateLaw` ($\underline{\tilde{x}}_j$) and `relayAggregateWithoutLaw`
   ($\underline{\tilde{x}}_j^{(-i)}$).
2. **Node-identity protection at a relay (Theorem 4.2)**:
   `relayIdentityEpsilon`, amended `relayIdentityEpsilonRepaired` (which agrees with
   `relayIdentityEpsilon` when $\sigma_{ij} = 0$),
   `measureReal_relayAggregateWithoutLaw_le_repaired`, and counterexample
   `relayIdentity_paper_counterexample` when $\sigma_{ij} > 0$.
3. **Local-data protection at a relay (Theorem 4.3)**:
   `relayDataEpsilon` and `isApproxIndistinguishable_relayData`.

## Main declarations

- `Papers.arxiv_2406_03766.subsetProb`
- `Papers.arxiv_2406_03766.sum_powerset_subsetProb`
- `Papers.arxiv_2406_03766.sum_powerset_mem_subsetProb`
- `Papers.arxiv_2406_03766.relayAggregateLaw`
- `Papers.arxiv_2406_03766.relayAggregateWithoutLaw`
- `Papers.arxiv_2406_03766.relayIdentityEpsilon`
- `Papers.arxiv_2406_03766.relayIdentityEpsilonRepaired`
- `Papers.arxiv_2406_03766.measureReal_relayAggregateWithoutLaw_le_repaired`
- `Papers.arxiv_2406_03766.relayIdentity_paper_counterexample`
- `Papers.arxiv_2406_03766.relayDataEpsilon`
- `Papers.arxiv_2406_03766.isApproxIndistinguishable_relayData`

## Source correspondence

From `main.tex` (`arXiv:2406.03766v1`):
- Subsection IV-B, Theorems 4.2 and 4.3 (Equations (9)–(12)), Appendices B and C:
  `relayAggregateLaw`, `relayAggregateWithoutLaw`,
  `measureReal_relayAggregateWithoutLaw_le_repaired`, `isApproxIndistinguishable_relayData`.

## Formalization notes

Theorem 4.2 (Equations (9)–(10)) omits the variance-inflation term
$\frac{d}{2}\log\frac{\zeta_j^\circ - r}{\zeta_j^\circ - r - \sigma_{ij}^2}$ when $\sigma_{ij} > 0$
(`relayIdentity_paper_counterexample`), and Appendix B uses the unconditional tail bound
$\Pr(\mathcal{E}^c) \le \delta'$ in place of $\Pr(\mathcal{E}^c \mid i \in \mathcal{R}_j)$,
which is parameterized here by an explicit conditional bad-event mass bound `δ_bad`.
-/

public section

namespace Papers.arxiv_2406_03766

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators NNReal ENNReal

/-! ### Subset participation weights and relay aggregate channel laws -/

/-- Bernoulli product weight $\prod_{k \in A} q_k \prod_{k \in S \setminus A} (1 - q_k)$ of a
participating subset $A \subseteq S$. -/
@[expose] def subsetProb {n : ℕ} (S : Finset (Fin n)) (q : Fin n → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  (∏ k ∈ A, q k) * (∏ k ∈ S \ A, (1 - q k))

theorem subsetProb_def {n : ℕ} :
    (@subsetProb n : Finset (Fin n) → (Fin n → ℝ) → Finset (Fin n) → ℝ) =
      fun S q A ↦ (∏ k ∈ A, q k) * (∏ k ∈ S \ A, (1 - q k)) :=
  rfl

@[simp]
theorem subsetProb_apply {n : ℕ} (S : Finset (Fin n)) (q : Fin n → ℝ) (A : Finset (Fin n)) :
    subsetProb S q A = (∏ k ∈ A, q k) * (∏ k ∈ S \ A, (1 - q k)) :=
  rfl

theorem subsetProb_nonneg {n : ℕ} {S : Finset (Fin n)} {q : Fin n → ℝ}
    (hq0 : ∀ k ∈ S, 0 ≤ q k) (hq1 : ∀ k ∈ S, q k ≤ 1) {A : Finset (Fin n)} (hA : A ⊆ S) :
    0 ≤ subsetProb S q A := by
  rw [subsetProb_apply]
  refine mul_nonneg (Finset.prod_nonneg fun k hk ↦ hq0 k (hA hk)) ?_
  exact Finset.prod_nonneg fun k hk ↦ sub_nonneg.mpr (hq1 k (Finset.mem_sdiff.mp hk).1)

/-- Total probability identity $\sum_{A \subseteq S} \mathrm{subsetProb}(S, q, A) = 1$. -/
theorem sum_powerset_subsetProb {n : ℕ} (S : Finset (Fin n)) (q : Fin n → ℝ) :
    ∑ A ∈ S.powerset, subsetProb S q A = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [subsetProb_apply]
  | @insert a S' ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hmap :
          ∑ A ∈ S'.powerset.image (insert a), subsetProb (insert a S') q A =
            q a * ∑ A ∈ S'.powerset, subsetProb S' q A := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun A hA ↦ ?_
          have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
          have hsdiff : insert a S' \ insert a A = S' \ A := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ h2 (.inl h)), fun hxA ↦ h2 (.inr hxA)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨.inr h1, fun hx ↦ hx.elim (fun h ↦ ha (h ▸ h1)) h2⟩⟩
          rw [subsetProb_apply, subsetProb_apply, Finset.prod_insert haA, hsdiff]
          ring
        · intro A hA B hB hAB
          have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
          have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
          have her := congrArg (fun T ↦ T.erase a) hAB
          simpa [Finset.erase_insert haA, Finset.erase_insert haB] using her
      have hrest :
          ∑ A ∈ S'.powerset, subsetProb (insert a S') q A =
            (1 - q a) * ∑ A ∈ S'.powerset, subsetProb S' q A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
        have hsdiff : insert a S' \ A = insert a (S' \ A) := Finset.insert_sdiff_of_notMem _ haA
        have haSA : a ∉ S' \ A := fun h ↦ ha (Finset.mem_sdiff.mp h).1
        rw [subsetProb_apply, subsetProb_apply, hsdiff, Finset.prod_insert haSA]
        ring
      rw [hmap, hrest, ih]; ring
    · rw [Finset.disjoint_left]
      rintro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))

/-- Marginal inclusion identity: for $i \in S$,
$\sum_{A \subseteq S,\, i \in A} \mathrm{subsetProb}(S, q, A) = q_i$. -/
theorem sum_powerset_mem_subsetProb {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (q : Fin n → ℝ) :
    (∑ A ∈ S.powerset with i ∈ A, subsetProb S q A) = q i := by
  have hS : insert i (S.erase i) = S := Finset.insert_erase hi
  have hiS' : i ∉ S.erase i := Finset.notMem_erase i S
  have hbij : (S.powerset.filter (fun A ↦ i ∈ A)) = (S.erase i).powerset.image (insert i) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hAS, hiA⟩
      refine ⟨A.erase i, ?_, Finset.insert_erase hiA⟩
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxi, hxA⟩
      exact Finset.mem_erase.mpr ⟨hxi, hAS hxA⟩
    · rintro ⟨B, hBS, rfl⟩
      refine ⟨?_, Finset.mem_insert_self i B⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact hi
      · exact (Finset.mem_erase.mp (hBS hxB)).2
  rw [hbij, Finset.sum_image]
  · have hsum :
        ∑ B ∈ (S.erase i).powerset, subsetProb S q (insert i B) =
          q i * ∑ B ∈ (S.erase i).powerset, subsetProb (S.erase i) q B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hiB : i ∉ B := fun h ↦ hiS' (Finset.mem_powerset.mp hB h)
      have hsdiff : S \ insert i B = (S.erase i) \ B := by
        rw [← hS]
        ext x; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto
      rw [subsetProb_apply, subsetProb_apply, Finset.prod_insert hiB, hsdiff]
      ring
    rw [hsum, sum_powerset_subsetProb, mul_one]
  · intro A hA B hB hAB
    have hiA : i ∉ A := fun h ↦ hiS' (Finset.mem_powerset.mp hA h)
    have hiB : i ∉ B := fun h ↦ hiS' (Finset.mem_powerset.mp hB h)
    have h1 := congrArg (fun T ↦ T.erase i) hAB
    simpa [Finset.erase_insert hiA, Finset.erase_insert hiB] using h1

/-- Marginal exclusion identity: for $i \in S$,
$\sum_{A \subseteq S,\, i \notin A} \mathrm{subsetProb}(S, q, A) = 1 - q_i$. -/
theorem sum_powerset_notMem_subsetProb {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (q : Fin n → ℝ) :
    (∑ A ∈ S.powerset with i ∉ A, subsetProb S q A) = 1 - q i := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S.powerset (fun A ↦ i ∈ A) (subsetProb S q)
  rw [sum_powerset_subsetProb, sum_powerset_mem_subsetProb hi] at hsplit
  linarith

/-- Distribution of the neighbor aggregate $\underline{\tilde{x}}_j = \sum_{k \ne j}
\tau_{kj}(\alpha_{kj} x_k + n_{kj})$ at relay $j$. -/
@[expose] noncomputable def relayAggregateLaw {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ s ∈ (Finset.univ.erase j).powerset,
    ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
      gaussianIso (∑ k ∈ s, A k j • x k) (Real.sqrt (∑ k ∈ s, σ k j ^ 2))

theorem relayAggregateLaw_def {n d : ℕ} :
    (@relayAggregateLaw n d : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n →
      Measure (EuclideanSpace ℝ (Fin d))) =
      fun p A σ x j ↦
        ∑ s ∈ (Finset.univ.erase j).powerset,
          ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
            gaussianIso (∑ k ∈ s, A k j • x k) (Real.sqrt (∑ k ∈ s, σ k j ^ 2)) :=
  rfl

@[simp]
theorem relayAggregateLaw_apply {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    relayAggregateLaw p A σ x j =
      ∑ s ∈ (Finset.univ.erase j).powerset,
        ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
          gaussianIso (∑ k ∈ s, A k j • x k) (Real.sqrt (∑ k ∈ s, σ k j ^ 2)) :=
  rfl

/-- Distribution of the leave-one-out neighbor aggregate $\underline{\tilde{x}}_j^{(-i)} =
\sum_{k \notin \{i, j\}} \tau_{kj}(\alpha_{kj} x_k + n_{kj})$ at relay $j$. -/
@[expose] noncomputable def relayAggregateWithoutLaw {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ s ∈ (Finset.univ.erase j).powerset,
    ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
      gaussianIso (∑ k ∈ s.erase i, A k j • x k) (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2))

theorem relayAggregateWithoutLaw_def {n d : ℕ} :
    (@relayAggregateWithoutLaw n d : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n →
      Measure (EuclideanSpace ℝ (Fin d))) =
      fun p A σ x j i ↦
        ∑ s ∈ (Finset.univ.erase j).powerset,
          ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
            gaussianIso (∑ k ∈ s.erase i, A k j • x k)
              (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2)) :=
  rfl

@[simp]
theorem relayAggregateWithoutLaw_apply {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    relayAggregateWithoutLaw p A σ x j i =
      ∑ s ∈ (Finset.univ.erase j).powerset,
        ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
          gaussianIso (∑ k ∈ s.erase i, A k j • x k)
            (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2)) :=
  rfl

/-! ### Central privacy at a relay: node identity & local data (Theorems 4.2 & 4.3) -/

/-- Literal node-identity privacy parameter $\epsilon_{ij}^{(p)}$ from Equation (9) of
`arXiv:2406.03766v1`. -/
@[expose] noncomputable def relayIdentityEpsilon (R p_ij α_ij zeta0 r δ_p : ℝ) : ℝ :=
  if 0 < p_ij then
    Real.sqrt (2 * Real.log (1.25 / δ_p)) * (α_ij * R / Real.sqrt (zeta0 - r))
  else 0

@[simp]
theorem relayIdentityEpsilon_apply (R p_ij α_ij zeta0 r δ_p : ℝ) :
    relayIdentityEpsilon R p_ij α_ij zeta0 r δ_p =
      if 0 < p_ij then
        Real.sqrt (2 * Real.log (1.25 / δ_p)) * (α_ij * R / Real.sqrt (zeta0 - r))
      else 0 :=
  rfl

/-- Repaired node-identity privacy parameter $\epsilon_{ij}^{(p,\mathrm{rep})}$ accounting for
the variance reduction $\zeta_j \mapsto \zeta_j - \sigma_{ij}^2$ when node $i$ is removed. -/
@[expose] noncomputable def relayIdentityEpsilonRepaired (d : ℕ)
    (R p_ij α_ij σ_ij zeta0 r δ_p : ℝ) : ℝ :=
  if 0 < p_ij then
    relayIdentityEpsilon R p_ij α_ij zeta0 r δ_p +
      ((d : ℝ) / 2) * Real.log ((zeta0 - r) / (zeta0 - r - σ_ij ^ 2))
  else 0

@[simp]
theorem relayIdentityEpsilonRepaired_apply (d : ℕ) (R p_ij α_ij σ_ij zeta0 r δ_p : ℝ) :
    relayIdentityEpsilonRepaired d R p_ij α_ij σ_ij zeta0 r δ_p =
      if 0 < p_ij then
        relayIdentityEpsilon R p_ij α_ij zeta0 r δ_p +
          ((d : ℝ) / 2) * Real.log ((zeta0 - r) / (zeta0 - r - σ_ij ^ 2))
      else 0 :=
  rfl

/-- When $\sigma_{ij} = 0$, `relayIdentityEpsilonRepaired` reduces identically to
`relayIdentityEpsilon`. -/
theorem relayIdentityEpsilonRepaired_eq_of_sigma_eq_zero (d : ℕ) (R p_ij α_ij zeta0 r δ_p : ℝ) :
    relayIdentityEpsilonRepaired d R p_ij α_ij 0 zeta0 r δ_p =
      relayIdentityEpsilon R p_ij α_ij zeta0 r δ_p := by
  rw [relayIdentityEpsilonRepaired_apply, relayIdentityEpsilon_apply]
  split_ifs with hp
  · by_cases hzr : zeta0 - r = 0
    · simp [hzr]
    · have hdiv : (zeta0 - r) / (zeta0 - r - 0 ^ 2) = 1 := by
        rw [sq, mul_zero, sub_zero, div_self hzr]
      rw [hdiv, Real.log_one, mul_zero, add_zero]
  · rfl

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (T : Finset β) (μ : β → Measure α) (E : Set α) :
    (∑ b ∈ T, μ b) E = ∑ b ∈ T, μ b E := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma relayAggregateLaw_real_apply {n d : ℕ} {j : Fin n} {p : Fin n → ℝ}
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k) (hp1 : ∀ k ∈ Finset.univ.erase j, p k ≤ 1)
    (A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    (∑ s ∈ (Finset.univ.erase j).powerset,
        ENNReal.ofReal (subsetProb (Finset.univ.erase j) p s) •
          gaussianIso (∑ k ∈ s, A k j • x k) (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E =
      ∑ s ∈ (Finset.univ.erase j).powerset,
        subsetProb (Finset.univ.erase j) p s *
          (gaussianIso (∑ k ∈ s, A k j • x k) (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E := by
  rw [measureReal_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E))]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hnn := subsetProb_nonneg hp0 hp1 (Finset.mem_powerset.mp hs)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, measureReal_def]

private lemma relayAggregateWithoutLaw_real_apply {n d : ℕ} {j : Fin n} {p : Fin n → ℝ}
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k) (hp1 : ∀ k ∈ Finset.univ.erase j, p k ≤ 1)
    (A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    (∑ s ∈ (Finset.univ.erase j).powerset,
        ENNReal.ofReal (subsetProb (Finset.univ.erase j) p s) •
          gaussianIso (∑ k ∈ s.erase i, A k j • x k)
            (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2))).real E =
      ∑ s ∈ (Finset.univ.erase j).powerset,
        subsetProb (Finset.univ.erase j) p s *
          (gaussianIso (∑ k ∈ s.erase i, A k j • x k)
            (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2))).real E := by
  rw [measureReal_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E))]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hnn := subsetProb_nonneg hp0 hp1 (Finset.mem_powerset.mp hs)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, measureReal_def]

/-- **Theorem 4.2 (`thm:central_privacy_node_identity_protection`, repaired)**:
given $x_i \in \mathbb{B}_d(R)$ ($R > 0$), $\alpha_{ij} \ge 0$, $\zeta_j^\circ =
\sum_{k \ne j} p_{kj}\sigma_{kj}^2$, $r > 0$ with $\zeta_j^\circ - r > \sigma_{ij}^2$,
$\delta_p \in (0, 1]$, $\epsilon_{ij}^{(p)} \le 1$, and conditional concentration slack
$\sum_{A \ni i,\, |\zeta_j(A) - \zeta_j^\circ| > r} \mathrm{subsetProb}(A) \le
\delta_{\mathrm{bad}}$, every measurable event $\mathcal{S} \subseteq \mathbb{R}^d$ satisfies
$\Pr(\underline{\tilde{x}}_j^{(-i)} \in \mathcal{S}) \le
\exp(\epsilon_{ij}^{(p,\mathrm{rep})}) \Pr(\underline{\tilde{x}}_j \in \mathcal{S}) +
p_{ij}\delta_p + \delta_{\mathrm{bad}}$. -/
theorem measureReal_relayAggregateWithoutLaw_le_repaired {n d : ℕ} {i j : Fin n} (hij : i ≠ j)
    {R : ℝ} (hR : 0 < R) (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hxi : ‖x i‖ ≤ R)
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (hAij : 0 ≤ A i j) {r δ_p δ_bad : ℝ}
    (hres : σ i j ^ 2 < (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) - r)
    (hδp0 : 0 < δ_p) (hδp1 : δ_p ≤ 1) (hδbad : 0 ≤ δ_bad)
    (hconc : (∑ s ∈ (Finset.univ.erase j).powerset with
        i ∈ s ∧ r < |(∑ k ∈ s, σ k j ^ 2) - (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2)|,
      subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) ≤ δ_bad)
    (hε1 : relayIdentityEpsilon R (p i j) (A i j)
      (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) r δ_p ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (relayAggregateWithoutLaw p A σ x j i).real E ≤
      Real.exp (relayIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) r δ_p) *
        (relayAggregateLaw p A σ x j).real E + (p i j * δ_p + δ_bad) := by
  set S := Finset.univ.erase j
  have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  set zeta0 : ℝ := ∑ k ∈ S, p k j * σ k j ^ 2
  set v_low : ℝ := zeta0 - r
  have hv_low_pos : 0 < v_low := lt_of_le_of_lt (sq_nonneg _) hres
  have hv_rem_pos : 0 < v_low - σ i j ^ 2 := sub_pos.mpr hres
  rw [relayAggregateWithoutLaw_apply, relayAggregateLaw_apply,
    relayAggregateWithoutLaw_real_apply hp0 hp1, relayAggregateLaw_real_apply hp0 hp1]
  rcases eq_or_lt_of_le (hp0 i hiS) with hp_zero | hp_pos
  · have heps0 : relayIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j) zeta0 r δ_p = 0 := by
      simp [relayIdentityEpsilonRepaired_apply, ← hp_zero]
    rw [heps0, Real.exp_zero, one_mul, ← hp_zero, zero_mul, zero_add]
    have hle : ∀ s ∈ S.powerset,
        subsetProb S (fun k ↦ p k j) s *
          (gaussianIso (∑ k ∈ s.erase i, A k j • x k)
            (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2))).real E ≤
        subsetProb S (fun k ↦ p k j) s *
          (gaussianIso (∑ k ∈ s, A k j • x k) (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E := by
      intro s hs
      by_cases his : i ∈ s
      · have hprob0 : subsetProb S (fun k ↦ p k j) s = 0 := by
          rw [subsetProb_apply, Finset.prod_eq_zero his hp_zero.symm, zero_mul]
        rw [hprob0]; simp
      · rw [Finset.erase_eq_of_notMem his]
    linarith [Finset.sum_le_sum hle]
  · set eps0 : ℝ := relayIdentityEpsilon R (p i j) (A i j) zeta0 r δ_p
    set epsRep : ℝ := relayIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j) zeta0 r δ_p
    have heps0_eq : eps0 =
        Real.sqrt (2 * Real.log (1.25 / δ_p)) * (A i j * R / Real.sqrt v_low) :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos)
    have hepsRep_eq : epsRep = eps0 + ((d : ℝ) / 2) * Real.log (v_low / (v_low - σ i j ^ 2)) :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos)
    have heps0_nn : 0 ≤ eps0 := by
      rw [heps0_eq]
      exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    have hratio_ge1 : 1 ≤ v_low / (v_low - σ i j ^ 2) :=
      (one_le_div hv_rem_pos).mpr (by linarith [sq_nonneg (σ i j)])
    have hepsRep_ge : eps0 ≤ epsRep := by
      rw [hepsRep_eq]
      have : 0 ≤ ((d : ℝ) / 2) * Real.log (v_low / (v_low - σ i j ^ 2)) :=
        mul_nonneg (by positivity) (Real.log_nonneg hratio_ge1)
      linarith
    have hexp_ge1 : 1 ≤ Real.exp epsRep := Real.one_le_exp (heps0_nn.trans hepsRep_ge)
    set goodPred : Finset (Fin n) → Prop :=
      fun s ↦ i ∈ s ∧ |(∑ k ∈ s, σ k j ^ 2) - zeta0| ≤ r
    set badPred : Finset (Fin n) → Prop :=
      fun s ↦ i ∈ s ∧ r < |(∑ k ∈ s, σ k j ^ 2) - zeta0|
    have hgood_bound : ∀ s ∈ S.powerset, goodPred s →
        (gaussianIso (∑ k ∈ s.erase i, A k j • x k)
          (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2))).real E ≤
        Real.exp epsRep *
          (gaussianIso (∑ k ∈ s, A k j • x k) (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E + δ_p := by
      intro s _ ⟨his, hconc_s⟩
      have hzeta_ge : v_low ≤ ∑ k ∈ s, σ k j ^ 2 := by
        have h1 := (abs_le.mp hconc_s).1
        linarith
      have hsum_split : ∑ k ∈ s, σ k j ^ 2 = (∑ k ∈ s.erase i, σ k j ^ 2) + σ i j ^ 2 := by
        rw [← Finset.add_sum_erase s _ his, add_comm]
      set v2 : ℝ := ∑ k ∈ s, σ k j ^ 2
      set v1 : ℝ := ∑ k ∈ s.erase i, σ k j ^ 2
      have hv2_pos : 0 < v2 := lt_of_lt_of_le hv_low_pos hzeta_ge
      have hv1_pos : 0 < v1 := by linarith
      set σ1 : ℝ := Real.sqrt v1
      set σ2 : ℝ := Real.sqrt v2
      have hσ1_pos : 0 < σ1 := Real.sqrt_pos.mpr hv1_pos
      have hσ2_pos : 0 < σ2 := Real.sqrt_pos.mpr hv2_pos
      have hσ12 : σ1 ≤ σ2 := Real.sqrt_le_sqrt (by have := sq_nonneg (σ i j); linarith)
      have hexp_mono : eps0 + (d : ℝ) * Real.log (σ2 / σ1) ≤ epsRep := by
        rw [hepsRep_eq]
        have hlog_eq : (d : ℝ) * Real.log (σ2 / σ1) = ((d : ℝ) / 2) * Real.log (v2 / v1) := by
          have hsq_div : (σ2 / σ1) ^ 2 = v2 / v1 := by
            rw [div_pow, Real.sq_sqrt hv2_pos.le, Real.sq_sqrt hv1_pos.le]
          have hlog2 : Real.log (v2 / v1) = 2 * Real.log (σ2 / σ1) := by
            rw [← hsq_div, Real.log_pow]; norm_num
          rw [hlog2]; ring
        have hquot_le : v2 / v1 ≤ v_low / (v_low - σ i j ^ 2) := by
          rw [div_le_div_iff₀ hv1_pos hv_rem_pos]
          have hv21 : v2 = v1 + σ i j ^ 2 := hsum_split
          nlinarith [sq_nonneg (σ i j)]
        rw [hlog_eq]
        gcongr
      rcases eq_or_lt_of_le hAij with hA0 | hA_pos
      · have hmean_eq : (∑ k ∈ s.erase i, A k j • x k) = ∑ k ∈ s, A k j • x k := by
          rw [← Finset.add_sum_erase s _ his, ← hA0, zero_smul, zero_add]
        rw [hmean_eq]
        have hvar_ratio := measureReal_gaussianIso_le_pow_mul_of_le
          (∑ k ∈ s, A k j • x k) hσ1_pos hσ12 hE
        have hpow_eq : (σ2 / σ1) ^ d = Real.exp ((d : ℝ) * Real.log (σ2 / σ1)) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hσ2_pos hσ1_pos), Real.rpow_natCast]
        have heps0_zero : eps0 = 0 := by simp [heps0_eq, ← hA0]
        have hpow_le : (σ2 / σ1) ^ d ≤ Real.exp epsRep := by
          rw [hpow_eq]; exact Real.exp_le_exp.mpr (by linarith)
        calc
          (gaussianIso (∑ k ∈ s, A k j • x k) σ1).real E
              ≤ (σ2 / σ1) ^ d * (gaussianIso (∑ k ∈ s, A k j • x k) σ2).real E := hvar_ratio
          _ ≤ Real.exp epsRep * (gaussianIso (∑ k ∈ s, A k j • x k) σ2).real E + δ_p := by
                have hnn : 0 ≤ (gaussianIso (∑ k ∈ s, A k j • x k) σ2).real E := measureReal_nonneg
                nlinarith
      · have hlog_pos : 0 < 2 * Real.log (1.25 / δ_p) :=
          mul_pos (by norm_num) (Real.log_pos ((one_lt_div hδp0).mpr (by linarith)))
        set κ : ℝ := Real.sqrt (2 * Real.log (1.25 / δ_p))
        have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlog_pos
        have hκ_sq : 2 * Real.log (1.25 / δ_p) ≤ κ ^ 2 := by
          simp only [κ, Real.sq_sqrt hlog_pos.le, le_rfl]
        set Δ : ℝ := A i j * R
        have hΔ_pos : 0 < Δ := mul_pos hA_pos hR
        have heps0_pos : 0 < eps0 := by
          rw [heps0_eq]; exact mul_pos hκ_pos (div_pos hΔ_pos (Real.sqrt_pos.mpr hv_low_pos))
        have hμ_diff : ‖(∑ k ∈ s.erase i, A k j • x k) - (∑ k ∈ s, A k j • x k)‖ ≤ Δ := by
          rw [← Finset.add_sum_erase s _ his, sub_add_cancel_right, norm_neg,
            norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos]
          exact mul_le_mul_of_nonneg_left hxi hA_pos.le
        have hσ2_ge : κ * Δ / eps0 ≤ σ2 := by
          have h1 : κ * Δ / eps0 = Real.sqrt v_low := by
            rw [heps0_eq]; field_simp [hκ_pos.ne', hΔ_pos.ne', (Real.sqrt_pos.mpr hv_low_pos).ne']
          rw [h1]; exact Real.sqrt_le_sqrt hzeta_ge
        have hvs := measureReal_gaussianIso_varShift_le hσ1_pos hσ12 hμ_diff hΔ_pos
          heps0_pos hε1 hδp0 hκ_pos hκ_sq hσ2_ge hE
        have hexp_le : Real.exp (eps0 + (d : ℝ) * Real.log (σ2 / σ1)) ≤ Real.exp epsRep :=
          Real.exp_le_exp.mpr hexp_mono
        have hnn : 0 ≤ (gaussianIso (∑ k ∈ s, A k j • x k) σ2).real E := measureReal_nonneg
        nlinarith
    have hterm : ∀ s ∈ S.powerset,
        subsetProb S (fun k ↦ p k j) s *
          (gaussianIso (∑ k ∈ s.erase i, A k j • x k)
            (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2))).real E ≤
        Real.exp epsRep *
          (subsetProb S (fun k ↦ p k j) s *
            (gaussianIso (∑ k ∈ s, A k j • x k) (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) +
          (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_p
           else if badPred s then subsetProb S (fun k ↦ p k j) s else 0) := by
      intro s hs
      have hprob_nn := subsetProb_nonneg hp0 hp1 (Finset.mem_powerset.mp hs)
      by_cases his : i ∈ s
      · by_cases hconc_s : |(∑ k ∈ s, σ k j ^ 2) - zeta0| ≤ r
        · have hg : goodPred s := ⟨his, hconc_s⟩
          simp only [hg, ↓reduceIte]
          have hb := mul_le_mul_of_nonneg_left (hgood_bound s hs hg) hprob_nn
          linarith
        · push Not at hconc_s
          have hb_pred : badPred s := ⟨his, hconc_s⟩
          have hng : ¬ goodPred s := fun h ↦ not_lt_of_ge h.2 hconc_s
          simp only [hng, hb_pred, ↓reduceIte]
          have hm1 : (gaussianIso (∑ k ∈ s.erase i, A k j • x k)
              (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2))).real E ≤ 1 :=
            (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
          have hrhs_nn : 0 ≤ Real.exp epsRep * (subsetProb S (fun k ↦ p k j) s *
              (gaussianIso (∑ k ∈ s, A k j • x k)
                (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) := by
            have := measureReal_nonneg (μ := gaussianIso (∑ k ∈ s, A k j • x k)
              (Real.sqrt (∑ k ∈ s, σ k j ^ 2))) (s := E)
            positivity
          nlinarith
      · have hng : ¬ goodPred s := fun h ↦ his h.1
        have hnb : ¬ badPred s := fun h ↦ his h.1
        simp only [hng, hnb, ↓reduceIte, Finset.erase_eq_of_notMem his]
        have hnn : 0 ≤ subsetProb S (fun k ↦ p k j) s *
            (gaussianIso (∑ k ∈ s, A k j • x k)
              (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E :=
          mul_nonneg hprob_nn measureReal_nonneg
        nlinarith
    have hsum_slack :
        (∑ s ∈ S.powerset,
          (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_p
           else if badPred s then subsetProb S (fun k ↦ p k j) s else 0)) ≤
          p i j * δ_p + δ_bad := by
      have hpt : ∀ s ∈ S.powerset,
          (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_p
           else if badPred s then subsetProb S (fun k ↦ p k j) s else 0) ≤
          (if i ∈ s then subsetProb S (fun k ↦ p k j) s * δ_p else 0) +
            (if badPred s then subsetProb S (fun k ↦ p k j) s else 0) := by
        intro s hs
        have hprob_nn := subsetProb_nonneg hp0 hp1 (Finset.mem_powerset.mp hs)
        by_cases hg : goodPred s
        · have hnb : ¬ badPred s := fun h ↦ not_lt_of_ge hg.2 h.2
          simp [hg, hg.1, hnb]
        · by_cases hb : badPred s
          · simp only [hg, hb, hb.1, ↓reduceIte, le_add_iff_nonneg_left]
            exact mul_nonneg hprob_nn hδp0.le
          · by_cases hi_mem : i ∈ s
            · simp only [hg, hb, hi_mem, ↓reduceIte, le_add_iff_nonneg_left]
              exact mul_nonneg hprob_nn hδp0.le
            · simp [hg, hb, hi_mem]
      have h1 : (∑ s ∈ S.powerset,
          if i ∈ s then subsetProb S (fun k ↦ p k j) s * δ_p else 0) = p i j * δ_p := by
        rw [← Finset.sum_filter, ← Finset.sum_mul, sum_powerset_mem_subsetProb hiS]
      have h2 : (∑ s ∈ S.powerset,
          if badPred s then subsetProb S (fun k ↦ p k j) s else 0) ≤ δ_bad := by
        rw [← Finset.sum_filter]; exact hconc
      calc
        ∑ s ∈ S.powerset,
            (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_p
             else if badPred s then subsetProb S (fun k ↦ p k j) s else 0)
            ≤ ∑ s ∈ S.powerset,
                ((if i ∈ s then subsetProb S (fun k ↦ p k j) s * δ_p else 0) +
                  (if badPred s then subsetProb S (fun k ↦ p k j) s else 0)) :=
              Finset.sum_le_sum hpt
        _ = (∑ s ∈ S.powerset, if i ∈ s then subsetProb S (fun k ↦ p k j) s * δ_p else 0) +
              (∑ s ∈ S.powerset, if badPred s then subsetProb S (fun k ↦ p k j) s else 0) :=
              Finset.sum_add_distrib
        _ ≤ p i j * δ_p + δ_bad := by linarith
    calc
      ∑ s ∈ S.powerset,
          subsetProb S (fun k ↦ p k j) s *
            (gaussianIso (∑ k ∈ s.erase i, A k j • x k)
              (Real.sqrt (∑ k ∈ s.erase i, σ k j ^ 2))).real E
          ≤ ∑ s ∈ S.powerset,
              (Real.exp epsRep *
                (subsetProb S (fun k ↦ p k j) s *
                  (gaussianIso (∑ k ∈ s, A k j • x k)
                    (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) +
                (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_p
                 else if badPred s then subsetProb S (fun k ↦ p k j) s else 0)) :=
            Finset.sum_le_sum hterm
      _ = Real.exp epsRep *
            (∑ s ∈ S.powerset, subsetProb S (fun k ↦ p k j) s *
              (gaussianIso (∑ k ∈ s, A k j • x k)
                (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) +
            ∑ s ∈ S.powerset,
              (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_p
               else if badPred s then subsetProb S (fun k ↦ p k j) s else 0) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ Real.exp epsRep *
            (∑ s ∈ S.powerset, subsetProb S (fun k ↦ p k j) s *
              (gaussianIso (∑ k ∈ s, A k j • x k)
                (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) + (p i j * δ_p + δ_bad) := by
            linarith

/-- Counterexample showing that Theorem 4.2 (`thm:central_privacy_node_identity_protection`) fails
when $\sigma_{ij} > 0$ without the variance-shift logarithmic term: for $n = 2$, $d = 1$,
$p_{0,1} = 1$, $\alpha_{0,1} = 0$, $\sigma_{0,1} = 1$, $r = 1/2$, $\delta' = 1/4$, $\delta_p = 1/4$,
the literal parameter $\epsilon_{0,1}^{(p)} = 0$, while on $\mathcal{S} = \{0\}$ we have
$\Pr(\underline{\tilde{x}}_1^{(-0)} \in \{0\}) = 1 > e^0 \cdot 0 + 1 \cdot (1/4 + 1/4) = 1/2$. -/
theorem relayIdentity_paper_counterexample :
    let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let A : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let σ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    MeasurableSet E ∧
    relayIdentityEpsilon 1 (p 0 1) (A 0 1)
      (∑ k ∈ Finset.univ.erase (1 : Fin 2), p k 1 * σ k 1 ^ 2) (1 / 2) (1 / 4) = 0 ∧
    (relayAggregateWithoutLaw p A σ x 1 0).real E = 1 ∧
    (relayAggregateLaw p A σ x 1).real E = 0 ∧
    Real.exp (relayIdentityEpsilon 1 (p 0 1) (A 0 1)
        (∑ k ∈ Finset.univ.erase (1 : Fin 2), p k 1 * σ k 1 ^ 2) (1 / 2) (1 / 4)) *
      (relayAggregateLaw p A σ x 1).real E + p 0 1 * (1 / 4 + 1 / 4) <
      (relayAggregateWithoutLaw p A σ x 1 0).real E := by
  intro p A σ x E
  have hE : MeasurableSet E := measurableSet_singleton 0
  have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hpow : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
  have heps : relayIdentityEpsilon 1 (p 0 1) (A 0 1)
      (∑ k ∈ Finset.univ.erase (1 : Fin 2), p k 1 * σ k 1 ^ 2) (1 / 2) (1 / 4) = 0 := by
    simp [relayIdentityEpsilon_apply, p, A]
  have hw_out : (relayAggregateWithoutLaw p A σ x 1 0).real E = 1 := by
    rw [relayAggregateWithoutLaw_apply,
      relayAggregateWithoutLaw_real_apply (j := (1 : Fin 2))
        (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num),
      herase, hpow, Finset.sum_pair (by decide)]
    simp [subsetProb_apply, p, σ, x, E]
  have hw_in : (relayAggregateLaw p A σ x 1).real E = 0 := by
    rw [relayAggregateLaw_apply,
      relayAggregateLaw_real_apply (j := (1 : Fin 2))
        (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num),
      herase, hpow, Finset.sum_pair (by decide)]
    have hdens := gaussianIso_eq_withDensity
      (0 : EuclideanSpace ℝ (Fin 1)) (by norm_num : (0 : ℝ) < 1)
    have hstd : (stdGaussian (EuclideanSpace ℝ (Fin 1))).real E = 0 := by
      have hzero_meas : (gaussianIso (0 : EuclideanSpace ℝ (Fin 1)) 1).real E = 0 := by
        rw [hdens, measureReal_def, withDensity_apply _ hE]
        simp [E]
      simpa [gaussianIso_zero_std] using hzero_meas
    simp [subsetProb_apply, p, σ, x, E, hstd]
  refine ⟨hE, heps, hw_out, hw_in, ?_⟩
  rw [heps, hw_out, hw_in]
  simp only [p]
  norm_num

/-- Local-data central privacy parameter $\epsilon_{ij}^{(d)}$ from Equation (11) of
`arXiv:2406.03766v1`. -/
@[expose] noncomputable def relayDataEpsilon (R p_ij α_ij zeta0 r δ_d : ℝ) : ℝ :=
  if 0 < p_ij then
    2 * Real.sqrt (2 * Real.log (1.25 / δ_d)) * (α_ij * R / Real.sqrt (zeta0 - r))
  else 0

@[simp]
theorem relayDataEpsilon_apply (R p_ij α_ij zeta0 r δ_d : ℝ) :
    relayDataEpsilon R p_ij α_ij zeta0 r δ_d =
      if 0 < p_ij then
        2 * Real.sqrt (2 * Real.log (1.25 / δ_d)) * (α_ij * R / Real.sqrt (zeta0 - r))
      else 0 :=
  rfl

/-- **Theorem 4.3 (`thm:central_privacy_node_dataset_protection`)**:
perturbing node $i$'s local vector from $u \in \mathbb{B}_d(R)$ to $u' \in \mathbb{B}_d(R)$
leaves the conditional noise variance $\zeta_j$ unchanged, so `relayAggregateLaw` satisfies
$(\epsilon_{ij}^{(d)}, p_{ij}\delta_d + \delta_{\mathrm{bad}})$-indistinguishability verbatim. -/
theorem isApproxIndistinguishable_relayData {n d : ℕ} {i j : Fin n} (hij : i ≠ j)
    {R : ℝ} (hR : 0 < R) (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {u u' : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R)
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (hAij : 0 ≤ A i j) {r δ_d δ_bad : ℝ}
    (hres : 0 < (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) - r)
    (hδd0 : 0 < δ_d) (hδd1 : δ_d ≤ 1) (hδbad : 0 ≤ δ_bad)
    (hconc : (∑ s ∈ (Finset.univ.erase j).powerset with
        i ∈ s ∧ r < |(∑ k ∈ s, σ k j ^ 2) - (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2)|,
      subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) ≤ δ_bad)
    (hε1 : relayDataEpsilon R (p i j) (A i j)
      (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) r δ_d ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (relayAggregateLaw p A σ (Function.update x i u) j).real E ≤
      Real.exp (relayDataEpsilon R (p i j) (A i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) r δ_d) *
        (relayAggregateLaw p A σ (Function.update x i u') j).real E +
        (p i j * δ_d + δ_bad) := by
  set S := Finset.univ.erase j
  have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  set zeta0 : ℝ := ∑ k ∈ S, p k j * σ k j ^ 2
  set v_low : ℝ := zeta0 - r
  rw [relayAggregateLaw_apply, relayAggregateLaw_apply,
    relayAggregateLaw_real_apply hp0 hp1, relayAggregateLaw_real_apply hp0 hp1]
  rcases eq_or_lt_of_le (hp0 i hiS) with hp_zero | hp_pos
  · have heps0 : relayDataEpsilon R (p i j) (A i j) zeta0 r δ_d = 0 := by
      simp [relayDataEpsilon_apply, ← hp_zero]
    rw [heps0, Real.exp_zero, one_mul, ← hp_zero, zero_mul, zero_add]
    have hle : ∀ s ∈ S.powerset,
        subsetProb S (fun k ↦ p k j) s *
          (gaussianIso (∑ k ∈ s, A k j • Function.update x i u k)
            (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E ≤
        subsetProb S (fun k ↦ p k j) s *
          (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
            (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E := by
      intro s hs
      by_cases his : i ∈ s
      · have hprob0 : subsetProb S (fun k ↦ p k j) s = 0 := by
          rw [subsetProb_apply, Finset.prod_eq_zero his hp_zero.symm, zero_mul]
        rw [hprob0]; simp
      · have hsum_eq : (∑ k ∈ s, A k j • Function.update x i u k) =
            ∑ k ∈ s, A k j • Function.update x i u' k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hki : k ≠ i := fun h ↦ his (h ▸ hk)
            simp [Function.update_of_ne hki]
        rw [hsum_eq]
    linarith [Finset.sum_le_sum hle]
  · set epsD : ℝ := relayDataEpsilon R (p i j) (A i j) zeta0 r δ_d
    have hepsD_eq : epsD =
        2 * Real.sqrt (2 * Real.log (1.25 / δ_d)) * (A i j * R / Real.sqrt v_low) :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos)
    have hepsD_nn : 0 ≤ epsD := by
      rw [hepsD_eq]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    have hexp_ge1 : 1 ≤ Real.exp epsD := Real.one_le_exp hepsD_nn
    set goodPred : Finset (Fin n) → Prop :=
      fun s ↦ i ∈ s ∧ |(∑ k ∈ s, σ k j ^ 2) - zeta0| ≤ r
    set badPred : Finset (Fin n) → Prop :=
      fun s ↦ i ∈ s ∧ r < |(∑ k ∈ s, σ k j ^ 2) - zeta0|
    have hgood_bound : ∀ s ∈ S.powerset, goodPred s →
        (gaussianIso (∑ k ∈ s, A k j • Function.update x i u k)
          (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E ≤
        Real.exp epsD *
          (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
            (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E + δ_d := by
      intro s _ ⟨his, hconc_s⟩
      have hzeta_ge : v_low ≤ ∑ k ∈ s, σ k j ^ 2 := by
        have h1 := (abs_le.mp hconc_s).1
        linarith
      set σ_s : ℝ := Real.sqrt (∑ k ∈ s, σ k j ^ 2)
      have hσ_pos : 0 < σ_s := Real.sqrt_pos.mpr (lt_of_lt_of_le hres hzeta_ge)
      rcases eq_or_lt_of_le hAij with hA0 | hA_pos
      · have hmean_eq : (∑ k ∈ s, A k j • Function.update x i u k) =
            ∑ k ∈ s, A k j • Function.update x i u' k :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hki : k = i
            · subst hki; simp [← hA0]
            · simp [Function.update_of_ne hki]
        rw [hmean_eq]
        have hnn : 0 ≤ (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k) σ_s).real E :=
          measureReal_nonneg
        nlinarith
      · have hlog_pos : 0 < 2 * Real.log (1.25 / δ_d) :=
          mul_pos (by norm_num) (Real.log_pos ((one_lt_div hδd0).mpr (by linarith)))
        set κ : ℝ := Real.sqrt (2 * Real.log (1.25 / δ_d))
        have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlog_pos
        have hκ_sq : 2 * Real.log (1.25 / δ_d) ≤ κ ^ 2 := by
          simp only [κ, Real.sq_sqrt hlog_pos.le, le_rfl]
        set Δ : ℝ := 2 * A i j * R
        have hΔ_pos : 0 < Δ := by positivity
        have hepsD_pos : 0 < epsD := by
          rw [hepsD_eq]; exact mul_pos (mul_pos (by norm_num) hκ_pos)
            (div_pos (mul_pos hA_pos hR) (Real.sqrt_pos.mpr hres))
        have hμ_diff :
            ‖(∑ k ∈ s, A k j • Function.update x i u k) -
              (∑ k ∈ s, A k j • Function.update x i u' k)‖ ≤ Δ := by
          rw [← Finset.add_sum_erase s _ his, ← Finset.add_sum_erase s _ his]
          have hrest :
              ∑ k ∈ s.erase i, A k j • Function.update x i u k =
                ∑ k ∈ s.erase i, A k j • Function.update x i u' k :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [hrest, add_sub_add_right_eq_sub, Function.update_self, Function.update_self,
            ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos]
          have hdiff : ‖u - u'‖ ≤ 2 * R := by
            calc
              ‖u - u'‖ ≤ ‖u‖ + ‖u'‖ := norm_sub_le u u'
              _ ≤ R + R := add_le_add hu hu'
              _ = 2 * R := by ring
          calc
            A i j * ‖u - u'‖ ≤ A i j * (2 * R) := mul_le_mul_of_nonneg_left hdiff hA_pos.le
            _ = Δ := by simp only [Δ]; ring
        have hσ_ge : κ * Δ / epsD ≤ σ_s := by
          have h1 : κ * Δ / epsD = Real.sqrt v_low := by
            rw [hepsD_eq]; simp only [Δ]
            field_simp [hκ_pos.ne', hA_pos.ne', hR.ne', (Real.sqrt_pos.mpr hres).ne']
          rw [h1]; exact Real.sqrt_le_sqrt hzeta_ge
        have hgauss := isApproxIndistinguishable_gaussianIso hμ_diff hΔ_pos hepsD_pos hε1 hδd0
          hκ_pos hκ_sq hσ_ge
        exact (hgauss.approxIndistinguishableReal hE).1
    have hterm : ∀ s ∈ S.powerset,
        subsetProb S (fun k ↦ p k j) s *
          (gaussianIso (∑ k ∈ s, A k j • Function.update x i u k)
            (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E ≤
        Real.exp epsD *
          (subsetProb S (fun k ↦ p k j) s *
            (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
              (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) +
          (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_d
           else if badPred s then subsetProb S (fun k ↦ p k j) s else 0) := by
      intro s hs
      have hprob_nn := subsetProb_nonneg hp0 hp1 (Finset.mem_powerset.mp hs)
      by_cases his : i ∈ s
      · by_cases hconc_s : |(∑ k ∈ s, σ k j ^ 2) - zeta0| ≤ r
        · have hg : goodPred s := ⟨his, hconc_s⟩
          simp only [hg, ↓reduceIte]
          have hb := mul_le_mul_of_nonneg_left (hgood_bound s hs hg) hprob_nn
          linarith
        · push Not at hconc_s
          have hb_pred : badPred s := ⟨his, hconc_s⟩
          have hng : ¬ goodPred s := fun h ↦ not_lt_of_ge h.2 hconc_s
          simp only [hng, hb_pred, ↓reduceIte]
          have hm1 : (gaussianIso (∑ k ∈ s, A k j • Function.update x i u k)
              (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E ≤ 1 :=
            (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
          have hrhs_nn : 0 ≤ Real.exp epsD * (subsetProb S (fun k ↦ p k j) s *
              (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
                (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) := by
            have := measureReal_nonneg (μ := gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
              (Real.sqrt (∑ k ∈ s, σ k j ^ 2))) (s := E)
            positivity
          nlinarith
      · have hng : ¬ goodPred s := fun h ↦ his h.1
        have hnb : ¬ badPred s := fun h ↦ his h.1
        simp only [hng, hnb, ↓reduceIte]
        have hsum_eq : (∑ k ∈ s, A k j • Function.update x i u k) =
            ∑ k ∈ s, A k j • Function.update x i u' k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hki : k ≠ i := fun h ↦ his (h ▸ hk)
            simp [Function.update_of_ne hki]
        rw [hsum_eq]
        have hnn : 0 ≤ subsetProb S (fun k ↦ p k j) s *
            (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
              (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E :=
          mul_nonneg hprob_nn measureReal_nonneg
        nlinarith
    have hsum_slack :
        (∑ s ∈ S.powerset,
          (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_d
           else if badPred s then subsetProb S (fun k ↦ p k j) s else 0)) ≤
          p i j * δ_d + δ_bad := by
      have hpt : ∀ s ∈ S.powerset,
          (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_d
           else if badPred s then subsetProb S (fun k ↦ p k j) s else 0) ≤
          (if i ∈ s then subsetProb S (fun k ↦ p k j) s * δ_d else 0) +
            (if badPred s then subsetProb S (fun k ↦ p k j) s else 0) := by
        intro s hs
        have hprob_nn := subsetProb_nonneg hp0 hp1 (Finset.mem_powerset.mp hs)
        by_cases hg : goodPred s
        · have hnb : ¬ badPred s := fun h ↦ not_lt_of_ge hg.2 h.2
          simp [hg, hg.1, hnb]
        · by_cases hb : badPred s
          · simp only [hg, hb, hb.1, ↓reduceIte, le_add_iff_nonneg_left]
            exact mul_nonneg hprob_nn hδd0.le
          · by_cases hi_mem : i ∈ s
            · simp only [hg, hb, hi_mem, ↓reduceIte, le_add_iff_nonneg_left]
              exact mul_nonneg hprob_nn hδd0.le
            · simp [hg, hb, hi_mem]
      have h1 : (∑ s ∈ S.powerset,
          if i ∈ s then subsetProb S (fun k ↦ p k j) s * δ_d else 0) = p i j * δ_d := by
        rw [← Finset.sum_filter, ← Finset.sum_mul, sum_powerset_mem_subsetProb hiS]
      have h2 : (∑ s ∈ S.powerset,
          if badPred s then subsetProb S (fun k ↦ p k j) s else 0) ≤ δ_bad := by
        rw [← Finset.sum_filter]; exact hconc
      calc
        ∑ s ∈ S.powerset,
            (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_d
             else if badPred s then subsetProb S (fun k ↦ p k j) s else 0)
            ≤ ∑ s ∈ S.powerset,
                ((if i ∈ s then subsetProb S (fun k ↦ p k j) s * δ_d else 0) +
                  (if badPred s then subsetProb S (fun k ↦ p k j) s else 0)) :=
              Finset.sum_le_sum hpt
        _ = (∑ s ∈ S.powerset, if i ∈ s then subsetProb S (fun k ↦ p k j) s * δ_d else 0) +
              (∑ s ∈ S.powerset, if badPred s then subsetProb S (fun k ↦ p k j) s else 0) :=
              Finset.sum_add_distrib
        _ ≤ p i j * δ_d + δ_bad := by linarith
    calc
      ∑ s ∈ S.powerset,
          subsetProb S (fun k ↦ p k j) s *
            (gaussianIso (∑ k ∈ s, A k j • Function.update x i u k)
              (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E
          ≤ ∑ s ∈ S.powerset,
              (Real.exp epsD *
                (subsetProb S (fun k ↦ p k j) s *
                  (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
                    (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) +
                (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_d
                 else if badPred s then subsetProb S (fun k ↦ p k j) s else 0)) :=
            Finset.sum_le_sum hterm
      _ = Real.exp epsD *
            (∑ s ∈ S.powerset, subsetProb S (fun k ↦ p k j) s *
              (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
                (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) +
            ∑ s ∈ S.powerset,
              (if goodPred s then subsetProb S (fun k ↦ p k j) s * δ_d
               else if badPred s then subsetProb S (fun k ↦ p k j) s else 0) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ Real.exp epsD *
            (∑ s ∈ S.powerset, subsetProb S (fun k ↦ p k j) s *
              (gaussianIso (∑ k ∈ s, A k j • Function.update x i u' k)
                (Real.sqrt (∑ k ∈ s, σ k j ^ 2))).real E) +
            (p i j * δ_d + δ_bad) := by
            linarith

end Papers.arxiv_2406_03766
