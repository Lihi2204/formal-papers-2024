module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.Convergence

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Cluster-Point Optimality: Basic Feasibility and $\bar{L}$-Stationarity (Theorem 4, Part 2)

This module formalizes Part 2 of Theorem 4 (`\eqref{eq:limconv}`) in Section 4 of
Bergamaschi–Cristofari–Kungurtsev–Rinaldi (`arXiv:2409.01413`) in
Lean with standard axioms:

- **Clipped-step subsequence convergence**:
  `Papers.arxiv_2409_01413.tendsto_pihtClippedPoint_subseq` and
  `Papers.arxiv_2409_01413.tendsto_absVec_pihtClippedPoint_subseq` show that along any convergent
  subsequence $X_{\varphi(m)} \to x^*$ with $\Delta_k \to 0$, the unprojected clipped points
  `pihtClippedPoint` and their componentwise magnitudes `absVec` converge to $x^*$ and $|x^*|$.
- **Finite pigeonhole and support recovery**:
  `Papers.arxiv_2409_01413.exists_strictMono_const_finset_perm`,
  `Papers.arxiv_2409_01413.pht_support_recovery_of_subseq`, and
  `Papers.arxiv_2409_01413.inactiveSet_subset_of_tendsto_of_const_support` extract a further
  subsequence with constant support and sorting permutation, proving feasibility
  $x^* \in C_K$ and support inclusion $I_{\mathcal{I}}(x^*) \subseteq I^*$.
- **Projected gradient vanishing and guarded first-order stationarity**:
  `Papers.arxiv_2409_01413.subspaceProj_gradient_eq_zero_of_subseq`,
  `Papers.arxiv_2409_01413.isBasicFeasible_of_subspaceProj_gradient_eq_zero`, and
  `Papers.arxiv_2409_01413.exists_isLStationary_of_subspaceProj_gradient_eq_zero` pass from
  $\|[\nabla f(X_k)]_{I_k}\| \to 0$ to $[\nabla f(x^*)]_{I^*} = 0$, Basic Feasibility, and
  $\bar{L}$-stationarity under the sharp rank/off-support guard
  $\|x^*\|_0 = K \lor \forall i \notin I^*,\, [\nabla f(x^*)]_i = 0$.
- **Cluster-point theorems (deterministic and almost sure)**:
  `Papers.arxiv_2409_01413.isBasicFeasible_and_isLStationary_of_subseq`,
  `Papers.arxiv_2409_01413.isBasicFeasible_and_isLStationary_of_clusterPt`,
  `Papers.arxiv_2409_01413.isBasicFeasible_and_isLStationary_of_pht_subseq`,
  `Papers.arxiv_2409_01413.isBasicFeasible_and_isLStationary_of_pht_clusterPt`,
  `Papers.arxiv_2409_01413.isBasicFeasible_and_isLStationary_of_eventually_subset_clusterPt`,
  and the almost-sure theorems
  `Papers.arxiv_2409_01413.ae_clusterPt_isBasicFeasible_and_isLStationary`
  (plus first-order-accuracy and constant-support specializations).

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 4,
Theorem 4 Part 2 (`lines 1069–1132`).

## Implementation notes

- As established by `Papers.arxiv_2409_01413.errata_signed_sorting_support_exclusion`, PHT
  support recovery (`pht_support_recovery_of_subseq`) uses magnitude sorting
  `sortingPerms (absVec ...)` rather than signed sorting `sortingPerms (...)`.
- As established by `Papers.arxiv_2409_01413.errata_thm3_strict_sparse_cluster_not_bf`,
  vanishing subspace gradient $[\nabla f(x^*)]_{I^*} = 0$ with $I_{\mathcal{I}}(x^*) \subseteq I^*$
  and $|I^*| \le K$ implies Basic Feasibility and $\bar{L}$-stationarity precisely under the
  guard $\|x^*\|_0 = K \lor \forall i \notin I^*,\, [\nabla f(x^*)]_i = 0$ (which holds
  automatically at full-rank cluster points $\|x^*\|_0 = K$).
-/

public section

namespace Papers.arxiv_2409_01413

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### 1. Clipped-point subsequence convergence -/

section ClippedSubsequence

/-- Along any convergent subsequence of iterates with vanishing trust-region radii, the
unprojected clipped gradient points converge to the same limit. -/
theorem tendsto_pihtClippedPoint_subseq {n : ℕ} {α : ℝ}
    {X G : ℕ → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → ℝ} {φ : ℕ → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hα : 0 ≤ α) (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ_tend : Tendsto Δ atTop (𝓝 0))
    (hφ : StrictMono φ) (hX : Tendsto (fun m ↦ X (φ m)) atTop (𝓝 xStar)) :
    Tendsto (fun m ↦ pihtClippedPoint α (Δ (φ m)) (X (φ m)) (G (φ m))) atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hΔ_sub : Tendsto (fun m ↦ Δ (φ m)) atTop (𝓝 0) :=
    hΔ_tend.comp hφ.tendsto_atTop
  have hX_norm : Tendsto (fun m ↦ ‖X (φ m) - xStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hX
  have hsum : Tendsto (fun m ↦ Δ (φ m) + ‖X (φ m) - xStar‖) atTop (𝓝 0) := by
    simpa only [add_zero] using hΔ_sub.add hX_norm
  refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_) hsum
  calc ‖pihtClippedPoint α (Δ (φ m)) (X (φ m)) (G (φ m)) - xStar‖
      = ‖(pihtClippedPoint α (Δ (φ m)) (X (φ m)) (G (φ m)) - X (φ m)) +
          (X (φ m) - xStar)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖pihtClippedPoint α (Δ (φ m)) (X (φ m)) (G (φ m)) - X (φ m)‖ +
          ‖X (φ m) - xStar‖ := norm_add_le _ _
    _ ≤ Δ (φ m) + ‖X (φ m) - xStar‖ :=
        add_le_add (norm_pihtClippedPoint_sub_le hα (hΔ_nonneg (φ m)) _ _) le_rfl

/-- Componentwise magnitudes of the unprojected clipped points converge to `absVec xStar` along
any convergent subsequence when `Δ k → 0`. -/
theorem tendsto_absVec_pihtClippedPoint_subseq {n : ℕ} {α : ℝ}
    {X G : ℕ → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → ℝ} {φ : ℕ → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hα : 0 ≤ α) (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ_tend : Tendsto Δ atTop (𝓝 0))
    (hφ : StrictMono φ) (hX : Tendsto (fun m ↦ X (φ m)) atTop (𝓝 xStar)) :
    Tendsto (fun m ↦ absVec (pihtClippedPoint α (Δ (φ m)) (X (φ m)) (G (φ m))))
      atTop (𝓝 (absVec xStar)) :=
  (continuous_absVec.continuousAt.tendsto).comp
    (tendsto_pihtClippedPoint_subseq hα hΔ_nonneg hΔ_tend hφ hX)

end ClippedSubsequence

/-! ### 2. Finite pigeonhole and support recovery -/

section SupportRecovery

private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (u : ℕ → α) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a : α, ∀ m : ℕ, u (ψ m) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber u
  let e : ℕ ≃o ↑(u ⁻¹' {a}) := @Nat.Subtype.orderIsoOfNat (u ⁻¹' {a}) ha
  exact ⟨fun m ↦ (e m : ℕ), (Subtype.strictMono_coe _).comp e.strictMono, a, fun m ↦ (e m).2⟩

/-- Every sequence of support–permutation pairs in `Fin n` admits a strictly increasing
subsequence along which both the support set and the sorting permutation are constant. -/
theorem exists_strictMono_const_finset_perm {n : ℕ}
    (I : ℕ → Finset (Fin n)) (σ : ℕ → Equiv.Perm (Fin n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (IStar : Finset (Fin n)) (σStar : Equiv.Perm (Fin n)),
        (∀ m : ℕ, I (ψ m) = IStar) ∧ (∀ m : ℕ, σ (ψ m) = σStar) := by
  obtain ⟨ψ, hψ, ⟨IStar, σStar⟩, hconst⟩ :=
    exists_strictMono_const_of_finite (fun m ↦ (I m, σ m))
  exact ⟨ψ, hψ, IStar, σStar,
    fun m ↦ congr_arg Prod.fst (hconst m), fun m ↦ congr_arg Prod.snd (hconst m)⟩

/-- Along any convergent subsequence of feasible iterates with `Δ k → 0` and magnitude-sorted PHT
supports, a further subsequence has constant support `IStar` containing `inactiveSet xStar` and
satisfying `xStar ∈ sparseSet n K` and `IStar.card ≤ K`. -/
theorem pht_support_recovery_of_subseq {n K : ℕ} {α : ℝ}
    {X G : ℕ → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → ℝ}
    {I : ℕ → Finset (Fin n)} {σ : ℕ → Equiv.Perm (Fin n)}
    {φ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hα : 0 ≤ α) (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ_tend : Tendsto Δ atTop (𝓝 0))
    (hφ : StrictMono φ) (hX : Tendsto (fun m ↦ X (φ m)) atTop (𝓝 xStar))
    (hX_feas : ∀ m : ℕ, X (φ m) ∈ sparseSet n K)
    (hσ : ∀ m : ℕ,
      σ m ∈ sortingPerms (absVec (pihtClippedPoint α (Δ (φ m)) (X (φ m)) (G (φ m)))))
    (hI_eq : ∀ m : ℕ, I (φ m) = topKIndices K (σ m)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ IStar : Finset (Fin n),
      xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ IStar ∧ IStar.card ≤ K ∧
        ∀ m : ℕ, I (φ (ψ m)) = IStar := by
  obtain ⟨ψ, hψ, IStar, σStar, hI_const, hσ_const⟩ :=
    exists_strictMono_const_finset_perm (fun m ↦ I (φ m)) σ
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hX_sub : Tendsto (fun m ↦ X (φ (ψ m))) atTop (𝓝 xStar) :=
    hX.comp hψ.tendsto_atTop
  have hxStar_feas : xStar ∈ sparseSet n K :=
    (isClosed_sparseSet n K).mem_of_tendsto hX_sub (Eventually.of_forall fun m ↦ hX_feas (ψ m))
  have hclip :
      Tendsto (fun m ↦ absVec (pihtClippedPoint α (Δ (φ (ψ m))) (X (φ (ψ m))) (G (φ (ψ m)))))
        atTop (𝓝 (absVec xStar)) :=
    tendsto_absVec_pihtClippedPoint_subseq hα hΔ_nonneg hΔ_tend hφψ hX_sub
  have hσ_ev : ∀ᶠ m in atTop,
      σStar ∈ sortingPerms (absVec (pihtClippedPoint α (Δ (φ (ψ m))) (X (φ (ψ m)))
        (G (φ (ψ m))))) :=
    Eventually.of_forall fun m ↦ by
      rw [← hσ_const m]
      exact hσ (ψ m)
  have hσStar : σStar ∈ sortingPerms (absVec xStar) := mem_sortingPerms_of_tendsto hclip hσ_ev
  have hIStar_eq : IStar = topKIndices K σStar := by
    rw [← hI_const 0, hI_eq (ψ 0), hσ_const 0]
  have hinact : inactiveSet xStar ⊆ IStar := by
    rw [hIStar_eq]
    exact inactiveSet_subset_topKIndices_of_mem_sortingPerms_absVec hxStar_feas hσStar
  have hIStar_card : IStar.card ≤ K := by
    rw [hIStar_eq, card_topKIndices]
    exact min_le_left K n
  exact ⟨ψ, hψ, IStar, hxStar_feas, hinact, hIStar_card, hI_const⟩

/-- If a sequence of feasible iterates converges to `xStar` while their inactive supports remain
contained in a fixed finite set `IStar`, then `xStar ∈ sparseSet n K` and
`inactiveSet xStar ⊆ IStar`. -/
theorem inactiveSet_subset_of_tendsto_of_const_support {n K : ℕ}
    {X : ℕ → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} {IStar : Finset (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hX : Tendsto (fun m ↦ X (φ m)) atTop (𝓝 xStar))
    (hI : ∀ m : ℕ, inactiveSet (X (φ m)) ⊆ IStar)
    (hX_feas : ∀ m : ℕ, X (φ m) ∈ sparseSet n K) :
    xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ IStar := by
  refine ⟨(isClosed_sparseSet n K).mem_of_tendsto hX (Eventually.of_forall hX_feas), fun i hi ↦ ?_⟩
  by_contra hni
  have hzero : ∀ m : ℕ, X (φ m) i = 0 := fun m ↦ by
    by_contra hnz
    exact hni (hI m (mem_inactiveSet_iff.mpr hnz))
  have hlim : Tendsto (fun m ↦ X (φ m) i) atTop (𝓝 (xStar i)) :=
    ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto).comp hX
  have hx0 : xStar i = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun m ↦ (hzero m).symm)
  exact (mem_inactiveSet_iff.mp hi) hx0

end SupportRecovery

/-! ### 3. Projected gradient vanishing, Basic Feasibility, and $\bar{L}$-stationarity -/

section SubspaceStationarity

/-- If `gradient f` is continuous at `xStar`, `X (ψ m) → xStar`, and
`‖subspaceProj IStar (gradient f (X (ψ m)))‖ → 0`, then
`subspaceProj IStar (gradient f xStar) = 0`. -/
theorem subspaceProj_gradient_eq_zero_of_subseq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℕ} {IStar : Finset (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hCont : ContinuousAt (gradient f) xStar)
    (hX : Tendsto (fun m ↦ X (ψ m)) atTop (𝓝 xStar))
    (hGrad : Tendsto (fun m ↦ ‖subspaceProj IStar (gradient f (X (ψ m)))‖) atTop (𝓝 0)) :
    subspaceProj IStar (gradient f xStar) = 0 := by
  have hlim :
      Tendsto (fun m ↦ ‖subspaceProj IStar (gradient f (X (ψ m)))‖) atTop
        (𝓝 ‖subspaceProj IStar (gradient f xStar)‖) :=
    (continuous_norm.continuousAt.comp
      ((continuous_subspaceProj IStar).continuousAt.comp hCont)).tendsto.comp hX
  exact norm_eq_zero.mp (tendsto_nhds_unique hlim hGrad)

/-- A feasible point `xStar ∈ sparseSet n K` whose inactive support lies in `IStar`, where
`subspaceProj IStar (gradient f xStar) = 0`, is Basic Feasible under the sharp rank/off-support
guard `xStar.l0Norm = K ∨ ∀ i ∉ IStar, gradient f xStar i = 0`. -/
theorem isBasicFeasible_of_subspaceProj_gradient_eq_zero {n K : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {IStar : Finset (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_feas : xStar ∈ sparseSet n K)
    (hSub : inactiveSet xStar ⊆ IStar)
    (hProj : subspaceProj IStar (gradient f xStar) = 0)
    (hGuard : xStar.l0Norm = K ∨ ∀ i ∉ IStar, gradient f xStar i = 0) :
    IsBasicFeasible K f xStar := by
  have hIStar_zero : ∀ i ∈ IStar, gradient f xStar i = 0 := fun i hi ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hProj
    simpa [subspaceProj_apply, hi] using hcoord
  rw [isBasicFeasible_iff_forall_inactive]
  refine ⟨hx_feas, fun hlt ↦ ?_, fun i hi ↦ hIStar_zero i (hSub hi)⟩
  have hoff : ∀ i ∉ IStar, gradient f xStar i = 0 := hGuard.resolve_left hlt.ne
  ext i
  simp only [PiLp.zero_apply]
  by_cases hi : i ∈ IStar
  · exact hIStar_zero i hi
  · exact hoff i hi

/-- Under the hypotheses of `isBasicFeasible_of_subspaceProj_gradient_eq_zero` together with
`1 ≤ K` and `K ≤ n`, there exists `LBar > 0` such that `xStar` is `LBar`-stationary. -/
theorem exists_isLStationary_of_subspaceProj_gradient_eq_zero {n K : ℕ}
    (hK1 : 1 ≤ K) (hKn : K ≤ n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {IStar : Finset (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_feas : xStar ∈ sparseSet n K)
    (hSub : inactiveSet xStar ⊆ IStar)
    (hProj : subspaceProj IStar (gradient f xStar) = 0)
    (hGuard : xStar.l0Norm = K ∨ ∀ i ∉ IStar, gradient f xStar i = 0) :
    ∃ LBar > 0, IsLStationary K LBar f xStar :=
  (isBasicFeasible_of_subspaceProj_gradient_eq_zero hx_feas hSub hProj hGuard).exists_isLStationary
    hK1 hKn

end SubspaceStationarity

/-! ### 4. Cluster-point optimality (deterministic and almost-sure) -/

section ClusterPointStationarity

/-- Deterministic subsequence theorem under stabilized support: if `X` stays in `sparseSet n K`
with `inactiveSet (X k) ⊆ I k`, `I k` stabilizes to `S`, `‖subspaceProj (I k) (gradient f (X k))‖`
converges to `0`, and `X (φ m) → xStar`, then `xStar ∈ sparseSet n K`,
`inactiveSet xStar ⊆ S`, `subspaceProj S (gradient f xStar) = 0`, and under the rank/off-support
guard `xStar` is Basic Feasible and `LBar`-stationary for some `LBar > 0`. -/
theorem isBasicFeasible_and_isLStationary_of_subseq {n K : ℕ}
    (hK1 : 1 ≤ K) (hKn : K ≤ n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → EuclideanSpace ℝ (Fin n)} {I : ℕ → Finset (Fin n)} {S : Finset (Fin n)}
    {φ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hCont : ContinuousAt (gradient f) xStar)
    (hX_feas : ∀ k : ℕ, X k ∈ sparseSet n K)
    (hI_sub : ∀ k : ℕ, inactiveSet (X k) ⊆ I k)
    (hS : ∃ K_S : ℕ, ∀ k ≥ K_S, I k = S)
    (hφ : StrictMono φ) (hX_tend : Tendsto (fun m ↦ X (φ m)) atTop (𝓝 xStar))
    (hGrad : Tendsto (fun k ↦ ‖subspaceProj (I k) (gradient f (X k))‖) atTop (𝓝 0)) :
    xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ S ∧
      subspaceProj S (gradient f xStar) = 0 ∧
      ((xStar.l0Norm = K ∨ ∀ i ∉ S, gradient f xStar i = 0) →
        IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) := by
  obtain ⟨K_S, hKS⟩ := hS
  let ψ : ℕ → ℕ := fun m ↦ φ (m + K_S)
  have hshift : StrictMono (fun m : ℕ ↦ m + K_S) := fun _ _ hab ↦ Nat.add_lt_add_right hab K_S
  have hψ : StrictMono ψ := hφ.comp hshift
  have hge_KS : ∀ m : ℕ, K_S ≤ ψ m := fun m ↦
    (Nat.le_add_left K_S m).trans (hφ.id_le (m + K_S))
  have hI_ψ : ∀ m : ℕ, I (ψ m) = S := fun m ↦ hKS (ψ m) (hge_KS m)
  have hX_ψ : Tendsto (fun m ↦ X (ψ m)) atTop (𝓝 xStar) :=
    hX_tend.comp hshift.tendsto_atTop
  obtain ⟨hx_feas, hinact⟩ :=
    inactiveSet_subset_of_tendsto_of_const_support (IStar := S) hX_ψ
      (fun m ↦ by simpa only [hI_ψ m] using hI_sub (ψ m)) (fun m ↦ hX_feas (ψ m))
  have hGrad_ψ : Tendsto (fun m ↦ ‖subspaceProj S (gradient f (X (ψ m)))‖) atTop (𝓝 0) :=
    (hGrad.comp hψ.tendsto_atTop).congr fun m ↦ by simp only [Function.comp_apply, hI_ψ m]
  have hProj : subspaceProj S (gradient f xStar) = 0 :=
    subspaceProj_gradient_eq_zero_of_subseq hCont hX_ψ hGrad_ψ
  refine ⟨hx_feas, hinact, hProj, fun hGuard ↦ ?_⟩
  exact ⟨isBasicFeasible_of_subspaceProj_gradient_eq_zero hx_feas hinact hProj hGuard,
    exists_isLStationary_of_subspaceProj_gradient_eq_zero hK1 hKn hx_feas hinact hProj hGuard⟩

/-- Cluster-point form of `isBasicFeasible_and_isLStationary_of_subseq` for any
`MapClusterPt xStar atTop X`. -/
theorem isBasicFeasible_and_isLStationary_of_clusterPt {n K : ℕ}
    (hK1 : 1 ≤ K) (hKn : K ≤ n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → EuclideanSpace ℝ (Fin n)} {I : ℕ → Finset (Fin n)} {S : Finset (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hCont : ContinuousAt (gradient f) xStar)
    (hX_feas : ∀ k : ℕ, X k ∈ sparseSet n K)
    (hI_sub : ∀ k : ℕ, inactiveSet (X k) ⊆ I k)
    (hS : ∃ K_S : ℕ, ∀ k ≥ K_S, I k = S)
    (hCluster : MapClusterPt xStar atTop X)
    (hGrad : Tendsto (fun k ↦ ‖subspaceProj (I k) (gradient f (X k))‖) atTop (𝓝 0)) :
    xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ S ∧
      subspaceProj S (gradient f xStar) = 0 ∧
      ((xStar.l0Norm = K ∨ ∀ i ∉ S, gradient f xStar i = 0) →
        IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) := by
  obtain ⟨φ, hφ, hX_tend⟩ := hCluster.tendsto_subseq
  exact isBasicFeasible_and_isLStationary_of_subseq hK1 hKn hCont hX_feas hI_sub hS hφ hX_tend hGrad

/-- Deterministic PHT subsequence theorem without global support stabilization: when
`I k = topKIndices K (σ k)` with
`σ k ∈ sortingPerms (absVec (pihtClippedPoint α (Δ k) (X k) (G k)))`, `Δ k → 0`,
`‖subspaceProj (I k) (gradient f (X k))‖ → 0`, and `X (φ m) → xStar`, there exists a limit support
`IStar` (`IStar.card ≤ K`) with `xStar ∈ sparseSet n K`, `inactiveSet xStar ⊆ IStar`, and
`subspaceProj IStar (gradient f xStar) = 0`, yielding Basic Feasibility and `LBar`-stationarity
under the rank/off-support guard. -/
theorem isBasicFeasible_and_isLStationary_of_pht_subseq {n K : ℕ}
    (hK1 : 1 ≤ K) (hKn : K ≤ n) {α : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → ℝ}
    {I : ℕ → Finset (Fin n)} {σ : ℕ → Equiv.Perm (Fin n)}
    {φ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hCont : ContinuousAt (gradient f) xStar)
    (hα : 0 ≤ α) (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ_tend : Tendsto Δ atTop (𝓝 0))
    (hσ : ∀ k : ℕ, σ k ∈ sortingPerms (absVec (pihtClippedPoint α (Δ k) (X k) (G k))))
    (hI_eq : ∀ k : ℕ, I k = topKIndices K (σ k))
    (hX_feas : ∀ k : ℕ, X k ∈ sparseSet n K)
    (hφ : StrictMono φ) (hX_tend : Tendsto (fun m ↦ X (φ m)) atTop (𝓝 xStar))
    (hGrad : Tendsto (fun k ↦ ‖subspaceProj (I k) (gradient f (X k))‖) atTop (𝓝 0)) :
    ∃ IStar : Finset (Fin n),
      xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ IStar ∧ IStar.card ≤ K ∧
        subspaceProj IStar (gradient f xStar) = 0 ∧
        ((xStar.l0Norm = K ∨ ∀ i ∉ IStar, gradient f xStar i = 0) →
          IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) := by
  obtain ⟨ψ, hψ, IStar, hx_feas, hinact, hcard, hI_const⟩ :=
    pht_support_recovery_of_subseq (σ := fun m ↦ σ (φ m)) hα hΔ_nonneg hΔ_tend hφ hX_tend
      (fun m ↦ hX_feas (φ m)) (fun m ↦ hσ (φ m)) (fun m ↦ hI_eq (φ m))
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hX_sub : Tendsto (fun m ↦ X (φ (ψ m))) atTop (𝓝 xStar) := hX_tend.comp hψ.tendsto_atTop
  have hGrad_sub :
      Tendsto (fun m ↦ ‖subspaceProj IStar (gradient f (X (φ (ψ m))))‖) atTop (𝓝 0) := by
    refine (hGrad.comp hφψ.tendsto_atTop).congr fun m ↦ ?_
    simp only [Function.comp_apply, hI_const m]
  have hProj : subspaceProj IStar (gradient f xStar) = 0 :=
    subspaceProj_gradient_eq_zero_of_subseq hCont hX_sub hGrad_sub
  refine ⟨IStar, hx_feas, hinact, hcard, hProj, fun hGuard ↦ ?_⟩
  exact ⟨isBasicFeasible_of_subspaceProj_gradient_eq_zero hx_feas hinact hProj hGuard,
    exists_isLStationary_of_subspaceProj_gradient_eq_zero hK1 hKn hx_feas hinact hProj hGuard⟩

/-- Cluster-point form of `isBasicFeasible_and_isLStationary_of_pht_subseq` for any
`MapClusterPt xStar atTop X`. -/
theorem isBasicFeasible_and_isLStationary_of_pht_clusterPt {n K : ℕ}
    (hK1 : 1 ≤ K) (hKn : K ≤ n) {α : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → EuclideanSpace ℝ (Fin n)} {Δ : ℕ → ℝ}
    {I : ℕ → Finset (Fin n)} {σ : ℕ → Equiv.Perm (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hCont : ContinuousAt (gradient f) xStar)
    (hα : 0 ≤ α) (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) (hΔ_tend : Tendsto Δ atTop (𝓝 0))
    (hσ : ∀ k : ℕ, σ k ∈ sortingPerms (absVec (pihtClippedPoint α (Δ k) (X k) (G k))))
    (hI_eq : ∀ k : ℕ, I k = topKIndices K (σ k))
    (hX_feas : ∀ k : ℕ, X k ∈ sparseSet n K)
    (hCluster : MapClusterPt xStar atTop X)
    (hGrad : Tendsto (fun k ↦ ‖subspaceProj (I k) (gradient f (X k))‖) atTop (𝓝 0)) :
    ∃ IStar : Finset (Fin n),
      xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ IStar ∧ IStar.card ≤ K ∧
        subspaceProj IStar (gradient f xStar) = 0 ∧
        ((xStar.l0Norm = K ∨ ∀ i ∉ IStar, gradient f xStar i = 0) →
          IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) := by
  obtain ⟨φ, hφ, hX_tend⟩ := hCluster.tendsto_subseq
  exact isBasicFeasible_and_isLStationary_of_pht_subseq hK1 hKn hCont hα hΔ_nonneg hΔ_tend
    hσ hI_eq hX_feas hφ hX_tend hGrad

/-- Cluster-point optimality from eventual support nesting `∃ K_I, ∀ k ≥ K_I, I (k + 1) ⊆ I k`.
-/
theorem isBasicFeasible_and_isLStationary_of_eventually_subset_clusterPt {n K : ℕ}
    (hK1 : 1 ≤ K) (hKn : K ≤ n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → EuclideanSpace ℝ (Fin n)} {I : ℕ → Finset (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hCont : ContinuousAt (gradient f) xStar)
    (hX_feas : ∀ k : ℕ, X k ∈ sparseSet n K)
    (hI_sub : ∀ k : ℕ, inactiveSet (X k) ⊆ I k)
    (hSupp : ∃ K_I : ℕ, ∀ k ≥ K_I, I (k + 1) ⊆ I k)
    (hCluster : MapClusterPt xStar atTop X)
    (hGrad : Tendsto (fun k ↦ ‖subspaceProj (I k) (gradient f (X k))‖) atTop (𝓝 0)) :
    ∃ S : Finset (Fin n), (∃ K_S : ℕ, ∀ k ≥ K_S, I k = S) ∧
      xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ S ∧
      subspaceProj S (gradient f xStar) = 0 ∧
      ((xStar.l0Norm = K ∨ ∀ i ∉ S, gradient f xStar i = 0) →
        IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) := by
  obtain ⟨K_S, S, hS⟩ := eventually_const_of_subset_succ hSupp
  exact ⟨S, ⟨K_S, hS⟩, isBasicFeasible_and_isLStationary_of_clusterPt hK1 hKn hCont hX_feas hI_sub
    ⟨K_S, hS⟩ hCluster hGrad⟩

private lemma ae_clusterPt_of_tendsto_grad_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n K : ℕ} {μ : Measure Ω}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {I : ℕ → Ω → Finset (Fin n)}
    (hK1 : 1 ≤ K) (hKn : K ≤ n) (hCont : Continuous (gradient f))
    (hX_feas : ∀ k : ℕ, ∀ ω : Ω, X k ω ∈ sparseSet n K)
    (hI_sub : ∀ k : ℕ, ∀ ω : Ω, inactiveSet (X k ω) ⊆ I k ω)
    (hSupp : ∀ᵐ ω ∂μ, ∃ K_I : ℕ, ∀ k ≥ K_I, I (k + 1) ω ⊆ I k ω)
    (hGrad : ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∃ S : Finset (Fin n), (∃ K_S : ℕ, ∀ k ≥ K_S, I k ω = S) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xStar atTop (fun k ↦ X k ω) →
          xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ S ∧
            subspaceProj S (gradient f xStar) = 0 ∧
            ((xStar.l0Norm = K ∨ ∀ i ∉ S, gradient f xStar i = 0) →
              IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) := by
  filter_upwards [hSupp, hGrad] with ω hSuppω hGradω
  obtain ⟨K_S, S, hS⟩ := eventually_const_of_subset_succ (I := fun k ↦ I k ω) hSuppω
  refine ⟨S, ⟨K_S, hS⟩, fun xStar hCluster ↦ ?_⟩
  exact isBasicFeasible_and_isLStationary_of_clusterPt hK1 hKn hCont.continuousAt
    (fun k ↦ hX_feas k ω) (fun k ↦ hI_sub k ω) ⟨K_S, hS⟩ hCluster hGradω

/-- Almost-sure cluster-point optimality for `IsAdaptedSubspacePIHT` under
`HasProbabilisticSubspaceAccuracy` and eventual support stabilization: almost surely there is a
stabilized support `S` such that every cluster point `xStar` of `X (·) ω` satisfies
`xStar ∈ sparseSet n K`, `inactiveSet xStar ⊆ S`, `subspaceProj S (gradient f xStar) = 0`, and
(whenever `xStar.l0Norm = K ∨ ∀ i ∉ S, gradient f xStar i = 0`) is Basic Feasible and
`LBar`-stationary for some `LBar > 0`. -/
theorem ae_clusterPt_isBasicFeasible_and_isLStationary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK1 : 1 ≤ K) (hKn : K ≤ n) (F : TwoStageFiltration mΩ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf' κg : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf' κg)
    (hκg : 0 ≤ κg)
    (hεf_lt : εf < η₁ * η₂ / 2) (hη₂_ge : 2 * κf' ≤ η₂)
    (hα_ge : 1 - η₁ ≤ (2 * εf + κf') * α)
    (hθ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ θ) (hθ1 : θ ≤ 1)
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ β) (hβ1 : β ≤ 1)
    (hSupp : ∀ᵐ ω ∂μ, ∃ K_I : ℕ, ∀ k ≥ K_I, I (k + 1) ω ⊆ I k ω) :
    ∀ᵐ ω ∂μ, ∃ S : Finset (Fin n), (∃ K_S : ℕ, ∀ k ≥ K_S, I k ω = S) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xStar atTop (fun k ↦ X k ω) →
          xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ S ∧
            subspaceProj S (gradient f xStar) = 0 ∧
            ((xStar.l0Norm = K ∨ ∀ i ∉ S, gradient f xStar i = 0) →
              IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) :=
  ae_clusterPt_of_tendsto_grad_zero hK1 hKn hSmooth.continuous_grad hAlg.mem_sparseSet
    hAlg.inactive_subset hSupp
    (ae_tendsto_norm_subspaceProj_gradient_zero_of_eventually_subset F hAlg hSmooth hProb
      hκg hεf_lt hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1 hSupp)

/-- Specialization of `ae_clusterPt_isBasicFeasible_and_isLStationary` to smooth-compatible
first-order accuracy `HasProbabilisticFirstOrderAccuracy`. -/
theorem ae_clusterPt_isBasicFeasible_and_isLStationary_of_firstOrderAccuracy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK1 : 1 ≤ K) (hKn : K ≤ n) (F : TwoStageFiltration mΩ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf κg : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticFirstOrderAccuracy μ F f X G Δ I F0 Fs α θ β εf κf κg)
    (hεf : 0 ≤ εf) (hκf : 0 < κf) (hκg : 0 ≤ κg)
    (hεf_lt : εf < η₁ * η₂ / 2) (hη₂_ge : 2 * κf ≤ η₂)
    (hα_ge : (1 - η₁) / (2 * εf + κf) ≤ α)
    (hθ_ge : driftThreshold L α γ η₁ η₂ εf κf κg ≤ θ) (hθ1 : θ ≤ 1)
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf κg ≤ β) (hβ1 : β ≤ 1)
    (hSupp : ∀ᵐ ω ∂μ, ∃ K_I : ℕ, ∀ k ≥ K_I, I (k + 1) ω ⊆ I k ω) :
    ∀ᵐ ω ∂μ, ∃ S : Finset (Fin n), (∃ K_S : ℕ, ∀ k ≥ K_S, I k ω = S) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xStar atTop (fun k ↦ X k ω) →
          xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ S ∧
            subspaceProj S (gradient f xStar) = 0 ∧
            ((xStar.l0Norm = K ∨ ∀ i ∉ S, gradient f xStar i = 0) →
              IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) :=
  ae_clusterPt_of_tendsto_grad_zero hK1 hKn hSmooth.continuous_grad hAlg.mem_sparseSet
    hAlg.inactive_subset hSupp
    (ae_tendsto_norm_subspaceProj_gradient_zero_of_firstOrderAccuracy F hAlg hSmooth hProb
      hεf hκf hκg hεf_lt hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1 hSupp)

/-- Constant-support specialization of `ae_clusterPt_isBasicFeasible_and_isLStationary` when
`I k ω = I₀ ω` for all `k` and `ω`. -/
theorem ae_clusterPt_isBasicFeasible_and_isLStationary_of_const_support
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hK1 : 1 ≤ K) (hKn : K ≤ n) (F : TwoStageFiltration mΩ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {I₀ : Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf' κg : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf' κg)
    (hκg : 0 ≤ κg)
    (hεf_lt : εf < η₁ * η₂ / 2) (hη₂_ge : 2 * κf' ≤ η₂)
    (hα_ge : 1 - η₁ ≤ (2 * εf + κf') * α)
    (hθ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ θ) (hθ1 : θ ≤ 1)
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ β) (hβ1 : β ≤ 1)
    (hConst : ∀ k ω, I k ω = I₀ ω) :
    ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ X k ω) →
        xStar ∈ sparseSet n K ∧ inactiveSet xStar ⊆ I₀ ω ∧
          subspaceProj (I₀ ω) (gradient f xStar) = 0 ∧
          ((xStar.l0Norm = K ∨ ∀ i ∉ I₀ ω, gradient f xStar i = 0) →
            IsBasicFeasible K f xStar ∧ ∃ LBar > 0, IsLStationary K LBar f xStar) := by
  have hGrad := ae_tendsto_norm_subspaceProj_gradient_zero_of_const_support F hAlg hSmooth hProb
    hκg hεf_lt hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1 hConst
  filter_upwards [hGrad] with ω hGradω xStar hCluster
  exact isBasicFeasible_and_isLStationary_of_clusterPt hK1 hKn hSmooth.continuous_grad.continuousAt
    (fun k ↦ hAlg.mem_sparseSet k ω) (fun k ↦ hAlg.inactive_subset k ω)
    ⟨0, fun k _ ↦ hConst k ω⟩ hCluster hGradω

end ClusterPointStationarity

end Papers.arxiv_2409_01413
