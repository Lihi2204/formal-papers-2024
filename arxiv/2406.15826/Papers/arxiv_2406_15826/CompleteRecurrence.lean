module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Alvarez, Antoni López-Martínez,
   Alfred Peris, "Recurrence in collective dynamics: From the hyperspace to fuzzy dynamical
   systems", arXiv:2406.15826, https://arxiv.org/abs/2406.15826, DOI:
   https://doi.org/10.1016/j.fss.2025.109296. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15826.HyperspaceRecurrence
public import PaperLib.Dynamics.Topological.FurstenbergRecurrence.PointRecurrence
public import PaperLib.Topology.Hyperspace.Fuzzy.BillingsleyMetric
public import PaperLib.Topology.Hyperspace.Polish

/-!
# Section 5: The Case of Complete Metric Spaces

This module formalizes Section 5 ("The case of complete metric spaces") of Alvarez,
López-Martínez, and Peris (`arXiv:2406.15826`, `main.tex`) under standard Lean axioms,
establishing the equivalences for point-recurrence, $\mathcal{AP}$-recurrence, and quasi-rigidity
across finite product systems $f_{(N)}$, the Vietoris hyperextension $\overline{f}$ on
`TopologicalSpace.NonemptyCompacts X`, and Zadeh's extensions $\widehat{f}$ on
`FuzzySet.FuzzySupSpace X` and `FuzzySet.FuzzySkorokhodSpace X`, together with all unconditional
topological and non-complete metric implications.

## Main declarations

- `Papers.arxiv_2406_15826.corollary_point_rec`,
  `Papers.arxiv_2406_15826.corollary_ap_rec`: four-way equivalences for point-recurrence and
  $\mathcal{AP}$-recurrence on complete metric spaces.
- `Papers.arxiv_2406_15826.remark_point_rec_hyperspace_of_prod`,
  `Papers.arxiv_2406_15826.remark_ap_rec_hyperspace_of_prod`,
  `Papers.arxiv_2406_15826.remark_point_rec_fuzzySup_of_prod`,
  `Papers.arxiv_2406_15826.remark_ap_rec_fuzzySup_of_prod`,
  `Papers.arxiv_2406_15826.remark_point_rec_fuzzySkorokhod_of_fuzzySup`,
  `Papers.arxiv_2406_15826.remark_ap_rec_fuzzySkorokhod_of_fuzzySup`,
  `Papers.arxiv_2406_15826.remark_point_rec_hyperspace_of_fuzzySkorokhod`,
  `Papers.arxiv_2406_15826.remark_ap_rec_hyperspace_of_fuzzySkorokhod`: non-complete topological
  and metric implications for point-recurrence and $\mathcal{AP}$-recurrence.
- `Papers.arxiv_2406_15826.corollary_quasi_rigid`: four-way equivalence of quasi-rigidity on
  separable complete metric spaces.
- `Papers.arxiv_2406_15826.remark_quasi_rigid_hyperspace_of_topological`,
  `Papers.arxiv_2406_15826.remark_quasi_rigid_tfae_metric`: unconditional topological lift and
  three-way metric equivalence for quasi-rigidity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.15826`, Section 5):
- Corollary 5.1: `Papers.arxiv_2406_15826.corollary_point_rec`,
  `Papers.arxiv_2406_15826.corollary_ap_rec`.
- Remark 5.2: `Papers.arxiv_2406_15826.remark_point_rec_hyperspace_of_prod`,
  `Papers.arxiv_2406_15826.remark_ap_rec_hyperspace_of_prod`,
  `Papers.arxiv_2406_15826.remark_point_rec_fuzzySup_of_prod`,
  `Papers.arxiv_2406_15826.remark_ap_rec_fuzzySup_of_prod`,
  `Papers.arxiv_2406_15826.remark_point_rec_fuzzySkorokhod_of_fuzzySup`,
  `Papers.arxiv_2406_15826.remark_ap_rec_fuzzySkorokhod_of_fuzzySup`,
  `Papers.arxiv_2406_15826.remark_point_rec_hyperspace_of_fuzzySkorokhod`,
  `Papers.arxiv_2406_15826.remark_ap_rec_hyperspace_of_fuzzySkorokhod`.
- Corollary 5.3: `Papers.arxiv_2406_15826.corollary_quasi_rigid`.
- Remark 5.4: `Papers.arxiv_2406_15826.remark_quasi_rigid_hyperspace_of_topological`,
  `Papers.arxiv_2406_15826.remark_quasi_rigid_tfae_metric`.
-/

public section

namespace Papers.arxiv_2406_15826

open Set Function Filter Topology TopologicalSpace
open FuzzySet

/-! ### Finite-Range Compact Sets and Semiconjugacy Transfers -/

section Helpers

/-- Finite nonempty compact subset $\{x_0, \dots, x_{N-1}\} \in \mathcal{K}(X)$ associated to a
tuple `x : Fin N → X` for `0 < N`. -/
private def rangeCompact {X : Type*} [TopologicalSpace X] {N : ℕ} (hN : 0 < N)
    (x : Fin N → X) : NonemptyCompacts X :=
  ⟨⟨Set.range x, (Set.finite_range x).isCompact⟩, ⟨x ⟨0, hN⟩, Set.mem_range_self _⟩⟩

private lemma coe_rangeCompact {X : Type*} [TopologicalSpace X] {N : ℕ} (hN : 0 < N)
    (x : Fin N → X) : (rangeCompact hN x : Set X) = Set.range x := rfl

private lemma coe_hyperExt_iterate_rangeCompact {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) {N : ℕ} (hN : 0 < N) (x : Fin N → X) (m : ℕ) :
    ((hyperExt f hf)^[m] (rangeCompact hN x) : Set X) = Set.range (fun j ↦ f^[m] (x j)) := by
  rw [hyperExt_iterate, NonemptyCompacts.coe_map, coe_rangeCompact]
  exact (Set.range_comp (f^[m]) x).symm

private lemma rangeCompact_mem_vietorisBasic {X : Type*} [TopologicalSpace X] {N : ℕ}
    (hN : 0 < N) {U : Fin N → Set X} {x : Fin N → X} (hx : ∀ j, x j ∈ U j) :
    rangeCompact hN x ∈ NonemptyCompacts.vietorisBasic U := by
  rw [NonemptyCompacts.mem_vietorisBasic_iff, coe_rangeCompact]
  exact ⟨fun _ ⟨j, hj⟩ ↦ hj ▸ Set.mem_iUnion.mpr ⟨j, hx j⟩,
    fun j ↦ ⟨x j, Set.mem_range_self j, hx j⟩⟩

/-- If $S_N \subseteq X^N$ is dense for every $N > 0$, then the finite-range compact sets
`rangeCompact hN x` with $x \in S_N$ are dense in `NonemptyCompacts X`. -/
private lemma dense_rangeCompact_of_forall_prod_dense {X : Type*} [TopologicalSpace X]
    (S : ∀ N : ℕ, Set (Fin N → X)) (hdense : ∀ N : ℕ, 0 < N → Dense (S N)) :
    Dense {K : NonemptyCompacts X |
      ∃ (N : ℕ) (hN : 0 < N) (x : Fin N → X), x ∈ S N ∧ K = rangeCompact hN x} := by
  refine dense_iff_inter_open.mpr fun W hWo ⟨K₀, hK₀W⟩ ↦ ?_
  obtain ⟨B, ⟨N, hN, U, hUo, rfl⟩, hK₀B, hBW⟩ :=
    (NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis (X := X)).exists_subset_of_mem_open
      hK₀W hWo
  have hUne : (Set.univ.pi U).Nonempty := Set.univ_pi_nonempty_iff.mpr fun j ↦ by
    obtain ⟨x, _, hxU⟩ := (NonemptyCompacts.mem_vietorisBasic_iff.mp hK₀B).2 j
    exact ⟨x, hxU⟩
  have hUo_pi : IsOpen (Set.univ.pi U) := isOpen_set_pi Set.finite_univ fun j _ ↦ hUo j
  obtain ⟨x, hxU, hxS⟩ := (hdense N hN).inter_open_nonempty (Set.univ.pi U) hUo_pi hUne
  exact ⟨rangeCompact hN x, hBW (rangeCompact_mem_vietorisBasic hN fun j ↦ hxU j (Set.mem_univ j)),
    N, hN, x, hxS, rfl⟩

/-- On any topological space, every neighborhood of `rangeCompact hN x` in `NonemptyCompacts X`
pulls back along iterates of `hyperExt f hf` to a product neighborhood of `x` in `Fin N → X`. -/
private lemma exists_nhds_prod_subset_hyperExt_rangeCompact {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) {N : ℕ} (hN : 0 < N) (x : Fin N → X)
    {W : Set (NonemptyCompacts X)} (hW : W ∈ 𝓝 (rangeCompact hN x)) :
    ∃ P ∈ 𝓝 x, ∀ m : ℕ, (Dynamics.prodMap f N)^[m] x ∈ P →
      (hyperExt f hf)^[m] (rangeCompact hN x) ∈ W := by
  obtain ⟨B, ⟨k, _, V, hVo, rfl⟩, hxB, hBW⟩ :=
    (NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis (X := X)).mem_nhds_iff.mp hW
  obtain ⟨hsub, hhit⟩ := NonemptyCompacts.mem_vietorisBasic_iff.mp hxB
  rw [coe_rangeCompact] at hsub hhit
  let O : Fin N → Set X := fun j ↦ (⋃ r : Fin k, V r) ∩ ⋂ (r : Fin k) (_ : x j ∈ V r), V r
  have hOo : ∀ j : Fin N, IsOpen (O j) := fun j ↦
    (isOpen_iUnion hVo).inter
      (isOpen_iInter_of_finite fun r ↦ isOpen_iInter_of_finite fun _ ↦ hVo r)
  have hxO : ∀ j : Fin N, x j ∈ O j := fun j ↦
    ⟨hsub (Set.mem_range_self j), Set.mem_iInter₂.mpr fun _ hxj ↦ hxj⟩
  refine ⟨Set.univ.pi O,
    (isOpen_set_pi Set.finite_univ fun j _ ↦ hOo j).mem_nhds (fun j _ ↦ hxO j), fun m hm ↦ hBW ?_⟩
  rw [NonemptyCompacts.mem_vietorisBasic_iff, coe_hyperExt_iterate_rangeCompact]
  have hmj : ∀ j : Fin N, f^[m] (x j) ∈ O j := fun j ↦ by
    have h := hm j (Set.mem_univ j); rwa [Dynamics.prodMap_iterate] at h
  refine ⟨fun _ ⟨j, hj⟩ ↦ hj ▸ (hmj j).1, fun r ↦ ?_⟩
  obtain ⟨_, ⟨j, rfl⟩, hxjV⟩ := hhit r
  exact ⟨f^[m] (x j), Set.mem_range_self j, Set.mem_iInter₂.mp (hmj j).2 r hxjV⟩

private lemma isRecurrentPt_rangeCompact {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) {N : ℕ} (hN : 0 < N) {x : Fin N → X}
    (hx : Dynamics.IsRecurrentPt (Dynamics.prodMap f N) x) :
    Dynamics.IsRecurrentPt (hyperExt f hf) (rangeCompact hN x) := by
  rw [Dynamics.isRecurrentPt_iff_forall_nhds] at hx ⊢
  intro W hW M
  obtain ⟨P, hP, hPW⟩ := exists_nhds_prod_subset_hyperExt_rangeCompact hf hN x hW
  obtain ⟨m, hmM, hmP⟩ := hx P hP M
  exact ⟨m, hmM, hPW m hmP⟩

private lemma isAPRecurrentPt_rangeCompact {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) {N : ℕ} (hN : 0 < N) {x : Fin N → X}
    (hx : Dynamics.IsAPRecurrentPt (Dynamics.prodMap f N) x) :
    Dynamics.IsAPRecurrentPt (hyperExt f hf) (rangeCompact hN x) := by
  rw [Dynamics.isAPRecurrentPt_iff] at hx ⊢
  intro W hW ℓ hℓ
  obtain ⟨P, hP, hPW⟩ := exists_nhds_prod_subset_hyperExt_rangeCompact hf hN x hW
  obtain ⟨n₀, n, hn, hmP⟩ := hx P hP ℓ hℓ
  exact ⟨n₀, n, hn, fun j hj ↦ hPW (n₀ + j * n) (hmP j hj)⟩

private lemma tendsto_hyperExt_rangeCompact {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) {N : ℕ} (hN : 0 < N) {x : Fin N → X} {n : ℕ → ℕ}
    (htend : ∀ j : Fin N, Tendsto (fun k ↦ f^[n k] (x j)) atTop (𝓝 (x j))) :
    Tendsto (fun k ↦ (hyperExt f hf)^[n k] (rangeCompact hN x)) atTop (𝓝 (rangeCompact hN x)) := by
  have hprod : Tendsto (fun k ↦ (Dynamics.prodMap f N)^[n k] x) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun j ↦ by simpa only [Dynamics.prodMap_iterate] using htend j
  refine tendsto_nhds.mpr fun W hWo hxW ↦ ?_
  obtain ⟨P, hP, hPW⟩ := exists_nhds_prod_subset_hyperExt_rangeCompact hf hN x (hWo.mem_nhds hxW)
  exact (hprod.eventually hP).mono fun k hk ↦ hPW (n k) hk

private lemma dist_hyperExt_iterate_rangeCompact_le {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) {N : ℕ} (hN : 0 < N) (x : Fin N → X) (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ j : Fin N, dist (f^[m] (x j)) (x j) ≤ r) :
    dist ((hyperExt f hf)^[m] (rangeCompact hN x)) (rangeCompact hN x) ≤ r := by
  rw [NonemptyCompacts.dist_eq, coe_hyperExt_iterate_rangeCompact, coe_rangeCompact]
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · rintro _ ⟨j, rfl⟩; exact ⟨x j, Set.mem_range_self j, hdist j⟩
  · rintro _ ⟨j, rfl⟩; exact ⟨f^[m] (x j), Set.mem_range_self j, (dist_comm _ _).trans_le (hdist j)⟩

private lemma isPointRecurrent_of_semiconj_surjective {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {g₁ : A → A} {g₂ : B → B} {φ : A → B} (hφ : Continuous φ)
    (hsurj : Function.Surjective φ) (hconj : Function.Semiconj φ g₁ g₂)
    (hrec : Dynamics.IsPointRecurrent g₁) : Dynamics.IsPointRecurrent g₂ := by
  rw [Dynamics.isPointRecurrent_iff] at hrec ⊢
  refine (hsurj.denseRange.dense_image hφ hrec).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [Dynamics.recurrentSet_def, Set.mem_ofPred_eq, Dynamics.isRecurrentPt_iff_forall_nhds] at ha ⊢
  intro U hU M
  obtain ⟨m, hmM, hm⟩ := ha (φ ⁻¹' U) (hφ.continuousAt hU) M
  exact ⟨m, hmM, by rw [← hconj.iterate_right m a]; exact hm⟩

private lemma isAPRecurrent_of_semiconj_surjective {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {g₁ : A → A} {g₂ : B → B} {φ : A → B} (hφ : Continuous φ)
    (hsurj : Function.Surjective φ) (hconj : Function.Semiconj φ g₁ g₂)
    (hrec : Dynamics.IsAPRecurrent g₁) : Dynamics.IsAPRecurrent g₂ := by
  rw [Dynamics.isAPRecurrent_iff] at hrec ⊢
  refine (hsurj.denseRange.dense_image hφ hrec).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [Dynamics.mem_apRecurrentSet_iff, Dynamics.isAPRecurrentPt_iff] at ha ⊢
  intro U hU ℓ hℓ
  obtain ⟨n₀, n, hn, hm⟩ := ha (φ ⁻¹' U) (hφ.continuousAt hU) ℓ hℓ
  exact ⟨n₀, n, hn, fun j hj ↦ by rw [← hconj.iterate_right (n₀ + j * n) a]; exact hm j hj⟩

private lemma isQuasiRigid_of_semiconj_surjective {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {g₁ : A → A} {g₂ : B → B} {φ : A → B} (hφ : Continuous φ)
    (hsurj : Function.Surjective φ) (hconj : Function.Semiconj φ g₁ g₂)
    (hqr : Dynamics.IsQuasiRigid g₁) : Dynamics.IsQuasiRigid g₂ := by
  rw [Dynamics.isQuasiRigid_iff] at hqr ⊢
  obtain ⟨n, Y, hn_mono, hn_pos, hY_dense, hY_tend⟩ := hqr
  refine ⟨n, φ '' Y, hn_mono, hn_pos, hsurj.denseRange.dense_image hφ hY_dense, ?_⟩
  rintro _ ⟨a, haY, rfl⟩
  have hcomp : (fun k ↦ g₂^[n k] (φ a)) = fun k ↦ φ (g₁^[n k] a) :=
    funext fun k ↦ (hconj.iterate_right (n k) a).symm
  rw [hcomp]
  exact (hφ.tendsto a).comp (hY_tend a haY)

end Helpers

/-! ### Hausdorff Union Bounds and `NormalFuzzySet.maxWeighted` Estimates -/

section MaxWeightedEstimates

private lemma hausdorffDist_biUnion_le {X : Type*} [MetricSpace X] {N : ℕ} (s : Set (Fin N))
    (A B : Fin N → NonemptyCompacts X) {r : ℝ} (hr : 0 < r)
    (hAB : ∀ i ∈ s, dist (A i) (B i) < r) :
    Metric.hausdorffDist (⋃ i ∈ s, (A i : Set X)) (⋃ i ∈ s, (B i : Set X)) ≤ r := by
  refine Metric.hausdorffDist_le_of_mem_dist hr.le ?_ ?_
  · intro x hx
    obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp hx
    have hd : Metric.hausdorffDist (A i : Set X) (B i : Set X) < r := by
      rw [← NonemptyCompacts.dist_eq]; exact hAB i his
    obtain ⟨y, hyi, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hxi hd (edist_ne_top (A i) (B i))
    exact ⟨y, Set.mem_iUnion₂.mpr ⟨i, his, hyi⟩, hxy.le⟩
  · intro y hy
    obtain ⟨i, his, hyi⟩ := Set.mem_iUnion₂.mp hy
    have hd : Metric.hausdorffDist (B i : Set X) (A i : Set X) < r := by
      rw [← NonemptyCompacts.dist_eq, dist_comm]; exact hAB i his
    obtain ⟨x, hxi, hyx⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hyi hd (edist_ne_top (B i) (A i))
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨i, his, hxi⟩, hyx.le⟩

private lemma partition_weights_pos {N : ℕ} {α : Fin (N + 1) → unitInterval}
    (hα0 : α 0 = 0) (hα_mono : StrictMono α) (i : Fin N) : 0 < α i.succ := by
  rw [← hα0]; exact hα_mono (Fin.succ_pos i)

private lemma partition_weights_top {N : ℕ} (hN : 0 < N) {α : Fin (N + 1) → unitInterval}
    (hαN : α ⟨N, Nat.lt_succ_self N⟩ = 1) : ∃ i : Fin N, α i.succ = 1 := by
  refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ?_⟩
  have heq : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ = ⟨N, Nat.lt_succ_self N⟩ :=
    Fin.ext (Nat.sub_add_cancel hN)
  rw [heq, hαN]

/-- If $0 = \alpha_0 < \alpha_1 < \dots < \alpha_N = 1$ is an $(\varepsilon / 2)$-level partition of
`u` and `dist (K i) (u.levelCompact (α i.succ)) < ε / 2` for every `i`, then `maxWeighted` of `K`
lies within `supDist < ε` of `u`. -/
private lemma supDist_maxWeighted_lt {X : Type*} [MetricSpace X] (u : NormalFuzzySet X)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 0 < N) {α : Fin (N + 1) → unitInterval}
    (hα0 : α 0 = 0) (hαN : α ⟨N, Nat.lt_succ_self N⟩ = 1) (hα_mono : StrictMono α)
    (hα_Ioc : ∀ i : Fin N, ∀ β ∈ Set.Ioc (α i.castSucc) (α i.succ),
      dist (u.levelCompact β) (u.levelCompact (α i.succ)) < ε / 2)
    (hα_zero : dist (u.levelCompact 0) (u.levelCompact (α ⟨1, Nat.succ_lt_succ hN⟩)) ≤ ε / 2)
    {K : Fin N → NonemptyCompacts X}
    (hK : ∀ i : Fin N, dist (K i) (u.levelCompact (α i.succ)) < ε / 2) :
    supDist u (NormalFuzzySet.maxWeighted hN (fun i ↦ α i.succ)
      (partition_weights_pos hα0 hα_mono) (partition_weights_top hN hαN) K) < ε := by
  classical
  let wt : Fin N → unitInterval := fun i ↦ α i.succ
  have hUnivNe : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  let M : ℝ := Finset.univ.sup' hUnivNe fun i ↦ dist (u.levelCompact (wt i)) (K i)
  have hM_lt : M < ε / 2 := (Finset.sup'_lt_iff hUnivNe).mpr fun i _ ↦ by
    rw [dist_comm]; exact hK i
  have hM_nonneg : 0 ≤ M := dist_nonneg.trans
    (Finset.le_sup' (fun i ↦ dist (u.levelCompact (wt i)) (K i)) (Finset.mem_univ ⟨0, hN⟩))
  let r : ℝ := (M + ε / 2) / 2
  have hr_pos : 0 < r := by positivity
  have hMr : M < r := by dsimp [r]; linarith
  have hr_lt : r < ε / 2 := by dsimp [r]; linarith
  have h_step : ∀ β : unitInterval,
      ∃ i₀ : Fin N, dist (u.levelCompact β) (u.levelCompact (wt i₀)) ≤ ε / 2 ∧
        ∀ l : Fin N, β ≤ wt l ↔ i₀ ≤ l := fun β ↦ by
    by_cases hβ0 : β = 0
    · refine ⟨⟨0, hN⟩, ?_, fun l ↦
        ⟨fun _ ↦ show (0 : ℕ) ≤ l.val from Nat.zero_le l.val,
          fun _ ↦ hβ0 ▸ unitInterval.nonneg'⟩⟩
      subst hβ0
      have h1 : (⟨0, hN⟩ : Fin N).succ = ⟨1, Nat.succ_lt_succ hN⟩ := rfl
      simpa only [wt, h1] using hα_zero
    · let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ β ≤ wt i
      have hSne : S.Nonempty := by
        obtain ⟨i_top, hi_top⟩ := partition_weights_top hN hαN
        refine ⟨i_top, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp only [wt]; rw [hi_top]; exact unitInterval.le_one'
      let i₀ : Fin N := S.min' hSne
      have hi₀_le : β ≤ wt i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hcast_lt : α i₀.castSucc < β := by
        by_cases hi₀0 : i₀.val = 0
        · rw [show i₀.castSucc = 0 from Fin.ext hi₀0, hα0]
          exact unitInterval.pos_iff_ne_zero.mpr hβ0
        · let j : Fin N := ⟨i₀.val - 1, by omega⟩
          have hj_lt : j < i₀ := show i₀.val - 1 < i₀.val by omega
          have hj_not : j ∉ S := fun hjS ↦ not_le_of_gt hj_lt (Finset.min'_le S j hjS)
          have hwt_lt : wt j < β := not_le.mp fun hle ↦
            hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
          have hjsucc : j.succ = i₀.castSucc := Fin.ext (by dsimp [j]; omega)
          dsimp only [wt] at hwt_lt; rwa [hjsucc] at hwt_lt
      exact ⟨i₀, (hα_Ioc i₀ β ⟨hcast_lt, hi₀_le⟩).le, fun l ↦
        ⟨fun hβl ↦ Finset.min'_le S l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hβl⟩),
          fun hil ↦ hi₀_le.trans (hα_mono.monotone (Fin.succ_le_succ_iff.mpr hil))⟩⟩
  refine (supDist_le (r := ε / 2 + r) fun β ↦ ?_).trans_lt (by linarith)
  obtain ⟨i₀, hd_β, h_iff⟩ := h_step β
  refine (dist_triangle _ (u.levelCompact (wt i₀)) _).trans (add_le_add hd_β ?_)
  rw [NonemptyCompacts.dist_eq, NormalFuzzySet.coe_levelCompact,
    NormalFuzzySet.coe_levelCompact, NormalFuzzySet.levelCut_maxWeighted]
  have hu_eq : u.levelCut (wt i₀) =
      ⋃ l ∈ {l : Fin N | i₀ ≤ l}, (u.levelCompact (wt l) : Set X) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, NormalFuzzySet.coe_levelCompact]
    exact ⟨fun hx ↦ ⟨i₀, le_rfl, hx⟩, fun ⟨l, hil, hxl⟩ ↦
      u.levelCut_antitone (hα_mono.monotone (Fin.succ_le_succ_iff.mpr hil)) hxl⟩
  have hv_eq : (⋃ l ∈ {l : Fin N | β ≤ wt l}, (K l : Set X)) =
      ⋃ l ∈ {l : Fin N | i₀ ≤ l}, (K l : Set X) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, h_iff]
  rw [hu_eq, hv_eq]
  exact hausdorffDist_biUnion_le {l : Fin N | i₀ ≤ l} (fun l ↦ u.levelCompact (wt l)) K hr_pos
    fun l _ ↦ (Finset.le_sup' (fun i ↦ dist (u.levelCompact (wt i)) (K i))
      (Finset.mem_univ l)).trans_lt hMr

/-- Bounding the $m$-th Zadeh iterate distance on `FuzzySupSpace X` for `maxWeighted` in terms of
the Hausdorff iterate distances of its compact building blocks `K i`. -/
private lemma dist_zadehMap_iterate_maxWeighted_le {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) {N : ℕ} (hN : 0 < N) (wt : Fin N → unitInterval)
    (hwt_pos : ∀ i, 0 < wt i) (hwt_top : ∃ i, wt i = 1)
    (K : Fin N → NonemptyCompacts X) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (hK : ∀ i : Fin N, dist ((hyperExt f hf)^[m] (K i)) (K i) < r) :
    let v : FuzzySupSpace X :=
      FuzzySupSpace.ofNormal (NormalFuzzySet.maxWeighted hN wt hwt_pos hwt_top K)
    dist ((FuzzySupSpace.zadehMap f hf)^[m] v) v ≤ r := by
  intro v
  refine FuzzySupSpace.dist_le_of_forall fun β ↦ ?_
  rw [FuzzySupSpace.zadehMap_iterate, FuzzySupSpace.toNormal_zadehMap,
    FuzzySupSpace.toNormal_ofNormal, NormalFuzzySet.levelCompact_zadehMap,
    NonemptyCompacts.dist_eq, NonemptyCompacts.coe_map, NormalFuzzySet.coe_levelCompact,
    NormalFuzzySet.levelCut_maxWeighted, Set.image_iUnion₂]
  have himg : (⋃ i ∈ {i : Fin N | β ≤ wt i}, f^[m] '' (K i : Set X)) =
      ⋃ i ∈ {i : Fin N | β ≤ wt i}, ((hyperExt f hf)^[m] (K i) : Set X) := by
    ext x; simp only [Set.mem_iUnion, hyperExt_iterate, NonemptyCompacts.coe_map]
  rw [himg]
  exact hausdorffDist_biUnion_le {i : Fin N | β ≤ wt i}
    (fun i ↦ (hyperExt f hf)^[m] (K i)) K hr fun i _ ↦ hK i

/-- Given $u \in \mathcal{F}_\infty(X)$, $\varepsilon > 0$, and dense subsets $S_M \subseteq X^M$
for every $M > 0$, constructs $M > 0$, $x \in S_M$, and $v \in \mathcal{B}_\infty(u, \varepsilon)$
whose $d_\infty$-iterates track the coordinate iterates of $x$. -/
private lemma exists_maxWeighted_rangeCompact_ball {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) (S : ∀ M : ℕ, Set (Fin M → X))
    (hdense : ∀ M : ℕ, 0 < M → Dense (S M)) (u : FuzzySupSpace X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (x : Fin M → X) (v : FuzzySupSpace X),
      x ∈ S M ∧ v ∈ Metric.ball u ε ∧
      ∀ (m : ℕ) {η : ℝ}, 0 < η →
        (∀ j : Fin M, dist (f^[m] (x j)) (x j) < η / 3) →
          dist ((FuzzySupSpace.zadehMap f hf)^[m] v) v < η := by
  classical
  obtain ⟨N, hN, α, hα0, hαN, hα_mono, hα_Ioc, hα_zero⟩ :=
    u.toNormal.exists_levelPartition_dist_lt (half_pos hε)
  have hbasis : ∀ i : Fin N, ∃ (k : ℕ) (_ : 1 ≤ k) (U : Fin k → Set X),
      (∀ r, IsOpen (U r)) ∧
      u.toNormal.levelCompact (α i.succ) ∈ NonemptyCompacts.vietorisBasic U ∧
      NonemptyCompacts.vietorisBasic U ⊆
        Metric.ball (u.toNormal.levelCompact (α i.succ)) (ε / 2) := fun i ↦ by
    obtain ⟨B, ⟨k, hk, U, hUo, rfl⟩, huB, hBball⟩ :=
      (NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis (X := X)).exists_subset_of_mem_open
        (Metric.mem_ball_self (half_pos hε)) Metric.isOpen_ball
    exact ⟨k, hk, U, hUo, huB, hBball⟩
  choose k hk U hUo huU hUball using hbasis
  let M : ℕ := Fintype.card (Σ i : Fin N, Fin (k i))
  have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨⟨⟨0, hN⟩, ⟨0, hk _⟩⟩⟩
  let e : (Σ i : Fin N, Fin (k i)) ≃ Fin M := Fintype.equivFin (Σ i : Fin N, Fin (k i))
  let V : Fin M → Set X := fun m ↦ U (e.symm m).1 (e.symm m).2
  have hVo : IsOpen (Set.univ.pi V) := isOpen_set_pi Set.finite_univ fun _ _ ↦ hUo _ _
  have hVne : (Set.univ.pi V).Nonempty := Set.univ_pi_nonempty_iff.mpr fun m ↦ by
    obtain ⟨x, _, hxU⟩ :=
      (NonemptyCompacts.mem_vietorisBasic_iff.mp (huU (e.symm m).1)).2 (e.symm m).2
    exact ⟨x, hxU⟩
  obtain ⟨x, hxV, hxS⟩ := (hdense M hM).inter_open_nonempty (Set.univ.pi V) hVo hVne
  let K : Fin N → NonemptyCompacts X := fun i ↦ rangeCompact (hk i) fun r ↦ x (e ⟨i, r⟩)
  have hK_ball : ∀ i : Fin N, dist (K i) (u.toNormal.levelCompact (α i.succ)) < ε / 2 := fun i ↦
    Metric.mem_ball.mp <| hUball i <| rangeCompact_mem_vietorisBasic (hk i) fun r ↦ by
      have h := hxV (e ⟨i, r⟩) (Set.mem_univ _)
      dsimp only [V] at h; rwa [Equiv.symm_apply_apply] at h
  let v : FuzzySupSpace X := FuzzySupSpace.ofNormal
    (NormalFuzzySet.maxWeighted hN (fun i ↦ α i.succ)
      (partition_weights_pos hα0 hα_mono) (partition_weights_top hN hαN) K)
  have hv_ball : v ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, dist_comm, FuzzySupSpace.dist_eq, FuzzySupSpace.toNormal_ofNormal]
    exact supDist_maxWeighted_lt u.toNormal hε hN hα0 hαN hα_mono hα_Ioc hα_zero hK_ball
  refine ⟨M, hM, x, v, hxS, hv_ball, fun m η hη hcoord ↦ ?_⟩
  have hK_iter : ∀ i : Fin N, dist ((hyperExt f hf)^[m] (K i)) (K i) < η / 2 := fun i ↦
    (dist_hyperExt_iterate_rangeCompact_le hf (hk i) (fun r ↦ x (e ⟨i, r⟩)) m
      (by positivity : (0 : ℝ) ≤ η / 3) fun r ↦ (hcoord (e ⟨i, r⟩)).le).trans_lt (by linarith)
  exact (dist_zadehMap_iterate_maxWeighted_le hf hN (fun i ↦ α i.succ)
    (partition_weights_pos hα0 hα_mono) (partition_weights_top hN hαN) K m
    (half_pos hη) hK_iter).trans_lt (half_lt_self hη)

end MaxWeightedEstimates

/-! ### Non-Complete Topological and Metric Implications -/

section RemarkPointRec

/-- On any topological space `X`, if every positive finite product $f_{(N)}$ is
point-recurrent, then the hyperextension $\overline{f}$ on `NonemptyCompacts X` is
point-recurrent. -/
theorem remark_point_rec_hyperspace_of_prod {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f)
    (hprod : ∀ N : ℕ, 0 < N → Dynamics.IsPointRecurrent (Dynamics.prodMap f N)) :
    Dynamics.IsPointRecurrent (hyperExt f hf) := by
  rw [Dynamics.isPointRecurrent_iff]
  refine (dense_rangeCompact_of_forall_prod_dense
    (fun N ↦ Dynamics.recurrentSet (Dynamics.prodMap f N))
    fun N hN ↦ Dynamics.isPointRecurrent_iff.mp (hprod N hN)).mono ?_
  rintro _ ⟨N, hN, x, hxrec, rfl⟩
  rw [Dynamics.recurrentSet_def, Set.mem_ofPred_eq] at hxrec ⊢
  exact isRecurrentPt_rangeCompact hf hN hxrec

/-- On any topological space `X`, if every positive finite product $f_{(N)}$ is
$\mathcal{AP}$-recurrent, then the hyperextension $\overline{f}$ on `NonemptyCompacts X` is
$\mathcal{AP}$-recurrent. -/
theorem remark_ap_rec_hyperspace_of_prod {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f)
    (hprod : ∀ N : ℕ, 0 < N → Dynamics.IsAPRecurrent (Dynamics.prodMap f N)) :
    Dynamics.IsAPRecurrent (hyperExt f hf) := by
  rw [Dynamics.isAPRecurrent_iff]
  refine (dense_rangeCompact_of_forall_prod_dense
    (fun N ↦ Dynamics.apRecurrentSet (Dynamics.prodMap f N))
    fun N hN ↦ Dynamics.isAPRecurrent_iff.mp (hprod N hN)).mono ?_
  rintro _ ⟨N, hN, x, hxrec, rfl⟩
  rw [Dynamics.mem_apRecurrentSet_iff] at hxrec ⊢
  exact isAPRecurrentPt_rangeCompact hf hN hxrec

/-- On any metric space `X`, if every positive finite product $f_{(N)}$ is point-recurrent,
then Zadeh's extension $\widehat{f}$ on `FuzzySupSpace X` is point-recurrent. -/
theorem remark_point_rec_fuzzySup_of_prod {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f)
    (hprod : ∀ N : ℕ, 0 < N → Dynamics.IsPointRecurrent (Dynamics.prodMap f N)) :
    Dynamics.IsPointRecurrent (FuzzySupSpace.zadehMap f hf) := by
  refine Dynamics.isPointRecurrent_iff.mpr (Metric.dense_iff.mpr fun u ε hε ↦ ?_)
  obtain ⟨M, _, x, v, hxrec, hv_ball, hv_track⟩ := exists_maxWeighted_rangeCompact_ball hf
    (fun M ↦ Dynamics.recurrentSet (Dynamics.prodMap f M))
    (fun M hM ↦ Dynamics.isPointRecurrent_iff.mp (hprod M hM)) u hε
  refine ⟨v, hv_ball, ?_⟩
  rw [Dynamics.recurrentSet_def, Set.mem_ofPred_eq, Dynamics.isRecurrentPt_iff_forall_nhds]
    at hxrec ⊢
  intro W hW L
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨n, hnL, hnP⟩ := hxrec (Set.univ.pi fun m ↦ Metric.ball (x m) (η / 3))
    ((isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).mem_nhds
      fun _ _ ↦ Metric.mem_ball_self (by positivity)) L
  refine ⟨n, hnL, hηW (Metric.mem_ball.mpr (hv_track n hη fun j ↦ ?_))⟩
  have hj := hnP j (Set.mem_univ j); rwa [Dynamics.prodMap_iterate, Metric.mem_ball] at hj

/-- On any metric space `X`, if every positive finite product $f_{(N)}$ is
$\mathcal{AP}$-recurrent, then Zadeh's extension $\widehat{f}$ on `FuzzySupSpace X` is
$\mathcal{AP}$-recurrent. -/
theorem remark_ap_rec_fuzzySup_of_prod {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f)
    (hprod : ∀ N : ℕ, 0 < N → Dynamics.IsAPRecurrent (Dynamics.prodMap f N)) :
    Dynamics.IsAPRecurrent (FuzzySupSpace.zadehMap f hf) := by
  refine Dynamics.isAPRecurrent_iff.mpr (Metric.dense_iff.mpr fun u ε hε ↦ ?_)
  obtain ⟨M, _, x, v, hxrec, hv_ball, hv_track⟩ := exists_maxWeighted_rangeCompact_ball hf
    (fun M ↦ Dynamics.apRecurrentSet (Dynamics.prodMap f M))
    (fun M hM ↦ Dynamics.isAPRecurrent_iff.mp (hprod M hM)) u hε
  refine ⟨v, hv_ball, ?_⟩
  rw [Dynamics.mem_apRecurrentSet_iff, Dynamics.isAPRecurrentPt_iff] at hxrec ⊢
  intro W hW ℓ hℓ
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨n₀, n, hn, hnP⟩ := hxrec (Set.univ.pi fun m ↦ Metric.ball (x m) (η / 3))
    ((isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).mem_nhds
      fun _ _ ↦ Metric.mem_ball_self (by positivity)) ℓ hℓ
  refine ⟨n₀, n, hn, fun r hr ↦ hηW (Metric.mem_ball.mpr (hv_track (n₀ + r * n) hη fun j ↦ ?_))⟩
  have hj := hnP r hr j (Set.mem_univ j); rwa [Dynamics.prodMap_iterate, Metric.mem_ball] at hj

private lemma semiconj_supToSkorokhod {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f) :
    Function.Semiconj (FuzzySkorokhodSpace.equivFuzzySupSpace.symm :
      FuzzySupSpace X → FuzzySkorokhodSpace X)
      (FuzzySupSpace.zadehMap f hf) (FuzzySkorokhodSpace.zadehMap f hf) := fun u ↦ by
  rw [FuzzySkorokhodSpace.equivFuzzySupSpace_symm_apply,
    FuzzySkorokhodSpace.equivFuzzySupSpace_symm_apply, FuzzySupSpace.toNormal_zadehMap,
    FuzzySkorokhodSpace.zadehMap_def, FuzzySkorokhodSpace.toNormal_ofNormal]

/-- On any metric space `X`, point-recurrence of $\widehat{f}$ on `FuzzySupSpace X` implies
point-recurrence of $\widehat{f}$ on `FuzzySkorokhodSpace X`. -/
theorem remark_point_rec_fuzzySkorokhod_of_fuzzySup {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) (hsup : Dynamics.IsPointRecurrent (FuzzySupSpace.zadehMap f hf)) :
    Dynamics.IsPointRecurrent (FuzzySkorokhodSpace.zadehMap f hf) :=
  isPointRecurrent_of_semiconj_surjective FuzzySkorokhodSpace.continuous_supToSkorokhod
    FuzzySkorokhodSpace.equivFuzzySupSpace.symm.surjective (semiconj_supToSkorokhod hf) hsup

/-- On any metric space `X`, $\mathcal{AP}$-recurrence of $\widehat{f}$ on `FuzzySupSpace X`
implies $\mathcal{AP}$-recurrence of $\widehat{f}$ on `FuzzySkorokhodSpace X`. -/
theorem remark_ap_rec_fuzzySkorokhod_of_fuzzySup {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) (hsup : Dynamics.IsAPRecurrent (FuzzySupSpace.zadehMap f hf)) :
    Dynamics.IsAPRecurrent (FuzzySkorokhodSpace.zadehMap f hf) :=
  isAPRecurrent_of_semiconj_surjective FuzzySkorokhodSpace.continuous_supToSkorokhod
    FuzzySkorokhodSpace.equivFuzzySupSpace.symm.surjective (semiconj_supToSkorokhod hf) hsup

private lemma levelCompact_one_hyperExt_iterate {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) (u : FuzzySkorokhodSpace X) (m : ℕ) :
    ((FuzzySkorokhodSpace.zadehMap f hf)^[m] u).toNormal.levelCompact 1 =
      (hyperExt f hf)^[m] (u.toNormal.levelCompact 1) := by
  rw [FuzzySkorokhodSpace.zadehMap_iterate, FuzzySkorokhodSpace.toNormal_zadehMap,
    NormalFuzzySet.levelCompact_zadehMap, hyperExt_iterate]

private lemma dist_hyperExt_iterate_levelCompact_one_lt_of_mem_ball {X : Type*} [MetricSpace X]
    {f : X → X} (hf : Continuous f) {K : NonemptyCompacts X} {ε : ℝ} {u : FuzzySkorokhodSpace X}
    {m : ℕ} (hm : (FuzzySkorokhodSpace.zadehMap f hf)^[m] u ∈
      Metric.ball (FuzzySkorokhodSpace.ofCompact K) ε) :
    dist ((hyperExt f hf)^[m] (u.toNormal.levelCompact 1)) K < ε := by
  rw [Metric.mem_ball, dist_comm, FuzzySkorokhodSpace.dist_ofCompact_left] at hm
  have hle := dist_levelCompact_le_supDist (NormalFuzzySet.ofCompact K)
    ((FuzzySkorokhodSpace.zadehMap f hf)^[m] u).toNormal 1
  rw [NormalFuzzySet.levelCompact_ofCompact, levelCompact_one_hyperExt_iterate hf u m,
    dist_comm] at hle
  exact hle.trans_lt hm

/-- On any metric space `X`, point-recurrence of $\widehat{f}$ on `FuzzySkorokhodSpace X` implies
point-recurrence of $\overline{f}$ on `NonemptyCompacts X` via $L := u_1$ for
$u \in \mathcal{B}_0(\chi_K, \varepsilon)$. -/
theorem remark_point_rec_hyperspace_of_fuzzySkorokhod {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) (hsko : Dynamics.IsPointRecurrent (FuzzySkorokhodSpace.zadehMap f hf)) :
    Dynamics.IsPointRecurrent (hyperExt f hf) := by
  refine Dynamics.isPointRecurrent_iff.mpr (Metric.dense_iff.mpr fun K ε hε ↦ ?_)
  obtain ⟨u, hu_ball, hu_rec⟩ := (Metric.dense_iff.mp (Dynamics.isPointRecurrent_iff.mp hsko))
    (FuzzySkorokhodSpace.ofCompact K) ε hε
  let L : NonemptyCompacts X := u.toNormal.levelCompact 1
  refine ⟨L, Metric.mem_ball.mpr
    (dist_hyperExt_iterate_levelCompact_one_lt_of_mem_ball hf (m := 0) hu_ball), ?_⟩
  rw [Dynamics.recurrentSet_def, Set.mem_ofPred_eq, Dynamics.isRecurrentPt_iff_forall_nhds]
    at hu_rec ⊢
  intro W hW M
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨n, hnM, hnu⟩ := hu_rec (Metric.ball u δ) (Metric.ball_mem_nhds u hδ) M
  refine ⟨n, hnM, hδW (Metric.mem_ball.mpr ?_)⟩
  rw [← levelCompact_one_hyperExt_iterate hf u n]
  exact (FuzzySkorokhodSpace.dist_levelCompact_one_le_dist _ u).trans_lt (Metric.mem_ball.mp hnu)

/-- On any metric space `X`, $\mathcal{AP}$-recurrence of $\widehat{f}$ on `FuzzySkorokhodSpace X`
implies $\mathcal{AP}$-recurrence of $\overline{f}$ on `NonemptyCompacts X` via $L := u_1$. -/
theorem remark_ap_rec_hyperspace_of_fuzzySkorokhod {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) (hsko : Dynamics.IsAPRecurrent (FuzzySkorokhodSpace.zadehMap f hf)) :
    Dynamics.IsAPRecurrent (hyperExt f hf) := by
  refine Dynamics.isAPRecurrent_iff.mpr (Metric.dense_iff.mpr fun K ε hε ↦ ?_)
  obtain ⟨u, hu_ball, hu_rec⟩ := (Metric.dense_iff.mp (Dynamics.isAPRecurrent_iff.mp hsko))
    (FuzzySkorokhodSpace.ofCompact K) ε hε
  let L : NonemptyCompacts X := u.toNormal.levelCompact 1
  refine ⟨L, Metric.mem_ball.mpr
    (dist_hyperExt_iterate_levelCompact_one_lt_of_mem_ball hf (m := 0) hu_ball), ?_⟩
  rw [Dynamics.mem_apRecurrentSet_iff, Dynamics.isAPRecurrentPt_iff] at hu_rec ⊢
  intro W hW ℓ hℓ
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨n₀, n, hn, hnu⟩ := hu_rec (Metric.ball u δ) (Metric.ball_mem_nhds u hδ) ℓ hℓ
  refine ⟨n₀, n, hn, fun j hj ↦ hδW (Metric.mem_ball.mpr ?_)⟩
  rw [← levelCompact_one_hyperExt_iterate hf u (n₀ + j * n)]
  exact (FuzzySkorokhodSpace.dist_levelCompact_one_le_dist _ u).trans_lt
    (Metric.mem_ball.mp (hnu j hj))

end RemarkPointRec

/-! ### Point and $\mathcal{AP}$-Recurrence on Complete Metric Spaces -/

section CompletePointAndAPRecurrence

/-- For a continuous self-map $f : X \to X$ on a complete metric space, point-recurrence of all
finite products $f_{(N)}$ ($N > 0$), point-recurrence of $\overline{f}$ on $\mathcal{K}(X)$,
point-recurrence of $\widehat{f}$ on $\mathcal{F}_\infty(X)$, and point-recurrence of
$\widehat{f}$ on $\mathcal{F}_0(X)$ are mutually equivalent. -/
theorem corollary_point_rec {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → X}
    (hf : Continuous f) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsPointRecurrent (Dynamics.prodMap f N),
        Dynamics.IsPointRecurrent (hyperExt f hf),
        Dynamics.IsPointRecurrent (FuzzySupSpace.zadehMap f hf),
        Dynamics.IsPointRecurrent (FuzzySkorokhodSpace.zadehMap f hf) ] := by
  have _ : IsCompletelyMetrizableSpace (NonemptyCompacts X) :=
    TopologicalSpace.NonemptyCompacts.instIsCompletelyMetrizableSpace
  have _ : CompleteSpace (FuzzySupSpace X) := FuzzySupSpace.instCompleteSpace
  have _ : IsCompletelyMetrizableSpace (FuzzySkorokhodSpace X) :=
    FuzzySkorokhodSpace.instIsCompletelyMetrizableSpace
  tfae_have 1 → 3 := remark_point_rec_fuzzySup_of_prod hf
  tfae_have 3 → 4 := fun h3 ↦ by
    have htop3 : Dynamics.IsTopologicallyRecurrent (FuzzySupSpace.zadehMap f hf) :=
      (Dynamics.isPointRecurrent_iff_isTopologicallyRecurrent_of_completeSpace
        (FuzzySupSpace.continuous_zadehMap hf)).mp h3
    have hsko := remark_point_rec_fuzzySkorokhod_of_fuzzySup hf
      ((Dynamics.isPointRecurrent_iff_isTopologicallyRecurrent_of_completeSpace
        (FuzzySupSpace.continuous_zadehMap hf)).mpr htop3)
    exact (Dynamics.isPointRecurrent_iff_isTopologicallyRecurrent_of_completelyMetrizable
      (FuzzySkorokhodSpace.continuous_zadehMap hf)).mpr hsko.isTopologicallyRecurrent
  tfae_have 4 → 2 := remark_point_rec_hyperspace_of_fuzzySkorokhod hf
  tfae_have 2 → 1 := fun h2 N hN ↦ by
    have htopK : Dynamics.IsTopologicallyRecurrent (hyperExt f hf) :=
      (Dynamics.isPointRecurrent_iff_isTopologicallyRecurrent_of_completelyMetrizable
        hf.nonemptyCompacts_map).mp h2
    have hprodK : ∀ M : ℕ, 0 < M → Dynamics.IsTopologicallyRecurrent (Dynamics.prodMap f M) :=
      ((corollary_K_rec_topological hf).out 3 1).mp htopK
    exact (Dynamics.isPointRecurrent_iff_isTopologicallyRecurrent_of_completeSpace
      (Dynamics.continuous_prodMap hf N)).mpr (hprodK N hN)
  tfae_finish

/-- For a continuous self-map $f : X \to X$ on a complete metric space, $\mathcal{AP}$-recurrence
of all finite products $f_{(N)}$ ($N > 0$), $\mathcal{AP}$-recurrence of $\overline{f}$ on
$\mathcal{K}(X)$, $\mathcal{AP}$-recurrence of $\widehat{f}$ on $\mathcal{F}_\infty(X)$, and
$\mathcal{AP}$-recurrence of $\widehat{f}$ on $\mathcal{F}_0(X)$ are mutually equivalent. -/
theorem corollary_ap_rec {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → X}
    (hf : Continuous f) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsAPRecurrent (Dynamics.prodMap f N),
        Dynamics.IsAPRecurrent (hyperExt f hf),
        Dynamics.IsAPRecurrent (FuzzySupSpace.zadehMap f hf),
        Dynamics.IsAPRecurrent (FuzzySkorokhodSpace.zadehMap f hf) ] := by
  have _ : IsCompletelyMetrizableSpace (NonemptyCompacts X) :=
    TopologicalSpace.NonemptyCompacts.instIsCompletelyMetrizableSpace
  have _ : CompleteSpace (FuzzySupSpace X) := FuzzySupSpace.instCompleteSpace
  have _ : IsCompletelyMetrizableSpace (FuzzySkorokhodSpace X) :=
    FuzzySkorokhodSpace.instIsCompletelyMetrizableSpace
  tfae_have 1 → 3 := remark_ap_rec_fuzzySup_of_prod hf
  tfae_have 3 → 4 := fun h3 ↦ by
    have hmult3 : Dynamics.IsMultiplyRecurrentSystem (FuzzySupSpace.zadehMap f hf) :=
      (Dynamics.isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completeSpace
        (FuzzySupSpace.continuous_zadehMap hf)).mp h3
    have hsko := remark_ap_rec_fuzzySkorokhod_of_fuzzySup hf
      ((Dynamics.isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completeSpace
        (FuzzySupSpace.continuous_zadehMap hf)).mpr hmult3)
    exact (Dynamics.isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completelyMetrizable
      (FuzzySkorokhodSpace.continuous_zadehMap hf)).mpr hsko.isMultiplyRecurrentSystem
  tfae_have 4 → 2 := remark_ap_rec_hyperspace_of_fuzzySkorokhod hf
  tfae_have 2 → 1 := fun h2 N hN ↦ by
    have hmultK : Dynamics.IsMultiplyRecurrentSystem (hyperExt f hf) :=
      (Dynamics.isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completelyMetrizable
        hf.nonemptyCompacts_map).mp h2
    have hprodK : ∀ M : ℕ, 0 < M → Dynamics.IsMultiplyRecurrentSystem (Dynamics.prodMap f M) :=
      ((corollary_K_rec_multiple hf).out 3 1).mp hmultK
    exact (Dynamics.isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completeSpace
      (Dynamics.continuous_prodMap hf N)).mpr (hprodK N hN)
  tfae_finish

end CompletePointAndAPRecurrence

/-! ### Quasi-Rigidity -/

section QuasiRigidity

/-- On any topological space `X`, if $f : X \to X$ is quasi-rigid, then its Vietoris
hyperextension $\overline{f}$ on `NonemptyCompacts X` is quasi-rigid. -/
theorem remark_quasi_rigid_hyperspace_of_topological {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) (hqr : Dynamics.IsQuasiRigid f) :
    Dynamics.IsQuasiRigid (hyperExt f hf) := by
  rw [Dynamics.isQuasiRigid_iff] at hqr ⊢
  obtain ⟨n, Y, hn_mono, hn_pos, hY_dense, hY_tend⟩ := hqr
  refine ⟨n, {K | ∃ (N : ℕ) (hN : 0 < N) (x : Fin N → X),
    x ∈ Set.univ.pi (fun _ ↦ Y) ∧ K = rangeCompact hN x}, hn_mono, hn_pos,
    dense_rangeCompact_of_forall_prod_dense _ fun _ _ ↦ dense_pi Set.univ fun _ _ ↦ hY_dense, ?_⟩
  rintro _ ⟨N, hN, x, hxY, rfl⟩
  exact tendsto_hyperExt_rangeCompact hf hN fun j ↦ hY_tend (x j) (hxY j (Set.mem_univ j))

/-- On any metric space `X` (without completeness or separability), quasi-rigidity of
$\overline{f}$ on $\mathcal{K}(X)$, quasi-rigidity of $\widehat{f}$ on $\mathcal{F}_\infty(X)$,
and quasi-rigidity of $\widehat{f}$ on $\mathcal{F}_0(X)$ are mutually equivalent. -/
theorem remark_quasi_rigid_tfae_metric {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) :
    List.TFAE
      [ Dynamics.IsQuasiRigid (hyperExt f hf),
        Dynamics.IsQuasiRigid (FuzzySupSpace.zadehMap f hf),
        Dynamics.IsQuasiRigid (FuzzySkorokhodSpace.zadehMap f hf) ] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    rw [Dynamics.isQuasiRigid_iff] at h1 ⊢
    obtain ⟨n, 𝒴, hn_mono, hn_pos, h𝒴_dense, h𝒴_tend⟩ := h1
    refine ⟨n, {v | ∃ (N : ℕ) (hN : 0 < N) (wt : Fin N → unitInterval) (hwt_pos : ∀ i, 0 < wt i)
      (hwt_top : ∃ i, wt i = 1) (K : Fin N → NonemptyCompacts X), (∀ i, K i ∈ 𝒴) ∧
      v = FuzzySupSpace.ofNormal (NormalFuzzySet.maxWeighted hN wt hwt_pos hwt_top K)},
      hn_mono, hn_pos, Metric.dense_iff.mpr ?_, ?_⟩
    · intro u ε hε
      obtain ⟨N, hN, α, hα0, hαN, hα_mono, hα_Ioc, hα_zero⟩ :=
        u.toNormal.exists_levelPartition_dist_lt (half_pos hε)
      choose K hK_ball hK_𝒴 using fun i : Fin N ↦
        (Metric.dense_iff.mp h𝒴_dense) (u.toNormal.levelCompact (α i.succ)) (ε / 2) (half_pos hε)
      refine ⟨FuzzySupSpace.ofNormal (NormalFuzzySet.maxWeighted hN (fun i ↦ α i.succ)
        (partition_weights_pos hα0 hα_mono) (partition_weights_top hN hαN) K), ?_,
        N, hN, fun i ↦ α i.succ, partition_weights_pos hα0 hα_mono,
        partition_weights_top hN hαN, K, hK_𝒴, rfl⟩
      rw [Metric.mem_ball, dist_comm, FuzzySupSpace.dist_eq, FuzzySupSpace.toNormal_ofNormal]
      exact supDist_maxWeighted_lt u.toNormal hε hN hα0 hαN hα_mono hα_Ioc hα_zero
        fun i ↦ Metric.mem_ball.mp (hK_ball i)
    · rintro _ ⟨N, hN, wt, hwt_pos, hwt_top, K, hK_𝒴, rfl⟩
      refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
      refine (Filter.eventually_all.mpr fun i ↦
        Metric.tendsto_nhds.mp (h𝒴_tend (K i) (hK_𝒴 i)) (η / 2) (half_pos hη)).mono fun k hk ↦ ?_
      exact (dist_zadehMap_iterate_maxWeighted_le hf hN wt hwt_pos hwt_top K (n k)
        (half_pos hη) hk).trans_lt (half_lt_self hη)
  tfae_have 2 → 3 :=
    isQuasiRigid_of_semiconj_surjective FuzzySkorokhodSpace.continuous_supToSkorokhod
      FuzzySkorokhodSpace.equivFuzzySupSpace.symm.surjective (semiconj_supToSkorokhod hf)
  tfae_have 3 → 1 := fun h3 ↦ by
    rw [Dynamics.isQuasiRigid_iff] at h3 ⊢
    obtain ⟨n, 𝒵, hn_mono, hn_pos, h𝒵_dense, h𝒵_tend⟩ := h3
    refine ⟨n, (fun v : FuzzySkorokhodSpace X ↦ v.toNormal.levelCompact 1) '' 𝒵,
      hn_mono, hn_pos, Metric.dense_iff.mpr ?_, ?_⟩
    · intro K ε hε
      obtain ⟨v, hv_ball, hv_𝒵⟩ :=
        (Metric.dense_iff.mp h𝒵_dense) (FuzzySkorokhodSpace.ofCompact K) ε hε
      exact ⟨v.toNormal.levelCompact 1, Metric.mem_ball.mpr
        (dist_hyperExt_iterate_levelCompact_one_lt_of_mem_ball hf (m := 0) hv_ball), v, hv_𝒵, rfl⟩
    · rintro _ ⟨v, hv_𝒵, rfl⟩
      refine Metric.tendsto_nhds.mpr fun η hη ↦
        (Metric.tendsto_nhds.mp (h𝒵_tend v hv_𝒵) η hη).mono fun k hk ↦ ?_
      rw [← levelCompact_one_hyperExt_iterate hf v (n k)]
      exact (FuzzySkorokhodSpace.dist_levelCompact_one_le_dist _ v).trans_lt hk
  tfae_finish

/-- For a continuous self-map $f : X \to X$ on a separable complete metric space, quasi-rigidity of
$f$, quasi-rigidity of $\overline{f}$ on $\mathcal{K}(X)$, quasi-rigidity of $\widehat{f}$ on
$\mathcal{F}_\infty(X)$, and quasi-rigidity of $\widehat{f}$ on $\mathcal{F}_0(X)$ are mutually
equivalent. -/
theorem corollary_quasi_rigid {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    {f : X → X} (hf : Continuous f) :
    List.TFAE
      [ Dynamics.IsQuasiRigid f,
        Dynamics.IsQuasiRigid (hyperExt f hf),
        Dynamics.IsQuasiRigid (FuzzySupSpace.zadehMap f hf),
        Dynamics.IsQuasiRigid (FuzzySkorokhodSpace.zadehMap f hf) ] := by
  have _ : PolishSpace (NonemptyCompacts X) := TopologicalSpace.NonemptyCompacts.instPolishSpace
  have _ : PolishSpace (FuzzySkorokhodSpace X) := FuzzySkorokhodSpace.instPolishSpace
  have hmetric := remark_quasi_rigid_tfae_metric hf
  tfae_have 1 → 2 := remark_quasi_rigid_hyperspace_of_topological hf
  tfae_have 2 → 3 := (hmetric.out 1 2).mp
  tfae_have 3 → 4 := (hmetric.out 2 3).mp
  tfae_have 4 → 1 := fun h4 ↦ by
    have hpt : ∀ N : ℕ, 0 < N → Dynamics.IsPointRecurrent (Dynamics.prodMap f N) :=
      ((corollary_point_rec hf).out 4 1).mp h4.isPointRecurrent
    exact (Dynamics.isQuasiRigid_iff_forall_isPointRecurrent_prodMap hf).mpr hpt
  tfae_finish

end QuasiRigidity

end Papers.arxiv_2406_15826
