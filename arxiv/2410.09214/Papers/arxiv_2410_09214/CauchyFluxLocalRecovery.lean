module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxGoodCubeUnions

/-!
# Local Recovery of the Cauchy Flux, Main Equivalence Theorem, and Consequences

This module completes Section 9 (`\label{sec:flux_localrecovery}`, Theorems 9.1, 6.6, 9.5, and 9.6,
lines 2418–2432 and 3806–4441) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres,
*Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Approximation of $U \in \mathcal{O}_\mu$ by good-cube unions (`main.tex` lines 4116–4121)**:
  `exists_goodCubeUnion_exhaustion`.
- **Theorem 9.1 Step 1 (`\label{eq:Qeps_limit}`, `\label{eq:B_eps_k_vanishes}`, lines 4124–4231)**:
  `ae_parallelSet_cauchyFlux_tendsto_exhaustion`.
- **Parallel-set geometry of cubes and 2D counterexample to Euclidean $\Omega^\varepsilon$ cube
  covering (`main.tex` lines 4271–4302)**:
  `parallelSet_openCube_eq`, `exists_mem_parallelSet_ball_not_mem_parallelSet_openCube`,
  `exists_rat_openCube_parallelSet_mem_of_subset_parallelSet_sqrt`.
- **Theorem 9.1 (`\label{thm:flux_localrecovery}`, `\label{eq:flux_trace_equality}`,
  lines 3810–3818 and 4109–4320)**:
  `cauchyFluxMeasure_eq_normalTraceMeasure`, `local_recovery_constructedFluxField`.
- **Theorem 6.6 (`\label{maintheorem}`, `\label{eq:divF_sigma}`, `\label{eq:flux_localrecovery}`,
  lines 2418–2432 and 4325–4329)**:
  `existsUnique_representing_divMeasureField_of_isCauchyFlux`.

## Formalization notes

1. In Step 1 of the proof of Theorem 9.1 (`main.tex:4211–4212`, `arXiv:2410.09214v1`), the display
   writes $\partial U \cap \partial V_k$ (which is empty since $\overline{V_k} \subset U$); the
   set bounding $B_{\varepsilon, k} = \partial A_{\varepsilon, k} \cap \partial Q^\varepsilon \cap
   \partial(U \setminus \overline{V_k})$ is $\partial Q^\varepsilon \cap (\partial U \cup
   \partial V_k)$, whose disintegration integral still vanishes because both $\tilde{\mu}(\partial
   U) = 0$ and $\tilde{\mu}(\partial V_k) \le \mu(\partial V_k) = 0$.
2. In Step 3 of the proof of Theorem 9.1 (`main.tex:4291–4302`, `arXiv:2410.09214v1`), the claim
   that for every open $A \subseteq \Omega^\varepsilon$ and $x \in A$ there exists
   $Q_1^\varepsilon \in \mathcal{D}_\Omega^\varepsilon = \{Q(a,b)^\varepsilon : a, b \in
   \mathbb{Q}^n,\, Q(a,b) \Subset \Omega\}$ with $x \in Q_1^\varepsilon \Subset A$ treats
   $\Omega^\varepsilon$ in $\ell^\infty$ rather than Euclidean distance: on $\Omega = B_2(0)
   \subset \mathbb{R}^2$ ($n = 2 \ge 2$) at $\varepsilon = 11/10$, $x = (4/5, 0) \in
   \Omega^\varepsilon = B_{9/10}(0)$ belongs to no $Q(a,b)^\varepsilon$ with $Q(a,b) \Subset
   B_2(0)$ (`exists_mem_parallelSet_ball_not_mem_parallelSet_openCube`). The covering holds on
   $A \subseteq \Omega^{\sqrt{n}\,\varepsilon}$
   (`exists_rat_openCube_parallelSet_mem_of_subset_parallelSet_sqrt`), and Theorem 9.1 holds
   verbatim (`local_recovery_constructedFluxField`).
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
  TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Exhaustion of $U \in \mathcal{O}_\mu$ by good-cube unions and Step 1 of Theorem 9.1 -/

section StepOneLocalRecovery

variable {n : ℕ}

private lemma closure_parallelSet_subset_parallelSet_of_lt {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hlt : r₂ < r₁) :
    closure (parallelSet U r₁) ⊆ parallelSet U r₂ := by
  have hr₁ : 0 < r₁ := hr₂.trans hlt
  have hsub_compl : parallelSet U r₁ ⊆ {y | ENNReal.ofReal r₁ ≤ Metric.infEDist y Uᶜ} := by
    intro y hy
    rw [parallelSet_of_pos U hr₁] at hy
    rw [Set.mem_ofPred_eq, ← infEDist_frontier_eq_infEDist_compl hU hy.1]
    exact hy.2.le
  have hclosed : IsClosed {y : Euc (Fin n) | ENNReal.ofReal r₁ ≤ Metric.infEDist y Uᶜ} :=
    isClosed_Ici.preimage Metric.continuous_infEDist
  intro x hx
  have hge : ENNReal.ofReal r₁ ≤ Metric.infEDist x Uᶜ := closure_minimal hsub_compl hclosed hx
  have hxU : x ∈ U := by
    by_contra hxnot
    have h0 : Metric.infEDist x Uᶜ = 0 := Metric.infEDist_zero_of_mem hxnot
    exact (ENNReal.ofReal_pos.mpr hr₁).not_ge (h0 ▸ hge)
  rw [parallelSet_of_pos U hr₂]
  refine ⟨hxU, ?_⟩
  rw [infEDist_frontier_eq_infEDist_compl hU hxU]
  exact ((ENNReal.ofReal_lt_ofReal_iff hr₁).mpr hlt).trans_le hge

private lemma interior_closure_goodCubeUnion {Ω V : Set (Euc (Fin n))} {x₀ : Euc (Fin n)}
    (hV : V ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀)) :
    interior (closure V) = V := by
  obtain ⟨k, Q, hQ, hV_eq⟩ := mem_goodCubeUnionCollection.mp hV
  obtain ⟨_, refined, -, -, -, hcov⟩ := exists_elementary_goodCube_refinement x₀ hQ
  let a : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.1 i : ℝ)
  let b : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.2 i : ℝ)
  have hV_ref : V = interior (⋃ p ∈ refined, closure (openCube (a p) (b p))) := by
    rw [hV_eq, ← hcov]
  have hclosed : IsClosed (⋃ p ∈ refined, closure (openCube (a p) (b p))) :=
    isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  have hcl_eq : closure V = ⋃ p ∈ refined, closure (openCube (a p) (b p)) := by
    refine Subset.antisymm (hV_ref ▸ closure_minimal interior_subset hclosed)
      (iUnion₂_subset fun p hp ↦ ?_)
    rw [hV_ref]
    exact closure_mono (interior_maximal (subset_closure.trans
      (subset_biUnion_of_mem (u := fun q ↦ closure (openCube (a q) (b q))) hp))
      (isOpen_openCube _ _))
  rw [hcl_eq, ← hV_ref]

/-- **Exhaustion of an open set $U \Subset \Omega$ by $\mathcal{V}_\Omega$ (`main.tex`
lines 4117–4121)**: for every open $U \Subset \Omega$ and $x_0 \in \mathbb{R}^n$, there exists a
sequence $V : \mathbb{N} \to \mathrm{Set}\,(\mathbb{R}^n)$ in
`goodCubeUnionCollection (goodCubeCollection Ω x₀)` such that
$\overline{U^{2^{-k}}} \subseteq V_k \subseteq \overline{V_k} \subseteq U^{2^{-(k+1)}}$ and
$\bigcup_k V_k = \bigcup_k \overline{V_k} = U$. -/
theorem exists_goodCubeUnion_exhaustion {Ω U : Set (Euc (Fin n))} (x₀ : Euc (Fin n))
    (hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω) :
    ∃ V : ℕ → Set (Euc (Fin n)),
      (∀ k, V k ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀)) ∧
      (∀ k, IsOpen (V k) ∧ interior (closure (V k)) = V k) ∧
      (∀ k, closure (parallelSet U (((2 : ℝ) ^ k)⁻¹)) ⊆ V k ∧
        closure (V k) ⊆ parallelSet U (((2 : ℝ) ^ (k + 1))⁻¹)) ∧
      (∀ k, closure (V k) ⊆ V (k + 1)) ∧
      (⋃ k, V k) = U ∧ (⋃ k, closure (V k)) = U := by
  classical
  have hex_k (k : ℕ) : ∃ V : Set (Euc (Fin n)),
      V ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀) ∧
      closure (parallelSet U (((2 : ℝ) ^ k)⁻¹)) ⊆ V ∧
      closure V ⊆ parallelSet U (((2 : ℝ) ^ (k + 1))⁻¹) := by
    let r₁ : ℝ := ((2 : ℝ) ^ k)⁻¹
    let r₂ : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹
    have hr₂ : 0 < r₂ := by positivity
    have hlt : r₂ < r₁ := inv_strictAnti₀ (by positivity)
      (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k))
    have hr₁ : 0 < r₁ := hr₂.trans hlt
    let K := closure (parallelSet U r₁)
    let W := parallelSet U r₂
    have hK_cpt : IsCompact K := hUΩ.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (parallelSet_subset_self U hr₁.le))
    have hKW : K ⊆ W := closure_parallelSet_subset_parallelSet_of_lt hU hr₂ hlt
    have hW_open : IsOpen W := isOpen_parallelSet hU r₂
    have hWΩ : IsCompactlyContained W Ω := hUΩ.mono_left (parallelSet_subset_self U hr₂.le)
    let fam : Set (Set (Euc (Fin n))) :=
      {Q ∈ goodCubeCollection Ω x₀ | closure Q ⊆ W}
    have hW_eq : W = ⋃ Q ∈ fam, Q := (open_eq_biUnion_goodCubeCollection x₀ hW_open hWΩ).1
    have hopen_fam : ∀ Q ∈ fam, IsOpen Q := by
      rintro Q ⟨hQ_mem, -⟩
      obtain ⟨_, _, _, _, rfl⟩ := mem_goodCubeCollection.mp hQ_mem
      exact isOpen_openCube _ _
    have hK_cov_all : K ⊆ ⋃ Q : fam, Q.1 := fun x hx ↦ by
      obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hW_eq ▸ hKW hx)
      exact mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩
    obtain ⟨t, hK_cov⟩ := hK_cpt.elim_finite_subcover (fun Q : fam ↦ Q.1)
      (fun Q ↦ hopen_fam Q.1 Q.2) hK_cov_all
    let e := t.equivFin
    let Q_fn : Fin t.card → Set (Euc (Fin n)) := fun r ↦ ((e.symm r).1 : fam).1
    have hQ_mem (r : Fin t.card) : Q_fn r ∈ goodCubeCollection Ω x₀ :=
      ((e.symm r).1 : fam).2.1
    have hQ_cl (r : Fin t.card) : closure (Q_fn r) ⊆ W :=
      ((e.symm r).1 : fam).2.2
    let V := interior (⋃ r : Fin t.card, closure (Q_fn r))
    have hV_mem : V ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀) :=
      mem_goodCubeUnionCollection.mpr ⟨t.card, Q_fn, hQ_mem, rfl⟩
    have hunion_eq : (⋃ Q ∈ t, (Q : fam).1) = ⋃ r : Fin t.card, Q_fn r := by
      ext x; simp only [mem_iUnion, Q_fn]
      exact ⟨fun ⟨Q, hQt, hxQ⟩ ↦ ⟨e ⟨Q, hQt⟩, by simpa using hxQ⟩,
        fun ⟨r, hxr⟩ ↦ ⟨(e.symm r).1, (e.symm r).2, hxr⟩⟩
    have hKV : K ⊆ V := hK_cov.trans <| hunion_eq.trans_subset <|
      interior_maximal (iUnion_mono fun _ ↦ subset_closure)
        (isOpen_iUnion fun r ↦ hopen_fam (Q_fn r) ((e.symm r).1 : fam).2)
    have hcl_closed : IsClosed (⋃ r : Fin t.card, closure (Q_fn r)) :=
      isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    have hclV_sub : closure V ⊆ W :=
      (closure_minimal interior_subset hcl_closed).trans (iUnion_subset hQ_cl)
    exact ⟨V, hV_mem, hKV, hclV_sub⟩
  choose V hV_mem hV_sand using hex_k
  have hV_sub_U (k : ℕ) : closure (V k) ⊆ U :=
    (hV_sand k).2.trans (parallelSet_subset_self U (by positivity))
  have hunion_V : (⋃ k, V k) = U := by
    refine Subset.antisymm (iUnion_subset fun k ↦ subset_closure.trans (hV_sub_U k)) fun x hx ↦ ?_
    obtain ⟨r, hr_pos, hxr⟩ := mem_iUnion₂.mp (biUnion_parallelSet_pos hU ▸ hx)
    have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 r hr_pos).exists
    exact mem_iUnion.mpr ⟨k, (hV_sand k).1 (subset_closure (parallelSet_antitone U hk.le hxr))⟩
  refine ⟨V, hV_mem,
    fun k ↦ ⟨by obtain ⟨_, _, _, hVk⟩ := mem_goodCubeUnionCollection.mp (hV_mem k); rw [hVk]; exact
      isOpen_interior, interior_closure_goodCubeUnion (hV_mem k)⟩, hV_sand,
    fun k ↦ ((hV_sand k).2.trans subset_closure).trans (hV_sand (k + 1)).1,
    hunion_V, Subset.antisymm (iUnion_subset hV_sub_U)
      (hunion_V ▸ iUnion_mono fun _ ↦ subset_closure)⟩

private lemma pairwise_disjoint_frontier_parallelSet_local {Q : Set (Euc (Fin n))} (hQ : IsOpen Q) :
    Pairwise (Disjoint on fun ε : {r : ℝ // 0 < r} ↦ frontier (parallelSet Q ε.1)) := by
  have hlt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      Disjoint (frontier (parallelSet Q a)) (frontier (parallelSet Q b)) := by
    rw [disjoint_left]; intro x hxa hxb; have hb : 0 < b := ha.trans hab
    have hsub : parallelSet Q b ⊆ {y | ENNReal.ofReal b ≤ Metric.infEDist y (frontier Q)} := by
      rw [parallelSet_of_pos Q hb]; exact fun _ hy ↦ hy.2.le
    have hdist : ENNReal.ofReal b ≤ Metric.infEDist x (frontier Q) :=
      closure_minimal hsub (isClosed_Ici.preimage Metric.continuous_infEDist) hxb.1
    have hx_mem : x ∈ parallelSet Q a := (parallelSet_of_pos Q ha).symm ▸
      ⟨closure_parallelSet_subset hQ hb hxb.1,
        ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hab).trans_le hdist⟩
    exact ((isOpen_parallelSet hQ a).frontier_eq ▸ hxa).2 hx_mem
  intro ⟨a, ha⟩ ⟨b, hb⟩ hne
  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hab | hba
  · exact hlt ha hab
  · exact (hlt hb hba).symm

private lemma countable_frontier_parallelSet_measure_ne_zero_local {Q : Set (Euc (Fin n))}
    (hQ : IsOpen Q) (ν : Measure (Euc (Fin n))) [IsFiniteMeasure ν] :
    {ε : ℝ | 0 < ε ∧ ν (frontier (parallelSet Q ε)) ≠ 0}.Countable := by
  have hSc : {r : {r : ℝ // 0 < r} | 0 < ν (frontier (parallelSet Q r.1))}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ isClosed_frontier.measurableSet)
      (pairwise_disjoint_frontier_parallelSet_local hQ)
  refine (hSc.image Subtype.val).mono ?_
  rintro ε ⟨hε, hne⟩
  exact ⟨⟨ε, hε⟩, pos_iff_ne_zero.mpr hne, rfl⟩

private lemma frontier_annular_inter_partition {P U V : Set (Euc (Fin n))}
    (hP : IsOpen P) (hU : IsOpen U) (hV : IsOpen V) (hV_reg : interior (closure V) = V)
    (hclVU : closure V ⊆ U) :
    let W := U \ closure V
    let A := P ∩ W
    (P ∩ frontier U ⊆ frontier A) ∧
    (P ∩ frontier V ⊆ frontier A) ∧
    (frontier P ∩ W ⊆ frontier A) ∧
    frontier A = (P ∩ frontier U) ∪ (P ∩ frontier V) ∪ (frontier P ∩ W) ∪
      (frontier A ∩ frontier P ∩ frontier W) ∧
    Disjoint (P ∩ frontier U) (P ∩ frontier V) ∧
    Disjoint ((P ∩ frontier U) ∪ (P ∩ frontier V)) (frontier P ∩ W) ∧
    Disjoint ((P ∩ frontier U) ∪ (P ∩ frontier V) ∪ (frontier P ∩ W))
      (frontier A ∩ frontier P ∩ frontier W) ∧
    frontier W ⊆ frontier U ∪ frontier V := by
  intro W A
  have hW_open : IsOpen W := hU.sdiff isClosed_closure
  have hA_open : IsOpen A := hP.inter hW_open
  have hcl_open_inter {O X : Set (Euc (Fin n))} (hO : IsOpen O) :
      O ∩ closure X ⊆ closure (O ∩ X) := fun x ⟨hxO, hxX⟩ ↦
    mem_closure_iff.mpr fun N hN hxN ↦
      let ⟨z, hzNO, hzX⟩ := mem_closure_iff.mp hxX (N ∩ O) (hN.inter hO) ⟨hxN, hxO⟩
      ⟨z, hzNO.1, hzNO.2, hzX⟩
  have hsub1 : P ∩ frontier U ⊆ frontier A := fun x ⟨hxP, hxfrU⟩ ↦ by
    have hxU_cl : x ∈ closure U := (hU.frontier_eq ▸ hxfrU).1
    have hxnU : x ∉ U := (hU.frontier_eq ▸ hxfrU).2
    have hxnV : x ∈ (closure V)ᶜ := fun hxV ↦ hxnU (hclVU hxV)
    have hO : IsOpen (P ∩ (closure V)ᶜ) := hP.inter isClosed_closure.isOpen_compl
    have hx_cl : x ∈ closure A := by
      have h1 := hcl_open_inter hO ⟨⟨hxP, hxnV⟩, hxU_cl⟩
      rwa [show (P ∩ (closure V)ᶜ) ∩ U = A by ext y; simp [A, W]; tauto] at h1
    rw [hA_open.frontier_eq]
    exact ⟨hx_cl, fun hxA ↦ hxnU hxA.2.1⟩
  have hsub2 : P ∩ frontier V ⊆ frontier A := fun x ⟨hxP, hxfrV⟩ ↦ by
    have hxV_cl : x ∈ closure V := (hV.frontier_eq ▸ hxfrV).1
    have hxnV : x ∉ V := (hV.frontier_eq ▸ hxfrV).2
    have hxU : x ∈ U := hclVU hxV_cl
    have hx_clVc : x ∈ closure ((closure V)ᶜ) := by
      rw [closure_compl, hV_reg]; exact hxnV
    have hx_cl : x ∈ closure A := by
      have h1 := hcl_open_inter (hP.inter hU) ⟨⟨hxP, hxU⟩, hx_clVc⟩
      rwa [show (P ∩ U) ∩ (closure V)ᶜ = A by ext y; simp [A, W, Set.sdiff_eq]; tauto] at h1
    rw [hA_open.frontier_eq]
    exact ⟨hx_cl, fun hxA ↦ hxA.2.2 hxV_cl⟩
  have hsub3 : frontier P ∩ W ⊆ frontier A := fun x ⟨hxfrP, hxW⟩ ↦ by
    have hxP_cl : x ∈ closure P := (hP.frontier_eq ▸ hxfrP).1
    have hxnP : x ∉ P := (hP.frontier_eq ▸ hxfrP).2
    have hx_cl : x ∈ closure A := by
      have h1 := hcl_open_inter hW_open ⟨hxW, hxP_cl⟩
      rwa [inter_comm] at h1
    rw [hA_open.frontier_eq]
    exact ⟨hx_cl, fun hxA ↦ hxnP hxA.1⟩
  have hfrW_sub : frontier W ⊆ frontier U ∪ frontier V := fun x hxfrW ↦ by
    obtain ⟨hxW_cl, hxnW⟩ := hW_open.frontier_eq ▸ hxfrW
    have hxU_cl : x ∈ closure U := closure_mono sdiff_subset hxW_cl
    have hxVc_cl : x ∈ closure ((closure V)ᶜ) :=
      closure_mono (show W ⊆ (closure V)ᶜ from fun _ hy ↦ hy.2) hxW_cl
    rw [closure_compl, hV_reg] at hxVc_cl
    by_cases hxU : x ∈ U
    · right; rw [hV.frontier_eq]
      exact ⟨by_contra fun hnc ↦ hxnW ⟨hxU, hnc⟩, hxVc_cl⟩
    · left; rw [hU.frontier_eq]; exact ⟨hxU_cl, hxU⟩
  have hpart : frontier A = (P ∩ frontier U) ∪ (P ∩ frontier V) ∪ (frontier P ∩ W) ∪
      (frontier A ∩ frontier P ∩ frontier W) := by
    refine Subset.antisymm (fun x hxfrA ↦ ?_) ?_
    · obtain ⟨hxA_cl, hxnA⟩ := hA_open.frontier_eq ▸ hxfrA
      have hxP_cl : x ∈ closure P := closure_mono inter_subset_left hxA_cl
      have hxW_cl : x ∈ closure W := closure_mono inter_subset_right hxA_cl
      by_cases hxP : x ∈ P
      · have hxnW : x ∉ W := fun hxW ↦ hxnA ⟨hxP, hxW⟩
        have hxfrW : x ∈ frontier W := by rw [hW_open.frontier_eq]; exact ⟨hxW_cl, hxnW⟩
        rcases hfrW_sub hxfrW with h1 | h2
        · exact Or.inl (Or.inl (Or.inl ⟨hxP, h1⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hxP, h2⟩))
      · have hxfrP : x ∈ frontier P := by rw [hP.frontier_eq]; exact ⟨hxP_cl, hxP⟩
        by_cases hxW : x ∈ W
        · exact Or.inl (Or.inr ⟨hxfrP, hxW⟩)
        · exact Or.inr ⟨⟨hxfrA, hxfrP⟩, by rw [hW_open.frontier_eq]; exact ⟨hxW_cl, hxW⟩⟩
    · refine union_subset (union_subset (union_subset hsub1 hsub2) hsub3)
        (inter_subset_left.trans inter_subset_left)
  have hd12 : Disjoint (P ∩ frontier U) (P ∩ frontier V) :=
    disjoint_left.mpr fun x ⟨_, hxU⟩ ⟨_, hxV⟩ ↦
      (hU.frontier_eq ▸ hxU).2 (hclVU (frontier_subset_closure hxV))
  have hd12_3 : Disjoint ((P ∩ frontier U) ∪ (P ∩ frontier V)) (frontier P ∩ W) :=
    disjoint_left.mpr fun x hx ⟨hxfrP, _⟩ ↦
      (hP.frontier_eq ▸ hxfrP).2 (hx.elim (fun h ↦ h.1) (fun h ↦ h.1))
  have hd123_4 : Disjoint ((P ∩ frontier U) ∪ (P ∩ frontier V) ∪ (frontier P ∩ W))
      (frontier A ∩ frontier P ∩ frontier W) :=
    disjoint_left.mpr fun x hx ⟨⟨_, hxfrP⟩, hxfrW⟩ ↦ by
      rcases hx with (h1 | h2) | h3
      · exact (hP.frontier_eq ▸ hxfrP).2 h1.1
      · exact (hP.frontier_eq ▸ hxfrP).2 h2.1
      · exact (hW_open.frontier_eq ▸ hxfrW).2 h3.2
  exact ⟨hsub1, hsub2, hsub3, hpart, hd12, hd12_3, hd123_4, hfrW_sub⟩

private lemma exists_bdd_collarScaledMeasure_of_globalStrongAdapted {Ω W : Set (Euc (Fin n))}
    {μ₀ : Measure (Euc (Fin n))} [IsFiniteMeasure μ₀] (hW : W ∈ globalStrongAdaptedOpenClass Ω μ₀)
    {s : ℕ → ℝ} (hs_pos : ∀ m, 0 < s m) (hs_lim : Tendsto s atTop (𝓝 0)) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ m, collarScaledMeasure Ω μ₀ W (s m) univ ≤ M := by
  obtain ⟨hW_open, hls⟩ := mem_globalStrongAdaptedOpenClass.mp hW
  have hlt : Filter.limsup
      (fun r : ℝ ↦ ENNReal.ofReal r⁻¹ * (μ₀.restrict Ω) (W \ closure (parallelSet W r)))
      (𝓝[>] 0) < collarLimSup (μ₀.restrict Ω) W + 1 := by
    rw [← collarLimSup_eq_limsup_sdiff_closure_parallelSet]
    exact ENNReal.lt_add_right hls.ne one_ne_zero
  have hev_r : ∀ᶠ r : ℝ in 𝓝[>] 0,
      collarScaledMeasure Ω μ₀ W r univ ≤ collarLimSup (μ₀.restrict Ω) W + 1 := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)] with r hr
    exact (collarScaledMeasure_univ Ω μ₀ hW_open r).trans_le hr.le
  have hs_nhds : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
      (Eventually.of_forall fun m ↦ mem_Ioi.mpr (hs_pos m))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hs_nhds.eventually hev_r)
  let M : ℝ≥0∞ := (collarLimSup (μ₀.restrict Ω) W + 1) +
    ∑ m ∈ Finset.range K₀, collarScaledMeasure Ω μ₀ W (s m) univ
  have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hls, ENNReal.one_lt_top⟩,
      ENNReal.sum_lt_top.mpr fun m _ ↦ by
        rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine ⟨M, hM_lt, fun m ↦ ?_⟩
  by_cases hm : K₀ ≤ m
  · exact (hK₀ m hm).trans le_self_add
  · exact (Finset.single_le_sum (f := fun j ↦ collarScaledMeasure Ω μ₀ W (s j) univ)
      (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (not_le.mp hm))).trans le_add_self

private lemma exists_bdd_collarScaledMeasure_of_tendsto_compactlyContained
    {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (_hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω)
    {μ₀ νU : Measure (Euc (Fin n))} [IsFiniteMeasure μ₀] {s : ℕ → ℝ}
    (hweak : TendstoWeakStarOn Ω atTop (fun m ↦ collarScaledMeasure Ω μ₀ U (s m)) νU) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ m, collarScaledMeasure Ω μ₀ U (s m) univ ≤ M := by
  let _ := hweak.isFiniteMeasure
  obtain ⟨χ, hχ1, hχc, hχsupp, hχr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hUΩ.isCompact_closure hΩ
      hUΩ.closure_subset
  let c₁ : ℝ := |∫ x, χ x ∂νU| + 1
  have hc₁_ev := (tendsto_order.mp (hweak.tendsto_integral χ.continuous hχc hχsupp)).2 c₁
    (by dsimp [c₁]; linarith [le_abs_self (∫ x, χ x ∂νU)])
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hc₁_ev
  let M : ℝ≥0∞ := ENNReal.ofReal c₁ +
    ∑ m ∈ Finset.range K₀, collarScaledMeasure Ω μ₀ U (s m) univ
  have hfin_m (m : ℕ) : IsFiniteMeasure (collarScaledMeasure Ω μ₀ U (s m)) := ⟨by
    rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.sum_lt_top.mpr fun m _ ↦ measure_lt_top (collarScaledMeasure Ω μ₀ U (s m)) univ⟩
  refine ⟨M, hM_lt, fun m ↦ ?_⟩
  by_cases hm : K₀ ≤ m
  · let mU := collarScaledMeasure Ω μ₀ U (s m)
    have _ := hfin_m m
    have hsupp_cl : mU (closure U)ᶜ = 0 := by
      dsimp only [mU]
      rw [collarScaledMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply isClosed_closure.measurableSet.compl]
      have hemp : (closure U)ᶜ ∩ (Ω ∩ (U \ closure (parallelSet U (s m)))) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ ⟨hnc, _, hxU, _⟩ ↦ hnc (subset_closure hxU)
      simp [hemp]
    have hreal_le : mU.real univ ≤ c₁ := by
      have h1 : mU.real univ = mU.real (closure U) := by
        rw [← Set.union_compl_self (closure U),
          measureReal_union disjoint_compl_right isClosed_closure.measurableSet.compl,
          Measure.real_def mU (closure U)ᶜ, hsupp_cl, ENNReal.toReal_zero, add_zero]
      rw [h1, ← integral_indicator_one isClosed_closure.measurableSet]
      refine (integral_mono ((integrable_const (1 : ℝ)).indicator isClosed_closure.measurableSet)
        (χ.continuous.integrable_of_hasCompactSupport hχc) fun x ↦ ?_).trans (hK₀ m hm).le
      by_cases hx : x ∈ closure U
      · simp [hx, hχ1 hx]
      · simp [hx, (hχr x).1]
    exact ((ENNReal.ofReal_toReal (measure_ne_top mU univ)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hreal_le)).trans le_self_add
  · exact (Finset.single_le_sum (f := fun j ↦ collarScaledMeasure Ω μ₀ U (s j) univ)
      (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (not_le.mp hm))).trans le_add_self

private lemma exists_ae_collarWeakStarLimit_parallelSet_with_lintegral_le
    {Ω Q : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {μ₀ : Measure (Euc (Fin n))} [IsFiniteMeasure μ₀]
    (hμ₀Ω : IsMeasureConcentratedOn μ₀ Ω) (hQ : IsOpen Q) :
    ∃ μAc : ℝ → Measure (Euc (Fin n)), (∀ t, IsFiniteMeasure (μAc t)) ∧
      (∀ B, MeasurableSet B → Measurable (fun t ↦ μAc t B) ∧
        ∫⁻ t in Ioi (0 : ℝ), μAc t B ∂volume ≤ μ₀ (Q ∩ B)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ₀ (parallelSet Q t)) (μAc t) ∧
        parallelSet Q t ∈ globalStrongAdaptedOpenClass Ω μ₀ := by
  by_cases htriv : Q = ∅ ∨ Q = univ
  · refine ⟨fun _ ↦ 0, fun _ ↦ inferInstance, fun B _ ↦ ⟨measurable_const, by simp⟩, ?_⟩
    filter_upwards [(exists_ae_collarWeakStarLimit_parallelSet hΩ hμ₀Ω hQ).choose_spec.2]
      with t ht
    have hcz : collarScaledMeasure Ω μ₀ (parallelSet Q t) = 0 := by
      ext B; rcases htriv with rfl | rfl <;> simp [collarScaledMeasure_def]
    have hw0 : TendstoWeakStarOn Ω (𝓝[>] 0) (0 : ℝ → Measure (Euc (Fin n))) 0 :=
      tendstoWeakStarOn_iff.mpr ⟨isMeasureConcentratedOn_zero _, inferInstance,
        fun _ _ _ _ ↦ by simp⟩
    exact ⟨hcz ▸ hw0, ht.2.2.2.2.1⟩
  · push Not at htriv; obtain ⟨hQ_ne, hQ_univ⟩ := htriv
    obtain ⟨τSing, μAc, μSing, _, _, hτ_sing, _, _, hfin, hmeas, hconc, _, hset, hint⟩ :=
      exists_nonneg_levelSetDisintegration_decomp hQ hQ_ne hQ_univ (μ₀.restrict Q)
        (isMeasureConcentratedOn_restrict_self μ₀ hQ.measurableSet)
    refine ⟨μAc, fun t ↦ (hfin t).1, fun B hB ↦ ⟨(hmeas B hB).1, ?_⟩, ?_⟩
    · have hle : ∫⁻ t in Ioi (0 : ℝ), μAc t B ∂volume ≤ (μ₀.restrict Q) B :=
        le_self_add.trans_eq (hset B hB).symm
      rwa [Measure.restrict_apply hB, inter_comm] at hle
    · filter_upwards [ae_tendstoWeakStarOn_parallelSet_of_disintegration hΩ hμ₀Ω hQ hQ_ne hQ_univ
        hτ_sing hfin hmeas hconc hset hint] with t ht
      exact ⟨ht.2.2.1, ht.2.2.2.2.2.2.2.2.1⟩

private lemma tendsto_signedMeasure_antitone_iInter_empty (τ : SignM n) {E : ℕ → Set (Euc (Fin n))}
    (hE_meas : ∀ k, MeasurableSet (E k)) (hE_anti : Antitone E) (hE_inter : (⋂ k, E k) = ∅) :
    Tendsto (fun k ↦ τ (E k)) atTop (𝓝 0) := by
  have hvar_lim : Tendsto (fun k ↦ (τ.variation (E k)).toReal) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun k ↦ (hE_meas k).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top τ.variation (E 0)⟩
    rw [hE_inter, measure_empty] at ht
    exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hvar_lim
  rw [sub_zero, Real.norm_eq_abs]
  have htr := ENNReal.toReal_mono (measure_ne_top τ.variation (E k))
    (τ.eNorm_measure_le_variation (E k))
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr

/-- **Theorem 9.1 Step 1 (`\label{eq:Qeps_limit}`, `main.tex` lines 4124–4231)**: for any Cauchy
flux $\mathcal{F}$, $U \in \mathcal{O}_\mu$, open $Q \Subset \Omega$, and sequence $(V_k)$ of
regular open subsets exhausting $U$ with $V_k \in \widetilde{\mathcal{O}}_\mu$,
$\overline{V_k}^{\mathrm{c}} \in \widetilde{\mathcal{O}}_\mu$, $\mu(\partial V_k) = 0$, and
$\mathcal{F}_{V_k} = -\mathcal{F}_{\overline{V_k}^{\mathrm{c}}}$, for $\mathcal{L}^1$-a.e.
$\varepsilon > 0$ one has $Q^\varepsilon \in \widetilde{\mathcal{O}}_\mu$ and
$\lim_{k \to \infty} \mathcal{F}_{V_k}(Q^\varepsilon \cap \partial V_k) =
\mathcal{F}_U(Q^\varepsilon \cap \partial U)$. -/
theorem ae_parallelSet_cauchyFlux_tendsto_exhaustion {Ω U Q : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : U ∈ adaptedOpenClass Ω μ)
    (hQ : IsOpen Q) (hQΩ : IsCompactlyContained Q Ω) {V : ℕ → Set (Euc (Fin n))}
    (hV_open : ∀ k, IsOpen (V k) ∧ interior (closure (V k)) = V k)
    (hV_sub : ∀ k, closure (V k) ⊆ U) (hV_mono : ∀ k, closure (V k) ⊆ V (k + 1))
    (hV_union : (⋃ k, closure (V k)) = U)
    (hV_str : ∀ k, V k ∈ strongAdaptedOpenClass Ω μ ∧
      (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧ μ (frontier (V k)) = 0)
    (hV_neg : ∀ k, cauchyFluxMeasure Ω ℱ (V k) = -complementCauchyFluxMeasure Ω ℱ (V k)) :
    ∀ᵐ ε : ℝ ∂(volume.restrict (Ioi 0)),
      parallelSet Q ε ∈ strongAdaptedOpenClass Ω μ ∧
      Tendsto (fun k ↦ ℱ (V k) (parallelSet Q ε ∩ frontier (V k))) atTop
        (𝓝 (ℱ U (parallelSet Q ε ∩ frontier U))) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ := hℱ.isOpen_domain
  obtain ⟨hU_open, hUΩ, _⟩ := mem_adaptedOpenClass.mp hU
  let μ₀ : Measure (Euc (Fin n)) := μ.restrict (Ω \ frontier U)
  have hμ₀_le : μ₀ ≤ μ := Measure.restrict_le_self
  have hμ₀_fin : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le μ hμ₀_le
  have hμ₀_conc : IsMeasureConcentratedOn μ₀ Ω :=
    (isMeasureConcentratedOn_restrict_self μ (hΩ.sdiff isClosed_frontier).measurableSet).mono
      sdiff_subset
  have hU_ad₀ : U ∈ adaptedOpenClass Ω μ₀ := adaptedOpenClass_antitone Ω hμ₀_le hU
  have hU_gl₀ : U ∈ globalAdaptedOpenClass Ω μ₀ := (mem_adaptedOpenClass_iff_global.mp hU_ad₀).2
  have hVc_gl₀ (k : ℕ) : (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ₀ :=
    globalStrongAdaptedOpenClass_antitone Ω hμ₀_le (hV_str k).2.1
  let C_bad : Set ℝ := ⋃ k : ℕ,
    {r : ℝ | 0 < r ∧ μ₀ (Ω ∩ frontier (parallelSet (closure (V k))ᶜ r)) ≠ 0}
  have hC_count : C_bad.Countable := countable_iUnion fun k ↦ by
    by_cases htriv : (closure (V k))ᶜ = ∅ ∨ (closure (V k))ᶜ = univ
    · refine Countable.mono ?_ countable_empty
      rintro r ⟨hr, hne⟩
      have hfr0 : frontier (parallelSet (closure (V k))ᶜ r) = ∅ := by
        rcases htriv with he | hu <;> [simp [he]; simp [hu]]
      exact hne (by simp [hfr0])
    · push Not at htriv
      refine (countable_frontier_parallelSet_measure_ne_zero isClosed_closure.isOpen_compl
        htriv.1 htriv.2 (μ₀.restrict Ω)).mono ?_
      rintro r ⟨hr, hne⟩
      refine ⟨hr, fun h0 ↦ hne ?_⟩
      rw [Measure.restrict_apply isClosed_frontier.measurableSet, inter_comm] at h0; exact h0
  obtain ⟨νU, δ₀, hδ₀_props, hδ₀_lim, hδ₀_weakU⟩ :=
    exists_isCollarWeakStarLimit_avoiding_countable
      (isFiniteMeasure_of_le μ₀ Measure.restrict_le_self) hU_gl₀ hC_count
  let _ := hδ₀_weakU.isFiniteMeasure
  have hex_Vc (k : ℕ) : ∃ (φ : ℕ → ℕ) (νVc : Measure (Euc (Fin n))),
      StrictMono φ ∧ TendstoWeakStarOn Ω atTop
        (fun m ↦ collarScaledMeasure Ω μ₀ (closure (V k))ᶜ (δ₀ (φ m))) νVc := by
    obtain ⟨M_k, hMk_lt, hMk_bdd⟩ := exists_bdd_collarScaledMeasure_of_globalStrongAdapted
      (hVc_gl₀ k) (fun j ↦ (hδ₀_props j).1) hδ₀_lim
    obtain ⟨φ, νVc, hφ, _, _, hweak⟩ := exists_subseq_tendstoWeakStarOn Ω
      (fun j ↦ collarScaledMeasure Ω μ₀ (closure (V k))ᶜ (δ₀ j)) hMk_lt hMk_bdd
    exact ⟨φ, νVc, hφ, hweak⟩
  choose φ_k νVc hφ_mono hweak_Vc using hex_Vc
  have hνVc_fin (k : ℕ) : IsFiniteMeasure (νVc k) := (hweak_Vc k).isFiniteMeasure
  let E_count : Set ℝ := {ε : ℝ | 0 < ε ∧ νU (frontier (parallelSet Q ε)) ≠ 0} ∪
    ⋃ k : ℕ, {ε : ℝ | 0 < ε ∧ νVc k (frontier (parallelSet Q ε)) ≠ 0}
  have hE_count : E_count.Countable :=
    (countable_frontier_parallelSet_measure_ne_zero_local hQ νU).union
      (countable_iUnion fun k ↦ countable_frontier_parallelSet_measure_ne_zero_local hQ (νVc k))
  obtain ⟨μ₀Ac, hμ₀Ac_fin, hμ₀Ac_lint, hae_Q₀⟩ :=
    exists_ae_collarWeakStarLimit_parallelSet_with_lintegral_le hΩ hμ₀_conc hQ
  let F_all : Set (Euc (Fin n)) := frontier U ∪ ⋃ k : ℕ, frontier (V k)
  have hFall_m : MeasurableSet F_all :=
    isClosed_frontier.measurableSet.union
      (MeasurableSet.iUnion fun _ ↦ isClosed_frontier.measurableSet)
  have hμ₀_Fall : μ₀ F_all = 0 := by
    have h0_U : μ₀ (frontier U) = 0 := by
      rw [Measure.restrict_apply isClosed_frontier.measurableSet]
      have hemp : frontier U ∩ (Ω \ frontier U) = ∅ := by ext x; simp
      simp [hemp]
    have h0_Vk (k : ℕ) : μ₀ (frontier (V k)) = 0 :=
      nonpos_iff_eq_zero.mp ((hμ₀_le (frontier (V k))).trans_eq (hV_str k).2.2)
    exact measure_union_null h0_U (measure_iUnion_null h0_Vk)
  have hlint_Fall : ∫⁻ ε in Ioi (0 : ℝ), μ₀Ac ε F_all ∂volume = 0 :=
    nonpos_iff_eq_zero.mp <| ((hμ₀Ac_lint F_all hFall_m).2).trans
      ((measure_mono inter_subset_right).trans_eq hμ₀_Fall)
  have hae_Fall : ∀ᵐ ε ∂(volume.restrict (Ioi (0 : ℝ))), μ₀Ac ε F_all = 0 :=
    (lintegral_eq_zero_iff (hμ₀Ac_lint F_all hFall_m).1).mp hlint_Fall
  obtain ⟨δ_ex₀, hδ_ex₀, hsub_ex₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hUΩ
  obtain ⟨δ_ex, ⟨hδ_ex_pos, hδ_ex_lt⟩, hE_ex_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu)
    le_rfl hδ_ex₀
  have hUE_ex : IsCompactlyContained U (exhaustionDomain Ω δ_ex) :=
    hsub_ex₀ δ_ex hδ_ex_pos hδ_ex_lt.le
  filter_upwards [(exists_ae_collarWeakStarLimit_parallelSet hΩ hℱ.isMeasureConcentratedOn_mu hQ)
    |>.choose_spec.2, hae_Q₀, hae_Fall,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hE_count.measure_zero volume)),
    self_mem_ae_restrict measurableSet_Ioi] with ε hQ_μ ⟨hQ_weak₀, hQ_gl₀⟩ hFall_ε hnotE
      (hε_pos : 0 < ε)
  have hQε_str : parallelSet Q ε ∈ strongAdaptedOpenClass Ω μ := (hQ_μ.2.2.2.2.2.2.2 hQΩ).1
  refine ⟨hQε_str, ?_⟩
  let P := parallelSet Q ε
  have hP_open : IsOpen P := isOpen_parallelSet hQ ε
  have hPΩ : P ⊆ Ω := (parallelSet_subset_self Q hε_pos.le).trans hQΩ.subset
  have hνU_frP : νU (frontier P) = 0 :=
    by_contra fun hne ↦ hnotE (Or.inl ⟨hε_pos, hne⟩)
  have hνVc_frP (k : ℕ) : νVc k (frontier P) = 0 :=
    by_contra fun hne ↦ hnotE (Or.inr (mem_iUnion.mpr ⟨k, hε_pos, hne⟩))
  let W : ℕ → Set (Euc (Fin n)) := fun k ↦ U \ closure (V k)
  let A : ℕ → Set (Euc (Fin n)) := fun k ↦ P ∩ W k
  have hW_ad (k : ℕ) : W k ∈ adaptedOpenClass Ω μ := by
    rw [show W k = U ∩ (closure (V k))ᶜ from rfl, mem_adaptedOpenClass_iff_global]
    exact ⟨hUΩ.mono_left inter_subset_left,
      inter_mem_globalAdaptedOpenClass (mem_adaptedOpenClass_iff_global.mp hU).2 (hV_str k).2.1⟩
  have hA_ad (k : ℕ) : A k ∈ adaptedOpenClass Ω μ := by
    have heqA : A k = W k ∩ P := inter_comm P (W k)
    rw [heqA]
    exact inter_mem_adaptedOpenClass (hW_ad k) hQε_str
  have hB_vanish (k : ℕ) :
      ℱ (A k) (frontier (A k) ∩ frontier P ∩ frontier (W k)) = 0 := by
    let B_k := frontier (A k) ∩ frontier P ∩ frontier (W k)
    have hBk_m : MeasurableSet B_k :=
      (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet).inter
        isClosed_frontier.measurableSet
    let r_m : ℕ → ℝ := fun m ↦ δ₀ (φ_k k m)
    have hr_pos (m : ℕ) : 0 < r_m m := (hδ₀_props (φ_k k m)).1
    have hr_lim : Tendsto r_m atTop (𝓝 0) := hδ₀_lim.comp (hφ_mono k).tendsto_atTop
    have hr_weakU : TendstoWeakStarOn Ω atTop (fun m ↦ collarScaledMeasure Ω μ₀ U (r_m m)) νU :=
      hδ₀_weakU.comp_tendsto (hφ_mono k).tendsto_atTop
    have hr_weakP : TendstoWeakStarOn Ω atTop (fun m ↦ collarScaledMeasure Ω μ₀ P (r_m m))
        (μ₀Ac ε) := hQ_weak₀.comp_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
        (Eventually.of_forall fun m ↦ mem_Ioi.mpr (hr_pos m)))
    obtain ⟨M₀, hM₀_lt, hM₀_bdd⟩ := exists_bdd_collarScaledMeasure_of_tendsto_compactlyContained
      hΩ hU_open hUΩ hr_weakU
    obtain ⟨M₁, hM₁_lt, hM₁_bdd⟩ := exists_bdd_collarScaledMeasure_of_globalStrongAdapted
      (hVc_gl₀ k) hr_pos hr_lim
    obtain ⟨M₂, hM₂_lt, hM₂_bdd⟩ := exists_bdd_collarScaledMeasure_of_globalStrongAdapted
      hQ_gl₀ (fun m ↦ mul_pos two_pos (hr_pos m))
      (by simpa using hr_lim.const_mul (2 : ℝ))
    let U_tri : Fin 3 → Set (Euc (Fin n)) := ![U, (closure (V k))ᶜ, P]
    have hU_tri_open (i : Fin 3) : IsOpen (U_tri i) := by
      fin_cases i
      · exact hU_open
      · exact isClosed_closure.isOpen_compl
      · exact hP_open
    have hA_eq_biInter : A k = ⋂ i ∈ (Finset.univ : Finset (Fin 3)), U_tri i := by
      ext x
      simp only [A, W, Set.mem_sdiff, mem_inter_iff, mem_iInter, Finset.mem_univ, forall_true_left]
      exact ⟨fun ⟨hxP, hxU, hxnV⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 2, h 0, h 1⟩⟩
    have hA_bdd (m : ℕ) : collarScaledMeasure Ω μ₀ (A k) (r_m m) univ ≤
        M₀ + M₁ + ENNReal.ofReal 2 * M₂ := by
      have hrm : 0 < r_m m := hr_pos m
      have hsub_inter : A k \ closure (parallelSet (A k) (r_m m)) ⊆
          (U \ closure (parallelSet U (r_m m))) ∪ frontier (parallelSet U (r_m m)) ∪
          (((closure (V k))ᶜ \ closure (parallelSet (closure (V k))ᶜ (r_m m))) ∪
            frontier (parallelSet (closure (V k))ᶜ (r_m m))) ∪
          (P \ closure (parallelSet P (2 * r_m m))) := by
        intro x ⟨hxA, hxncl⟩
        have hlt_inf : Metric.infEDist x (frontier (A k)) ≤ ENNReal.ofReal (r_m m) := by
          by_contra! hgt
          exact hxncl (subset_closure (by rw [parallelSet_of_pos (A k) hrm]; exact ⟨hxA, hgt⟩))
        rw [infEDist_frontier_eq_infEDist_compl (hP_open.inter (hU_open.sdiff isClosed_closure))
            hxA] at hlt_inf
        have hcomp_eq : (A k)ᶜ = Uᶜ ∪ closure (V k) ∪ Pᶜ := by
          ext y; simp [A, W, Set.sdiff_eq]; tauto
        rw [hcomp_eq, Metric.infEDist_union, Metric.infEDist_union, min_le_iff, min_le_iff]
          at hlt_inf
        rcases hlt_inf with (hdU | hdV) | hdP
        · rw [← infEDist_frontier_eq_infEDist_compl hU_open hxA.2.1] at hdU
          by_cases hxcl : x ∈ closure (parallelSet U (r_m m))
          · exact Or.inl (Or.inl (Or.inr ⟨hxcl, fun hxi ↦ by
              rw [(isOpen_parallelSet hU_open _).interior_eq,
                parallelSet_of_pos U hrm] at hxi
              exact not_lt_of_ge hdU hxi.2⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨hxA.2.1, hxcl⟩))
        · have hxVc : x ∈ (closure (V k))ᶜ := hxA.2.2
          rw [← compl_compl (closure (V k)),
            ← infEDist_frontier_eq_infEDist_compl isClosed_closure.isOpen_compl hxVc] at hdV
          by_cases hxcl : x ∈ closure (parallelSet (closure (V k))ᶜ (r_m m))
          · exact Or.inl (Or.inr (Or.inr ⟨hxcl, fun hxi ↦ by
              rw [(isOpen_parallelSet isClosed_closure.isOpen_compl _).interior_eq,
                parallelSet_of_pos _ hrm] at hxi
              exact not_lt_of_ge hdV hxi.2⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨hxVc, hxcl⟩))
        · right
          rw [← infEDist_frontier_eq_infEDist_compl hP_open hxA.1] at hdP
          exact setOf_infEDist_lt_subset_sdiff_closure_parallelSet P (mul_pos two_pos hrm)
            ⟨hxA.1, hdP.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos two_pos hrm)).mpr
              (by linarith))⟩
      have hnull_frU : (μ₀.restrict Ω) (frontier (parallelSet U (r_m m))) = 0 := by
        rw [Measure.restrict_apply isClosed_frontier.measurableSet, inter_comm]
        exact (hδ₀_props (φ_k k m)).2.2
      have hnull_frVc : (μ₀.restrict Ω) (frontier (parallelSet (closure (V k))ᶜ (r_m m))) = 0 := by
        rw [Measure.restrict_apply isClosed_frontier.measurableSet, inter_comm]
        by_contra hne
        exact (hδ₀_props (φ_k k m)).2.1 (mem_iUnion.mpr ⟨k, hrm, hne⟩)
      rw [collarScaledMeasure_univ Ω μ₀ (hP_open.inter (hU_open.sdiff isClosed_closure))]
      have hmeas_le : (μ₀.restrict Ω) (A k \ closure (parallelSet (A k) (r_m m))) ≤
          (μ₀.restrict Ω) (U \ closure (parallelSet U (r_m m))) +
          (μ₀.restrict Ω) ((closure (V k))ᶜ \ closure (parallelSet (closure (V k))ᶜ (r_m m))) +
          (μ₀.restrict Ω) (P \ closure (parallelSet P (2 * r_m m))) := by
        refine (measure_mono hsub_inter).trans ?_
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · exact (measure_union_le _ _).trans_eq (by rw [hnull_frU, add_zero])
        · exact (measure_union_le _ _).trans_eq (by rw [hnull_frVc, add_zero])
      calc ENNReal.ofReal (r_m m)⁻¹ * (μ₀.restrict Ω) (A k \ closure (parallelSet (A k) (r_m m)))
          ≤ ENNReal.ofReal (r_m m)⁻¹ * (μ₀.restrict Ω) (U \ closure (parallelSet U (r_m m))) +
            ENNReal.ofReal (r_m m)⁻¹ *
              (μ₀.restrict Ω) ((closure (V k))ᶜ \ closure (parallelSet (closure (V k))ᶜ (r_m m))) +
            ENNReal.ofReal 2 * (ENNReal.ofReal (2 * r_m m)⁻¹ *
              (μ₀.restrict Ω) (P \ closure (parallelSet P (2 * r_m m)))) := by
            have h2 : ENNReal.ofReal (r_m m)⁻¹ =
                ENNReal.ofReal 2 * ENNReal.ofReal (2 * r_m m)⁻¹ := by
              rw [← ENNReal.ofReal_mul zero_le_two, mul_inv,
                ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
            refine (mul_le_mul_right hmeas_le _).trans_eq ?_
            rw [mul_add, mul_add]; congr 1
            rw [h2, mul_assoc]
        _ ≤ M₀ + M₁ + ENNReal.ofReal 2 * M₂ := by
            rw [← collarScaledMeasure_univ Ω μ₀ hU_open,
              ← collarScaledMeasure_univ Ω μ₀ isClosed_closure.isOpen_compl,
              ← collarScaledMeasure_univ Ω μ₀ hP_open]
            exact add_le_add (add_le_add (hM₀_bdd m) (hM₁_bdd m))
              (mul_le_mul_right (hM₂_bdd m) _)
    have hM_sum_lt : M₀ + M₁ + ENNReal.ofReal 2 * M₂ < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hM₀_lt, hM₁_lt⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM₂_lt⟩
    obtain ⟨ψ, νA, hψ_mono, _, _, hweak_A⟩ := exists_subseq_tendstoWeakStarOn Ω
      (fun m ↦ collarScaledMeasure Ω μ₀ (A k) (r_m m)) hM_sum_lt hA_bdd
    let _ := hweak_A.isFiniteMeasure
    let ν_tri : Fin 3 → Measure (Euc (Fin n)) := ![νU, νVc k, μ₀Ac ε]
    have hle_sum := collarWeakStarLimit_biInter_le_sum hΩ
      (s := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty
      (fun i _ ↦ hU_tri_open i) ν_tri (ε := fun l ↦ r_m (ψ l))
      (fun l ↦ hr_pos (ψ l)) (hr_lim.comp hψ_mono.tendsto_atTop)
      (hA_eq_biInter ▸ hweak_A)
      (fun i _ ↦ by
        fin_cases i
        · exact hr_weakU.comp_tendsto hψ_mono.tendsto_atTop
        · exact (hweak_Vc k).comp_tendsto hψ_mono.tendsto_atTop
        · exact hr_weakP.comp_tendsto hψ_mono.tendsto_atTop)
      (fun i _ ↦ by
        fin_cases i
        · exact Or.inl fun l ↦ (hδ₀_props (φ_k k (ψ l))).2.2
        · exact Or.inl fun l ↦ by
            by_contra hne
            exact (hδ₀_props (φ_k k (ψ l))).2.1 (mem_iUnion.mpr ⟨k, hr_pos (ψ l), hne⟩)
        · exact Or.inr hQ_weak₀)
      B_k
    have hsum_zero : ∑ i : Fin 3,
        ν_tri i (B_k ∩ frontier (U_tri i) ∩ ⋂ j ∈ Finset.univ.erase i, closure (U_tri j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases i
      · exact measure_mono_null
          ((inter_subset_left.trans inter_subset_left).trans
            (inter_subset_left.trans inter_subset_right))
          hνU_frP
      · exact measure_mono_null
          ((inter_subset_left.trans inter_subset_left).trans
            (inter_subset_left.trans inter_subset_right))
          (hνVc_frP k)
      · have hfrW_sub := (frontier_annular_inter_partition hP_open hU_open (hV_open k).1
          (hV_open k).2 (hV_sub k)).2.2.2.2.2.2.2
        have hsub_Fall : B_k ⊆ F_all := fun x ⟨_, hxW⟩ ↦
          (hfrW_sub hxW).imp id fun hVk ↦ mem_iUnion.mpr ⟨k, hVk⟩
        exact measure_mono_null ((inter_subset_left.trans inter_subset_left).trans hsub_Fall)
          hFall_ε
    have hνA_Bk : νA B_k = 0 := nonpos_iff_eq_zero.mp (hle_sum.trans_eq hsum_zero)
    have hνA_col_μ : IsCollarWeakStarLimit Ω μ (A k) νA := by
      refine isCollarWeakStarLimit_iff.mpr ⟨fun l ↦ r_m (ψ l), fun l ↦ hr_pos (ψ l),
        hr_lim.comp hψ_mono.tendsto_atTop, ?_⟩
      have heq_col (l : ℕ) :
          collarScaledMeasure Ω μ (A k) (r_m (ψ l)) =
            collarScaledMeasure Ω μ₀ (A k) (r_m (ψ l)) := by
        rw [collarScaledMeasure_def, collarScaledMeasure_def]; congr 1
        have hmA : MeasurableSet (Ω ∩ (A k \ closure (parallelSet (A k) (r_m (ψ l))))) :=
          (hΩ.inter ((hP_open.inter (hU_open.sdiff isClosed_closure)).sdiff
            isClosed_closure)).measurableSet
        ext B hB
        rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
          Measure.restrict_apply (hB.inter hmA)]
        congr 1; ext x; simp only [mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨hxB, hxΩ, hxAk, hxncl⟩ ↦ ⟨⟨hxB, hxΩ, hxAk, hxncl⟩, hxΩ,
            fun hfr ↦ (hU_open.frontier_eq ▸ hfr).2 hxAk.2.1⟩,
          fun ⟨h, _⟩ ↦ h⟩
      simpa only [heq_col] using hweak_A
    have habs := hℱ.abs_le_collarWeakStarLimit (hA_ad k) hνA_col_μ hBk_m
      (inter_subset_left.trans inter_subset_left)
    rw [Measure.real_def, hνA_Bk, ENNReal.toReal_zero] at habs
    exact abs_nonpos_iff.mp habs
  have hsplit_k (k : ℕ) : σ (A k) =
      ℱ U (P ∩ frontier U) - ℱ (V k) (P ∩ frontier (V k)) +
        cauchyFluxMeasure Ω ℱ P (frontier P ∩ W k) := by
    obtain ⟨hsub1, hsub2, hsub3, hpart, hd12, hd12_3, hd123_4, -⟩ :=
      frontier_annular_inter_partition hP_open hU_open (hV_open k).1 (hV_open k).2 (hV_sub k)
    have hm1 : MeasurableSet (P ∩ frontier U) :=
      hP_open.measurableSet.inter isClosed_frontier.measurableSet
    have hm2 : MeasurableSet (P ∩ frontier (V k)) :=
      hP_open.measurableSet.inter isClosed_frontier.measurableSet
    have hm3 : MeasurableSet (frontier P ∩ W k) :=
      isClosed_frontier.measurableSet.inter (hU_open.sdiff isClosed_closure).measurableSet
    have hm4 : MeasurableSet (frontier (A k) ∩ frontier P ∩ frontier (W k)) :=
      (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet).inter
        isClosed_frontier.measurableSet
    have hbal := hℱ.balance (hP_open.inter (hU_open.sdiff isClosed_closure))
      (mem_adaptedOpenClass.mp (hA_ad k)).2.1
    rw [hpart,
      hℱ.additive (hA_ad k) ((hm1.union hm2).union hm3) hm4
        (union_subset (union_subset hsub1 hsub2) hsub3)
        (inter_subset_left.trans inter_subset_left) hd123_4,
      hℱ.additive (hA_ad k) (hm1.union hm2) hm3 (union_subset hsub1 hsub2) hsub3 hd12_3,
      hℱ.additive (hA_ad k) hm1 hm2 hsub1 hsub2 hd12, hB_vanish k, add_zero] at hbal
    have hI1 : ℱ (A k) (P ∩ frontier U) = ℱ U (P ∩ frontier U) := by
      let O₁ := P ∩ (closure (V k))ᶜ
      have hO₁_open : IsOpen O₁ := hP_open.inter isClosed_closure.isOpen_compl
      have hloc := hℱ.localize (hA_ad k) hU hO₁_open (inter_subset_left.trans hPΩ)
        (by ext x; simp [O₁, A, W, Set.sdiff_eq]; tauto)
      have hL : O₁ ∩ frontier (A k) = P ∩ frontier U := by
        refine Subset.antisymm (fun x ⟨⟨hxP, hxnV⟩, hxfr⟩ ↦ ?_)
          (fun x ⟨hxP, hxU⟩ ↦ ⟨⟨hxP, fun hxV ↦ (hU_open.frontier_eq ▸ hxU).2 (hV_sub k hxV)⟩,
            hsub1 ⟨hxP, hxU⟩⟩)
        rw [hpart] at hxfr
        rcases hxfr with ((h1 | h2) | h3) | h4
        · exact h1
        · exact False.elim (hxnV (frontier_subset_closure h2.2))
        · exact False.elim ((hP_open.frontier_eq ▸ h3.1).2 hxP)
        · exact False.elim ((hP_open.frontier_eq ▸ h4.1.2).2 hxP)
      have hR : O₁ ∩ frontier U = P ∩ frontier U := by
        ext x; simp only [O₁, mem_inter_iff, mem_compl_iff]
        exact ⟨fun ⟨⟨hxP, _⟩, hxU⟩ ↦ ⟨hxP, hxU⟩,
          fun ⟨hxP, hxU⟩ ↦ ⟨⟨hxP, fun hxV ↦ (hU_open.frontier_eq ▸ hxU).2 (hV_sub k hxV)⟩, hxU⟩⟩
      rwa [hL, hR] at hloc
    have hI2 : ℱ (A k) (P ∩ frontier (V k)) = -ℱ (V k) (P ∩ frontier (V k)) := by
      let O₂ := P ∩ U
      have hO₂_open : IsOpen O₂ := hP_open.inter hU_open
      have hloc := hℱ.localize (hA_ad k) (hW_ad k) hO₂_open (inter_subset_left.trans hPΩ)
        (by ext x; simp [O₂, A, W, Set.sdiff_eq]; tauto)
      have hL : O₂ ∩ frontier (A k) = P ∩ frontier (V k) := by
        refine Subset.antisymm (fun x ⟨⟨hxP, hxU⟩, hxfr⟩ ↦ ?_)
          (fun x ⟨hxP, hxV⟩ ↦ ⟨⟨hxP, hV_sub k (frontier_subset_closure hxV)⟩, hsub2 ⟨hxP, hxV⟩⟩)
        rw [hpart] at hxfr
        rcases hxfr with ((h1 | h2) | h3) | h4
        · exact False.elim ((hU_open.frontier_eq ▸ h1.2).2 hxU)
        · exact h2
        · exact False.elim ((hP_open.frontier_eq ▸ h3.1).2 hxP)
        · exact False.elim ((hP_open.frontier_eq ▸ h4.1.2).2 hxP)
      have hR : O₂ ∩ frontier (W k) = P ∩ frontier (V k) := by
        refine Subset.antisymm (fun x ⟨⟨hxP, hxU⟩, hxfrW⟩ ↦ ?_) (fun x ⟨hxP, hxfrV⟩ ↦ ?_)
        · have hsubW := (frontier_annular_inter_partition hP_open hU_open (hV_open k).1
            (hV_open k).2 (hV_sub k)).2.2.2.2.2.2.2 hxfrW
          rcases hsubW with h1 | h2
          · exact False.elim ((hU_open.frontier_eq ▸ h1).2 hxU)
          · exact ⟨hxP, h2⟩
        · refine ⟨⟨hxP, hV_sub k (frontier_subset_closure hxfrV)⟩, ?_⟩
          have hxV_cl : x ∈ closure (V k) := ((hV_open k).1.frontier_eq ▸ hxfrV).1
          have hxnV : x ∉ V k := ((hV_open k).1.frontier_eq ▸ hxfrV).2
          rw [(hU_open.sdiff isClosed_closure).frontier_eq]
          refine ⟨?_, fun hxW ↦ hxW.2 hxV_cl⟩
          have hx_clVc : x ∈ closure ((closure (V k))ᶜ) := by
            rw [closure_compl, (hV_open k).2]; exact hxnV
          exact mem_closure_iff.mpr fun N hN hxN ↦
            let ⟨z, hzNU, hzVc⟩ := mem_closure_iff.mp hx_clVc (N ∩ U) (hN.inter hU_open)
              ⟨hxN, hV_sub k hxV_cl⟩
            ⟨z, hzNU.1, hzNU.2, hzVc⟩
      rw [hL, hR] at hloc
      have hVk_E : IsCompactlyContained (V k) (exhaustionDomain Ω δ_ex) :=
        hUE_ex.mono_left (subset_closure.trans (hV_sub k))
      let W_ex := exhaustionDomain Ω δ_ex \ closure (V k)
      have hW_ex_ad : W_ex ∈ adaptedOpenClass Ω μ := by
        rw [show W_ex = (closure (V k))ᶜ ∩ exhaustionDomain Ω δ_ex by
            ext y; simp [W_ex, Set.sdiff_eq]; tauto,
          mem_adaptedOpenClass_iff_global]
        exact ⟨(isCompactlyContained_exhaustionDomain hΩ hδ_ex_pos).mono_left inter_subset_right,
          inter_mem_globalAdaptedOpenClass
            (globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass Ω μ (hV_str k).2.1)
            (mem_strongAdaptedOpenClass_iff_global.mp hE_ex_str).2⟩
      have hres_U : (cauchyFluxMeasure Ω ℱ (W k)).restrict U =
          (cauchyFluxMeasure Ω ℱ W_ex).restrict U :=
        cauchyFluxMeasure_restrict_open_eq hℱ (hW_ad k) hW_ex_ad hU_open hUΩ.subset
          (by
            have hU_sub_E : U ⊆ exhaustionDomain Ω δ_ex :=
              subset_closure.trans hUE_ex.closure_subset
            ext y; simp only [W, W_ex, mem_inter_iff, Set.mem_sdiff]
            exact ⟨fun ⟨hyU, _, hyn⟩ ↦ ⟨hyU, hU_sub_E hyU, hyn⟩,
              fun ⟨hyU, _, hyn⟩ ↦ ⟨hyU, hyU, hyn⟩⟩)
      have hcomp_eq := (complementCauchyFluxMeasure_eq_restrict hℱ
        (mem_strongAdaptedOpenClass.mp (hV_str k).1).2.1
        (globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass Ω μ (hV_str k).2.1)
        hδ_ex_pos hVk_E hE_ex_str).2
      have hS2_sub_U : P ∩ frontier (V k) ⊆ U :=
        inter_subset_right.trans (frontier_subset_closure.trans (hV_sub k))
      have hS2_sub_W : P ∩ frontier (V k) ⊆ frontier (W k) := by
        rw [← hR]; exact inter_subset_right
      have heval_W : ℱ (W k) (P ∩ frontier (V k)) =
          complementCauchyFluxMeasure Ω ℱ (V k) (P ∩ frontier (V k)) := by
        rw [← cauchyFluxMeasure_apply hℱ (hW_ad k) hm2 hS2_sub_W,
          ← VectorMeasure.restrict_eq_self _ hU_open.measurableSet hm2 hS2_sub_U, hres_U,
          VectorMeasure.restrict_eq_self _ hU_open.measurableSet hm2 hS2_sub_U, hcomp_eq,
          VectorMeasure.restrict_eq_self _ isClosed_frontier.measurableSet hm2 inter_subset_right]
      have hVk_ad : V k ∈ adaptedOpenClass Ω μ :=
        strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (hV_str k).1
      rw [hloc, heval_W, ← neg_inj, neg_neg, ← Pi.neg_apply,
        ← FunLike.coe_neg, ← hV_neg k,
        cauchyFluxMeasure_apply hℱ hVk_ad hm2 inter_subset_right]
    have hI3 : ℱ (A k) (frontier P ∩ W k) = cauchyFluxMeasure Ω ℱ P (frontier P ∩ W k) := by
      have hP_ad : P ∈ adaptedOpenClass Ω μ :=
        strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ hQε_str
      have hW_open : IsOpen (W k) := hU_open.sdiff isClosed_closure
      have hloc := hℱ.localize (hA_ad k) hP_ad hW_open (sdiff_subset.trans hUΩ.subset)
        (by ext x; simp [A]; tauto)
      have hL : W k ∩ frontier (A k) = frontier P ∩ W k := by
        refine Subset.antisymm (fun x ⟨hxW, hxfr⟩ ↦ ?_)
          (fun x ⟨hxfrP, hxW⟩ ↦ ⟨hxW, hsub3 ⟨hxfrP, hxW⟩⟩)
        rw [hpart] at hxfr
        rcases hxfr with ((h1 | h2) | h3) | h4
        · exact False.elim ((hU_open.frontier_eq ▸ h1.2).2 hxW.1)
        · exact False.elim (hxW.2 (frontier_subset_closure h2.2))
        · exact h3
        · exact False.elim ((hW_open.frontier_eq ▸ h4.2).2 hxW)
      have hR : W k ∩ frontier P = frontier P ∩ W k := inter_comm _ _
      rw [hL, hR] at hloc
      rw [hloc, cauchyFluxMeasure_apply hℱ hP_ad hm3 inter_subset_left]
    rw [hI1, hI2, hI3] at hbal
    linarith
  have hclV_mono : Monotone fun k ↦ closure (V k) := fun i j hij ↦ by
    induction hij with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans ((hV_mono _).trans subset_closure)
  have hW_anti : Antitone W := fun i j hij ↦ sdiff_subset_sdiff subset_rfl (hclV_mono hij)
  have hW_inter : (⋂ k, W k) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hxU : x ∈ U := (mem_iInter.mp hx 0).1
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hV_union ▸ hxU)
    exact (mem_iInter.mp hx k).2 hxk
  have htend_σ : Tendsto (fun k ↦ σ (A k)) atTop (𝓝 0) :=
    tendsto_signedMeasure_antitone_iInter_empty σ
      (fun k ↦ (hP_open.inter (hU_open.sdiff isClosed_closure)).measurableSet)
      (fun i j hij ↦ inter_subset_inter_right P (hW_anti hij))
      (by rw [← inter_iInter, hW_inter, inter_empty])
  have htend_I3 : Tendsto (fun k ↦ cauchyFluxMeasure Ω ℱ P (frontier P ∩ W k)) atTop (𝓝 0) :=
    tendsto_signedMeasure_antitone_iInter_empty (cauchyFluxMeasure Ω ℱ P)
      (fun k ↦ isClosed_frontier.measurableSet.inter (hU_open.sdiff isClosed_closure).measurableSet)
      (fun i j hij ↦ inter_subset_inter_right (frontier P) (hW_anti hij))
      (by rw [← inter_iInter, hW_inter, inter_empty])
  have heq_fn : (fun k ↦ ℱ (V k) (P ∩ frontier (V k))) =
      fun k ↦ ℱ U (P ∩ frontier U) + cauchyFluxMeasure Ω ℱ P (frontier P ∩ W k) - σ (A k) :=
    funext fun k ↦ by linarith [hsplit_k k]
  rw [heq_fn]
  simpa using (tendsto_const_nhds.add htend_I3).sub htend_σ

end StepOneLocalRecovery

/-! ### 2. Cube parallel sets, 2D covering counterexample, and Theorems 9.1 and 6.6 -/

section LocalRecoveryAndMainTheorem

variable {n : ℕ}

/-- **Equation (9.37) (`main.tex` lines 4271–4275)**: for $n \ge 1$ and $\varepsilon > 0$,
$Q(a, b)^\varepsilon = Q(a + \varepsilon \mathbf{1}, b - \varepsilon \mathbf{1})$. -/
theorem parallelSet_openCube_eq (hn : 0 < n) (a b : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    parallelSet (openCube a b) ε = openCube (fun i ↦ a i + ε) (fun i ↦ b i - ε) := by
  have hbiInter_par : ∀ (s : Finset (Fin n)), s.Nonempty →
      parallelSet (⋂ i ∈ s, (coordHalfSpacePos i (a i) ∩ coordHalfSpaceNeg i (b i))) ε =
        ⋂ i ∈ s, (coordHalfSpacePos i (a i + ε) ∩ coordHalfSpaceNeg i (b i - ε)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simp [parallelSet_inter (isOpen_coordHalfSpacePos _ _) (isOpen_coordHalfSpaceNeg _ _) hε]
    | cons i r hir hne ih =>
      rw [Finset.cons_eq_insert, Finset.set_biInter_insert, Finset.set_biInter_insert,
        parallelSet_inter ((isOpen_coordHalfSpacePos _ _).inter (isOpen_coordHalfSpaceNeg _ _))
          (isOpen_biInter_finset fun j _ ↦
            (isOpen_coordHalfSpacePos _ _).inter (isOpen_coordHalfSpaceNeg _ _)) hε,
        parallelSet_inter (isOpen_coordHalfSpacePos _ _) (isOpen_coordHalfSpaceNeg _ _) hε,
        parallelSet_coordHalfSpacePos, parallelSet_coordHalfSpaceNeg, ih]
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hcube_eq (α β : Fin n → ℝ) : openCube α β =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (coordHalfSpacePos i (α i) ∩ coordHalfSpaceNeg i (β i)) := by
    ext x
    simp only [mem_openCube, mem_Ioo, mem_iInter, Finset.mem_univ, forall_true_left,
      mem_inter_iff, mem_coordHalfSpacePos, mem_coordHalfSpaceNeg]
  rw [hcube_eq a b, hcube_eq (fun i ↦ a i + ε) (fun i ↦ b i - ε), hbiInter_par _ huniv_ne]

/-- **Two-dimensional counterexample to Euclidean $\Omega^\varepsilon$ cube covering in Step 3 of
Theorem 9.1 (`main.tex:4291–4302`, `arXiv:2410.09214v1`)**: on $\Omega = B_2(0) \subset
\mathbb{R}^2$ ($n = 2 \ge 2$) at $\varepsilon = 11/10$, $x = (4/5, 0) \in \Omega^\varepsilon =
B_{9/10}(0)$ belongs to no $Q(a,b)^\varepsilon$ with $Q(a,b) \Subset \Omega$ (even for real
endpoints $a, b \in \mathbb{R}^2$). -/
theorem exists_mem_parallelSet_ball_not_mem_parallelSet_openCube :
    let Ω : Set (Euc (Fin 2)) := Metric.ball 0 2
    let ε : ℝ := 11 / 10
    let x : Euc (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    x ∈ parallelSet Ω ε ∧
      ∀ a b : Fin 2 → ℝ, IsCompactlyContained (openCube a b) Ω →
        x ∉ parallelSet (openCube a b) ε := by
  intro Ω ε x
  have hpar_ball : parallelSet Ω ε = Metric.ball 0 (9 / 10) := by
    have heq : (11 / 10 : ℝ) = 2 - 9 / 10 := by norm_num
    dsimp [Ω, ε]
    rw [heq]
    exact parallelSet_ball_zero_eq (by norm_num) (by norm_num)
  refine ⟨?_, fun a b hQΩ hx_par ↦ ?_⟩
  · rw [hpar_ball, mem_ball_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  · rw [parallelSet_openCube_eq (by omega) a b (by positivity : (0 : ℝ) < ε), mem_openCube]
      at hx_par
    have hx0 := hx_par 0; have hx1 := hx_par 1
    simp only [x, ε, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo] at hx0 hx1
    have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by
      fin_cases i
      · change a 0 < b 0; linarith [hx0.1, hx0.2]
      · change a 1 < b 1; linarith [hx1.1, hx1.2]
    let v : Euc (Fin 2) := WithLp.toLp 2 ![b 0, b 1]
    have hv_cl : v ∈ closure (openCube a b) := by
      rw [closure_openCube hab, mem_closedCube]
      intro i; fin_cases i <;> simp [v, (hab _).le]
    have hv_Ω : v ∈ Ω := hQΩ.closure_subset hv_cl
    rw [mem_ball_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two] at hv_Ω
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at hv_Ω
    have hsq_lt : b 0 ^ 2 + b 1 ^ 2 < 4 := by
      nlinarith [Real.sqrt_nonneg (b 0 ^ 2 + b 1 ^ 2),
        Real.sq_sqrt (add_nonneg (sq_nonneg (b 0)) (sq_nonneg (b 1))), hv_Ω]
    nlinarith [hx0.2, hx1.2]

/-- **Repaired Step 3 cube-covering lemma on $\Omega^{\sqrt{n}\,\varepsilon}$ (`main.tex`
lines 4291–4302)**: for $n \ge 1$, open $\Omega$, $\varepsilon > 0$, open $A \subseteq
\Omega^{\sqrt{n}\,\varepsilon}$, and $x \in A$, there exist $q_1, q_2 \in \mathbb{Q}^n$ with
$q_1 < q_2$, $Q(q_1, q_2) \Subset \Omega$, $x \in Q(q_1, q_2)^\varepsilon$, and
$Q(q_1, q_2)^\varepsilon \Subset A$. -/
theorem exists_rat_openCube_parallelSet_mem_of_subset_parallelSet_sqrt (hn : 0 < n)
    {Ω A : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (hA : IsOpen A) {ε : ℝ} (hε : 0 < ε)
    (hA_sub : A ⊆ parallelSet Ω (Real.sqrt n * ε)) {x : Euc (Fin n)} (hxA : x ∈ A) :
    ∃ q₁ q₂ : Fin n → ℚ, (∀ i, q₁ i < q₂ i) ∧
      IsCompactlyContained (openCube (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₂ i : ℝ))) Ω ∧
      x ∈ parallelSet (openCube (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₂ i : ℝ))) ε ∧
      IsCompactlyContained
        (parallelSet (openCube (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₂ i : ℝ))) ε) A := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hx_par := hA_sub hxA
  rw [parallelSet_of_pos Ω (mul_pos hsqrt_pos hε)] at hx_par
  obtain ⟨hxΩ, hx_edist⟩ := hx_par
  rw [infEDist_frontier_eq_infEDist_compl hΩ hxΩ] at hx_edist
  obtain ⟨r₁, hr₁_pos, hr₁_ball_A⟩ := Metric.isOpen_iff.mp hA x hxA
  have hball_Ω : ∃ r₂ > 0, Metric.ball x (Real.sqrt n * ε + r₂) ⊆ Ω := by
    by_cases hcompl : Ωᶜ = ∅
    · exact ⟨1, zero_lt_one, fun _ _ ↦ notMem_compl_iff.mp (hcompl ▸ notMem_empty _)⟩
    · obtain ⟨z₀, hz₀⟩ := nonempty_iff_ne_empty.mpr hcompl
      have hfin_ed : Metric.infEDist x Ωᶜ ≠ ⊤ :=
        ((Metric.infEDist_le_edist_of_mem hz₀).trans_lt (edist_lt_top x z₀)).ne
      have hlt_real : Real.sqrt n * ε < (Metric.infEDist x Ωᶜ).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin_ed).mp hx_edist
      let r₂ := ((Metric.infEDist x Ωᶜ).toReal - Real.sqrt n * ε) / 2
      refine ⟨r₂, by dsimp [r₂]; linarith, fun z hz ↦ ?_⟩
      by_contra hznot
      have hed := Metric.infEDist_le_edist_of_mem (x := x) (show z ∈ Ωᶜ from hznot)
      rw [edist_dist, dist_comm] at hed
      have hle_tr := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
        (ENNReal.toReal_ofReal dist_nonneg)
      have hz_lt := mem_ball.mp hz
      dsimp [r₂] at hz_lt
      linarith
  obtain ⟨r₂, hr₂_pos, hr₂_ball_Ω⟩ := hball_Ω
  let δ : ℝ := min (r₁ / (Real.sqrt n + 1)) (r₂ / (Real.sqrt n + 1))
  have hδ_pos : 0 < δ := lt_min (div_pos hr₁_pos (by positivity)) (div_pos hr₂_pos (by positivity))
  have hy_ex (i : Fin n) : ∃ y : ℚ, |x.ofLp i - (y : ℝ)| < δ / 4 := by
    obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show x.ofLp i - δ / 4 < x.ofLp i + δ / 4 by linarith)
    exact ⟨y, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose y hy_dist using hy_ex
  obtain ⟨q_r, hqr_gt, hqr_lt⟩ := exists_rat_btwn
    (show ε + δ / 4 < ε + δ / 2 by linarith)
  let q₁ : Fin n → ℚ := fun i ↦ y i - q_r
  let q₂ : Fin n → ℚ := fun i ↦ y i + q_r
  have hqr_pos : (0 : ℝ) < (q_r : ℝ) := by linarith
  have hq_lt : ∀ i : Fin n, q₁ i < q₂ i := fun i ↦ by
    dsimp [q₁, q₂]; exact_mod_cast (by push_cast; linarith : ((y i - q_r : ℚ) : ℝ) < y i + q_r)
  have hab_real : ∀ i : Fin n, (q₁ i : ℝ) < (q₂ i : ℝ) := fun i ↦ by exact_mod_cast hq_lt i
  have hab_shrunk : ∀ i : Fin n, (q₁ i : ℝ) + ε < (q₂ i : ℝ) - ε := fun i ↦ by
    dsimp [q₁, q₂]; push_cast; linarith
  have hnorm_bound {z : Euc (Fin n)} {M : ℝ} (hM : 0 ≤ M)
      (hcoord : ∀ i : Fin n, |z.ofLp i - x.ofLp i| ≤ M) : dist z x ≤ Real.sqrt n * M := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin n, ‖(z - x).ofLp i‖ ^ 2 ≤ (n : ℝ) * M ^ 2 := by
      calc ∑ i : Fin n, ‖(z - x).ofLp i‖ ^ 2
          ≤ ∑ _ : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (z.ofLp i - x.ofLp i), hcoord i]) (hcoord i)
        _ = (n : ℝ) * M ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin n, ‖(z - x).ofLp i‖ ^ 2)
        ≤ Real.sqrt ((n : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * M := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM]
  have hQ_cc_Ω : IsCompactlyContained (openCube (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₂ i : ℝ))) Ω := by
    rw [isCompactlyContained_iff, closure_openCube hab_real]
    refine ⟨isCompact_closedCube _ _, fun z hz ↦ hr₂_ball_Ω (mem_ball.mpr ?_)⟩
    rw [mem_closedCube] at hz
    have hcoord (i : Fin n) : |z.ofLp i - x.ofLp i| ≤ ε + 3 * δ / 4 := by
      have hzi := hz i; dsimp [q₁, q₂] at hzi; push_cast at hzi
      have hyi := abs_lt.mp (hy_dist i)
      rw [abs_le]; exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
    have hd := hnorm_bound (by positivity) hcoord
    have hδ_r₂ : Real.sqrt n * (3 * δ / 4) < r₂ := by
      have hle : δ ≤ r₂ / (Real.sqrt n + 1) := min_le_right _ _
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt n + 1)).mp hle
      nlinarith
    linarith [show Real.sqrt n * (ε + 3 * δ / 4) = Real.sqrt n * ε + Real.sqrt n * (3 * δ / 4) by
      ring]
  refine ⟨q₁, q₂, hq_lt, hQ_cc_Ω, ?_, ?_⟩
  · rw [parallelSet_openCube_eq hn _ _ hε]
    refine mem_openCube.mpr fun i ↦ ?_
    dsimp [q₁, q₂]; push_cast
    have hyi := abs_lt.mp (hy_dist i)
    exact ⟨by linarith, by linarith⟩
  · rw [parallelSet_openCube_eq hn _ _ hε, isCompactlyContained_iff, closure_openCube hab_shrunk]
    refine ⟨isCompact_closedCube _ _, fun z hz ↦ hr₁_ball_A (mem_ball.mpr ?_)⟩
    rw [mem_closedCube] at hz
    have hcoord (i : Fin n) : |z.ofLp i - x.ofLp i| ≤ 3 * δ / 4 := by
      have hzi := hz i; dsimp [q₁, q₂] at hzi; push_cast at hzi
      have hyi := abs_lt.mp (hy_dist i)
      rw [abs_le]; exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
    have hd := hnorm_bound (by positivity) hcoord
    have hle : δ ≤ r₁ / (Real.sqrt n + 1) := min_le_left _ _
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt n + 1)).mp hle
    nlinarith

/-- **Theorem 9.1 (measure-equality form, `\label{thm:flux_localrecovery}`)**: for every Cauchy
flux $\mathcal{F}$ and $U \in \mathcal{O}_\mu$, the Cauchy flux measure $\mathcal{F}_U$ is the
normal-trace measure $(\mathbf{F} \cdot \nu)_{\partial U}$ of the constructed field $\mathbf{F} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$. -/
theorem cauchyFluxMeasure_eq_normalTraceMeasure {Ω U : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : U ∈ adaptedOpenClass Ω μ) :
    HasNormalTraceMeasure Ω (constructedFluxField Ω σ μ ℱ) U (cauchyFluxMeasure Ω ℱ U) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ := hℱ.isOpen_domain
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hΩ⟩
  let F := constructedFluxField Ω σ μ ℱ
  have hF : IsExtendedDivMeasure Ω F := isExtendedDivMeasure_constructedFluxField hℱ
  let ℱ_F := normalTraceCauchyFlux Ω₀ F
  have hℱ_F : IsCauchyFlux Ω σ (domScale n • μ) ℱ_F :=
    isCauchyFlux_normalTrace_constructedFluxField hℱ
  have hU_ad' : U ∈ adaptedOpenClass Ω (domScale n • μ) := by
    rwa [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
  obtain ⟨ν_U, hν_U, -⟩ := existsUnique_hasNormalTraceMeasure_constructedFluxField hℱ hU
  have hℱF_eq_νU : cauchyFluxMeasure Ω ℱ_F U = ν_U :=
    cauchyFluxMeasure_normalTraceCauchyFlux Ω₀ hF
      (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
      (variation_constructedFluxField_le_domScale hℱ) hU_ad' hν_U
  suffices hmeas_eq : cauchyFluxMeasure Ω ℱ U = cauchyFluxMeasure Ω ℱ_F U by
    rwa [hmeas_eq, hℱF_eq_νU]
  obtain ⟨hU_open, hUΩ, _⟩ := mem_adaptedOpenClass.mp hU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfr_emp : frontier U = ∅ := by
      by_cases hne : U.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have huniv : U = univ := eq_univ_of_forall fun y ↦ by
          rw [Subsingleton.elim y x]; exact hx
        simp [huniv]
      · rw [not_nonempty_iff_eq_empty.mp hne]; simp
    have hzero (τ : SignM 0) (hτ : IsConcentratedOn τ (frontier U)) : τ = 0 := by
      ext B hB
      exact (VectorMeasure.variation_apply_eq_zero MeasurableSet.empty.compl).mp
        (hfr_emp ▸ isConcentratedOn_iff.mp hτ) B (by simp) hB
    rw [hzero _ (isConcentratedOn_cauchyFluxMeasure Ω ℱ U),
      hzero _ (isConcentratedOn_cauchyFluxMeasure Ω ℱ_F U)]
  · obtain ⟨x₀, hx₀⟩ := exists_isGoodCubeShift hℱ
    obtain ⟨V, hV_mem, hV_open, _, hV_mono, _, hV_union⟩ :=
      exists_goodCubeUnion_exhaustion x₀ hU_open hUΩ
    have hV_sub (k : ℕ) : closure (V k) ⊆ U :=
      (hV_mono k).trans (subset_closure.trans (hV_union ▸ subset_iUnion (fun j ↦ closure (V j)) _))
    have hV_rec (k : ℕ) := goodCubeUnion_recovery hℱ hx₀ (hV_mem k)
    have hV_str_μ (k : ℕ) : V k ∈ strongAdaptedOpenClass Ω μ ∧
        (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧ μ (frontier (V k)) = 0 :=
      ⟨(hV_rec k).1, (hV_rec k).2.1, (hV_rec k).2.2.2.1⟩
    have hV_str_μ' (k : ℕ) : V k ∈ strongAdaptedOpenClass Ω (domScale n • μ) ∧
        (closure (V k))ᶜ ∈ globalStrongAdaptedOpenClass Ω (domScale n • μ) ∧
        (domScale n • μ) (frontier (V k)) = 0 := by
      rw [strongAdaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ,
        globalStrongAdaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ,
        smul_apply, smul_eq_mul, (hV_rec k).2.2.2.1, mul_zero]
      exact ⟨(hV_rec k).1, (hV_rec k).2.1, rfl⟩
    have hV_neg_ℱ (k : ℕ) :
        cauchyFluxMeasure Ω ℱ (V k) = -complementCauchyFluxMeasure Ω ℱ (V k) := by
      obtain ⟨νk, hνk, -⟩ := (hV_rec k).2.2.2.2.1
      have hc := (hV_rec k).2.2.2.2.2 νk hνk
      exact hc.1.trans hc.2.1
    have hV_neg_F (k : ℕ) :
        cauchyFluxMeasure Ω ℱ_F (V k) = -complementCauchyFluxMeasure Ω ℱ_F (V k) := by
      obtain ⟨νk, hνk, -⟩ := (hV_rec k).2.2.2.2.1
      have hc := (hV_rec k).2.2.2.2.2 νk hνk
      have hVk_ad' : V k ∈ adaptedOpenClass Ω (domScale n • μ) := by
        rw [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
        exact strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (hV_rec k).1
      have hℱF_νk : cauchyFluxMeasure Ω ℱ_F (V k) = νk :=
        cauchyFluxMeasure_normalTraceCauchyFlux Ω₀ hF
          (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
          (variation_constructedFluxField_le_domScale hℱ) hVk_ad' hνk
      exact hℱF_νk.trans (hc.2.1.trans
        (hc.2.2.1.trans (congrArg Neg.neg (exteriorNormalTraceMeasure_def Ω₀ F (V k)))))
    have hV_eq_flux (k : ℕ) : cauchyFluxMeasure Ω ℱ (V k) = cauchyFluxMeasure Ω ℱ_F (V k) := by
      obtain ⟨νk, hνk, -⟩ := (hV_rec k).2.2.2.2.1
      have hc := (hV_rec k).2.2.2.2.2 νk hνk
      have hVk_ad' : V k ∈ adaptedOpenClass Ω (domScale n • μ) := by
        rw [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
        exact strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (hV_rec k).1
      exact hc.1.trans (cauchyFluxMeasure_normalTraceCauchyFlux Ω₀ hF
        (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
        (variation_constructedFluxField_le_domScale hℱ) hVk_ad' hνk).symm
    let P_rat : Set ((Fin n → ℚ) × (Fin n → ℚ)) :=
      {p | (∀ i, p.1 i < p.2 i) ∧
        IsCompactlyContained (openCube (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ))) Ω}
    have hPrat_count : P_rat.Countable := Set.to_countable P_rat
    have hae_cube (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ P_rat) :
        ∀ᵐ ε : ℝ ∂(volume.restrict (Ioi 0)),
          cauchyFluxMeasure Ω ℱ U
              (openCube (fun i ↦ (p.1 i : ℝ) + ε) (fun i ↦ (p.2 i : ℝ) - ε)) =
            cauchyFluxMeasure Ω ℱ_F U
              (openCube (fun i ↦ (p.1 i : ℝ) + ε) (fun i ↦ (p.2 i : ℝ) - ε)) := by
      let Qp := openCube (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ))
      have hae1 := ae_parallelSet_cauchyFlux_tendsto_exhaustion hℱ hU (isOpen_openCube _ _) hp.2
        hV_open hV_sub hV_mono hV_union hV_str_μ hV_neg_ℱ
      have hae2 := ae_parallelSet_cauchyFlux_tendsto_exhaustion hℱ_F hU_ad' (isOpen_openCube _ _)
        hp.2 hV_open hV_sub hV_mono hV_union hV_str_μ' hV_neg_F
      filter_upwards [hae1, hae2, self_mem_ae_restrict measurableSet_Ioi] with ε h1 h2
        (hε_pos : 0 < ε)
      have heq_seq (k : ℕ) :
          ℱ (V k) (parallelSet Qp ε ∩ frontier (V k)) =
            ℱ_F (V k) (parallelSet Qp ε ∩ frontier (V k)) := by
        have hVk_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ (hV_rec k).1
        have hVk_ad' : V k ∈ adaptedOpenClass Ω (domScale n • μ) := by
          rwa [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
        have hm_par : MeasurableSet (parallelSet Qp ε) :=
          (isOpen_parallelSet (isOpen_openCube _ _) ε).measurableSet
        rw [← cauchyFluxMeasure_apply_eq_inter_frontier hℱ hVk_ad hm_par,
          ← cauchyFluxMeasure_apply_eq_inter_frontier hℱ_F hVk_ad' hm_par, hV_eq_flux k]
      have hlim_eq := tendsto_nhds_unique h1.2 (h2.2.congr fun k ↦ (heq_seq k).symm)
      have hm_sh : MeasurableSet (openCube (fun i ↦ (p.1 i : ℝ) + ε) (fun i ↦ (p.2 i : ℝ) - ε)) :=
        measurableSet_openCube _ _
      rw [cauchyFluxMeasure_apply_eq_inter_frontier hℱ hU hm_sh,
        cauchyFluxMeasure_apply_eq_inter_frontier hℱ_F hU_ad' hm_sh,
        ← parallelSet_openCube_eq hn _ _ hε_pos, hlim_eq]
    obtain ⟨η, hη_pos, hη_sub⟩ := hUΩ.isCompact_closure.exists_thickening_subset_open hΩ
      hUΩ.closure_subset
    let r₀ : ℝ := η / (2 * Real.sqrt n + 2)
    have hr₀_pos : 0 < r₀ := div_pos hη_pos (by positivity)
    obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_all⟩ := exists_mem_Ioo_of_ae_Ioi
      ((ae_ball_iff hPrat_count).mpr hae_cube) le_rfl hr₀_pos
    have hclU_sub_par : closure U ⊆ parallelSet Ω (Real.sqrt n * ε) := by
      intro x hx
      have hxΩ : x ∈ Ω := hUΩ.closure_subset hx
      rw [parallelSet_of_pos Ω (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hε_pos)]
      refine ⟨hxΩ, ?_⟩
      rw [infEDist_frontier_eq_infEDist_compl hΩ hxΩ]
      have hlt_η : Real.sqrt n * ε < η := by
        have h1 : Real.sqrt n * ε < Real.sqrt n * r₀ :=
          mul_lt_mul_of_pos_left hε_lt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
        have h2 : (2 * Real.sqrt n + 2) * r₀ = η := mul_div_cancel₀ η (by positivity)
        nlinarith [Real.sqrt_nonneg n, hr₀_pos]
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr hlt_η)
        (le_iInf₂ fun y hy ↦ ?_)
      rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt_d; push Not at hlt_d
      exact hy (hη_sub (Metric.mem_thickening_iff.mpr ⟨x, hx, by rw [dist_comm]; exact hlt_d⟩))
    let Qsh := fun p : (Fin n → ℚ) × (Fin n → ℚ) ↦
      openCube (fun i ↦ (p.1 i : ℝ) + ε) (fun i ↦ (p.2 i : ℝ) - ε)
    let 𝒜 : Set (Set (Euc (Fin n))) :=
      {A | ∃ p ∈ P_rat, A = Qsh p} ∪ {A | MeasurableSet A ∧ Disjoint A (closure U)}
    have h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A := by
      rintro A (⟨p, _, rfl⟩ | ⟨hAm, _⟩)
      · exact measurableSet_openCube _ _
      · exact hAm
    have hpi : IsPiSystem 𝒜 := by
      rintro A hA B hB hne
      rcases hA with ⟨p, hp, rfl⟩ | ⟨hAm, hAd⟩
      · rcases hB with ⟨q, hq, rfl⟩ | ⟨hBm, hBd⟩
        · let r : (Fin n → ℚ) × (Fin n → ℚ) :=
            (fun i ↦ max (p.1 i) (q.1 i), fun i ↦ min (p.2 i) (q.2 i))
          have hinter_sh : Qsh p ∩ Qsh q = Qsh r := by
            dsimp [Qsh, r]; rw [openCube_inter_openCube]
            congr 1 <;> ext i <;> simp [max_add_add_right, min_sub_sub_right]
          rw [hinter_sh] at hne ⊢
          obtain ⟨z, hz⟩ := hne
          rw [mem_openCube] at hz
          have hr_lt : ∀ i : Fin n, r.1 i < r.2 i := fun i ↦ by
            have hlt : (r.1 i : ℝ) < (r.2 i : ℝ) := by linarith [(hz i).1, (hz i).2]
            exact_mod_cast hlt
          have hinter_big : openCube (fun i ↦ (r.1 i : ℝ)) (fun i ↦ (r.2 i : ℝ)) =
              openCube (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ)) ∩
                openCube (fun i ↦ (q.1 i : ℝ)) (fun i ↦ (q.2 i : ℝ)) := by
            rw [openCube_inter_openCube]; congr 1 <;> ext i <;> simp [r, Rat.cast_max, Rat.cast_min]
          exact Or.inl ⟨r, ⟨hr_lt, hinter_big ▸ hp.2.mono_left inter_subset_left⟩, rfl⟩
        · exact Or.inr ⟨(measurableSet_openCube _ _).inter hBm, hBd.mono_left inter_subset_right⟩
      · exact Or.inr ⟨hAm.inter (h𝒜_meas B hB), hAd.mono_left inter_subset_left⟩
    have hcov_pt {W : Set (Euc (Fin n))} (hW : IsOpen W) {x : Euc (Fin n)}
        (hxW : x ∈ W) (hxU : x ∈ closure U) : ∃ p ∈ P_rat, x ∈ Qsh p ∧ Qsh p ⊆ W := by
      let A_x := W ∩ parallelSet Ω (Real.sqrt n * ε)
      obtain ⟨q₁, q₂, hq_lt, hQ_cc, hx_mem, hQ_subA⟩ :=
        exists_rat_openCube_parallelSet_mem_of_subset_parallelSet_sqrt hn hΩ
          (hW.inter (isOpen_parallelSet hΩ _)) hε_pos inter_subset_right ⟨hxW, hclU_sub_par hxU⟩
      rw [parallelSet_openCube_eq hn _ _ hε_pos] at hx_mem hQ_subA
      exact ⟨(q₁, q₂), ⟨hq_lt, hQ_cc⟩, hx_mem, hQ_subA.subset.trans inter_subset_left⟩
    have hgen : MeasurableSpace.generateFrom 𝒜 =
        (inferInstance : MeasurableSpace (Euc (Fin n))) := by
      refine le_antisymm (MeasurableSpace.generateFrom_le h𝒜_meas) ?_
      rw [BorelSpace.measurable_eq (α := Euc (Fin n))]
      refine MeasurableSpace.generateFrom_le fun W hW ↦ ?_
      let subP := {p ∈ P_rat | Qsh p ⊆ W}
      have hsubP_c : subP.Countable := hPrat_count.mono fun _ hp ↦ hp.1
      have hW_decomp : W = (⋃ p ∈ subP, Qsh p) ∪ (W \ closure U) := by
        refine Subset.antisymm (fun x hxW ↦ ?_)
          (union_subset (iUnion₂_subset fun _ hp ↦ hp.2) sdiff_subset)
        by_cases hxU : x ∈ closure U
        · obtain ⟨p, hp, hxp, hpW⟩ := hcov_pt hW hxW hxU
          exact Or.inl (mem_biUnion ⟨hp, hpW⟩ hxp)
        · exact Or.inr ⟨hxW, hxU⟩
      rw [hW_decomp]
      exact (MeasurableSet.biUnion hsubP_c fun p hp ↦
        MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨p, hp.1, rfl⟩)).union
          (MeasurableSpace.measurableSet_generateFrom
            (Or.inr ⟨(hW.sdiff isClosed_closure).measurableSet, disjoint_sdiff_self_left⟩))
    have hexh : ∃ B : ℕ → Set (Euc (Fin n)), (∀ k, B k ∈ 𝒜) ∧ frontier U ⊆ ⋃ k, B k := by
      by_cases hPrat_ne : P_rat.Nonempty
      · obtain ⟨f, hf_range⟩ := hPrat_count.exists_eq_range hPrat_ne
        refine ⟨fun k ↦ Qsh (f k),
          fun k ↦ Or.inl ⟨f k, hf_range ▸ mem_range_self k, rfl⟩, fun x hxfr ↦ ?_⟩
        obtain ⟨p, hp, hxp, _⟩ := hcov_pt isOpen_univ (mem_univ x) (frontier_subset_closure hxfr)
        obtain ⟨k, hk⟩ := hf_range.symm ▸ hp
        rw [← hk] at hxp
        exact mem_iUnion.mpr ⟨k, hxp⟩
      · refine ⟨fun _ ↦ (closure U)ᶜ,
          fun _ ↦ Or.inr ⟨isClosed_closure.isOpen_compl.measurableSet, disjoint_compl_left⟩,
          fun x hxfr ↦ ?_⟩
        obtain ⟨p, hp, -⟩ := hcov_pt isOpen_univ (mem_univ x) (frontier_subset_closure hxfr)
        exact False.elim (hPrat_ne ⟨p, hp⟩)
    refine signedMeasure_eq_of_eq_on_piSystem_concentrated hpi hgen
      (isConcentratedOn_cauchyFluxMeasure Ω ℱ U)
      (isConcentratedOn_cauchyFluxMeasure Ω ℱ_F U) hexh ?_
    rintro A (⟨p, hp, rfl⟩ | ⟨hAm, hAd⟩)
    · exact hε_all p hp
    · have hsub_compl : A ⊆ (frontier U)ᶜ :=
        fun x hx hxfr ↦ disjoint_left.mp hAd hx (frontier_subset_closure hxfr)
      have h1 : cauchyFluxMeasure Ω ℱ U A = 0 :=
        (VectorMeasure.variation_apply_eq_zero isClosed_frontier.measurableSet.compl).mp
          (isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure Ω ℱ U)) A hsub_compl hAm
      have h2 : cauchyFluxMeasure Ω ℱ_F U A = 0 :=
        (VectorMeasure.variation_apply_eq_zero isClosed_frontier.measurableSet.compl).mp
          (isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure Ω ℱ_F U)) A hsub_compl hAm
      rw [h1, h2]

/-- **Theorem 9.1 (`\label{thm:flux_localrecovery}`, `\label{eq:flux_trace_equality}`,
`main.tex` lines 3810–3818 and 4109–4320)**: for any Cauchy flux $\mathcal{F}$ and its associated
field $\mathbf{F} = \mathrm{constructedFluxField}\,\Omega\,\sigma\,\mu\,\mathcal{F} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$, on every $U \in \mathcal{O}_\mu$, $(\mathbf{F} \cdot
\nu)_{\partial U}$ is represented by a unique signed Borel measure $\nu$ and
$\mathcal{F}_U(S) = \nu(S)$ for all Borel $S \subseteq \partial U$. -/
theorem local_recovery_constructedFluxField {Ω U : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : U ∈ adaptedOpenClass Ω μ) :
    let F := constructedFluxField Ω σ μ ℱ
    (∃! ν : SignM n, HasNormalTraceMeasure Ω F U ν) ∧
      (∀ ν : SignM n, HasNormalTraceMeasure Ω F U ν →
        cauchyFluxMeasure Ω ℱ U = ν ∧
        ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ U S = ν S) ∧
      ∀ S, MeasurableSet S → S ⊆ frontier U →
        ℱ U S = normalTraceCauchyFlux ⟨Ω, hℱ.isOpen_domain⟩ F U S := by
  have hex := existsUnique_hasNormalTraceMeasure_constructedFluxField hℱ hU
  have hτ := cauchyFluxMeasure_eq_normalTraceMeasure hℱ hU
  refine ⟨hex, fun ν hν ↦ ?_, fun S hS hSU ↦ ?_⟩
  · have heq : cauchyFluxMeasure Ω ℱ U = ν := hτ.unique hℱ.isOpen_domain hν
    refine ⟨heq, fun S hS hSU ↦ ?_⟩
    rw [← cauchyFluxMeasure_apply hℱ hU hS hSU, heq]
  · rw [← cauchyFluxMeasure_apply hℱ hU hS hSU,
      normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure ⟨Ω, hℱ.isOpen_domain⟩ hτ]

/-- **Theorem 6.6 (`\label{maintheorem}`, `main.tex` lines 2418–2432 and 4325–4329)**:
for any Cauchy flux $\mathcal{F}$ on $\Omega$ with source $\sigma$ and dominating measure $\mu$,
there exists a unique extended divergence-measure field $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}
(\Omega)$ such that $-\mathrm{div}\,\mathbf{F} = \sigma$ and $\mathcal{F}_U(S) = (\mathbf{F} \cdot
\nu)_{\partial U}(S)$ for every $U \in \mathcal{O}_\mu$ and Borel $S \subseteq \partial U$ (and
moreover $|\mathbf{F}| \le n\,\mu$ and $\mathcal{F}_U(\partial U) = \langle \mathbf{F} \cdot \nu,
\mathbb{1}_\Omega \rangle_{\partial U}$ for all open $U \Subset \Omega$); conversely, every
$\mathbf{G} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ defines a Cauchy flux with $\mu = |\mathbf{G}|$
and $\sigma = -\mathrm{div}\,\mathbf{G}$. -/
theorem existsUnique_representing_divMeasureField_of_isCauchyFlux {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    let F := constructedFluxField Ω σ μ ℱ
    (∃! G : VecM n, IsExtendedDivMeasure Ω G ∧ -divMeasure Ω G = σ ∧
      ∀ U ∈ adaptedOpenClass Ω μ, ∀ ν : SignM n, HasNormalTraceMeasure Ω G U ν →
        ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ U S = ν S) ∧
    (IsExtendedDivMeasure Ω F ∧ F.variation ≤ n • μ ∧ -divMeasure Ω F = σ ∧
      (∀ U, IsOpen U → IsCompactlyContained U Ω →
        ℱ U (frontier U) =
          normalTraceW1Infty ⟨Ω, hℱ.isOpen_domain⟩ F U (w1pTopOne ⟨Ω, hℱ.isOpen_domain⟩)) ∧
      ∀ U ∈ adaptedOpenClass Ω μ, (∃! ν : SignM n, HasNormalTraceMeasure Ω F U ν) ∧
        ∀ ν : SignM n, HasNormalTraceMeasure Ω F U ν →
          cauchyFluxMeasure Ω ℱ U = ν ∧
          ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ U S = ν S) ∧
    ∀ (Ω' : Opens (Euc (Fin n))) (G : VecM n),
      IsExtendedDivMeasure (Ω' : Set (Euc (Fin n))) G →
      IsCauchyFlux (Ω' : Set (Euc (Fin n))) (-divMeasure (Ω' : Set (Euc (Fin n))) G) G.variation
        (normalTraceCauchyFlux Ω' G) := by
  dsimp only
  let F := constructedFluxField Ω σ μ ℱ
  have hF_dm := isExtendedDivMeasure_constructedFluxField hℱ
  have hF_div := neg_divMeasure_constructedFluxField hℱ
  have hF_var := variation_constructedFluxField_le hℱ
  have hF_glob : ∀ U, IsOpen U → IsCompactlyContained U Ω →
      ℱ U (frontier U) =
        normalTraceW1Infty ⟨Ω, hℱ.isOpen_domain⟩ F U (w1pTopOne ⟨Ω, hℱ.isOpen_domain⟩) :=
    fun U hU hUΩ ↦
      (cauchyFlux_frontier_eq_normalTrace_constructedFluxField hℱ hU hUΩ).1.trans
        (cauchyFlux_frontier_eq_normalTrace_constructedFluxField hℱ hU hUΩ).2
  refine ⟨⟨F, ⟨hF_dm, hF_div, fun U hU ν hν S hS hSU ↦
      ((local_recovery_constructedFluxField hℱ hU).2.1 ν hν).2 S hS hSU⟩,
    fun G ⟨hG_dm, _, hG_loc⟩ ↦ eq_constructedFluxField_of_forall_hasNormalTraceMeasure hℱ hG_dm
      hG_loc⟩,
    ⟨hF_dm, hF_var, hF_div, hF_glob, fun U hU ↦
      ⟨(local_recovery_constructedFluxField hℱ hU).1,
        (local_recovery_constructedFluxField hℱ hU).2.1⟩⟩,
    fun Ω' G hG ↦ isCauchyFlux_normalTraceCauchyFlux Ω' hG
      (isConcentratedOn_iff_isMeasureConcentratedOn_variation.mp hG.isConcentratedOn) le_rfl⟩

end LocalRecoveryAndMainTheorem

end Papers.arxiv_2410_09214
