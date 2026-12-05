module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Couthures, Thomas Mongaillard,
   Vineeth S. Varma, Samson Lasaulce, Irinel-Constantin Morărescu, "Analysis of a continuous
   opinion and discrete action dynamics model coupled with an external dynamics",
   arXiv:2403.09473v3,
   https://arxiv.org/abs/2403.09473, DOI: https://doi.org/10.23919/ECC64448.2024.10591291.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_09473.Defs

/-!
# Coupled CODA and External Observation Dynamics: Action Preservation and Polarized Clusters

Action-preservation criteria and polarized-cluster invariance results for the discrete-time
continuous opinion and discrete action (CODA) dynamics coupled with an external pollution
observation signal (`arXiv:2403.09473v3`, `main_arxiv.tex`,
Section 3.3).

## Main declarations

- **Step-level and trajectory action preservation**:
  `Dynamics.opinionActionStep_cubicOpinionMap_eq_one`,
  `Dynamics.opinionActionStep_cubicOpinionMap_eq_neg_one`,
  `Dynamics.decoupledAction_succ_eq_one_of_effectiveField_nonneg`,
  `Dynamics.coupledAction_succ_eq_one_of_effectiveField_nonneg`,
  `Dynamics.decoupledAction_succ_eq_neg_one_of_effectiveField_nonpos`,
  `Dynamics.coupledAction_succ_eq_neg_one_of_effectiveField_nonpos`.
- **Weak-coupling majority-neighbor action preservation**:
  `Dynamics.effectiveField_pos_of_negNeighborCount_lt`,
  `Dynamics.effectiveField_neg_of_posNeighborCount_lt`,
  `Dynamics.decoupledAction_succ_eq_one_of_negNeighborCount_lt`,
  `Dynamics.coupledAction_succ_eq_one_of_negNeighborCount_lt`,
  `Dynamics.decoupledAction_succ_eq_neg_one_of_posNeighborCount_lt`,
  `Dynamics.coupledAction_succ_eq_neg_one_of_posNeighborCount_lt`,
  `Dynamics.lemma_weak_coupling_neg_erratum_counterexample`.
- **Weakly robust polarized clusters and conditional action invariance**:
  `Dynamics.IsWeaklyRobustPolarizedCluster`,
  `Dynamics.isWeaklyRobustPolarizedCluster_def`,
  `Dynamics.isWeaklyRobustPolarizedCluster_iff`,
  `Dynamics.isWeaklyRobustPolarizedCluster_iff_card`,
  `Dynamics.decoupledAction_eq_init_of_isWeaklyRobustPolarizedCluster`,
  `Dynamics.coupledAction_eq_init_of_isWeaklyRobustPolarizedCluster`,
  `Dynamics.coupledAction_eq_init_of_isWeaklyRobustPolarizedCluster_of_isOffBorderInitial`.
- **Strongly robust polarized clusters, unconditional action invariance, and high-coupling
  obstruction**:
  `Dynamics.IsStronglyRobustPolarizedCluster`,
  `Dynamics.isStronglyRobustPolarizedCluster_def`,
  `Dynamics.isStronglyRobustPolarizedCluster_iff`,
  `Dynamics.isStronglyRobustPolarizedCluster_iff_card`,
  `Dynamics.IsStronglyRobustPolarizedCluster.isWeaklyRobustPolarizedCluster`,
  `Dynamics.decoupledAction_eq_init_of_isStronglyRobustPolarizedCluster`,
  `Dynamics.coupledAction_eq_init_of_isStronglyRobustPolarizedCluster`,
  `Dynamics.coupledAction_eq_init_of_isStronglyRobustPolarizedCluster_of_isOffBorderInitial`,
  `Dynamics.not_isStronglyRobustPolarizedCluster_of_exists_inDegree_pos`,
  `Dynamics.not_isStronglyRobustPolarizedCluster_of_one_half_lt`.
- **Concrete bipolar strongly robust cluster witness on a 6-vertex barbell digraph**:
  `Dynamics.dumbbellDigraph`,
  `Dynamics.isLoopless_dumbbellDigraph`,
  `Dynamics.isSymmetric_dumbbellDigraph`,
  `Dynamics.reflTransGen_dumbbellDigraph`,
  `Dynamics.inDegree_dumbbellDigraph_pos`,
  `Dynamics.exists_bipolar_stronglyRobustPolarizedCluster_witness`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2403.09473v3`), Section 3.3
  ("Preservation of action", lines 236–314):
  - Effective-field sign preservation (Lemma 3, lines 239–253):
    `Dynamics.decoupledAction_succ_eq_one_of_effectiveField_nonneg`,
    `Dynamics.coupledAction_succ_eq_one_of_effectiveField_nonneg`,
    `Dynamics.decoupledAction_succ_eq_neg_one_of_effectiveField_nonpos`,
    `Dynamics.coupledAction_succ_eq_neg_one_of_effectiveField_nonpos`.
  - Weak-coupling majority-neighbor action preservation (Lemma 4, $\beta < 1 / (1 + n_i)$,
    lines 256–272):
    `Dynamics.effectiveField_pos_of_negNeighborCount_lt`,
    `Dynamics.effectiveField_neg_of_posNeighborCount_lt`,
    `Dynamics.decoupledAction_succ_eq_one_of_negNeighborCount_lt`,
    `Dynamics.coupledAction_succ_eq_one_of_negNeighborCount_lt`,
    `Dynamics.decoupledAction_succ_eq_neg_one_of_posNeighborCount_lt`,
    `Dynamics.coupledAction_succ_eq_neg_one_of_posNeighborCount_lt`.
  - Weakly robust polarized clusters and conditional preservation (Definition 1 and Proposition 2,
    lines 276–293):
    `Dynamics.IsWeaklyRobustPolarizedCluster`,
    `Dynamics.decoupledAction_eq_init_of_isWeaklyRobustPolarizedCluster`,
    `Dynamics.coupledAction_eq_init_of_isWeaklyRobustPolarizedCluster`.
  - Strongly robust polarized clusters, unconditional preservation, and non-existence for
    $\beta > 1 / 2$ (Definition 2 and Proposition 3, lines 296–314):
    `Dynamics.IsStronglyRobustPolarizedCluster`,
    `Dynamics.decoupledAction_eq_init_of_isStronglyRobustPolarizedCluster`,
    `Dynamics.coupledAction_eq_init_of_isStronglyRobustPolarizedCluster`,
    `Dynamics.not_isStronglyRobustPolarizedCluster_of_one_half_lt`.

## Formalization notes

- In `main_arxiv.tex` (`arXiv:2403.09473v3`, Section 3.3, Lemma 4, line 259),
  the second item of the weak-coupling majority-neighbor lemma prints the inequality direction
  $n_i^-(k) < n_i^+(k)$ rather than $n_i^-(k) > n_i^+(k)$ for preserving $q_i(k) = -1$. As shown by
  the source proof on lines 262–272, the negative effective-field condition requires
  $n_i^+(k) < n_i^-(k)$, formalized here in `Dynamics.effectiveField_neg_of_posNeighborCount_lt`,
  `Dynamics.decoupledAction_succ_eq_neg_one_of_posNeighborCount_lt`, and
  `Dynamics.coupledAction_succ_eq_neg_one_of_posNeighborCount_lt`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09473

namespace Dynamics

open Finset

section StepPreservation

/-- One cubic opinion update preserves action `1` whenever the target field `f` is nonnegative and
the current opinion `x` lies in `[0, 1]`. -/
theorem opinionActionStep_cubicOpinionMap_eq_one {qPrev f x : ℝ} (hf : 0 ≤ f) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hq : qPrev = 1) :
    opinionActionStep qPrev (cubicOpinionMap f x) = 1 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [cubicOpinionMap_zero_right]
    rcases eq_or_lt_of_le hf with rfl | hf_pos
    · rw [opinionActionStep_zero, hq]
    · exact opinionActionStep_of_pos qPrev hf_pos
  · rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · rw [cubicOpinionMap_one_right]
      exact opinionActionStep_of_pos qPrev zero_lt_one
    · refine opinionActionStep_of_pos qPrev ?_
      rcases le_or_gt x f with hxf | hfx
      · have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
        have hstep : 0 ≤ cubicOpinionMap f x - x := by
          rw [cubicOpinionMap_sub_self]
          exact mul_nonneg h1x2 (sub_nonneg.mpr hxf)
        linarith
      · have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
        have hgap : f - cubicOpinionMap f x < 0 := by
          rw [sub_cubicOpinionMap]
          exact mul_neg_of_pos_of_neg hx2 (sub_neg.mpr hfx)
        linarith

/-- One cubic opinion update preserves action `-1` whenever the target field `f` is nonpositive and
the current opinion `x` lies in `[-1, 0]`. -/
theorem opinionActionStep_cubicOpinionMap_eq_neg_one {qPrev f x : ℝ} (hf : f ≤ 0)
    (hx_lo : -1 ≤ x) (hx_hi : x ≤ 0) (hq : qPrev = -1) :
    opinionActionStep qPrev (cubicOpinionMap f x) = -1 := by
  rcases eq_or_lt_of_le hx_hi with rfl | hx_neg
  · rw [cubicOpinionMap_zero_right]
    rcases eq_or_lt_of_le hf with rfl | hf_neg
    · rw [opinionActionStep_zero, hq]
    · exact opinionActionStep_of_neg qPrev hf_neg
  · rcases eq_or_lt_of_le hx_lo with h_eq | hx_gt
    · rw [← h_eq, cubicOpinionMap_neg_one_right]
      exact opinionActionStep_of_neg qPrev (by norm_num)
    · refine opinionActionStep_of_neg qPrev ?_
      rcases le_or_gt f x with hfx | hxf
      · have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
        have hstep : cubicOpinionMap f x - x ≤ 0 := by
          rw [cubicOpinionMap_sub_self]
          exact mul_nonpos_of_nonneg_of_nonpos h1x2 (sub_nonpos.mpr hfx)
        linarith
      · have hx2 : 0 < x ^ 2 := sq_pos_of_neg hx_neg
        have hgap : 0 < f - cubicOpinionMap f x := by
          rw [sub_cubicOpinionMap]
          exact mul_pos hx2 (sub_pos.mpr hxf)
        linarith

variable {V : Type*} [Fintype V]

/-- Along the decoupled trajectory, a nonnegative effective field preserves action `1` at the next
time step. -/
theorem decoupledAction_succ_eq_one_of_effectiveField_nonneg (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {qp : ℕ → ℝ} (hqp : ∀ m, IsBinaryAction (qp m))
    {θ₀ : V → ℝ} {k : ℕ} {i : V} (hdeg : 0 < G.inDegree i) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hf : 0 ≤ effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i)
    (hq : decoupledAction G β qp θ₀ k i = 1) :
    decoupledAction G β qp θ₀ (k + 1) i = 1 := by
  have hIcc := decoupledOpinion_mem_Icc G hβ0 hβ1 hqp hdeg hθ k
  have hnonneg := decoupledAction_eq_one_imp_nonneg hq
  rw [decoupledAction_succ, decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ k hdeg,
    decoupledEffectiveField_eq]
  exact opinionActionStep_cubicOpinionMap_eq_one hf hnonneg hIcc.2 hq

/-- Along the coupled trajectory, a nonnegative effective field preserves action `1` at the next
time step. -/
theorem coupledAction_succ_eq_one_of_effectiveField_nonneg (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (p₀ : ℝ) {k : ℕ} {i : V}
    (hdeg : 0 < G.inDegree i) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hf : 0 ≤ effectiveField G β (coupledAction G β γ emin emax pbar θ₀ p₀ k)
      (coupledEnvAction G β γ emin emax pbar θ₀ p₀ k) i)
    (hq : coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) :
    coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i = 1 := by
  rw [coupledAction_eq_decoupledAction] at hf hq ⊢
  exact decoupledAction_succ_eq_one_of_effectiveField_nonneg G hβ0 hβ1
    (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀) hdeg hθ hf hq

/-- Along the decoupled trajectory, a nonpositive effective field preserves action `-1` at the next
time step. -/
theorem decoupledAction_succ_eq_neg_one_of_effectiveField_nonpos (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {qp : ℕ → ℝ} (hqp : ∀ m, IsBinaryAction (qp m))
    {θ₀ : V → ℝ} {k : ℕ} {i : V} (hdeg : 0 < G.inDegree i) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hf : effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i ≤ 0)
    (hq : decoupledAction G β qp θ₀ k i = -1) :
    decoupledAction G β qp θ₀ (k + 1) i = -1 := by
  have hIcc := decoupledOpinion_mem_Icc G hβ0 hβ1 hqp hdeg hθ k
  have hnonpos := decoupledAction_eq_neg_one_imp_nonpos hq
  rw [decoupledAction_succ, decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ k hdeg,
    decoupledEffectiveField_eq]
  exact opinionActionStep_cubicOpinionMap_eq_neg_one hf hIcc.1 hnonpos hq

/-- Along the coupled trajectory, a nonpositive effective field preserves action `-1` at the next
time step. -/
theorem coupledAction_succ_eq_neg_one_of_effectiveField_nonpos (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (p₀ : ℝ) {k : ℕ} {i : V}
    (hdeg : 0 < G.inDegree i) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hf : effectiveField G β (coupledAction G β γ emin emax pbar θ₀ p₀ k)
      (coupledEnvAction G β γ emin emax pbar θ₀ p₀ k) i ≤ 0)
    (hq : coupledAction G β γ emin emax pbar θ₀ p₀ k i = -1) :
    coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i = -1 := by
  rw [coupledAction_eq_decoupledAction] at hf hq ⊢
  exact decoupledAction_succ_eq_neg_one_of_effectiveField_nonpos G hβ0 hβ1
    (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀) hdeg hθ hf hq

end StepPreservation

section WeakCouplingMajority

variable {V : Type*} [Fintype V]

private lemma inDegree_pos_of_posNeighborCount_pos {G : Digraph V} {q : V → ℝ} {i : V}
    (h : 0 < posNeighborCount G q i) :
    0 < G.inDegree i := by
  rw [← card_posNeighborFinset, Finset.card_pos] at h
  obtain ⟨j, hj⟩ := h
  exact Digraph.inDegree_pos_iff.mpr ⟨j, (mem_posNeighborFinset.mp hj).1⟩

private lemma inDegree_pos_of_negNeighborCount_pos {G : Digraph V} {q : V → ℝ} {i : V}
    (h : 0 < negNeighborCount G q i) :
    0 < G.inDegree i := by
  rw [← card_negNeighborFinset, Finset.card_pos] at h
  obtain ⟨j, hj⟩ := h
  exact Digraph.inDegree_pos_iff.mpr ⟨j, (mem_negNeighborFinset.mp hj).1⟩

/-- Under weak coupling `0 ≤ β < 1 / (1 + n_i)` and a binary external signal `qp`, a strict
majority of `+1` in-neighbors over `-1` in-neighbors forces `0 < effectiveField G β q qp i`. -/
theorem effectiveField_pos_of_negNeighborCount_lt (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β)
    {q : V → ℝ} {qp : ℝ} {i : V} (hβ : β < 1 / (1 + (G.inDegree i : ℝ)))
    (hqp : IsBinaryAction qp) (hcnt : negNeighborCount G q i < posNeighborCount G q i) :
    0 < effectiveField G β q qp i := by
  have hdeg : 0 < G.inDegree i :=
    inDegree_pos_of_posNeighborCount_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
  have hn_pos : (0 : ℝ) < (G.inDegree i : ℝ) := Nat.cast_pos.mpr hdeg
  have h1n_pos : (0 : ℝ) < 1 + (G.inDegree i : ℝ) := by linarith
  have hβn : β * (1 + (G.inDegree i : ℝ)) < 1 := (lt_div_iff₀ h1n_pos).mp hβ
  have h1β : 0 < 1 - β := by nlinarith
  have hdiff_nat : negNeighborCount G q i + 1 ≤ posNeighborCount G q i := Nat.succ_le_of_lt hcnt
  have hdiff : (1 : ℝ) ≤ (posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ) := by
    have hcast : (negNeighborCount G q i : ℝ) + 1 ≤ (posNeighborCount G q i : ℝ) :=
      mod_cast hdiff_nat
    linarith
  have hqp_lo : -1 ≤ qp := hqp.mem_Icc.1
  have hmul_pos : 0 < (G.inDegree i : ℝ) * effectiveField G β q qp i := by
    have heq : (G.inDegree i : ℝ) * effectiveField G β q qp i =
        (1 - β) * ((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) +
          β * (G.inDegree i : ℝ) * qp := by
      rw [effectiveField_def]
      field_simp [hn_pos.ne']
    rw [heq]
    have hterm1 : 1 - β ≤
        (1 - β) * ((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) := by
      nlinarith
    have hβn_nonneg : 0 ≤ β * (G.inDegree i : ℝ) := mul_nonneg hβ0 hn_pos.le
    have hterm2 : -(β * (G.inDegree i : ℝ)) ≤ β * (G.inDegree i : ℝ) * qp := by
      nlinarith
    linarith
  exact pos_of_mul_pos_right hmul_pos hn_pos.le

/-- Under weak coupling `0 ≤ β < 1 / (1 + n_i)` and a binary external signal `qp`, a strict
majority of `-1` in-neighbors over `+1` in-neighbors forces `effectiveField G β q qp i < 0`. -/
theorem effectiveField_neg_of_posNeighborCount_lt (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β)
    {q : V → ℝ} {qp : ℝ} {i : V} (hβ : β < 1 / (1 + (G.inDegree i : ℝ)))
    (hqp : IsBinaryAction qp) (hcnt : posNeighborCount G q i < negNeighborCount G q i) :
    effectiveField G β q qp i < 0 := by
  have hdeg : 0 < G.inDegree i :=
    inDegree_pos_of_negNeighborCount_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
  have hn_pos : (0 : ℝ) < (G.inDegree i : ℝ) := Nat.cast_pos.mpr hdeg
  have h1n_pos : (0 : ℝ) < 1 + (G.inDegree i : ℝ) := by linarith
  have hβn : β * (1 + (G.inDegree i : ℝ)) < 1 := (lt_div_iff₀ h1n_pos).mp hβ
  have h1β : 0 < 1 - β := by nlinarith
  have hdiff_nat : posNeighborCount G q i + 1 ≤ negNeighborCount G q i := Nat.succ_le_of_lt hcnt
  have hdiff : (posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ) ≤ -1 := by
    have hcast : (posNeighborCount G q i : ℝ) + 1 ≤ (negNeighborCount G q i : ℝ) :=
      mod_cast hdiff_nat
    linarith
  have hqp_hi : qp ≤ 1 := hqp.mem_Icc.2
  have hmul_neg : (G.inDegree i : ℝ) * effectiveField G β q qp i < 0 := by
    have heq : (G.inDegree i : ℝ) * effectiveField G β q qp i =
        (1 - β) * ((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) +
          β * (G.inDegree i : ℝ) * qp := by
      rw [effectiveField_def]
      field_simp [hn_pos.ne']
    rw [heq]
    have hterm1 :
        (1 - β) * ((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) ≤ -(1 - β) := by
      nlinarith
    have hβn_nonneg : 0 ≤ β * (G.inDegree i : ℝ) := mul_nonneg hβ0 hn_pos.le
    have hterm2 : β * (G.inDegree i : ℝ) * qp ≤ β * (G.inDegree i : ℝ) := by
      nlinarith
    linarith
  exact neg_of_mul_neg_right hmul_neg hn_pos.le

/-- Along the decoupled trajectory under `0 ≤ β < 1 / (1 + n_i)`, having strictly more `+1` than
`-1` in-neighbors at step `k` preserves action `1` at step `k + 1`. -/
theorem decoupledAction_succ_eq_one_of_negNeighborCount_lt (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) {qp : ℕ → ℝ} (hqp : ∀ m, IsBinaryAction (qp m)) {θ₀ : V → ℝ} {k : ℕ} {i : V}
    (hβ : β < 1 / (1 + (G.inDegree i : ℝ))) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hcnt : negNeighborCount G (decoupledAction G β qp θ₀ k) i <
      posNeighborCount G (decoupledAction G β qp θ₀ k) i)
    (hq : decoupledAction G β qp θ₀ k i = 1) :
    decoupledAction G β qp θ₀ (k + 1) i = 1 := by
  have hdeg : 0 < G.inDegree i :=
    inDegree_pos_of_posNeighborCount_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
  have hn_pos : (0 : ℝ) < (G.inDegree i : ℝ) := Nat.cast_pos.mpr hdeg
  have hβ1 : β ≤ 1 := by
    have h1n : (1 : ℝ) ≤ 1 + (G.inDegree i : ℝ) := by linarith
    exact hβ.le.trans (div_le_one_of_le₀ h1n (by positivity))
  have hf := effectiveField_pos_of_negNeighborCount_lt G hβ0 hβ (hqp k) hcnt
  exact decoupledAction_succ_eq_one_of_effectiveField_nonneg G hβ0 hβ1 hqp hdeg hθ hf.le hq

/-- Along the coupled trajectory under `0 ≤ β < 1 / (1 + n_i)`, having strictly more `+1` than
`-1` in-neighbors at step `k` preserves action `1` at step `k + 1`. -/
theorem coupledAction_succ_eq_one_of_negNeighborCount_lt (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (p₀ : ℝ) {k : ℕ} {i : V}
    (hβ : β < 1 / (1 + (G.inDegree i : ℝ))) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hcnt : negNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i <
      posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i)
    (hq : coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) :
    coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i = 1 := by
  rw [coupledAction_eq_decoupledAction] at hcnt hq ⊢
  exact decoupledAction_succ_eq_one_of_negNeighborCount_lt G hβ0
    (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀) hβ hθ hcnt hq

/-- Along the decoupled trajectory under `0 ≤ β < 1 / (1 + n_i)`, having strictly more `-1` than
`+1` in-neighbors at step `k` preserves action `-1` at step `k + 1`. -/
theorem decoupledAction_succ_eq_neg_one_of_posNeighborCount_lt (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) {qp : ℕ → ℝ} (hqp : ∀ m, IsBinaryAction (qp m)) {θ₀ : V → ℝ} {k : ℕ} {i : V}
    (hβ : β < 1 / (1 + (G.inDegree i : ℝ))) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hcnt : posNeighborCount G (decoupledAction G β qp θ₀ k) i <
      negNeighborCount G (decoupledAction G β qp θ₀ k) i)
    (hq : decoupledAction G β qp θ₀ k i = -1) :
    decoupledAction G β qp θ₀ (k + 1) i = -1 := by
  have hdeg : 0 < G.inDegree i :=
    inDegree_pos_of_negNeighborCount_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt)
  have hn_pos : (0 : ℝ) < (G.inDegree i : ℝ) := Nat.cast_pos.mpr hdeg
  have hβ1 : β ≤ 1 := by
    have h1n : (1 : ℝ) ≤ 1 + (G.inDegree i : ℝ) := by linarith
    exact hβ.le.trans (div_le_one_of_le₀ h1n (by positivity))
  have hf := effectiveField_neg_of_posNeighborCount_lt G hβ0 hβ (hqp k) hcnt
  exact decoupledAction_succ_eq_neg_one_of_effectiveField_nonpos G hβ0 hβ1 hqp hdeg hθ hf.le hq

/-- Along the coupled trajectory under `0 ≤ β < 1 / (1 + n_i)`, having strictly more `-1` than
`+1` in-neighbors at step `k` preserves action `-1` at step `k + 1`. -/
theorem coupledAction_succ_eq_neg_one_of_posNeighborCount_lt (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (p₀ : ℝ) {k : ℕ} {i : V}
    (hβ : β < 1 / (1 + (G.inDegree i : ℝ))) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hcnt : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i <
      negNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i)
    (hq : coupledAction G β γ emin emax pbar θ₀ p₀ k i = -1) :
    coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i = -1 := by
  rw [coupledAction_eq_decoupledAction] at hcnt hq ⊢
  exact decoupledAction_succ_eq_neg_one_of_posNeighborCount_lt G hβ0
    (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀) hβ hθ hcnt hq

/-- Counterexample showing that under the reversed inequality `n_i^-(k) < n_i^+(k)` printed in
Section 3.3 (`main_arxiv.tex`, line 259), an agent with `β < 1 / (1 + n_i)` and `q_i(k) = -1`
need not preserve `q_i(k + 1) = -1` along a coupled trajectory satisfying `IsOffBorderInitial`. -/
theorem lemma_weak_coupling_neg_erratum_counterexample :
    let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
    let β : ℝ := 0
    let γ : ℝ := 1 / 2
    let emin : ℝ := 0
    let emax : ℝ := 1
    let pbar : ℝ := 2
    let θ₀ : Fin 2 → ℝ := ![(1 / 2 : ℝ), (-1 / 2 : ℝ)]
    let p₀ : ℝ := 0
    G.IsLoopless ∧
      G.IsSymmetric ∧
      (∀ i : Fin 2, 0 < G.inDegree i) ∧
      IsOffBorderInitial pbar θ₀ p₀ ∧
      0 ≤ β ∧ β < 1 / (1 + (G.inDegree 1 : ℝ)) ∧
      negNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 1 <
        posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 1 ∧
      coupledAction G β γ emin emax pbar θ₀ p₀ 0 1 = -1 ∧
      coupledAction G β γ emin emax pbar θ₀ p₀ 1 1 ≠ -1 := by
  classical
  intro G β γ emin emax pbar θ₀ p₀
  have hdec : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
  have hadj : ∀ u v : Fin 2, G.Adj u v ↔ u ≠ v := fun _ _ ↦ Iff.rfl
  have hl : G.IsLoopless := fun _ h ↦ h rfl
  have hs : G.IsSymmetric := fun _ _ h ↦ h.symm
  have hd : ∀ i : Fin 2, G.inDegree i = 1 := fun i ↦ by
    rw [← card_inNeighborFinset, Finset.card_eq_one]
    fin_cases i
    · refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inNeighborFinset.mpr (by simp [G]),
        fun u hu ↦ by rw [mem_inNeighborFinset] at hu; fin_cases u <;> simp_all [G]⟩⟩
    · refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inNeighborFinset.mpr (by simp [G]),
        fun u hu ↦ by rw [mem_inNeighborFinset] at hu; fin_cases u <;> simp_all [G]⟩⟩
  have hdeg : ∀ i : Fin 2, 0 < G.inDegree i := fun i ↦ by rw [hd i]; omega
  have hoff : IsOffBorderInitial pbar θ₀ p₀ := isOffBorderInitial_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num [θ₀], by norm_num [p₀, pbar]⟩
  have hq0_0 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 0 = 1 := by
    rw [coupledAction_zero]; exact initOpinionAction_of_pos (by norm_num [θ₀])
  have hq0_1 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 1 = -1 := by
    rw [coupledAction_zero]; exact initOpinionAction_of_neg (by norm_num [θ₀])
  have hpos0 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 1 = 1 := by
    rw [posNeighborCount_def, Finset.card_eq_one]
    refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_posNeighborFinset.mpr ⟨by simp [G], hq0_0⟩, fun u hu ↦ ?_⟩⟩
    rw [mem_posNeighborFinset] at hu
    fin_cases u <;> simp_all [G]
  have hneg0 : negNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 1 = 0 := by
    rw [negNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_negNeighborFinset] at hu
    fin_cases u
    · have h0 := hu.2; change coupledAction G β γ emin emax pbar θ₀ p₀ 0 0 = -1 at h0
      linarith [hq0_0]
    · simp [G] at hu
  have hf0 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 1 = 1 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 1
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 0 j), hpos0, hd 1]
    dsimp [β]; norm_num
  have hθ1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ 1 1 = 5 / 8 := by
    rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ 0 (hdeg 1),
      hf0, coupledOpinion_zero]
    change cubicOpinionMap 1 (-1 / 2) = 5 / 8
    rw [cubicOpinionMap_def]; norm_num
  have hq1 : coupledAction G β γ emin emax pbar θ₀ p₀ 1 1 = 1 :=
    coupledAction_eq_one_of_pos (by rw [hθ1]; norm_num)
  refine ⟨hl, hs, hdeg, hoff, le_rfl, ?_, by rw [hneg0, hpos0]; omega, hq0_1,
    by rw [hq1]; norm_num⟩
  rw [hd 1]; dsimp [β]; norm_num

end WeakCouplingMajority

section PolarizedClusters

variable {V : Type*} [Fintype V]

private lemma card_sdiff_eq_ncard [DecidableEq V] (G : Digraph V) (A : Finset V) (i : V) :
    #(inNeighborFinset G i \ A) = (G.inNeighborSet i \ (A : Set V)).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_sdiff, coe_inNeighborFinset]

private lemma card_inter_eq_ncard [DecidableEq V] (G : Digraph V) (A : Finset V) (i : V) :
    #(inNeighborFinset G i ∩ A) = (G.inNeighborSet i ∩ (A : Set V)).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_inter, coe_inNeighborFinset]

private lemma card_inter_and_sdiff_of_eq_one [DecidableEq V] (G : Digraph V) {q : V → ℝ}
    {A : Finset V} (hAq : ∀ j ∈ A, q j = 1) (i : V) :
    (#(inNeighborFinset G i ∩ A) : ℝ) ≤ (posNeighborCount G q i : ℝ) ∧
      (negNeighborCount G q i : ℝ) ≤ (#(inNeighborFinset G i \ A) : ℝ) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast Finset.card_le_card fun j hj ↦ by
      rw [ Finset.mem_inter, mem_inNeighborFinset] at hj
      exact mem_posNeighborFinset.mpr ⟨hj.1, hAq j hj.2⟩
  · exact_mod_cast Finset.card_le_card fun j hj ↦ by
      rw [mem_negNeighborFinset] at hj
      refine Finset.mem_sdiff.mpr ⟨mem_inNeighborFinset.mpr hj.1, fun hjA ↦ ?_⟩
      linarith [hAq j hjA, hj.2]

private lemma card_inter_and_sdiff_of_eq_neg_one [DecidableEq V] (G : Digraph V) {q : V → ℝ}
    {A : Finset V} (hAq : ∀ j ∈ A, q j = -1) (i : V) :
    (#(inNeighborFinset G i ∩ A) : ℝ) ≤ (negNeighborCount G q i : ℝ) ∧
      (posNeighborCount G q i : ℝ) ≤ (#(inNeighborFinset G i \ A) : ℝ) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast Finset.card_le_card fun j hj ↦ by
      rw [Finset.mem_inter, mem_inNeighborFinset] at hj
      exact mem_negNeighborFinset.mpr ⟨hj.1, hAq j hj.2⟩
  · exact_mod_cast Finset.card_le_card fun j hj ↦ by
      rw [mem_posNeighborFinset] at hj
      refine Finset.mem_sdiff.mpr ⟨mem_inNeighborFinset.mpr hj.1, fun hjA ↦ ?_⟩
      linarith [hAq j hjA, hj.2]

/-- A subset of agents `A` forms a weakly robust polarized cluster for initial action profile `q₀`
if all members of `A` share the same initial action and each `i ∈ A` has at least
`|N_i \ A| - (β / (1 - β)) * n_i` in-neighbors inside `A`. -/
def IsWeaklyRobustPolarizedCluster (G : Digraph V) (β : ℝ) (q₀ : V → ℝ) (A : Finset V) : Prop := by
  classical
  exact (∀ i ∈ A, ∀ j ∈ A, q₀ i = q₀ j) ∧
    ∀ i ∈ A, ((#(inNeighborFinset G i \ A) : ℝ) - β / (1 - β) * (G.inDegree i : ℝ) ≤
      (#(inNeighborFinset G i ∩ A) : ℝ))

/-- Definitional `Set.ncard` characterization of `Dynamics.IsWeaklyRobustPolarizedCluster`. -/
lemma isWeaklyRobustPolarizedCluster_def (G : Digraph V) (β : ℝ) (q₀ : V → ℝ) (A : Finset V) :
    IsWeaklyRobustPolarizedCluster G β q₀ A =
      ((∀ i ∈ A, ∀ j ∈ A, q₀ i = q₀ j) ∧
        ∀ i ∈ A, (((G.inNeighborSet i \ (A : Set V)).ncard : ℝ) -
          β / (1 - β) * (G.inDegree i : ℝ) ≤
            ((G.inNeighborSet i ∩ (A : Set V)).ncard : ℝ))) := by
  classical
  apply propext
  unfold IsWeaklyRobustPolarizedCluster
  simp_rw [card_sdiff_eq_ncard, card_inter_eq_ncard]

@[simp, grind =]
theorem isWeaklyRobustPolarizedCluster_iff {G : Digraph V} {β : ℝ} {q₀ : V → ℝ} {A : Finset V} :
    IsWeaklyRobustPolarizedCluster G β q₀ A ↔
      (∀ i ∈ A, ∀ j ∈ A, q₀ i = q₀ j) ∧
        ∀ i ∈ A, (((G.inNeighborSet i \ (A : Set V)).ncard : ℝ) -
          β / (1 - β) * (G.inDegree i : ℝ) ≤
            ((G.inNeighborSet i ∩ (A : Set V)).ncard : ℝ)) := by
  rw [isWeaklyRobustPolarizedCluster_def]

/-- Finset cardinality characterization of `Dynamics.IsWeaklyRobustPolarizedCluster` under
`[DecidableEq V]`. -/
theorem isWeaklyRobustPolarizedCluster_iff_card [DecidableEq V] {G : Digraph V} {β : ℝ}
    {q₀ : V → ℝ} {A : Finset V} :
    IsWeaklyRobustPolarizedCluster G β q₀ A ↔
      (∀ i ∈ A, ∀ j ∈ A, q₀ i = q₀ j) ∧
        ∀ i ∈ A, ((#(inNeighborFinset G i \ A) : ℝ) - β / (1 - β) * (G.inDegree i : ℝ) ≤
          (#(inNeighborFinset G i ∩ A) : ℝ)) := by
  rw [isWeaklyRobustPolarizedCluster_iff]
  simp_rw [card_sdiff_eq_ncard, card_inter_eq_ncard]

/-- Along the decoupled trajectory with `0 ≤ β < 1`, if `A` is a weakly robust polarized cluster
and the external observation signal `qp k` agrees with the initial cluster action for all `k`, then
every agent `i ∈ A` retains its initial action for all `k : ℕ`. -/
theorem decoupledAction_eq_init_of_isWeaklyRobustPolarizedCluster (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {qp : ℕ → ℝ} {θ₀ : V → ℝ} {A : Finset V}
    (hdeg : ∀ i ∈ A, 0 < G.inDegree i) (hθ : ∀ i ∈ A, θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hA : IsWeaklyRobustPolarizedCluster G β (decoupledAction G β qp θ₀ 0) A)
    (hqpA : ∀ k : ℕ, ∀ i ∈ A, qp k = decoupledAction G β qp θ₀ 0 i) :
    ∀ i ∈ A, ∀ k : ℕ, decoupledAction G β qp θ₀ k i = decoupledAction G β qp θ₀ 0 i := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · intro i hi; exact False.elim (Finset.notMem_empty i hi)
  · obtain ⟨hpol, hcard⟩ := isWeaklyRobustPolarizedCluster_iff_card.mp hA
    set q_init := decoupledAction G β qp θ₀ 0 i₀
    have hq_init_bin : IsBinaryAction q_init := isBinaryAction_decoupledAction G β qp θ₀ 0 i₀
    have hqp_eq : ∀ k, qp k = q_init := fun k ↦ hqpA k i₀ hi₀
    have hqp_bin : ∀ k, IsBinaryAction (qp k) := fun k ↦ by
      rw [hqp_eq k]; exact hq_init_bin
    have hall : ∀ k : ℕ, ∀ i ∈ A, decoupledAction G β qp θ₀ k i = q_init := by
      intro k
      induction k with
      | zero => intro i hi; exact hpol i hi i₀ hi₀
      | succ k ih =>
        intro i hi
        have hn_pos : (0 : ℝ) < (G.inDegree i : ℝ) := Nat.cast_pos.mpr (hdeg i hi)
        have h1β : 0 < 1 - β := sub_pos.mpr hβ1
        have hcard_i := hcard i hi
        rcases hq_init_bin with h1 | hneg1
        · have hAq : ∀ j ∈ A, decoupledAction G β qp θ₀ k j = 1 :=
            fun j hj ↦ (ih j hj).trans h1
          obtain ⟨hinter, hsdiff⟩ := card_inter_and_sdiff_of_eq_one G hAq i
          have hdiff : -(β / (1 - β) * (G.inDegree i : ℝ)) ≤
              (posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) := by linarith
          have hf : 0 ≤ effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i := by
            have hmul : 0 ≤ ((1 - β) / (G.inDegree i : ℝ)) *
                (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                  (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) +
                    β / (1 - β) * (G.inDegree i : ℝ)) :=
              mul_nonneg (div_nonneg h1β.le hn_pos.le) (by linarith)
            have heq : ((1 - β) / (G.inDegree i : ℝ)) *
                (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                  (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) +
                    β / (1 - β) * (G.inDegree i : ℝ)) =
                  effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i := by
              rw [effectiveField_def, hqp_eq k, h1]
              field_simp [h1β.ne', hn_pos.ne']
            linarith
          exact (decoupledAction_succ_eq_one_of_effectiveField_nonneg G hβ0 hβ1.le hqp_bin
            (hdeg i hi) (hθ i hi) hf (hAq i hi)).trans h1.symm
        · have hAq : ∀ j ∈ A, decoupledAction G β qp θ₀ k j = -1 :=
            fun j hj ↦ (ih j hj).trans hneg1
          obtain ⟨hinter, hsdiff⟩ := card_inter_and_sdiff_of_eq_neg_one G hAq i
          have hdiff :
              (posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) ≤
                  β / (1 - β) * (G.inDegree i : ℝ) := by linarith
          have hf : effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i ≤ 0 := by
            have hmul : ((1 - β) / (G.inDegree i : ℝ)) *
                (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                  (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) -
                    β / (1 - β) * (G.inDegree i : ℝ)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (div_nonneg h1β.le hn_pos.le) (by linarith)
            have heq : ((1 - β) / (G.inDegree i : ℝ)) *
                (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                  (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) -
                    β / (1 - β) * (G.inDegree i : ℝ)) =
                  effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i := by
              rw [effectiveField_def, hqp_eq k, hneg1]
              field_simp [h1β.ne', hn_pos.ne']
              ring
            linarith
          exact (decoupledAction_succ_eq_neg_one_of_effectiveField_nonpos G hβ0 hβ1.le hqp_bin
            (hdeg i hi) (hθ i hi) hf (hAq i hi)).trans hneg1.symm
    intro i hi k
    exact (hall k i hi).trans (hpol i hi i₀ hi₀).symm

/-- Along the coupled trajectory with `0 ≤ β < 1`, if `A` is a weakly robust polarized cluster and
`coupledEnvAction` agrees with the initial cluster action at every step, then every agent `i ∈ A`
retains its initial action for all `k : ℕ`. -/
theorem coupledAction_eq_init_of_isWeaklyRobustPolarizedCluster (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (p₀ : ℝ) {A : Finset V}
    (hdeg : ∀ i ∈ A, 0 < G.inDegree i) (hθ : ∀ i ∈ A, θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hA : IsWeaklyRobustPolarizedCluster G β (coupledAction G β γ emin emax pbar θ₀ p₀ 0) A)
    (hqpA : ∀ k : ℕ, ∀ i ∈ A, coupledEnvAction G β γ emin emax pbar θ₀ p₀ k =
      coupledAction G β γ emin emax pbar θ₀ p₀ 0 i) :
    ∀ i ∈ A, ∀ k : ℕ, coupledAction G β γ emin emax pbar θ₀ p₀ k i =
      coupledAction G β γ emin emax pbar θ₀ p₀ 0 i := by
  rw [coupledAction_eq_decoupledAction] at hA hqpA
  intro i hi k
  rw [coupledAction_eq_decoupledAction, coupledAction_eq_decoupledAction]
  exact decoupledAction_eq_init_of_isWeaklyRobustPolarizedCluster G hβ0 hβ1 hdeg hθ hA hqpA i hi k

/-- Specialization of `Dynamics.coupledAction_eq_init_of_isWeaklyRobustPolarizedCluster` under
off-border initial conditions `IsOffBorderInitial pbar θ₀ p₀`. -/
theorem coupledAction_eq_init_of_isWeaklyRobustPolarizedCluster_of_isOffBorderInitial
    (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ}
    {p₀ : ℝ} (hinit : IsOffBorderInitial pbar θ₀ p₀) {A : Finset V}
    (hdeg : ∀ i ∈ A, 0 < G.inDegree i)
    (hA : IsWeaklyRobustPolarizedCluster G β (coupledAction G β γ emin emax pbar θ₀ p₀ 0) A)
    (hqpA : ∀ k : ℕ, ∀ i ∈ A, coupledEnvAction G β γ emin emax pbar θ₀ p₀ k =
      coupledAction G β γ emin emax pbar θ₀ p₀ 0 i) :
    ∀ i ∈ A, ∀ k : ℕ, coupledAction G β γ emin emax pbar θ₀ p₀ k i =
      coupledAction G β γ emin emax pbar θ₀ p₀ 0 i :=
  coupledAction_eq_init_of_isWeaklyRobustPolarizedCluster G hβ0 hβ1 γ emin emax pbar p₀ hdeg
    (fun i _ ↦ hinit.mem_Icc i) hA hqpA

/-- A subset of agents `A` forms a strongly robust polarized cluster for initial action profile
`q₀` if all members of `A` share the same initial action and each `i ∈ A` has at least
`|N_i \ A| + (β / (1 - β)) * n_i` in-neighbors inside `A`. -/
def IsStronglyRobustPolarizedCluster (G : Digraph V) (β : ℝ) (q₀ : V → ℝ) (A : Finset V) :
    Prop := by
  classical
  exact (∀ i ∈ A, ∀ j ∈ A, q₀ i = q₀ j) ∧
    ∀ i ∈ A, ((#(inNeighborFinset G i \ A) : ℝ) + β / (1 - β) * (G.inDegree i : ℝ) ≤
      (#(inNeighborFinset G i ∩ A) : ℝ))

/-- Definitional `Set.ncard` characterization of `Dynamics.IsStronglyRobustPolarizedCluster`. -/
lemma isStronglyRobustPolarizedCluster_def (G : Digraph V) (β : ℝ) (q₀ : V → ℝ) (A : Finset V) :
    IsStronglyRobustPolarizedCluster G β q₀ A =
      ((∀ i ∈ A, ∀ j ∈ A, q₀ i = q₀ j) ∧
        ∀ i ∈ A, (((G.inNeighborSet i \ (A : Set V)).ncard : ℝ) +
          β / (1 - β) * (G.inDegree i : ℝ) ≤
            ((G.inNeighborSet i ∩ (A : Set V)).ncard : ℝ))) := by
  classical
  apply propext
  unfold IsStronglyRobustPolarizedCluster
  simp_rw [card_sdiff_eq_ncard, card_inter_eq_ncard]

@[simp, grind =]
theorem isStronglyRobustPolarizedCluster_iff {G : Digraph V} {β : ℝ} {q₀ : V → ℝ} {A : Finset V} :
    IsStronglyRobustPolarizedCluster G β q₀ A ↔
      (∀ i ∈ A, ∀ j ∈ A, q₀ i = q₀ j) ∧
        ∀ i ∈ A, (((G.inNeighborSet i \ (A : Set V)).ncard : ℝ) +
          β / (1 - β) * (G.inDegree i : ℝ) ≤
            ((G.inNeighborSet i ∩ (A : Set V)).ncard : ℝ)) := by
  rw [isStronglyRobustPolarizedCluster_def]

/-- Finset cardinality characterization of `Dynamics.IsStronglyRobustPolarizedCluster` under
`[DecidableEq V]`. -/
theorem isStronglyRobustPolarizedCluster_iff_card [DecidableEq V] {G : Digraph V} {β : ℝ}
    {q₀ : V → ℝ} {A : Finset V} :
    IsStronglyRobustPolarizedCluster G β q₀ A ↔
      (∀ i ∈ A, ∀ j ∈ A, q₀ i = q₀ j) ∧
        ∀ i ∈ A, ((#(inNeighborFinset G i \ A) : ℝ) + β / (1 - β) * (G.inDegree i : ℝ) ≤
          (#(inNeighborFinset G i ∩ A) : ℝ)) := by
  rw [isStronglyRobustPolarizedCluster_iff]
  simp_rw [card_sdiff_eq_ncard, card_inter_eq_ncard]

/-- Every strongly robust polarized cluster is weakly robust whenever `0 ≤ β < 1`. -/
theorem IsStronglyRobustPolarizedCluster.isWeaklyRobustPolarizedCluster {G : Digraph V} {β : ℝ}
    {q₀ : V → ℝ} {A : Finset V} (h : IsStronglyRobustPolarizedCluster G β q₀ A)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsWeaklyRobustPolarizedCluster G β q₀ A := by
  rw [isStronglyRobustPolarizedCluster_iff] at h
  rw [isWeaklyRobustPolarizedCluster_iff]
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hterm : 0 ≤ β / (1 - β) * (G.inDegree i : ℝ) :=
    mul_nonneg (div_nonneg hβ0 (sub_pos.mpr hβ1).le) (Nat.cast_nonneg _)
  linarith [h.2 i hi]

/-- Along the decoupled trajectory with `0 ≤ β < 1` and any binary external observation sequence
`qp`, every agent in a strongly robust polarized cluster `A` retains its initial action for all
`k : ℕ`. -/
theorem decoupledAction_eq_init_of_isStronglyRobustPolarizedCluster (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {qp : ℕ → ℝ} (hqp : ∀ k, IsBinaryAction (qp k)) {θ₀ : V → ℝ}
    {A : Finset V} (hdeg : ∀ i ∈ A, 0 < G.inDegree i) (hθ : ∀ i ∈ A, θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hA : IsStronglyRobustPolarizedCluster G β (decoupledAction G β qp θ₀ 0) A) :
    ∀ i ∈ A, ∀ k : ℕ, decoupledAction G β qp θ₀ k i = decoupledAction G β qp θ₀ 0 i := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · intro i hi; exact False.elim (Finset.notMem_empty i hi)
  · obtain ⟨hpol, hcard⟩ := isStronglyRobustPolarizedCluster_iff_card.mp hA
    set q_init := decoupledAction G β qp θ₀ 0 i₀
    have hall : ∀ k : ℕ, ∀ i ∈ A, decoupledAction G β qp θ₀ k i = q_init := by
      intro k
      induction k with
      | zero => intro i hi; exact hpol i hi i₀ hi₀
      | succ k ih =>
        intro i hi
        have hn_pos : (0 : ℝ) < (G.inDegree i : ℝ) := Nat.cast_pos.mpr (hdeg i hi)
        have h1β : 0 < 1 - β := sub_pos.mpr hβ1
        have hcard_i := hcard i hi
        have hqp_Icc := (hqp k).mem_Icc
        rcases isBinaryAction_decoupledAction G β qp θ₀ 0 i₀ with h1 | hneg1
        · have hAq : ∀ j ∈ A, decoupledAction G β qp θ₀ k j = 1 :=
            fun j hj ↦ (ih j hj).trans h1
          obtain ⟨hinter, hsdiff⟩ := card_inter_and_sdiff_of_eq_one G hAq i
          have hdiff : β / (1 - β) * (G.inDegree i : ℝ) ≤
              (posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) := by linarith
          have hf : 0 ≤ effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i := by
            have hmul : 0 ≤ ((1 - β) / (G.inDegree i : ℝ)) *
                (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                  (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) -
                    β / (1 - β) * (G.inDegree i : ℝ)) :=
              mul_nonneg (div_nonneg h1β.le hn_pos.le) (by linarith)
            have heq : ((1 - β) / (G.inDegree i : ℝ)) *
                (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                  (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) -
                    β / (1 - β) * (G.inDegree i : ℝ)) =
                  (1 - β) * (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                    (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) /
                      (G.inDegree i : ℝ)) - β := by
              field_simp [h1β.ne', hn_pos.ne']
            have hβqp : -β ≤ β * qp k := by nlinarith [hqp_Icc.1]
            rw [effectiveField_def]
            linarith
          exact (decoupledAction_succ_eq_one_of_effectiveField_nonneg G hβ0 hβ1.le hqp
            (hdeg i hi) (hθ i hi) hf (hAq i hi)).trans h1.symm
        · have hAq : ∀ j ∈ A, decoupledAction G β qp θ₀ k j = -1 :=
            fun j hj ↦ (ih j hj).trans hneg1
          obtain ⟨hinter, hsdiff⟩ := card_inter_and_sdiff_of_eq_neg_one G hAq i
          have hdiff :
              (posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) ≤
                  -(β / (1 - β) * (G.inDegree i : ℝ)) := by linarith
          have hf : effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i ≤ 0 := by
            have hmul : ((1 - β) / (G.inDegree i : ℝ)) *
                (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                  (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) +
                    β / (1 - β) * (G.inDegree i : ℝ)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (div_nonneg h1β.le hn_pos.le) (by linarith)
            have heq : ((1 - β) / (G.inDegree i : ℝ)) *
                (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                  (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) +
                    β / (1 - β) * (G.inDegree i : ℝ)) =
                  (1 - β) * (((posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ) -
                    (negNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) /
                      (G.inDegree i : ℝ)) + β := by
              field_simp [h1β.ne', hn_pos.ne']
            have hβqp : β * qp k ≤ β := by nlinarith [hqp_Icc.2]
            rw [effectiveField_def]
            linarith
          exact (decoupledAction_succ_eq_neg_one_of_effectiveField_nonpos G hβ0 hβ1.le hqp
            (hdeg i hi) (hθ i hi) hf (hAq i hi)).trans hneg1.symm
    intro i hi k
    exact (hall k i hi).trans (hpol i hi i₀ hi₀).symm

/-- Along the coupled trajectory with `0 ≤ β < 1`, every agent in a strongly robust polarized
cluster `A` retains its initial action for all `k : ℕ`, regardless of how the pollution observation
signal evolves. -/
theorem coupledAction_eq_init_of_isStronglyRobustPolarizedCluster (G : Digraph V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (p₀ : ℝ) {A : Finset V}
    (hdeg : ∀ i ∈ A, 0 < G.inDegree i) (hθ : ∀ i ∈ A, θ₀ i ∈ Set.Icc (-1 : ℝ) 1)
    (hA : IsStronglyRobustPolarizedCluster G β (coupledAction G β γ emin emax pbar θ₀ p₀ 0) A) :
    ∀ i ∈ A, ∀ k : ℕ, coupledAction G β γ emin emax pbar θ₀ p₀ k i =
      coupledAction G β γ emin emax pbar θ₀ p₀ 0 i := by
  rw [coupledAction_eq_decoupledAction] at hA
  intro i hi k
  rw [coupledAction_eq_decoupledAction, coupledAction_eq_decoupledAction]
  exact decoupledAction_eq_init_of_isStronglyRobustPolarizedCluster G hβ0 hβ1
    (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀) hdeg hθ hA i hi k

/-- Specialization of `Dynamics.coupledAction_eq_init_of_isStronglyRobustPolarizedCluster` under
off-border initial conditions `IsOffBorderInitial pbar θ₀ p₀`. -/
theorem coupledAction_eq_init_of_isStronglyRobustPolarizedCluster_of_isOffBorderInitial
    (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ}
    {p₀ : ℝ} (hinit : IsOffBorderInitial pbar θ₀ p₀) {A : Finset V}
    (hdeg : ∀ i ∈ A, 0 < G.inDegree i)
    (hA : IsStronglyRobustPolarizedCluster G β (coupledAction G β γ emin emax pbar θ₀ p₀ 0) A) :
    ∀ i ∈ A, ∀ k : ℕ, coupledAction G β γ emin emax pbar θ₀ p₀ k i =
      coupledAction G β γ emin emax pbar θ₀ p₀ 0 i :=
  coupledAction_eq_init_of_isStronglyRobustPolarizedCluster G hβ0 hβ1 γ emin emax pbar p₀ hdeg
    (fun i _ ↦ hinit.mem_Icc i) hA

/-- For `1 / 2 < β < 1`, no subset `A` containing an agent of positive in-degree can be a strongly
robust polarized cluster. -/
theorem not_isStronglyRobustPolarizedCluster_of_exists_inDegree_pos {G : Digraph V} {β : ℝ}
    (hβ_lo : 1 / 2 < β) (hβ_hi : β < 1) (q₀ : V → ℝ) {A : Finset V}
    (hdeg : ∃ i ∈ A, 0 < G.inDegree i) :
    ¬ IsStronglyRobustPolarizedCluster G β q₀ A := by
  classical
  intro hA
  obtain ⟨i, hi, hpos⟩ := hdeg
  obtain ⟨_, hcard⟩ := isStronglyRobustPolarizedCluster_iff_card.mp hA
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_hi
  have hratio : 1 < β / (1 - β) := (one_lt_div h1β).mpr (by linarith)
  have hn_pos : (0 : ℝ) < (G.inDegree i : ℝ) := Nat.cast_pos.mpr hpos
  have hgt : (G.inDegree i : ℝ) < β / (1 - β) * (G.inDegree i : ℝ) :=
    lt_mul_of_one_lt_left hn_pos hratio
  have hinter_le : (#(inNeighborFinset G i ∩ A) : ℝ) ≤ (G.inDegree i : ℝ) := by
    have hle_nat : #(inNeighborFinset G i ∩ A) ≤ G.inDegree i := by
      rw [← card_inNeighborFinset]
      exact Finset.card_le_card Finset.inter_subset_left
    exact_mod_cast hle_nat
  have hsdiff_nn : (0 : ℝ) ≤ (#(inNeighborFinset G i \ A) : ℝ) := Nat.cast_nonneg _
  linarith [hcard i hi]

/-- For `1 / 2 < β < 1`, no nonempty subset `A` whose members have positive in-degree can be a
strongly robust polarized cluster. -/
theorem not_isStronglyRobustPolarizedCluster_of_one_half_lt {G : Digraph V} {β : ℝ}
    (hβ_lo : 1 / 2 < β) (hβ_hi : β < 1) (q₀ : V → ℝ) {A : Finset V} (hA : A.Nonempty)
    (hdeg : ∀ i ∈ A, 0 < G.inDegree i) :
    ¬ IsStronglyRobustPolarizedCluster G β q₀ A :=
  let ⟨i, hi⟩ := hA
  not_isStronglyRobustPolarizedCluster_of_exists_inDegree_pos hβ_lo hβ_hi q₀ ⟨i, hi, hdeg i hi⟩

end PolarizedClusters

section DumbbellWitness

/-- Six-vertex loopless symmetric connected barbell digraph consisting of two triangles `{0, 1, 2}`
and `{3, 4, 5}` joined by the symmetric bridge `2 ↔ 3`. -/
def dumbbellDigraph : Digraph (Fin 6) where
  Adj u v :=
    u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))

/-- Definitional unfolding of `Dynamics.dumbbellDigraph`. -/
lemma dumbbellDigraph_def :
    dumbbellDigraph =
      ⟨fun u v ↦ u ≠ v ∧
        ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))⟩ := rfl

@[simp, grind =]
theorem dumbbellDigraph_adj (u v : Fin 6) :
    dumbbellDigraph.Adj u v ↔
      u ≠ v ∧
        ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := .rfl

/-- Decidable adjacency instance on `Dynamics.dumbbellDigraph`. -/
instance instDecidableRelDumbbellDigraphAdj : DecidableRel dumbbellDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ _))

/-- `Dynamics.dumbbellDigraph` is loopless. -/
theorem isLoopless_dumbbellDigraph : dumbbellDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  decide

/-- `Dynamics.dumbbellDigraph` is symmetric. -/
theorem isSymmetric_dumbbellDigraph : dumbbellDigraph.IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  decide

/-- Every pair of vertices in `Dynamics.dumbbellDigraph` is mutually reachable by a directed walk.
-/
theorem reflTransGen_dumbbellDigraph (u v : Fin 6) :
    Relation.ReflTransGen dumbbellDigraph.Adj u v := by
  have h_to_two : ∀ x : Fin 6, Relation.ReflTransGen dumbbellDigraph.Adj x 2 := by
    intro x
    fin_cases x
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .refl
    · exact .single (by decide)
    · exact .head (b := (3 : Fin 6)) (by decide) (.single (by decide))
    · exact .head (b := (3 : Fin 6)) (by decide) (.single (by decide))
  have h_from_two : ∀ y : Fin 6, Relation.ReflTransGen dumbbellDigraph.Adj 2 y := by
    intro y
    fin_cases y
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .refl
    · exact .single (by decide)
    · exact .head (b := (3 : Fin 6)) (by decide) (.single (by decide))
    · exact .head (b := (3 : Fin 6)) (by decide) (.single (by decide))
  exact (h_to_two u).trans (h_from_two v)

/-- Every vertex of `Dynamics.dumbbellDigraph` has positive in-degree. -/
theorem inDegree_dumbbellDigraph_pos (i : Fin 6) : 0 < dumbbellDigraph.inDegree i := by
  fin_cases i <;> rw [Digraph.inDegree_eq_card_filter] <;> decide

private lemma inNeighborFinset_dumbbellDigraph_eq (i : Fin 6) :
    inNeighborFinset dumbbellDigraph i =
      Finset.univ.filter (fun j : Fin 6 ↦ dumbbellDigraph.Adj j i) := by
  ext j
  simp only [mem_inNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Non-degenerate bipolar witness on `Dynamics.dumbbellDigraph`: with `β = 1 / 5`, `γ = 1 / 2`,
`emin = 0`, `emax = 1`, `pbar = 5`, `p₀ = 4`, and initial opinions `+1 / 2` on `{0, 1, 2}` and
`-1 / 2` on `{3, 4, 5}`, the off-border condition holds, both `{0, 1, 2}` and `{3, 4, 5}` are
strongly robust polarized clusters, and along the coupled trajectory `{0, 1, 2}` permanently plays
`+1` while `{3, 4, 5}` permanently plays `-1`. -/
theorem exists_bipolar_stronglyRobustPolarizedCluster_witness :
    let θ₀ : Fin 6 → ℝ := fun i ↦ if i.1 < 3 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
    let A₁ : Finset (Fin 6) := {0, 1, 2}
    let A₂ : Finset (Fin 6) := {3, 4, 5}
    dumbbellDigraph.IsLoopless ∧
      dumbbellDigraph.IsSymmetric ∧
      (∀ u v : Fin 6, Relation.ReflTransGen dumbbellDigraph.Adj u v) ∧
      (∀ i : Fin 6, 0 < dumbbellDigraph.inDegree i) ∧
      IsOffBorderInitial 5 θ₀ 4 ∧
      IsStronglyRobustPolarizedCluster dumbbellDigraph (1 / 5)
        (coupledAction dumbbellDigraph (1 / 5) (1 / 2) 0 1 5 θ₀ 4 0) A₁ ∧
      IsStronglyRobustPolarizedCluster dumbbellDigraph (1 / 5)
        (coupledAction dumbbellDigraph (1 / 5) (1 / 2) 0 1 5 θ₀ 4 0) A₂ ∧
      (∀ k : ℕ, ∀ i ∈ A₁,
        coupledAction dumbbellDigraph (1 / 5) (1 / 2) 0 1 5 θ₀ 4 k i = 1) ∧
      (∀ k : ℕ, ∀ i ∈ A₂,
        coupledAction dumbbellDigraph (1 / 5) (1 / 2) 0 1 5 θ₀ 4 k i = -1) := by
  intro θ₀ A₁ A₂
  have hoff : IsOffBorderInitial 5 θ₀ 4 := by
    rw [isOffBorderInitial_iff]
    refine ⟨fun i ↦ ?_, by norm_num⟩
    fin_cases i <;> simp only [θ₀, Set.mem_Ioo] <;> norm_num
  have hqA₁ : ∀ i ∈ A₁,
      coupledAction dumbbellDigraph (1 / 5) (1 / 2) 0 1 5 θ₀ 4 0 i = 1 := by
    intro i hi
    rw [coupledAction_zero]
    fin_cases hi <;> exact initOpinionAction_of_pos (by norm_num [θ₀])
  have hqA₂ : ∀ i ∈ A₂,
      coupledAction dumbbellDigraph (1 / 5) (1 / 2) 0 1 5 θ₀ 4 0 i = -1 := by
    intro i hi
    rw [coupledAction_zero]
    fin_cases hi <;> exact initOpinionAction_of_neg (by norm_num [θ₀])
  have hSR₁ : IsStronglyRobustPolarizedCluster dumbbellDigraph (1 / 5)
      (coupledAction dumbbellDigraph (1 / 5) (1 / 2) 0 1 5 θ₀ 4 0) A₁ := by
    rw [isStronglyRobustPolarizedCluster_iff_card]
    refine ⟨fun i hi j hj ↦ (hqA₁ i hi).trans (hqA₁ j hj).symm, fun i hi ↦ ?_⟩
    rw [inNeighborFinset_dumbbellDigraph_eq i, Digraph.inDegree_eq_card_filter]
    fin_cases hi
    · have hc1 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 0) \ A₁) = 0 := by decide
      have hc2 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 0) ∩ A₁) = 2 := by decide
      have hc3 : #{u : Fin 6 | dumbbellDigraph.Adj u 0} = 2 := by decide
      rw [hc1, hc2, hc3]; norm_num
    · have hc1 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 1) \ A₁) = 0 := by decide
      have hc2 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 1) ∩ A₁) = 2 := by decide
      have hc3 : #{u : Fin 6 | dumbbellDigraph.Adj u 1} = 2 := by decide
      rw [hc1, hc2, hc3]; norm_num
    · have hc1 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 2) \ A₁) = 1 := by decide
      have hc2 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 2) ∩ A₁) = 2 := by decide
      have hc3 : #{u : Fin 6 | dumbbellDigraph.Adj u 2} = 3 := by decide
      rw [hc1, hc2, hc3]; norm_num
  have hSR₂ : IsStronglyRobustPolarizedCluster dumbbellDigraph (1 / 5)
      (coupledAction dumbbellDigraph (1 / 5) (1 / 2) 0 1 5 θ₀ 4 0) A₂ := by
    rw [isStronglyRobustPolarizedCluster_iff_card]
    refine ⟨fun i hi j hj ↦ (hqA₂ i hi).trans (hqA₂ j hj).symm, fun i hi ↦ ?_⟩
    rw [inNeighborFinset_dumbbellDigraph_eq i, Digraph.inDegree_eq_card_filter]
    fin_cases hi
    · have hc1 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 3) \ A₂) = 1 := by decide
      have hc2 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 3) ∩ A₂) = 2 := by decide
      have hc3 : #{u : Fin 6 | dumbbellDigraph.Adj u 3} = 3 := by decide
      rw [hc1, hc2, hc3]; norm_num
    · have hc1 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 4) \ A₂) = 0 := by decide
      have hc2 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 4) ∩ A₂) = 2 := by decide
      have hc3 : #{u : Fin 6 | dumbbellDigraph.Adj u 4} = 2 := by decide
      rw [hc1, hc2, hc3]; norm_num
    · have hc1 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 5) \ A₂) = 0 := by decide
      have hc2 : #(Finset.univ.filter (fun j ↦ dumbbellDigraph.Adj j 5) ∩ A₂) = 2 := by decide
      have hc3 : #{u : Fin 6 | dumbbellDigraph.Adj u 5} = 2 := by decide
      rw [hc1, hc2, hc3]; norm_num
  refine ⟨isLoopless_dumbbellDigraph, isSymmetric_dumbbellDigraph, reflTransGen_dumbbellDigraph,
    inDegree_dumbbellDigraph_pos, hoff, hSR₁, hSR₂, ?_, ?_⟩
  · intro k i hi
    rw [coupledAction_eq_init_of_isStronglyRobustPolarizedCluster_of_isOffBorderInitial
      dumbbellDigraph (by norm_num) (by norm_num) (1 / 2) 0 1 5 hoff
      (fun j _ ↦ inDegree_dumbbellDigraph_pos j) hSR₁ i hi k, hqA₁ i hi]
  · intro k i hi
    rw [coupledAction_eq_init_of_isStronglyRobustPolarizedCluster_of_isOffBorderInitial
      dumbbellDigraph (by norm_num) (by norm_num) (1 / 2) 0 1 5 hoff
      (fun j _ ↦ inDegree_dumbbellDigraph_pos j) hSR₂ i hi k, hqA₂ i hi]

end DumbbellWitness

end Dynamics

end Papers.arxiv_2403_09473
