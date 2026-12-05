module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2405_12418.BinaryTree
public import Papers.arxiv_2405_12418.MajorityPoly
public import Papers.arxiv_2405_12418.TreeProcess

/-!
# Stochastic Process Evolution, i.i.d. Propagation, and Distributional Convergence

This module connects the stochastic social learning process `IsAbsMajorityProcess` on the rooted
$m$-regular tree $\mathbb{T}_m$ (`TreeProcess`) to the binomial majority kernel $f_m(k)$ and
Bernstein update polynomial $g_m(x)$ (`MajorityPoly`, `BinaryTree`), establishing the general
distributional convergence theory and its $m = 2$ process-level consequences
(`arXiv:2405.12418v1`, under standard Lean axioms):

1. **Epoch i.i.d. propagation and polynomial recurrence (`IsAbsMajorityProcess.iIndepFun_state`,
   `IsAbsMajorityProcess.prob_state_eq_B`, `IsAbsMajorityProcess.prob_state_eq_R`,
   `IsAbsMajorityProcess.processJointLaw_eq_iidTreeLaw`,
   `IsAbsMajorityProcess.prob_card_children_eq_B`,
   `IsAbsMajorityProcess.prob_next_B_and_card_children_eq_B`,
   `IsAbsMajorityProcess.cond_next_B_given_card_children_eq_B`,
   `IsAbsMajorityProcess.processProbB_succ`, `IsAbsMajorityProcess.processProbB_eq_iterate`)**:
   simultaneous induction over $t \in \mathbb{N}$ proving that $\{C_t(v) : v \in V(\mathbb{T}_m)\}$
   remains mutually independent with uniform state-$B$ probability $\pi_t$, joint configuration law
   $\nu_t = \mathrm{iidTreeLaw}\,m\,\pi_t$, binomial child-count law, conditional majority kernel
   $f_m(k)$, and deterministic recurrence $\pi_{t+1} = g_m(\pi_t)$.
2. **Unconditional epoch independence of experiments and tie-breakers
   (`IsAbsMajorityProcess.prob_X_eq_one`, `IsAbsMajorityProcess.prob_X_eq_zero`,
   `IsAbsMajorityProcess.iIndepFun_X_Y`, `IsAbsMajorityProcess.iIndepFun_X`)**: at every epoch
   $t \in \mathbb{N}$, the combined family $\{X_t(v)\} \cup \{Y_t(v)\}$ across all tree vertices is
   mutually independent with $X_t(v) \sim \mathrm{Bernoulli}(\pi_t p_B + (1 - \pi_t) p_R)$.
3. **General distributional convergence and fixed-point characterization
   (`IsAbsMajorityProcess.tendsto_processJointLaw_iff`,
   `IsAbsMajorityProcess.exists_tendsto_processJointLaw_iff`,
   `IsAbsMajorityProcess.tendsto_processJointLaw_of_tendsto_processProbB`,
   `IsAbsMajorityProcess.tendsto_processProbB_of_tendsto_processJointLaw`,
   `IsAbsMajorityProcess.isFixedPt_majorityPoly_of_tendsto`,
   `IsAbsMajorityProcess.main_general`)**: weak convergence of $\nu_t$ is equivalent to
   convergence of $\pi_t$, identifies the limit law as $\mathrm{iidTreeLaw}\,m\,\pi$, and forces
   $\pi \in [0, 1]$ to be a fixed point of $g_m$.
4. **Global attractiveness of a unique fixed point and $m = 2$ process convergence
   (`IsAbsMajorityProcess.tendsto_of_unique_fixedPt`,
   `IsAbsMajorityProcess.tendsto_two_of_ne_one_one`,
   `IsAbsMajorityProcess.existsUnique_fixedPt_tendsto_two`,
   `IsAbsMajorityProcess.processProbB_two_one_one`,
   `IsAbsMajorityProcess.processJointLaw_two_one_one`,
   `IsAbsMajorityProcess.tendsto_processJointLaw_two_one_one`)**: whenever $g_m$ has a unique fixed
   point $\pi \in [0, 1]$, $\nu_t \to \mathrm{iidTreeLaw}\,m\,\pi$ from every initial parameter
   $\pi_0 \in [0, 1]$; on the binary tree $m = 2$, this yields global distributional convergence
   for all $(p_B, p_R) \neq (1, 1)$ and stationarity $\nu_t = \nu_0$ at $(p_B, p_R) = (1, 1)$.

## Main declarations

- Epoch i.i.d. propagation & recurrence:
  `IsAbsMajorityProcess.iIndepFun_state`, `IsAbsMajorityProcess.prob_state_eq_B`,
  `IsAbsMajorityProcess.prob_state_eq_R`, `IsAbsMajorityProcess.processJointLaw_eq_iidTreeLaw`,
  `IsAbsMajorityProcess.processJointLaw_real_cylinder_eq_pow`,
  `IsAbsMajorityProcess.prob_card_children_eq_B`,
  `IsAbsMajorityProcess.prob_next_B_and_card_children_eq_B`,
  `IsAbsMajorityProcess.cond_next_B_given_card_children_eq_B`,
  `IsAbsMajorityProcess.processProbB_succ`, `IsAbsMajorityProcess.processProbB_eq_iterate`.
- Unconditional epoch independence of $(X_t, Y_t)$:
  `IsAbsMajorityProcess.prob_X_eq_one`, `IsAbsMajorityProcess.prob_X_eq_zero`,
  `IsAbsMajorityProcess.iIndepFun_X_Y`, `IsAbsMajorityProcess.iIndepFun_X`.
- Distributional convergence & fixed-point theorems:
  `IsAbsMajorityProcess.tendsto_processJointLaw_iff`,
  `IsAbsMajorityProcess.exists_tendsto_processJointLaw_iff`,
  `IsAbsMajorityProcess.tendsto_processJointLaw_of_tendsto_processProbB`,
  `IsAbsMajorityProcess.tendsto_processProbB_of_tendsto_processJointLaw`,
  `IsAbsMajorityProcess.isFixedPt_majorityPoly_of_tendsto`,
  `IsAbsMajorityProcess.main_general`, `IsAbsMajorityProcess.tendsto_of_unique_fixedPt`.
- Binary tree ($m = 2$) process convergence:
  `IsAbsMajorityProcess.tendsto_two_of_ne_one_one`,
  `IsAbsMajorityProcess.existsUnique_fixedPt_tendsto_two`,
  `IsAbsMajorityProcess.processProbB_two_one_one`,
  `IsAbsMajorityProcess.processJointLaw_two_one_one`,
  `IsAbsMajorityProcess.processJointLaw_two_one_one_eq_iidTreeLaw`,
  `IsAbsMajorityProcess.tendsto_processJointLaw_two_one_one`.

## Source correspondence

Corresponds to `Fourth_draft.tex` (`arXiv:2405.12418v1`):
- `\label{subsec:abs_maj}` (Section 1.2, line 97): `IsAbsMajorityProcess.prob_X_eq_one`,
  `IsAbsMajorityProcess.prob_X_eq_zero`, `IsAbsMajorityProcess.iIndepFun_X_Y`,
  `IsAbsMajorityProcess.iIndepFun_X`.
- `\label{thm:main_general}` (Section 1.3, lines 119–142) and `\label{sec:analysis_general}`
  (Section 2, lines 240–299): `IsAbsMajorityProcess.main_general`.
- `\label{gen:1}`, `\label{subsec:part_1_general}` (lines 122–126, 241–246):
  `IsAbsMajorityProcess.iIndepFun_state`, `IsAbsMajorityProcess.prob_state_eq_B`,
  `IsAbsMajorityProcess.prob_state_eq_R`, `IsAbsMajorityProcess.processJointLaw_eq_iidTreeLaw`.
- `\label{gen:2}`, `\label{lem:1_eq_1}`
  (lines 127–131, 247–262): `IsAbsMajorityProcess.processJointLaw_real_cylinder_eq_pow`,
  `IsAbsMajorityProcess.tendsto_processJointLaw_iff`,
  `IsAbsMajorityProcess.exists_tendsto_processJointLaw_iff`,
  `IsAbsMajorityProcess.tendsto_processJointLaw_of_tendsto_processProbB`,
  `IsAbsMajorityProcess.tendsto_processProbB_of_tendsto_processJointLaw`.
- `\label{gen:3}`, `\label{fixed_point}`
  (lines 132–141, 272–299): `IsAbsMajorityProcess.prob_card_children_eq_B`,
  `IsAbsMajorityProcess.prob_next_B_and_card_children_eq_B`,
  `IsAbsMajorityProcess.cond_next_B_given_card_children_eq_B`,
  `IsAbsMajorityProcess.processProbB_succ`, `IsAbsMajorityProcess.processProbB_eq_iterate`,
  `IsAbsMajorityProcess.isFixedPt_majorityPoly_of_tendsto`.
- `\label{rem:unique_fixed_point_attractive}` (Section 1.3, lines 150–155):
  `IsAbsMajorityProcess.tendsto_of_unique_fixedPt`.
- `\label{thm:main_m=2}` process-level corollaries (Section 1.3, lines 161–162):
  `IsAbsMajorityProcess.tendsto_two_of_ne_one_one`,
  `IsAbsMajorityProcess.existsUnique_fixedPt_tendsto_two`,
  `IsAbsMajorityProcess.processProbB_two_one_one`,
  `IsAbsMajorityProcess.processJointLaw_two_one_one`,
  `IsAbsMajorityProcess.processJointLaw_two_one_one_eq_iidTreeLaw`,
  `IsAbsMajorityProcess.tendsto_processJointLaw_two_one_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_12418

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

/-! ### 1. Finite-state product-weight independence and combinatorial helpers -/

section Helpers

private lemma toNat_decide_eq_one {n : ℕ} (hn : n = 0 ∨ n = 1) :
    (decide (n = 1)).toNat = n := by
  rcases hn with rfl | rfl <;> rfl

private lemma decide_eq_one_eq_iff {n : ℕ} (hn : n = 0 ∨ n = 1) (b : Bool) :
    (decide (n = 1) = b) ↔ n = b.toNat := by
  rcases hn with rfl | rfl <;> cases b <;> simp

/-- If a family `Z : ι → Ω → α` of measurable random variables into a finite measurable singleton
space has factorized finite-dimensional joint probabilities `∏ j : S, w j (b j)` on every finite
index subset `S`, then each `Z i` has singleton weights `w i` and `Z` is mutually independent. -/
private lemma iIndepFun_of_forall_finset_measureReal_eq_prod {Ω ι α : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Z : ι → Ω → α} (hZ : ∀ i, Measurable (Z i)) (w : ι → α → ℝ)
    (hw : ∀ (S : Finset ι) (b : S → α),
      P.real {ω | ∀ j : S, Z j.1 ω = b j} = ∏ j : S, w j.1 (b j)) :
    (∀ (i : ι) (a : α), P.real {ω | Z i ω = a} = w i a) ∧ iIndepFun Z P := by
  let _ : Fintype α := Fintype.ofFinite α
  have hsingle : ∀ (i : ι) (a : α), P.real {ω | Z i ω = a} = w i a := by
    intro i a
    classical
    have h1 := hw {i} (fun _ ↦ a)
    have hset : {ω | ∀ j : ({i} : Finset ι), Z j.1 ω = a} = {ω | Z i ω = a} := by
      ext ω
      simp
    rw [hset] at h1
    exact h1.trans
      ((({i} : Finset ι).prod_coe_sort (fun k ↦ w k a)).symm.trans (Finset.prod_singleton _ _))
  refine ⟨hsingle, iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ ?_⟩
  classical
  let t : S → Finset α := fun j ↦ (sets j.1).toFinset
  let ZS : Ω → S → α := fun ω j ↦ Z j.1 ω
  have hZS : Measurable ZS := Measurable.of_eval fun j ↦ hZ j.1
  have hinter : (⋂ i ∈ S, Z i ⁻¹' sets i) = ZS ⁻¹' (Fintype.piFinset t : Set (S → α)) := by
    ext ω
    simp [ZS, t]
  have hreal : P.real (⋂ i ∈ S, Z i ⁻¹' sets i) = ∏ i ∈ S, P.real (Z i ⁻¹' sets i) := by
    rw [hinter, ← sum_measureReal_preimage_singleton (Fintype.piFinset t)
      (fun b _ ↦ hZS (measurableSet_singleton b))]
    have hterm : ∀ b ∈ Fintype.piFinset t,
        P.real (ZS ⁻¹' {b}) = ∏ j : S, w j.1 (b j) := by
      intro b _
      have hb : ZS ⁻¹' {b} = {ω | ∀ j : S, Z j.1 ω = b j} := by
        ext ω
        simp [ZS, funext_iff]
      rw [hb, hw S b]
    rw [Finset.sum_congr rfl hterm, ← Finset.prod_univ_sum, ← S.prod_coe_sort]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hw_eq : (∑ a ∈ t j, w j.1 a) = ∑ a ∈ t j, P.real (Z j.1 ⁻¹' {a}) :=
      Finset.sum_congr rfl fun a _ ↦ (hsingle j.1 a).symm
    rw [hw_eq, sum_measureReal_preimage_singleton (t j)
      (fun a _ ↦ hZ j.1 (measurableSet_singleton a))]
    simp [t]
  rw [← ofReal_measureReal (μ := P), hreal,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_measureReal]

/-- Canonical bijection between parent-child index pairs `S × Fin m` and the disjoint union
`S.biUnion treeChildren` of child sets across `S`. -/
private noncomputable def childEquiv {m : ℕ} (S : Finset (List (Fin m))) :
    S × Fin m ≃ ↥(S.biUnion treeChildren) :=
  Equiv.ofBijective
    (fun vi ↦ ⟨treeChild vi.1.1 vi.2,
      Finset.mem_biUnion.mpr ⟨vi.1.1, vi.1.2, treeChild_mem_treeChildren vi.1.1 vi.2⟩⟩)
    ⟨by
      rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨v, hv⟩, j⟩ h
      obtain ⟨rfl, rfl⟩ := treeChild_eq_treeChild_iff.mp (Subtype.ext_iff.mp h)
      rfl,
     by
      rintro ⟨w, hw⟩
      obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hwv
      exact ⟨(⟨v, hv⟩, i), rfl⟩⟩

@[simp]
private lemma coe_childEquiv_apply {m : ℕ} (S : Finset (List (Fin m))) (vi : S × Fin m) :
    ((childEquiv S vi : ↥(S.biUnion treeChildren)) : List (Fin m)) = treeChild vi.1.1 vi.2 :=
  rfl

private def finLtEquiv {m k : ℕ} (hk : k ≤ m) : Fin k ≃ {i : Fin m // i.val < k} where
  toFun j := ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, j.isLt⟩
  invFun i := ⟨i.1.val, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Summing `majorityTieWeight` weighted by the inhomogeneous product Bernoulli law over
`x : Fin m → Bool` for any child configuration `c : Fin m → TechState` with `k` states equal to `B`
yields `majorityKernel m pB pR k`. -/
private lemma sum_hypercube_eq_majorityKernel {m k : ℕ} (pB pR : unitInterval)
    (c : Fin m → TechState) (hc : (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card = k) :
    (∑ x : Fin m → Bool,
      majorityTieWeight
        (techStateSuccessCount c (fun i ↦ (x i).toNat) .B)
        (techStateSuccessCount c (fun i ↦ (x i).toNat) .R) *
      ∏ i : Fin m,
        (if x i then (if c i = .B then (pB : ℝ) else (pR : ℝ))
          else 1 - (if c i = .B then (pB : ℝ) else (pR : ℝ)))) =
      majorityKernel m pB pR k := by
  have hk : k ≤ m := by
    calc
      k = (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card := hc.symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have hcard_lt : Fintype.card {i : Fin m // i.val < k} = k := by
    rw [← Fintype.card_congr (finLtEquiv hk), Fintype.card_fin]
  have hcard_B : Fintype.card {i : Fin m // c i = .B} = k := by
    rw [Fintype.card_subtype, hc]
  let eB : {i : Fin m // i.val < k} ≃ {i : Fin m // c i = .B} :=
    Fintype.equivOfCardEq (hcard_lt.trans hcard_B.symm)
  let eR : {i : Fin m // ¬ i.val < k} ≃ {i : Fin m // ¬ c i = .B} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_lt, hcard_B])
  let perm : Fin m ≃ Fin m :=
    (Equiv.sumCompl (fun i : Fin m ↦ i.val < k)).symm.trans
      ((Equiv.sumCongr eB eR).trans (Equiv.sumCompl (fun i : Fin m ↦ c i = .B)))
  have hpermB : ∀ i : Fin m, c (perm i) = .B ↔ i.val < k := by
    intro i
    by_cases hi : i.val < k
    · have happ : perm i = (eB ⟨i, hi⟩).1 := by simp [perm, Equiv.sumCompl, hi]
      rw [happ]
      exact ⟨fun _ ↦ hi, fun _ ↦ (eB ⟨i, hi⟩).2⟩
    · have happ : perm i = (eR ⟨i, hi⟩).1 := by simp [perm, Equiv.sumCompl, hi]
      rw [happ]
      exact ⟨fun h ↦ absurd h (eR ⟨i, hi⟩).2, fun h ↦ absurd h hi⟩
  have hpermR : ∀ i : Fin m, c (perm i) = .R ↔ k ≤ i.val := by
    intro i
    rw [← TechState.ne_B_iff, ne_eq, hpermB i, not_lt]
  let eX : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.arrowCongr perm (Equiv.refl Bool)
  have heX_apply : ∀ (y : Fin m → Bool) (i : Fin m), eX y (perm i) = y i := fun y i ↦ by
    simp [eX, Equiv.arrowCongr]
  rw [majorityKernel_eq_hypercube_sum pB pR hk, ← eX.sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcntB : techStateSuccessCount c (fun j ↦ (eX y j).toNat) .B =
      ∑ i : Fin m, if i.val < k ∧ y i then 1 else 0 := by
    rw [techStateSuccessCount_def, ← perm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hpermB i, heX_apply]
    cases y i <;> by_cases hi : i.val < k <;> simp [hi]
  have hcntR : techStateSuccessCount c (fun j ↦ (eX y j).toNat) .R =
      ∑ i : Fin m, if k ≤ i.val ∧ y i then 1 else 0 := by
    rw [techStateSuccessCount_def, ← perm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hpermR i, heX_apply]
    cases y i <;> by_cases hi : k ≤ i.val <;> simp [hi]
  have hprod :
      (∏ j : Fin m,
        (if eX y j then (if c j = .B then (pB : ℝ) else (pR : ℝ))
          else 1 - (if c j = .B then (pB : ℝ) else (pR : ℝ)))) =
      ∏ i : Fin m,
        (if y i then (if i.val < k then (pB : ℝ) else (pR : ℝ))
          else 1 - (if i.val < k then (pB : ℝ) else (pR : ℝ))) := by
    rw [← perm.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [hpermB i, heX_apply]
  rw [hcntB, hcntR, hprod]

private lemma card_filter_count_B_eq (m k : ℕ) :
    (Finset.univ.filter (fun c : Fin m → TechState ↦
      (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card = k)).card = m.choose k := by
  have hbij :
      (Finset.univ.filter (fun c : Fin m → TechState ↦
        (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card = k)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
    refine Finset.card_bij (fun c _ ↦ Finset.univ.filter (fun i : Fin m ↦ c i = .B)) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc.2⟩
    · intro c₁ _ c₂ _ hEq
      funext i
      have hmem := Finset.ext_iff.mp hEq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h₁ : c₁ i <;> cases h₂ : c₂ i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ if i ∈ s then .B else .R, ?_, by ext i; by_cases hi : i ∈ s <;> simp [hi]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hs' :
          (Finset.univ.filter fun i : Fin m ↦ (if i ∈ s then TechState.B else .R) = .B) = s := by
        ext i; by_cases hi : i ∈ s <;> simp [hi]
      rw [hs', hs.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Helpers

/-! ### 2. Epoch block distribution, i.i.d. propagation, and recurrence $\pi_{t+1} = g_m(\pi_t)$ -/

section EpochLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ} {pB pR π₀ : unitInterval}
  {C : ℕ → List (Fin m) → Ω → TechState} {X Y : ℕ → List (Fin m) → Ω → ℕ}

private abbrev EpochBlock (m : ℕ) : Type :=
  (Fin m → TechState) × (Fin m → Bool) × Bool

private def epochBlockTuple (C : ℕ → List (Fin m) → Ω → TechState)
    (X Y : ℕ → List (Fin m) → Ω → ℕ) (t : ℕ) (v : List (Fin m)) (ω : Ω) : EpochBlock m :=
  (fun i ↦ C t (treeChild v i) ω,
    fun i ↦ decide (X t (treeChild v i) ω = 1),
    decide (Y t v ω = 1))

private def stepEpochBlock (q : EpochBlock m) : TechState :=
  absMajorityStep q.1 (fun i ↦ (q.2.1 i).toNat) q.2.2.toNat

private noncomputable def epochBlockWeight (qParam pB pR : unitInterval)
    (q : EpochBlock m) : ℝ :=
  (∏ i : Fin m,
    (if q.1 i = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) *
      (if q.2.1 i then (if q.1 i = .B then (pB : ℝ) else (pR : ℝ))
        else 1 - (if q.1 i = .B then (pB : ℝ) else (pR : ℝ)))) *
    (1 / 2 : ℝ)

private lemma measurable_epochBlockTuple
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) :
    Measurable (epochBlockTuple C X Y t v) := by
  refine (Measurable.of_eval fun i ↦ hproc.measurable_C t (treeChild v i)).prodMk ?_
  refine (Measurable.of_eval fun i ↦ ?_).prodMk ?_
  · exact (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp
      (hproc.measurable_X t (treeChild v i))
  · exact (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp
      (hproc.measurable_Y t v)

private lemma stepEpochBlock_epochBlockTuple
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) (ω : Ω) :
    stepEpochBlock (epochBlockTuple C X Y t v ω) = C (t + 1) v ω := by
  rw [hproc.update_step t v ω]
  dsimp only [stepEpochBlock, epochBlockTuple]
  have hx : (fun i : Fin m ↦ (decide (X t (treeChild v i) ω = 1)).toNat) =
      fun i ↦ X t (treeChild v i) ω :=
    funext fun i ↦ toNat_decide_eq_one (hproc.X_mem_zero_one t (treeChild v i) ω)
  have hy : (decide (Y t v ω = 1)).toNat = Y t v ω :=
    toNat_decide_eq_one (hproc.Y_mem_zero_one t v ω)
  rw [hx, hy]

private lemma prob_Y_eq_toNat (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y)
    (t : ℕ) (u : List (Fin m)) (b : Bool) :
    P.real {ω | Y t u ω = b.toNat} = 1 / 2 := by
  cases b
  · have hcompl : ({ω : Ω | Y t u ω = 1})ᶜ = {ω : Ω | Y t u ω = 0} := by
      ext ω
      rcases hproc.Y_mem_zero_one t u ω with h | h <;> simp [h]
    have hsum := probReal_add_probReal_compl (μ := P)
      ((hproc.measurable_Y t u) (measurableSet_singleton 1))
    change P.real {ω | Y t u ω = 1} + P.real {ω | Y t u ω = 1}ᶜ = 1 at hsum
    rw [hcompl, hproc.prob_Y_one t u] at hsum
    change P.real {ω | Y t u ω = 0} = 1 / 2
    linarith
  · exact hproc.prob_Y_one t u

private lemma prob_Y_finset_eq_prod (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y)
    (t : ℕ) (S : Finset (List (Fin m))) (y : S → Bool) :
    P.real {ω | ∀ v : S, Y t v.1 ω = (y v).toNat} = ∏ _v : S, (1 / 2 : ℝ) := by
  classical
  let sets : List (Fin m) → Set ℕ :=
    fun u ↦ if hu : u ∈ S then {(y ⟨u, hu⟩).toNat} else Set.univ
  have hset : {ω | ∀ v : S, Y t v.1 ω = (y v).toNat} = ⋂ u ∈ S, Y t u ⁻¹' sets u := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Subtype.forall]
    refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
    · simp [sets, hu, h u hu]
    · simpa [sets, hu] using h u hu
  rw [hset, measureReal_def,
    (hproc.indep_Y t).measure_inter_preimage_eq_mul S (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_prod, ← S.prod_coe_sort]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← measureReal_def]
  have hv : Y t v.1 ⁻¹' sets v.1 = {ω | Y t v.1 ω = (y v).toNat} := by
    ext ω
    simp [sets, v.2]
  rw [hv, prob_Y_eq_toNat hproc t v.1 (y v)]

private lemma prob_C_finset_eq_prod_of_iIndepFun
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) {t : ℕ} {qParam : unitInterval}
    (hindC : iIndepFun (C t) P)
    (hprobC : ∀ u : List (Fin m), P.real {ω | C t u ω = .B} = (qParam : ℝ))
    (F : Finset (List (Fin m))) (c : F → TechState) :
    P.real {ω | ∀ u : F, C t u ω = c u} =
      ∏ u : F, (if c u = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) := by
  have hmap := map_eq_iidTreeMeasure_of_iIndepFun P (hproc.measurable_C t) hindC hprobC
  have hset : {ω : Ω | ∀ u : F, C t u ω = c u} =
      (fun ω u ↦ C t u ω) ⁻¹' {η : List (Fin m) → TechState | ∀ u : F, η u = c u} := rfl
  have hm_cyl : MeasurableSet {η : List (Fin m) → TechState | ∀ u : F, η u = c u} := by
    have heq : {η : List (Fin m) → TechState | ∀ u : F, η u = c u} =
        F.restrict ⁻¹' ({c} : Set (F → TechState)) := by
      ext η
      simp [Set.mem_singleton_iff, funext_iff]
    rw [heq]
    exact (Finset.measurable_restrict F) (measurableSet_singleton c)
  rw [hset, ← map_measureReal_apply (Measurable.of_eval (hproc.measurable_C t)) hm_cyl,
    hmap, iidTreeMeasure_real_cylinder]

private lemma prob_epochBlock_finset_eq_prod
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) {t : ℕ} {qParam : unitInterval}
    (hindC : iIndepFun (C t) P)
    (hprobC : ∀ u : List (Fin m), P.real {ω | C t u ω = .B} = (qParam : ℝ))
    (S : Finset (List (Fin m))) (q : S → EpochBlock m) :
    P.real {ω | ∀ v : S, epochBlockTuple C X Y t v.1 ω = q v} =
      ∏ v : S, epochBlockWeight qParam pB pR (q v) := by
  let F : Finset (List (Fin m)) := S.biUnion treeChildren
  let e : S × Fin m ≃ ↥F := childEquiv S
  let cF : F → TechState := fun u ↦ (q (e.symm u).1).1 (e.symm u).2
  let xF : F → Bool := fun u ↦ (q (e.symm u).1).2.1 (e.symm u).2
  let yS : S → Bool := fun v ↦ (q v).2.2
  have hcF : ∀ (v : S) (i : Fin m), cF (e (v, i)) = (q v).1 i := fun v i ↦ by
    simp [cF]
  have hxF : ∀ (v : S) (i : Fin m), xF (e (v, i)) = (q v).2.1 i := fun v i ↦ by
    simp [xF]
  let setCX : Set (List (Fin m) → TechState × ℕ) :=
    F.restrict ⁻¹' {fun u : F ↦ (cF u, (xF u).toNat)}
  let setY : Set (List (Fin m) → ℕ) :=
    S.restrict ⁻¹' {fun v : S ↦ (yS v).toNat}
  have hmCX : MeasurableSet setCX :=
    (Finset.measurable_restrict F) (measurableSet_singleton _)
  have hmY : MeasurableSet setY :=
    (Finset.measurable_restrict S) (measurableSet_singleton _)
  have hevent :
      {ω : Ω | ∀ v : S, epochBlockTuple C X Y t v.1 ω = q v} =
        ((fun ω u ↦ (C t u ω, X t u ω)) ⁻¹' setCX) ∩ ((fun ω v ↦ Y t v ω) ⁻¹' setY) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, setCX, setY,
      Finset.restrict_def, Set.mem_singleton_iff, funext_iff, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨⟨v, i⟩, rfl⟩ := e.surjective u
        have hv1 := congrFun (congrArg Prod.fst (h v)) i
        have hv2 := congrFun (congrArg (fun z ↦ z.2.1) (h v)) i
        rw [hcF, hxF, coe_childEquiv_apply]
        exact ⟨hv1, (decide_eq_one_eq_iff
          (hproc.X_mem_zero_one t (treeChild v.1 i) ω) ((q v).2.1 i)).mp hv2⟩
      · have hv3 := congrArg (fun z ↦ z.2.2) (h v)
        exact (decide_eq_one_eq_iff (hproc.Y_mem_zero_one t v.1 ω) (yS v)).mp hv3
    · rintro ⟨hcx, hy⟩ v
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
      · exact (hcx (e (v, i))).1.trans (hcF v i)
      · exact (decide_eq_one_eq_iff (hproc.X_mem_zero_one t (treeChild v.1 i) ω)
          ((q v).2.1 i)).mpr ((hcx (e (v, i))).2.trans (congrArg Bool.toNat (hxF v i)))
      · exact (decide_eq_one_eq_iff (hproc.Y_mem_zero_one t v.1 ω) (yS v)).mpr (hy v)
  have hpreCX :
      (fun ω u ↦ (C t u ω, X t u ω)) ⁻¹' setCX =
        {ω : Ω | (∀ u : F, C t u ω = cF u) ∧ (∀ u : F, X t u ω = (xF u).toNat)} := by
    ext ω
    simp [setCX, funext_iff, forall_and]
  have hpreY :
      (fun ω v ↦ Y t v ω) ⁻¹' setY = {ω : Ω | ∀ v : S, Y t v.1 ω = (yS v).toNat} := by
    ext ω
    simp [setY, funext_iff]
  rw [hevent, measureReal_def,
    (hproc.indep_Y_epoch t).measure_inter_preimage_eq_mul _ _ hmCX hmY,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    hpreCX, hpreY, hproc.cond_bernoulli_X t F cF xF,
    prob_C_finset_eq_prod_of_iIndepFun hproc hindC hprobC F cF,
    prob_Y_finset_eq_prod hproc t S yS, ← Finset.prod_mul_distrib]
  have hreindex :
      (∏ u : F,
        (if cF u = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) *
          (if xF u then (if cF u = .B then (pB : ℝ) else (pR : ℝ))
            else 1 - (if cF u = .B then (pB : ℝ) else (pR : ℝ)))) =
      ∏ v : S, ∏ i : Fin m,
        (if (q v).1 i = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) *
          (if (q v).2.1 i then (if (q v).1 i = .B then (pB : ℝ) else (pR : ℝ))
            else 1 - (if (q v).1 i = .B then (pB : ℝ) else (pR : ℝ))) := by
    rw [← e.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [hcF, hxF]
  rw [hreindex, ← Finset.prod_mul_distrib]
  rfl

private lemma sum_stepEpochBlock_eq_B_over_xy (qParam pB pR : unitInterval)
    (c : Fin m → TechState) :
    (∑ x : Fin m → Bool, ∑ y : Bool,
      if stepEpochBlock (c, x, y) = .B then epochBlockWeight qParam pB pR (c, x, y) else 0) =
    majorityKernel m pB pR (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card *
      ∏ i : Fin m, (if c i = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) := by
  have hy_sum : ∀ x : Fin m → Bool,
      (∑ y : Bool,
        if stepEpochBlock (c, x, y) = .B then epochBlockWeight qParam pB pR (c, x, y) else 0) =
      (∏ i : Fin m, (if c i = .B then (qParam : ℝ) else 1 - (qParam : ℝ))) *
        (majorityTieWeight
          (techStateSuccessCount c (fun i ↦ (x i).toNat) .B)
          (techStateSuccessCount c (fun i ↦ (x i).toNat) .R) *
        ∏ i : Fin m,
          (if x i then (if c i = .B then (pB : ℝ) else (pR : ℝ))
            else 1 - (if c i = .B then (pB : ℝ) else (pR : ℝ)))) := by
    intro x
    let a := techStateSuccessCount c (fun i ↦ (x i).toNat) .B
    let b := techStateSuccessCount c (fun i ↦ (x i).toNat) .R
    have htie :
        ((if b < a ∨ (a = b ∧ true.toNat = 1) then (1 / 2 : ℝ) else 0) +
          (if b < a ∨ (a = b ∧ false.toNat = 1) then (1 / 2 : ℝ) else 0)) =
        majorityTieWeight a b := by
      rcases lt_trichotomy a b with hlt | hEq | hgt
      · have hnlt : ¬ b < a := Nat.not_lt.mpr hlt.le
        simp [majorityTieWeight_of_gt hlt, hnlt, hlt.ne]
      · simp [hEq, majorityTieWeight_self]
      · have hne : a ≠ b := hgt.ne'
        simp [hgt, hne]
        norm_num
    have hstep_iff : ∀ y : Bool,
        stepEpochBlock (c, x, y) = .B ↔ b < a ∨ (a = b ∧ y.toNat = 1) :=
      fun _ ↦ absMajorityStep_eq_B_iff
    rw [Fintype.sum_bool]
    simp only [hstep_iff, epochBlockWeight, Finset.prod_mul_distrib]
    calc
      ((if b < a ∨ (a = b ∧ true.toNat = 1) then
          ((∏ i : Fin m, if c i = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) *
            ∏ i : Fin m,
              (if x i then (if c i = .B then (pB : ℝ) else (pR : ℝ))
                else 1 - (if c i = .B then (pB : ℝ) else (pR : ℝ)))) * (1 / 2 : ℝ)
        else 0) +
        (if b < a ∨ (a = b ∧ false.toNat = 1) then
          ((∏ i : Fin m, if c i = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) *
            ∏ i : Fin m,
              (if x i then (if c i = .B then (pB : ℝ) else (pR : ℝ))
                else 1 - (if c i = .B then (pB : ℝ) else (pR : ℝ)))) * (1 / 2 : ℝ)
        else 0))
        = ((∏ i : Fin m, if c i = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) *
            ∏ i : Fin m,
              (if x i then (if c i = .B then (pB : ℝ) else (pR : ℝ))
                else 1 - (if c i = .B then (pB : ℝ) else (pR : ℝ)))) *
          ((if b < a ∨ (a = b ∧ true.toNat = 1) then (1 / 2 : ℝ) else 0) +
            (if b < a ∨ (a = b ∧ false.toNat = 1) then (1 / 2 : ℝ) else 0)) := by
          split_ifs <;> ring
      _ = _ := by rw [htie]; ring
  simp_rw [hy_sum, ← Finset.mul_sum,
    sum_hypercube_eq_majorityKernel pB pR c rfl, mul_comm]

private lemma prob_card_children_and_joint_of_iIndepFun
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) {t : ℕ} {qParam : unitInterval}
    (hindC : iIndepFun (C t) P)
    (hprobC : ∀ u : List (Fin m), P.real {ω | C t u ω = .B} = (qParam : ℝ))
    (v : List (Fin m)) (k : ℕ) :
    P.real {ω | (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} =
        (m.choose k : ℝ) * (qParam : ℝ) ^ k * (1 - (qParam : ℝ)) ^ (m - k) ∧
      P.real {ω | C (t + 1) v ω = .B ∧
          (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} =
        majorityKernel m pB pR k *
          ((m.choose k : ℝ) * (qParam : ℝ) ^ k * (1 - (qParam : ℝ)) ^ (m - k)) := by
  have hsingle := (iIndepFun_of_forall_finset_measureReal_eq_prod P
    (fun u ↦ measurable_epochBlockTuple hproc t u)
    (fun _ ↦ epochBlockWeight qParam pB pR)
    (prob_epochBlock_finset_eq_prod hproc hindC hprobC)).1 v
  let Cf : Finset (Fin m → TechState) :=
    Finset.univ.filter (fun c ↦ (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card = k)
  have hprod_pow : ∀ c ∈ Cf,
      (∏ i : Fin m, (if c i = .B then (qParam : ℝ) else 1 - (qParam : ℝ))) =
        (qParam : ℝ) ^ k * (1 - (qParam : ℝ)) ^ (m - k) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hc.2]
    congr 2
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m ↦ c i = .B)
    have huniv : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
    omega
  constructor
  · let childTuple : Ω → Fin m → TechState := fun ω i ↦ C t (treeChild v i) ω
    have hmeas_ct : Measurable childTuple :=
      Measurable.of_eval fun i ↦ hproc.measurable_C t (treeChild v i)
    have hpre : {ω : Ω |
        (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} =
        childTuple ⁻¹' (Cf : Set (Fin m → TechState)) := by
      ext ω
      simp [childTuple, Cf]
    rw [hpre, ← sum_measureReal_preimage_singleton Cf
      (fun c _ ↦ hmeas_ct (measurableSet_singleton c))]
    have hcyl : ∀ c ∈ Cf,
        P.real (childTuple ⁻¹' {c}) = (qParam : ℝ) ^ k * (1 - (qParam : ℝ)) ^ (m - k) := by
      intro c hc
      let e : Fin m ≃ ↥(treeChildren v) :=
        Equiv.ofBijective (fun i ↦ ⟨treeChild v i, treeChild_mem_treeChildren v i⟩)
          ⟨fun _ _ h ↦ treeChild_injective v (Subtype.ext_iff.mp h),
           fun ⟨w, hw⟩ ↦ by
             obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hw
             exact ⟨i, rfl⟩⟩
      have he_val : ∀ i : Fin m, ((e i : ↥(treeChildren v)) : List (Fin m)) = treeChild v i :=
        fun _ ↦ rfl
      let cTree : ↥(treeChildren v) → TechState := fun u ↦ c (e.symm u)
      have hset_eq : childTuple ⁻¹' {c} = {ω : Ω | ∀ u : ↥(treeChildren v), C t u.1 ω = cTree u} :=
        by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq,
          childTuple]
        refine ⟨fun h u ↦ ?_, fun h i ↦ ?_⟩
        · obtain ⟨i, rfl⟩ := e.surjective u
          simp only [cTree, Equiv.symm_apply_apply, he_val]
          exact h i
        · have hu := h (e i)
          simp only [cTree, Equiv.symm_apply_apply, he_val] at hu
          exact hu
      rw [hset_eq, prob_C_finset_eq_prod_of_iIndepFun hproc hindC hprobC (treeChildren v) cTree,
        ← e.prod_comp]
      have hprod_eq :
          (∏ i : Fin m, (if cTree (e i) = .B then (qParam : ℝ) else 1 - (qParam : ℝ))) =
          ∏ i : Fin m, (if c i = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [cTree]
      rw [hprod_eq, hprod_pow c hc]
    rw [Finset.sum_congr rfl hcyl, Finset.sum_const, nsmul_eq_mul, card_filter_count_B_eq]
    ring
  · let Ef : Finset (EpochBlock m) :=
      Finset.univ.filter (fun q ↦ stepEpochBlock q = .B ∧ q.1 ∈ Cf)
    have hpre : {ω : Ω | C (t + 1) v ω = .B ∧
        (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} =
        epochBlockTuple C X Y t v ⁻¹' (Ef : Set (EpochBlock m)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Ef, Cf, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [stepEpochBlock_epochBlockTuple hproc t v ω]
      rfl
    rw [hpre, ← sum_measureReal_preimage_singleton Ef
      (fun q _ ↦ (measurable_epochBlockTuple hproc t v) (measurableSet_singleton q))]
    have hsum_eq :
        (∑ q ∈ Ef, P.real (epochBlockTuple C X Y t v ⁻¹' {q})) =
        ∑ c ∈ Cf, ∑ x : Fin m → Bool, ∑ y : Bool,
          if stepEpochBlock (c, x, y) = .B then epochBlockWeight qParam pB pR (c, x, y) else 0 := by
      have h1 : (∑ q ∈ Ef, P.real (epochBlockTuple C X Y t v ⁻¹' {q})) =
          ∑ q : EpochBlock m,
            if stepEpochBlock q = .B ∧ q.1 ∈ Cf then epochBlockWeight qParam pB pR q else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs
        · exact hsingle q
        · rfl
      have h2 : ∀ c : Fin m → TechState,
          (∑ xy : (Fin m → Bool) × Bool,
            if stepEpochBlock (c, xy) = .B ∧ c ∈ Cf then epochBlockWeight qParam pB pR (c, xy)
            else 0) =
          if c ∈ Cf then
            ∑ x : Fin m → Bool, ∑ y : Bool,
              if stepEpochBlock (c, x, y) = .B then epochBlockWeight qParam pB pR (c, x, y) else 0
          else 0 := by
        intro c
        by_cases hc : c ∈ Cf
        · simp only [hc, and_true, ↓reduceIte, Fintype.sum_prod_type]
        · simp [hc]
      rw [h1, Fintype.sum_prod_type]
      simp_rw [h2]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_eq]
    have hterm : ∀ c ∈ Cf,
        (∑ x : Fin m → Bool, ∑ y : Bool,
          if stepEpochBlock (c, x, y) = .B then epochBlockWeight qParam pB pR (c, x, y) else 0) =
        majorityKernel m pB pR k * ((qParam : ℝ) ^ k * (1 - (qParam : ℝ)) ^ (m - k)) := by
      intro c hc
      have hcard_c : (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card = k :=
        (Finset.mem_filter.mp hc).2
      rw [sum_stepEpochBlock_eq_B_over_xy, hcard_c, hprod_pow c hc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_filter_count_B_eq]
    ring

private lemma step_induction (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) :
    ∀ t : ℕ,
      iIndepFun (C t) P ∧
      (∀ v : List (Fin m), P.real {ω | C t v ω = .B} = processProbB P C t) ∧
      processProbB P C (t + 1) = majorityPoly m pB pR (processProbB P C t) := by
  have hnext : ∀ (t : ℕ),
      iIndepFun (C t) P →
      (∀ v : List (Fin m), P.real {ω | C t v ω = .B} = processProbB P C t) →
      iIndepFun (C (t + 1)) P ∧
        ∀ v : List (Fin m),
          P.real {ω | C (t + 1) v ω = .B} = majorityPoly m pB pR (processProbB P C t) := by
    intro t hindC hprobC
    let qParam : unitInterval := ⟨processProbB P C t, processProbB_mem_Icc P C t⟩
    have hindBlock : iIndepFun (epochBlockTuple C X Y t) P :=
      (iIndepFun_of_forall_finset_measureReal_eq_prod P
        (fun v ↦ measurable_epochBlockTuple hproc t v)
        (fun _ ↦ epochBlockWeight qParam pB pR)
        (prob_epochBlock_finset_eq_prod hproc hindC hprobC)).2
    have hindNext : iIndepFun (C (t + 1)) P := by
      have hcomp := hindBlock.comp (fun _ ↦ stepEpochBlock) (fun _ ↦ Measurable.of_discrete)
      have heq : (fun v ↦ stepEpochBlock ∘ epochBlockTuple C X Y t v) = C (t + 1) := by
        ext v ω
        exact stepEpochBlock_epochBlockTuple hproc t v ω
      rwa [heq] at hcomp
    refine ⟨hindNext, fun v ↦ ?_⟩
    let cntFn : Ω → ℕ :=
      fun ω ↦ (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card
    have hpart : {ω : Ω | C (t + 1) v ω = .B} =
        ⋃ k ∈ Finset.range (m + 1), {ω : Ω | C (t + 1) v ω = .B ∧ cntFn ω = k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨fun hB ↦ ⟨cntFn ω, ?_, hB, rfl⟩, fun ⟨_, _, hB, _⟩ ↦ hB⟩
      exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
    have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ)
        (fun k ↦ {ω : Ω | C (t + 1) v ω = .B ∧ cntFn ω = k}) := by
      intro k₁ _ k₂ _ hne
      exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
    have hm_cnt : Measurable cntFn := by
      have hct : Measurable (fun ω (i : Fin m) ↦ C t (treeChild v i) ω) :=
        Measurable.of_eval fun i ↦ hproc.measurable_C t (treeChild v i)
      exact (Measurable.of_discrete (f := fun c : Fin m → TechState ↦
        (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card)).comp hct
    have hmeas : ∀ k ∈ Finset.range (m + 1),
        MeasurableSet {ω : Ω | C (t + 1) v ω = .B ∧ cntFn ω = k} :=
      fun k _ ↦ (measurableSet_eq_fun (hproc.measurable_C (t + 1) v) measurable_const).inter
        (measurableSet_eq_fun hm_cnt measurable_const)
    rw [hpart, measureReal_biUnion_finset hdisj hmeas, majorityPoly_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(prob_card_children_and_joint_of_iIndepFun hproc (qParam := qParam) hindC hprobC v k).2]
    dsimp only [qParam]
    ring
  intro t
  induction t with
  | zero =>
    have hprob0 : ∀ v : List (Fin m), P.real {ω | C 0 v ω = .B} = processProbB P C 0 := by
      intro v
      rw [hproc.prob_init_B v, hproc.processProbB_zero]
    obtain ⟨_, hstep0⟩ := hnext 0 hproc.indep_init hprob0
    exact ⟨hproc.indep_init, hprob0, by rw [processProbB_def]; exact hstep0 (treeRoot m)⟩
  | succ t ih =>
    obtain ⟨hind_t, hprob_t, hrec_t⟩ := ih
    obtain ⟨hind_t1, hstep_t1⟩ := hnext t hind_t hprob_t
    have hprob_t1 : ∀ v : List (Fin m),
        P.real {ω | C (t + 1) v ω = .B} = processProbB P C (t + 1) := by
      intro v
      rw [hstep_t1 v, ← hrec_t]
    obtain ⟨_, hstep_t2⟩ := hnext (t + 1) hind_t1 hprob_t1
    exact ⟨hind_t1, hprob_t1, by rw [processProbB_def]; exact hstep_t2 (treeRoot m)⟩

/-- Under `IsAbsMajorityProcess`, the agent state family `(C t v)_{v ∈ V(𝕋_m)}` is mutually
independent at every epoch `t : ℕ`. -/
theorem IsAbsMajorityProcess.iIndepFun_state
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) :
    iIndepFun (C t) P :=
  (step_induction hproc t).1

/-- Under `IsAbsMajorityProcess`, every vertex `v` in $\mathbb{T}_m$ has the same probability
`processProbB P C t` of holding technology `B` at epoch `t`. -/
theorem IsAbsMajorityProcess.prob_state_eq_B
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) :
    P.real {ω | C t v ω = .B} = processProbB P C t :=
  (step_induction hproc t).2.1 v

/-- Under `IsAbsMajorityProcess`, every vertex `v` in $\mathbb{T}_m$ holds technology `R` at epoch
`t` with probability `1 - processProbB P C t`. -/
theorem IsAbsMajorityProcess.prob_state_eq_R
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) :
    P.real {ω | C t v ω = .R} = 1 - processProbB P C t := by
  have hcompl : ({ω : Ω | C t v ω = .B})ᶜ = {ω : Ω | C t v ω = .R} := by
    ext ω
    cases C t v ω <;> simp
  have hsum := probReal_add_probReal_compl (μ := P)
    ((hproc.measurable_C t v) (measurableSet_singleton .B))
  change P.real {ω | C t v ω = .B} + P.real {ω | C t v ω = .B}ᶜ = 1 at hsum
  rw [hcompl, hproc.prob_state_eq_B t v] at hsum
  linarith

/-- At every epoch `t : ℕ`, the joint configuration law `processJointLaw P C hproc.measurable_C t`
coincides with the infinite product i.i.d. measure `iidTreeLaw m π_t` where
`π_t = processProbB P C t`. -/
theorem IsAbsMajorityProcess.processJointLaw_eq_iidTreeLaw
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) :
    processJointLaw P C hproc.measurable_C t =
      iidTreeLaw m ⟨processProbB P C t, processProbB_mem_Icc P C t⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_processJointLaw, coe_iidTreeLaw]
  exact map_eq_iidTreeMeasure_of_iIndepFun P (hproc.measurable_C t)
    (hproc.iIndepFun_state t) (hproc.prob_state_eq_B t)

/-- Finite-cylinder marginal formula for the epoch-`t` joint configuration law `ν_t`: for any
finite set `S` of vertices and prescribed configuration `η₀ : S → TechState` with `k` vertices
assigned `B`, the cylinder probability equals `π_t ^ k * (1 - π_t) ^ (S.card - k)`. -/
theorem IsAbsMajorityProcess.processJointLaw_real_cylinder_eq_pow
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ)
    (S : Finset (List (Fin m))) (η₀ : S → TechState) :
    (processJointLaw P C hproc.measurable_C t : Measure (List (Fin m) → TechState)).real
        {η | ∀ v : S, η v = η₀ v} =
      processProbB P C t ^ (Finset.univ.filter (fun v : S ↦ η₀ v = .B)).card *
        (1 - processProbB P C t) ^
          (S.card - (Finset.univ.filter (fun v : S ↦ η₀ v = .B)).card) := by
  rw [hproc.processJointLaw_eq_iidTreeLaw t, coe_iidTreeLaw,
    iidTreeMeasure_real_cylinder_eq_pow]

/-- At every epoch `t : ℕ` and vertex `v`, the number of children of `v` in state `B` follows the
binomial law $\binom{m}{k} \pi_t^k (1 - \pi_t)^{m - k}$. -/
theorem IsAbsMajorityProcess.prob_card_children_eq_B
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) (k : ℕ) :
    P.real {ω | (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} =
      (m.choose k : ℝ) * processProbB P C t ^ k * (1 - processProbB P C t) ^ (m - k) :=
  (prob_card_children_and_joint_of_iIndepFun hproc
    (qParam := ⟨processProbB P C t, processProbB_mem_Icc P C t⟩)
    (hproc.iIndepFun_state t) (hproc.prob_state_eq_B t) v k).1

/-- At every epoch `t : ℕ`, vertex `v`, and count `k : ℕ`, the joint probability that `v` updates
to `B` at time `t + 1` and has `k` children in state `B` at time `t` equals
`majorityKernel m pB pR k` times the probability of having `k` children in state `B` at time `t`. -/
theorem IsAbsMajorityProcess.prob_next_B_and_card_children_eq_B
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) (k : ℕ) :
    P.real {ω | C (t + 1) v ω = .B ∧
        (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} =
      majorityKernel m pB pR k *
        P.real {ω | (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} :=
  by
  have h := prob_card_children_and_joint_of_iIndepFun hproc
    (qParam := ⟨processProbB P C t, processProbB_mem_Icc P C t⟩)
    (hproc.iIndepFun_state t) (hproc.prob_state_eq_B t) v k
  rw [h.2, h.1]

/-- Conditioned on the event of positive probability that vertex `v` has `k` children in state `B`
at epoch `t`, the conditional probability that `v` adopts state `B` at epoch `t + 1` equals
`majorityKernel m pB pR k`. -/
theorem IsAbsMajorityProcess.cond_next_B_given_card_children_eq_B
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) (k : ℕ)
    (hk : P {ω |
      (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} ≠ 0) :
    (P[| {ω |
      (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k}]).real
      {ω | C (t + 1) v ω = .B} = majorityKernel m pB pR k := by
  let E := {ω : Ω | (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k}
  let A := {ω : Ω | C (t + 1) v ω = .B}
  have hmE : MeasurableSet E := by
    have hct : Measurable (fun ω (i : Fin m) ↦ C t (treeChild v i) ω) :=
      Measurable.of_eval fun i ↦ hproc.measurable_C t (treeChild v i)
    exact measurableSet_eq_fun
      ((Measurable.of_discrete (f := fun c : Fin m → TechState ↦
        (Finset.univ.filter (fun i : Fin m ↦ c i = .B)).card)).comp hct)
      measurable_const
  have hreal_ne : P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨hk, measure_ne_top P E⟩
  have hinter : E ∩ A = {ω : Ω | C (t + 1) v ω = .B ∧
      (Finset.univ.filter (fun i : Fin m ↦ C t (treeChild v i) ω = .B)).card = k} :=
    Set.inter_comm E A
  change (P[| E]).real A = majorityKernel m pB pR k
  rw [measureReal_def, cond_apply hmE, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hinter,
    hproc.prob_next_B_and_card_children_eq_B t v k]
  change (P.real E)⁻¹ * (majorityKernel m pB pR k * P.real E) = majorityKernel m pB pR k
  field_simp [hreal_ne]

/-- One-step polynomial recurrence $\pi_{t+1} = g_m(\pi_t)$ governing the state-`B` probability
under the absolute majority update policy. -/
theorem IsAbsMajorityProcess.processProbB_succ
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) :
    processProbB P C (t + 1) = majorityPoly m pB pR (processProbB P C t) :=
  (step_induction hproc t).2.2

/-- Closed-form iterate representation $\pi_t = g_m^{[t]}(\pi_0)$ of the epoch-`t` state-`B`
probability. -/
theorem IsAbsMajorityProcess.processProbB_eq_iterate
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) :
    processProbB P C t = (majorityPoly m pB pR)^[t] (π₀ : ℝ) := by
  induction t with
  | zero => exact hproc.processProbB_zero
  | succ t ih => rw [hproc.processProbB_succ t, ih, Function.iterate_succ_apply']

/-! ### 3. Unconditional epoch independence of experiment and tie-breaker variables -/

private lemma prob_X_finset_eq_prod (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y)
    (t : ℕ) (F : Finset (List (Fin m))) (x : F → Bool) :
    P.real {ω | ∀ v : F, X t v.1 ω = (x v).toNat} =
      ∏ v : F,
        (if x v then processProbB P C t * (pB : ℝ) + (1 - processProbB P C t) * (pR : ℝ)
          else 1 - (processProbB P C t * (pB : ℝ) + (1 - processProbB P C t) * (pR : ℝ))) := by
  let qParam : unitInterval := ⟨processProbB P C t, processProbB_mem_Icc P C t⟩
  let CF : Ω → F → TechState := fun ω v ↦ C t v.1 ω
  have hmCF : Measurable CF := Measurable.of_eval fun v ↦ hproc.measurable_C t v.1
  have hpart : {ω : Ω | ∀ v : F, X t v.1 ω = (x v).toNat} =
      ⋃ c ∈ (Finset.univ : Finset (F → TechState)),
        {ω : Ω | (∀ v : F, C t v.1 ω = c v) ∧ (∀ v : F, X t v.1 ω = (x v).toNat)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ]
    exact ⟨fun hx ↦ ⟨CF ω, trivial, fun _ ↦ rfl, hx⟩, fun ⟨_, _, _, hx⟩ ↦ hx⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (F → TechState)) : Set (F → TechState))
      (fun c ↦ {ω : Ω | (∀ v : F, C t v.1 ω = c v) ∧ (∀ v : F, X t v.1 ω = (x v).toNat)}) := by
    intro c₁ _ c₂ _ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    funext v
    exact (h₁.1 v).symm.trans (h₂.1 v)
  have hmeas : ∀ c ∈ (Finset.univ : Finset (F → TechState)),
      MeasurableSet {ω : Ω | (∀ v : F, C t v.1 ω = c v) ∧ (∀ v : F, X t v.1 ω = (x v).toNat)} :=
    fun c _ ↦ by
      have hm1 : MeasurableSet {ω : Ω | ∀ v : F, C t v.1 ω = c v} := by
        have heq : {ω : Ω | ∀ v : F, C t v.1 ω = c v} = CF ⁻¹' ({c} : Set (F → TechState)) := by
          ext ω; simp [CF, Set.mem_singleton_iff, funext_iff]
        rw [heq]
        exact hmCF (measurableSet_singleton c)
      have hm2 : MeasurableSet {ω : Ω | ∀ v : F, X t v.1 ω = (x v).toNat} := by
        let XF : Ω → F → ℕ := fun ω v ↦ X t v.1 ω
        have hmXF : Measurable XF := Measurable.of_eval fun v ↦ hproc.measurable_X t v.1
        have heq : {ω : Ω | ∀ v : F, X t v.1 ω = (x v).toNat} =
            XF ⁻¹' ({fun v ↦ (x v).toNat} : Set (F → ℕ)) := by
          ext ω; simp [XF, Set.mem_singleton_iff, funext_iff]
        rw [heq]
        exact hmXF (measurableSet_singleton _)
      exact hm1.inter hm2
  rw [hpart, measureReal_biUnion_finset hdisj hmeas]
  have hterm : ∀ c : F → TechState,
      P.real {ω | (∀ v : F, C t v.1 ω = c v) ∧ (∀ v : F, X t v.1 ω = (x v).toNat)} =
      ∏ v : F,
        ((if c v = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) *
          (if x v then (if c v = .B then (pB : ℝ) else (pR : ℝ))
            else 1 - (if c v = .B then (pB : ℝ) else (pR : ℝ)))) := by
    intro c
    rw [hproc.cond_bernoulli_X t F c x,
      prob_C_finset_eq_prod_of_iIndepFun hproc (qParam := qParam) (hproc.iIndepFun_state t)
        (hproc.prob_state_eq_B t) F c,
      ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  classical
  have hswap := (Fintype.prod_sum (fun (v : F) (s : TechState) ↦
    (if s = .B then (qParam : ℝ) else 1 - (qParam : ℝ)) *
      (if x v then (if s = .B then (pB : ℝ) else (pR : ℝ))
        else 1 - (if s = .B then (pB : ℝ) else (pR : ℝ))))).symm
  rw [hswap]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hsum_ts : ∀ f : TechState → ℝ, (∑ s : TechState, f s) = f .B + f .R := fun f ↦ by
    change ∑ s ∈ ({TechState.B, TechState.R} : Finset TechState), f s = f .B + f .R
    rw [Finset.sum_pair (by decide)]
  rw [hsum_ts]
  dsimp only [qParam]
  cases x v
  · simp only [↓reduceIte, Bool.false_eq_true, reduceCtorEq]
    ring
  · simp only [↓reduceIte, reduceCtorEq]

/-- Unconditional probability that the experiment performed at vertex `v` during epoch `t`
succeeds: $P(X_t(v) = 1) = \pi_t p_B + (1 - \pi_t) p_R$. -/
theorem IsAbsMajorityProcess.prob_X_eq_one
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) :
    P.real {ω | X t v ω = 1} =
      processProbB P C t * (pB : ℝ) + (1 - processProbB P C t) * (pR : ℝ) := by
  have h := prob_X_finset_eq_prod hproc t {v} (fun _ ↦ true)
  have hset : {ω : Ω | ∀ u : ({v} : Finset (List (Fin m))), X t u.1 ω = true.toNat} =
      {ω : Ω | X t v ω = 1} := by
    ext ω
    simp
  rw [hset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton,
    pow_one] at h
  simpa using h

/-- Unconditional probability that the experiment performed at vertex `v` during epoch `t`
fails: $P(X_t(v) = 0) = 1 - (\pi_t p_B + (1 - \pi_t) p_R)$. -/
theorem IsAbsMajorityProcess.prob_X_eq_zero
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) (v : List (Fin m)) :
    P.real {ω | X t v ω = 0} =
      1 - (processProbB P C t * (pB : ℝ) + (1 - processProbB P C t) * (pR : ℝ)) := by
  have h := prob_X_finset_eq_prod hproc t {v} (fun _ ↦ false)
  have hset : {ω : Ω | ∀ u : ({v} : Finset (List (Fin m))), X t u.1 ω = false.toNat} =
      {ω : Ω | X t v ω = 0} := by
    ext ω
    simp
  rw [hset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton,
    pow_one] at h
  simpa using h

/-- At every epoch `t : ℕ`, the combined collection of all experiment indicators `(X t v)` and
all tie-breaking coins `(Y t v)` across `v : List (Fin m)` is mutually independent under `P`. -/
theorem IsAbsMajorityProcess.iIndepFun_X_Y
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) :
    iIndepFun (Sum.elim (X t) (Y t)) P := by
  let Z : List (Fin m) ⊕ List (Fin m) → Ω → Bool :=
    Sum.elim (fun v ω ↦ decide (X t v ω = 1)) (fun v ω ↦ decide (Y t v ω = 1))
  have hZ : ∀ i, Measurable (Z i) := by
    rintro (v | v)
    · exact (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp
        (hproc.measurable_X t v)
    · exact (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp
        (hproc.measurable_Y t v)
  let q_t : ℝ := processProbB P C t * (pB : ℝ) + (1 - processProbB P C t) * (pR : ℝ)
  let w : List (Fin m) ⊕ List (Fin m) → Bool → ℝ :=
    Sum.elim (fun _ b ↦ if b then q_t else 1 - q_t) (fun _ _ ↦ 1 / 2)
  have hindZ : iIndepFun Z P := by
    refine (iIndepFun_of_forall_finset_measureReal_eq_prod P hZ w fun S b ↦ ?_).2
    let F₁ : Finset (List (Fin m)) := S.preimage Sum.inl Sum.inl_injective.injOn
    let F₂ : Finset (List (Fin m)) := S.preimage Sum.inr Sum.inr_injective.injOn
    let x₁ : F₁ → Bool := fun v ↦ b ⟨.inl v.1, Finset.mem_preimage.mp v.2⟩
    let y₂ : F₂ → Bool := fun v ↦ b ⟨.inr v.1, Finset.mem_preimage.mp v.2⟩
    let setX : Set (List (Fin m) → ℕ) := F₁.restrict ⁻¹' {fun v : F₁ ↦ (x₁ v).toNat}
    let setY : Set (List (Fin m) → ℕ) := F₂.restrict ⁻¹' {fun v : F₂ ↦ (y₂ v).toNat}
    have hind_XY : IndepFun (fun ω v ↦ X t v ω) (fun ω v ↦ Y t v ω) P := by
      have hproj : Measurable (fun (f : List (Fin m) → TechState × ℕ) v ↦ (f v).2) :=
        Measurable.of_eval fun v ↦ measurable_snd.comp (measurable_pi_apply v)
      exact (hproc.indep_Y_epoch t).comp hproj measurable_id
    have hevent : {ω : Ω | ∀ j : S, Z j.1 ω = b j} =
        ((fun ω v ↦ X t v ω) ⁻¹' setX) ∩ ((fun ω v ↦ Y t v ω) ⁻¹' setY) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, setX, setY,
        Finset.restrict_def, Set.mem_singleton_iff, funext_iff]
      constructor
      · intro h
        refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
        · have hv := h ⟨.inl v.1, Finset.mem_preimage.mp v.2⟩
          exact (decide_eq_one_eq_iff (hproc.X_mem_zero_one t v.1 ω) (x₁ v)).mp hv
        · have hv := h ⟨.inr v.1, Finset.mem_preimage.mp v.2⟩
          exact (decide_eq_one_eq_iff (hproc.Y_mem_zero_one t v.1 ω) (y₂ v)).mp hv
      · rintro ⟨hx, hy⟩ ⟨u | u, hu⟩
        · exact (decide_eq_one_eq_iff (hproc.X_mem_zero_one t u ω) (b ⟨.inl u, hu⟩)).mpr
            (hx ⟨u, Finset.mem_preimage.mpr hu⟩)
        · exact (decide_eq_one_eq_iff (hproc.Y_mem_zero_one t u ω) (b ⟨.inr u, hu⟩)).mpr
            (hy ⟨u, Finset.mem_preimage.mpr hu⟩)
    have hmX : MeasurableSet setX := (Finset.measurable_restrict F₁) (measurableSet_singleton _)
    have hmY : MeasurableSet setY := (Finset.measurable_restrict F₂) (measurableSet_singleton _)
    have hpreX : (fun ω v ↦ X t v ω) ⁻¹' setX = {ω : Ω | ∀ v : F₁, X t v.1 ω = (x₁ v).toNat} := by
      ext ω; simp [setX, funext_iff]
    have hpreY : (fun ω v ↦ Y t v ω) ⁻¹' setY = {ω : Ω | ∀ v : F₂, Y t v.1 ω = (y₂ v).toNat} := by
      ext ω; simp [setY, funext_iff]
    rw [hevent, measureReal_def, hind_XY.measure_inter_preimage_eq_mul _ _ hmX hmY,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hpreX, hpreY,
      prob_X_finset_eq_prod hproc t F₁ x₁, prob_Y_finset_eq_prod hproc t F₂ y₂]
    classical
    let S₁ : Finset ↥S := Finset.univ.filter (fun j : S ↦ Sum.isLeft j.1)
    let S₂ : Finset ↥S := Finset.univ.filter (fun j : S ↦ ¬ Sum.isLeft j.1)
    have hpartS : (Finset.univ : Finset ↥S) = S₁ ∪ S₂ := by
      ext ⟨u | u, hu⟩ <;> simp [S₁, S₂]
    have hdisjS : Disjoint S₁ S₂ :=
      Finset.disjoint_left.mpr fun j h₁ h₂ ↦ (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    rw [show (∏ j : S, w j.1 (b j)) = ∏ j ∈ (Finset.univ : Finset ↥S), w j.1 (b j) from rfl,
      hpartS, Finset.prod_union hdisjS]
    congr 1
    · refine Finset.prod_bij (fun (v : F₁) _ ↦ ⟨.inl v.1, Finset.mem_preimage.mp v.2⟩) ?_ ?_ ?_ ?_
      · intro v _; simp [S₁]
      · intro v₁ _ v₂ _ hEq
        exact Subtype.ext (Sum.inl.inj (Subtype.ext_iff.mp hEq))
      · rintro ⟨u | u, hu⟩ hj
        · exact ⟨⟨u, Finset.mem_preimage.mpr hu⟩, Finset.mem_univ _, rfl⟩
        · simp [S₁] at hj
      · intro v _; rfl
    · refine Finset.prod_bij (fun (v : F₂) _ ↦ ⟨.inr v.1, Finset.mem_preimage.mp v.2⟩) ?_ ?_ ?_ ?_
      · intro v _; simp [S₂]
      · intro v₁ _ v₂ _ hEq
        exact Subtype.ext (Sum.inr.inj (Subtype.ext_iff.mp hEq))
      · rintro ⟨u | u, hu⟩ hj
        · simp [S₂] at hj
        · exact ⟨⟨u, Finset.mem_preimage.mpr hu⟩, Finset.mem_univ _, rfl⟩
      · intro v _; rfl
  have hcomp := hindZ.comp (fun _ ↦ Bool.toNat) (fun _ ↦ Measurable.of_discrete)
  have heq : (fun i ↦ Bool.toNat ∘ Z i) = Sum.elim (X t) (Y t) := by
    ext (v | v) ω
    · exact toNat_decide_eq_one (hproc.X_mem_zero_one t v ω)
    · exact toNat_decide_eq_one (hproc.Y_mem_zero_one t v ω)
  rwa [heq] at hcomp

/-- At every epoch `t : ℕ`, the experiment-outcome indicators `(X t v)_{v ∈ V(𝕋_m)}` are
unconditionally mutually independent under `P`. -/
theorem IsAbsMajorityProcess.iIndepFun_X
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (t : ℕ) :
    iIndepFun (X t) P := by
  exact (hproc.iIndepFun_X_Y t).precomp (g := Sum.inl) Sum.inl_injective

/-! ### 4. Distributional convergence equivalence and fixed-point theorem -/

/-- Two-way characterization of weak convergence of the joint configuration laws `ν_t` to a given
probability measure `ν`: `processJointLaw P C hproc.measurable_C` converges weakly to `ν` if and
only if there exists `π : unitInterval` such that `processProbB P C` converges to `π` in `ℝ` and
`ν = iidTreeLaw m π`. -/
theorem IsAbsMajorityProcess.tendsto_processJointLaw_iff
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y)
    (ν : ProbabilityMeasure (List (Fin m) → TechState)) :
    Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 ν) ↔
      ∃ π : unitInterval,
        Tendsto (processProbB P C) atTop (𝓝 (π : ℝ)) ∧ ν = iidTreeLaw m π := by
  simpa only [funext hproc.processJointLaw_eq_iidTreeLaw] using
    tendsto_iidTreeLaw_iff m
      (fun t ↦ ⟨processProbB P C t, processProbB_mem_Icc P C t⟩) ν

/-- Existence equivalence for distributional convergence: the sequence of joint configuration laws
`processJointLaw P C hproc.measurable_C` converges weakly if and only if the sequence of state-`B`
probabilities `processProbB P C` converges in `ℝ`. -/
theorem IsAbsMajorityProcess.exists_tendsto_processJointLaw_iff
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) :
    (∃ ν : ProbabilityMeasure (List (Fin m) → TechState),
      Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 ν)) ↔
      (∃ π : ℝ, Tendsto (processProbB P C) atTop (𝓝 π)) := by
  constructor
  · rintro ⟨ν, hν⟩
    obtain ⟨π, hπ, -⟩ := (hproc.tendsto_processJointLaw_iff ν).mp hν
    exact ⟨π, hπ⟩
  · rintro ⟨π, hπ⟩
    have hπ_mem : π ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hπ (Eventually.of_forall (processProbB_mem_Icc P C))
    exact ⟨iidTreeLaw m ⟨π, hπ_mem⟩,
      (hproc.tendsto_processJointLaw_iff _).mpr ⟨⟨π, hπ_mem⟩, hπ, rfl⟩⟩

/-- If `processProbB P C` converges to `π : ℝ`, then `π ∈ [0, 1]` and `processJointLaw` converges
weakly to the i.i.d. product law `iidTreeLaw m ⟨π, hπ⟩`. -/
theorem IsAbsMajorityProcess.tendsto_processJointLaw_of_tendsto_processProbB
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) {π : ℝ}
    (hπ : Tendsto (processProbB P C) atTop (𝓝 π)) :
    ∃ hmem : π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw m ⟨π, hmem⟩)) := by
  have hmem : π ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hπ (Eventually.of_forall (processProbB_mem_Icc P C))
  exact ⟨hmem, (hproc.tendsto_processJointLaw_iff _).mpr ⟨⟨π, hmem⟩, hπ, rfl⟩⟩

/-- Conversely, if `processJointLaw` converges weakly to `ν`, then `processProbB P C` converges to
the root marginal probability `π := ν(η(root) = B) ∈ [0, 1]` and `ν = iidTreeLaw m ⟨π, hmem⟩`. -/
theorem IsAbsMajorityProcess.tendsto_processProbB_of_tendsto_processJointLaw
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y)
    {ν : ProbabilityMeasure (List (Fin m) → TechState)}
    (hν : Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 ν)) :
    ∃ hmem : (ν : Measure (List (Fin m) → TechState)).real {η | η (treeRoot m) = .B} ∈
        Set.Icc (0 : ℝ) 1,
      Tendsto (processProbB P C) atTop
        (𝓝 ((ν : Measure (List (Fin m) → TechState)).real {η | η (treeRoot m) = .B})) ∧
      ν = iidTreeLaw m
        ⟨(ν : Measure (List (Fin m) → TechState)).real {η | η (treeRoot m) = .B}, hmem⟩ := by
  obtain ⟨π, hπ, rfl⟩ := (hproc.tendsto_processJointLaw_iff ν).mp hν
  have heval : (iidTreeLaw m π : Measure (List (Fin m) → TechState)).real
      {η | η (treeRoot m) = .B} = (π : ℝ) := by
    rw [coe_iidTreeLaw, iidTreeMeasure_real_eval_eq_B]
  refine ⟨by rw [heval]; exact π.2, by rwa [heval], ?_⟩
  congr 1
  ext
  exact heval.symm

/-- Whenever `processProbB P C` converges to a limit `π`, that limit lies in `[0, 1]` and is a
fixed point of the majority update polynomial `majorityPoly m pB pR`. -/
theorem IsAbsMajorityProcess.isFixedPt_majorityPoly_of_tendsto
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) {π : ℝ}
    (hπ : Tendsto (processProbB P C) atTop (𝓝 π)) :
    π ∈ Set.Icc (0 : ℝ) 1 ∧ majorityPoly m pB pR π = π := by
  have hmem : π ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hπ (Eventually.of_forall (processProbB_mem_Icc P C))
  have hcont : Tendsto (fun t ↦ majorityPoly m pB pR (processProbB P C t)) atTop
      (𝓝 (majorityPoly m pB pR π)) :=
    ((continuous_majorityPoly m pB pR).tendsto π).comp hπ
  have hshift : Tendsto (fun t ↦ majorityPoly m pB pR (processProbB P C t)) atTop (𝓝 π) := by
    have heq : (fun t ↦ majorityPoly m pB pR (processProbB P C t)) =
        fun t ↦ processProbB P C (t + 1) :=
      funext fun t ↦ (hproc.processProbB_succ t).symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hπ
  exact ⟨hmem, tendsto_nhds_unique hcont hshift⟩

/-- Combined general structure and convergence theorem for the absolute majority learning process
on $\mathbb{T}_m$:
1. At every epoch `t`, the states `(C t v)` are mutually independent with
   `P(C t v = B) = processProbB P C t`, `P(C t v = R) = 1 - processProbB P C t`, and joint law
   `iidTreeLaw m π_t`;
2. `processJointLaw` converges weakly if and only if `processProbB` converges, with limit law
   `iidTreeLaw m π` whenever `processProbB → π`;
3. Any limit `π` of `processProbB` belongs to `[0, 1]` and satisfies
   `majorityPoly m pB pR π = π`. -/
theorem IsAbsMajorityProcess.main_general
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) :
    (∀ t : ℕ, iIndepFun (C t) P ∧
      (∀ v : List (Fin m),
        P.real {ω | C t v ω = .B} = processProbB P C t ∧
          P.real {ω | C t v ω = .R} = 1 - processProbB P C t) ∧
      processJointLaw P C hproc.measurable_C t =
        iidTreeLaw m ⟨processProbB P C t, processProbB_mem_Icc P C t⟩) ∧
    (∀ ν : ProbabilityMeasure (List (Fin m) → TechState),
      Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 ν) ↔
        ∃ π : unitInterval,
          Tendsto (processProbB P C) atTop (𝓝 (π : ℝ)) ∧ ν = iidTreeLaw m π) ∧
    (∀ π : ℝ, Tendsto (processProbB P C) atTop (𝓝 π) →
      π ∈ Set.Icc (0 : ℝ) 1 ∧ majorityPoly m pB pR π = π) :=
  ⟨fun t ↦ ⟨hproc.iIndepFun_state t,
    fun v ↦ ⟨hproc.prob_state_eq_B t v, hproc.prob_state_eq_R t v⟩,
    hproc.processJointLaw_eq_iidTreeLaw t⟩,
   hproc.tendsto_processJointLaw_iff,
   fun _ hπ ↦ hproc.isFixedPt_majorityPoly_of_tendsto hπ⟩

/-! ### 5. Global attractiveness of a unique fixed point -/

/-- Whenever `majorityPoly m pB pR` has a unique fixed point `π` in `[0, 1]`, that fixed point is
globally attractive: for every initial state-`B` probability `π₀` and every realization of
`IsAbsMajorityProcess`, `processProbB P C` converges to `π` and `processJointLaw` converges weakly
to `iidTreeLaw m ⟨π, hmem⟩`. -/
theorem IsAbsMajorityProcess.tendsto_of_unique_fixedPt
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) {π : ℝ}
    (hfix : {x : ℝ | x ∈ Set.Icc 0 1 ∧ majorityPoly m pB pR x = x} = {π}) :
    ∃ hmem : π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (processProbB P C) atTop (𝓝 π) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw m ⟨π, hmem⟩)) := by
  have hprob : Tendsto (processProbB P C) atTop (𝓝 π) :=
    tendsto_orbit_majorityPoly_of_unique_fixedPt m pB pR hfix
      (processProbB_mem_Icc P C 0) hproc.processProbB_succ
  obtain ⟨hmem, hlaw⟩ := hproc.tendsto_processJointLaw_of_tendsto_processProbB hprob
  exact ⟨hmem, hprob, hlaw⟩

end EpochLaw

/-! ### 6. Process-level convergence on the binary tree $m = 2$ -/

section BinaryTreeNeOneOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {pB pR π₀ : unitInterval}
  {C : ℕ → List (Fin 2) → Ω → TechState} {X Y : ℕ → List (Fin 2) → Ω → ℕ}

/-- On the binary tree $m = 2$ with $(p_B, p_R) \neq (1, 1)$, if $\pi \in [0, 1]$ is the fixed
point of $g_2$, then for every initial parameter `π₀` and every `IsAbsMajorityProcess`,
`processProbB P C` converges to `π` and `processJointLaw` converges weakly to
`iidTreeLaw 2 ⟨π, hπ⟩`. -/
theorem IsAbsMajorityProcess.tendsto_two_of_ne_one_one
    (hproc : IsAbsMajorityProcess P 2 pB pR π₀ C X Y) (hne : ¬ (pB = 1 ∧ pR = 1))
    {π : ℝ} (hπ : π ∈ Set.Icc (0 : ℝ) 1) (hfix : majorityPoly 2 pB pR π = π) :
    Tendsto (processProbB P C) atTop (𝓝 π) ∧
      Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 2 ⟨π, hπ⟩)) := by
  have hprob : Tendsto (processProbB P C) atTop (𝓝 π) :=
    tendsto_orbit_majorityPoly_two hne hπ hfix
      (processProbB_mem_Icc P C 0) hproc.processProbB_succ
  exact ⟨hprob,
    (hproc.tendsto_processJointLaw_iff (iidTreeLaw 2 ⟨π, hπ⟩)).mpr ⟨⟨π, hπ⟩, hprob, rfl⟩⟩

/-- On the binary tree $m = 2$ with $(p_B, p_R) \neq (1, 1)$, there exists a unique fixed point
`π : unitInterval` of `majorityPoly 2 pB pR`, and for every initial parameter `π₀` both
`processProbB P C → π` and `processJointLaw → iidTreeLaw 2 π` hold. -/
theorem IsAbsMajorityProcess.existsUnique_fixedPt_tendsto_two
    (hproc : IsAbsMajorityProcess P 2 pB pR π₀ C X Y) (hne : ¬ (pB = 1 ∧ pR = 1)) :
    ∃! π : unitInterval,
      majorityPoly 2 pB pR (π : ℝ) = (π : ℝ) ∧
        Tendsto (processProbB P C) atTop (𝓝 (π : ℝ)) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 2 π)) := by
  obtain ⟨π₀_lim, ⟨hIcc, hfix⟩, huniq⟩ := existsUnique_fixedPt_Icc_majorityPoly_two hne
  have hconv := hproc.tendsto_two_of_ne_one_one hne hIcc hfix
  refine ⟨⟨π₀_lim, hIcc⟩, ⟨hfix, hconv.1, hconv.2⟩, fun y hy ↦ Subtype.ext ?_⟩
  exact huniq (y : ℝ) ⟨y.2, hy.1⟩

end BinaryTreeNeOneOne

section BinaryTreeOneOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {π₀ : unitInterval}
  {C : ℕ → List (Fin 2) → Ω → TechState} {X Y : ℕ → List (Fin 2) → Ω → ℕ}

/-- On the binary tree $m = 2$ with $p_B = p_R = 1$, the state-`B` probability is constant across
all epochs: `processProbB P C t = π₀` for every `t : ℕ`. -/
theorem IsAbsMajorityProcess.processProbB_two_one_one
    (hproc : IsAbsMajorityProcess P 2 1 1 π₀ C X Y) (t : ℕ) :
    processProbB P C t = (π₀ : ℝ) := by
  rw [orbit_majorityPoly_two_one_one hproc.processProbB_succ t, hproc.processProbB_zero]

/-- On the binary tree $m = 2$ with $p_B = p_R = 1$, the joint configuration law is stationary:
`processJointLaw P C hproc.measurable_C t = processJointLaw P C hproc.measurable_C 0` for every
`t : ℕ`. -/
theorem IsAbsMajorityProcess.processJointLaw_two_one_one
    (hproc : IsAbsMajorityProcess P 2 1 1 π₀ C X Y) (t : ℕ) :
    processJointLaw P C hproc.measurable_C t = processJointLaw P C hproc.measurable_C 0 := by
  rw [hproc.processJointLaw_eq_iidTreeLaw t, hproc.processJointLaw_zero]
  congr 1
  ext
  exact hproc.processProbB_two_one_one t

/-- On the binary tree $m = 2$ with $p_B = p_R = 1$, the joint configuration law at every epoch
`t : ℕ` equals `iidTreeLaw 2 π₀`. -/
theorem IsAbsMajorityProcess.processJointLaw_two_one_one_eq_iidTreeLaw
    (hproc : IsAbsMajorityProcess P 2 1 1 π₀ C X Y) (t : ℕ) :
    processJointLaw P C hproc.measurable_C t = iidTreeLaw 2 π₀ := by
  rw [hproc.processJointLaw_two_one_one t, hproc.processJointLaw_zero]

/-- On the binary tree $m = 2$ with $p_B = p_R = 1$, the sequence of joint configuration laws
`processJointLaw P C hproc.measurable_C` converges weakly to the initial law
`processJointLaw P C hproc.measurable_C 0`. -/
theorem IsAbsMajorityProcess.tendsto_processJointLaw_two_one_one
    (hproc : IsAbsMajorityProcess P 2 1 1 π₀ C X Y) :
    Tendsto (processJointLaw P C hproc.measurable_C) atTop
      (𝓝 (processJointLaw P C hproc.measurable_C 0)) := by
  have hconst : processJointLaw P C hproc.measurable_C =
      fun _ ↦ processJointLaw P C hproc.measurable_C 0 :=
    funext hproc.processJointLaw_two_one_one
  rw [hconst]
  exact tendsto_const_nhds

end BinaryTreeOneOne

end Papers.arxiv_2405_12418

end
