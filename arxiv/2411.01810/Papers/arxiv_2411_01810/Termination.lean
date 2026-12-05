module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01810.Correctness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Termination and Correctness of Algorithms 1 and 2

Formalizes Section 4.2 (`main.tex:683-791`) and completes the proof of **Theorem 4.1**
(`main.tex:538-681`) and **Lemma 3.3** (`main.tex:405-441`) of Ryoga Mahara,
*A Polynomial-Time Algorithm for Fair and Efficient Allocation with a Fixed Number of Agents*
(`arXiv:2411.01810`):

* **Potential vector**: `agentLevel`, `levelGoods`, `potentialVec`, and lexicographic order
  `PotentialLt` (`main.tex:692-705`).
* **Strict potential monotonicity**: `potentialLt_priceIncreaseStep` (`main.tex:713-728`),
  `potentialLt_transferStep` (including the three claims of `main.tex:734-738`), and
  `potentialLt_findSolutionStep`.
* **Lemma 4.6 (`lem:find`)**: `lem_findSolution_terminates` bounding the iterations of Algorithm 2
  by `(k - 1) * Nat.choose (m + k) k ≤ (k - 1) * (((m + k) / k) * e) ^ k` (`main.tex:706-773`).
* **Theorem 4.1 (`thm:correctness`)** & **Lemma 3.3 (`lem:price`)**: `mainAlgorithmAux_spec`,
  `lem_price_mainAlgorithm`, `thm_correctness_field`, and `thm_correctness` (`main.tex:654-681`).
* **Theorem 4.5 (`thm:termination`, iteration bound)**: `totalFindSolutionSteps` and
  `thm_termination_iteration_bound` (`main.tex:685-789`).
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Potential vector and lexicographic order (`main.tex:692-705`) -/

section PotentialDef

variable {k m : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- Shortest-path level `level(i, t) ∈ {0, ..., k}` of agent `i` from the newly added agent
`lastAgent hk` in `G(x, p)` (`main.tex:692-694`). Unreachable agents receive level `k`. -/
@[expose] def agentLevel (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (i : Fin k) : ℕ :=
  augDist W active A p {lastAgent hk} i

/-- Set `ℳ^t_r` of goods held by agents of level `r` (`main.tex:696`). -/
@[expose] def levelGoods (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (r : Fin (k + 1)) : Finset (Fin m) :=
  (Finset.univ.filter fun i : Fin k => agentLevel W hk active A p i = r.val).biUnion A.bundle

/-- Potential vector `Φ_t = (|ℳ^t_0|, ..., |ℳ^t_k|, |K^t|)` (`main.tex:699`). -/
@[expose] def potentialVec (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) : (Fin (k + 1) → ℕ) × ℕ :=
  (fun r => (levelGoods W hk active A p r).card, (maxViolatorSet hk A p).card)

/-- Strict lexicographic ordering `≺_lex` on potential vectors (`main.tex:703-704`). -/
@[expose] def PotentialLt (u v : (Fin (k + 1) → ℕ) × ℕ) : Prop :=
  (∃ r : Fin (k + 1), (∀ s : Fin (k + 1), s < r → u.1 s = v.1 s) ∧ u.1 r < v.1 r) ∨
    (u.1 = v.1 ∧ u.2 < v.2)

theorem PotentialLt.irrefl (u : (Fin (k + 1) → ℕ) × ℕ) : ¬ PotentialLt u u := by
  rintro (⟨r, _, hlt⟩ | ⟨_, hlt⟩) <;> exact lt_irrefl _ hlt

theorem PotentialLt.trans {u v w : (Fin (k + 1) → ℕ) × ℕ}
    (h1 : PotentialLt u v) (h2 : PotentialLt v w) : PotentialLt u w := by
  rcases h1 with ⟨r₁, hpre₁, hlt₁⟩ | ⟨heq₁, hlt₁⟩
  · rcases h2 with ⟨r₂, hpre₂, hlt₂⟩ | ⟨heq₂, _⟩
    · rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
      · exact Or.inl ⟨r₁, fun s hs => (hpre₁ s hs).trans (hpre₂ s (hs.trans h12)),
          by rwa [← hpre₂ r₁ h12]⟩
      · exact Or.inl ⟨r₁, fun s hs => (hpre₁ s hs).trans (hpre₂ s hs), hlt₁.trans hlt₂⟩
      · exact Or.inl ⟨r₂, fun s hs => (hpre₁ s (hs.trans h21)).trans (hpre₂ s hs),
          by rwa [hpre₁ r₂ h21]⟩
    · exact Or.inl ⟨r₁, fun s hs => (hpre₁ s hs).trans (congrFun heq₂ s),
        by rwa [← congrFun heq₂ r₁]⟩
  · rcases h2 with ⟨r₂, hpre₂, hlt₂⟩ | ⟨heq₂, hlt₂⟩
    · exact Or.inl ⟨r₂, fun s hs => (congrFun heq₁ s).trans (hpre₂ s hs),
        by rwa [congrFun heq₁ r₂]⟩
    · exact Or.inr ⟨heq₁.trans heq₂, hlt₁.trans hlt₂⟩

theorem card_levelGoods (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) (r : Fin (k + 1)) :
    (levelGoods W hk active A p r).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => agentLevel W hk active A p i = r.val),
        (A.bundle i).card := by
  rw [levelGoods, Finset.card_biUnion]
  intro i _ j _ hij
  exact A.pairwiseDisjoint hij

theorem sum_card_levelGoods (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) :
    ∑ r : Fin (k + 1), (levelGoods W hk active A p r).card = A.allocatedGoods.card := by
  simp_rw [card_levelGoods]
  have hpart : ∑ r : Fin (k + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => agentLevel W hk active A p i = r.val),
        (A.bundle i).card = ∑ i : Fin k, (A.bundle i).card := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      have hle : agentLevel W hk active A p i ≤ k := augDist_le_k W active A p {lastAgent hk} i
      exact ⟨⟨agentLevel W hk active A p i, Nat.lt_succ_of_le hle⟩, rfl⟩
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.2 fun i h1 h2 => ?_
      have e1 := (Finset.mem_filter.1 h1).2
      have e2 := (Finset.mem_filter.1 h2).2
      exact hne (Fin.ext (e1.symm.trans e2))
  rw [hpart, BundleAllocation.allocatedGoods, Finset.card_biUnion]
  intro i _ j _ hij
  exact A.pairwiseDisjoint hij

end PotentialDef

/-! ### Strict potential monotonicity (`lem:find`, `main.tex:713-771`) -/

section PotentialMonotone

variable {k m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem exists_min_lt_potential {u v : (Fin (k + 1) → ℕ) × ℕ} {r₀ : Fin (k + 1)}
    (hr₀ : u.1 r₀ < v.1 r₀)
    (hle : ∀ s : Fin (k + 1), s < r₀ → u.1 s ≤ v.1 s) :
    PotentialLt u v := by
  let S := Finset.univ.filter fun r : Fin (k + 1) => u.1 r < v.1 r
  have hne : S.Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨Finset.mem_univ r₀, hr₀⟩⟩
  let rmin := S.min' hne
  have hrmin_mem : u.1 rmin < v.1 rmin := (Finset.mem_filter.1 (S.min'_mem hne)).2
  have hrmin_le : rmin ≤ r₀ := S.min'_le r₀ (Finset.mem_filter.2 ⟨Finset.mem_univ r₀, hr₀⟩)
  refine Or.inl ⟨rmin, fun s hs => ?_, hrmin_mem⟩
  have hle_s : u.1 s ≤ v.1 s := hle s (hs.trans_le hrmin_le)
  have hnot_lt : ¬ u.1 s < v.1 s := fun hlt => by
    have hmin : rmin ≤ s := S.min'_le s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hlt⟩)
    exact (lt_of_lt_of_le hs hmin).false
  exact le_antisymm hle_s (not_lt.1 hnot_lt)

/-- Strict potential increase on a non-terminating price-increasing step (`main.tex:713-728`). -/
theorem potentialLt_priceIncreaseStep {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    (hnot : ¬ maxViolation hk A p ≤ minSpending hk A p)
    (hdisj : ¬ (maxViolatorSet hk A p ∩
      reachableAgents W active A p (minSpenderSet hk A p)).Nonempty)
    (hnot' : ¬ maxViolation hk A (priceIncreaseStep W hk active A p) ≤
      minSpending hk A (priceIncreaseStep W hk active A p)) :
    PotentialLt (potentialVec W hk active A p)
      (potentialVec W hk active A (priceIncreaseStep W hk active A p)) := by
  obtain ⟨hlast_lt, hL, _, _, _⟩ := cor_minSpenderSet_eq_singleton_last hinv hnot
  set L := minSpenderSet hk A p
  set RN := reachableAgents W active A p L
  set RM := reachableGoods W active A p L
  set β := betaFactor W hk active A p
  set p' := priceIncreaseStep W hk active A p
  obtain ⟨hβ_gt1, hβ_val, _, hinv', hmax_eq, hK_sub, hα_in, hmbb_in_iff, hno_out_edge⟩ :=
    priceIncreaseStep_spec hinv hhall hnot hdisj
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  have hbun_in_RM : ∀ i ∈ RN, A.bundle i ⊆ RM := fun i hi g hg =>
    (mem_reachableGoods_iff_owner_reachable hinv.alloc_eq hinv.mbb).2 ⟨i, hi, hg⟩
  have hlevel_eq_dist : ∀ i : Fin k, agentLevel W hk active A p i = augDist W active A p L i :=
    fun i => by rw [agentLevel, ← hL]
  have hlevel'_eq_dist : ∀ i : Fin k,
      agentLevel W hk active A p' i = augDist W active A p' L i := fun i => by
    rw [agentLevel, ← hL]
  -- Steps inside `RN` are identical before and after; no step enters `RN` from outside at `p'`.
  have hstep_in_iff : ∀ {u v : Fin k}, u ∈ RN → v ∈ RN →
      (AugStep W active A p' u v ↔ AugStep W active A p u v) := by
    intro u v hu hv
    constructor
    · rintro ⟨g, hg_act, hgmbb', hgbun⟩
      have hgRM : g ∈ RM := hbun_in_RM v hv hgbun
      exact ⟨g, hg_act, (hmbb_in_iff u hu g hgRM).1 hgmbb', hgbun⟩
    · rintro ⟨g, hg_act, hgmbb, hgbun⟩
      have hgRM : g ∈ RM := hbun_in_RM v hv hgbun
      exact ⟨g, hg_act, (hmbb_in_iff u hu g hgRM).2 hgmbb, hgbun⟩
  have hno_step_out_to_in : ∀ {u v : Fin k}, u ∉ RN → v ∈ RN → ¬ AugStep W active A p' u v := by
    rintro u v hu hv ⟨g, _, hgmbb', hgbun⟩
    exact hno_out_edge u hu g (hbun_in_RM v hv hgbun) hgmbb'
  -- Every walk starting in `L` at `p` remains a walk at `p'`.
  have hwalk_fwd : ∀ {r : ℕ} {s i : Fin k}, s ∈ L →
      AugWalk W active A p r s i → AugWalk W active A p' r s i := by
    intro r
    induction r with
    | zero => intro s i _ h; exact h
    | succ r ih =>
      intro s i hs ⟨w, hw, hstep⟩
      have hwRN : w ∈ RN :=
        mem_reachableAgents_iff.2 (augDist_lt_k_iff.2 ⟨r, s, hs, hw⟩)
      have hiRN : i ∈ RN :=
        mem_reachableAgents_iff.2 (augDist_lt_k_iff.2 ⟨r + 1, s, hs, w, hw, hstep⟩)
      exact ⟨w, ih hs hw, (hstep_in_iff hwRN hiRN).2 hstep⟩
  -- Every walk ending in `RN` at `p'` stays in `RN` and is already a walk at `p`.
  have hwalk_back : ∀ {r : ℕ} {s i : Fin k},
      AugWalk W active A p' r s i → i ∈ RN → AugWalk W active A p r s i := by
    intro r
    induction r with
    | zero => intro s i h _; exact h
    | succ r ih =>
      intro s i ⟨w, hw, hstep⟩ hiRN
      have hwRN : w ∈ RN := by
        by_contra hwNot
        exact hno_step_out_to_in hwNot hiRN hstep
      exact ⟨w, ih hw hwRN, (hstep_in_iff hwRN hiRN).1 hstep⟩
  -- Therefore `level(i, t) < k → level(i, t+1) = level(i, t)` (`main.tex:714`).
  have hlevel_pres : ∀ i : Fin k, agentLevel W hk active A p i < k →
      agentLevel W hk active A p' i = agentLevel W hk active A p i := by
    intro i hlt
    rw [hlevel_eq_dist i, hlevel'_eq_dist i]
    have hiRN : i ∈ RN := mem_reachableAgents_iff.2 (hlevel_eq_dist i ▸ hlt)
    apply le_antisymm
    · obtain ⟨s, hs, hw⟩ := augDist_exists_walk (hlevel_eq_dist i ▸ hlt)
      exact augDist_le_of_walk hs (hwalk_fwd hs hw)
    · have hlt' : augDist W active A p' L i < k := by
        obtain ⟨s, hs, hw⟩ := augDist_exists_walk (hlevel_eq_dist i ▸ hlt)
        exact (augDist_le_of_walk hs (hwalk_fwd hs hw)).trans_lt (hlevel_eq_dist i ▸ hlt)
      obtain ⟨s, hs, hw'⟩ := augDist_exists_walk hlt'
      exact augDist_le_of_walk hs (hwalk_back hw' hiRN)
  -- Consequence: for every `r < k`, `levelGoods p r ⊆ levelGoods p' r`.
  have hcard_le : ∀ r : Fin (k + 1), r.val < k →
      (levelGoods W hk active A p r).card ≤ (levelGoods W hk active A p' r).card := by
    intro r hr
    refine Finset.card_le_card
      (Finset.biUnion_subset_biUnion_of_subset_left A.bundle fun i hi => ?_)
    have hEq := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (hlevel_pres i (hEq.symm ▸ hr)).trans hEq⟩
  -- Case split on `β = min(β₁, min(β₂, β₃))` (`main.tex:722-728`).
  have hcases : (β : WithTop K) = beta1 W active A p L ∨
      (β : WithTop K) = beta2 W hk active A p L ∨
      (β : WithTop K) = beta3 hk A p := by
    have h1 : betaVal W hk active A p = beta1 W active A p L ∨
        betaVal W hk active A p = min (beta2 W hk active A p L) (beta3 hk A p) :=
      min_choice _ _
    rcases h1 with h1 | h23
    · exact Or.inl (hβ_val.trans h1)
    · rcases min_choice (beta2 W hk active A p L) (beta3 hk A p) with h2 | h3
      · exact Or.inr (Or.inl (hβ_val.trans (h23.trans h2)))
      · exact Or.inr (Or.inr (hβ_val.trans (h23.trans h3)))
  rcases hcases with hβ1 | hβ2 | hβ3
  · -- Case `β = β₁`: a new MBB edge `(j, g)` with `j ∈ RN`, `g ∈ active \ RM` drops `owner(g)`
    -- from level `k` to `< k`.
    let pairs := (RN ×ˢ (active \ RM)).filter fun jg => 0 < W.weight jg.1 jg.2
    have hpairs_ne : pairs.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have htop : beta1 W active A p L = ⊤ := by
        change pairs.inf _ = ⊤
        rw [hemp, Finset.inf_empty]
      exact WithTop.coe_ne_top (hβ1.trans htop)
    obtain ⟨⟨j, g⟩, hjg_mem, hjg_eq⟩ := Finset.exists_mem_eq_inf pairs hpairs_ne
      (fun jg : Fin k × Fin m =>
        ((p jg.2 * mbbRatioOn W active p jg.1 / W.weight jg.1 jg.2 : K) : WithTop K))
    have hβ_eq : β = p g * mbbRatioOn W active p j / W.weight j g :=
      WithTop.coe_injective (hβ1.trans hjg_eq)
    have hjRN : j ∈ RN := (Finset.mem_product.1 (Finset.mem_filter.1 hjg_mem).1).1
    have hg_sdiff := (Finset.mem_product.1 (Finset.mem_filter.1 hjg_mem).1).2
    have hg_act : g ∈ active := (Finset.mem_sdiff.1 hg_sdiff).1
    have hg_notRM : g ∉ RM := (Finset.mem_sdiff.1 hg_sdiff).2
    have hvg_pos : 0 < W.weight j g := (Finset.mem_filter.1 hjg_mem).2
    have hp'_g : p' g = p g := by
      dsimp only [p']; rw [priceIncreaseStep_eq_ite, ite_eq_right hg_notRM]
    have hgmbb' : g ∈ mbbSetOn W active p' j := by
      rw [mem_mbbSetOn_iff]
      refine ⟨hg_act, ?_⟩
      rw [bangPerBuck_eq_div, hp'_g, hα_in j hjRN]
      change W.weight j g / p g = mbbRatioOn W active p j / β
      rw [hβ_eq]
      have hpg_pos : 0 < p g := hinv.price_pos g hg_act
      have hαj_pos : 0 < mbbRatioOn W active p j :=
        mbbRatioOn_pos hg_act hvg_pos hpg_pos
      field_simp [hpg_pos.ne', hvg_pos.ne', hαj_pos.ne']
    obtain ⟨w, hgw⟩ := BundleAllocation.mem_allocatedGoods.1 (hinv.alloc_eq.symm ▸ hg_act)
    have hw_notRN : w ∉ RN := fun hwRN =>
      hg_notRM ((mem_reachableGoods_iff_owner_reachable hinv.alloc_eq hinv.mbb).2 ⟨w, hwRN, hgw⟩)
    have hw_lvl : agentLevel W hk active A p w = k := by
      have hge : k ≤ agentLevel W hk active A p w := by
        rw [hlevel_eq_dist w]
        exact not_lt.1 (mt mem_reachableAgents_iff.2 hw_notRN)
      exact le_antisymm (augDist_le_k W active A p {lastAgent hk} w) hge
    have hw_lvl'_lt : agentLevel W hk active A p' w < k := by
      rw [hlevel'_eq_dist w, augDist_lt_k_iff]
      obtain ⟨s, hs, hwj⟩ := augDist_exists_walk (mem_reachableAgents_iff.1 hjRN)
      exact ⟨augDist W active A p L j + 1, s, hs, j, hwalk_fwd hs hwj, g, hg_act, hgmbb', hgw⟩
    let r₀ : Fin (k + 1) := ⟨agentLevel W hk active A p' w, Nat.lt_succ_of_lt hw_lvl'_lt⟩
    have hr₀_lt : (levelGoods W hk active A p r₀).card < (levelGoods W hk active A p' r₀).card := by
      refine Finset.card_lt_card ⟨Finset.biUnion_subset_biUnion_of_subset_left A.bundle fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ i,
          (hlevel_pres i ((Finset.mem_filter.1 hi).2.symm ▸ hw_lvl'_lt)).trans
            (Finset.mem_filter.1 hi).2⟩, ?_⟩
      intro hsub
      have hg_in' : g ∈ levelGoods W hk active A p' r₀ :=
        Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, rfl⟩, hgw⟩
      obtain ⟨u, hu, hgu⟩ := Finset.mem_biUnion.1 (hsub hg_in')
      have huw : u = w := A.eq_of_mem_bundle hgu hgw
      have hu_lvl := (Finset.mem_filter.1 hu).2
      rw [huw, hw_lvl] at hu_lvl
      have : r₀.val < k := hw_lvl'_lt
      omega
    exact exists_min_lt_potential hr₀_lt (fun s hs => hcard_le s (Nat.lt_trans hs hw_lvl'_lt))
  · -- Case `β = β₂`: either some level `< k` strictly gained goods, or all levels are unchanged
    -- and `|K^t| < |K^{t+1}|`.
    by_cases hdrop : ∃ r : Fin (k + 1), r.val < k ∧
        (levelGoods W hk active A p r).card < (levelGoods W hk active A p' r).card
    · obtain ⟨r₀, hr₀_lt_k, hr₀_lt⟩ := hdrop
      exact exists_min_lt_potential hr₀_lt (fun s hs => hcard_le s (Nat.lt_trans hs hr₀_lt_k))
    · push Not at hdrop
      have heq_lt : ∀ r : Fin (k + 1), r.val < k →
          (levelGoods W hk active A p r).card = (levelGoods W hk active A p' r).card :=
        fun r hr => le_antisymm (hcard_le r hr) (hdrop r hr)
      have heq_all : (fun r => (levelGoods W hk active A p r).card) =
          (fun r => (levelGoods W hk active A p' r).card) := by
        funext r
        by_cases hr : r.val < k
        · exact heq_lt r hr
        · have hr_last : r = Fin.last k := Fin.ext (by simp; omega)
          subst hr_last
          have hsum1 := sum_card_levelGoods W hk active A p
          have hsum2 := sum_card_levelGoods W hk active A p'
          rw [Fin.sum_univ_castSucc] at hsum1 hsum2
          have hpre_eq : ∑ i : Fin k, (levelGoods W hk active A p i.castSucc).card =
              ∑ i : Fin k, (levelGoods W hk active A p' i.castSucc).card :=
            Finset.sum_congr rfl fun i _ => heq_lt i.castSucc i.isLt
          omega
      -- Show `|K^t| < |K^{t+1}|`
      let cands := RN.filter fun j => 0 < hatPrice p (A.bundle j)
      have hcands_ne : cands.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have htop : beta2 W hk active A p L = ⊤ := by
          change cands.inf _ = ⊤
          rw [hemp, Finset.inf_empty]
        exact WithTop.coe_ne_top (hβ2.trans htop)
      obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf cands hcands_ne
        (fun j : Fin k => ((maxViolation hk A p / hatPrice p (A.bundle j) : K) : WithTop K))
      have hβ_eq : β = maxViolation hk A p / hatPrice p (A.bundle j₀) :=
        WithTop.coe_injective (hβ2.trans hj₀_eq)
      have hj₀_RN : j₀ ∈ RN := (Finset.mem_filter.1 hj₀_mem).1
      have hj₀_pos : 0 < hatPrice p (A.bundle j₀) := (Finset.mem_filter.1 hj₀_mem).2
      have hj₀_notK : j₀ ∉ maxViolatorSet hk A p := fun hjK =>
        hdisj ⟨j₀, Finset.mem_inter.2 ⟨hjK, hj₀_RN⟩⟩
      have hj₀_inK' : j₀ ∈ maxViolatorSet hk A p' := by
        rw [mem_maxViolatorSet, hmax_eq]
        have hhat : hatPrice p' (A.bundle j₀) = β * hatPrice p (A.bundle j₀) := by
          rw [← hatPrice_smul hβ_pos.le]
          exact hatPrice_congr fun g hg => by
            dsimp only [p']
            rw [priceIncreaseStep_eq_ite, ite_eq_left (hbun_in_RM j₀ hj₀_RN hg)]
        rw [hhat, hβ_eq, div_mul_cancel₀ _ hj₀_pos.ne']
      refine Or.inr ⟨heq_all, Finset.card_lt_card ⟨hK_sub, fun hsub => hj₀_notK (hsub hj₀_inK')⟩⟩
  · -- Case `β = β₃`: `(A, p')` becomes `pEF1`, contradicting `hnot'`.
    exfalso
    apply hnot'
    rw [le_minSpending_iff]
    intro i
    by_cases hi : i = lastAgent hk
    · subst hi
      have hsp_pos : 0 < spending p (A.bundle (lastAgent hk)) := by
        by_contra hle
        have htop : beta3 hk A p = ⊤ := by
          change (if 0 < spending p (A.bundle (lastAgent hk)) then _ else ⊤) = ⊤
          rw [ite_eq_right hle]
        exact WithTop.coe_ne_top (hβ3.trans htop)
      have hβ_eq : β = maxViolation hk A p / spending p (A.bundle (lastAgent hk)) := by
        have h3 : beta3 hk A p =
            ((maxViolation hk A p / spending p (A.bundle (lastAgent hk)) : K) : WithTop K) := by
          change (if 0 < spending p (A.bundle (lastAgent hk)) then _ else ⊤) = _
          rw [ite_eq_left hsp_pos]
          rfl
        exact WithTop.coe_injective (hβ3.trans h3)
      have hlast_RN : lastAgent hk ∈ RN :=
        subset_reachableAgents hk (hL.symm ▸ Finset.mem_singleton_self _)
      have hsp' : spending p' (A.bundle (lastAgent hk)) =
          β * spending p (A.bundle (lastAgent hk)) := by
        rw [spending_eq_sum, spending_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        dsimp only [p']
        rw [priceIncreaseStep_eq_ite, ite_eq_left (hbun_in_RM (lastAgent hk) hlast_RN hg)]
      rw [hmax_eq, hsp', hβ_eq, div_mul_cancel₀ _ hsp_pos.ne']
    · exact hinv'.pef1_except_last i hi

/-- Strict potential increase on a transfer step (`lem:find`, `main.tex:730-771`), together with
the three explicit structural claims (`main.tex:734-738`). -/
theorem potentialLt_transferStep {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p)
    (hnot : ¬ maxViolation hk A p ≤ minSpending hk A p)
    (hne : (maxViolatorSet hk A p ∩
      reachableAgents W active A p (minSpenderSet hk A p)).Nonempty) :
    let L := minSpenderSet hk A p
    let Kset := maxViolatorSet hk A p
    let P := findShortestPath W active A p L Kset hne
    let a := transferIndexA hk A p P
    let b := transferIndexB hk A p P a
    let A' := transferStep W hk active A p
    (∀ hb : b < P.len + 1, (A'.bundle (P.agent ⟨b, hb⟩)).card =
      (A.bundle (P.agent ⟨b, hb⟩)).card + 1) ∧
    (∀ i : Fin k, ∀ hb : b < P.len + 1,
      agentLevel W hk active A p i ≤ b → i ≠ P.agent ⟨b, hb⟩ →
        (A'.bundle i).card = (A.bundle i).card) ∧
    (∀ i : Fin k, agentLevel W hk active A p i ≤ b →
      agentLevel W hk active A' p i = agentLevel W hk active A p i) ∧
    PotentialLt (potentialVec W hk active A p) (potentialVec W hk active A' p) := by
  obtain ⟨_, hL, _, _, _⟩ := cor_minSpenderSet_eq_singleton_last hinv hnot
  set L := minSpenderSet hk A p
  set Kset := maxViolatorSet hk A p
  set P := findShortestPath W active A p L Kset hne
  have hP : IsShortestAugPath W active A p L Kset P :=
    isShortestAugPath_findShortestPath W active A p L Kset hne
  set a := transferIndexA hk A p P
  set b := transferIndexB hk A p P a
  set A' := transferStep W hk active A p
  obtain ⟨hPlen_pos, ha1, hale, hba, hA'_fn, _, _⟩ := transferStep_spec hinv hnot hne
  change 0 < P.len at hPlen_pos
  change 1 ≤ a at ha1
  change a ≤ P.len at hale
  change b < a at hba
  have hA'_eq : A' = applyPathTransfer A P b a hba hale hP.agent_injective hP.good_injective
      (fun r => (hP.step_valid r).2.2) := hA'_fn hale hba
  have hbun_eq : ∀ i : Fin k, A'.bundle i = transferBundle A P b a hale i := fun i => by
    rw [hA'_eq]; rfl
  have hPlen_lt_k : P.len < k := by
    have hle := Fintype.card_le_of_injective P.agent hP.agent_injective
    simp only [Fintype.card_fin] at hle
    omega
  have hlevel_P : ∀ r : Fin (P.len + 1),
      agentLevel W hk active A p (P.agent r) = r.val := fun r => by
    rw [agentLevel, ← hL]
    exact hP.agent_level r
  -- Claim 1 (`main.tex:735`): `|x'_{i_b}| = |x_{i_b}| + 1`
  have hclaim1 : ∀ hb : b < P.len + 1,
      (A'.bundle (P.agent ⟨b, hb⟩)).card = (A.bundle (P.agent ⟨b, hb⟩)).card + 1 := by
    intro hb
    rw [hbun_eq, transferBundle_eq_match]
    have hpos : pathPos P (P.agent ⟨b, hb⟩) = some ⟨b, hb⟩ :=
      (pathPos_eq_some_iff hP.agent_injective).2 rfl
    rw [hpos]
    dsimp only
    have h1 : ¬ (b = a ∧ b < a) := by omega
    have h2 : b = b ∧ b < a := ⟨rfl, hba⟩
    rw [dite_eq_right h1, dite_eq_left h2]
    have hnot_mem : P.good ⟨b, by omega⟩ ∉ A.bundle (P.agent ⟨b, hb⟩) := fun hmem => by
      have heq := A.eq_of_mem_bundle hmem (hP.step_valid ⟨b, by omega⟩).2.2
      have hidx := congrArg Fin.val (hP.agent_injective heq)
      simp only [Fin.val_succ] at hidx
      omega
    exact Finset.card_insert_of_notMem hnot_mem
  -- Claim 2 (`main.tex:736`): bundle unchanged for every `i ≠ i_b` with `level(i, t) ≤ b`
  have hbun_unchanged : ∀ (i : Fin k) (hb : b < P.len + 1),
      agentLevel W hk active A p i ≤ b → i ≠ P.agent ⟨b, hb⟩ → A'.bundle i = A.bundle i := by
    intro i hb hle hne_b
    rw [hbun_eq, transferBundle_eq_match]
    cases hpos : pathPos P i with
    | none => rfl
    | some r =>
      have hri : P.agent r = i := (pathPos_eq_some_iff hP.agent_injective).1 hpos
      have hr_lvl : r.val ≤ b := by
        have := hlevel_P r
        rw [hri] at this
        omega
      have hr_ne_b : r.val ≠ b := fun hEq => hne_b (hri.symm.trans (congrArg P.agent (Fin.ext hEq)))
      dsimp only
      split_ifs <;> first | omega | rfl
  have hclaim2 : ∀ (i : Fin k) (hb : b < P.len + 1),
      agentLevel W hk active A p i ≤ b → i ≠ P.agent ⟨b, hb⟩ →
        (A'.bundle i).card = (A.bundle i).card := fun i hb hle hne_b =>
    congrArg Finset.card (hbun_unchanged i hb hle hne_b)
  -- Claim 3 (`main.tex:737`): `level(i, t) ≤ b → level(i, t+1) = level(i, t)` AND converse!
  have hle_fwd : ∀ (d : ℕ) (i : Fin k), agentLevel W hk active A p i = d → d ≤ b →
      agentLevel W hk active A' p i ≤ d := by
    intro d
    induction d with
    | zero =>
      intro i hi _
      have hi_eq : i = lastAgent hk := by
        have hmem := (augDist_eq_zero_iff hk).1 hi
        exact Finset.mem_singleton.1 hmem
      subst hi_eq
      exact ((augDist_eq_zero_iff hk).2 (Finset.mem_singleton_self _)).le
    | succ d ih =>
      intro i hi hd
      have hd_lt : d + 1 < k := by omega
      obtain ⟨u, hu, g, hg_act, hgmbb, hgi⟩ := augDist_exists_pred hi hd_lt
      have hg_unmov : ∀ c : Fin P.len, b ≤ c.val → c.val < a → P.good c ≠ g := by
        intro c hbc _ hEq
        have heq_agent : i = P.agent c.succ := A.eq_of_mem_bundle (hEq ▸ hgi) (hP.step_valid c).2.2
        have hlvl_i : agentLevel W hk active A p i = c.val + 1 := by
          rw [heq_agent, hlevel_P c.succ, Fin.val_succ]
        omega
      have hgi' : g ∈ A'.bundle i := by
        rw [hbun_eq]
        exact (mem_transferBundle_unmoved hale hg_unmov i).2 hgi
      have hstep' : AugStep W active A' p u i := ⟨g, hg_act, hgmbb, hgi'⟩
      have hu_le : agentLevel W hk active A' p u ≤ d := ih u hu (by omega)
      exact (augDist_le_succ_of_step hstep').trans (Nat.add_le_add_right hu_le 1)
  have hle_back : ∀ (d : ℕ) (j : Fin k), agentLevel W hk active A' p j = d → d ≤ b →
      agentLevel W hk active A p j ≤ d := by
    intro d
    induction d with
    | zero =>
      intro j hj _
      have hj_eq : j = lastAgent hk := Finset.mem_singleton.1 ((augDist_eq_zero_iff hk).1 hj)
      subst hj_eq
      exact ((augDist_eq_zero_iff hk).2 (Finset.mem_singleton_self _)).le
    | succ d ih =>
      intro j hj hd
      have hd_lt : d + 1 < k := by omega
      obtain ⟨u, hu, g, hg_act, hgmbb, hgj'⟩ := augDist_exists_pred hj hd_lt
      have hu_le : agentLevel W hk active A p u ≤ d := ih u hu (by omega)
      by_cases hmov : ∃ c : Fin P.len, b ≤ c.val ∧ c.val < a ∧ P.good c = g
      · obtain ⟨c, hbc, _, rfl⟩ := hmov
        have hstep_old : AugStep W active A p u (P.agent c.succ) :=
          ⟨P.good c, hg_act, hgmbb, (hP.step_valid c).2.2⟩
        have hc_le := augDist_le_succ_of_step (L := {lastAgent hk}) hstep_old
        have hc_eq : augDist W active A p {lastAgent hk} (P.agent c.succ) = c.val + 1 := by
          simpa [agentLevel] using hlevel_P c.succ
        change augDist W active A p {lastAgent hk} u ≤ d at hu_le
        omega
      · push Not at hmov
        have hgj : g ∈ A.bundle j := by
          rw [hbun_eq] at hgj'
          exact (mem_transferBundle_unmoved hale hmov j).1 hgj'
        exact (augDist_le_succ_of_step ⟨g, hg_act, hgmbb, hgj⟩).trans (Nat.add_le_add_right hu_le 1)
  have hclaim3 : ∀ i : Fin k, agentLevel W hk active A p i ≤ b →
      agentLevel W hk active A' p i = agentLevel W hk active A p i := fun i hle => by
    have h1 := hle_fwd _ i rfl hle
    have h2 := hle_back _ i rfl (h1.trans hle)
    exact le_antisymm h1 h2
  have hlevel_iff : ∀ (i : Fin k) (r : Fin (k + 1)), r.val ≤ b →
      (agentLevel W hk active A' p i = r.val ↔ agentLevel W hk active A p i = r.val) := by
    intro i r hr
    constructor
    · intro h'
      have h1 := hle_back _ i h' hr
      have h2 := hclaim3 i (h1.trans hr)
      omega
    · intro h
      rw [hclaim3 i (h.symm ▸ hr), h]
  -- Assemble `PotentialLt` at coordinate `r_b = ⟨b, by omega⟩`.
  have hb_lt_k1 : b < k + 1 := by omega
  have hb_lt_len1 : b < P.len + 1 := by omega
  let rb : Fin (k + 1) := ⟨b, hb_lt_k1⟩
  have hpot : PotentialLt (potentialVec W hk active A p) (potentialVec W hk active A' p) := by
    refine Or.inl ⟨rb, fun s hs => ?_, ?_⟩
    · simp only [potentialVec, card_levelGoods]
      have hs_lt_b : s.val < b := hs
      have hfilt : Finset.univ.filter (fun i : Fin k => agentLevel W hk active A p i = s.val) =
          Finset.univ.filter (fun i : Fin k => agentLevel W hk active A' p i = s.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hlevel_iff i s hs_lt_b.le).symm
      rw [← hfilt]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lvl := (Finset.mem_filter.1 hi).2
      have hi_ne : i ≠ P.agent ⟨b, hb_lt_len1⟩ := fun hEq => by
        rw [hEq, hlevel_P ⟨b, hb_lt_len1⟩] at hi_lvl
        dsimp only at hi_lvl
        omega
      exact (hclaim2 i hb_lt_len1 (by omega) hi_ne).symm
    · simp only [potentialVec, card_levelGoods]
      have hfilt : Finset.univ.filter (fun i : Fin k => agentLevel W hk active A p i = rb.val) =
          Finset.univ.filter (fun i : Fin k => agentLevel W hk active A' p i = rb.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hlevel_iff i rb le_rfl).symm
      rw [← hfilt]
      refine Finset.sum_lt_sum (fun i hi => ?_) ?_
      · have hi_lvl := (Finset.mem_filter.1 hi).2
        dsimp only [rb] at hi_lvl
        by_cases hEq : i = P.agent ⟨b, hb_lt_len1⟩
        · subst hEq
          rw [hclaim1 hb_lt_len1]
          omega
        · exact (hclaim2 i hb_lt_len1 hi_lvl.le hEq).symm.le
      · refine ⟨P.agent ⟨b, hb_lt_len1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact hlevel_P ⟨b, hb_lt_len1⟩
        · rw [hclaim1 hb_lt_len1]
          omega
  exact ⟨hclaim1, hclaim2, hclaim3, hpot⟩

/-- Any non-terminating iteration of `findSolutionStep` strictly increases `potentialVec`. -/
theorem potentialLt_findSolutionStep {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    (hnot : ¬ maxViolation hk st.1 st.2 ≤ minSpending hk st.1 st.2)
    (hnot' : ¬ maxViolation hk (findSolutionStep W hk active st).1
        (findSolutionStep W hk active st).2 ≤
      minSpending hk (findSolutionStep W hk active st).1
        (findSolutionStep W hk active st).2) :
    PotentialLt (potentialVec W hk active st.1 st.2)
      (potentialVec W hk active (findSolutionStep W hk active st).1
        (findSolutionStep W hk active st).2) := by
  rw [findSolutionStep_eq_ite] at hnot' ⊢
  rw [ite_eq_right hnot] at hnot' ⊢
  split_ifs at hnot' ⊢ with hne
  · exact (potentialLt_transferStep hinv hnot hne).2.2.2
  · exact potentialLt_priceIncreaseStep hinv hhall hnot hne hnot'

end PotentialMonotone

/-! ### Stars-and-bars bound and Lemma 4.6 (`lem:find`, `main.tex:706-773`) -/

section FindSolutionTermination

variable {k m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem multiset_count_sum_replicate {α : Type*} [DecidableEq α]
    (c : α → ℕ) (r : α) (s : Finset α) :
    Multiset.count r (∑ r' ∈ s, Multiset.replicate (c r') r') = if r ∈ s then c r else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate]
    by_cases hra : r = a
    · subst hra
      simp [ha]
    · simp [hra, Ne.symm hra]

/-- Stars-and-bars upper bound: an injective family of valid potential vectors `(c, s)` with
`∑ r : Fin (k + 1), c r = S` and `1 ≤ s ≤ k - 1` has length at most `(k - 1) * Nat.choose (S + k) k`
(`main.tex:711`). -/
theorem card_potential_states_le {N S : ℕ} {f : Fin N → (Fin (k + 1) → ℕ) × ℕ}
    (hinj : Function.Injective f)
    (hsum : ∀ t : Fin N, ∑ r : Fin (k + 1), (f t).1 r = S)
    (hlo : ∀ t : Fin N, 1 ≤ (f t).2)
    (hhi : ∀ t : Fin N, (f t).2 ≤ k - 1) :
    N ≤ (k - 1) * Nat.choose (S + k) k := by
  let g : Fin N → Sym (Fin (k + 1)) S × Fin (k - 1) := fun t =>
    (⟨∑ r : Fin (k + 1), Multiset.replicate ((f t).1 r) r, by
      simpa [Multiset.card_sum] using hsum t⟩,
     ⟨(f t).2 - 1, by have := hlo t; have := hhi t; omega⟩)
  have hginj : Function.Injective g := by
    intro t₁ t₂ hEq
    have h1 := congrArg (fun x => x.1.val) hEq
    have h2 := congrArg (fun x => x.2.val) hEq
    apply hinj
    apply Prod.ext
    · funext r
      dsimp only [g] at h1
      have hc := congrArg (Multiset.count r) h1
      simpa [multiset_count_sum_replicate] using hc
    · have := hlo t₁; have := hlo t₂
      dsimp only [g] at h2
      omega
  have hcard := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_fin, Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fin,
    Fintype.card_fin] at hcard
  have hch : Nat.choose (k + 1 + S - 1) S = Nat.choose (S + k) k := by
    rw [show k + 1 + S - 1 = S + k by omega]
    exact Nat.choose_symm_add
  rw [hch, mul_comm] at hcard
  exact hcard

/-- Standard binomial bound `C(p, q) ≤ ((p / q) * e)^q` for `1 ≤ q` (`main.tex:711`). -/
theorem choose_le_pow_mul_exp {p q : ℕ} (hq : 1 ≤ q) :
    (Nat.choose p q : ℝ) ≤ (((p : ℝ) / (q : ℝ)) * Real.exp 1) ^ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have h1 : (Nat.choose p q : ℝ) * (q.factorial : ℝ) ≤ (p : ℝ) ^ q := by
    exact_mod_cast
      (show Nat.choose p q * q.factorial ≤ p ^ q by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow p q)
  have h2 : (Nat.choose p q : ℝ) ≤ (p : ℝ) ^ q / (q.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).2 h1
  have h3 : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ Real.exp (q : ℝ) :=
    Real.pow_div_factorial_le_exp (q : ℝ) hq_pos.le q
  have hexp : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by
    rw [← Real.exp_nat_mul, mul_one]
  calc
    (Nat.choose p q : ℝ) ≤ (p : ℝ) ^ q / (q.factorial : ℝ) := h2
    _ = ((p : ℝ) / (q : ℝ)) ^ q * ((q : ℝ) ^ q / (q.factorial : ℝ)) := by
      rw [div_pow]
      field_simp [hq_pos.ne', hfac_pos.ne']
    _ ≤ ((p : ℝ) / (q : ℝ)) ^ q * (Real.exp 1) ^ q := by
      rw [← hexp]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (((p : ℝ) / (q : ℝ)) * Real.exp 1) ^ q := (mul_pow _ _ q).symm

omit [IsStrictOrderedRing K] in
/-- Fixed-point idempotence of `findSolutionStep` once `pEF1` holds. -/
theorem findSolutionStep_eq_self_of_pEF1 {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)}
    (hpef1 : maxViolation hk st.1 st.2 ≤ minSpending hk st.1 st.2) :
    findSolutionStep W hk active st = st := by
  rw [findSolutionStep_eq_ite, ite_eq_left hpef1]

omit [IsStrictOrderedRing K] in
theorem findSolutionStep_iter_eq_of_pEF1 {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂)
    (hpef1 : maxViolation hk ((findSolutionStep W hk active)^[t₁] st).1
        ((findSolutionStep W hk active)^[t₁] st).2 ≤
      minSpending hk ((findSolutionStep W hk active)^[t₁] st).1
        ((findSolutionStep W hk active)^[t₁] st).2) :
    (findSolutionStep W hk active)^[t₂] st = (findSolutionStep W hk active)^[t₁] st := by
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
    exact findSolutionStep_eq_self_of_pEF1 hpef1

/-- **Lemma 4.6 (`lem:find`, `main.tex:706-773`)**: `FindSolution` terminates with a `pEF1`
solution within at most `findSolutionFuel k m = (k - 1) * Nat.choose (m + k) k ≤
(k - 1) * (((m + k) / k) * e)^k` iterations, maintaining `StepInv` and non-decreasing prices. -/
theorem lem_findSolution_terminates {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card) :
    let res := findSolution W hk active st
    StepInv W hk active res.1 res.2 ∧
      maxViolation hk res.1 res.2 ≤ minSpending hk res.1 res.2 ∧
      (∀ g ∈ active, st.2 g ≤ res.2 g) ∧
      (findSolutionFuel k m : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * (((m + k : ℝ) / (k : ℝ)) * Real.exp 1) ^ k := by
  have hstep := stepInv_findSolutionStep_iter hinv hhall (findSolutionFuel k m)
  have hbound_real : (findSolutionFuel k m : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * (((m + k : ℝ) / (k : ℝ)) * Real.exp 1) ^ k := by
    rw [findSolutionFuel_eq_mul_choose, Nat.cast_mul]
    have hch := choose_le_pow_mul_exp (p := m + k) (q := k) hk
    push_cast at hch
    exact mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _)
  refine ⟨hstep.1, ?_, hstep.2, hbound_real⟩
  by_contra hnot_end
  set T := findSolutionFuel k m
  let stAt : ℕ → BundleAllocation k m × (Fin m → K) := fun t =>
    (findSolutionStep W hk active)^[t] st
  have hnot_all : ∀ t ≤ T, ¬ maxViolation hk (stAt t).1 (stAt t).2 ≤
      minSpending hk (stAt t).1 (stAt t).2 := fun t ht hpef1 => by
    have hEq := findSolutionStep_iter_eq_of_pEF1 ht hpef1
    exact hnot_end (by
      change maxViolation hk (stAt T).1 (stAt T).2 ≤ minSpending hk (stAt T).1 (stAt T).2
      change stAt T = stAt t at hEq
      rwa [hEq])
  let phi : Fin (T + 1) → (Fin (k + 1) → ℕ) × ℕ := fun t =>
    potentialVec W hk active (stAt t.val).1 (stAt t.val).2
  have hstep_lt : ∀ t : ℕ, t < T →
      PotentialLt (potentialVec W hk active (stAt t).1 (stAt t).2)
        (potentialVec W hk active (stAt (t + 1)).1 (stAt (t + 1)).2) := by
    intro t ht
    have hst_succ : stAt (t + 1) = findSolutionStep W hk active (stAt t) :=
      Function.iterate_succ_apply' _ t st
    rw [hst_succ]
    exact potentialLt_findSolutionStep (stepInv_findSolutionStep_iter hinv hhall t).1 hhall
      (hnot_all t ht.le) (hst_succ ▸ hnot_all (t + 1) (Nat.succ_le_of_lt ht))
  have hchain_lt : ∀ a b : Fin (T + 1), a < b → PotentialLt (phi a) (phi b) := by
    intro a b hab
    obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hab
    have haux : ∀ d : ℕ, a.val + d + 1 ≤ T →
        PotentialLt (potentialVec W hk active (stAt a.val).1 (stAt a.val).2)
          (potentialVec W hk active (stAt (a.val + d + 1)).1 (stAt (a.val + d + 1)).2) := by
      intro d
      induction d with
      | zero => intro hle; exact hstep_lt a.val (by omega)
      | succ d ih =>
        intro hle
        exact (ih (by omega)).trans (hstep_lt (a.val + d + 1) (by omega))
    have hres := haux δ (by omega)
    have hidx : a.val + δ + 1 = b.val := by omega
    simpa only [phi, hidx] using hres
  have hinj : Function.Injective phi := by
    intro a b hEq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ((hEq ▸ hchain_lt a b hlt).irrefl).elim
    · rfl
    · exact ((hEq.symm ▸ hchain_lt b a hgt).irrefl).elim
  have hsum : ∀ t : Fin (T + 1), ∑ r : Fin (k + 1), (phi t).1 r = active.card := fun t => by
    have halloc := (stepInv_findSolutionStep_iter hinv hhall t.val).1.alloc_eq
    have hs := sum_card_levelGoods W hk active (stAt t.val).1 (stAt t.val).2
    rw [halloc] at hs
    exact hs
  have hlo : ∀ t : Fin (T + 1), 1 ≤ (phi t).2 := fun t =>
    Finset.card_pos.2 (maxViolatorSet_nonempty hk (stAt t.val).1 (stAt t.val).2)
  have hhi : ∀ t : Fin (T + 1), (phi t).2 ≤ k - 1 := fun t => by
    have hinv_t := (stepInv_findSolutionStep_iter hinv hhall t.val).1
    have hnot_t := hnot_all t.val (Nat.lt_succ_iff.1 t.isLt)
    have hnotK := (cor_minSpenderSet_eq_singleton_last hinv_t hnot_t).2.2.1
    have hsub : maxViolatorSet hk (stAt t.val).1 (stAt t.val).2 ⊆
        Finset.univ.erase (lastAgent hk) := fun j hj =>
      Finset.mem_erase.2 ⟨fun hEq => hnotK (hEq ▸ hj), Finset.mem_univ j⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hcard_le := card_potential_states_le hinj hsum hlo hhi
  have hact_le_m : active.card ≤ m :=
    (Finset.card_le_univ active).trans_eq (Fintype.card_fin m)
  have hch_le : Nat.choose (active.card + k) k ≤ Nat.choose (m + k) k :=
    Nat.choose_le_choose k (Nat.add_le_add_right hact_le_m k)
  have hT_le : T + 1 ≤ T :=
    hcard_le.trans (Nat.mul_le_mul_left (k - 1) hch_le)
  omega

end FindSolutionTermination

/-! ### Correctness and iteration bound for Algorithm 1 (`thm:correctness`, `thm:termination`) -/

section MainAlgorithmResults

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Inductive invariant of Algorithm 1 (`mainAlgorithmAux W k hk`, `main.tex:655-678`):
after the first `k` outer iterations, `(x, p)` allocates exactly `activeGoods W hk` with positive
prices, satisfies `IsMBBAllocationOn`, and is `pEF1`. -/
theorem mainAlgorithmAux_spec {W : AdditiveValuation n m K}
    (hhall : SatisfiesHallCondition W) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let res := mainAlgorithmAux W k hk
      res.1.allocatedGoods = activeGoods W hk ∧
      (∀ g ∈ activeGoods W hk, 0 < res.2 g) ∧
      IsMBBAllocationOn (prefixValuation W hk) (activeGoods W hk) res.1 res.2 ∧
      (∀ hpos : 0 < k, maxViolation hpos res.1 res.2 ≤ minSpending hpos res.1 res.2)
  | 0, hk => by
    rw [mainAlgorithmAux_zero]
    refine ⟨?_, ?_, ?_, fun hpos => (lt_irrefl 0 hpos).elim⟩
    · rw [activeGoods_zero]
      ext g
      simp [BundleAllocation.mem_allocatedGoods, BundleAllocation.empty]
    · intro g hg
      rw [activeGoods_zero] at hg
      exact (Finset.notMem_empty g hg).elim
    · intro i
      exact i.elim0
  | k + 1, hk => by
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    obtain ⟨halloc, hp, hmbb, hpef1⟩ := mainAlgorithmAux_spec hhall k hk_lt.le
    rw [mainAlgorithmAux_succ]
    obtain ⟨hinv_init, _⟩ := stepInv_addAgentInit hhall hk_lt halloc hp hmbb hpef1
    obtain ⟨hinv_end, hpef1_end, _, _⟩ :=
      lem_findSolution_terminates
        (st := (addAgentBundleSafe W hk_lt (mainAlgorithmAux W k hk_lt.le).1,
                initPriceForNew W hk_lt (mainAlgorithmAux W k hk_lt.le).2))
        hinv_init (ob_hall_prefix hhall hk).2
    exact ⟨hinv_end.alloc_eq, hinv_end.price_pos, hinv_end.mbb, fun _ => hpef1_end⟩

/-- **Lemma 3.3 (`lem:price`, `main.tex:405-441`)** across outer iterations of Algorithm 1:
for all `k₁ ≤ k₂ ≤ n`, active prices stay positive and monotonically non-decreasing. -/
theorem lem_price_mainAlgorithm {W : AdditiveValuation n m K}
    (hhall : SatisfiesHallCondition W) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    (∀ g ∈ activeGoods W hk₂, 0 < (mainAlgorithmAux W k₂ hk₂).2 g) ∧
      (∀ g ∈ activeGoods W (h12.trans hk₂),
        (mainAlgorithmAux W k₁ (h12.trans hk₂)).2 g ≤ (mainAlgorithmAux W k₂ hk₂).2 g) := by
  refine ⟨(mainAlgorithmAux_spec hhall k₂ hk₂).2.1, ?_⟩
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction δ with
  | zero => intro g _; exact le_rfl
  | succ δ ih =>
    intro g hg
    have hk_lt : k₁ + δ < n := Nat.lt_of_succ_le hk₂
    have hstep_ih := ih (Nat.le_add_right k₁ δ) hk_lt.le g hg
    have hsub : activeGoods W (Nat.le_add_right k₁ (δ + 1) |>.trans hk₂) ⊆
        activeGoods W hk_lt.le := fun x hx => by
      obtain ⟨i, hi⟩ := (mem_activeGoods_iff _).1 hx
      exact (mem_activeGoods_iff _).2 ⟨Fin.castLE (Nat.le_add_right k₁ δ) i, hi⟩
    have hg_prev : g ∈ activeGoods W hk_lt.le := hsub hg
    have hg_curr : g ∈ activeGoods W hk₂ := by
      rw [activeGoods_succ W hk_lt]
      exact Finset.mem_union_left _ hg_prev
    obtain ⟨halloc, hp, hmbb, hpef1⟩ := mainAlgorithmAux_spec hhall (k₁ + δ) hk_lt.le
    obtain ⟨hinv_init, hpinit_old⟩ := stepInv_addAgentInit hhall hk_lt halloc hp hmbb hpef1
    obtain ⟨_, _, hmono_find, _⟩ :=
      lem_findSolution_terminates
        (st := (addAgentBundleSafe W hk_lt (mainAlgorithmAux W (k₁ + δ) hk_lt.le).1,
                initPriceForNew W hk_lt (mainAlgorithmAux W (k₁ + δ) hk_lt.le).2))
        hinv_init (ob_hall_prefix hhall hk₂).2
    have hEq_init : (initPriceForNew W hk_lt (mainAlgorithmAux W (k₁ + δ) hk_lt.le).2) g =
        (mainAlgorithmAux W (k₁ + δ) hk_lt.le).2 g := hpinit_old g hg_prev
    have hmono : (mainAlgorithmAux W (k₁ + δ) hk_lt.le).2 g ≤
        (mainAlgorithmAux W (k₁ + δ + 1) hk₂).2 g := by
      rw [mainAlgorithmAux_succ, ← hEq_init]
      exact hmono_find g hg_curr
    exact hstep_ih.trans hmono

/-- **Theorem 4.1 (`thm:correctness`, ordered-field version, `main.tex:538-681`)**:
for any valid Hall-condition instance `(N, M, V)` over an ordered field `K` (`0 < n`),
`mainAlgorithm W` returns a complete allocation `x` and positive price vector `p` such that
`(x, p)` is `pEF1` and `x_i ⊆ MBB_i` for every agent `i`. -/
theorem thm_correctness_field {W : AdditiveValuation n m K} (hn : 0 < n)
    (hvalid : IsValidInstance W) (hhall : SatisfiesHallCondition W) :
    let res := mainAlgorithm W
    res.1.IsComplete ∧
      (∀ g : Fin m, 0 < res.2 g) ∧
      IsPriceEnvyFree1 res.1 res.2 ∧
      IsMBBAllocation W res.1 res.2 := by
  obtain ⟨halloc, hp, hmbb, hpef1⟩ := mainAlgorithmAux_spec hhall n le_rfl
  have hact : activeGoods W le_rfl = Finset.univ := activeGoods_full hvalid
  rw [hact] at halloc hp hmbb
  have hpref : prefixValuation W le_rfl = W := by
    cases W
    rfl
  rw [hpref] at hmbb
  have hp_all : ∀ g : Fin m, 0 < (mainAlgorithm W).2 g := fun g => hp g (Finset.mem_univ g)
  have hpef1' : IsPriceEnvyFree1 (mainAlgorithm W).1 (mainAlgorithm W).2 :=
    (isPriceEnvyFree1_iff hn (mainAlgorithm W).1 (mainAlgorithm W).2
      (fun _ g _ => (hp_all g).le)).2 (hpef1 hn)
  have hcomp : (mainAlgorithm W).1.IsComplete := fun g =>
    BundleAllocation.mem_allocatedGoods.1 (halloc.symm ▸ Finset.mem_univ g)
  exact ⟨hcomp, hp_all, hpef1', hmbb⟩

/-- **Theorem 4.1 (`thm:correctness`, `main.tex:538-681`)**: for any valid real-valued additive
instance `(N, M, V)` satisfying Hall's condition (`0 < n`), Algorithm 1 returns an allocation
that is both `EF1` and `fPO` (together with positive `pEF1` MBB supporting prices). -/
theorem thm_correctness {W : AdditiveValuation n m ℝ} (hn : 0 < n)
    (hvalid : IsValidInstance W) (hhall : SatisfiesHallCondition W) :
    let res := mainAlgorithm W
    res.1.IsComplete ∧
      (∀ g : Fin m, 0 < res.2 g) ∧
      IsPriceEnvyFree1 res.1 res.2 ∧
      IsMBBAllocation W res.1 res.2 ∧
      W.toMonotoneValuation.IsEF1 res.1 ∧
      IsFractionalParetoOptimal W res.1 := by
  obtain ⟨hcomp, hp, hpef1, hmbb⟩ := thm_correctness_field hn hvalid hhall
  obtain ⟨hef1, hfpo⟩ := isEF1_and_fPO_of_pEF1_and_mbb hvalid hcomp hp hpef1 hmbb
  exact ⟨hcomp, hp, hpef1, hmbb, hef1, hfpo⟩

/-- Total number of `FindSolution` iterations budgeted across all `n` outer iterations of
Algorithm 1 (`main.tex:776-780`). -/
@[expose] def totalFindSolutionSteps (n m : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, findSolutionFuel k m

/-- **Theorem 4.5 (`thm:termination`, iteration bound, `main.tex:685-789`)**: Algorithm 1 terminates
after at most `totalFindSolutionSteps n m = ∑_{k=1}^n (k - 1) * C(m + k, k)` iterations of
`FindSolution`, bounded by `n * (n - 1) * ((m + n) / n * e)^n` (polynomial in `m` for fixed `n`).
-/
theorem thm_termination_iteration_bound {n m : ℕ} (hn : 0 < n) :
    totalFindSolutionSteps n m ≤ n * (n - 1) * Nat.choose (m + n) n ∧
      (totalFindSolutionSteps n m : ℝ) ≤
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (((m + n : ℝ) / (n : ℝ)) * Real.exp 1) ^ n := by
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      findSolutionFuel k m ≤ (n - 1) * Nat.choose (m + n) n := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
    have hch_mono : ∀ a b : ℕ, a ≤ b → Nat.choose (m + a) a ≤ Nat.choose (m + b) b := by
      intro a b hab
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction δ with
      | zero => exact le_rfl
      | succ δ ih =>
        refine ih.trans ?_
        rw [show m + (a + (δ + 1)) = (m + (a + δ)) + 1 by omega,
          show a + (δ + 1) = (a + δ) + 1 by omega, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hkn 1) (hch_mono k n hkn)
  have hnat : totalFindSolutionSteps n m ≤ n * (n - 1) * Nat.choose (m + n) n := by
    calc
      totalFindSolutionSteps n m ≤ ∑ _k ∈ Finset.Icc 1 n, (n - 1) * Nat.choose (m + n) n :=
        Finset.sum_le_sum hterm
      _ = n * ((n - 1) * Nat.choose (m + n) n) := by simp [Nat.card_Icc]
      _ = n * (n - 1) * Nat.choose (m + n) n := (mul_assoc _ _ _).symm
  refine ⟨hnat, ?_⟩
  have hcast : (totalFindSolutionSteps n m : ℝ) ≤
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (m + n) n : ℝ) := by
    exact_mod_cast hnat
  have hch := choose_le_pow_mul_exp (p := m + n) (q := n) hn
  push_cast at hch
  exact hcast.trans (mul_le_mul_of_nonneg_left hch (by positivity))

end MainAlgorithmResults

end Papers.arxiv_2411_01810
