module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.Algorithm

/-!
# Linear-Time Dynamic Programming Characterization of `FLCA(M, f)`

Pure mathematical specification and correctness proof for the linear-time two-pass (bottom-up
counting, top-down budget propagation) dynamic programming formulation of Algorithm `A`
(`main.tex:195, 390`). This module provides the clean semantic contract implemented on the
Word RAM in `Papers.arxiv_2411_11049.LinearWordRAM`.

## Main definitions

* `Papers.arxiv_2411_11049.dpHasM`: whether `M ∩ V(T_v)` is nonempty.
* `Papers.arxiv_2411_11049.dpActiveCnt`: number of children `c` of `v` with `dpHasM c`.
* `Papers.arxiv_2411_11049.dpBudget`, `Papers.arxiv_2411_11049.dpPass`: top-down fault
  budget reaching `v` and forwarded to active children of `v`.
* `Papers.arxiv_2411_11049.dpEmits`: predicate selecting vertices emitted by the linear-time
  top-down pass.

## Main results

* `Papers.arxiv_2411_11049.dpHasM_iff`: bottom-up recurrence for `dpHasM`.
* `Papers.arxiv_2411_11049.dpEmits_iff_mem_algFLCA`: exact equivalence
  `dpEmits hT s M f v ↔ v ∈ algFLCA hT s M hM f` for every `f ≥ 1`.
* `Papers.arxiv_2411_11049.algFLCA_eq_of_card_le`: saturation identity
  `FLCA(M, f) = FLCA(M, |M|)` for `f ≥ |M|`.
-/

public section

namespace Papers.arxiv_2411_11049

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- Saturation of `FLCA(M, f)` for `f ≥ |M|`: increasing `f` beyond `|M|` does not change the
output of Algorithm `A`. -/
theorem algFLCA_eq_of_card_le (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : M.card ≤ f) :
    algFLCA hT s M hM f = algFLCA hT s M hM M.card := by
  classical
  induction hm : M.card using Nat.strong_induction_on generalizing M f with
  | ind k ih =>
    subst hm
    set ℓ := lca hT s M hM
    by_cases hℓ : ℓ ∈ M
    · rw [algFLCA_of_lca_mem hT s hM f hℓ, algFLCA_of_lca_mem hT s hM M.card hℓ]
    · set U := activeChildren hT s M ℓ
      have hdisj : Set.PairwiseDisjoint (U : Set V) (fun u ↦ sectorPart hT s M u) := by
        intro u₁ hu₁ u₂ hu₂ hne
        exact disjoint_sectorPart_of_isChild_ne hT
          ((mem_activeChildren_iff hT s).mp hu₁).1
          ((mem_activeChildren_iff hT s).mp hu₂).1 hne M
      have hsum : ∑ u ∈ U, (sectorPart hT s M u).card = M.card := by
        rw [← Finset.card_biUnion hdisj, biUnion_sectorPart_activeChildren hT s hM hℓ]
      have hU_le_M : U.card ≤ M.card := by
        calc
          U.card = ∑ _u ∈ U, 1 := by simp
          _ ≤ ∑ u ∈ U, (sectorPart hT s M u).card :=
            Finset.sum_le_sum fun u hu ↦
              Finset.card_pos.mpr ((mem_activeChildren_iff hT s).mp hu).2
          _ = M.card := hsum
      have hU_le_f : U.card ≤ f := hU_le_M.trans hf
      rw [algFLCA_recurse hT s hM f hℓ hU_le_f, algFLCA_recurse hT s hM M.card hℓ hU_le_M]
      refine Finset.biUnion_congr rfl fun u _ ↦ ?_
      have hne : (sectorPart hT s M u.1).Nonempty := ((mem_activeChildren_iff hT s).mp u.2).2
      have hlt : (sectorPart hT s M u.1).card < M.card :=
        card_sectorPart_lt_of_mem_activeChildren hT s hM hℓ u.2
      have hpart_le : (sectorPart hT s M u.1).card + (U.card - 1) ≤ M.card := by
        have hsplit := Finset.add_sum_erase U (fun w ↦ (sectorPart hT s M w).card) u.2
        have herase : U.card - 1 ≤ ∑ w ∈ U.erase u.1, (sectorPart hT s M w).card := by
          calc
            U.card - 1 = (U.erase u.1).card := (Finset.card_erase_of_mem u.2).symm
            _ = ∑ _w ∈ U.erase u.1, 1 := by simp
            _ ≤ ∑ w ∈ U.erase u.1, (sectorPart hT s M w).card :=
              Finset.sum_le_sum fun w hw ↦
                Finset.card_pos.mpr ((mem_activeChildren_iff hT s).mp
                  (Finset.mem_of_mem_erase hw)).2
        omega
      have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
      have hle1 : (sectorPart hT s M u.1).card ≤ f - U.card + 1 := by omega
      have hle2 : (sectorPart hT s M u.1).card ≤ M.card - U.card + 1 := by omega
      rw [ih _ hlt hne hle1 rfl, ih _ hlt hne hle2 rfl]

/-- Bottom-up indicator: whether the subtree `T_v` contains at least one marked vertex. -/
def dpHasM (hT : T.IsTree) (s : V) (M : Finset V) (v : V) : Prop :=
  (sectorPart hT s M v).Nonempty

/-- Bottom-up count: number of children `c` of `v` whose subtree contains a marked vertex. -/
noncomputable def dpActiveCnt (hT : T.IsTree) (s : V) (M : Finset V) (v : V) : ℕ :=
  (activeChildren hT s M v).card

/-- Bottom-up recurrence for `dpHasM`: `v`'s subtree intersects `M` iff `v ∈ M` or at least one
child of `v` is active. -/
theorem dpHasM_iff (hT : T.IsTree) (s : V) (M : Finset V) (v : V) :
    dpHasM hT s M v ↔ v ∈ M ∨ 0 < dpActiveCnt hT s M v := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hwM, hvw⟩ := (mem_sectorPart_iff hT s).mp hw
    by_cases hwv : w = v
    · exact Or.inl (hwv ▸ hwM)
    · right
      have hsp := childToward_spec hT hvw hwv
      exact Finset.card_pos.mpr ⟨childToward hT s v w,
        (mem_activeChildren_iff hT s).mpr ⟨hsp.1, w, (mem_sectorPart_iff hT s).mpr ⟨hwM, hsp.2⟩⟩⟩
  · rintro (hvM | hpos)
    · exact ⟨v, (mem_sectorPart_iff hT s).mpr ⟨hvM, hT.isAncestor_refl s v⟩⟩
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      obtain ⟨hvc, w, hw⟩ := (mem_activeChildren_iff hT s).mp hc
      obtain ⟨hwM, hcw⟩ := (mem_sectorPart_iff hT s).mp hw
      exact ⟨w, (mem_sectorPart_iff hT s).mpr ⟨hwM, hT.isAncestor_trans hvc.isAncestor hcw⟩⟩

/-- Transition function mapping a vertex's incoming budget `b` to the budget passed to each of
its active children. -/
noncomputable def dpPassStep (hT : T.IsTree) (s : V) (M : Finset V) (v : V) (b : ℕ) : ℕ := by
  classical
  exact
    if b = 0 then 0
    else if v ∈ M then 0
    else if dpActiveCnt hT s M v = 1 then b
    else if b < dpActiveCnt hT s M v then 0
    else b - (dpActiveCnt hT s M v - 1)

/-- Top-down fault budget reaching vertex `v` in the linear-time pass, defined by recursion on
root distance `T.vertexLength s v`. -/
noncomputable def dpBudget (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) (v : V) : ℕ := by
  classical
  exact
    if hv : v = s then f
    else if dpHasM hT s M v then
      have hlt : T.vertexLength s (hT.treeParent s v) < T.vertexLength s v := by
        have := hT.vertexLength_treeParent_add_one hv
        omega
      dpPassStep hT s M (hT.treeParent s v) (dpBudget hT s M f (hT.treeParent s v))
    else 0
termination_by T.vertexLength s v

/-- Budget passed by `v` down to each of its active children. -/
noncomputable def dpPass (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) (v : V) : ℕ :=
  dpPassStep hT s M v (dpBudget hT s M f v)

/-- Emission predicate of the linear-time top-down pass: `v` is emitted iff it receives positive
budget and either `v ∈ M` or `v` is a branching node (`dpActiveCnt v ≠ 1`) whose active child
count exceeds its budget. -/
def dpEmits (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) (v : V) : Prop :=
  0 < dpBudget hT s M f v ∧
    (v ∈ M ∨ (dpActiveCnt hT s M v ≠ 1 ∧ dpBudget hT s M f v < dpActiveCnt hT s M v))

/-- Semantic characterization of `dpHasM`: `v`'s subtree contains a vertex of `M`. -/
theorem dpHasM_iff_exists_mem (hT : T.IsTree) (s : V) (M : Finset V) (v : V) :
    dpHasM hT s M v ↔ ∃ m ∈ M, hT.IsAncestor s v m := by
  simp only [dpHasM, Finset.Nonempty, mem_sectorPart_iff]

/-- Active children of `v` are precisely children `c` satisfying `dpHasM`. -/
theorem mem_activeChildren_iff_dpHasM (hT : T.IsTree) (s : V) {M : Finset V} {v c : V} :
    c ∈ activeChildren hT s M v ↔ hT.IsChild s v c ∧ dpHasM hT s M c := by
  exact mem_activeChildren_iff hT s

/-- Cardinality of `activeChildren` equals `dpActiveCnt`. -/
theorem card_activeChildren (hT : T.IsTree) (s : V) (M : Finset V) (v : V) :
    (activeChildren hT s M v).card = dpActiveCnt hT s M v := by
  rfl

/-- Characterization of `dpEmits`. -/
theorem dpEmits_iff (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) (v : V) :
    dpEmits hT s M f v ↔
      0 < dpBudget hT s M f v ∧
        (v ∈ M ∨ (dpActiveCnt hT s M v ≠ 1 ∧ dpBudget hT s M f v < dpActiveCnt hT s M v)) := by
  exact Iff.rfl

/-- `dpPass` is `0` whenever the incoming budget is `0`. -/
theorem dpPass_eq_zero_of_budget_zero (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) {v : V}
    (hb : dpBudget hT s M f v = 0) : dpPass hT s M f v = 0 := by
  simp [dpPass, dpPassStep, hb]

/-- `dpPass` is `0` at every marked vertex `v ∈ M`. -/
theorem dpPass_eq_zero_of_mem (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) {v : V}
    (hv : v ∈ M) : dpPass hT s M f v = 0 := by
  simp [dpPass, dpPassStep, hv]

/-- `dpPass` forwards the full budget at an unmarked vertex with a unique active child. -/
theorem dpPass_eq_budget_of_activeCnt_one (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) {v : V}
    (hv : v ∉ M) (hc : dpActiveCnt hT s M v = 1) :
    dpPass hT s M f v = dpBudget hT s M f v := by
  unfold dpPass dpPassStep
  by_cases hb : dpBudget hT s M f v = 0 <;> simp [hb, hv, hc]

/-- `dpPass` is `0` at an unmarked branching vertex whose budget is below its active child count. -/
theorem dpPass_eq_zero_of_budget_lt (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) {v : V}
    (hv : v ∉ M) (hc : dpActiveCnt hT s M v ≠ 1)
    (hlt : dpBudget hT s M f v < dpActiveCnt hT s M v) : dpPass hT s M f v = 0 := by
  unfold dpPass dpPassStep
  by_cases hb : dpBudget hT s M f v = 0 <;> simp [hb, hv, hc, hlt]

/-- `dpPass` decrements the budget by `dpActiveCnt - 1` at an unmarked branching vertex with
sufficient budget. -/
theorem dpPass_eq_sub (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) {v : V}
    (hb : dpBudget hT s M f v ≠ 0) (hv : v ∉ M) (hc : dpActiveCnt hT s M v ≠ 1)
    (hge : dpActiveCnt hT s M v ≤ dpBudget hT s M f v) :
    dpPass hT s M f v = dpBudget hT s M f v - (dpActiveCnt hT s M v - 1) := by
  unfold dpPass dpPassStep
  have hnotlt : ¬ dpBudget hT s M f v < dpActiveCnt hT s M v := Nat.not_lt.mpr hge
  simp [hb, hv, hc, hnotlt]

/-- `dpPass` never exceeds the incoming budget `dpBudget`. -/
theorem dpPass_le_budget (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) (v : V) :
    dpPass hT s M f v ≤ dpBudget hT s M f v := by
  unfold dpPass dpPassStep
  split_ifs <;> omega

/-- Budget at the root equals `f`. -/
@[simp]
theorem dpBudget_root (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) :
    dpBudget hT s M f s = f := by
  rw [dpBudget]
  simp

/-- Budget at any non-root vertex `v` equals `dpPass (treeParent s v)` if `dpHasM v`, else `0`. -/
theorem dpBudget_ne_root (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) {v : V} (hv : v ≠ s) :
    dpBudget hT s M f v =
      @ite ℕ (dpHasM hT s M v) (Classical.propDecidable _)
        (dpPass hT s M f (hT.treeParent s v)) 0 := by
  rw [dpBudget]
  simp [hv, dpPass]

/-- Budget at a child `c` of `u` when `dpHasM c` holds. -/
theorem dpBudget_of_isChild_of_hasM (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ)
    {u c : V} (huc : hT.IsChild s u c) (hhas : dpHasM hT s M c) :
    dpBudget hT s M f c = dpPass hT s M f u := by
  rw [dpBudget_ne_root hT s M f huc.ne_root, hT.isAncestor_treeParent_of_isChild huc]
  simp only [hhas, ↓reduceIte]

/-- Budget at a non-root vertex `v` with `¬ dpHasM v` is `0`. -/
theorem dpBudget_eq_zero_of_not_hasM (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ)
    {v : V} (hv : v ≠ s) (hnot : ¬ dpHasM hT s M v) :
    dpBudget hT s M f v = 0 := by
  rw [dpBudget_ne_root hT s M f hv]
  simp only [hnot, ↓reduceIte]

/-- Zero budget at `u` propagates to zero budget across every descendant of `u`. -/
theorem dpBudget_eq_zero_of_isAncestor (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ)
    {u x : V} (hux : hT.IsAncestor s u x) (hu0 : dpBudget hT s M f u = 0) :
    dpBudget hT s M f x = 0 := by
  suffices ∀ d (x : V), T.vertexLength s x = d → hT.IsAncestor s u x →
      dpBudget hT s M f x = 0 from this (T.vertexLength s x) x rfl hux
  intro d
  induction d with
  | zero =>
    intro x hlen hux'
    have hxs : x = s := (hT.vertexLength_eq_zero_iff (o := s)).mp hlen
    subst hxs
    have hus : u = x := (hT.isAncestor_root_iff (o := x)).mp hux'
    subst hus
    exact hu0
  | succ k ih =>
    intro x hlen hux'
    by_cases hxu : x = u
    · subst hxu; exact hu0
    · have hxs : x ≠ s := by
        intro h; subst h; rw [vertexLength_self] at hlen; omega
      have hpar_anc : hT.IsAncestor s u (hT.treeParent s x) := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxs).mp hux' with rfl | h
        · exact (hxu rfl).elim
        · exact h
      have hpar_len : T.vertexLength s (hT.treeParent s x) = k := by
        have := hT.vertexLength_treeParent_add_one hxs; omega
      have hpar0 : dpBudget hT s M f (hT.treeParent s x) = 0 := ih _ hpar_len hpar_anc
      rw [dpBudget_ne_root hT s M f hxs]
      split_ifs
      · simp [dpPass, dpPassStep, hpar0]
      · rfl

/-- Zero `dpPass` at `u` prevents emission at every strict descendant of `u`. -/
theorem not_dpEmits_of_dpPass_zero (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ)
    {u x : V} (hux : hT.IsAncestor s u x) (hne : x ≠ u) (hpass0 : dpPass hT s M f u = 0) :
    ¬ dpEmits hT s M f x := by
  have hsp := childToward_spec hT hux hne
  set c := childToward hT s u x
  have hc0 : dpBudget hT s M f c = 0 := by
    by_cases hhas : dpHasM hT s M c
    · rw [dpBudget_of_isChild_of_hasM hT s M f hsp.1 hhas, hpass0]
    · exact dpBudget_eq_zero_of_not_hasM hT s M f hsp.1.ne_root hhas
  intro hem
  have hx0 := dpBudget_eq_zero_of_isAncestor hT s M f hsp.2 hc0
  have hpos := hem.1
  omega

private lemma algFLCA_congr {hT : T.IsTree} {s : V} {M₁ M₂ : Finset V}
    {h₁ : M₁.Nonempty} {h₂ : M₂.Nonempty} {f₁ f₂ : ℕ} (hM : M₁ = M₂) (hf : f₁ = f₂) :
    algFLCA hT s M₁ h₁ f₁ = algFLCA hT s M₂ h₂ f₂ := by
  subst hM hf
  rfl

private lemma dpEmits_sector_eq_algFLCA (hT : T.IsTree) (s : V) (M : Finset V) (f : ℕ) :
    ∀ (b : ℕ), 1 ≤ b →
    ∀ (k : ℕ) (v : V) (hv : dpHasM hT s M v),
      dpBudget hT s M f v = b →
      T.vertexLength s (lca hT s (sectorPart hT s M v) hv) - T.vertexLength s v = k →
      ∀ x : V, hT.IsAncestor s v x →
        (dpEmits hT s M f x ↔ x ∈ algFLCA hT s (sectorPart hT s M v) hv b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ihb =>
    intro hb k
    induction k with
    | zero =>
      intro v hv hbud hdiff x hvx
      set Mv := sectorPart hT s M v
      set ℓ := lca hT s Mv hv
      have hv_anc_ℓ : hT.IsAncestor s v ℓ :=
        isAncestor_lca_of_forall hT s hv fun w hw ↦ ((mem_sectorPart_iff hT s).mp hw).2
      have hlen_le : T.vertexLength s v ≤ T.vertexLength s ℓ :=
        hT.vertexLength_le_of_isAncestor hv_anc_ℓ
      have hv_eq_ℓ : v = ℓ := by
        by_contra hne
        have hlt := hT.vertexLength_lt_of_isAncestor_ne hv_anc_ℓ hne
        omega
      have hact_eq : activeChildren hT s M v = activeChildren hT s Mv v := by
        ext c
        simp only [mem_activeChildren_iff]
        refine and_congr_right fun hvc ↦ ?_
        have hsec_eq : sectorPart hT s Mv c = sectorPart hT s M c := by
          ext w
          simp only [Mv, mem_sectorPart_iff]
          exact ⟨fun ⟨⟨hwM, _⟩, hcw⟩ ↦ ⟨hwM, hcw⟩,
            fun ⟨hwM, hcw⟩ ↦ ⟨⟨hwM, hT.isAncestor_trans hvc.isAncestor hcw⟩, hcw⟩⟩
        rw [hsec_eq]
      have hv_mem_iff : v ∈ M ↔ ℓ ∈ Mv := by
        rw [← hv_eq_ℓ, mem_sectorPart_iff]
        exact ⟨fun h ↦ ⟨h, hT.isAncestor_refl s v⟩, fun h ↦ h.1⟩
      by_cases hvM : v ∈ M
      · have hℓM : ℓ ∈ Mv := hv_mem_iff.mp hvM
        rw [algFLCA_of_lca_mem hT s hv b hℓM]
        change dpEmits hT s M f x ↔ x ∈ ({ℓ} : Finset V)
        rw [← hv_eq_ℓ, Finset.mem_singleton]
        by_cases hxv : x = v
        · subst hxv
          exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by omega, Or.inl hvM⟩⟩
        · have hpass0 : dpPass hT s M f v = 0 := by
            simp [dpPass, dpPassStep, hbud, hvM]
          exact ⟨fun hem ↦ (not_dpEmits_of_dpPass_zero hT s M f hvx hxv hpass0 hem).elim,
            fun h ↦ (hxv h).elim⟩
      · have hℓnot : ℓ ∉ Mv := fun h ↦ hvM (hv_mem_iff.mpr h)
        have h2 : 2 ≤ dpActiveCnt hT s M v := by
          rw [dpActiveCnt, hact_eq, hv_eq_ℓ]
          exact two_le_card_activeChildren_of_lca_not_mem hT s hv hℓnot
        by_cases hd : b < dpActiveCnt hT s M v
        · have hd' : b < (activeChildren hT s Mv ℓ).card := by
            rwa [dpActiveCnt, hact_eq, hv_eq_ℓ] at hd
          rw [algFLCA_of_lt_card hT s hv b hℓnot hd']
          change dpEmits hT s M f x ↔ x ∈ ({ℓ} : Finset V)
          rw [← hv_eq_ℓ, Finset.mem_singleton]
          by_cases hxv : x = v
          · subst hxv
            exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩⟩
          · have hpass0 : dpPass hT s M f v = 0 := by
              have hne0 : b ≠ 0 := by omega
              have hne1 : dpActiveCnt hT s M v ≠ 1 := by omega
              simp [dpPass, dpPassStep, hbud, hne0, hvM, hne1, hd]
            exact ⟨fun hem ↦ (not_dpEmits_of_dpPass_zero hT s M f hvx hxv hpass0 hem).elim,
              fun h ↦ (hxv h).elim⟩
        · have hle : dpActiveCnt hT s M v ≤ b := not_lt.mp hd
          have hle' : (activeChildren hT s Mv ℓ).card ≤ b := by
            rwa [dpActiveCnt, hact_eq, hv_eq_ℓ] at hle
          have h2' : 2 ≤ (activeChildren hT s Mv ℓ).card := by
            rwa [dpActiveCnt, hact_eq, hv_eq_ℓ] at h2
          have hpass : dpPass hT s M f v = b - (dpActiveCnt hT s M v - 1) := by
            have hne0 : b ≠ 0 := by omega
            have hne1 : dpActiveCnt hT s M v ≠ 1 := by omega
            simp [dpPass, dpPassStep, hbud, hne0, hvM, hne1, hd]
          have hnot_v : ¬ dpEmits hT s M f v := by
            rintro ⟨_, hvM' | ⟨_, hlt⟩⟩
            · exact hvM hvM'
            · omega
          classical
          rw [algFLCA_recurse hT s hv b hℓnot hle']
          by_cases hxv : x = v
          · subst hxv
            refine ⟨fun hem ↦ (hnot_v hem).elim, fun hmem ↦ ?_⟩
            obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hmem
            have huc : hT.IsChild s x u.1 := by
              have hu' : hT.IsChild s ℓ u.1 := ((mem_activeChildren_iff hT s).mp u.2).1
              rwa [← hv_eq_ℓ] at hu'
            have hux := mem_sector_of_mem_algFLCA hT s _ _
              (fun w hw ↦ ((mem_sectorPart_iff hT s).mp hw).2) hxu
            exact (hT.notMem_sector_of_isChild huc ((hT.mem_sector_iff (o := s)).mpr hux)).elim
          · have hsp := childToward_spec hT hvx hxv
            set c := childToward hT s v x
            have hsec_eq : sectorPart hT s Mv c = sectorPart hT s M c := by
              ext w
              simp only [Mv, mem_sectorPart_iff]
              exact ⟨fun ⟨⟨hwM, _⟩, hcw⟩ ↦ ⟨hwM, hcw⟩,
                fun ⟨hwM, hcw⟩ ↦ ⟨⟨hwM, hT.isAncestor_trans hsp.1.isAncestor hcw⟩, hcw⟩⟩
            by_cases hc_has : dpHasM hT s M c
            · have hc_mem : c ∈ activeChildren hT s Mv ℓ := by
                rw [← hv_eq_ℓ, ← hact_eq, mem_activeChildren_iff]
                exact ⟨hsp.1, hc_has⟩
              have hbud_c : dpBudget hT s M f c = b - (activeChildren hT s Mv ℓ).card + 1 := by
                rw [dpBudget_of_isChild_of_hasM hT s M f hsp.1 hc_has, hpass, dpActiveCnt, hact_eq,
                  hv_eq_ℓ]
                omega
              have hb'_lt : b - (activeChildren hT s Mv ℓ).card + 1 < b := by omega
              have hb'_pos : 1 ≤ b - (activeChildren hT s Mv ℓ).card + 1 := by omega
              have hih_c := ihb (b - (activeChildren hT s Mv ℓ).card + 1) hb'_lt hb'_pos
                (T.vertexLength s (lca hT s (sectorPart hT s M c) hc_has) - T.vertexLength s c)
                c hc_has hbud_c rfl x hsp.2
              have halg_c :
                  algFLCA hT s (sectorPart hT s Mv c) (((mem_activeChildren_iff hT s).mp hc_mem).2)
                    (b - (activeChildren hT s Mv ℓ).card + 1) =
                  algFLCA hT s (sectorPart hT s M c) hc_has
                    (b - (activeChildren hT s Mv ℓ).card + 1) :=
                algFLCA_congr hsec_eq rfl
              rw [hih_c, Finset.mem_biUnion]
              constructor
              · intro hx_in
                refine ⟨⟨c, hc_mem⟩, Finset.mem_attach _ _, ?_⟩
                rwa [halg_c]
              · rintro ⟨u, _, hxu⟩
                have huc : hT.IsChild s v u.1 := by
                  have hu' : hT.IsChild s ℓ u.1 := ((mem_activeChildren_iff hT s).mp u.2).1
                  rwa [← hv_eq_ℓ] at hu'
                have hux := mem_sector_of_mem_algFLCA hT s _ _
                  (fun w hw ↦ ((mem_sectorPart_iff hT s).mp hw).2) hxu
                have hcu : u.1 = c := (childToward_eq_of_isChild hT huc hux).symm
                have hsub : u = ⟨c, hc_mem⟩ := Subtype.ext hcu
                subst hsub
                rwa [halg_c] at hxu
            · have hc0 : dpBudget hT s M f c = 0 :=
                dpBudget_eq_zero_of_not_hasM hT s M f hsp.1.ne_root hc_has
              have hx0 : dpBudget hT s M f x = 0 :=
                dpBudget_eq_zero_of_isAncestor hT s M f hsp.2 hc0
              refine ⟨fun hem ↦ by have := hem.1; omega, fun hmem ↦ ?_⟩
              obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hmem
              have huc : hT.IsChild s v u.1 := by
                have hu' : hT.IsChild s ℓ u.1 := ((mem_activeChildren_iff hT s).mp u.2).1
                rwa [← hv_eq_ℓ] at hu'
              have hux := mem_sector_of_mem_algFLCA hT s _ _
                (fun w hw ↦ ((mem_sectorPart_iff hT s).mp hw).2) hxu
              have hcu : u.1 = c := (childToward_eq_of_isChild hT huc hux).symm
              have hne_u : (sectorPart hT s Mv u.1).Nonempty :=
                ((mem_activeChildren_iff hT s).mp u.2).2
              rw [hcu, hsec_eq] at hne_u
              exact (hc_has hne_u).elim
    | succ k' ihk =>
      intro v hv hbud hdiff x hvx
      set Mv := sectorPart hT s M v
      set ℓ := lca hT s Mv hv
      have hv_anc_ℓ : hT.IsAncestor s v ℓ :=
        isAncestor_lca_of_forall hT s hv fun w hw ↦ ((mem_sectorPart_iff hT s).mp hw).2
      have hℓ_ne_v : ℓ ≠ v := by
        intro h; rw [h, Nat.sub_self] at hdiff; omega
      have hspℓ := childToward_spec hT hv_anc_ℓ hℓ_ne_v
      set c := childToward hT s v ℓ
      have hv_not_M : v ∉ M := by
        intro hvM
        have hvMv : v ∈ Mv := (mem_sectorPart_iff hT s).mpr ⟨hvM, hT.isAncestor_refl s v⟩
        have hℓv : hT.IsAncestor s ℓ v := lca_isAncestor hT s hv hvMv
        exact hℓ_ne_v (hT.isAncestor_antisymm hℓv hv_anc_ℓ)
      have hsec_eq : sectorPart hT s M c = Mv := by
        ext w
        simp only [Mv, mem_sectorPart_iff]
        constructor
        · rintro ⟨hwM, hcw⟩
          exact ⟨hwM, hT.isAncestor_trans hspℓ.1.isAncestor hcw⟩
        · rintro ⟨hwM, hvw⟩
          have hwMv : w ∈ Mv := (mem_sectorPart_iff hT s).mpr ⟨hwM, hvw⟩
          exact ⟨hwM, hT.isAncestor_trans hspℓ.2 (lca_isAncestor hT s hv hwMv)⟩
      have hact_eq : activeChildren hT s M v = {c} := by
        ext u
        rw [mem_activeChildren_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hvu, w, hw⟩
          obtain ⟨hwM, huw⟩ := (mem_sectorPart_iff hT s).mp hw
          have hwMv : w ∈ Mv := (mem_sectorPart_iff hT s).mpr
            ⟨hwM, hT.isAncestor_trans hvu.isAncestor huw⟩
          have hcw : hT.IsAncestor s c w :=
            hT.isAncestor_trans hspℓ.2 (lca_isAncestor hT s hv hwMv)
          by_contra huc
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hvu hspℓ.1 huc)
            ((hT.mem_sector_iff (o := s)).mpr huw) ((hT.mem_sector_iff (o := s)).mpr hcw)
        · rintro rfl
          exact ⟨hspℓ.1, hsec_eq.symm ▸ hv⟩
      have hcnt1 : dpActiveCnt hT s M v = 1 := by
        rw [dpActiveCnt, hact_eq, Finset.card_singleton]
      have hpass : dpPass hT s M f v = b := by
        have hne0 : b ≠ 0 := by omega
        simp [dpPass, dpPassStep, hbud, hne0, hv_not_M, hcnt1]
      have hnot_v : ¬ dpEmits hT s M f v := by
        rintro ⟨_, hvM' | ⟨hne1, _⟩⟩
        · exact hv_not_M hvM'
        · exact hne1 hcnt1
      have hc_has : dpHasM hT s M c := by
        change (sectorPart hT s M c).Nonempty
        rw [hsec_eq]
        exact hv
      have hbud_c : dpBudget hT s M f c = b := by
        rw [dpBudget_of_isChild_of_hasM hT s M f hspℓ.1 hc_has, hpass]
      have hlen_c : T.vertexLength s c = T.vertexLength s v + 1 := hspℓ.1.vertexLength_eq
      have hdiff_c : T.vertexLength s (lca hT s (sectorPart hT s M c) hc_has) -
          T.vertexLength s c = k' := by
        have hlca_eq : lca hT s (sectorPart hT s M c) hc_has = ℓ := by
          congr 1
        rw [hlca_eq, hlen_c]
        omega
      by_cases hxv : x = v
      · subst hxv
        refine ⟨fun hem ↦ (hnot_v hem).elim, fun hmem ↦ ?_⟩
        have hℓx := isAncestor_lca_of_mem_algFLCA hT s hv b hmem
        exact (hℓ_ne_v (hT.isAncestor_antisymm hℓx hv_anc_ℓ)).elim
      · have hspx := childToward_spec hT hvx hxv
        set c' := childToward hT s v x
        by_cases hc' : c' = c
        · have hcx : hT.IsAncestor s c x := hc' ▸ hspx.2
          have hih := ihk c hc_has hbud_c hdiff_c x hcx
          have halg_eq : algFLCA hT s (sectorPart hT s M c) hc_has b =
              algFLCA hT s (sectorPart hT s M v) hv b := algFLCA_congr hsec_eq rfl
          rwa [halg_eq] at hih
        · have hc'_not_has : ¬ dpHasM hT s M c' := by
            intro hhas'
            have hmem' : c' ∈ activeChildren hT s M v :=
              (mem_activeChildren_iff hT s).mpr ⟨hspx.1, hhas'⟩
            rw [hact_eq, Finset.mem_singleton] at hmem'
            exact hc' hmem'
          have hc'0 : dpBudget hT s M f c' = 0 :=
            dpBudget_eq_zero_of_not_hasM hT s M f hspx.1.ne_root hc'_not_has
          have hx0 : dpBudget hT s M f x = 0 :=
            dpBudget_eq_zero_of_isAncestor hT s M f hspx.2 hc'0
          refine ⟨fun hem ↦ by have := hem.1; omega, fun hmem ↦ ?_⟩
          have hcx : hT.IsAncestor s c x :=
            hT.isAncestor_trans hspℓ.2 (isAncestor_lca_of_mem_algFLCA hT s hv b hmem)
          exact (Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hspx.1 hspℓ.1 hc')
            ((hT.mem_sector_iff (o := s)).mpr hspx.2) ((hT.mem_sector_iff (o := s)).mpr hcx)).elim

/-- Exact correctness of the linear-time two-pass dynamic programming formulation (`main.tex:195,
390`): for every `f ≥ 1` and every vertex `v`, `dpEmits hT s M f v ↔ v ∈ algFLCA hT s M hM f`. -/
theorem dpEmits_iff_mem_algFLCA (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : 1 ≤ f) (v : V) :
    dpEmits hT s M f v ↔ v ∈ algFLCA hT s M hM f := by
  have hsec : sectorPart hT s M s = M := by
    ext w
    simp [mem_sectorPart_iff]
  have hs_has : dpHasM hT s M s := by
    change (sectorPart hT s M s).Nonempty
    rw [hsec]
    exact hM
  have h := dpEmits_sector_eq_algFLCA hT s M f f hf
    (T.vertexLength s (lca hT s (sectorPart hT s M s) hs_has) - T.vertexLength s s)
    s hs_has (dpBudget_root hT s M f) rfl v (hT.isAncestor_root s v)
  have halg_eq : algFLCA hT s (sectorPart hT s M s) hs_has f = algFLCA hT s M hM f :=
    algFLCA_congr hsec rfl
  rwa [halg_eq] at h

end Papers.arxiv_2411_11049
