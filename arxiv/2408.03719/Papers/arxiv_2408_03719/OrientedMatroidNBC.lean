module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Baoren Peng, Suijie Wang,
   Jinxing Yang, "Two Bijections on NBC Subsets", arXiv:2408.03719,
   https://arxiv.org/abs/2408.03719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03719.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bijection Between Acyclic Reorientations and NBC Subsets for Oriented Matroids

Formalizes Section 2 of Fu–Peng–Wang–Yang (`arXiv:2408.03719`):
- `Proposition \ref{acyclic-contraction}` (`acyclic_of_contract_singleton`): if `M / {e}` is acyclic
  and `e` is not a positive loop, then `M` is acyclic.
- Pairings `PairingDomain` ($\mathscr{N}_k$), step maps `psiStep` ($\psi_k$), and inverse step maps
  `psiStepInv` ($\psi_k^{-1}$, `Remark \ref{inverse}`).
- `Lemma \ref{lemma8}` (`psiStep_mem`), `Lemma \ref{lemma9}` (`psiStep_injOn`), and
  `Lemma \ref{lemma10}` (`psiStep_surjOn`), proving that each $\psi_k$ is a bijection.
- `Theorem \ref{Acyclic-NBC}` (`acyclicReorientationsEquivNBC`,
  `card_acyclicReorientations_eq_card_nbcSubsets`, `card_acyclicReorientationsSM_eq_nbcSubsets`).
-/

public section

namespace Papers.arxiv_2408_03719

open Set

/-! ### 1. Contraction Criterion for Acyclicity (Proposition `acyclic-contraction`) -/

section AcyclicContraction

variable {α : Type*} {M : Matroid α}

/-- A signed circuit `posOf {e}` lies in `O.circuits` iff `e` is a loop of `M`. -/
theorem posOf_singleton_mem_circuits_iff (O : M.Orientation) (e : α) :
    Matroid.SignedSet.posOf {e} ∈ O.circuits ↔ M.IsLoop e := by
  constructor
  · intro h
    rw [← Matroid.singleton_isCircuit]
    simpa using O.isCircuit_of_mem h
  · intro he
    obtain ⟨C, hC, hsupp⟩ := O.exists_mem_circuits he.isCircuit
    have hcases : C = Matroid.SignedSet.posOf {e} ∨ C = -Matroid.SignedSet.posOf {e} := by
      have he_mem : e ∈ C.supp := hsupp ▸ mem_singleton e
      rcases he_mem with hep | hen
      · refine Or.inl ?_
        ext x
        · simp only [Matroid.SignedSet.posOf_pos, mem_singleton_iff]
          exact ⟨fun hx ↦ mem_singleton_iff.mp (hsupp ▸ C.pos_subset_supp hx),
            fun h ↦ h ▸ hep⟩
        · simp only [Matroid.SignedSet.posOf_neg_set, mem_empty_iff_false, iff_false]
          intro hxn
          have hx_eq : x = e := mem_singleton_iff.mp (hsupp ▸ C.neg_subset_supp hxn)
          exact C.notMem_neg_of_mem_pos hep (hx_eq ▸ hxn)
      · refine Or.inr ?_
        ext x
        · simp only [Matroid.SignedSet.neg_posOf, Matroid.SignedSet.negOf_pos,
            mem_empty_iff_false, iff_false]
          intro hxp
          have hx_eq : x = e := mem_singleton_iff.mp (hsupp ▸ C.pos_subset_supp hxp)
          exact C.notMem_pos_of_mem_neg hen (hx_eq ▸ hxp)
        · simp only [Matroid.SignedSet.neg_posOf, Matroid.SignedSet.negOf_neg_set,
            mem_singleton_iff]
          exact ⟨fun hx ↦ mem_singleton_iff.mp (hsupp ▸ C.neg_subset_supp hx),
            fun h ↦ h ▸ hen⟩
    rcases hcases with rfl | hneg
    · exact hC
    · simpa [hneg] using O.neg_mem hC

private lemma sdiff_singleton_mem_contract_circuits [M.Finitary] (O : M.Orientation)
    {X : Matroid.SignedSet α} {e : α} (hX : X ∈ O.circuits) (he : e ∈ X.supp)
    (hne : (X.supp \ {e}).Nonempty) : X.sdiff {e} ∈ (O.contract {e}).circuits := by
  rw [Matroid.Orientation.mem_contract_circuits_iff]
  refine ⟨?_, X, hX, rfl⟩
  have hXc : M.IsCircuit X.supp := O.isCircuit_of_mem hX
  have hdep : (M.contract {e}).Dep (X.supp \ {e}) := by
    have hnot : ¬ X.supp ⊆ {e} := fun hsub ↦ by
      obtain ⟨y, hy, hyne⟩ := hne
      exact hyne (hsub hy)
    exact hXc.contract_dep_of_not_subset hnot
  obtain ⟨D, hDX, hD⟩ := hdep.exists_isCircuit_subset
  obtain ⟨Y, hY, rfl⟩ := hD.exists_isCircuit_sdiff_eq_of_contract
  have hYX : Y ⊆ X.supp := by
    intro y hy
    by_cases hye : y = e
    · exact hye ▸ he
    · exact (hDX ⟨hy, hye⟩).1
  have heq : Y = X.supp := hY.eq_of_subset_isCircuit hXc hYX
  rw [Matroid.SignedSet.supp_sdiff]
  simpa [heq] using hD

/-- **Proposition (`\ref{acyclic-contraction}`)**: If `M / {e}` is acyclic and `(posOf {e})` is
not a signed circuit of `O`, then `O` is acyclic. -/
theorem acyclic_of_contract_singleton [M.Finite] (O : M.Orientation) {e : α}
    (hnotloop : Matroid.SignedSet.posOf {e} ∉ O.circuits)
    (hacyc : IsAcyclic (O.contract {e})) : IsAcyclic O := by
  rw [isAcyclic_def] at hacyc
  by_contra hnot
  simp only [isAcyclic_def, not_forall, Classical.not_not] at hnot
  obtain ⟨Y₀, hY₀, hY₀_pos⟩ := hnot
  have hY₀_neg : Y₀.neg = ∅ := hY₀_pos
  have hY₀_c : M.IsCircuit Y₀.supp := O.isCircuit_of_mem hY₀
  have heY₀ : e ∉ Y₀.supp := by
    intro he
    by_cases hne : (Y₀.supp \ {e}).Nonempty
    · apply hacyc (Y₀.sdiff {e}) (sdiff_singleton_mem_contract_circuits O hY₀ he hne)
      ext x
      simp [hY₀_neg]
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
      have hsupp : Y₀.supp = {e} := Subset.antisymm hne (singleton_subset_iff.mpr he)
      have hEq : Y₀ = Matroid.SignedSet.posOf {e} := by
        ext x
        · rw [Matroid.SignedSet.posOf_pos, ← hsupp]
          exact ⟨fun h ↦ Y₀.pos_subset_supp h, fun h ↦ h.resolve_right (by simp [hY₀_neg])⟩
        · simp [hY₀_neg]
      exact hnotloop (hEq ▸ hY₀)
  let 𝒞₀ : Set (Matroid.SignedSet α) :=
    {Y | Y ∈ O.circuits ∧ e ∈ Y.supp ∧ Y.supp \ {e} ⊆ Y₀.supp}
  have h𝒞₀_ne : ∃ Y₁ ∈ 𝒞₀, e ∈ Y₁.neg := by
    have hdep : (M.contract {e}).Dep Y₀.supp := by
      have hsub_dep : (M.contract {e}).Dep (Y₀.supp \ {e}) :=
        hY₀_c.contract_dep_of_not_subset fun hsub ↦ by
          obtain ⟨z, hz⟩ := hY₀_c.nonempty
          have hze : z = e := mem_singleton_iff.mp (hsub hz)
          exact heY₀ (hze ▸ hz)
      rwa [(disjoint_singleton_right.mpr heY₀).sdiff_eq_left] at hsub_dep
    obtain ⟨D, hDY₀, hD⟩ := hdep.exists_isCircuit_subset
    obtain ⟨C', hC', hC'_supp⟩ := (O.contract {e}).exists_mem_circuits hD
    obtain ⟨_, Y₁, hY₁, rfl⟩ := (Matroid.Orientation.mem_contract_circuits_iff O {e}).mp hC'
    have hY₁_sub : Y₁.supp \ {e} ⊆ Y₀.supp := by
      rw [← Matroid.SignedSet.supp_sdiff, hC'_supp]
      exact hDY₀
    have heY₁ : e ∈ Y₁.supp := by
      by_contra hnot_e
      have hsub : Y₁.supp ⊆ Y₀.supp := by
        intro x hx
        exact hY₁_sub ⟨hx, fun hxe ↦ hnot_e (hxe ▸ hx)⟩
      have heq_supp : Y₁.supp = Y₀.supp :=
        (O.isCircuit_of_mem hY₁).eq_of_subset_isCircuit hY₀_c hsub
      have hdiff_eq : Y₁.sdiff {e} = Y₁ := by
        ext x
        · simp only [Matroid.SignedSet.sdiff_pos, mem_sdiff, mem_singleton_iff,
            and_iff_left_iff_imp]
          exact fun hx hxe ↦ hnot_e (hxe ▸ Y₁.pos_subset_supp hx)
        · simp only [Matroid.SignedSet.sdiff_neg_set, mem_sdiff, mem_singleton_iff,
            and_iff_left_iff_imp]
          exact fun hx hxe ↦ hnot_e (hxe ▸ Y₁.neg_subset_supp hx)
      rcases O.eq_or_eq_neg_of_supp_eq hY₀ hY₁ heq_supp.symm with h | h
      · exact hacyc (Y₁.sdiff {e}) hC' (by rw [hdiff_eq, h]; exact hY₀_pos)
      · have hnegC' : -(Y₁.sdiff {e}) ∈ (O.contract {e}).circuits :=
          (O.contract {e}).neg_mem hC'
        exact hacyc (-(Y₁.sdiff {e})) hnegC' (by rw [hdiff_eq, h, neg_neg]; exact hY₀_pos)
    rcases heY₁ with hep | hen
    · refine ⟨-Y₁, ⟨O.neg_mem hY₁, by rw [Matroid.SignedSet.supp_neg]; exact Or.inl hep,
        by simpa using hY₁_sub⟩, hep⟩
    · exact ⟨Y₁, ⟨hY₁, Or.inr hen, hY₁_sub⟩, hen⟩
  suffices ∀ n (Y : Matroid.SignedSet α), Y ∈ 𝒞₀ → e ∈ Y.neg → Y.neg.ncard = n → False by
    obtain ⟨Y₁, hY₁, heY₁⟩ := h𝒞₀_ne
    exact this Y₁.neg.ncard Y₁ hY₁ heY₁ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro Y ⟨hY, heY_supp, hY_sub⟩ heY_neg rfl
    by_cases hneg_gt : (Y.neg \ {e}).Nonempty
    · obtain ⟨f, hfY, hfe⟩ := hneg_gt
      have hfY₀ : f ∈ Y₀.pos := by
        have hf_supp : f ∈ Y.supp \ {e} := ⟨Y.neg_subset_supp hfY, hfe⟩
        exact (hY_sub hf_supp).resolve_right (by simp [hY₀_neg])
      have hne1 : Y ≠ Y₀ := fun h ↦ Y₀.notMem_neg_of_mem_pos hfY₀ (h ▸ hfY)
      have hne2 : Y ≠ -Y₀ := fun h ↦ heY₀ (by
        rw [h, Matroid.SignedSet.neg_neg_set] at heY_neg
        exact Y₀.pos_subset_supp heY_neg)
      obtain ⟨Z, hZ, hZp, hZn⟩ := O.circuit_elim hY₀ hY hne1 hne2 ⟨hfY₀, hfY⟩
      have hYp_sub : Y.pos ⊆ Y₀.pos := fun x hx ↦
        (hY_sub ⟨Y.pos_subset_supp hx, fun hxe ↦
          Y.notMem_pos_of_mem_neg heY_neg (hxe ▸ hx)⟩).resolve_right (by simp [hY₀_neg])
      have hZp_sub : Z.pos ⊆ Y₀.pos \ {f} := by
        intro x hx
        have hx' := hZp hx
        exact ⟨hx'.1.elim id (fun h ↦ hYp_sub h), hx'.2⟩
      have hZn_sub : Z.neg ⊆ Y.neg \ {f} := by
        intro x hx
        have hx' := hZn hx
        simpa [hY₀_neg] using hx'
      have heZ : e ∈ Z.supp := by
        by_contra hnot_e
        have hsub : Z.supp ⊆ Y₀.supp \ {f} := by
          intro x hx
          rcases hx with hxp | hxn
          · exact ⟨Y₀.pos_subset_supp (hZp_sub hxp).1, (hZp_sub hxp).2⟩
          · have hx_ne : x ≠ e := fun hxe ↦ hnot_e (hxe ▸ Or.inr hxn)
            exact ⟨hY_sub ⟨Y.neg_subset_supp (hZn_sub hxn).1, hx_ne⟩, (hZn_sub hxn).2⟩
        have heq_supp : Z.supp = Y₀.supp :=
          (O.isCircuit_of_mem hZ).eq_of_subset_isCircuit hY₀_c (hsub.trans sdiff_subset)
        exact (hsub (heq_supp ▸ Y₀.pos_subset_supp hfY₀)).2 rfl
      have heZp : e ∉ Z.pos := fun h ↦ heY₀ (Y₀.pos_subset_supp (hZp_sub h).1)
      have heZn : e ∈ Z.neg := heZ.resolve_left heZp
      have hZ_in : Z ∈ 𝒞₀ := ⟨hZ, heZ, by
        intro x ⟨hx, hxe⟩
        rcases hx with hxp | hxn
        · exact Y₀.pos_subset_supp (hZp_sub hxp).1
        · exact hY_sub ⟨Y.neg_subset_supp (hZn_sub hxn).1, hxe⟩⟩
      have hY_fin : Y.neg.Finite :=
        M.ground_finite.subset ((O.isCircuit_of_mem hY).subset_ground.trans' Y.neg_subset_supp)
      have hssub : Z.neg ⊂ Y.neg := ssubset_iff_subset_ne.mpr
        ⟨hZn_sub.trans sdiff_subset, fun h ↦ (hZn_sub (h ▸ hfY)).2 rfl⟩
      exact ih Z.neg.ncard (ncard_lt_ncard hssub hY_fin) Z hZ_in heZn rfl
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hneg_gt
      have hYneg_eq : Y.neg = {e} := Subset.antisymm hneg_gt (singleton_subset_iff.mpr heY_neg)
      have hYpos_ne : Y.pos.Nonempty := by
        by_contra hpe
        rw [not_nonempty_iff_eq_empty] at hpe
        have hY_eq : -Y = Matroid.SignedSet.posOf {e} := by
          ext x <;> simp [hpe, hYneg_eq]
        exact hnotloop (hY_eq ▸ O.neg_mem hY)
      have hsupp_ne : (Y.supp \ {e}).Nonempty := by
        obtain ⟨x, hx⟩ := hYpos_ne
        exact ⟨x, Y.pos_subset_supp hx, fun hxe ↦ Y.notMem_pos_of_mem_neg heY_neg (hxe ▸ hx)⟩
      apply hacyc (Y.sdiff {e}) (sdiff_singleton_mem_contract_circuits O hY heY_supp hsupp_ne)
      ext x
      simp [hYneg_eq]

/-- Corollary of `Proposition \ref{acyclic-contraction}` using `¬ M.IsLoop e`. -/
theorem acyclic_of_contract_singleton_of_not_isLoop [M.Finite] (O : M.Orientation) {e : α}
    (hnl : ¬ M.IsLoop e) (hacyc : IsAcyclic (O.contract {e})) : IsAcyclic O :=
  acyclic_of_contract_singleton O ((posOf_singleton_mem_circuits_iff O e).not.mpr hnl) hacyc

end AcyclicContraction

/-! ### 2. The Pairings `PairingDomain` and Step Maps `psiStep`, `psiStepInv` -/

section StepMaps

variable {α : Type*} [LinearOrder α] {M : Matroid α} [M.Finite]

private lemma lt_of_mem_orderPrefix_of_mem_sdiff {s : Finset α} {k : ℕ} {x y : α}
    (hx : x ∈ orderPrefix s k) (hy : y ∈ (s : Set α) \ orderPrefix s k) : x < y := by
  rw [orderPrefix_def] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  have hy_range : y ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hy.1
  obtain ⟨j, rfl⟩ := hy_range
  have hnot : ¬ j.1 < k := fun h ↦ hy.2 ⟨j, h, rfl⟩
  have hij : i < j := by
    change i.1 < j.1
    omega
  exact (s.orderEmbOfFin rfl).strictMono hij

/-- The minor `(O \ (E_k \ N)) / N` appearing in `PairingDomain` (`\mathscr{N}_k`). -/
def minorOrientation (O : M.Orientation) (s : Finset α) (k : ℕ) (N : Set α) :
    ((M.delete (orderPrefix s k \ N)).contract N).Orientation :=
  (O.delete (orderPrefix s k \ N)).contract N

lemma minorOrientation_def (O : M.Orientation) (s : Finset α) (k : ℕ) (N : Set α) :
    minorOrientation O s k N = (O.delete (orderPrefix s k \ N)).contract N := by rfl

/-- The intermediate pairing set `\mathscr{N}_k` of Section 2.2. -/
def PairingDomain (O : M.Orientation) (s : Finset α) (k : ℕ) : Set (Set α × Set α) :=
  {p | p.1 ⊆ orderPrefix s k ∧ p.2 ⊆ (s : Set α) \ orderPrefix s k ∧
    IsNBCMax M p.1 ∧ IsAcyclic ((minorOrientation O s k p.1).reorient p.2)}

@[simp] theorem mem_pairingDomain_iff {O : M.Orientation} {s : Finset α} {k : ℕ}
    {p : Set α × Set α} :
    p ∈ PairingDomain O s k ↔
      p.1 ⊆ orderPrefix s k ∧ p.2 ⊆ (s : Set α) \ orderPrefix s k ∧
        IsNBCMax M p.1 ∧ IsAcyclic ((minorOrientation O s k p.1).reorient p.2) := by
  rfl

/-- The forward Blass–Sagan step map `\psi_k : \mathscr{N}_{k-1} \to \mathscr{N}_k`. -/
noncomputable def psiStep (O : M.Orientation) (s : Finset α) {k : ℕ} (hk : k < s.card)
    (p : Set α × Set α) : Set α × Set α := by
  classical
  exact let e := orderElem s hk
  if e ∈ p.2 then (p.1, p.2 \ {e})
  else if IsAcyclic (((minorOrientation O s k p.1).reorient p.2).reorient {e}) then
    (insert e p.1, p.2)
  else (p.1, p.2)

theorem psiStep_of_mem (O : M.Orientation) (s : Finset α) {k : ℕ} (hk : k < s.card)
    (N A : Set α) (he : orderElem s hk ∈ A) :
    psiStep O s hk (N, A) = (N, A \ {orderElem s hk}) := by
  classical
  unfold psiStep
  dsimp only
  split_ifs
  rfl

theorem psiStep_of_notMem_of_acyclic (O : M.Orientation) (s : Finset α) {k : ℕ}
    (hk : k < s.card) (N A : Set α) (he : orderElem s hk ∉ A)
    (h : IsAcyclic (((minorOrientation O s k N).reorient A).reorient {orderElem s hk})) :
    psiStep O s hk (N, A) = (insert (orderElem s hk) N, A) := by
  classical
  unfold psiStep
  dsimp only
  split_ifs
  rfl

theorem psiStep_of_notMem_of_not_acyclic (O : M.Orientation) (s : Finset α) {k : ℕ}
    (hk : k < s.card) (N A : Set α) (he : orderElem s hk ∉ A)
    (h : ¬ IsAcyclic (((minorOrientation O s k N).reorient A).reorient {orderElem s hk})) :
    psiStep O s hk (N, A) = (N, A) := by
  classical
  unfold psiStep
  dsimp only
  split_ifs
  rfl

/-- The inverse step map `\psi_k^{-1} : \mathscr{N}_k \to \mathscr{N}_{k-1}`
(`Remark \ref{inverse}`). -/
noncomputable def psiStepInv (O : M.Orientation) (s : Finset α) {k : ℕ} (hk : k < s.card)
    (p : Set α × Set α) : Set α × Set α := by
  classical
  exact let e := orderElem s hk
  if e ∈ p.1 then (p.1 \ {e}, p.2)
  else if IsAcyclic (((minorOrientation O s k p.1).reorient p.2).reorient {e}) then
    (p.1, insert e p.2)
  else (p.1, p.2)

theorem psiStepInv_of_mem (O : M.Orientation) (s : Finset α) {k : ℕ} (hk : k < s.card)
    (N A : Set α) (he : orderElem s hk ∈ N) :
    psiStepInv O s hk (N, A) = (N \ {orderElem s hk}, A) := by
  classical
  unfold psiStepInv
  dsimp only
  split_ifs
  rfl

theorem psiStepInv_of_notMem_of_acyclic (O : M.Orientation) (s : Finset α) {k : ℕ}
    (hk : k < s.card) (N A : Set α) (he : orderElem s hk ∉ N)
    (h : IsAcyclic (((minorOrientation O s k N).reorient A).reorient {orderElem s hk})) :
    psiStepInv O s hk (N, A) = (N, insert (orderElem s hk) A) := by
  classical
  unfold psiStepInv
  dsimp only
  split_ifs
  rfl

theorem psiStepInv_of_notMem_of_not_acyclic (O : M.Orientation) (s : Finset α) {k : ℕ}
    (hk : k < s.card) (N A : Set α) (he : orderElem s hk ∉ N)
    (h : ¬ IsAcyclic (((minorOrientation O s k N).reorient A).reorient {orderElem s hk})) :
    psiStepInv O s hk (N, A) = (N, A) := by
  classical
  unfold psiStepInv
  dsimp only
  split_ifs
  rfl

omit [LinearOrder α] in
private lemma circuits_reorient_eq_of_circuits_eq {M₁ M₂ : Matroid α}
    {O₁ : M₁.Orientation} {O₂ : M₂.Orientation} (h : O₁.circuits = O₂.circuits) (A : Set α) :
    (O₁.reorient A).circuits = (O₂.reorient A).circuits := by
  ext C
  simp [h]

omit [LinearOrder α] in
private lemma delete_congr_contract_circuits (O : M.Orientation) {D₁ D₂ : Set α}
    (hD : D₁ = D₂) (C : Set α) :
    ((O.delete D₁).contract C).circuits = ((O.delete D₂).contract C).circuits := by
  subst hD
  rfl

omit [LinearOrder α] in
private lemma delete_union_contract_circuits (O : M.Orientation) (D X C : Set α) :
    ((O.delete (D ∪ X)).contract C).circuits =
      (((O.delete D).delete X).contract C).circuits := by
  ext C'
  simp only [Matroid.Orientation.mem_contract_circuits_iff, Matroid.delete_delete]
  rw [delete_delete_circuits O D X]

private lemma minorCircuits_insert (O : M.Orientation) (s : Finset α) {k : ℕ} (hk : k < s.card)
    {N A : Set α} (heA : orderElem s hk ∉ A) :
    ((minorOrientation O s (k + 1) (insert (orderElem s hk) N)).reorient A).circuits =
      (((minorOrientation O s k N).reorient A).contract {orderElem s hk}).circuits := by
  let e := orderElem s hk
  have he_not : e ∉ orderPrefix s k := orderElem_notMem_orderPrefix hk
  have hdiff : orderPrefix s (k + 1) \ insert e N = orderPrefix s k \ N := by
    rw [orderPrefix_succ hk]
    ext x
    simp only [mem_sdiff, mem_insert_iff]
    constructor
    · rintro ⟨rfl | hx, hxn⟩
      · exact (hxn (Or.inl rfl)).elim
      · exact ⟨hx, fun hn ↦ hxn (Or.inr hn)⟩
    · rintro ⟨hx, hxn⟩
      refine ⟨Or.inr hx, ?_⟩
      rintro (rfl | hn)
      · exact he_not hx
      · exact hxn hn
  have hdisj : Disjoint A {e} := disjoint_singleton_right.mpr heA
  rw [reorient_contract_eq _ hdisj]
  refine circuits_reorient_eq_of_circuits_eq ?_ A
  dsimp only [minorOrientation]
  rw [delete_congr_contract_circuits O hdiff (insert e N), ← union_singleton]
  exact (contract_contract_circuits (O.delete (orderPrefix s k \ N)) N {e}).symm

private lemma minorCircuits_keep (O : M.Orientation) (s : Finset α) {k : ℕ} (hk : k < s.card)
    {N A : Set α} (hN : N ⊆ orderPrefix s k) :
    ((minorOrientation O s (k + 1) N).reorient A).circuits =
      (((minorOrientation O s k N).reorient A).delete {orderElem s hk}).circuits := by
  let e := orderElem s hk
  have he_not : e ∉ orderPrefix s k := orderElem_notMem_orderPrefix hk
  have heN : e ∉ N := fun h ↦ he_not (hN h)
  have hdiff : orderPrefix s (k + 1) \ N = (orderPrefix s k \ N) ∪ {e} := by
    rw [orderPrefix_succ hk]
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hx, hxn⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨hx, hxn⟩
    · rintro (⟨hx, hxn⟩ | rfl)
      · exact ⟨Or.inr hx, hxn⟩
      · exact ⟨Or.inl rfl, heN⟩
  rw [reorient_delete_eq]
  refine circuits_reorient_eq_of_circuits_eq ?_ A
  dsimp only [minorOrientation]
  rw [delete_congr_contract_circuits O hdiff N, delete_union_contract_circuits]
  exact delete_contract_circuits_comm (O.delete (orderPrefix s k \ N))
    (disjoint_singleton_left.mpr heN)

private lemma minorCircuits_reorient_sdiff (O : M.Orientation) (s : Finset α) {k : ℕ}
    (hk : k < s.card) {N A : Set α} (hN : N ⊆ orderPrefix s k) :
    ((minorOrientation O s (k + 1) N).reorient (A \ {orderElem s hk})).circuits =
      (((minorOrientation O s k N).reorient A).delete {orderElem s hk}).circuits := by
  rw [minorCircuits_keep O s hk hN]
  ext C
  simp only [Matroid.Orientation.mem_delete_circuits_iff,
    Matroid.Orientation.mem_reorient_circuits_iff, disjoint_singleton_right]
  refine and_congr_left fun hnot ↦ ?_
  have hreor : C.reorient (A \ {orderElem s hk}) = C.reorient A := by
    apply Matroid.SignedSet.ext_apply
    intro x
    by_cases hxe : x = orderElem s hk
    · have hnot' : orderElem s hk ∉ (C.reorient (A \ {orderElem s hk})).supp := by
        simpa using hnot
      have hnot'' : orderElem s hk ∉ (C.reorient A).supp := by simpa using hnot
      rw [hxe, Matroid.SignedSet.apply_of_notMem_supp hnot',
        Matroid.SignedSet.apply_of_notMem_supp hnot'']
    · by_cases hxA : x ∈ A <;> simp [hxA, hxe]
  rw [hreor]

omit [M.Finite] in
private lemma isLoopless_minor_of_isNBCMax (s : Finset α) (hs : (s : Set α) = M.E) {k : ℕ}
    {N : Set α} (hNk : N ⊆ orderPrefix s k) (hNBC : IsNBCMax M N) :
    ((M.delete (orderPrefix s k \ N)).contract N).Loopless := by
  rw [isNBCMax_def] at hNBC
  have hN_sub : N ⊆ (M.delete (orderPrefix s k \ N)).E := by
    rw [Matroid.delete_ground]
    refine subset_sdiff.mpr ⟨hNBC.1, ?_⟩
    exact disjoint_left.mpr fun _ hx hxn ↦ hxn.2 hx
  rw [isLoopless_delete_contract_iff_isFlat hN_sub, Matroid.isFlat_iff_closure_eq]
  refine Subset.antisymm (fun x hxcl ↦ ?_)
    ((M.delete (orderPrefix s k \ N)).subset_closure N hN_sub)
  by_contra hxN
  obtain ⟨Y, hYN, hYc, hxY⟩ := (Matroid.mem_closure_iff_exists_isCircuit hxN).mp hxcl
  rw [Matroid.delete_isCircuit_iff] at hYc
  have hxE : x ∈ (s : Set α) \ orderPrefix s k := by
    have hxm : x ∈ (M.delete (orderPrefix s k \ N)).E :=
      (M.delete (orderPrefix s k \ N)).mem_ground_of_mem_closure hxcl
    rw [Matroid.delete_ground, ← hs] at hxm
    refine ⟨hxm.1, fun hxk ↦ hxm.2 ⟨hxk, hxN⟩⟩
  have hmax : IsGreatest Y x := by
    refine ⟨hxY, fun y hyY ↦ ?_⟩
    rcases hYN hyY with rfl | hyN
    · exact le_rfl
    · exact (lt_of_mem_orderPrefix_of_mem_sdiff (hNk hyN) hxE).le
  exact hNBC.2 ((isBrokenCircuitMax_def _ _).mpr ⟨Y, x, hYc.1, hmax, rfl⟩) fun y ⟨hyY, hyx⟩ ↦
    (hYN hyY).resolve_left hyx

private lemma orderElem_mem_orderPrefix_succ (s : Finset α) {k : ℕ} (hk : k < s.card) :
    orderElem s hk ∈ orderPrefix s (k + 1) := by
  rw [orderPrefix_succ hk]
  exact mem_insert _ _

/-! ### 3. Lemmas 8, 9, 10 and Remark `inverse` -/

/-- **Lemma 8 (`\ref{lemma8}`)**: `\psi_k` maps `\mathscr{N}_{k-1}` into `\mathscr{N}_k`. -/
theorem psiStep_mem (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E)
    {k : ℕ} (hk : k < s.card) {p : Set α × Set α} (hp : p ∈ PairingDomain O s k) :
    psiStep O s hk p ∈ PairingDomain O s (k + 1) := by
  classical
  rcases p with ⟨N, A⟩
  rw [mem_pairingDomain_iff] at hp ⊢
  rcases hp with ⟨hN_sub, hA_sub, hN_nbc, hO_acyc⟩
  let e := orderElem s hk
  by_cases heA : e ∈ A
  · rw [psiStep_of_mem O s hk N A heA]
    refine ⟨hN_sub.trans (orderPrefix_mono (Nat.le_succ k)), ?_, hN_nbc, ?_⟩
    · intro x ⟨hxA, hxe⟩
      have hx := hA_sub hxA
      refine ⟨hx.1, fun hxk1 ↦ ?_⟩
      rw [orderPrefix_succ hk, mem_insert_iff] at hxk1
      rcases hxk1 with rfl | hxk
      · exact hxe rfl
      · exact hx.2 hxk
    · rw [isAcyclic_def] at hO_acyc ⊢
      rw [minorCircuits_reorient_sdiff O s hk hN_sub]
      intro C hC
      exact hO_acyc C ((Matroid.Orientation.mem_delete_circuits_iff _ _).mp hC).1
  · by_cases hflip : IsAcyclic (((minorOrientation O s k N).reorient A).reorient {e})
    · rw [psiStep_of_notMem_of_acyclic O s hk N A heA hflip]
      refine ⟨insert_subset (orderElem_mem_orderPrefix_succ s hk)
          (hN_sub.trans (orderPrefix_mono (Nat.le_succ k))), ?_, ?_, ?_⟩
      · intro x hxA
        have hx := hA_sub hxA
        refine ⟨hx.1, fun hxk1 ↦ ?_⟩
        rw [orderPrefix_succ hk, mem_insert_iff] at hxk1
        rcases hxk1 with rfl | hxk
        · exact heA hxA
        · exact hx.2 hxk
      · have hN_nbc' := (isNBCMax_def M N).mp hN_nbc
        rw [isNBCMax_def]
        refine ⟨insert_subset (hs ▸ Finset.mem_coe.mpr (orderElem_mem hk)) hN_nbc'.1, ?_⟩
        intro B hB hsub
        rw [isBrokenCircuitMax_def] at hB
        obtain ⟨X, el, hX, hmax, rfl⟩ := hB
        by_cases heB : e ∈ X \ {el}
        · have hel : e < el := lt_of_le_of_ne (hmax.2 heB.1) heB.2
          have hel_not_k1 : el ∉ orderPrefix s (k + 1) := by
            intro hmem
            rw [orderPrefix_succ hk, mem_insert_iff] at hmem
            rcases hmem with rfl | hk_mem
            · exact hel.false
            · exact hel.not_gt (lt_orderElem_of_mem_orderPrefix hk hk_mem)
          have hel_not_k : el ∉ orderPrefix s k :=
            fun h ↦ hel_not_k1 (orderPrefix_mono (Nat.le_succ k) h)
          have hX_sub : X ⊆ insert el (insert e N) := by
            intro x hx
            rcases eq_or_ne x el with hxel | hne
            · rw [hxel]; exact mem_insert el _
            · exact mem_insert_of_mem el (hsub ⟨hx, hne⟩)
          have hX_disj : Disjoint X (orderPrefix s k \ N) := by
            rw [disjoint_left]
            intro x hxX hxk
            rcases hX_sub hxX with rfl | rfl | hxN
            · exact hel_not_k hxk.1
            · exact orderElem_notMem_orderPrefix hk hxk.1
            · exact hxk.2 hxN
          have hX_del : (M.delete (orderPrefix s k \ N)).IsCircuit X :=
            Matroid.delete_isCircuit_iff.mpr ⟨hX, hX_disj⟩
          let M' := (M.delete (orderPrefix s k \ N)).contract N
          let O' := (minorOrientation O s k N).reorient A
          have hM'_ll : M'.Loopless := by
            rw [Matroid.loopless_iff_forall_not_isLoop]
            intro x _ hxloop
            have hmt := acyclicReorientations_eq_empty_of_isLoop O' hxloop
            have hmem : ∅ ∈ acyclicReorientations O' := by
              rw [mem_acyclicReorientations_iff, O'.reorient_empty]
              exact ⟨empty_subset _, hO_acyc⟩
            rw [hmt] at hmem
            exact notMem_empty ∅ hmem
          have hX_diff : X \ N = {e, el} := by
            ext x
            simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨hxX, hxN⟩
              rcases hX_sub hxX with rfl | rfl | hxN'
              · exact Or.inr rfl
              · exact Or.inl rfl
              · exact (hxN hxN').elim
            · rintro (rfl | rfl)
              · exact ⟨heB.1, fun h ↦ orderElem_notMem_orderPrefix hk (hN_sub h)⟩
              · exact ⟨hmax.1, fun h ↦ hel_not_k (hN_sub h)⟩
          obtain ⟨D, hD_sub, hD⟩ := hX_del.exists_subset_contract_isCircuit
            (by rw [hX_diff]; exact insert_nonempty e {el})
          rw [hX_diff] at hD_sub
          have hD_eq : D = {e, el} := by
            refine Subset.antisymm hD_sub ?_
            intro x hx
            rcases hx with rfl | rfl
            · by_contra heD
              have hD_sub' : D ⊆ {el} := fun y hy ↦
                (hD_sub hy).resolve_left fun h ↦ heD (h ▸ hy)
              obtain ⟨z, hz⟩ := hD.nonempty
              have hDeq : D = {el} := Subset.antisymm hD_sub'
                (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hD_sub' hz)) ▸ hz))
              exact Matroid.not_isLoop M' el (Matroid.singleton_isCircuit.mp (hDeq ▸ hD))
            · by_contra helD
              have hD_sub' : D ⊆ {e} := fun y hy ↦
                (hD_sub hy).resolve_right fun h ↦ helD (h ▸ hy)
              obtain ⟨z, hz⟩ := hD.nonempty
              have hDeq : D = {e} := Subset.antisymm hD_sub'
                (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hD_sub' hz)) ▸ hz))
              exact Matroid.not_isLoop M' e (Matroid.singleton_isCircuit.mp (hDeq ▸ hD))
          obtain ⟨C, hC, hC_supp⟩ := O'.exists_mem_circuits (hD_eq ▸ hD)
          have hC_case : ∃ C' ∈ O'.circuits, C'.supp = {e, el} ∧ el ∈ C'.pos := by
            have hel_mem : el ∈ C.supp := hC_supp ▸ Or.inr rfl
            rcases hel_mem with hel_p | hel_n
            · exact ⟨C, hC, hC_supp, hel_p⟩
            · exact ⟨-C, O'.neg_mem hC, by simpa using hC_supp, hel_n⟩
          obtain ⟨C', hC', hC'_supp, hel_p⟩ := hC_case
          have he_mem : e ∈ C'.supp := hC'_supp ▸ Or.inl rfl
          rcases he_mem with hep | hen
          · rw [isAcyclic_def] at hO_acyc
            apply hO_acyc C' hC'
            ext x
            simp only [mem_empty_iff_false, iff_false]
            intro hxn
            rcases (by simpa [hC'_supp] using C'.neg_subset_supp hxn : x = e ∨ x = el) with
              rfl | rfl
            · exact C'.notMem_neg_of_mem_pos hep hxn
            · exact C'.notMem_neg_of_mem_pos hel_p hxn
          · rw [isAcyclic_def] at hflip
            apply hflip (C'.reorient {e})
              (Matroid.Orientation.mem_reorient_circuits_iff.mpr (by
                convert hC' using 1
                apply Matroid.SignedSet.ext_apply
                intro z
                by_cases hz : z = e <;> simp [hz]))
            ext x
            simp only [Matroid.SignedSet.reorient_neg_set, mem_empty_iff_false, iff_false,
              mem_union, mem_sdiff, mem_inter_iff, mem_singleton_iff]
            rintro (⟨hxn, hxe⟩ | ⟨hxp, rfl⟩)
            · rcases (by simpa [hC'_supp] using C'.neg_subset_supp hxn : x = e ∨ x = el) with
                rfl | rfl
              · exact hxe rfl
              · exact C'.notMem_neg_of_mem_pos hel_p hxn
            · exact C'.notMem_pos_of_mem_neg hen hxp
        · exact hN_nbc'.2 ((isBrokenCircuitMax_def _ _).mpr ⟨X, el, hX, hmax, rfl⟩)
            fun y hy ↦ (hsub hy).resolve_left fun h ↦ by rw [h] at hy; exact heB hy
      · rw [isAcyclic_def] at hO_acyc hflip ⊢
        rw [minorCircuits_insert O s hk heA]
        intro C' hC' hpos
        rw [Matroid.Orientation.mem_contract_circuits_iff] at hC'
        obtain ⟨_, C, hC, rfl⟩ := hC'
        have hCn_sub : C.neg ⊆ {e} := by
          intro x hx
          by_contra hxe
          have hx' : x ∈ (C.sdiff {e}).neg := ⟨hx, hxe⟩
          rw [hpos] at hx'
          exact notMem_empty x hx'
        have he_neg : e ∈ C.neg := by
          by_contra he_not
          apply hO_acyc C hC
          ext x
          simp only [mem_empty_iff_false, iff_false]
          intro hx
          have hxe := hCn_sub hx
          rw [mem_singleton_iff] at hxe
          exact he_not (hxe ▸ hx)
        apply hflip (C.reorient {e})
          (Matroid.Orientation.mem_reorient_circuits_iff.mpr (by simpa using hC))
        ext x
        simp only [Matroid.SignedSet.reorient_neg_set, mem_empty_iff_false, iff_false,
          mem_union, mem_sdiff, mem_inter_iff, mem_singleton_iff]
        rintro (⟨hxn, hxe⟩ | ⟨hxp, rfl⟩)
        · exact hxe (hCn_sub hxn)
        · exact C.notMem_pos_of_mem_neg he_neg hxp
    · rw [psiStep_of_notMem_of_not_acyclic O s hk N A heA hflip]
      refine ⟨hN_sub.trans (orderPrefix_mono (Nat.le_succ k)), ?_, hN_nbc, ?_⟩
      · intro x hxA
        have hx := hA_sub hxA
        refine ⟨hx.1, fun hxk1 ↦ ?_⟩
        rw [orderPrefix_succ hk, mem_insert_iff] at hxk1
        rcases hxk1 with rfl | hxk
        · exact heA hxA
        · exact hx.2 hxk
      · rw [isAcyclic_def] at hO_acyc ⊢
        rw [minorCircuits_keep O s hk hN_sub]
        intro C hC
        exact hO_acyc C ((Matroid.Orientation.mem_delete_circuits_iff _ _).mp hC).1

private lemma psiStep_fst_sdiff (O : M.Orientation) (s : Finset α) {k : ℕ} (hk : k < s.card)
    {N A : Set α} (heN : orderElem s hk ∉ N) :
    (psiStep O s hk (N, A)).1 \ {orderElem s hk} = N := by
  by_cases he : orderElem s hk ∈ A
  · rw [psiStep_of_mem O s hk N A he]; simp [heN]
  · by_cases hf : IsAcyclic (((minorOrientation O s k N).reorient A).reorient {orderElem s hk})
    · rw [psiStep_of_notMem_of_acyclic O s hk N A he hf]; simp [heN]
    · rw [psiStep_of_notMem_of_not_acyclic O s hk N A he hf]; simp [heN]

/-- **Lemma 9 (`\ref{lemma9}`)**: `\psi_k` is injective on `\mathscr{N}_{k-1}`. -/
theorem psiStep_injOn (O : M.Orientation) (s : Finset α) {k : ℕ} (hk : k < s.card) :
    InjOn (psiStep O s hk) (PairingDomain O s k) := by
  let e := orderElem s hk
  rintro ⟨N₁, A₁⟩ hp₁ ⟨N₂, A₂⟩ hp₂ hEq
  rw [mem_pairingDomain_iff] at hp₁ hp₂
  have heN₁ : e ∉ N₁ := fun h ↦ orderElem_notMem_orderPrefix hk (hp₁.1 h)
  have heN₂ : e ∉ N₂ := fun h ↦ orderElem_notMem_orderPrefix hk (hp₂.1 h)
  have hN_eq : N₁ = N₂ := by
    rw [← psiStep_fst_sdiff O s hk heN₁ (A := A₁),
      ← psiStep_fst_sdiff O s hk heN₂ (A := A₂), hEq]
  subst hN_eq
  by_cases h1 : e ∈ A₁ <;> by_cases h2 : e ∈ A₂
  · rw [psiStep_of_mem O s hk N₁ A₁ h1, psiStep_of_mem O s hk N₁ A₂ h2] at hEq
    have hA_eq : A₁ \ {e} = A₂ \ {e} := congrArg Prod.snd hEq
    have hA : A₁ = A₂ := by
      ext x
      by_cases hxe : x = e
      · subst hxe; exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · have := congrArg (fun S : Set α ↦ x ∈ S) hA_eq
        simpa [hxe] using this
    rw [hA]
  · exfalso
    rw [psiStep_of_mem O s hk N₁ A₁ h1] at hEq
    by_cases hflip : IsAcyclic (((minorOrientation O s k N₁).reorient A₂).reorient {e})
    · rw [psiStep_of_notMem_of_acyclic O s hk N₁ A₂ h2 hflip] at hEq
      have hm := congrArg (fun S : Set α ↦ e ∈ S) (congrArg Prod.fst hEq)
      exact heN₁ (hm.mpr (mem_insert e N₁))
    · rw [psiStep_of_notMem_of_not_acyclic O s hk N₁ A₂ h2 hflip] at hEq
      have hA_eq : A₁ \ {e} = A₂ := congrArg Prod.snd hEq
      have hA₁_ins : A₁ = insert e A₂ := by
        rw [← hA_eq, insert_sdiff_singleton, insert_eq_of_mem h1]
      have hfl : IsAcyclic (((minorOrientation O s k N₁).reorient A₂).reorient {e}) := by
        rw [reorient_reorient_eq_symmDiff]
        have hsym : symmDiff A₂ {e} = insert e A₂ := by
          ext x
          simp only [mem_symmDiff, mem_singleton_iff, mem_insert_iff]
          constructor
          · rintro (⟨hx, _⟩ | ⟨rfl, _⟩) <;> [exact Or.inr hx; exact Or.inl rfl]
          · rintro (rfl | hx)
            · exact Or.inr ⟨rfl, h2⟩
            · exact Or.inl ⟨hx, fun h ↦ h2 (h ▸ hx)⟩
        rw [hsym, ← hA₁_ins]
        exact hp₁.2.2.2
      exact hflip hfl
  · exfalso
    rw [psiStep_of_mem O s hk N₁ A₂ h2] at hEq
    by_cases hflip : IsAcyclic (((minorOrientation O s k N₁).reorient A₁).reorient {e})
    · rw [psiStep_of_notMem_of_acyclic O s hk N₁ A₁ h1 hflip] at hEq
      have hm := congrArg (fun S : Set α ↦ e ∈ S) (congrArg Prod.fst hEq)
      exact heN₁ (hm.mp (mem_insert e N₁))
    · rw [psiStep_of_notMem_of_not_acyclic O s hk N₁ A₁ h1 hflip] at hEq
      have hA_eq : A₁ = A₂ \ {e} := congrArg Prod.snd hEq
      have hA₂_ins : A₂ = insert e A₁ := by
        rw [hA_eq, insert_sdiff_singleton, insert_eq_of_mem h2]
      have hfl : IsAcyclic (((minorOrientation O s k N₁).reorient A₁).reorient {e}) := by
        rw [reorient_reorient_eq_symmDiff]
        have hsym : symmDiff A₁ {e} = insert e A₁ := by
          ext x
          simp only [mem_symmDiff, mem_singleton_iff, mem_insert_iff]
          constructor
          · rintro (⟨hx, _⟩ | ⟨rfl, _⟩) <;> [exact Or.inr hx; exact Or.inl rfl]
          · rintro (rfl | hx)
            · exact Or.inr ⟨rfl, h1⟩
            · exact Or.inl ⟨hx, fun h ↦ h1 (h ▸ hx)⟩
        rw [hsym, ← hA₂_ins]
        exact hp₂.2.2.2
      exact hflip hfl
  · by_cases hf1 : IsAcyclic (((minorOrientation O s k N₁).reorient A₁).reorient {e}) <;>
        by_cases hf2 : IsAcyclic (((minorOrientation O s k N₁).reorient A₂).reorient {e})
    · rw [psiStep_of_notMem_of_acyclic O s hk N₁ A₁ h1 hf1,
        psiStep_of_notMem_of_acyclic O s hk N₁ A₂ h2 hf2] at hEq
      have hA := congrArg Prod.snd hEq
      dsimp only at hA
      exact Prod.ext rfl hA
    · rw [psiStep_of_notMem_of_acyclic O s hk N₁ A₁ h1 hf1,
        psiStep_of_notMem_of_not_acyclic O s hk N₁ A₂ h2 hf2] at hEq
      have hm := congrArg (fun S : Set α ↦ e ∈ S) (congrArg Prod.fst hEq)
      exact False.elim (heN₁ (hm.mp (mem_insert e N₁)))
    · rw [psiStep_of_notMem_of_not_acyclic O s hk N₁ A₁ h1 hf1,
        psiStep_of_notMem_of_acyclic O s hk N₁ A₂ h2 hf2] at hEq
      have hm := congrArg (fun S : Set α ↦ e ∈ S) (congrArg Prod.fst hEq)
      exact False.elim (heN₁ (hm.mpr (mem_insert e N₁)))
    · rw [psiStep_of_notMem_of_not_acyclic O s hk N₁ A₁ h1 hf1,
        psiStep_of_notMem_of_not_acyclic O s hk N₁ A₂ h2 hf2] at hEq
      have hA := congrArg Prod.snd hEq
      dsimp only at hA
      exact Prod.ext rfl hA

/-- **Lemma 10 + Remark (`\ref{lemma10}`, `\ref{inverse}`)**: `\psi_k^{-1}` maps
`\mathscr{N}_k` into `\mathscr{N}_{k-1}` and is the right inverse of `\psi_k`. -/
theorem psiStepInv_mem_and_rightInv (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E)
    {k : ℕ} (hk : k < s.card) {q : Set α × Set α} (hq : q ∈ PairingDomain O s (k + 1)) :
    psiStepInv O s hk q ∈ PairingDomain O s k ∧ psiStep O s hk (psiStepInv O s hk q) = q := by
  classical
  rcases q with ⟨N, A⟩
  rw [mem_pairingDomain_iff] at hq
  rcases hq with ⟨hN_sub, hA_sub, hN_nbc, hO_acyc⟩
  let e := orderElem s hk
  have he_not_k : e ∉ orderPrefix s k := orderElem_notMem_orderPrefix hk
  have he_not_A : e ∉ A := fun h ↦ (hA_sub h).2 (orderElem_mem_orderPrefix_succ s hk)
  have hA_sub_k : A ⊆ (s : Set α) \ orderPrefix s k := fun x hx ↦
    ⟨(hA_sub hx).1, fun hxk ↦ (hA_sub hx).2 (orderPrefix_mono (Nat.le_succ k) hxk)⟩
  dsimp only [psiStepInv]
  split_ifs with heN hflip
  · have hN'_sub : N \ {e} ⊆ orderPrefix s k := by
      intro x ⟨hxN, hxe⟩
      have hxk1 := hN_sub hxN
      rw [orderPrefix_succ hk, mem_insert_iff] at hxk1
      exact hxk1.resolve_left hxe
    have hN'_nbc : IsNBCMax M (N \ {e}) := hN_nbc.subset sdiff_subset
    have hins : insert e (N \ {e}) = N := by
      rw [insert_sdiff_singleton, insert_eq_of_mem heN]
    let M' := (M.delete (orderPrefix s k \ (N \ {e}))).contract (N \ {e})
    let O' := (minorOrientation O s k (N \ {e})).reorient A
    have hM'_ll : M'.Loopless := isLoopless_minor_of_isNBCMax s hs hN'_sub hN'_nbc
    have hnotloop : Matroid.SignedSet.posOf {e} ∉ O'.circuits :=
      (posOf_singleton_mem_circuits_iff O' e).not.mpr (Matroid.not_isLoop M' e)
    have hnotloop_flip : Matroid.SignedSet.posOf {e} ∉ (O'.reorient {e}).circuits :=
      (posOf_singleton_mem_circuits_iff (O'.reorient {e}) e).not.mpr (Matroid.not_isLoop M' e)
    have hcon_acyc : IsAcyclic (O'.contract {e}) := by
      rw [isAcyclic_def] at hO_acyc ⊢
      have hcir := minorCircuits_insert O s hk he_not_A (N := N \ {e})
      rw [hins] at hcir
      rw [← hcir]
      exact hO_acyc
    have hcon_flip_acyc : IsAcyclic ((O'.reorient {e}).contract {e}) := by
      rw [isAcyclic_def] at hcon_acyc ⊢
      intro C hC
      apply hcon_acyc C
      rw [Matroid.Orientation.mem_contract_circuits_iff] at hC ⊢
      obtain ⟨hCs, X, hX, rfl⟩ := hC
      rw [Matroid.Orientation.mem_reorient_circuits_iff] at hX
      refine ⟨hCs, X.reorient {e}, hX, ?_⟩
      ext x
      · simp only [Matroid.SignedSet.sdiff_pos, Matroid.SignedSet.reorient_pos,
          mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
        by_cases hxe : x = e <;> simp [hxe]
      · simp only [Matroid.SignedSet.sdiff_neg_set, Matroid.SignedSet.reorient_neg_set,
          mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
        by_cases hxe : x = e <;> simp [hxe]
    have hO'_acyc : IsAcyclic O' := acyclic_of_contract_singleton O' hnotloop hcon_acyc
    have hO'_flip : IsAcyclic (O'.reorient {e}) :=
      acyclic_of_contract_singleton (O'.reorient {e}) hnotloop_flip hcon_flip_acyc
    refine ⟨?_, ?_⟩
    · rw [mem_pairingDomain_iff]
      exact ⟨hN'_sub, hA_sub_k, hN'_nbc, hO'_acyc⟩
    · rw [psiStep_of_notMem_of_acyclic O s hk (N \ {e}) A he_not_A hO'_flip, hins]
  · have hN_sub_k : N ⊆ orderPrefix s k := by
      intro x hxN
      have hxk1 := hN_sub hxN
      rw [orderPrefix_succ hk, mem_insert_iff] at hxk1
      exact hxk1.resolve_left fun h ↦ heN (h ▸ hxN)
    have hA'_sub : insert e A ⊆ (s : Set α) \ orderPrefix s k :=
      insert_subset ⟨Finset.mem_coe.mpr (orderElem_mem hk), he_not_k⟩ hA_sub_k
    have hO'_acyc : IsAcyclic ((minorOrientation O s k N).reorient (insert e A)) := by
      rwa [← isAcyclic_reorient_insert_iff _ he_not_A] at hflip
    refine ⟨?_, ?_⟩
    · rw [mem_pairingDomain_iff]
      exact ⟨hN_sub_k, hA'_sub, hN_nbc, hO'_acyc⟩
    · rw [psiStep_of_mem O s hk N (insert e A) (mem_insert e A)]
      ext1
      · rfl
      · ext x
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
          fun hx ↦ ⟨Or.inr hx, fun hxe ↦ by rw [hxe] at hx; exact he_not_A hx⟩⟩
  · have hN_sub_k : N ⊆ orderPrefix s k := by
      intro x hxN
      have hxk1 := hN_sub hxN
      rw [orderPrefix_succ hk, mem_insert_iff] at hxk1
      exact hxk1.resolve_left fun h ↦ heN (h ▸ hxN)
    let M' := (M.delete (orderPrefix s k \ N)).contract N
    let O' := (minorOrientation O s k N).reorient A
    have hM'_ll : M'.Loopless := isLoopless_minor_of_isNBCMax s hs hN_sub_k hN_nbc
    have hdel_acyc : IsAcyclic (O'.delete {e}) := by
      rw [isAcyclic_def] at hO_acyc ⊢
      rw [← minorCircuits_keep O s hk hN_sub_k]
      exact hO_acyc
    have hdel_flip_acyc : IsAcyclic ((O'.reorient {e}).delete {e}) := by
      rw [isAcyclic_def] at hdel_acyc ⊢
      rw [reorient_delete_of_subset O' Subset.rfl]
      exact hdel_acyc
    have hO'_acyc : IsAcyclic O' := by
      by_contra hnot
      simp only [isAcyclic_def, not_forall, Classical.not_not] at hnot
      obtain ⟨Z, hZ, hZ_pos⟩ := hnot
      have heZ : e ∈ Z.supp := by
        by_contra he_not
        rw [isAcyclic_def] at hdel_acyc
        exact hdel_acyc Z ((Matroid.Orientation.mem_delete_circuits_iff _ _).mpr
          ⟨hZ, disjoint_singleton_right.mpr he_not⟩) hZ_pos
      have hZ_neg : Z.neg = ∅ := hZ_pos
      have heZ_pos : e ∈ Z.pos := heZ.resolve_right (by simp [hZ_neg])
      have hZ_supp_ne : Z.supp ≠ {e} := fun h ↦
        Matroid.not_isLoop M' e (Matroid.singleton_isCircuit.mp (h ▸ O'.isCircuit_of_mem hZ))
      have hZp_ne : (Z.pos \ {e}).Nonempty := by
        by_contra hmt
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hmt
        apply hZ_supp_ne
        refine Subset.antisymm (union_subset hmt (by simp [hZ_neg])) ?_
        exact singleton_subset_iff.mpr heZ
      obtain ⟨Y, hY, hY_pos⟩ : ∃ Y ∈ (O'.reorient {e}).circuits, Y.IsPositive := by
        rw [isAcyclic_def] at hflip
        by_contra hno
        push Not at hno
        exact hflip hno
      have hY_neg : Y.neg = ∅ := hY_pos
      have heY : e ∈ Y.supp := by
        by_contra he_not
        rw [isAcyclic_def] at hdel_flip_acyc
        exact hdel_flip_acyc Y ((Matroid.Orientation.mem_delete_circuits_iff _ _).mpr
          ⟨hY, disjoint_singleton_right.mpr he_not⟩) hY_pos
      have heY_pos : e ∈ Y.pos := heY.resolve_right (by simp [hY_neg])
      let Y₁ := Z.reorient {e}
      have hY₁ : Y₁ ∈ (O'.reorient {e}).circuits :=
        Matroid.Orientation.mem_reorient_circuits_iff.mpr (by simpa [Y₁] using hZ)
      have hY₁_pos : Y₁.pos = Z.pos \ {e} := by
        simp [Y₁, hZ_neg]
      have hY₁_neg : Y₁.neg = {e} := by
        ext x
        simp only [Y₁, Matroid.SignedSet.reorient_neg_set, hZ_neg, empty_sdiff, empty_union,
          mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ heZ_pos, h⟩⟩
      have hne1 : Y₁ ≠ Y := fun h ↦
        Y.notMem_neg_of_mem_pos heY_pos (by rw [← h, hY₁_neg]; exact mem_singleton e)
      have hne2 : Y₁ ≠ -Y := fun h ↦ by
        obtain ⟨x, hx⟩ := hZp_ne
        have : x ∈ (-Y).pos := h ▸ (hY₁_pos ▸ hx)
        simp [hY_neg] at this
      obtain ⟨Y₂, hY₂, hY₂p, hY₂n⟩ :=
        (O'.reorient {e}).circuit_elim hY hY₁ hne1 hne2 ⟨heY_pos, hY₁_neg ▸ mem_singleton e⟩
      have hY₂_pos : Y₂.IsPositive := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        intro hx
        have hx' := hY₂n hx
        simp [hY_neg, hY₁_neg] at hx'
      have heY₂ : e ∉ Y₂.supp := by
        rintro (hep | hen)
        · exact (hY₂p hep).2 rfl
        · have hpn : Y₂.neg = ∅ := hY₂_pos
          rw [hpn] at hen
          exact hen
      rw [isAcyclic_def] at hdel_flip_acyc
      exact hdel_flip_acyc Y₂ ((Matroid.Orientation.mem_delete_circuits_iff _ _).mpr
        ⟨hY₂, disjoint_singleton_right.mpr heY₂⟩) hY₂_pos
    refine ⟨?_, ?_⟩
    · rw [mem_pairingDomain_iff]
      exact ⟨hN_sub_k, hA_sub_k, hN_nbc, hO'_acyc⟩
    · exact psiStep_of_notMem_of_not_acyclic O s hk N A he_not_A hflip

/-- **Lemma 10 (`\ref{lemma10}`)**: `\psi_k` maps `\mathscr{N}_{k-1}` surjectively onto
`\mathscr{N}_k`. -/
theorem psiStep_surjOn (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E)
    {k : ℕ} (hk : k < s.card) :
    SurjOn (psiStep O s hk) (PairingDomain O s k) (PairingDomain O s (k + 1)) := fun _ hq ↦
  ⟨psiStepInv O s hk _, psiStepInv_mem_and_rightInv O hs hk hq⟩

/-- **Remark (`\ref{inverse}`)**: `\psi_k^{-1}` is also the left inverse of `\psi_k` on
`\mathscr{N}_{k-1}`. -/
theorem psiStepInv_psiStep (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E)
    {k : ℕ} (hk : k < s.card) {p : Set α × Set α} (hp : p ∈ PairingDomain O s k) :
    psiStepInv O s hk (psiStep O s hk p) = p := by
  have hp1 := psiStep_mem O hs hk hp
  obtain ⟨hmem, hr⟩ := psiStepInv_mem_and_rightInv O hs hk hp1
  exact psiStep_injOn O s hk hmem hp hr

end StepMaps

/-! ### 3. Main Bijection and Theorem `Acyclic-NBC` -/

section MainTheorem

variable {α : Type*} [LinearOrder α] {M : Matroid α} [M.Finite]

/-- Single-step equivalence `\mathscr{N}_k \simeq \mathscr{N}_{k+1}` induced by `\psi_{k+1}`. -/
noncomputable def psiStepEquiv (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E)
    {k : ℕ} (hk : k < s.card) :
    PairingDomain O s k ≃ PairingDomain O s (k + 1) where
  toFun p := ⟨psiStep O s hk p.1, psiStep_mem O hs hk p.2⟩
  invFun q := ⟨psiStepInv O s hk q.1, (psiStepInv_mem_and_rightInv O hs hk q.2).1⟩
  left_inv p := Subtype.ext (psiStepInv_psiStep O hs hk p.2)
  right_inv q := Subtype.ext (psiStepInv_mem_and_rightInv O hs hk q.2).2

/-- Prefix equivalence `\mathscr{N}_0 \simeq \mathscr{N}_k` for `k ≤ s.card`. -/
noncomputable def psiPrefixEquiv (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E) :
    ∀ k : ℕ, k ≤ s.card → (PairingDomain O s 0 ≃ PairingDomain O s k)
  | 0, _ => Equiv.refl _
  | k + 1, hk =>
    (psiPrefixEquiv O hs k (Nat.le_of_succ_le hk)).trans (psiStepEquiv O hs hk)

omit [LinearOrder α] in
private lemma circuits_delete_empty_contract_empty (O : M.Orientation) :
    ((O.delete ∅).contract ∅).circuits = O.circuits := by
  ext C
  simp only [Matroid.Orientation.mem_contract_circuits_iff,
    Matroid.Orientation.mem_delete_circuits_iff, Matroid.contract_empty, Matroid.delete_empty,
    Matroid.SignedSet.sdiff_empty]
  exact ⟨fun ⟨_, C', hC', hEq⟩ ↦ hEq ▸ hC'.1,
    fun hC ↦ ⟨O.isCircuit_of_mem hC, C, ⟨hC, disjoint_bot_right⟩, rfl⟩⟩

private lemma circuits_minorOrientation_zero (O : M.Orientation) (s : Finset α) :
    (minorOrientation O s 0 ∅).circuits = O.circuits := by
  dsimp only [minorOrientation]
  have hD : orderPrefix s 0 \ ∅ = ∅ := by rw [orderPrefix_zero, sdiff_empty]
  rw [delete_congr_contract_circuits O hD ∅]
  exact circuits_delete_empty_contract_empty O

/-- Equivalence between `acyclicReorientations O` and `\mathscr{N}_0` (for loopless `M`). -/
noncomputable def acyclicEquivPairingZero (O : M.Orientation) {s : Finset α}
    (hs : (s : Set α) = M.E) [M.Loopless] :
    acyclicReorientations O ≃ PairingDomain O s 0 where
  toFun A := ⟨(∅, A.1), by
    rcases A with ⟨A, hA_mem⟩
    rw [mem_acyclicReorientations_iff] at hA_mem
    rcases hA_mem with ⟨hAE, hA⟩
    rw [mem_pairingDomain_iff]
    refine ⟨by rw [orderPrefix_zero], by
      rw [orderPrefix_zero, hs, sdiff_empty]; exact hAE,
      isNBCMax_empty_iff_loopless.mpr ‹M.Loopless›, ?_⟩
    rw [isAcyclic_def] at hA ⊢
    rw [circuits_reorient_eq_of_circuits_eq (circuits_minorOrientation_zero O s) A]
    exact hA⟩
  invFun p := ⟨p.1.2, by
    have hp := p.2
    rw [mem_pairingDomain_iff] at hp
    rw [mem_acyclicReorientations_iff]
    have hp1_sub : p.1.1 ⊆ ∅ := by
      have h1 := hp.1
      rwa [orderPrefix_zero] at h1
    have hp1 : p.1.1 = ∅ := subset_empty_iff.mp hp1_sub
    refine ⟨by
      have h2 := hp.2.1
      rwa [orderPrefix_zero, hs, sdiff_empty] at h2, ?_⟩
    have hO := hp.2.2.2
    have hcir : ((minorOrientation O s 0 p.1.1).reorient p.1.2).circuits =
        (O.reorient p.1.2).circuits := by
      have hm : (minorOrientation O s 0 p.1.1).circuits = O.circuits := by
        dsimp only [minorOrientation]
        have hD : orderPrefix s 0 \ p.1.1 = ∅ := by rw [orderPrefix_zero, empty_sdiff]
        rw [delete_congr_contract_circuits O hD p.1.1,
          show p.1.1 = ∅ from hp1]
        exact circuits_delete_empty_contract_empty O
      exact circuits_reorient_eq_of_circuits_eq hm p.1.2
    rw [isAcyclic_def] at hO ⊢
    rwa [← hcir]⟩
  left_inv A := Subtype.ext rfl
  right_inv p := Subtype.ext <| by
    have hp := p.2
    rw [mem_pairingDomain_iff] at hp
    have hp1_sub : p.1.1 ⊆ ∅ := by
      have h1 := hp.1
      rwa [orderPrefix_zero] at h1
    have hp1 : p.1.1 = ∅ := subset_empty_iff.mp hp1_sub
    exact Prod.ext hp1.symm rfl

/-- Equivalence between `\mathscr{N}_m` and `nbcSubsets M`. -/
noncomputable def pairingCardEquivNBC (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E) :
    PairingDomain O s s.card ≃ nbcSubsets M where
  toFun p := ⟨p.1.1, by
    have hp := p.2
    rw [mem_pairingDomain_iff] at hp
    rw [mem_nbcSubsets_iff]
    exact hp.2.2.1⟩
  invFun N := ⟨(N.1, ∅), by
    have hN := N.2
    rw [mem_nbcSubsets_iff] at hN
    have hN' := (isNBCMax_def M N.1).mp hN
    rw [mem_pairingDomain_iff]
    refine ⟨by rw [orderPrefix_card, hs]; exact hN'.1,
      by rw [orderPrefix_card, Set.sdiff_self],
      hN, ?_⟩
    rw [isAcyclic_def]
    intro C hC
    have hC_supp := ((minorOrientation O s s.card N.1).reorient ∅).isCircuit_of_mem hC
    have hmt : ((M.delete (orderPrefix s s.card \ N.1)).contract N.1).E = ∅ := by
      rw [Matroid.contract_ground, Matroid.delete_ground, orderPrefix_card, hs]
      ext x
      simp only [mem_sdiff, mem_empty_iff_false, iff_false]
      tauto
    have hCsub : C.supp ⊆ ∅ := hmt ▸ hC_supp.subset_ground
    exact absurd (subset_empty_iff.mp hCsub) hC_supp.nonempty.ne_empty⟩
  left_inv p := Subtype.ext <| by
    have hp := p.2
    rw [mem_pairingDomain_iff] at hp
    have hp2_sub : p.1.2 ⊆ ∅ := by
      have h2 := hp.2.1
      rwa [orderPrefix_card, Set.sdiff_self] at h2
    have hp2 : p.1.2 = ∅ := subset_empty_iff.mp hp2_sub
    exact Prod.ext rfl hp2.symm
  right_inv N := Subtype.ext rfl

omit [M.Finite] in
private lemma isEmpty_of_not_loopless (O : M.Orientation) (hll : ¬ M.Loopless) :
    IsEmpty (acyclicReorientations O) ∧ IsEmpty (nbcSubsets M) := by
  rw [Matroid.loopless_iff_forall_not_isLoop] at hll
  push Not at hll
  obtain ⟨e, _, he_loop⟩ := hll
  exact ⟨⟨fun ⟨A, hA⟩ ↦ by
      rw [acyclicReorientations_eq_empty_of_isLoop O he_loop] at hA
      exact notMem_empty A hA⟩,
    ⟨fun ⟨N, hN⟩ ↦ by
      rw [nbcSubsets_eq_empty_of_isLoop he_loop] at hN
      exact notMem_empty N hN⟩⟩

/-- Explicit bijection from `acyclicReorientations O` to `nbcSubsets M`
(`Theorem \ref{Acyclic-NBC}`), without assuming `M` is loopless. -/
noncomputable def acyclicReorientationsEquivNBC (O : M.Orientation) :
    acyclicReorientations O ≃ nbcSubsets M := by
  by_cases hll : M.Loopless
  · let s := M.ground_finite.toFinset
    have hs : (s : Set α) = M.E := M.ground_finite.coe_toFinset
    exact (acyclicEquivPairingZero O hs).trans
      ((psiPrefixEquiv O hs s.card le_rfl).trans (pairingCardEquivNBC O hs))
  · have hmt := isEmpty_of_not_loopless O hll
    have := hmt.1
    have := hmt.2
    exact Equiv.equivOfIsEmpty _ _

@[simp] theorem psiStepEquiv_apply (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E)
    {k : ℕ} (hk : k < s.card) (p : PairingDomain O s k) :
    (psiStepEquiv O hs hk p).1 = psiStep O s hk p.1 := by rfl

@[simp] theorem psiStepEquiv_symm_apply (O : M.Orientation) {s : Finset α}
    (hs : (s : Set α) = M.E) {k : ℕ} (hk : k < s.card) (q : PairingDomain O s (k + 1)) :
    ((psiStepEquiv O hs hk).symm q).1 = psiStepInv O s hk q.1 := by rfl

@[simp] theorem psiPrefixEquiv_zero (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E)
    (h0 : 0 ≤ s.card) (p : PairingDomain O s 0) :
    psiPrefixEquiv O hs 0 h0 p = p := by rfl

@[simp] theorem psiPrefixEquiv_succ (O : M.Orientation) {s : Finset α} (hs : (s : Set α) = M.E)
    {k : ℕ} (hk : k + 1 ≤ s.card) (p : PairingDomain O s 0) :
    psiPrefixEquiv O hs (k + 1) hk p =
      psiStepEquiv O hs hk (psiPrefixEquiv O hs k (Nat.le_of_succ_le hk) p) := by rfl

@[simp] theorem acyclicEquivPairingZero_apply (O : M.Orientation) {s : Finset α}
    (hs : (s : Set α) = M.E) [M.Loopless] (A : acyclicReorientations O) :
    (acyclicEquivPairingZero O hs A).1 = (∅, A.1) := by rfl

@[simp] theorem pairingCardEquivNBC_apply (O : M.Orientation) {s : Finset α}
    (hs : (s : Set α) = M.E) (p : PairingDomain O s s.card) :
    (pairingCardEquivNBC O hs p).1 = p.1.1 := by rfl

theorem acyclicReorientationsEquivNBC_apply_of_loopless (O : M.Orientation) [M.Loopless]
    (A : acyclicReorientations O) :
    acyclicReorientationsEquivNBC O A =
      pairingCardEquivNBC O M.ground_finite.coe_toFinset
        (psiPrefixEquiv O M.ground_finite.coe_toFinset M.ground_finite.toFinset.card le_rfl
          (acyclicEquivPairingZero O M.ground_finite.coe_toFinset A)) := by
  classical
  unfold acyclicReorientationsEquivNBC
  dsimp only
  split_ifs
  rfl

/-- **Theorem (`\ref{Acyclic-NBC}`, Las Vergnas 1980 / Fu–Peng–Wang–Yang)**:
`|A(\mathcal{M})| = |\mathrm{NBC}(\underline{\mathcal{M}})|` for any finite oriented matroid
`O : M.Orientation`. -/
theorem card_acyclicReorientations_eq_card_nbcSubsets (O : M.Orientation) :
    Nat.card (acyclicReorientations O) = Nat.card (nbcSubsets M) :=
  Nat.card_congr (acyclicReorientationsEquivNBC O)

/-- Set-cardinality formulation of `Theorem \ref{Acyclic-NBC}`. -/
theorem ncard_acyclicReorientations_eq_ncard_nbcSubsets (O : M.Orientation) :
    (acyclicReorientations O).ncard = (nbcSubsets M).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact card_acyclicReorientations_eq_card_nbcSubsets O

/-- Formulation of `Theorem \ref{Acyclic-NBC}` directly on `OrientedMatroid.SignedMatroid α`. -/
theorem card_acyclicReorientationsSM_eq_nbcSubsets (ℳ : OrientedMatroid.SignedMatroid α) :
    Nat.card (acyclicReorientationsSM ℳ) = Nat.card (nbcSubsets ℳ.toMatroid) := by
  rw [acyclicReorientationsSM_eq]
  have := ℳ.instFiniteToMatroid
  exact card_acyclicReorientations_eq_card_nbcSubsets (toMatroidOrientation ℳ)

end MainTheorem

end Papers.arxiv_2408_03719
