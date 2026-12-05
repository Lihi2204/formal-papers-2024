module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Danilov, "Sequential choice
   functions and stability problems", arXiv:2401.00748 (v1), https://arxiv.org/abs/2401.00748v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_00748/README.md.
-/

public import Papers.arxiv_2401_00748.BipartiteLattice
public import Papers.arxiv_2401_00748.Disaggregation

/-!
# Counterexamples, Weak-Order Lattice Phenomena, and Sharpness Examples

This module formalizes the diagram examples, counterexamples, and hypothesis-sharpness results on
sequential choice functions, weak-order bipartite stability lattices, simultaneous two-sided
cloning, and firm-side disaggregation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00748.WeakFirm`, `Papers.arxiv_2401_00748.WeakWorker`,
  `Papers.arxiv_2401_00748.WeakContract`, `Papers.arxiv_2401_00748.weakOrderProblem`,
  `Papers.arxiv_2401_00748.weakOrderProblem_isStable_iff`: the seven-contract bipartite stability
  problem with weak-order (total-preorder) preferences and the exact classification of its four
  stable contract systems `weakTopSystem`, `weakBotSystem`, `weakLeftSystem`, and `weakRightSystem`.
* `Papers.arxiv_2401_00748.isLUB_weakLeftSystem_weakRightSystem`,
  `Papers.arxiv_2401_00748.not_weakTopContracts_subset_union`,
  `Papers.arxiv_2401_00748.weakTopContracts_ne_firmJoinContracts`: under weak-order preferences,
  `weakTopSystem` is the firm-Blair join of `weakLeftSystem` and `weakRightSystem`, yet contains the
  contract `d` outside `weakLeftContracts ∪ weakRightContracts` and differs from `firmJoinContracts`
  on their union.
* `Papers.arxiv_2401_00748.TwoContract`, `Papers.arxiv_2401_00748.twoQuotaProblem`,
  `Papers.arxiv_2401_00748.simulCloneProblem`,
  `Papers.arxiv_2401_00748.not_isStable_image_simulCloneProj`: two-agent, two-contract quota-`2`
  counterexample showing simultaneous cloning of firms and workers destroys projection stability.
* `Papers.arxiv_2401_00748.NonQuotFirm`, `Papers.arxiv_2401_00748.NonQuotWorker`,
  `Papers.arxiv_2401_00748.NonQuotContract`, `Papers.arxiv_2401_00748.firmNonQuotableProblem`,
  `Papers.arxiv_2401_00748.firmNonQuotableDisagg`,
  `Papers.arxiv_2401_00748.not_isQuotable_modifiedFirmAvatar`,
  `Papers.arxiv_2401_00748.not_isSequential_modifiedFirmAvatar`: disaggregating a sequential
  worker of quota `2` can turn a sequential firm of quota `2` into a modified firm avatar whose
  fiber-integrated Plott choice function is neither quotable (for any quota) nor sequential.
* `Papers.arxiv_2401_00748.ChoiceFunction.cyChoice`,
  `Papers.arxiv_2401_00748.ChoiceFunction.exists_isPlott_isQuotable_not_isSequential`: explicit
  six-element Chambers–Yenmez Plott choice function that is `2`-quotable yet not sequential.

## Source correspondence

* Section 2.2 of `arXiv:2401.00748v1` (`sequent-3.tex`, line 96):
  quotable Plott choice functions need not be sequential
  (`ChoiceFunction.exists_isPlott_isQuotable_not_isSequential`).
* Section 5 of `arXiv:2401.00748v1` (`sequent-3.tex`,
  lines 339–402): seven-contract weak-order lattice diagram (`weakOrderProblem`,
  `isLUB_weakLeftSystem_weakRightSystem`, `not_weakTopContracts_subset_union`,
  `weakTopContracts_ne_firmJoinContracts`), simultaneous two-sided cloning counterexample
  (`twoQuotaProblem`, `simulCloneProblem`, `not_isStable_image_simulCloneProj`), and non-quotability
  and non-sequentiality of a modified firm avatar (`firmNonQuotableProblem`,
  `firmNonQuotableDisagg`, `not_isQuotable_modifiedFirmAvatar`,
  `not_isSequential_modifiedFirmAvatar`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_00748

/-! ### Seven-Contract Weak-Order Bipartite Diagram Example -/

section WeakOrderExample

/-- Firms in the seven-contract weak-order bipartite diagram: left firm `m`, middle firm `m0`, and
right firm `mPrime`. -/
inductive WeakFirm : Type | m | m0 | mPrime deriving DecidableEq

/-- Workers in the seven-contract weak-order bipartite diagram: left worker `w`, middle worker `w0`,
and right worker `wPrime`. -/
inductive WeakWorker : Type | w | w0 | wPrime deriving DecidableEq

/-- Contracts in the seven-contract weak-order bipartite diagram: `a, b` between `(m, w)`, `c`
between `(m, w0)`, `d` between `(m0, w0)`, `cPrime` between `(mPrime, w0)`, and `aPrime, bPrime`
between `(mPrime, wPrime)`. -/
inductive WeakContract : Type | a | b | c | aPrime | bPrime | cPrime | d deriving DecidableEq

/-- `WeakFirm` is finite. -/
instance instFiniteWeakFirm : Finite WeakFirm :=
  Finite.of_injective (fun | .m => (0 : Fin 3) | .m0 => 1 | .mPrime => 2)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- `WeakWorker` is finite. -/
instance instFiniteWeakWorker : Finite WeakWorker :=
  Finite.of_injective (fun | .w => (0 : Fin 3) | .w0 => 1 | .wPrime => 2)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- `WeakContract` is finite. -/
instance instFiniteWeakContract : Finite WeakContract :=
  Finite.of_injective
    (fun | .a => (0 : Fin 7) | .b => 1 | .c => 2
         | .aPrime => 3 | .bPrime => 4 | .cPrime => 5 | .d => 6)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- Firm endpoint of each contract in the seven-contract weak-order diagram. -/
@[expose] def weakFirm : WeakContract → WeakFirm
  | .a | .b | .c => .m | .d => .m0 | .aPrime | .bPrime | .cPrime => .mPrime

/-- Worker endpoint of each contract in the seven-contract weak-order diagram. -/
@[expose] def weakWorker : WeakContract → WeakWorker
  | .a | .b => .w | .c | .cPrime | .d => .w0 | .aPrime | .bPrime => .wPrime

/-- Firm weak-order utility rank: `m` ranks `a > b ~ c`, `m0` has sole contract `d`, and `mPrime`
ranks `aPrime > bPrime ~ cPrime`. -/
@[expose] def weakFirmRank : WeakContract → ℕ
  | .a | .aPrime => 1 | .b | .c | .bPrime | .cPrime | .d => 0

/-- Worker weak-order utility rank: `w` ranks `b > a`, `wPrime` ranks `bPrime > aPrime`, and `w0`
ranks `c ~ cPrime > d`. -/
@[expose] def weakWorkerRank : WeakContract → ℕ
  | .b | .bPrime | .c | .cPrime => 1 | .a | .aPrime | .d => 0

@[instance_reducible]
private def weakFirmPreorder (fm : WeakFirm) : Preorder {ct : WeakContract // weakFirm ct = fm} :=
  Preorder.lift fun ct ↦ weakFirmRank ct.val

@[instance_reducible]
private def weakWorkerPreorder (wk : WeakWorker) :
    Preorder {ct : WeakContract // weakWorker ct = wk} :=
  Preorder.lift fun ct ↦ weakWorkerRank ct.val

/-- The seven-contract bipartite Plott stability problem with total-preorder preferences. -/
def weakOrderProblem : Problem (WeakFirm ⊕ WeakWorker) WeakContract :=
  Problem.ofBipartite weakFirm weakWorker
    (fun fm ↦ ChoiceFunction.ofPreorder (weakFirmPreorder fm))
    (fun fm ↦ ChoiceFunction.isPlott_ofPreorder (weakFirmPreorder fm)
      ⟨fun x y ↦ Nat.le_total (weakFirmRank x.val) (weakFirmRank y.val)⟩)
    (fun wk ↦ ChoiceFunction.ofPreorder (weakWorkerPreorder wk))
    (fun wk ↦ ChoiceFunction.isPlott_ofPreorder (weakWorkerPreorder wk)
      ⟨fun x y ↦ Nat.le_total (weakWorkerRank x.val) (weakWorkerRank y.val)⟩)

/-- `weakOrderProblem` has a bipartite frame. -/
theorem weakOrderProblem_isBipartite : weakOrderProblem.IsBipartite :=
  Problem.isBipartite_ofBipartite _ _ _ _ _ _

/-- Workers in `weakOrderProblem` do not interact directly, inducing the firm-Blair partial order on
`StableSystem weakOrderProblem`. -/
instance instFactWeakOrderWorkersNonInteracting : Fact weakOrderProblem.WorkersNonInteracting :=
  ⟨weakOrderProblem_isBipartite.workersNonInteracting⟩

/-- The firm-optimal stable contract set `{a, aPrime, d}` of `weakOrderProblem`. -/
@[expose] def weakTopContracts : Set WeakContract := {.a, .aPrime, .d}

theorem weakTopContracts_def : weakTopContracts = ({.a, .aPrime, .d} : Set WeakContract) := by rfl

/-- The worker-optimal stable contract set `{b, c, cPrime, bPrime}` of `weakOrderProblem`. -/
@[expose] def weakBotContracts : Set WeakContract := {.b, .c, .cPrime, .bPrime}

theorem weakBotContracts_def :
    weakBotContracts = ({.b, .c, .cPrime, .bPrime} : Set WeakContract) := by rfl

/-- The left intermediate stable contract set `{a, bPrime, cPrime}` of `weakOrderProblem`. -/
@[expose] def weakLeftContracts : Set WeakContract := {.a, .bPrime, .cPrime}

theorem weakLeftContracts_def :
    weakLeftContracts = ({.a, .bPrime, .cPrime} : Set WeakContract) := by rfl

/-- The right intermediate stable contract set `{b, c, aPrime}` of `weakOrderProblem`. -/
@[expose] def weakRightContracts : Set WeakContract := {.b, .c, .aPrime}

theorem weakRightContracts_def :
    weakRightContracts = ({.b, .c, .aPrime} : Set WeakContract) := by rfl

private theorem mem_ofPreorder_lift_iff {X : Type*} (rk : X → ℕ) (A : Set X) (x : X) :
    x ∈ ChoiceFunction.ofPreorder (Preorder.lift rk) A ↔ x ∈ A ∧ ∀ y ∈ A, rk y ≤ rk x :=
  ChoiceFunction.mem_ofPreorder_iff (Preorder.lift rk) A x

private theorem isAcceptable_ofPreorder_lift_iff {X : Type*} (rk : X → ℕ) (A : Set X) :
    (ChoiceFunction.ofPreorder (Preorder.lift rk)).IsAcceptable A ↔
      ∀ x ∈ A, ∀ y ∈ A, rk y ≤ rk x := by
  rw [ChoiceFunction.isAcceptable_iff]
  refine ⟨fun h x hx y hy ↦ ((mem_ofPreorder_lift_iff rk A x).mp (h.symm ▸ hx)).2 y hy,
    fun h ↦ Set.Subset.antisymm ((ChoiceFunction.ofPreorder _).apply_subset A) fun x hx ↦
      (mem_ofPreorder_lift_iff rk A x).mpr ⟨hx, h x hx⟩⟩

private theorem isDesirable_ofPreorder_lift_iff {X : Type*} (rk : X → ℕ) (A : Set X) (x : X) :
    (ChoiceFunction.ofPreorder (Preorder.lift rk)).IsDesirable A x ↔ ∀ y ∈ A, rk y ≤ rk x := by
  rw [ChoiceFunction.isDesirable_iff, mem_ofPreorder_lift_iff]
  exact ⟨fun ⟨_, h⟩ y hy ↦ h y (Or.inl hy), fun h ↦ ⟨Or.inr rfl,
    fun y hy ↦ hy.elim (h y) fun hEq ↦ (Set.mem_singleton_iff.mp hEq) ▸ Nat.le_refl (rk x)⟩⟩

private theorem blairLe_ofPreorder_lift_of_witness {X : Type*} (rk : X → ℕ) {A B : Set X}
    (h : A ⊆ B ∨ ∃ b₀ ∈ B, ∀ x ∈ A, x ∉ B → rk x < rk b₀) :
    (ChoiceFunction.ofPreorder (Preorder.lift rk)).BlairLe A B := by
  rw [ChoiceFunction.blairLe_iff]
  intro x hx
  rcases (mem_ofPreorder_lift_iff rk (A ∪ B) x).mp hx with ⟨hxAB, hTop⟩
  rcases h with hSub | ⟨b₀, hb₀, hLt⟩
  · exact hxAB.elim (fun hxA ↦ hSub hxA) id
  · by_contra hxNotB
    have hxA : x ∈ A := hxAB.elim id fun hxB ↦ False.elim (hxNotB hxB)
    exact Nat.not_lt.mpr (hTop b₀ (Or.inr hb₀)) (hLt x hxA hxNotB)

private theorem weakOrderProblem_acc_inl_iff (fm : WeakFirm) (S : Set WeakContract) :
    weakOrderProblem.IsAcceptableFor (Sum.inl fm) S ↔
      ∀ e₁ ∈ S, weakFirm e₁ = fm → ∀ e₂ ∈ S, weakFirm e₂ = fm →
        weakFirmRank e₂ ≤ weakFirmRank e₁ :=
  (weakOrderProblem.isAcceptableFor_iff (Sum.inl fm) S).trans <|
    (isAcceptable_ofPreorder_lift_iff (fun ct : {ct // weakFirm ct = fm} ↦ weakFirmRank ct.val)
      (weakOrderProblem.agentMenu (Sum.inl fm) S)).trans
      ⟨fun h e₁ h₁ hm₁ e₂ h₂ hm₂ ↦ h ⟨e₁, hm₁⟩
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mpr h₁) ⟨e₂, hm₂⟩
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mpr h₂),
        fun h ⟨e₁, hm₁⟩ h₁ ⟨e₂, hm₂⟩ h₂ ↦ h e₁
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp h₁) hm₁ e₂
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp h₂) hm₂⟩

private theorem weakOrderProblem_acc_inr_iff (wk : WeakWorker) (S : Set WeakContract) :
    weakOrderProblem.IsAcceptableFor (Sum.inr wk) S ↔
      ∀ e₁ ∈ S, weakWorker e₁ = wk → ∀ e₂ ∈ S, weakWorker e₂ = wk →
        weakWorkerRank e₂ ≤ weakWorkerRank e₁ :=
  (weakOrderProblem.isAcceptableFor_iff (Sum.inr wk) S).trans <|
    (isAcceptable_ofPreorder_lift_iff (fun ct : {ct // weakWorker ct = wk} ↦ weakWorkerRank ct.val)
      (weakOrderProblem.agentMenu (Sum.inr wk) S)).trans
      ⟨fun h e₁ h₁ hw₁ e₂ h₂ hw₂ ↦ h ⟨e₁, hw₁⟩
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mpr h₁) ⟨e₂, hw₂⟩
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mpr h₂),
        fun h ⟨e₁, hw₁⟩ h₁ ⟨e₂, hw₂⟩ h₂ ↦ h e₁
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp h₁) hw₁ e₂
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp h₂) hw₂⟩

private theorem weakOrderProblem_isBlocking_iff (S : Set WeakContract) (ct : WeakContract) :
    weakOrderProblem.IsBlocking S ct ↔
      ct ∉ S ∧
        (∀ e' ∈ S, weakFirm e' = weakFirm ct → weakFirmRank e' ≤ weakFirmRank ct) ∧
        (∀ e' ∈ S, weakWorker e' = weakWorker ct → weakWorkerRank e' ≤ weakWorkerRank ct) := by
  have hmEq : weakOrderProblem_isBipartite.firm ct = weakFirm ct :=
    Frame.firm_ofBipartite weakFirm weakWorker ct
  have hwEq : weakOrderProblem_isBipartite.worker ct = weakWorker ct :=
    Frame.worker_ofBipartite weakFirm weakWorker ct
  have hM : ∀ fm : WeakFirm, (hm : weakOrderProblem.participates (Sum.inl fm) ct) →
      (weakOrderProblem.IsDesirableFor (Sum.inl fm) S ct hm ↔
        ∀ e' ∈ S, weakFirm e' = fm → weakFirmRank e' ≤ weakFirmRank ct) := fun fm hm ↦
    (weakOrderProblem.isDesirableFor_iff (Sum.inl fm) S ct hm).trans <|
      (isDesirable_ofPreorder_lift_iff (fun x : {x // weakFirm x = fm} ↦ weakFirmRank x.val)
        _ ⟨ct, hm⟩).trans
        ⟨fun h e' he' hm' ↦ h ⟨e', hm'⟩
            ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mpr he'),
          fun h ⟨e', hm'⟩ he' ↦ h e'
            ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp he') hm'⟩
  have hW : ∀ wk : WeakWorker, (hw : weakOrderProblem.participates (Sum.inr wk) ct) →
      (weakOrderProblem.IsDesirableFor (Sum.inr wk) S ct hw ↔
        ∀ e' ∈ S, weakWorker e' = wk → weakWorkerRank e' ≤ weakWorkerRank ct) := fun wk hw ↦
    (weakOrderProblem.isDesirableFor_iff (Sum.inr wk) S ct hw).trans <|
      (isDesirable_ofPreorder_lift_iff (fun x : {x // weakWorker x = wk} ↦ weakWorkerRank x.val)
        _ ⟨ct, hw⟩).trans
        ⟨fun h e' he' hw' ↦ h ⟨e', hw'⟩
            ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mpr he'),
          fun h ⟨e', hw'⟩ he' ↦ h e'
            ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp he') hw'⟩
  rw [weakOrderProblem_isBipartite.isBlocking_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun h ↦ (hM (weakFirm ct) rfl).mp (by simpa only [hmEq] using h),
      fun h ↦ by simpa only [hmEq] using (hM (weakFirm ct) rfl).mpr h⟩
  · exact ⟨fun h ↦ (hW (weakWorker ct) rfl).mp (by simpa only [hwEq] using h),
      fun h ↦ by simpa only [hwEq] using (hW (weakWorker ct) rfl).mpr h⟩

private theorem check_weak_stable {S : Set WeakContract}
    (hAcc : ∀ e₁ ∈ S, ∀ e₂ ∈ S,
      (weakFirm e₁ = weakFirm e₂ → weakFirmRank e₂ ≤ weakFirmRank e₁) ∧
      (weakWorker e₁ = weakWorker e₂ → weakWorkerRank e₂ ≤ weakWorkerRank e₁))
    (hNB : ∀ ct : WeakContract, ct ∉ S →
      ¬ ((∀ e' ∈ S, weakFirm e' = weakFirm ct → weakFirmRank e' ≤ weakFirmRank ct) ∧
        (∀ e' ∈ S, weakWorker e' = weakWorker ct → weakWorkerRank e' ≤ weakWorkerRank ct))) :
    weakOrderProblem.IsStable S := by
  rw [Problem.isStable_iff]
  refine ⟨fun ag ↦ ag.casesOn
      (fun fm ↦ (weakOrderProblem_acc_inl_iff fm S).mpr
        fun e₁ h₁ hm₁ e₂ h₂ hm₂ ↦ (hAcc e₁ h₁ e₂ h₂).1 (hm₁.trans hm₂.symm))
      (fun wk ↦ (weakOrderProblem_acc_inr_iff wk S).mpr
        fun e₁ h₁ hw₁ e₂ h₂ hw₂ ↦ (hAcc e₁ h₁ e₂ h₂).2 (hw₁.trans hw₂.symm)),
    fun ct hB ↦ let ⟨heNot, hDM, hDW⟩ := (weakOrderProblem_isBlocking_iff S ct).mp hB
      hNB ct heNot ⟨hDM, hDW⟩⟩

private theorem isStable_weakTopContracts : weakOrderProblem.IsStable weakTopContracts :=
  check_weak_stable
    (fun e₁ h₁ e₂ h₂ ↦ by cases e₁ <;> cases e₂ <;> simp [weakTopContracts] at h₁ h₂ <;> decide)
    (fun ct heNot ⟨hDM, _⟩ ↦ by
      cases ct <;> simp [weakTopContracts] at heNot <;>
        first
        | (have h := hDM .a (Or.inl rfl) rfl; revert h; decide)
        | (have h := hDM .aPrime (Or.inr (Or.inl rfl)) rfl; revert h; decide))

private theorem isStable_weakBotContracts : weakOrderProblem.IsStable weakBotContracts :=
  check_weak_stable
    (fun e₁ h₁ e₂ h₂ ↦ by cases e₁ <;> cases e₂ <;> simp [weakBotContracts] at h₁ h₂ <;> decide)
    (fun ct heNot ⟨_, hDW⟩ ↦ by
      cases ct <;> simp [weakBotContracts] at heNot
      · have h := hDW .b (Or.inl rfl) rfl; revert h; decide
      · have h := hDW .bPrime (Or.inr (Or.inr (Or.inr rfl))) rfl; revert h; decide
      · have h := hDW .c (Or.inr (Or.inl rfl)) rfl; revert h; decide)

private theorem isStable_weakLeftContracts : weakOrderProblem.IsStable weakLeftContracts :=
  check_weak_stable
    (fun e₁ h₁ e₂ h₂ ↦ by cases e₁ <;> cases e₂ <;> simp [weakLeftContracts] at h₁ h₂ <;> decide)
    (fun ct heNot ⟨hDM, hDW⟩ ↦ by
      cases ct <;> simp [weakLeftContracts] at heNot
      · have h := hDM .a (Or.inl rfl) rfl; revert h; decide
      · have h := hDM .a (Or.inl rfl) rfl; revert h; decide
      · have h := hDW .bPrime (Or.inr (Or.inl rfl)) rfl; revert h; decide
      · have h := hDW .cPrime (Or.inr (Or.inr rfl)) rfl; revert h; decide)

private theorem isStable_weakRightContracts : weakOrderProblem.IsStable weakRightContracts :=
  check_weak_stable
    (fun e₁ h₁ e₂ h₂ ↦ by cases e₁ <;> cases e₂ <;> simp [weakRightContracts] at h₁ h₂ <;> decide)
    (fun ct heNot ⟨hDM, hDW⟩ ↦ by
      cases ct <;> simp [weakRightContracts] at heNot
      · have h := hDW .b (Or.inl rfl) rfl; revert h; decide
      · have h := hDM .aPrime (Or.inr (Or.inr rfl)) rfl; revert h; decide
      · have h := hDM .aPrime (Or.inr (Or.inr rfl)) rfl; revert h; decide
      · have h := hDW .c (Or.inr (Or.inl rfl)) rfl; revert h; decide)

/-- Exact classification of the stable contract sets of `weakOrderProblem`: there are precisely four
stable sets (`weakTopContracts`, `weakBotContracts`, `weakLeftContracts`, `weakRightContracts`). -/
theorem weakOrderProblem_isStable_iff (S : Set WeakContract) :
    weakOrderProblem.IsStable S ↔
      S = weakTopContracts ∨ S = weakBotContracts ∨
        S = weakLeftContracts ∨ S = weakRightContracts := by
  refine ⟨fun hSt ↦ ?_, fun h ↦ ?_⟩
  · rcases (weakOrderProblem.isStable_iff S).mp hSt with ⟨hAcc, hNB⟩
    have hSide : ∀ (fm : WeakFirm) (wk : WeakWorker) (ca cb cc : WeakContract),
        weakFirm ca = fm → weakFirm cb = fm → weakFirm cc = fm → weakWorker ca = wk →
        weakFirmRank ca = 1 → weakFirmRank cb = 0 → weakFirmRank cc = 0 → weakWorkerRank cc = 1 →
        (∀ x : WeakContract, weakFirm x = fm → x = ca ∨ x = cb ∨ x = cc) →
        (∀ x : WeakContract, weakWorker x = wk → x = ca ∨ x = cb) →
        (ca ∈ S ∧ cb ∉ S ∧ cc ∉ S) ∨ (ca ∉ S ∧ cb ∈ S ∧ cc ∈ S) := by
      intro fm wk ca cb cc hFa hFb hFc hWa hRa hRb hRc hWc hFAll hWAll
      have hAccF := (weakOrderProblem_acc_inl_iff fm S).mp (hAcc (Sum.inl fm))
      by_cases ha : ca ∈ S
      · refine Or.inl ⟨ha, fun hb ↦ ?_, fun hc ↦ ?_⟩
        · have h := hAccF cb hb hFb ca ha hFa; omega
        · have h := hAccF cc hc hFc ca ha hFa; omega
      · refine Or.inr ⟨ha, by_contra fun hb ↦ hNB ca ?_, by_contra fun hc ↦ hNB cc ?_⟩
        · refine (weakOrderProblem_isBlocking_iff S ca).mpr
            ⟨ha, fun e' _ _ ↦ by rw [hRa]; cases e' <;> decide,
              fun e' he' hw' ↦ by rcases hWAll e' (hw'.trans hWa) with rfl | rfl <;> simp_all⟩
        · refine (weakOrderProblem_isBlocking_iff S cc).mpr
            ⟨hc, fun e' he' hm' ↦ by
                rcases hFAll e' (hm'.trans hFc) with rfl | rfl | rfl <;>
                  first | exact (ha he').elim | omega,
              fun e' _ _ ↦ by rw [hWc]; cases e' <;> decide⟩
    have hLeftSide := hSide .m .w .a .b .c rfl rfl rfl rfl rfl rfl rfl rfl
      (fun x hx ↦ by cases x <;> cases hx <;> simp) (fun x hx ↦ by cases x <;> cases hx <;> simp)
    have hRightSide := hSide .mPrime .wPrime .aPrime .bPrime .cPrime rfl rfl rfl rfl rfl rfl rfl rfl
      (fun x hx ↦ by cases x <;> cases hx <;> simp) (fun x hx ↦ by cases x <;> cases hx <;> simp)
    have hAccW0 := (weakOrderProblem_acc_inr_iff .w0 S).mp (hAcc (Sum.inr .w0))
    rcases hLeftSide with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
      rcases hRightSide with ⟨haP, hbP, hcP⟩ | ⟨haP, hbP, hcP⟩
    · have hd : .d ∈ S := by_contra fun hd ↦ hNB .d <|
        (weakOrderProblem_isBlocking_iff S .d).mpr
          ⟨hd, fun e' _ hm' ↦ by cases e' <;> cases hm'; decide,
            fun e' he' hw' ↦ by
              cases e' <;> cases hw' <;>
                first | exact (hc he').elim | exact (hcP he').elim | decide⟩
      refine Or.inl ?_; ext x; cases x <;> simp [weakTopContracts, *]
    · have hd : .d ∉ S := fun hd ↦ by have h := hAccW0 .d hd rfl .cPrime hcP rfl; revert h; decide
      refine Or.inr (Or.inr (Or.inl ?_)); ext x; cases x <;> simp [weakLeftContracts, *]
    · have hd : .d ∉ S := fun hd ↦ by have h := hAccW0 .d hd rfl .c hc rfl; revert h; decide
      refine Or.inr (Or.inr (Or.inr ?_)); ext x; cases x <;> simp [weakRightContracts, *]
    · have hd : .d ∉ S := fun hd ↦ by have h := hAccW0 .d hd rfl .c hc rfl; revert h; decide
      refine Or.inr (Or.inl ?_); ext x; cases x <;> simp [weakBotContracts, *]
  · rcases h with rfl | rfl | rfl | rfl
    · exact isStable_weakTopContracts
    · exact isStable_weakBotContracts
    · exact isStable_weakLeftContracts
    · exact isStable_weakRightContracts

/-- Bundled firm-optimal stable system `{a, aPrime, d}` of `weakOrderProblem`. -/
def weakTopSystem : StableSystem weakOrderProblem := ⟨weakTopContracts, isStable_weakTopContracts⟩

/-- Bundled worker-optimal stable system `{b, c, cPrime, bPrime}` of `weakOrderProblem`. -/
def weakBotSystem : StableSystem weakOrderProblem := ⟨weakBotContracts, isStable_weakBotContracts⟩

/-- Bundled left stable system `{a, bPrime, cPrime}` of `weakOrderProblem`. -/
def weakLeftSystem : StableSystem weakOrderProblem :=
  ⟨weakLeftContracts, isStable_weakLeftContracts⟩

/-- Bundled right stable system `{b, c, aPrime}` of `weakOrderProblem`. -/
def weakRightSystem : StableSystem weakOrderProblem :=
  ⟨weakRightContracts, isStable_weakRightContracts⟩

@[simp, grind =] theorem weakTopSystem_contracts :
    weakTopSystem.contracts = weakTopContracts := by rfl
@[simp, grind =] theorem weakBotSystem_contracts :
    weakBotSystem.contracts = weakBotContracts := by rfl
@[simp, grind =] theorem weakLeftSystem_contracts :
    weakLeftSystem.contracts = weakLeftContracts := by rfl
@[simp, grind =] theorem weakRightSystem_contracts :
    weakRightSystem.contracts = weakRightContracts := by rfl

private theorem weakSystem_eq_or (S : StableSystem weakOrderProblem) :
    S = weakTopSystem ∨ S = weakBotSystem ∨ S = weakLeftSystem ∨ S = weakRightSystem :=
  ((weakOrderProblem_isStable_iff S.contracts).mp S.isStable).imp StableSystem.ext fun h ↦
    h.imp StableSystem.ext fun h' ↦ h'.imp StableSystem.ext StableSystem.ext

private theorem ne_of_mem_contracts_diff {S T : StableSystem weakOrderProblem} {ct : WeakContract}
    (hS : ct ∈ S.contracts) (hT : ct ∉ T.contracts) : S ≠ T := fun hEq ↦ hT (hEq ▸ hS)

/-- `weakOrderProblem` has exactly `4` stable contract systems. -/
theorem weakOrderProblem_ncard_stableSystem :
    (Set.univ : Set (StableSystem weakOrderProblem)).ncard = 4 := by
  have hUniv : (Set.univ : Set (StableSystem weakOrderProblem)) =
      {weakTopSystem, weakBotSystem, weakLeftSystem, weakRightSystem} := by
    ext S; simp [weakSystem_eq_or S]
  have hTB := ne_of_mem_contracts_diff (S := weakTopSystem) (T := weakBotSystem) (ct := .a)
    (Or.inl rfl) (by simp [weakBotContracts])
  have hTL := ne_of_mem_contracts_diff (S := weakTopSystem) (T := weakLeftSystem) (ct := .d)
    (Or.inr (Or.inr rfl)) (by simp [weakLeftContracts])
  have hTR := ne_of_mem_contracts_diff (S := weakTopSystem) (T := weakRightSystem) (ct := .a)
    (Or.inl rfl) (by simp [weakRightContracts])
  have hBL := ne_of_mem_contracts_diff (S := weakBotSystem) (T := weakLeftSystem) (ct := .b)
    (Or.inl rfl) (by simp [weakLeftContracts])
  have hBR := ne_of_mem_contracts_diff (S := weakBotSystem) (T := weakRightSystem) (ct := .bPrime)
    (Or.inr (Or.inr (Or.inr rfl))) (by simp [weakRightContracts])
  have hLR := ne_of_mem_contracts_diff (S := weakLeftSystem) (T := weakRightSystem) (ct := .a)
    (Or.inl rfl) (by simp [weakRightContracts])
  rw [hUniv, Set.ncard_insert_of_notMem (by simp [hTB, hTL, hTR]),
    Set.ncard_insert_of_notMem (by simp [hBL, hBR]), Set.ncard_pair hLR]

private theorem weakOrder_agentLe_inl_of_witness (fm : WeakFirm) (S T : Set WeakContract)
    (h : (∀ ct ∈ S, weakFirm ct = fm → ct ∈ T) ∨
      ∃ b₀ ∈ T, weakFirm b₀ = fm ∧
        ∀ ct ∈ S, weakFirm ct = fm → ct ∉ T → weakFirmRank ct < weakFirmRank b₀) :
    weakOrderProblem.AgentLe (Sum.inl fm) S T := by
  rw [Problem.agentLe_iff]
  refine blairLe_ofPreorder_lift_of_witness
    (fun ct : {ct // weakFirm ct = fm} ↦ weakFirmRank ct.val) ?_
  rcases h with hSub | ⟨b₀, hb₀T, hb₀F, hLt⟩
  · refine Or.inl fun ⟨ct, hctF⟩ hctS ↦
      (Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ T _).mpr <|
        hSub ct ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp hctS) hctF
  · refine Or.inr ⟨⟨b₀, hb₀F⟩,
      (Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ T _).mpr hb₀T,
      fun ⟨ct, hctF⟩ hctS hctNotT ↦ hLt ct
        ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp hctS) hctF fun hInT ↦
          hctNotT ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ T _).mpr hInT)⟩

private theorem weakOrder_agentLe_inr_of_witness (wk : WeakWorker) (S T : Set WeakContract)
    (h : ∃ b₀ ∈ T, weakWorker b₀ = wk ∧
        ∀ ct ∈ S, weakWorker ct = wk → ct ∉ T → weakWorkerRank ct < weakWorkerRank b₀) :
    weakOrderProblem.AgentLe (Sum.inr wk) S T := by
  rw [Problem.agentLe_iff]
  rcases h with ⟨b₀, hb₀T, hb₀W, hLt⟩
  refine blairLe_ofPreorder_lift_of_witness
    (fun ct : {ct // weakWorker ct = wk} ↦ weakWorkerRank ct.val) <|
    Or.inr ⟨⟨b₀, hb₀W⟩, (Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ T _).mpr hb₀T,
      fun ⟨ct, hctW⟩ hctS hctNotT ↦ hLt ct
        ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ S _).mp hctS) hctW fun hInT ↦
          hctNotT ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ T _).mpr hInT)⟩

/-- `weakBotSystem` is the minimum stable system in the firm-Blair order on
`StableSystem weakOrderProblem`. -/
theorem weakBotSystem_le (S : StableSystem weakOrderProblem) : weakBotSystem ≤ S := by
  rw [StableSystem.le_iff, Problem.firmLe_iff, weakBotSystem_contracts]
  intro fm
  cases fm with
  | m0 =>
    exact weakOrder_agentLe_inl_of_witness .m0 _ _ <| Or.inl fun ct hB hF ↦ by
      cases ct <;> simp [weakBotContracts] at hB <;> cases hF
  | m =>
    rcases weakSystem_eq_or S with rfl | rfl | rfl | rfl <;> simp only [weakTopSystem_contracts,
      weakBotSystem_contracts, weakLeftSystem_contracts, weakRightSystem_contracts]
    · exact weakOrder_agentLe_inl_of_witness .m _ _ <| Or.inr ⟨.a, Or.inl rfl, rfl,
        fun ct hB hF _ ↦ by cases ct <;> simp [weakBotContracts] at hB <;> cases hF <;> decide⟩
    · exact weakOrderProblem.agentLe_refl _ _
    · exact weakOrder_agentLe_inl_of_witness .m _ _ <| Or.inr ⟨.a, Or.inl rfl, rfl,
        fun ct hB hF _ ↦ by cases ct <;> simp [weakBotContracts] at hB <;> cases hF <;> decide⟩
    · exact weakOrder_agentLe_inl_of_witness .m _ _ <| Or.inl fun ct hB hF ↦ by
        cases ct <;> simp [weakBotContracts, weakRightContracts, weakFirm] at hB hF ⊢
  | mPrime =>
    rcases weakSystem_eq_or S with rfl | rfl | rfl | rfl <;> simp only [weakTopSystem_contracts,
      weakBotSystem_contracts, weakLeftSystem_contracts, weakRightSystem_contracts]
    · exact weakOrder_agentLe_inl_of_witness .mPrime _ _ <| Or.inr
        ⟨.aPrime, Or.inr (Or.inl rfl), rfl,
          fun ct hB hF _ ↦ by cases ct <;> simp [weakBotContracts] at hB <;> cases hF <;> decide⟩
    · exact weakOrderProblem.agentLe_refl _ _
    · exact weakOrder_agentLe_inl_of_witness .mPrime _ _ <| Or.inl fun ct hB hF ↦ by
        cases ct <;> simp [weakBotContracts, weakLeftContracts, weakFirm] at hB hF ⊢
    · exact weakOrder_agentLe_inl_of_witness .mPrime _ _ <| Or.inr
        ⟨.aPrime, Or.inr (Or.inr rfl), rfl,
          fun ct hB hF _ ↦ by cases ct <;> simp [weakBotContracts] at hB <;> cases hF <;> decide⟩

/-- `weakTopSystem` is the maximum stable system in the firm-Blair order on
`StableSystem weakOrderProblem`. -/
theorem le_weakTopSystem (S : StableSystem weakOrderProblem) : S ≤ weakTopSystem := by
  rw [StableSystem.le_iff, Problem.firmLe_iff, weakTopSystem_contracts]
  intro fm
  cases fm with
  | m =>
    exact weakOrder_agentLe_inl_of_witness .m _ _ <| Or.inr ⟨.a, Or.inl rfl, rfl,
      fun ct _ hF hNot ↦ by
        cases ct <;> cases hF <;> first | exact (hNot (Or.inl rfl)).elim | decide⟩
  | m0 =>
    exact weakOrder_agentLe_inl_of_witness .m0 _ _ <| Or.inl fun ct _ hF ↦ by
      cases ct <;> cases hF; exact Or.inr (Or.inr rfl)
  | mPrime =>
    exact weakOrder_agentLe_inl_of_witness .mPrime _ _ <| Or.inr
      ⟨.aPrime, Or.inr (Or.inl rfl), rfl, fun ct _ hF hNot ↦ by
        cases ct <;> cases hF <;> first | exact (hNot (Or.inr (Or.inl rfl))).elim | decide⟩

/-- `weakBotContracts` dominates every stable system in the worker-side Blair order `WorkerLe`. -/
theorem weakOrderProblem_workerLe_weakBotContracts (S : StableSystem weakOrderProblem) :
    weakOrderProblem.WorkerLe S.contracts weakBotContracts := by
  rw [Problem.workerLe_iff]
  intro wk
  cases wk with
  | w =>
    exact weakOrder_agentLe_inr_of_witness .w _ _ ⟨.b, Or.inl rfl, rfl, fun ct _ hW hNot ↦ by
      cases ct <;> cases hW <;> first | exact (hNot (Or.inl rfl)).elim | decide⟩
  | w0 =>
    exact weakOrder_agentLe_inr_of_witness .w0 _ _ ⟨.c, Or.inr (Or.inl rfl), rfl,
      fun ct _ hW hNot ↦ by
        cases ct <;> cases hW
        · exact (hNot (Or.inr (Or.inl rfl))).elim
        · exact (hNot (Or.inr (Or.inr (Or.inl rfl)))).elim
        · decide⟩
  | wPrime =>
    exact weakOrder_agentLe_inr_of_witness .wPrime _ _
      ⟨.bPrime, Or.inr (Or.inr (Or.inr rfl)), rfl, fun ct _ hW hNot ↦ by
        cases ct <;> cases hW <;>
          first | exact (hNot (Or.inr (Or.inr (Or.inr rfl)))).elim | decide⟩

private theorem not_firmLe_of_top_contract {S T : Set WeakContract} (fm : WeakFirm)
    (ct : WeakContract) (hF : weakFirm ct = fm) (hInS : ct ∈ S) (hNotT : ct ∉ T)
    (hTop : ∀ e' : WeakContract, weakFirm e' = fm → weakFirmRank e' ≤ weakFirmRank ct) :
    ¬ weakOrderProblem.FirmLe S T := by
  intro hLe
  have hLeFm := ((weakOrderProblem.firmLe_iff S T).mp hLe) fm
  have hM := (ChoiceFunction.blairLe_iff _ _ _).mp
    ((weakOrderProblem.agentLe_iff (Sum.inl fm) S T).mp hLeFm)
  have hInMenuS : (⟨ct, hF⟩ : weakOrderProblem.AgentContract (Sum.inl fm)) ∈
      weakOrderProblem.agentMenu (Sum.inl fm) S :=
    (Frame.mem_agentMenu_iff weakOrderProblem.toFrame (Sum.inl fm) S ⟨ct, hF⟩).mpr hInS
  have hChosen : (⟨ct, hF⟩ : weakOrderProblem.AgentContract (Sum.inl fm)) ∈
      weakOrderProblem.choice (Sum.inl fm)
        (weakOrderProblem.agentMenu (Sum.inl fm) S ∪ weakOrderProblem.agentMenu (Sum.inl fm) T) :=
    (mem_ofPreorder_lift_iff (fun x : {x // weakFirm x = fm} ↦ weakFirmRank x.val) _ ⟨ct, hF⟩).mpr
      ⟨Or.inl hInMenuS, fun ⟨e', he'F⟩ _ ↦ hTop e' he'F⟩
  exact hNotT ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame (Sum.inl fm) T ⟨ct, hF⟩).mp
    (hM hChosen))

/-- In the firm-Blair partial order on `StableSystem weakOrderProblem`, `weakTopSystem` is the
least upper bound (join) of `weakLeftSystem` and `weakRightSystem`. -/
theorem isLUB_weakLeftSystem_weakRightSystem :
    IsLUB ({weakLeftSystem, weakRightSystem} : Set (StableSystem weakOrderProblem))
      weakTopSystem := by
  refine ⟨fun S _ ↦ le_weakTopSystem S, fun U hU ↦ ?_⟩
  have hLU := (StableSystem.le_iff _ _).mp (hU (Or.inl rfl))
  have hRU := (StableSystem.le_iff _ _).mp (hU (Or.inr rfl))
  rw [weakLeftSystem_contracts] at hLU; rw [weakRightSystem_contracts] at hRU
  rcases weakSystem_eq_or U with rfl | rfl | rfl | rfl
  · exact le_rfl
  · rw [weakBotSystem_contracts] at hLU
    exact (not_firmLe_of_top_contract .m .a rfl (Or.inl rfl)
      (by simp [weakBotContracts]) (fun e' hF ↦ by cases e' <;> cases hF <;> decide) hLU).elim
  · rw [weakLeftSystem_contracts] at hRU
    exact (not_firmLe_of_top_contract .mPrime .aPrime rfl (Or.inr (Or.inr rfl))
      (by simp [weakLeftContracts]) (fun e' hF ↦ by cases e' <;> cases hF <;> decide) hRU).elim
  · rw [weakRightSystem_contracts] at hLU
    exact (not_firmLe_of_top_contract .m .a rfl (Or.inl rfl)
      (by simp [weakRightContracts]) (fun e' hF ↦ by cases e' <;> cases hF <;> decide) hLU).elim

/-- Contract `d` belongs to the join `weakTopContracts` but lies outside
`weakLeftContracts ∪ weakRightContracts`. -/
theorem d_mem_weakTopContracts_sdiff_union :
    WeakContract.d ∈ weakTopContracts \ (weakLeftContracts ∪ weakRightContracts) := by
  simp [weakTopContracts, weakLeftContracts, weakRightContracts]

/-- Failure of the union-containment property for weak-order stable joins: `weakTopContracts` is not
contained in `weakLeftContracts ∪ weakRightContracts`. -/
theorem not_weakTopContracts_subset_union :
    ¬ (weakTopContracts ⊆ weakLeftContracts ∪ weakRightContracts) := fun hSub ↦
  d_mem_weakTopContracts_sdiff_union.2 (hSub d_mem_weakTopContracts_sdiff_union.1)

private theorem mem_firmJoinContracts_weakOrderProblem_iff (S T : Set WeakContract)
    (ct : WeakContract) :
    ct ∈ weakOrderProblem.firmJoinContracts weakOrderProblem_isBipartite S T ↔
      ct ∈ S ∪ T ∧ ∀ e' ∈ S ∪ T, weakFirm e' = weakFirm ct → weakFirmRank e' ≤ weakFirmRank ct := by
  rw [Problem.mem_firmJoinContracts_iff]
  have hmEq : weakOrderProblem_isBipartite.firm ct = weakFirm ct :=
    Frame.firm_ofBipartite weakFirm weakWorker ct
  have hSub : ∀ (fm : WeakFirm) (hp : weakOrderProblem.participates (Sum.inl fm) ct),
      ⟨ct, hp⟩ ∈ weakOrderProblem.choice (Sum.inl fm)
        (weakOrderProblem.agentMenu (Sum.inl fm) (S ∪ T)) ↔
      ct ∈ S ∪ T ∧ ∀ e' ∈ S ∪ T, weakFirm e' = fm → weakFirmRank e' ≤ weakFirmRank ct := by
    intro fm hp
    refine (mem_ofPreorder_lift_iff (fun x : {x // weakFirm x = fm} ↦ weakFirmRank x.val)
      (weakOrderProblem.agentMenu (Sum.inl fm) (S ∪ T)) ⟨ct, hp⟩).trans ?_
    exact ⟨fun ⟨hIn, hTop⟩ ↦ ⟨(Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ _ _).mp hIn,
        fun e' he' hF ↦ hTop ⟨e', hF⟩
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ _ _).mpr he')⟩,
      fun ⟨hIn, hTop⟩ ↦ ⟨(Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ _ _).mpr hIn,
        fun ⟨e', hF⟩ he' ↦ hTop e'
          ((Frame.mem_agentMenu_iff weakOrderProblem.toFrame _ _ _).mp he') hF⟩⟩
  simpa only [hmEq] using hSub (weakOrderProblem_isBipartite.firm ct)
    (weakOrderProblem_isBipartite.participates_firm ct)

/-- Collective firm choice `firmJoinContracts` on `weakLeftContracts ∪ weakRightContracts` equals
`{.a, .aPrime}` (omitting `d`). -/
theorem weakOrderProblem_firmJoinContracts_left_right :
    weakOrderProblem.firmJoinContracts weakOrderProblem_isBipartite
      weakLeftContracts weakRightContracts = {.a, .aPrime} := by
  ext ct
  rw [mem_firmJoinContracts_weakOrderProblem_iff]
  cases ct with
  | a =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    exact ⟨Or.inl (Or.inl rfl), fun e' _ hF ↦ by cases e' <;> cases hF <;> decide⟩
  | aPrime =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, iff_true]
    exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun e' _ hF ↦ by cases e' <;> cases hF <;> decide⟩
  | b | c =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
    rintro ⟨_, hTop⟩; have h := hTop .a (Or.inl (Or.inl rfl)) rfl; revert h; decide
  | bPrime | cPrime =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
    rintro ⟨_, hTop⟩; have h := hTop .aPrime (Or.inr (Or.inr (Or.inr rfl))) rfl; revert h; decide
  | d => simp [weakLeftContracts, weakRightContracts]

/-- Failure of the Alkan–Fleiner firm-choice join formula under weak orders: the join
`weakTopContracts` does not equal `firmJoinContracts` of `weakLeftContracts` and
`weakRightContracts`. -/
theorem weakTopContracts_ne_firmJoinContracts :
    weakTopContracts ≠ weakOrderProblem.firmJoinContracts weakOrderProblem_isBipartite
      weakLeftContracts weakRightContracts := by
  rw [weakOrderProblem_firmJoinContracts_left_right]
  intro hEq
  have hd : WeakContract.d ∈ weakTopContracts := Or.inr (Or.inr rfl)
  rw [hEq] at hd; simp at hd

/-- The Alkan–Fleiner candidate `firmJoinContracts` of `weakLeftContracts` and `weakRightContracts`
is not even stable in `weakOrderProblem`. -/
theorem not_isStable_firmJoinContracts_left_right :
    ¬ weakOrderProblem.IsStable
      (weakOrderProblem.firmJoinContracts weakOrderProblem_isBipartite
        weakLeftContracts weakRightContracts) := by
  rw [weakOrderProblem_firmJoinContracts_left_right, weakOrderProblem_isStable_iff]
  rintro (h | h | h | h)
  · have hd : WeakContract.d ∈ weakTopContracts := Or.inr (Or.inr rfl)
    rw [← h] at hd; simp at hd
  · have ha : WeakContract.a ∈ ({.a, .aPrime} : Set WeakContract) := Or.inl rfl
    rw [h] at ha; simp [weakBotContracts] at ha
  · have hbP : WeakContract.bPrime ∈ weakLeftContracts := Or.inr (Or.inl rfl)
    rw [← h] at hbP; simp at hbP
  · have hb : WeakContract.b ∈ weakRightContracts := Or.inl rfl
    rw [← h] at hb; simp at hb

end WeakOrderExample

/-! ### Two-Agent Two-Contract Simultaneous-Cloning Counterexample -/

section SimultaneousCloningExample

/-- Contracts in the two-agent, two-contract quota-`2` counterexample: preferred `left` contract and
less-preferred `right` contract. -/
inductive TwoContract : Type | left | right deriving DecidableEq

/-- `TwoContract` is finite. -/
instance instFiniteTwoContract : Finite TwoContract :=
  Finite.of_injective (fun | .left => true | .right => false)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- Preference rank on `TwoContract` placing `left` (`1`) strictly above `right` (`0`). -/
@[expose] def twoContractRank : TwoContract → ℕ | .left => 1 | .right => 0

@[instance_reducible] private def twoQuotaSubLinOrder {u : Unit} (fn : TwoContract → Unit) :
    LinearOrder {ct : TwoContract // fn ct = u} :=
  LinearOrder.lift' (fun ct ↦ twoContractRank ct.val)
    (by rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext; cases x <;> cases y <;>
        simp [twoContractRank] at h ⊢)

/-- Two-agent, two-contract bipartite stability problem in which both the sole firm `()` and the
sole worker `()` have sequential quota-`2` preferences `F * F` with `left > right`. -/
def twoQuotaProblem : Problem (Unit ⊕ Unit) TwoContract :=
  Problem.ofBipartite (fun _ ↦ ()) (fun _ ↦ ())
    (fun fm ↦ ChoiceFunction.responsive (twoQuotaSubLinOrder (u := fm) (fun _ ↦ ())) 2)
    (fun fm ↦ ChoiceFunction.isPlott_responsive (twoQuotaSubLinOrder (u := fm) (fun _ ↦ ())) 2)
    (fun wk ↦ ChoiceFunction.responsive (twoQuotaSubLinOrder (u := wk) (fun _ ↦ ())) 2)
    (fun wk ↦ ChoiceFunction.isPlott_responsive (twoQuotaSubLinOrder (u := wk) (fun _ ↦ ())) 2)

/-- `twoQuotaProblem` is bipartite. -/
theorem twoQuotaProblem_isBipartite : twoQuotaProblem.IsBipartite :=
  Problem.isBipartite_ofBipartite _ _ _ _ _ _

/-- Both the firm and the worker in `twoQuotaProblem` are sequential agents of quota `2`. -/
theorem twoQuotaProblem_isSequentialWithQuotaAgent (ag : Unit ⊕ Unit) :
    twoQuotaProblem.IsSequentialWithQuotaAgent ag 2 := by
  rw [Problem.isSequentialWithQuotaAgent_iff, ChoiceFunction.isSequentialWithQuota_iff]
  cases ag <;> exact ⟨by decide, fun _ ↦ ChoiceFunction.ofLinearOrder (twoQuotaSubLinOrder _),
    fun _ ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨_, rfl⟩, ChoiceFunction.responsive_def _ 2⟩

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  (Nat.lt_succ_iff.mp i.isLt).lt_or_eq.imp (fun h ↦ Fin.ext (Nat.lt_one_iff.mp h)) Fin.ext

private theorem twoQuotaProblem_choice_eq_self (ag : Unit ⊕ Unit)
    (A : Set (twoQuotaProblem.AgentContract ag)) : twoQuotaProblem.choice ag A = A := by
  let fn : twoQuotaProblem.AgentContract ag → Fin 2 :=
    fun ct ↦ match ct.val with | .left => 0 | .right => 1
  have hfn : Function.Injective fn := by
    rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext; cases x <;> cases y <;> simp [fn] at h ⊢
  have hSub : fn '' A ⊆ ({0, 1} : Set (Fin 2)) := by
    rintro z ⟨_, _, _⟩; exact (fin2_cases z).imp id Set.mem_singleton_iff.mpr
  have hLe2 : A.ncard ≤ 2 := calc
    A.ncard = (fn '' A).ncard := (Set.ncard_image_of_injective A hfn).symm
    _ ≤ ({0, 1} : Set (Fin 2)).ncard := Set.ncard_le_ncard hSub (Set.toFinite _)
    _ = 2 := Set.ncard_pair (by decide)
  exact ((ChoiceFunction.isQuotable_iff_ncard 2 _).mp <|
    (twoQuotaProblem.isQuotableAgent_iff ag 2).mp
      (twoQuotaProblem_isSequentialWithQuotaAgent ag).isQuotableAgent).2 A hLe2

/-- `{.left, .right}` is the unique stable contract set of `twoQuotaProblem`. -/
theorem twoQuotaProblem_isStable_iff (S : Set TwoContract) :
    twoQuotaProblem.IsStable S ↔ S = {.left, .right} := by
  rw [Problem.isStable_iff]
  refine ⟨fun ⟨_, hNB⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · ext ct; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun _ ↦ by cases ct <;> simp, fun _ ↦ by_contra fun hcNot ↦ hNB ct ?_⟩
    rw [Problem.isBlocking_iff]; refine ⟨hcNot, fun ag ha ↦ ?_⟩
    rw [Problem.isDesirableFor_iff, ChoiceFunction.isDesirable_iff, twoQuotaProblem_choice_eq_self]
    exact Or.inr rfl
  · subst hEq
    refine ⟨fun ag ↦ (twoQuotaProblem.isAcceptableFor_iff ag _).mpr
        ((ChoiceFunction.isAcceptable_iff _ _).mpr (twoQuotaProblem_choice_eq_self ag _)),
      fun ct hB ↦ ?_⟩
    have hcNot := ((twoQuotaProblem.isBlocking_iff _ ct).mp hB).1
    cases ct <;> simp at hcNot

/-- Natural projection from simultaneously cloned contracts `(i, j, c)` to the base contract `c`. -/
@[expose] def simulCloneProj : Fin 2 × Fin 2 × TwoContract → TwoContract := fun x ↦ x.2.2

theorem simulCloneProj_def (x : Fin 2 × Fin 2 × TwoContract) : simulCloneProj x = x.2.2 := by rfl

@[simp, grind =] theorem simulCloneProj_apply (i j : Fin 2) (ct : TwoContract) :
    simulCloneProj (i, j, ct) = ct := by rfl

private def simulFirmRank (x : Fin 2 × Fin 2 × TwoContract) : ℕ :=
  2 * twoContractRank x.2.2 + (1 - x.2.1.val)

private def simulWorkerRank (x : Fin 2 × Fin 2 × TwoContract) : ℕ :=
  2 * twoContractRank x.2.2 + (1 - x.1.val)

@[instance_reducible] private def simulFirmLinOrder (i : Fin 2) :
    LinearOrder {x : Fin 2 × Fin 2 × TwoContract // x.1 = i} :=
  LinearOrder.lift' (fun x ↦ simulFirmRank x.val) (by
    rintro ⟨⟨i₁, j₁, c₁⟩, h₁⟩ ⟨⟨i₂, j₂, c₂⟩, h₂⟩ hEq
    apply Subtype.ext; have hi : i₁ = i₂ := h₁.trans h₂.symm; subst hi
    change 2 * twoContractRank c₁ + (1 - j₁.val) = 2 * twoContractRank c₂ + (1 - j₂.val) at hEq
    rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
      cases c₁ <;> cases c₂ <;> first | rfl | exact False.elim (by revert hEq; decide))

@[instance_reducible] private def simulWorkerLinOrder (j : Fin 2) :
    LinearOrder {x : Fin 2 × Fin 2 × TwoContract // x.2.1 = j} :=
  LinearOrder.lift' (fun x ↦ simulWorkerRank x.val) (by
    rintro ⟨⟨i₁, j₁, c₁⟩, h₁⟩ ⟨⟨i₂, j₂, c₂⟩, h₂⟩ hEq
    apply Subtype.ext; have hj : j₁ = j₂ := h₁.trans h₂.symm; subst hj
    change 2 * twoContractRank c₁ + (1 - i₁.val) = 2 * twoContractRank c₂ + (1 - i₂.val) at hEq
    rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl <;>
      cases c₁ <;> cases c₂ <;> first | rfl | exact False.elim (by revert hEq; decide))

/-- Simultaneous two-sided cloning of `twoQuotaProblem`: two firm clones `Fin 2` and two worker
clones `Fin 2` linked by contracts `(i, j, c)`, where every clone has the fiber-prioritized linear
preference ranking `.left` contracts above `.right` contracts and stage `0` above stage `1`. -/
def simulCloneProblem : Problem (Fin 2 ⊕ Fin 2) (Fin 2 × Fin 2 × TwoContract) :=
  Problem.ofBipartite (fun x ↦ x.1) (fun x ↦ x.2.1)
    (fun i ↦ ChoiceFunction.ofLinearOrder (simulFirmLinOrder i))
    (fun i ↦ ChoiceFunction.isPlott_ofLinearOrder (simulFirmLinOrder i))
    (fun j ↦ ChoiceFunction.ofLinearOrder (simulWorkerLinOrder j))
    (fun j ↦ ChoiceFunction.isPlott_ofLinearOrder (simulWorkerLinOrder j))

/-- `simulCloneProblem` is bipartite. -/
theorem simulCloneProblem_isBipartite : simulCloneProblem.IsBipartite :=
  Problem.isBipartite_ofBipartite _ _ _ _ _ _

/-- Every firm clone and every worker clone in `simulCloneProblem` is a linear agent. -/
theorem simulCloneProblem_isLinearAgent (ag : Fin 2 ⊕ Fin 2) :
    simulCloneProblem.IsLinearAgent ag := by
  rw [Problem.isLinearAgent_iff]
  exact ag.casesOn (fun i ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨simulFirmLinOrder i, rfl⟩)
    (fun j ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨simulWorkerLinOrder j, rfl⟩)

private theorem isDesirable_ofLin_iff {X : Type*} (l : LinearOrder X) (A : Set X) (x : X) :
    (ChoiceFunction.ofLinearOrder l).IsDesirable A x ↔ ∀ y ∈ A, @LE.le X l.toLE y x := by
  rw [ChoiceFunction.isDesirable_iff, ChoiceFunction.mem_ofLinearOrder_iff]
  exact ⟨fun ⟨_, h⟩ y hy ↦ h y (Or.inl hy), fun h ↦ ⟨Or.inr rfl,
    fun y hy ↦ hy.elim (h y) fun hEq ↦ (Set.mem_singleton_iff.mp hEq) ▸ l.le_refl x⟩⟩

private theorem simul_isBlocking_iff (S : Set (Fin 2 × Fin 2 × TwoContract))
    (x : Fin 2 × Fin 2 × TwoContract) :
    simulCloneProblem.IsBlocking S x ↔
      x ∉ S ∧
        (∀ y ∈ S, y.1 = x.1 → simulFirmRank y ≤ simulFirmRank x) ∧
        (∀ y ∈ S, y.2.1 = x.2.1 → simulWorkerRank y ≤ simulWorkerRank x) := by
  have hmEq : simulCloneProblem_isBipartite.firm x = x.1 :=
    Frame.firm_ofBipartite (fun z : Fin 2 × Fin 2 × TwoContract ↦ z.1) (fun z ↦ z.2.1) x
  have hwEq : simulCloneProblem_isBipartite.worker x = x.2.1 :=
    Frame.worker_ofBipartite (fun z : Fin 2 × Fin 2 × TwoContract ↦ z.1) (fun z ↦ z.2.1) x
  have hM : ∀ i : Fin 2, (hi : simulCloneProblem.participates (Sum.inl i) x) →
      (simulCloneProblem.IsDesirableFor (Sum.inl i) S x hi ↔
        ∀ y ∈ S, y.1 = i → simulFirmRank y ≤ simulFirmRank x) := fun i hi ↦
    (simulCloneProblem.isDesirableFor_iff (Sum.inl i) S x hi).trans <|
      (isDesirable_ofLin_iff (simulFirmLinOrder i) _ ⟨x, hi⟩).trans
        ⟨fun h y hy hyi ↦ h ⟨y, hyi⟩
            ((Frame.mem_agentMenu_iff simulCloneProblem.toFrame _ S _).mpr hy),
          fun h ⟨y, hyi⟩ hy ↦ h y
            ((Frame.mem_agentMenu_iff simulCloneProblem.toFrame _ S _).mp hy) hyi⟩
  have hW : ∀ j : Fin 2, (hj : simulCloneProblem.participates (Sum.inr j) x) →
      (simulCloneProblem.IsDesirableFor (Sum.inr j) S x hj ↔
        ∀ y ∈ S, y.2.1 = j → simulWorkerRank y ≤ simulWorkerRank x) := fun j hj ↦
    (simulCloneProblem.isDesirableFor_iff (Sum.inr j) S x hj).trans <|
      (isDesirable_ofLin_iff (simulWorkerLinOrder j) _ ⟨x, hj⟩).trans
        ⟨fun h y hy hyj ↦ h ⟨y, hyj⟩
            ((Frame.mem_agentMenu_iff simulCloneProblem.toFrame _ S _).mpr hy),
          fun h ⟨y, hyj⟩ hy ↦ h y
            ((Frame.mem_agentMenu_iff simulCloneProblem.toFrame _ S _).mp hy) hyj⟩
  rw [simulCloneProblem_isBipartite.isBlocking_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun h ↦ (hM x.1 rfl).mp (by simpa only [hmEq] using h),
      fun h ↦ by simpa only [hmEq] using (hM x.1 rfl).mpr h⟩
  · exact ⟨fun h ↦ (hW x.2.1 rfl).mp (by simpa only [hwEq] using h),
      fun h ↦ by simpa only [hwEq] using (hW x.2.1 rfl).mpr h⟩

/-- Exact characterization of stability in `simulCloneProblem`: `{(0, 0, .left), (1, 1, .left)}` is
the unique stable contract set, as every clone selects a `.left` contract. -/
theorem simulCloneProblem_isStable_iff (S : Set (Fin 2 × Fin 2 × TwoContract)) :
    simulCloneProblem.IsStable S ↔ S = {(0, 0, .left), (1, 1, .left)} := by
  refine ⟨fun hSt ↦ ?_, fun hEq ↦ ?_⟩
  · rcases (simulCloneProblem.isStable_iff S).mp hSt with ⟨hAcc, hNB⟩
    have hSubInl : ∀ i : Fin 2, (S ∩ simulCloneProblem.contractsOf (Sum.inl i)).Subsingleton :=
      fun i ↦ ((simulCloneProblem_isLinearAgent (Sum.inl i)).isAcceptableFor_iff_subsingleton S).mp
        (hAcc (Sum.inl i))
    have hSubInr : ∀ j : Fin 2, (S ∩ simulCloneProblem.contractsOf (Sum.inr j)).Subsingleton :=
      fun j ↦ ((simulCloneProblem_isLinearAgent (Sum.inr j)).isAcceptableFor_iff_subsingleton S).mp
        (hAcc (Sum.inr j))
    have h00 : (0, 0, TwoContract.left) ∈ S := by_contra fun hNot ↦
      hNB (0, 0, .left) <| (simul_isBlocking_iff S (0, 0, .left)).mpr
        ⟨hNot, fun ⟨i, j, ct⟩ _ _ ↦ by cases ct <;> simp [simulFirmRank, twoContractRank] <;> omega,
          fun ⟨i, j, ct⟩ _ _ ↦ by cases ct <;> simp [simulWorkerRank, twoContractRank] <;> omega⟩
    have hOther11 : ∀ x ∈ S, x ≠ (0, 0, .left) → x.1 = 1 ∧ x.2.1 = 1 := by
      rintro ⟨i, j, ct⟩ hx hxNe
      have hiNe0 : i ≠ 0 := fun hi0 ↦ hxNe <|
        hSubInl 0 ⟨hx, (simulCloneProblem.mem_contractsOf_iff _ _).mpr hi0⟩
          ⟨h00, (simulCloneProblem.mem_contractsOf_iff _ _).mpr rfl⟩
      have hjNe0 : j ≠ 0 := fun hj0 ↦ hxNe <|
        hSubInr 0 ⟨hx, (simulCloneProblem.mem_contractsOf_iff _ _).mpr hj0⟩
          ⟨h00, (simulCloneProblem.mem_contractsOf_iff _ _).mpr rfl⟩
      exact ⟨(fin2_cases i).resolve_left hiNe0, (fin2_cases j).resolve_left hjNe0⟩
    have h11 : (1, 1, TwoContract.left) ∈ S := by
      by_contra hNot
      refine hNB (1, 1, .left) <| (simul_isBlocking_iff S (1, 1, .left)).mpr
        ⟨hNot, fun y hy hy1 ↦ ?_, fun y hy hy1 ↦ ?_⟩ <;>
        (have hyNe00 : y ≠ (0, 0, .left) := fun hEq ↦ by rw [hEq] at hy1; revert hy1; decide
         rcases y with ⟨i, j, ct⟩
         rcases hOther11 (i, j, ct) hy hyNe00 with ⟨rfl, rfl⟩
         cases ct <;> decide)
    refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ hx.elim (· ▸ h00)
      fun h1 ↦ (Set.mem_singleton_iff.mp h1) ▸ h11
    by_cases hx0 : x = (0, 0, .left)
    · exact Or.inl hx0
    · have hi1 : x.1 = 1 := (hOther11 x hx hx0).1
      exact Or.inr (Set.mem_singleton_iff.mpr <|
        hSubInl 1 ⟨hx, (simulCloneProblem.mem_contractsOf_iff _ _).mpr hi1⟩
          ⟨h11, (simulCloneProblem.mem_contractsOf_iff _ _).mpr rfl⟩)
  · subst hEq; rw [Problem.isStable_iff]
    refine ⟨fun ag ↦ ((simulCloneProblem_isLinearAgent ag).isAcceptableFor_iff_subsingleton _).mpr
        fun x hx y hy ↦ ?_,
      fun ⟨i, j, ct⟩ hB ↦ ?_⟩
    · have hxMem := (simulCloneProblem.mem_contractsOf_iff ag x).mp hx.2
      have hyMem := (simulCloneProblem.mem_contractsOf_iff ag y).mp hy.2
      rcases hx.1 with rfl | hx1 <;> rcases hy.1 with rfl | hy1
      · rfl
      · rw [Set.mem_singleton_iff.mp hy1] at hyMem ⊢
        cases ag <;> (have h01 := hxMem.trans hyMem.symm; revert h01; decide)
      · rw [Set.mem_singleton_iff.mp hx1] at hxMem ⊢
        cases ag <;> (have h10 := hxMem.trans hyMem.symm; revert h10; decide)
      · exact (Set.mem_singleton_iff.mp hx1).trans (Set.mem_singleton_iff.mp hy1).symm
    · rcases (simul_isBlocking_iff _ (i, j, ct)).mp hB with ⟨hxNot, hM, hW⟩
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> cases ct <;>
        first
        | exact hxNot (Or.inl rfl)
        | exact hxNot (Or.inr (Set.mem_singleton _))
        | (have h := hM (0, 0, .left) (Or.inl rfl) rfl; revert h; decide)
        | (have h := hW (0, 0, .left) (Or.inl rfl) rfl; revert h; decide)
        | (have h := hM (1, 1, .left) (Or.inr (Set.mem_singleton _)) rfl; revert h; decide)

/-- `simulCloneProblem` admits at least one stable contract system. -/
theorem nonempty_stableSystem_simulCloneProblem : Nonempty (StableSystem simulCloneProblem) :=
  ⟨⟨{(0, 0, .left), (1, 1, .left)}, (simulCloneProblem_isStable_iff _).mpr rfl⟩⟩

/-- Every stable system of `simulCloneProblem` projects to `{.left}` (omitting `.right`). -/
theorem image_simulCloneProj_contracts (S : StableSystem simulCloneProblem) :
    simulCloneProj '' S.contracts = {.left} := by
  rw [(simulCloneProblem_isStable_iff S.contracts).mp S.isStable]; ext ct; simp [simulCloneProj]

/-- Simultaneous cloning of both firms and workers destroys projection stability: for every stable
system `S` of `simulCloneProblem`, its projection `simulCloneProj '' S.contracts` is unstable in
`twoQuotaProblem`. -/
theorem not_isStable_image_simulCloneProj (S : StableSystem simulCloneProblem) :
    ¬ twoQuotaProblem.IsStable (simulCloneProj '' S.contracts) := by
  rw [image_simulCloneProj_contracts S, twoQuotaProblem_isStable_iff]
  intro hEq
  have hMem : TwoContract.right ∈ ({.left, .right} : Set TwoContract) :=
    Or.inr (Set.mem_singleton _)
  rw [← hEq] at hMem; simp at hMem

/-- Simultaneous cloning of both firms and workers also fails projection injectivity on every stable
system `S` of `simulCloneProblem`. -/
theorem not_injOn_simulCloneProj (S : StableSystem simulCloneProblem) :
    ¬ Set.InjOn simulCloneProj S.contracts := by
  rw [(simulCloneProblem_isStable_iff S.contracts).mp S.isStable]
  intro hInj; have hEq := hInj (Or.inl rfl) (Or.inr (Set.mem_singleton _)) rfl; revert hEq; decide

end SimultaneousCloningExample

/-! ### Failure of Quotability and Sequentiality of a Modified Firm After Worker Disaggregation -/

section ModifiedFirmNonQuotableExample

/-- Firms in the modified-firm counterexample: sequential quota-`2` firm `m` and auxiliary linear
firm `mAux`. -/
inductive NonQuotFirm : Type | m | mAux deriving DecidableEq

/-- Workers in the modified-firm counterexample: sequential quota-`2` worker `w0` and linear worker
`w1`. -/
inductive NonQuotWorker : Type | w0 | w1 deriving DecidableEq

/-- Contracts in the modified-firm counterexample: `e` between `(m, w0)`, `f` between `(m, w1)`, and
`g` between `(mAux, w0)`. -/
inductive NonQuotContract : Type | e | f | g deriving DecidableEq

/-- `NonQuotFirm` is finite. -/
instance instFiniteNonQuotFirm : Finite NonQuotFirm :=
  Finite.of_injective (fun | .m => true | .mAux => false)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- `NonQuotWorker` is finite. -/
instance instFiniteNonQuotWorker : Finite NonQuotWorker :=
  Finite.of_injective (fun | .w0 => true | .w1 => false)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- `NonQuotContract` is finite. -/
instance instFiniteNonQuotContract : Finite NonQuotContract :=
  Finite.of_injective (fun | .e => (0 : Fin 3) | .f => 1 | .g => 2)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- Firm endpoint map on `NonQuotContract`. -/
@[expose] def nonQuotFirm : NonQuotContract → NonQuotFirm | .e | .f => .m | .g => .mAux

/-- Worker endpoint map on `NonQuotContract`. -/
@[expose] def nonQuotWorker : NonQuotContract → NonQuotWorker | .e | .g => .w0 | .f => .w1

/-- Preference rank on `NonQuotContract` ordering `e > f > g`. -/
@[expose] def nonQuotContractRank : NonQuotContract → ℕ | .e => 2 | .f => 1 | .g => 0

/-- Linear order on incident contracts of each firm in `NonQuotFirm`. -/
@[instance_reducible] def nonQuotFirmLinOrder (fm : NonQuotFirm) :
    LinearOrder {ct : NonQuotContract // nonQuotFirm ct = fm} :=
  LinearOrder.lift' (fun ct ↦ nonQuotContractRank ct.val)
    (by rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext; cases x <;> cases y <;>
        simp [nonQuotContractRank] at h ⊢)

/-- Linear order on incident contracts of each worker in `NonQuotWorker`. -/
@[instance_reducible] def nonQuotWorkerLinOrder (wk : NonQuotWorker) :
    LinearOrder {ct : NonQuotContract // nonQuotWorker ct = wk} :=
  LinearOrder.lift' (fun ct ↦ nonQuotContractRank ct.val)
    (by rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext; cases x <;> cases y <;>
        simp [nonQuotContractRank] at h ⊢)

/-- Bipartite stability problem in which every firm and every worker is sequential: firm `m` has
quota `2` on `{e, f}`, worker `w0` has quota `2` on `{e, g}`, firm `mAux` is linear on `{g}`, and
worker `w1` is linear on `{f}`. -/
def firmNonQuotableProblem : Problem (NonQuotFirm ⊕ NonQuotWorker) NonQuotContract :=
  Problem.ofBipartite nonQuotFirm nonQuotWorker
    (fun | .m => ChoiceFunction.responsive (nonQuotFirmLinOrder .m) 2
         | .mAux => ChoiceFunction.ofLinearOrder (nonQuotFirmLinOrder .mAux))
    (fun | .m => ChoiceFunction.isPlott_responsive (nonQuotFirmLinOrder .m) 2
         | .mAux => ChoiceFunction.isPlott_ofLinearOrder (nonQuotFirmLinOrder .mAux))
    (fun | .w0 => ChoiceFunction.responsive (nonQuotWorkerLinOrder .w0) 2
         | .w1 => ChoiceFunction.ofLinearOrder (nonQuotWorkerLinOrder .w1))
    (fun | .w0 => ChoiceFunction.isPlott_responsive (nonQuotWorkerLinOrder .w0) 2
         | .w1 => ChoiceFunction.isPlott_ofLinearOrder (nonQuotWorkerLinOrder .w1))

/-- `firmNonQuotableProblem` has a bipartite frame. -/
theorem firmNonQuotableProblem_isBipartite : firmNonQuotableProblem.IsBipartite :=
  Problem.isBipartite_ofBipartite _ _ _ _ _ _

/-- Firm `.m` in `firmNonQuotableProblem` is sequential with quota `2`. -/
theorem firmNonQuotableProblem_isSequentialWithQuota_m :
    firmNonQuotableProblem.IsSequentialWithQuotaAgent (Sum.inl .m) 2 := by
  rw [Problem.isSequentialWithQuotaAgent_iff, ChoiceFunction.isSequentialWithQuota_iff]
  exact ⟨by decide, fun _ ↦ ChoiceFunction.ofLinearOrder (nonQuotFirmLinOrder .m),
    fun _ ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨_, rfl⟩, ChoiceFunction.responsive_def _ 2⟩

/-- Worker `.w0` in `firmNonQuotableProblem` is sequential with quota `2`. -/
theorem firmNonQuotableProblem_isSequentialWithQuota_w0 :
    firmNonQuotableProblem.IsSequentialWithQuotaAgent (Sum.inr .w0) 2 := by
  rw [Problem.isSequentialWithQuotaAgent_iff, ChoiceFunction.isSequentialWithQuota_iff]
  exact ⟨by decide, fun _ ↦ ChoiceFunction.ofLinearOrder (nonQuotWorkerLinOrder .w0),
    fun _ ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨_, rfl⟩, ChoiceFunction.responsive_def _ 2⟩

/-- Every agent in `firmNonQuotableProblem` is sequential. -/
theorem firmNonQuotableProblem_isSequentialAgent (ag : NonQuotFirm ⊕ NonQuotWorker) :
    firmNonQuotableProblem.IsSequentialAgent ag := by
  rcases ag with (_ | _) | (_ | _)
  · exact firmNonQuotableProblem_isSequentialWithQuota_m.isSequentialAgent
  · exact Problem.IsLinearAgent.isSequentialAgent
      ((firmNonQuotableProblem.isLinearAgent_iff _).mpr <|
        (ChoiceFunction.isLinear_iff _).mpr ⟨nonQuotFirmLinOrder .mAux, rfl⟩)
  · exact firmNonQuotableProblem_isSequentialWithQuota_w0.isSequentialAgent
  · exact Problem.IsLinearAgent.isSequentialAgent
      ((firmNonQuotableProblem.isLinearAgent_iff _).mpr <|
        (ChoiceFunction.isLinear_iff _).mpr ⟨nonQuotWorkerLinOrder .w1, rfl⟩)

private theorem not_isLinear_of_seqQuotaTwo_pair {ag : NonQuotFirm ⊕ NonQuotWorker}
    (hSeq2 : firmNonQuotableProblem.IsSequentialWithQuotaAgent ag 2)
    (x y : firmNonQuotableProblem.AgentContract ag) (hxy : x ≠ y) :
    ¬ firmNonQuotableProblem.IsLinearAgent ag := by
  intro hLin
  have hQ1 := (ChoiceFunction.isQuotable_iff_ncard 1 _).mp <|
    (firmNonQuotableProblem.isQuotableAgent_iff ag 1).mp hLin.isQuotableAgent_one
  have hQ2 := (ChoiceFunction.isQuotable_iff_ncard 2 _).mp <|
    (firmNonQuotableProblem.isQuotableAgent_iff ag 2).mp hSeq2.isQuotableAgent
  have hCard : ({x, y} : Set _).ncard = 2 := Set.ncard_pair hxy
  have h1 := hQ1.1 {x, y} (by omega); have h2 := hQ2.1 {x, y} (by omega); omega

/-- Firm `.m` in `firmNonQuotableProblem` is genuinely non-linear (its quota `2` is realized on
`{e, f}`). -/
theorem firmNonQuotableProblem_not_isLinear_m :
    ¬ firmNonQuotableProblem.IsLinearAgent (Sum.inl .m) :=
  not_isLinear_of_seqQuotaTwo_pair firmNonQuotableProblem_isSequentialWithQuota_m
    ⟨.e, rfl⟩ ⟨.f, rfl⟩ (by intro h; cases Subtype.ext_iff.mp h)

/-- Worker `.w0` in `firmNonQuotableProblem` is genuinely non-linear (its quota `2` is realized on
`{e, g}`). -/
theorem firmNonQuotableProblem_not_isLinear_w0 :
    ¬ firmNonQuotableProblem.IsLinearAgent (Sum.inr .w0) :=
  not_isLinear_of_seqQuotaTwo_pair firmNonQuotableProblem_isSequentialWithQuota_w0
    ⟨.e, rfl⟩ ⟨.g, rfl⟩ (by intro h; cases Subtype.ext_iff.mp h)

/-- Linear stage choice function of worker `.w0` in `firmNonQuotableProblem`. -/
def w0StageChoice : ChoiceFunction (firmNonQuotableProblem.AgentContract (Sum.inr .w0)) :=
  ChoiceFunction.ofLinearOrder (nonQuotWorkerLinOrder .w0)

/-- `w0StageChoice` is a Plott choice function. -/
theorem isPlott_w0StageChoice : w0StageChoice.IsPlott :=
  ChoiceFunction.isPlott_ofLinearOrder (nonQuotWorkerLinOrder .w0)

/-- Worker `.w0`'s choice function in `firmNonQuotableProblem` decomposes as
`w0StageChoice * w0StageChoice`. -/
theorem choice_w0_eq_seq :
    firmNonQuotableProblem.choice (Sum.inr .w0) = w0StageChoice.seq w0StageChoice := by
  change ChoiceFunction.responsive (nonQuotWorkerLinOrder .w0) 2 = _
  rw [ChoiceFunction.responsive_def, ChoiceFunction.seqFin_two]; rfl

/-- Two-stage disaggregation of sequential worker `Sum.inr .w0` in `firmNonQuotableProblem`. -/
@[expose] noncomputable def firmNonQuotableDisagg :
    Problem (DisaggAgent (NonQuotFirm ⊕ NonQuotWorker) (Sum.inr .w0))
      (DisaggContract firmNonQuotableProblem (Sum.inr .w0)) :=
  firmNonQuotableProblem.disaggProblem (Sum.inr .w0) w0StageChoice w0StageChoice
    isPlott_w0StageChoice isPlott_w0StageChoice

/-- Avatar `m̃` of firm `.m` in `firmNonQuotableDisagg`. -/
@[expose] def modifiedFirmAvatar : DisaggAgent (NonQuotFirm ⊕ NonQuotWorker) (Sum.inr .w0) :=
  Sum.inl ⟨Sum.inl .m, Sum.inl_ne_inr⟩

private abbrev ModAvatarContract : Type :=
  (firmNonQuotableProblem.disaggFrame (Sum.inr .w0)).AgentContract
    (Sum.inl ⟨Sum.inl .m, Sum.inl_ne_inr⟩)

private def modContractE0 : ModAvatarContract := ⟨.clone 0 ⟨.e, rfl⟩, rfl⟩
private def modContractE1 : ModAvatarContract := ⟨.clone 1 ⟨.e, rfl⟩, rfl⟩
private def modContractF : ModAvatarContract := ⟨.rest ⟨.f, by intro h; cases h⟩, rfl⟩

private theorem modContractE0_ne_E1 : modContractE0 ≠ modContractE1 := fun h ↦ by
  have hs := congrArg DisaggContract.stage (congrArg Subtype.val h); revert hs; decide

private theorem modContractE0_ne_F : modContractE0 ≠ modContractF := fun h ↦ by
  have hp := congrArg DisaggContract.proj (congrArg Subtype.val h); revert hp; decide

private theorem modContractE1_ne_F : modContractE1 ≠ modContractF := fun h ↦ by
  have hp := congrArg DisaggContract.proj (congrArg Subtype.val h); revert hp; decide

/-- The modified firm avatar `modifiedFirmAvatar` participates in exactly `3` disaggregated
contracts (`{e₁, e₂, f̃}`). -/
theorem ncard_univ_modifiedFirmAvatar :
    (Set.univ : Set (firmNonQuotableDisagg.AgentContract modifiedFirmAvatar)).ncard = 3 := by
  change (Set.univ : Set ModAvatarContract).ncard = 3
  have hUniv : (Set.univ : Set ModAvatarContract) = {modContractE0, modContractE1, modContractF} :=
    by
      ext ⟨te, hm⟩
      simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      cases te with
      | rest er =>
        rcases er with ⟨ct, hcNotW0⟩
        cases ct with
        | e | g => exact (hcNotW0 rfl).elim
        | f => exact Or.inr (Or.inr (Subtype.ext rfl))
      | clone i ec =>
        rcases ec with ⟨ct, hcW0⟩
        cases ct with
        | f => cases hcW0
        | g => have hmEq : nonQuotFirm .g = .m := hm; cases hmEq
        | e =>
          exact (fin2_cases i).imp (fun h0 ↦ by subst h0; exact Subtype.ext rfl)
            (fun h1 ↦ Or.inl (by subst h1; exact Subtype.ext rfl))
  rw [hUniv, Set.ncard_insert_of_notMem (by simp [modContractE0_ne_E1, modContractE0_ne_F]),
    Set.ncard_pair modContractE1_ne_F]

/-- After disaggregating sequential worker `.w0`, the modified firm avatar's choice function
`C̃_{m̃}` is not `r`-quotable for any `r : ℕ`: it selects `1` contract from `{e₁, e₂}` (same fiber
over `e`) yet `2` contracts from `{e₁, f̃}` (distinct fibers over `e` and `f`). -/
theorem not_isQuotable_modifiedFirmAvatar (r : ℕ) :
    ¬ (firmNonQuotableDisagg.choice modifiedFirmAvatar).IsQuotable r := by
  intro hQuot
  let mSub : {ag : NonQuotFirm ⊕ NonQuotWorker // ag ≠ Sum.inr .w0} := ⟨Sum.inl .m, Sum.inl_ne_inr⟩
  have hLinFib : ∀ x : firmNonQuotableProblem.AgentContract mSub.val,
      (ChoiceFunction.ofLinearOrder
        (firmNonQuotableProblem.disaggFirmFiberLinearOrder (Sum.inr .w0) mSub x)).IsLinear :=
    fun x ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨_, rfl⟩
  have hCard₁ : ({modContractE0, modContractE1} : Set ModAvatarContract).ncard = 2 :=
    Set.ncard_pair modContractE0_ne_E1
  have hCard₂ : ({modContractE0, modContractF} : Set ModAvatarContract).ncard = 2 :=
    Set.ncard_pair modContractE0_ne_F
  let p := firmNonQuotableProblem.disaggFirmProj (Sum.inr .w0) mSub
  have hE0 : p modContractE0 = ⟨.e, rfl⟩ := Subtype.ext rfl
  have hE1 : p modContractE1 = ⟨.e, rfl⟩ := Subtype.ext rfl
  have hF : p modContractF = ⟨.f, rfl⟩ := Subtype.ext rfl
  have hImg₁ : p '' ({modContractE0, modContractE1} : Set ModAvatarContract) = {⟨.e, rfl⟩} := by
    rw [Set.image_pair, hE0, hE1, Set.pair_eq_singleton]
  have hImg₂ : p '' ({modContractE0, modContractF} : Set ModAvatarContract) =
      {⟨.e, rfl⟩, ⟨.f, rfl⟩} := by rw [Set.image_pair, hE0, hF]
  have hQ2M := (ChoiceFunction.isQuotable_iff_ncard 2 _).mp <|
    (firmNonQuotableProblem.isQuotableAgent_iff _ 2).mp
      firmNonQuotableProblem_isSequentialWithQuota_m.isQuotableAgent
  let Ctilde : ChoiceFunction ModAvatarContract := firmNonQuotableDisagg.choice modifiedFirmAvatar
  have hQuot' : Ctilde.IsQuotable r := hQuot
  have hChoiceEq : Ctilde = ChoiceFunction.integrate p
      (firmNonQuotableProblem.choice mSub.val)
      (fun x ↦ ChoiceFunction.ofLinearOrder
        (firmNonQuotableProblem.disaggFirmFiberLinearOrder (Sum.inr .w0) mSub x)) :=
    firmNonQuotableProblem.choice_disaggProblem_inl (Sum.inr .w0)
      w0StageChoice w0StageChoice isPlott_w0StageChoice isPlott_w0StageChoice mSub
  have hChoiceB₁ : (Ctilde {modContractE0, modContractE1}).ncard = 1 := by
    rw [hChoiceEq, ChoiceFunction.ncard_integrate hLinFib, hImg₁,
      hQ2M.2 {⟨.e, rfl⟩} (by rw [Set.ncard_singleton]; decide), Set.ncard_singleton]
  have hChoiceB₂ : (Ctilde {modContractE0, modContractF}).ncard = 2 := by
    have hPairCard :
        ({⟨.e, rfl⟩, ⟨.f, rfl⟩} :
          Set (firmNonQuotableProblem.AgentContract (Sum.inl .m))).ncard = 2 :=
      Set.ncard_pair (by intro h; cases Subtype.ext_iff.mp h)
    rw [hChoiceEq, ChoiceFunction.ncard_integrate hLinFib, hImg₂, hQ2M.1 _ (by omega)]
  have hMin₁ := hQuot'.ncard_apply {modContractE0, modContractE1}
  have hMin₂ := hQuot'.ncard_apply {modContractE0, modContractF}
  rw [hChoiceB₁, hCard₁] at hMin₁; rw [hChoiceB₂, hCard₂] at hMin₂; omega

/-- Agent-level formulation: `modifiedFirmAvatar` is not `r`-quotable for any `r : ℕ`. -/
theorem not_isQuotableAgent_modifiedFirmAvatar (r : ℕ) :
    ¬ firmNonQuotableDisagg.IsQuotableAgent modifiedFirmAvatar r := by
  rw [Problem.isQuotableAgent_iff]; exact not_isQuotable_modifiedFirmAvatar r

/-- After disaggregating sequential worker `.w0`, the modified firm avatar's choice function
`C̃_{m̃}` is no longer sequential (despite firm `.m` being sequential of quota `2` in
`firmNonQuotableProblem`). -/
theorem not_isSequential_modifiedFirmAvatar :
    ¬ (firmNonQuotableDisagg.choice modifiedFirmAvatar).IsSequential := by
  intro hSeq; rcases (ChoiceFunction.isSequential_iff _).mp hSeq with ⟨r, hr⟩
  exact not_isQuotable_modifiedFirmAvatar r hr.isQuotable

/-- Agent-level formulation: `modifiedFirmAvatar` is not a sequential agent in
`firmNonQuotableDisagg`. -/
theorem not_isSequentialAgent_modifiedFirmAvatar :
    ¬ firmNonQuotableDisagg.IsSequentialAgent modifiedFirmAvatar := by
  rw [Problem.isSequentialAgent_iff]; exact not_isSequential_modifiedFirmAvatar

end ModifiedFirmNonQuotableExample

/-! ### Chambers–Yenmez Non-Sequential Quotable Plott Choice Function -/

namespace ChoiceFunction

section ChambersYenmez

/-- Base linear order on `Fin 6` ranking `0 > 1 > 2 > 3 > 4 > 5` (`x ≤ y ↔ y.val ≤ x.val`). -/
@[instance_reducible] private def cyBaseOrder : LinearOrder (Fin 6) :=
  LinearOrder.lift' (fun x : Fin 6 ↦ 5 - x.val) (by
    intro x y h; dsimp only at h
    have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega))

private def cyMenuZero : Set (Fin 6) := {0, 4, 5}
private def cyMenuOne : Set (Fin 6) := {1, 4, 5}

/-- Explicit six-element Chambers–Yenmez choice function on `Fin 6`: coincides with the `2`-quota
responsive choice function of `0 > 1 > 2 > 3 > 4 > 5` on every menu except `{0, 4, 5} ↦ {0, 5}` and
`{1, 4, 5} ↦ {1, 5}`. -/
noncomputable def cyChoice : ChoiceFunction (Fin 6) where
  choice A :=
    @ite _ (A = cyMenuZero) (Classical.propDecidable _) {0, 5}
      (@ite _ (A = cyMenuOne) (Classical.propDecidable _) {1, 5} (responsive cyBaseOrder 2 A))
  subset_self A := by
    classical
    change (if A = cyMenuZero then ({0, 5} : Set (Fin 6))
      else if A = cyMenuOne then {1, 5} else responsive cyBaseOrder 2 A) ⊆ A
    split_ifs with h0 h1
    · subst h0; intro x hx; exact hx.elim (· ▸ Or.inl rfl) (Or.inr ∘ Or.inr)
    · subst h1; intro x hx; exact hx.elim (· ▸ Or.inl rfl) (Or.inr ∘ Or.inr)
    · exact (responsive cyBaseOrder 2).apply_subset A

private theorem cyMenuZero_ne_cyMenuOne : cyMenuZero ≠ cyMenuOne := fun h ↦ by
  have h0 : (0 : Fin 6) ∈ cyMenuZero := Or.inl rfl; rw [h] at h0; simp [cyMenuOne] at h0

private theorem cyChoice_eq_zero : cyChoice cyMenuZero = {0, 5} := by
  classical
  change (if cyMenuZero = cyMenuZero then ({0, 5} : Set (Fin 6))
    else if cyMenuZero = cyMenuOne then {1, 5} else responsive cyBaseOrder 2 cyMenuZero) = {0, 5}
  split_ifs <;> simp_all

private theorem cyChoice_eq_one : cyChoice cyMenuOne = {1, 5} := by
  classical
  change (if cyMenuOne = cyMenuZero then ({0, 5} : Set (Fin 6))
    else if cyMenuOne = cyMenuOne then {1, 5} else responsive cyBaseOrder 2 cyMenuOne) = {1, 5}
  split_ifs with h0
  · exact (cyMenuZero_ne_cyMenuOne h0.symm).elim
  · rfl
  · simp_all

private theorem cyChoice_of_ne {A : Set (Fin 6)} (h0 : A ≠ cyMenuZero) (h1 : A ≠ cyMenuOne) :
    cyChoice A = responsive cyBaseOrder 2 A := by
  classical
  change (if A = cyMenuZero then ({0, 5} : Set (Fin 6))
    else if A = cyMenuOne then {1, 5} else responsive cyBaseOrder 2 A) = responsive cyBaseOrder 2 A
  split_ifs <;> simp_all

private theorem ncard_triple_45 {k : Fin 6} (hk4 : k ≠ 4) (hk5 : k ≠ 5) :
    ({k, 4, 5} : Set (Fin 6)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hk4, hk5]), Set.ncard_pair (by decide)]

/-- `cyChoice` is `2`-quotable. -/
theorem isQuotable_cyChoice : cyChoice.IsQuotable 2 := by
  have hR := (isQuotable_iff_ncard 2 _).mp (isQuotable_responsive cyBaseOrder 2)
  rw [isQuotable_iff_ncard]
  refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · by_cases h0 : A = cyMenuZero
    · subst h0; rw [cyChoice_eq_zero]; exact Set.ncard_pair (by decide)
    · by_cases h1 : A = cyMenuOne
      · subst h1; rw [cyChoice_eq_one]; exact Set.ncard_pair (by decide)
      · rw [cyChoice_of_ne h0 h1]; exact hR.1 A hA
  · have h0 : A ≠ cyMenuZero := fun h ↦ by
      rw [h] at hA; have hc := ncard_triple_45 (k := 0) (by decide) (by decide)
      change cyMenuZero.ncard = 3 at hc; omega
    have h1 : A ≠ cyMenuOne := fun h ↦ by
      rw [h] at hA; have hc := ncard_triple_45 (k := 1) (by decide) (by decide)
      change cyMenuOne.ncard = 3 at hc; omega
    rw [cyChoice_of_ne h0 h1]; exact hR.2 A hA

private theorem val_le_of_mem_cyResponsive {A : Set (Fin 6)} {b : ℕ} {u v : Fin 6}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (hub : u.val ≤ b) (hvb : v.val ≤ b)
    {x : Fin 6} (hx : x ∈ responsive cyBaseOrder 2 A) : x.val ≤ b := by
  rw [responsive_def, seqFin_two, seq_apply] at hx
  rcases hx with hx1 | hx2
  · have hle : 5 - u.val ≤ 5 - x.val := ((mem_ofLinearOrder_iff cyBaseOrder A x).mp hx1).2 u hu
    omega
  · by_cases hu1 : u ∈ ofLinearOrder cyBaseOrder A
    · have hvNot1 : v ∉ ofLinearOrder cyBaseOrder A := fun hv1 ↦
        huv (subsingleton_ofLinearOrder cyBaseOrder A hu1 hv1)
      have hle : 5 - v.val ≤ 5 - x.val :=
        ((mem_ofLinearOrder_iff cyBaseOrder _ x).mp hx2).2 v ⟨hv, hvNot1⟩
      omega
    · have hle : 5 - u.val ≤ 5 - x.val :=
        ((mem_ofLinearOrder_iff cyBaseOrder _ x).mp hx2).2 u ⟨hu, hu1⟩
      omega

private theorem cyResponsive_inter_triple_subset_singleton {A : Set (Fin 6)} {k : Fin 6}
    (hk : k.val ≤ 3) (hSub : ({k, 4, 5} : Set (Fin 6)) ⊆ A) (hNe : A ≠ {k, 4, 5}) :
    responsive cyBaseOrder 2 A ∩ {k, 4, 5} ⊆ {k} := by
  have hEx : ∃ z ∈ A, z ∉ ({k, 4, 5} : Set (Fin 6)) := by
    by_contra hAll; push Not at hAll; exact hNe (Set.Subset.antisymm hAll hSub)
  rcases hEx with ⟨z, hzA, hzNot⟩
  have hzk : k ≠ z := fun hEq ↦ hzNot (hEq ▸ Or.inl rfl)
  have hzb : z.val ≤ 3 := by
    have hlt := z.isLt
    have hne4 : z.val ≠ 4 := fun h ↦ hzNot (Fin.ext (a := z) (b := 4) h ▸ Or.inr (Or.inl rfl))
    have hne5 : z.val ≠ 5 := fun h ↦ hzNot (Fin.ext (a := z) (b := 5) h ▸ Or.inr (Or.inr rfl))
    omega
  rintro x ⟨hxR, hxM⟩
  have hxle3 : x.val ≤ 3 := val_le_of_mem_cyResponsive (hSub (Or.inl rfl)) hzA hzk hk hzb hxR
  rcases hxM with rfl | rfl | hx5
  · exact Set.mem_singleton x
  · omega
  · rw [Set.mem_singleton_iff.mp hx5] at hxle3; omega

private theorem eq_pair_of_subset_triple {B : Set (Fin 6)} {k : Fin 6}
    (hSub1 : ({k, 5} : Set (Fin 6)) ⊆ B) (hSub2 : B ⊆ {k, 4, 5}) (hNe : B ≠ {k, 4, 5}) :
    B = {k, 5} := by
  have hB4 : (4 : Fin 6) ∉ B := fun h4 ↦ hNe <| Set.Subset.antisymm hSub2 fun x hx ↦ by
    rcases hx with rfl | rfl | hx5
    · exact hSub1 (Or.inl rfl)
    · exact h4
    · rw [Set.mem_singleton_iff.mp hx5]; exact hSub1 (Or.inr (Set.mem_singleton 5))
  exact Set.Subset.antisymm (fun x hx ↦ by
    rcases hSub2 hx with rfl | rfl | hx5
    · exact Or.inl rfl
    · exact (hB4 hx).elim
    · exact Or.inr hx5) hSub1

private theorem not_responsive_subset_triple {A : Set (Fin 6)} {k : Fin 6}
    (hk : k.val ≤ 3) (hk4 : k ≠ 4) (hk5 : k ≠ 5)
    (hSub : ({k, 4, 5} : Set (Fin 6)) ⊆ A) (hNe : A ≠ {k, 4, 5}) :
    ¬ (responsive cyBaseOrder 2 A ⊆ {k, 4, 5}) := by
  intro hRSub
  have hSubSing : responsive cyBaseOrder 2 A ⊆ {k} := fun x hx ↦
    cyResponsive_inter_triple_subset_singleton hk hSub hNe ⟨hx, hRSub hx⟩
  have hCardA : 3 ≤ A.ncard := by
    rw [← ncard_triple_45 hk4 hk5]; exact Set.ncard_le_ncard hSub (Set.toFinite A)
  have hCard2 : (responsive cyBaseOrder 2 A).ncard = 2 :=
    ((isQuotable_iff_ncard 2 _).mp (isQuotable_responsive cyBaseOrder 2)).1 A (by omega)
  have hCardLe1 : (responsive cyBaseOrder 2 A).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hSubSing (Set.toFinite _)
  omega

/-- `cyChoice` is a Plott choice function (consistent and substitutable). -/
theorem isPlott_cyChoice : cyChoice.IsPlott := by
  have hRPlott := (isPlott_iff _).mp (isPlott_responsive cyBaseOrder 2)
  have hRCons := (isConsistent_iff _).mp hRPlott.1
  have hRSub := (isSubstitutable_iff _).mp hRPlott.2
  have hCyQuot := (isQuotable_iff_ncard 2 _).mp isQuotable_cyChoice
  rw [isPlott_iff, isConsistent_iff, isSubstitutable_iff]
  refine ⟨fun A B hCAB hBA ↦ ?_, fun A B hBA ↦ ?_⟩
  · by_cases hA0 : A = cyMenuZero
    · subst hA0; rw [cyChoice_eq_zero] at hCAB ⊢
      by_cases hB0 : B = cyMenuZero
      · subst hB0; exact cyChoice_eq_zero
      · rw [eq_pair_of_subset_triple hCAB hBA hB0]
        exact hCyQuot.2 {0, 5} (by rw [Set.ncard_pair (by decide)])
    · by_cases hA1 : A = cyMenuOne
      · subst hA1; rw [cyChoice_eq_one] at hCAB ⊢
        by_cases hB1 : B = cyMenuOne
        · subst hB1; exact cyChoice_eq_one
        · rw [eq_pair_of_subset_triple hCAB hBA hB1]
          exact hCyQuot.2 {1, 5} (by rw [Set.ncard_pair (by decide)])
      · rw [cyChoice_of_ne hA0 hA1] at hCAB ⊢
        have hB0 : B ≠ cyMenuZero := fun hB ↦ by
          subst hB; exact not_responsive_subset_triple (k := 0) (by decide) (by decide)
            (by decide) hBA hA0 hCAB
        have hB1 : B ≠ cyMenuOne := fun hB ↦ by
          subst hB; exact not_responsive_subset_triple (k := 1) (by decide) (by decide)
            (by decide) hBA hA1 hCAB
        rw [cyChoice_of_ne hB0 hB1]; exact hRCons hCAB hBA
  · by_cases hEq : B = A
    · subst hEq; exact Set.inter_subset_left
    · by_cases hA0 : A = cyMenuZero
      · subst hA0
        have hLt : B.ncard < 3 := by
          simpa [cyMenuZero, ncard_triple_45 (k := 0) (by decide) (by decide)] using
            Set.ncard_lt_ncard (lt_of_le_of_ne hBA hEq) (Set.toFinite _)
        rw [hCyQuot.2 B (by omega)]; exact Set.inter_subset_right
      · by_cases hA1 : A = cyMenuOne
        · subst hA1
          have hLt : B.ncard < 3 := by
            simpa [cyMenuOne, ncard_triple_45 (k := 1) (by decide) (by decide)] using
              Set.ncard_lt_ncard (lt_of_le_of_ne hBA hEq) (Set.toFinite _)
          rw [hCyQuot.2 B (by omega)]; exact Set.inter_subset_right
        · rw [cyChoice_of_ne hA0 hA1]
          by_cases hB0 : B = cyMenuZero
          · subst hB0; rw [cyChoice_eq_zero]
            exact subset_trans (cyResponsive_inter_triple_subset_singleton (by decide) hBA hA0)
              (Set.singleton_subset_iff.mpr (Or.inl rfl))
          · by_cases hB1 : B = cyMenuOne
            · subst hB1; rw [cyChoice_eq_one]
              exact subset_trans (cyResponsive_inter_triple_subset_singleton (by decide) hBA hA1)
                (Set.singleton_subset_iff.mpr (Or.inl rfl))
            · rw [cyChoice_of_ne hB0 hB1]; exact hRSub hBA

private theorem ofLinearOrder_eq_singleton_of_mem {X : Type*} (l : LinearOrder X) {A : Set X}
    {x : X} (hx : x ∈ ofLinearOrder l A) : ofLinearOrder l A = {x} :=
  Set.Subset.antisymm (fun _ hy ↦ subsingleton_ofLinearOrder l A hy hx ▸ Set.mem_singleton x)
    (Set.singleton_subset_iff.mpr hx)

/-- `cyChoice` is not sequential (cannot be written as a sequential composition of linear choice
functions). -/
theorem not_isSequential_cyChoice : ¬ cyChoice.IsSequential := by
  intro hSeq
  have hCyQuot := (isQuotable_iff_ncard 2 _).mp isQuotable_cyChoice
  rcases (isSequential_iff cyChoice).mp hSeq with ⟨q, hq⟩
  have hq2 : q = 2 := by
    let T012 : Set (Fin 6) := {0, 1, 2}
    have hCard3 : T012.ncard = 3 := by
      change ({0, 1, 2} : Set (Fin 6)).ncard = 3
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    have h1 : (cyChoice T012).ncard = 2 := hCyQuot.1 T012 (by omega)
    have h2 : (cyChoice T012).ncard = min T012.ncard q := hq.isQuotable.ncard_apply T012
    rw [h1, hCard3] at h2; omega
  subst hq2
  rcases (isSequentialWithQuota_iff 2 cyChoice).mp hq with ⟨_, F, hF, hEqSeq⟩
  rw [seqFin_two] at hEqSeq
  rcases (isLinear_iff (F 0)).mp (hF 0) with ⟨l₁, hl₁⟩
  rcases (isLinear_iff (F 1)).mp (hF 1) with ⟨l₂, hl₂⟩
  rw [hl₁, hl₂] at hEqSeq
  have hNE₁ := (isNonemptyValued_iff _).mp (isNonemptyValued_ofLinearOrder l₁)
  have hApp : ∀ A : Set (Fin 6),
      cyChoice A = ofLinearOrder l₁ A ∪ ofLinearOrder l₂ (A \ ofLinearOrder l₁ A) :=
    fun A ↦ by rw [hEqSeq, seq_apply]
  have hNe0 : ∀ {A : Set (Fin 6)}, ((0 : Fin 6) ∉ A ∨ ∃ x ∈ A, x ∉ cyMenuZero) → A ≠ cyMenuZero :=
    fun h hEq ↦ h.elim (fun h0 ↦ h0 (hEq ▸ Or.inl rfl)) fun ⟨x, hxA, hxN⟩ ↦ hxN (hEq ▸ hxA)
  have hNe1 : ∀ {A : Set (Fin 6)}, ((1 : Fin 6) ∉ A ∨ ∃ x ∈ A, x ∉ cyMenuOne) → A ≠ cyMenuOne :=
    fun h hEq ↦ h.elim (fun h1 ↦ h1 (hEq ▸ Or.inl rfl)) fun ⟨x, hxA, hxN⟩ ↦ hxN (hEq ▸ hxA)
  rcases hNE₁ Set.univ_nonempty with ⟨top, hmF₁⟩
  have hmUniv : top ∈ cyChoice Set.univ := by rw [hApp Set.univ]; exact Or.inl hmF₁
  rw [cyChoice_of_ne (hNe0 (Or.inr ⟨1, trivial, by simp [cyMenuZero]⟩))
    (hNe1 (Or.inr ⟨0, trivial, by simp [cyMenuOne]⟩))] at hmUniv
  have hmLe1 : top.val ≤ 1 :=
    val_le_of_mem_cyResponsive (b := 1) (u := 0) (v := 1) trivial trivial (by decide)
      (by decide) (by decide) hmUniv
  have hm01 : top = 0 ∨ top = 1 :=
    (Nat.lt_succ_iff.mp (Nat.lt_succ_of_le hmLe1)).lt_or_eq.imp
      (fun h0 ↦ Fin.ext (Nat.lt_one_iff.mp h0)) Fin.ext
  have hmTop : ∀ b : Fin 6, @LE.le (Fin 6) l₁.toLE b top :=
    fun b ↦ ((mem_ofLinearOrder_iff l₁ Set.univ top).mp hmF₁).2 b trivial
  have h5InF₂ : (5 : Fin 6) ∈ ofLinearOrder l₂ {4, 5} := by
    have hMenuEq : cyChoice {top, 4, 5} = {top, 5} :=
      hm01.elim (· ▸ cyChoice_eq_zero) (· ▸ cyChoice_eq_one)
    have hmSing : ofLinearOrder l₁ {top, 4, 5} = {top} :=
      ofLinearOrder_eq_singleton_of_mem l₁
        ((mem_ofLinearOrder_iff l₁ _ top).mpr ⟨Or.inl rfl, fun b _ ↦ hmTop b⟩)
    have hDiff : ({top, 4, 5} : Set (Fin 6)) \ {top} = {4, 5} := by
      rcases hm01 with rfl | rfl <;> (ext x; simp)
    have hEqM5 : ({top, 5} : Set (Fin 6)) = {top} ∪ ofLinearOrder l₂ {4, 5} := by
      rw [← hMenuEq, hApp {top, 4, 5}, hmSing, hDiff]
    rcases (hEqM5 ▸ Or.inr (Set.mem_singleton 5) :
        (5 : Fin 6) ∈ ({top} : Set (Fin 6)) ∪ ofLinearOrder l₂ {4, 5}) with h5m | h5F₂
    · rcases hm01 with rfl | rfl <;> simp at h5m
    · exact h5F₂
  have hkLe4 : ∀ k : Fin 6, k = 2 ∨ k = 3 → @LE.le (Fin 6) l₁.toLE k 4 := by
    intro k hk
    have hk0 := hNe0 (A := {k, 4, 5}) (Or.inl (by rcases hk with rfl | rfl <;> simp))
    have hk1 := hNe1 (A := {k, 4, 5}) (Or.inl (by rcases hk with rfl | rfl <;> simp))
    have h5Not : (5 : Fin 6) ∉ cyChoice {k, 4, 5} := by
      rw [cyChoice_of_ne hk0 hk1]; intro h5
      have hle4 : (5 : Fin 6).val ≤ 4 :=
        val_le_of_mem_cyResponsive (b := 4) (u := k) (v := 4) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (by rcases hk with rfl | rfl <;> decide)
          (by rcases hk with rfl | rfl <;> decide) (by decide) h5
      omega
    rcases hNE₁ (Set.insert_nonempty k {4, 5}) with ⟨x, hxF₁⟩
    have hxInCy : x ∈ cyChoice {k, 4, 5} := by rw [hApp {k, 4, 5}]; exact Or.inl hxF₁
    rcases (ofLinearOrder l₁).apply_subset {k, 4, 5} hxF₁ with rfl | rfl | hx5
    · exfalso
      have hDiff : ({x, 4, 5} : Set (Fin 6)) \ {x} = {4, 5} := by
        rcases hk with rfl | rfl <;> (ext z; simp)
      exact h5Not (by rw [hApp {x, 4, 5}, ofLinearOrder_eq_singleton_of_mem l₁ hxF₁, hDiff]
                      exact Or.inr h5InF₂)
    · exact ((mem_ofLinearOrder_iff l₁ {k, 4, 5} 4).mp hxF₁).2 k (Or.inl rfl)
    · rw [Set.mem_singleton_iff.mp hx5] at hxInCy; exact (h5Not hxInCy).elim
  have h4InF₁ : (4 : Fin 6) ∈ ofLinearOrder l₁ {2, 3, 4} :=
    (mem_ofLinearOrder_iff l₁ {2, 3, 4} 4).mpr ⟨Or.inr (Or.inr (Set.mem_singleton 4)),
      fun b hb ↦ by
        rcases hb with rfl | rfl | hb4
        · exact hkLe4 2 (Or.inl rfl)
        · exact hkLe4 3 (Or.inr rfl)
        · rw [Set.mem_singleton_iff.mp hb4]; exact l₁.le_refl 4⟩
  have h4InCy : (4 : Fin 6) ∈ cyChoice {2, 3, 4} := by rw [hApp {2, 3, 4}]; exact Or.inl h4InF₁
  rw [cyChoice_of_ne (hNe0 (Or.inl (by simp))) (hNe1 (Or.inl (by simp)))] at h4InCy
  have hle3 : (4 : Fin 6).val ≤ 3 :=
    val_le_of_mem_cyResponsive (b := 3) (u := 2) (v := 3) (Or.inl rfl) (Or.inr (Or.inl rfl))
      (by decide) (by decide) (by decide) h4InCy
  omega

/-- There exists a Plott choice function on `Fin 6` that is `2`-quotable yet not sequential. -/
theorem exists_isPlott_isQuotable_not_isSequential :
    ∃ C : ChoiceFunction (Fin 6), C.IsPlott ∧ C.IsQuotable 2 ∧ ¬ C.IsSequential :=
  ⟨cyChoice, isPlott_cyChoice, isQuotable_cyChoice, not_isSequential_cyChoice⟩

end ChambersYenmez

end ChoiceFunction

end Papers.arxiv_2401_00748
