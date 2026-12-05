module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Bakirtzis, Michail Savvas, Ruihan
   Zhao, Sandeep Chinchali, Ufuk Topcu, "Reduce, Reuse, Recycle: Categories for Compositional
   Reinforcement Learning", arXiv:2408.13376 (v1), https://arxiv.org/abs/2408.13376, DOI:
   https://doi.org/10.3233/faia240797. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2408.13376/README.md.
-/

public import Papers.arxiv_2408_13376.ZigZag

/-!
# Concrete Witnesses, Pushout Examples, and Errata Counterexamples

Provides concrete intended-domain instantiations, pushout and subprocess witnesses, and
compiling counterexamples for `manuscript.tex`
(`arXiv:2408.13376v1`, CC0 1.0), under standard Lean axioms.

## Main declarations

- `emptyMDP`, `isInitial_emptyMDP`, `pushoutMDP_emptyMDP_equiv_S`: initial MDP and disjoint-union
  pushout of empty spans.
- `twoStateNonConstMDP`, `twoStateNonConstMDP_to_ptMDP_isEmpty`: finite surjective-projection
  witness refuting terminality of `ptMDP c`.
- `threeStateSubMDP`, `canonicalSubprocess_threeState_not_isFull`,
  `canonicalSubprocess_oneState_isFull`: nontrivial canonical subprocess action filtering and
  positive/negative `IsFullSubprocessMor` witnesses.
- `errDiagram`, `isForwardMoving_errDiagram`, `errDiagram_literal_refutes_theorem3`: concrete
  forward-moving zig-zag diagram satisfying literal monotonicity while refuting compositional
  optimality for every pair of optimal component policies.
- `posDiagram`, `isForwardMoving_posDiagram`, `isComponentMonotonic_posDiagram`,
  `posDiagram_composedPolicy_optimal`: non-vacuous three-stage zig-zag witness satisfying all
  hypotheses of `theorem_zigZag_optimal` jointly.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2408.13376v1`):
- Section 2, L191 (disjoint union pushout): `emptyMDP`, `pushoutMDP_emptyMDP_equiv_S`.
- Section 3, L253 (terminal object erratum): `twoStateNonConstMDP`,
  `twoStateNonConstMDP_to_ptMDP_isEmpty`.
- Section 3, `\label{subprocess}`, L270-280: `threeStateSubMDP`,
  `canonicalSubprocess_threeState_not_isFull`, `canonicalSubprocess_oneState_isFull`.
- Section 4.1, L355-356 and `\label{Theorem 3}` (erratum counterexample and positive witness):
  `errDiagram`, `errDiagram_literal_refutes_theorem3`, `posDiagram`,
  `posDiagram_composedPolicy_optimal`.
-/

public section

namespace Papers.arxiv_2408_13376

open CategoryTheory MeasureTheory
open scoped BigOperators

attribute [local instance] MDP.measS

universe u v

private noncomputable def diracPM {α : Type*} [MeasurableSpace α] (x : α) :
    ProbabilityMeasure α :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

private lemma diracPM_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x : α) (f : α → β) (hf : Measurable f) :
    (diracPM x).map f = diracPM (f x) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_dirac' hf x

private lemma diracPM_bellmanActionVal {M : MDP.{u, v}} [Fintype M.S]
    [MeasurableSingletonClass M.S] (γ : ℝ) (v : M.S → ℝ) (a : M.A) (t : M.S)
    (ht : M.T a = diracPM t) :
    bellmanActionVal M γ v a = M.R a + γ * v t := by
  classical
  rw [bellmanActionVal_eq_add, ht]
  have hsum : ∑ s' : M.S, ((diracPM t : Measure M.S) {s'}).toReal * v s' = v t := by
    have hsingle : ∀ s' : M.S, s' ≠ t →
        ((diracPM t : Measure M.S) {s'}).toReal * v s' = 0 := fun s' hs' ↦ by
      change (Measure.dirac t {s'}).toReal * v s' = 0
      rw [Measure.dirac_apply' _ (measurableSet_singleton s'), Set.indicator_of_notMem
        (fun hmem ↦ hs' (Set.mem_singleton_iff.mp hmem).symm), ENNReal.toReal_zero, zero_mul]
    rw [Finset.sum_eq_single t (fun s' _ hs' ↦ hsingle s' hs') (fun htmem ↦
      (htmem (Finset.mem_univ t)).elim)]
    change (Measure.dirac t {t}).toReal * v t = v t
    rw [Measure.dirac_apply' _ (measurableSet_singleton t),
      Set.indicator_of_mem (Set.mem_singleton t), Pi.one_apply, ENNReal.toReal_one, one_mul]
  rw [hsum]

/-! ### Empty MDP, Disjoint-Union Pushout, and Finite `ptMDP` Refutation -/

section EmptyAndTerminalWitnesses

/-- The empty MDP on `PEmpty` state and action spaces. -/
@[expose] noncomputable def emptyMDP : MDP.{u, v} where
  S := PEmpty
  measS := ⊤
  A := PEmpty
  ψ := PEmpty.elim
  T := PEmpty.elim
  R := PEmpty.elim

/-- `emptyMDP` is an initial object in `MDP`. -/
noncomputable def isInitial_emptyMDP : Limits.IsInitial (emptyMDP.{u, v}) :=
  Limits.IsInitial.ofUniqueHom
    (fun M ↦
      { f := PEmpty.elim
        g := PEmpty.elim
        measurable_f := measurable_from_top
        compat_ψ := funext fun x ↦ PEmpty.elim x
        compat_T := fun x ↦ PEmpty.elim x
        compat_R := funext fun x ↦ PEmpty.elim x })
    fun _ m ↦ by ext x <;> exact PEmpty.elim x

/-- The state space of the pushout of two MDPs along `emptyMDP` is canonically equivalent to the
disjoint union `M₁.S ⊕ M₂.S`. -/
noncomputable def pushoutMDP_emptyMDP_equiv_S (M₁ M₂ : MDP.{u, v}) :
    (pushoutMDP (isInitial_emptyMDP.to M₁) (isInitial_emptyMDP.to M₂)).S ≃ M₁.S ⊕ M₂.S where
  toFun := Quot.lift id fun _ _ h ↦ by cases h with | inl_inr s => exact PEmpty.elim s
  invFun := Sum.elim
    (pushoutMDP.inl (isInitial_emptyMDP.to M₁) (isInitial_emptyMDP.to M₂)).f
    (pushoutMDP.inr (isInitial_emptyMDP.to M₁) (isInitial_emptyMDP.to M₂)).f
  left_inv x := Quot.inductionOn x fun
    | Sum.inl s => by
      change Sum.elim
          (pushoutMDP.inl (isInitial_emptyMDP.to M₁) (isInitial_emptyMDP.to M₂)).f
          (pushoutMDP.inr (isInitial_emptyMDP.to M₁) (isInitial_emptyMDP.to M₂)).f
          (Sum.inl s) =
        Quot.mk _ (Sum.inl s)
      rw [Sum.elim_inl, pushoutMDP_inl_f]
    | Sum.inr s => by
      change Sum.elim
          (pushoutMDP.inl (isInitial_emptyMDP.to M₁) (isInitial_emptyMDP.to M₂)).f
          (pushoutMDP.inr (isInitial_emptyMDP.to M₁) (isInitial_emptyMDP.to M₂)).f
          (Sum.inr s) =
        Quot.mk _ (Sum.inr s)
      rw [Sum.elim_inr, pushoutMDP_inr_f]
  right_inv x := by
    cases x with
    | inl s => rw [Sum.elim_inl, pushoutMDP_inl_f]; rfl
    | inr s => rw [Sum.elim_inr, pushoutMDP_inr_f]; rfl

/-- Finite two-state MDP with surjective action projection and non-constant rewards $0$ and $1$. -/
@[expose, reducible] noncomputable def twoStateNonConstMDP : MDP.{0, 0} where
  S := Fin 2
  measS := ⊤
  A := Fin 2
  ψ := id
  T := fun a ↦ ⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩
  R := fun a ↦ if a = 0 then 0 else 1

/-- `twoStateNonConstMDP.ψ` is surjective. -/
theorem twoStateNonConstMDP_surjective_ψ : Function.Surjective twoStateNonConstMDP.ψ :=
  fun s ↦ ⟨s, rfl⟩

/-- No morphism exists from `twoStateNonConstMDP` to `ptMDP c` for any constant reward $c$. -/
theorem twoStateNonConstMDP_to_ptMDP_isEmpty (c : ℝ) :
    IsEmpty (twoStateNonConstMDP ⟶ ptMDP.{0, 0} c) := by
  refine ⟨fun m ↦ ?_⟩
  have h0 := MDP.compat_R_apply m (0 : Fin 2)
  have h1 := MDP.compat_R_apply m (1 : Fin 2)
  have hr0 : (ptMDP.{0, 0} c).R (m.g (0 : Fin 2)) = c := rfl
  have hr1 : (ptMDP.{0, 0} c).R (m.g (1 : Fin 2)) = c := rfl
  have hm0 : twoStateNonConstMDP.R (0 : Fin 2) = 0 := rfl
  have hm1 : twoStateNonConstMDP.R (1 : Fin 2) = 1 := by simp
  linarith

/-- By contrast, `twoStateNonConstMDP` admits a unique morphism to `terminalMDP`. -/
theorem twoStateNonConstMDP_to_terminalMDP_nonempty :
    Nonempty (twoStateNonConstMDP ⟶ terminalMDP.{0, 0}) :=
  ⟨isTerminal_terminalMDP.from twoStateNonConstMDP⟩

end EmptyAndTerminalWitnesses

/-! ### Canonical Subprocess Filtering and Fullness Witnesses -/

section SubprocessWitnesses

/-- Three-state MDP demonstrating nontrivial action filtering in `canonicalSubprocess`: at state
$0$, action $0$ stays at $0$ while action $1$ jumps to $2$; at state $1$, action $2$ stays at
$1$; at state $2$, action $3$ jumps to $0$. -/
@[expose, reducible] noncomputable def threeStateSubMDP : MDP.{0, 0} where
  S := Fin 3
  measS := ⊤
  A := Fin 4
  ψ a := match a with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  T a :=
    let t : Fin 3 := match a with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 0
    ⟨Measure.dirac t, Measure.dirac.isProbabilityMeasure⟩
  R := fun _ ↦ 0

/-- Action $0$ stays inside $\{0, 1\}$, so it belongs to `canonicalSubprocessAction`. -/
theorem action_zero_mem_canonicalSubprocess :
    (0 : Fin 4) ∈ canonicalSubprocessAction threeStateSubMDP ({0, 1} : Set (Fin 3)) := by
  rw [mem_canonicalSubprocessAction_iff]
  refine ⟨by simp, diracPM ⟨(0 : Fin 3), by simp⟩, ?_⟩
  exact diracPM_map _ Subtype.val measurable_subtype_coe

/-- Action $1$ at state $0$ jumps to state $2 \notin \{0, 1\}$, so it is excluded from
`canonicalSubprocessAction`. -/
theorem action_one_not_mem_canonicalSubprocess :
    (1 : Fin 4) ∉ canonicalSubprocessAction threeStateSubMDP ({0, 1} : Set (Fin 3)) := by
  rw [mem_canonicalSubprocessAction_iff]
  rintro ⟨_, μ, hμ⟩
  have heq := congrArg
    (fun ρ : ProbabilityMeasure (Fin 3) ↦ (ρ : Measure (Fin 3)) {(2 : Fin 3)}) hμ
  change (ProbabilityMeasure.toMeasure (μ.map Subtype.val)) {(2 : Fin 3)} =
    (Measure.dirac (2 : Fin 3)) {(2 : Fin 3)} at heq
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe
    (measurableSet_singleton (2 : Fin 3))] at heq
  have hpre : (Subtype.val : ({0, 1} : Set (Fin 3)) → Fin 3) ⁻¹' {2} = ∅ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> decide
  rw [hpre, measure_empty] at heq
  have hdir : Measure.dirac (2 : Fin 3) {2} = 1 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton (2 : Fin 3)),
      Set.indicator_of_mem (Set.mem_singleton (2 : Fin 3)), Pi.one_apply]
  rw [hdir] at heq
  exact zero_ne_one heq

/-- `canonicalSubprocess threeStateSubMDP {0, 1}` is a subprocess of `threeStateSubMDP` that is
not full (because action $1$ at state $0$ escapes to state $2$). -/
theorem canonicalSubprocess_threeState_not_isFull :
    ¬ IsFullSubprocessMor
        (canonicalSubprocessMor threeStateSubMDP ({0, 1} : Set (Fin 3))) := by
  intro hfull
  have hs0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  have hψ : threeStateSubMDP.ψ (1 : Fin 4) =
      (canonicalSubprocessMor threeStateSubMDP ({0, 1} : Set (Fin 3))).f ⟨(0 : Fin 3), hs0⟩ := by
    rw [canonicalSubprocessMor_f]
  obtain ⟨a₁, ha₁⟩ := (isFullSubprocessMor_iff.mp hfull).2 (1 : Fin 4) ⟨(0 : Fin 3), hs0⟩ hψ
  have ha₁' : a₁.1 = (1 : Fin 4) := (canonicalSubprocessMor_g _ _ _).symm.trans ha₁
  exact action_one_not_mem_canonicalSubprocess (ha₁' ▸ a₁.2)

/-- Restricting `threeStateSubMDP` to the invariant state $\{1\}$ yields a full subprocess. -/
theorem canonicalSubprocess_oneState_isFull :
    IsFullSubprocessMor (canonicalSubprocessMor threeStateSubMDP ({1} : Set (Fin 3))) := by
  rw [isFullSubprocessMor_iff]
  refine ⟨isSubprocessMor_iff.mp (isSubprocessMor_canonicalSubprocessMor _ _), fun a₂ s₁ hψ ↦ ?_⟩
  have hψ' : threeStateSubMDP.ψ a₂ = s₁.1 :=
    hψ.trans (canonicalSubprocessMor_f threeStateSubMDP ({1} : Set (Fin 3)) s₁)
  have hs₁ : s₁.1 = (1 : Fin 3) := Set.mem_singleton_iff.mp s₁.2
  have h1 : threeStateSubMDP.ψ a₂ = (1 : Fin 3) := hψ'.trans hs₁
  change Fin 4 at a₂
  have ha₂ : a₂ = (2 : Fin 4) := by fin_cases a₂ <;> simp_all [threeStateSubMDP]
  subst ha₂
  have hmem : (2 : Fin 4) ∈ canonicalSubprocessAction threeStateSubMDP ({1} : Set (Fin 3)) := by
    rw [mem_canonicalSubprocessAction_iff]
    refine ⟨rfl, diracPM ⟨(1 : Fin 3), rfl⟩, ?_⟩
    exact diracPM_map _ Subtype.val measurable_subtype_coe
  exact ⟨⟨(2 : Fin 4), hmem⟩, canonicalSubprocessMor_g _ _ _⟩

end SubprocessWitnesses

private lemma exists_compInclusion_g_eq_of_maxStage_eq {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (hfw : IsForwardMoving D) (s : (composite D).S) (a : (composite D).A)
    (ha : (composite D).ψ a = s) {k : Fin (n + 1)} (hk : maxStage D s = k) :
    ∃ aₖ : (D.M k).A, (compInclusion D k).g aₖ = a := by
  subst hk; exact exists_compInclusion_g_eq_of_maxStage D hfw s a ha

private lemma composedPolicy_act_eq_of_maxStage_eq {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    (π : ∀ i : Fin (n + 1), Policy (D.M i)) (s : (composite D).S) {k : Fin (n + 1)}
    (hk : maxStage D s = k) {sₖ : (D.M k).S} (hsₖ : (compInclusion D k).f sₖ = s) :
    (composedPolicy D π).act s = (compInclusion D k).g ((π k).act sₖ) := by
  subst hk; exact composedPolicy_act_eq D π s hsₖ

private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ (1 : Fin 2) := by decide

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ (0 : Fin 2) := by decide

private lemma optBellmanOp_eq_of_witness {M : MDP.{u, v}} [Fintype M.S] [Fintype M.A]
    (hψ : Function.Surjective M.ψ) (γ : ℝ) (v : M.S → ℝ) (s : M.S) (a₀ : ActionAt M s)
    (hmax : ∀ b : ActionAt M s, bellmanActionVal M γ v b.1 ≤ v s)
    (hattain : bellmanActionVal M γ v a₀.1 = v s) :
    optBellmanOp M hψ γ v s = v s := by
  classical
  rw [optBellmanOp_apply]
  exact le_antisymm (Finset.sup'_le _ _ fun b _ ↦ hmax b)
    (Finset.le_sup'_of_le _ (Finset.mem_univ a₀) hattain.ge)

/-! ### Counterexample to Literal Monotonicity and Optimal Policy Stitching -/

section Erratum2Counterexample

/-- First component MDP $\mathcal{M}_0$ in the literal zig-zag counterexample. -/
@[expose, reducible] noncomputable def errM0 : MDP.{0, 0} where
  S := Fin 2
  measS := ⊤
  A := Fin 3
  ψ a := match a with | 0 => 0 | 1 => 0 | 2 => 1
  T a :=
    let t : Fin 2 := match a with | 0 => 0 | 1 => 1 | 2 => 1
    ⟨Measure.dirac t, Measure.dirac.isProbabilityMeasure⟩
  R a := match a with | 0 => 1 | 1 => 0 | 2 => 0

/-- Overlap MDP $\mathcal{N}_0$ in the literal zig-zag counterexample. -/
@[expose, reducible] noncomputable def errN0 : MDP.{0, 0} where
  S := PUnit
  measS := ⊤
  A := PUnit
  ψ := fun _ ↦ PUnit.unit
  T := fun _ ↦ ⟨Measure.dirac PUnit.unit, Measure.dirac.isProbabilityMeasure⟩
  R := fun _ ↦ 0

/-- Second component MDP $\mathcal{M}_1$ adding a high-reward action at the overlap state. -/
@[expose, reducible] noncomputable def errM1 : MDP.{0, 0} where
  S := PUnit
  measS := ⊤
  A := Fin 2
  ψ := fun _ ↦ PUnit.unit
  T := fun _ ↦ ⟨Measure.dirac PUnit.unit, Measure.dirac.isProbabilityMeasure⟩
  R := fun a ↦ if a = 0 then 0 else 10

/-- Forward-moving length-$1$ zig-zag diagram refuting literal compositional optimality. -/
@[expose] noncomputable def errDiagram : ZigZagDiagram.{0, 0} 1 where
  M i := match i with | ⟨0, _⟩ => errM0 | ⟨1, _⟩ => errM1
  N _ := errN0
  left i :=
    match i with
    | ⟨0, _⟩ =>
      { f := fun _ ↦ (1 : Fin 2)
        g := fun _ ↦ (2 : Fin 3)
        measurable_f := measurable_const
        compat_ψ := rfl
        compat_T _ := by
          dsimp only [errM0, errN0]
          exact (diracPM_map PUnit.unit _ measurable_const).symm
        compat_R := rfl }
  right i :=
    match i with
    | ⟨0, _⟩ =>
      { f := fun _ ↦ PUnit.unit
        g := fun _ ↦ (0 : Fin 2)
        measurable_f := measurable_const
        compat_ψ := rfl
        compat_T _ := by
          dsimp only [errM1, errN0]
          exact (diracPM_map PUnit.unit _ measurable_const).symm
        compat_R := rfl }
  left_sub i := by
    fin_cases i
    dsimp only [errN0]
    exact isSubprocessMor_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- `Fintype` instance on state spaces of `errDiagram`. -/
@[instance_reducible]
instance instFintypeErrDiagramS (i : Fin 2) : Fintype (errDiagram.M i).S := by
  rcases i with ⟨_ | _ | _, hi⟩
  · exact inferInstanceAs (Fintype (Fin 2))
  · exact inferInstanceAs (Fintype PUnit)
  · exact absurd hi (by omega)

/-- `Fintype` instance on action spaces of `errDiagram`. -/
@[instance_reducible]
instance instFintypeErrDiagramA (i : Fin 2) : Fintype (errDiagram.M i).A := by
  rcases i with ⟨_ | _ | _, hi⟩
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype (Fin 2))
  · exact absurd hi (by omega)

/-- `MeasurableSingletonClass` instance on state spaces of `errDiagram`. -/
instance instMeasurableSingletonErrDiagramS (i : Fin 2) :
    MeasurableSingletonClass (errDiagram.M i).S := by
  rcases i with ⟨_ | _ | _, hi⟩
  · exact inferInstanceAs (MeasurableSingletonClass (Fin 2))
  · exact inferInstanceAs (MeasurableSingletonClass PUnit)
  · exact absurd hi (by omega)

/-- `Fintype` instance on the state space of `composite errDiagram`. -/
@[instance_reducible]
noncomputable instance instFintypeCompositeErrDiagramS :
    Fintype (composite errDiagram).S :=
  fintype_composite_S errDiagram

/-- `Fintype` instance on the action space of `composite errDiagram`. -/
@[instance_reducible]
noncomputable instance instFintypeCompositeErrDiagramA :
    Fintype (composite errDiagram).A :=
  fintype_composite_A errDiagram

/-- `MeasurableSingletonClass` instance on the state space of `composite errDiagram`. -/
instance instMeasurableSingletonCompositeErrDiagramS :
    MeasurableSingletonClass (composite errDiagram).S :=
  measurableSingletonClass_composite errDiagram

/-- `errDiagram` is forward-moving (`IsForwardMoving`). -/
theorem isForwardMoving_errDiagram : IsForwardMoving errDiagram := by
  rw [isForwardMoving_iff]; intro i; fin_cases i
  rw [isFullSubprocessMor_iff]
  dsimp only [errDiagram, errN0]
  refine ⟨⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun a₂ _ ha₂ ↦ ?_⟩
  have hψ : errM0.ψ a₂ = (1 : Fin 2) := ha₂
  change Fin 3 at a₂
  have ha₂' : a₂ = (2 : Fin 3) := by fin_cases a₂ <;> simp_all [errM0]
  exact ⟨PUnit.unit, ha₂'.symm⟩

/-- Even the right leg of `errDiagram` is a subprocess morphism (`IsSubprocessMor`). -/
theorem errDiagram_right_sub : ∀ i : Fin 1, IsSubprocessMor (errDiagram.right i) := by
  intro i; fin_cases i; dsimp only [errDiagram, errN0]
  exact isSubprocessMor_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Every component projection $\psi_i$ in `errDiagram` is surjective. -/
theorem errDiagram_surj_ψ : ∀ i : Fin 2, Function.Surjective (errDiagram.M i).ψ := by
  intro i; fin_cases i
  · intro s; fin_cases s
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩
  · intro _; exact ⟨(0 : Fin 2), rfl⟩

private def errS0 (s : Fin 2) : (errDiagram.M 0).S := s
private def errA0 (a : Fin 3) : (errDiagram.M 0).A := a
private def errS1 : (errDiagram.M 1).S := PUnit.unit
private def errA1 (a : Fin 2) : (errDiagram.M 1).A := a

private noncomputable def errM0VStar (s : (errDiagram.M 0).S) : ℝ :=
  let s' : Fin 2 := s
  if s' = 0 then 2 else 0

private lemma compInclusion_inj_of_maxStage_eq {n : ℕ} (D : ZigZagDiagram.{u, v} n)
    {s : (composite D).S} {k : Fin (n + 1)} (hk : maxStage D s = k)
    {s₁ s₂ : (D.M k).S} (hs₁ : (compInclusion D k).f s₁ = s)
    (hs₂ : (compInclusion D k).f s₂ = s) : s₁ = s₂ := by
  subst hk; exact compInclusion_inj_at_maxStage D hs₁ hs₂

private lemma errM0_bellman (v : (errDiagram.M 0).S → ℝ) :
    bellmanActionVal (errDiagram.M 0) (1 / 2) v (errA0 0) = 1 + 1 / 2 * v (errS0 0) ∧
    bellmanActionVal (errDiagram.M 0) (1 / 2) v (errA0 1) = 1 / 2 * v (errS0 1) ∧
    bellmanActionVal (errDiagram.M 0) (1 / 2) v (errA0 2) = 1 / 2 * v (errS0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diracPM_bellmanActionVal (1 / 2) v (errA0 0) (errS0 0) rfl]
    change (1 : ℝ) + 1 / 2 * v (errS0 0) = _; norm_num
  · rw [diracPM_bellmanActionVal (1 / 2) v (errA0 1) (errS0 1) rfl]
    change (0 : ℝ) + 1 / 2 * v (errS0 1) = _; norm_num
  · rw [diracPM_bellmanActionVal (1 / 2) v (errA0 2) (errS0 1) rfl]
    change (0 : ℝ) + 1 / 2 * v (errS0 1) = _; norm_num

private lemma errM1_bellman (v : (errDiagram.M 1).S → ℝ) :
    bellmanActionVal (errDiagram.M 1) (1 / 2) v (errA1 0) = 1 / 2 * v errS1 ∧
    bellmanActionVal (errDiagram.M 1) (1 / 2) v (errA1 1) = 10 + 1 / 2 * v errS1 := by
  refine ⟨?_, ?_⟩
  · rw [diracPM_bellmanActionVal (1 / 2) v (errA1 0) errS1 rfl]
    change (0 : ℝ) + 1 / 2 * v errS1 = _; norm_num
  · rw [diracPM_bellmanActionVal (1 / 2) v (errA1 1) errS1 rfl]
    change (10 : ℝ) + 1 / 2 * v errS1 = _; norm_num

private lemma errM0_optValue_eq :
    optValue (errDiagram.M 0) (errDiagram_surj_ψ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) = errM0VStar := by
  symm
  refine optValue_unique (errDiagram.M 0) (errDiagram_surj_ψ 0) (by norm_num) (by norm_num) ?_
  ext s
  have hB := errM0_bellman errM0VStar
  have hv0 : errM0VStar (errS0 0) = 2 := by dsimp [errM0VStar, errS0]
  have hv1 : errM0VStar (errS0 1) = 0 := by dsimp [errM0VStar, errS0]
  change Fin 2 at s
  fin_cases s
  · refine optBellmanOp_eq_of_witness (errDiagram_surj_ψ 0) (1 / 2) errM0VStar (errS0 0)
        ⟨errA0 0, rfl⟩ ?_ ?_
    · rintro ⟨a₁, ha₁⟩
      change errM0.ψ a₁ = (0 : Fin 2) at ha₁
      change Fin 3 at a₁
      fin_cases a₁
      · change bellmanActionVal (errDiagram.M 0) (1 / 2) errM0VStar (errA0 0) ≤
          errM0VStar (errS0 0)
        linarith [hB.1, hv0]
      · change bellmanActionVal (errDiagram.M 0) (1 / 2) errM0VStar (errA0 1) ≤
          errM0VStar (errS0 0)
        linarith [hB.2.1, hv0, hv1]
      · simp [errM0] at ha₁
    · linarith [hB.1, hv0]
  · refine optBellmanOp_eq_of_witness (errDiagram_surj_ψ 0) (1 / 2) errM0VStar (errS0 1)
        ⟨errA0 2, rfl⟩ ?_ ?_
    · rintro ⟨a₁, ha₁⟩
      change errM0.ψ a₁ = (1 : Fin 2) at ha₁
      change Fin 3 at a₁
      fin_cases a₁
      · simp [errM0] at ha₁
      · simp [errM0] at ha₁
      · change bellmanActionVal (errDiagram.M 0) (1 / 2) errM0VStar (errA0 2) ≤
          errM0VStar (errS0 1)
        linarith [hB.2.2, hv1]
    · linarith [hB.2.2, hv1]

private lemma err_maxStage_zero :
    maxStage errDiagram ((compInclusion errDiagram 0).f (errS0 0)) = 0 := by
  apply le_antisymm _ (Fin.zero_le _)
  by_contra hlt
  have hlt0 : 0 < (maxStage errDiagram ((compInclusion errDiagram 0).f (errS0 0))).1 :=
    Fin.pos_of_ne_zero fun h ↦ hlt (le_of_eq h)
  have hlt2 : (maxStage errDiagram ((compInclusion errDiagram 0).f (errS0 0))).1 < 2 :=
    (maxStage errDiagram _).isLt
  have h1 : maxStage errDiagram ((compInclusion errDiagram 0).f (errS0 0)) = 1 :=
    Fin.ext (show (maxStage errDiagram _).1 = 1 by omega)
  have hmem := maxStage_mem_range errDiagram ((compInclusion errDiagram 0).f (errS0 0))
  rw [h1] at hmem
  obtain ⟨s₁, hs₁⟩ := hmem
  have hL : (compInclusion errDiagram 0).f (errS0 0) =
      (stepSucc errDiagram 0 le_rfl).f
        ((rightLeg errDiagram ⟨0, Nat.zero_lt_succ 1⟩).f (errS0 0)) := by
    have hm := congr_fun (congrArg MDP.Hom.f (compInclusion_mk errDiagram 0 (by norm_num)))
      (errS0 0)
    rw [MDP.comp_f_apply, partialTrans_succ_left errDiagram 0 1 Nat.zero_lt_one le_rfl,
      MDP.comp_f_apply, partialTrans_refl, MDP.id_f_apply] at hm
    exact hm
  have hR : (compInclusion errDiagram 1).f s₁ =
      (rightLeg errDiagram ⟨0 + 1, Nat.succ_lt_succ Nat.zero_lt_one⟩).f s₁ :=
    congr_fun (congrArg MDP.Hom.f (compInclusion_last errDiagram)) s₁
  have hin : (stepSucc errDiagram 0 le_rfl).f
        ((rightLeg errDiagram ⟨0, Nat.zero_lt_succ 1⟩).f (errS0 0)) ∈
      Set.range (rightLeg errDiagram ⟨0 + 1, Nat.succ_lt_succ Nat.zero_lt_one⟩).f :=
    ⟨s₁, hR.symm.trans (hs₁.trans hL)⟩
  rw [stepSucc_rightLeg_mem_range_rightLeg_iff errDiagram 0 le_rfl (errS0 0)] at hin
  obtain ⟨_, h0⟩ := hin
  dsimp only [errDiagram, errS0] at h0
  exact fin2_one_ne_zero h0

private lemma err_maxStage_one :
    maxStage errDiagram ((compInclusion errDiagram 1).f errS1) = 1 :=
  le_antisymm (Fin.le_last _) (maxStage_maximal errDiagram _ ⟨errS1, rfl⟩)

private lemma err_comp0_one_eq :
    (compInclusion errDiagram 0).f (errS0 1) = (compInclusion errDiagram 1).f errS1 := by
  have hzz := congr_fun (congrArg MDP.Hom.f (compInclusion_zig_zag errDiagram 0)) PUnit.unit
  change (compInclusion errDiagram (Fin.castSucc 0)).f ((errDiagram.left 0).f PUnit.unit) =
    (compInclusion errDiagram (Fin.succ 0)).f ((errDiagram.right 0).f PUnit.unit) at hzz
  exact hzz

private noncomputable def errVStar (s : (composite errDiagram).S) : ℝ :=
  if maxStage errDiagram s = 0 then 10 else 20

private lemma errVStar_s0 : errVStar ((compInclusion errDiagram 0).f (errS0 0)) = 10 :=
  ite_eq_left_iff.mpr fun h ↦ absurd err_maxStage_zero h

private lemma errVStar_s1 : errVStar ((compInclusion errDiagram 1).f errS1) = 20 := by
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  exfalso
  rw [err_maxStage_one] at h
  exact absurd h (by decide)

private lemma err_optValue_stage1 :
    bellmanActionVal (composite errDiagram) (1 / 2) errVStar
        ((compInclusion errDiagram 1).g (errA1 1)) = 20 ∧
      ∀ b : ActionAt (composite errDiagram) ((compInclusion errDiagram 1).f errS1),
        bellmanActionVal (composite errDiagram) (1 / 2) errVStar b.1 ≤ 20 := by
  have hB1 := errM1_bellman (errVStar ∘ (compInclusion errDiagram 1).f)
  refine ⟨?_, fun b ↦ ?_⟩
  · rw [bellmanActionVal_map (compInclusion errDiagram 1)]
    have heq := hB1.2; dsimp only [Function.comp_apply] at heq
    rw [errVStar_s1] at heq; linarith
  · obtain ⟨b₁, hb₁⟩ := exists_compInclusion_g_eq_of_maxStage_eq errDiagram
      isForwardMoving_errDiagram _ b.1 b.2 err_maxStage_one
    rw [← hb₁, bellmanActionVal_map (compInclusion errDiagram 1)]
    change Fin 2 at b₁
    fin_cases b₁
    · change bellmanActionVal (errDiagram.M 1) (1 / 2)
          (errVStar ∘ (compInclusion errDiagram 1).f) (errA1 0) ≤ 20
      have heq := hB1.1; dsimp only [Function.comp_apply] at heq
      rw [errVStar_s1] at heq; linarith
    · change bellmanActionVal (errDiagram.M 1) (1 / 2)
          (errVStar ∘ (compInclusion errDiagram 1).f) (errA1 1) ≤ 20
      have heq := hB1.2; dsimp only [Function.comp_apply] at heq
      rw [errVStar_s1] at heq; linarith

private lemma err_optValue_eq :
    optValue (composite errDiagram) (surjective_ψ_composite errDiagram errDiagram_surj_ψ)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) = errVStar := by
  symm
  refine optValue_unique (composite errDiagram)
    (surjective_ψ_composite errDiagram errDiagram_surj_ψ) (by norm_num) (by norm_num) ?_
  ext s
  rcases jointly_surjective_compInclusion_S errDiagram s with ⟨i, sᵢ, rfl⟩
  fin_cases i
  · change Fin 2 at sᵢ
    fin_cases sᵢ
    · refine optBellmanOp_eq_of_witness
          (surjective_ψ_composite errDiagram errDiagram_surj_ψ) (1 / 2) errVStar
          ((compInclusion errDiagram 0).f (errS0 0))
          ⟨(compInclusion errDiagram 0).g (errA0 1), by rw [MDP.compat_ψ_apply]; rfl⟩ ?_ ?_
      · intro b
        obtain ⟨b₀, hb₀⟩ := exists_compInclusion_g_eq_of_maxStage_eq errDiagram
          isForwardMoving_errDiagram _ b.1 b.2 err_maxStage_zero
        have hψb₀ : (errDiagram.M 0).ψ b₀ = errS0 0 :=
          compInclusion_inj_of_maxStage_eq errDiagram err_maxStage_zero
            (by rw [← MDP.compat_ψ_apply, hb₀, b.2]) rfl
        rw [← hb₀, bellmanActionVal_map (compInclusion errDiagram 0)]
        have hB0 := errM0_bellman (errVStar ∘ (compInclusion errDiagram 0).f)
        change errM0.ψ b₀ = (0 : Fin 2) at hψb₀
        change Fin 3 at b₀
        fin_cases b₀
        · change bellmanActionVal (errDiagram.M 0) (1 / 2) _ (errA0 0) ≤ _
          have heq := hB0.1; dsimp only [Function.comp_apply] at heq
          rw [errVStar_s0] at heq ⊢; linarith
        · change bellmanActionVal (errDiagram.M 0) (1 / 2) _ (errA0 1) ≤ _
          have heq := hB0.2.1; dsimp only [Function.comp_apply] at heq
          rw [err_comp0_one_eq, errVStar_s1] at heq
          rw [errVStar_s0]; linarith
        · simp [errM0] at hψb₀
      · rw [bellmanActionVal_map (compInclusion errDiagram 0)]
        have heq := (errM0_bellman (errVStar ∘ (compInclusion errDiagram 0).f)).2.1
        dsimp only [Function.comp_apply] at heq
        rw [err_comp0_one_eq, errVStar_s1] at heq
        rw [errVStar_s0]; linarith
    · change optBellmanOp (composite errDiagram) _ (1 / 2) errVStar
          ((compInclusion errDiagram 0).f (errS0 1)) =
        errVStar ((compInclusion errDiagram 0).f (errS0 1))
      rw [err_comp0_one_eq]
      refine optBellmanOp_eq_of_witness
        (surjective_ψ_composite errDiagram errDiagram_surj_ψ) (1 / 2) errVStar
        ((compInclusion errDiagram 1).f errS1)
        ⟨(compInclusion errDiagram 1).g (errA1 1), by rw [MDP.compat_ψ_apply]; rfl⟩ ?_ ?_
      · intro b; exact (err_optValue_stage1.2 b).trans_eq errVStar_s1.symm
      · exact err_optValue_stage1.1.trans errVStar_s1.symm
  · change optBellmanOp (composite errDiagram) _ (1 / 2) errVStar
        ((compInclusion errDiagram 1).f errS1) =
      errVStar ((compInclusion errDiagram 1).f errS1)
    refine optBellmanOp_eq_of_witness
      (surjective_ψ_composite errDiagram errDiagram_surj_ψ) (1 / 2) errVStar
      ((compInclusion errDiagram 1).f errS1)
      ⟨(compInclusion errDiagram 1).g (errA1 1), by rw [MDP.compat_ψ_apply]; rfl⟩ ?_ ?_
    · intro b; exact (err_optValue_stage1.2 b).trans_eq errVStar_s1.symm
    · exact err_optValue_stage1.1.trans errVStar_s1.symm

/-- Counterexample refuting naive compositional optimality under literal monotonicity: `errDiagram`
is forward-moving (hence literal monotonicity holds automatically by
`paperMonotonicity_tautological`), yet for *every* choice of optimal component policies $\pi_i$,
the stitched policy `composedPolicy errDiagram π` fails to be optimal on the composite MDP. -/
theorem errDiagram_literal_refutes_theorem3
    (π : ∀ i : Fin 2, Policy (errDiagram.M i))
    (hπ : ∀ i : Fin 2,
      policyValue (errDiagram.M i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (π i) =
        optValue (errDiagram.M i) (errDiagram_surj_ψ i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)) :
    policyValue (composite errDiagram) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (composedPolicy errDiagram π) ≠
      optValue (composite errDiagram) (surjective_ψ_composite errDiagram errDiagram_surj_ψ)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) := by
  have hπ0_greedy :=
    (isGreedyPolicy_optValue_iff_policyValue_eq_optValue (errDiagram.M 0) (errDiagram_surj_ψ 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (π 0)).mpr (hπ 0)
  have hact0 : (π 0).act (errS0 0) = errA0 0 := by
    have hle := (isGreedyPolicy_iff_forall.mp hπ0_greedy) (errS0 0) ⟨errA0 0, rfl⟩
    rw [errM0_optValue_eq] at hle
    have hB := errM0_bellman errM0VStar
    have hv0 : errM0VStar (errS0 0) = 2 := by dsimp [errM0VStar, errS0]
    have hv1 : errM0VStar (errS0 1) = 0 := by dsimp [errM0VStar, errS0]
    have hψ0 : (errDiagram.M 0).ψ ((π 0).act (errS0 0)) = errS0 0 := (π 0).ψ_eq (errS0 0)
    generalize h : (π 0).act (errS0 0) = a₀ at hψ0 hle ⊢
    change Fin 3 at a₀
    fin_cases a₀
    · rfl
    · change bellmanActionVal (errDiagram.M 0) (1 / 2) errM0VStar (errA0 0) ≤
        bellmanActionVal (errDiagram.M 0) (1 / 2) errM0VStar (errA0 1) at hle
      linarith [hB.1, hB.2.1, hv0, hv1]
    · change errM0.ψ (2 : Fin 3) = (0 : Fin 2) at hψ0
      simp [errM0] at hψ0
  intro heq
  let s₀ := (compInclusion errDiagram 0).f (errS0 0)
  have hfix := congr_fun (policyBellmanOp_policyValue (composite errDiagram)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (composedPolicy errDiagram π)) s₀
  rw [heq, err_optValue_eq, policyBellmanOp_apply] at hfix
  have hcomp_act :
      (composedPolicy errDiagram π).act s₀ = (compInclusion errDiagram 0).g (errA0 0) := by
    rw [composedPolicy_act_eq_of_maxStage_eq errDiagram π s₀ err_maxStage_zero rfl, hact0]
  rw [hcomp_act, bellmanActionVal_map (compInclusion errDiagram 0)] at hfix
  have hB0 := (errM0_bellman (errVStar ∘ (compInclusion errDiagram 0).f)).1
  dsimp only [Function.comp_apply] at hB0
  rw [errVStar_s0] at hB0 hfix
  linarith

end Erratum2Counterexample

/-! ### Non-Vacuous Three-Stage Joint Witness for Compositional Optimality -/

section PositiveThreeStageWitness

/-- First component MDP $\mathcal{M}_0$ in the three-stage positive zig-zag witness. -/
@[expose, reducible] noncomputable def posM0 : MDP.{0, 0} where
  S := Fin 2
  measS := ⊤
  A := Fin 3
  ψ := errM0.ψ
  T := errM0.T
  R a := match a with | 0 => 1 | 1 => 10 | 2 => 0

/-- Second component MDP $\mathcal{M}_1$ in the three-stage positive zig-zag witness. -/
@[expose, reducible] noncomputable def posM1 : MDP.{0, 0} where
  S := Fin 2
  measS := ⊤
  A := Fin 3
  ψ := errM0.ψ
  T := errM0.T
  R a := match a with | 0 => 0 | 1 => 10 | 2 => 0

/-- Final component MDP $\mathcal{M}_2$ in the three-stage positive zig-zag witness. -/
@[expose, reducible] noncomputable def posM2 : MDP.{0, 0} where
  S := PUnit
  measS := ⊤
  A := Fin 2
  ψ := fun _ ↦ PUnit.unit
  T := fun _ ↦ ⟨Measure.dirac PUnit.unit, Measure.dirac.isProbabilityMeasure⟩
  R := fun a ↦ if a = 0 then 0 else 20

/-- Three-stage ($n = 2$) zig-zag diagram witnessing joint satisfiability of `IsForwardMoving`,
`IsComponentMonotonic`, and compositional policy optimality. -/
@[expose] noncomputable def posDiagram : ZigZagDiagram.{0, 0} 2 where
  M i := match i with | ⟨0, _⟩ => posM0 | ⟨1, _⟩ => posM1 | ⟨2, _⟩ => posM2
  N _ := errN0
  left i :=
    match i with
    | ⟨0, _⟩ =>
      { f := fun _ ↦ (1 : Fin 2)
        g := fun _ ↦ (2 : Fin 3)
        measurable_f := measurable_const
        compat_ψ := rfl
        compat_T _ := by
          dsimp only [posM0, errN0]
          exact (diracPM_map PUnit.unit _ measurable_const).symm
        compat_R := rfl }
    | ⟨1, _⟩ =>
      { f := fun _ ↦ (1 : Fin 2)
        g := fun _ ↦ (2 : Fin 3)
        measurable_f := measurable_const
        compat_ψ := rfl
        compat_T _ := by
          dsimp only [posM1, errN0]
          exact (diracPM_map PUnit.unit _ measurable_const).symm
        compat_R := rfl }
  right i :=
    match i with
    | ⟨0, _⟩ =>
      { f := fun _ ↦ (0 : Fin 2)
        g := fun _ ↦ (0 : Fin 3)
        measurable_f := measurable_const
        compat_ψ := rfl
        compat_T _ := by
          dsimp only [posM1, errN0]
          exact (diracPM_map PUnit.unit _ measurable_const).symm
        compat_R := rfl }
    | ⟨1, _⟩ =>
      { f := fun _ ↦ PUnit.unit
        g := fun _ ↦ (0 : Fin 2)
        measurable_f := measurable_const
        compat_ψ := rfl
        compat_T _ := by
          dsimp only [posM2, errN0]
          exact (diracPM_map PUnit.unit _ measurable_const).symm
        compat_R := rfl }
  left_sub i := by
    fin_cases i <;>
    · dsimp only [errN0]
      exact isSubprocessMor_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- `Fintype` instance on state spaces of `posDiagram`. -/
@[instance_reducible]
instance instFintypePosDiagramS (i : Fin 3) : Fintype (posDiagram.M i).S := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact inferInstanceAs (Fintype (Fin 2))
  · exact inferInstanceAs (Fintype (Fin 2))
  · exact inferInstanceAs (Fintype PUnit)
  · exact absurd hi (by omega)

/-- `Fintype` instance on action spaces of `posDiagram`. -/
@[instance_reducible]
instance instFintypePosDiagramA (i : Fin 3) : Fintype (posDiagram.M i).A := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype (Fin 2))
  · exact absurd hi (by omega)

/-- `MeasurableSingletonClass` instance on state spaces of `posDiagram`. -/
instance instMeasurableSingletonPosDiagramS (i : Fin 3) :
    MeasurableSingletonClass (posDiagram.M i).S := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact inferInstanceAs (MeasurableSingletonClass (Fin 2))
  · exact inferInstanceAs (MeasurableSingletonClass (Fin 2))
  · exact inferInstanceAs (MeasurableSingletonClass PUnit)
  · exact absurd hi (by omega)

/-- `Fintype` instance on the state space of `composite posDiagram`. -/
@[instance_reducible]
noncomputable instance instFintypeCompositePosDiagramS :
    Fintype (composite posDiagram).S :=
  fintype_composite_S posDiagram

/-- `Fintype` instance on the action space of `composite posDiagram`. -/
@[instance_reducible]
noncomputable instance instFintypeCompositePosDiagramA :
    Fintype (composite posDiagram).A :=
  fintype_composite_A posDiagram

/-- `MeasurableSingletonClass` instance on the state space of `composite posDiagram`. -/
instance instMeasurableSingletonCompositePosDiagramS :
    MeasurableSingletonClass (composite posDiagram).S :=
  measurableSingletonClass_composite posDiagram

/-- `posDiagram` is forward-moving (`IsForwardMoving`). -/
theorem isForwardMoving_posDiagram : IsForwardMoving posDiagram := by
  rw [isForwardMoving_iff]; intro i; fin_cases i <;>
  · rw [isFullSubprocessMor_iff]
    dsimp only [posDiagram, errN0]
    refine ⟨⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun a₂ _ ha₂ ↦ ?_⟩
    have hψ : errM0.ψ a₂ = (1 : Fin 2) := ha₂
    change Fin 3 at a₂
    have ha₂' : a₂ = (2 : Fin 3) := by fin_cases a₂ <;> simp_all [errM0]
    exact ⟨PUnit.unit, ha₂'.symm⟩

private lemma posDiagram_right_sub : ∀ k : Fin 2, IsSubprocessMor (posDiagram.right k) :=
  fun k ↦ by
    fin_cases k <;>
    · dsimp only [posDiagram, errN0]
      exact isSubprocessMor_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Every component projection $\psi_i$ in `posDiagram` is surjective. -/
theorem posDiagram_surj_ψ : ∀ i : Fin 3, Function.Surjective (posDiagram.M i).ψ := by
  intro i; fin_cases i
  · intro s; fin_cases s
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩
  · intro s; fin_cases s
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩
  · intro _; exact ⟨(0 : Fin 2), rfl⟩

private def posS0 (s : Fin 2) : (posDiagram.M 0).S := s
private def posA0 (a : Fin 3) : (posDiagram.M 0).A := a
private def posS1 (s : Fin 2) : (posDiagram.M 1).S := s
private def posA1 (a : Fin 3) : (posDiagram.M 1).A := a
private def posS2 : (posDiagram.M 2).S := PUnit.unit
private def posA2 (a : Fin 2) : (posDiagram.M 2).A := a

private noncomputable def posM0VStar (s : (posDiagram.M 0).S) : ℝ :=
  let s' : Fin 2 := s
  if s' = 0 then 10 else 0

private noncomputable def posM1VStar (s : (posDiagram.M 1).S) : ℝ :=
  let s' : Fin 2 := s
  if s' = 0 then 10 else 0

private noncomputable def posM2VStar (_ : (posDiagram.M 2).S) : ℝ := 40

private lemma posM0_bellman (v : (posDiagram.M 0).S → ℝ) :
    bellmanActionVal (posDiagram.M 0) (1 / 2) v (posA0 0) = 1 + 1 / 2 * v (posS0 0) ∧
    bellmanActionVal (posDiagram.M 0) (1 / 2) v (posA0 1) = 10 + 1 / 2 * v (posS0 1) ∧
    bellmanActionVal (posDiagram.M 0) (1 / 2) v (posA0 2) = 1 / 2 * v (posS0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diracPM_bellmanActionVal (1 / 2) v (posA0 0) (posS0 0) rfl]
    change (1 : ℝ) + 1 / 2 * v (posS0 0) = _; norm_num
  · rw [diracPM_bellmanActionVal (1 / 2) v (posA0 1) (posS0 1) rfl]
    change (10 : ℝ) + 1 / 2 * v (posS0 1) = _; norm_num
  · rw [diracPM_bellmanActionVal (1 / 2) v (posA0 2) (posS0 1) rfl]
    change (0 : ℝ) + 1 / 2 * v (posS0 1) = _; norm_num

private lemma posM1_bellman (v : (posDiagram.M 1).S → ℝ) :
    bellmanActionVal (posDiagram.M 1) (1 / 2) v (posA1 0) = 1 / 2 * v (posS1 0) ∧
    bellmanActionVal (posDiagram.M 1) (1 / 2) v (posA1 1) = 10 + 1 / 2 * v (posS1 1) ∧
    bellmanActionVal (posDiagram.M 1) (1 / 2) v (posA1 2) = 1 / 2 * v (posS1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diracPM_bellmanActionVal (1 / 2) v (posA1 0) (posS1 0) rfl]
    change (0 : ℝ) + 1 / 2 * v (posS1 0) = _; norm_num
  · rw [diracPM_bellmanActionVal (1 / 2) v (posA1 1) (posS1 1) rfl]
    change (10 : ℝ) + 1 / 2 * v (posS1 1) = _; norm_num
  · rw [diracPM_bellmanActionVal (1 / 2) v (posA1 2) (posS1 1) rfl]
    change (0 : ℝ) + 1 / 2 * v (posS1 1) = _; norm_num

private lemma posM2_bellman (v : (posDiagram.M 2).S → ℝ) :
    bellmanActionVal (posDiagram.M 2) (1 / 2) v (posA2 0) = 1 / 2 * v posS2 ∧
    bellmanActionVal (posDiagram.M 2) (1 / 2) v (posA2 1) = 20 + 1 / 2 * v posS2 := by
  refine ⟨?_, ?_⟩
  · rw [diracPM_bellmanActionVal (1 / 2) v (posA2 0) posS2 rfl]
    change (0 : ℝ) + 1 / 2 * v posS2 = _; norm_num
  · rw [diracPM_bellmanActionVal (1 / 2) v (posA2 1) posS2 rfl]
    change (20 : ℝ) + 1 / 2 * v posS2 = _; norm_num

private lemma posM0_optValue_eq :
    optValue (posDiagram.M 0) (posDiagram_surj_ψ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) = posM0VStar := by
  symm
  refine optValue_unique (posDiagram.M 0) (posDiagram_surj_ψ 0) (by norm_num) (by norm_num) ?_
  ext s
  have hB := posM0_bellman posM0VStar
  have hv0 : posM0VStar (posS0 0) = 10 := by dsimp [posM0VStar, posS0]
  have hv1 : posM0VStar (posS0 1) = 0 := by dsimp [posM0VStar, posS0]
  change Fin 2 at s
  fin_cases s
  · refine optBellmanOp_eq_of_witness (posDiagram_surj_ψ 0) (1 / 2) posM0VStar (posS0 0)
        ⟨posA0 1, rfl⟩ ?_ ?_
    · rintro ⟨a₁, ha₁⟩
      change errM0.ψ a₁ = (0 : Fin 2) at ha₁
      change Fin 3 at a₁
      fin_cases a₁
      · change bellmanActionVal (posDiagram.M 0) (1 / 2) posM0VStar (posA0 0) ≤
          posM0VStar (posS0 0)
        linarith [hB.1, hv0]
      · change bellmanActionVal (posDiagram.M 0) (1 / 2) posM0VStar (posA0 1) ≤
          posM0VStar (posS0 0)
        linarith [hB.2.1, hv0, hv1]
      · simp [errM0] at ha₁
    · linarith [hB.2.1, hv0, hv1]
  · refine optBellmanOp_eq_of_witness (posDiagram_surj_ψ 0) (1 / 2) posM0VStar (posS0 1)
        ⟨posA0 2, rfl⟩ ?_ ?_
    · rintro ⟨a₁, ha₁⟩
      change errM0.ψ a₁ = (1 : Fin 2) at ha₁
      change Fin 3 at a₁
      fin_cases a₁
      · simp [errM0] at ha₁
      · simp [errM0] at ha₁
      · change bellmanActionVal (posDiagram.M 0) (1 / 2) posM0VStar (posA0 2) ≤
          posM0VStar (posS0 1)
        linarith [hB.2.2, hv1]
    · linarith [hB.2.2, hv1]

private lemma posM1_optValue_eq :
    optValue (posDiagram.M 1) (posDiagram_surj_ψ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) = posM1VStar := by
  symm
  refine optValue_unique (posDiagram.M 1) (posDiagram_surj_ψ 1) (by norm_num) (by norm_num) ?_
  ext s
  have hB := posM1_bellman posM1VStar
  have hv0 : posM1VStar (posS1 0) = 10 := by dsimp [posM1VStar, posS1]
  have hv1 : posM1VStar (posS1 1) = 0 := by dsimp [posM1VStar, posS1]
  change Fin 2 at s
  fin_cases s
  · refine optBellmanOp_eq_of_witness (posDiagram_surj_ψ 1) (1 / 2) posM1VStar (posS1 0)
        ⟨posA1 1, rfl⟩ ?_ ?_
    · rintro ⟨a₁, ha₁⟩
      change errM0.ψ a₁ = (0 : Fin 2) at ha₁
      change Fin 3 at a₁
      fin_cases a₁
      · change bellmanActionVal (posDiagram.M 1) (1 / 2) posM1VStar (posA1 0) ≤
          posM1VStar (posS1 0)
        linarith [hB.1, hv0]
      · change bellmanActionVal (posDiagram.M 1) (1 / 2) posM1VStar (posA1 1) ≤
          posM1VStar (posS1 0)
        linarith [hB.2.1, hv0, hv1]
      · simp [errM0] at ha₁
    · linarith [hB.2.1, hv0, hv1]
  · refine optBellmanOp_eq_of_witness (posDiagram_surj_ψ 1) (1 / 2) posM1VStar (posS1 1)
        ⟨posA1 2, rfl⟩ ?_ ?_
    · rintro ⟨a₁, ha₁⟩
      change errM0.ψ a₁ = (1 : Fin 2) at ha₁
      change Fin 3 at a₁
      fin_cases a₁
      · simp [errM0] at ha₁
      · simp [errM0] at ha₁
      · change bellmanActionVal (posDiagram.M 1) (1 / 2) posM1VStar (posA1 2) ≤
          posM1VStar (posS1 1)
        linarith [hB.2.2, hv1]
    · linarith [hB.2.2, hv1]

private lemma posM2_optValue_eq :
    optValue (posDiagram.M 2) (posDiagram_surj_ψ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) = posM2VStar := by
  symm
  refine optValue_unique (posDiagram.M 2) (posDiagram_surj_ψ 2) (by norm_num) (by norm_num) ?_
  ext s
  have hs : s = posS2 := rfl
  rw [hs]
  have hB := posM2_bellman posM2VStar
  have hv2 : posM2VStar posS2 = 40 := rfl
  refine optBellmanOp_eq_of_witness (posDiagram_surj_ψ 2) (1 / 2) posM2VStar posS2
      ⟨posA2 1, rfl⟩ ?_ ?_
  · rintro ⟨a₁, _⟩
    change Fin 2 at a₁
    fin_cases a₁
    · change bellmanActionVal (posDiagram.M 2) (1 / 2) posM2VStar (posA2 0) ≤ posM2VStar posS2
      linarith [hB.1, hv2]
    · change bellmanActionVal (posDiagram.M 2) (1 / 2) posM2VStar (posA2 1) ≤ posM2VStar posS2
      linarith [hB.2, hv2]
  · linarith [hB.2, hv2]

private lemma pos_comp0_one_eq :
    (compInclusion posDiagram 0).f (posS0 1) = (compInclusion posDiagram 1).f (posS1 0) := by
  have hzz := congr_fun (congrArg MDP.Hom.f (compInclusion_zig_zag posDiagram 0)) PUnit.unit
  change (compInclusion posDiagram (Fin.castSucc 0)).f ((posDiagram.left 0).f PUnit.unit) =
    (compInclusion posDiagram (Fin.succ 0)).f ((posDiagram.right 0).f PUnit.unit) at hzz
  exact hzz

private lemma pos_comp1_one_eq :
    (compInclusion posDiagram 1).f (posS1 1) = (compInclusion posDiagram 2).f posS2 := by
  have hzz := congr_fun (congrArg MDP.Hom.f (compInclusion_zig_zag posDiagram 1)) PUnit.unit
  change (compInclusion posDiagram (Fin.castSucc 1)).f ((posDiagram.left 1).f PUnit.unit) =
    (compInclusion posDiagram (Fin.succ 1)).f ((posDiagram.right 1).f PUnit.unit) at hzz
  exact hzz

private lemma pos_maxStage_zero :
    maxStage posDiagram ((compInclusion posDiagram 0).f (posS0 0)) = 0 := by
  apply le_antisymm _ (Fin.zero_le _)
  by_contra hlt
  have hlt0 : 0 < (maxStage posDiagram ((compInclusion posDiagram 0).f (posS0 0))).1 :=
    Fin.pos_of_ne_zero fun h ↦ hlt (le_of_eq h)
  have hlt3 : (maxStage posDiagram ((compInclusion posDiagram 0).f (posS0 0))).1 < 3 :=
    (maxStage posDiagram _).isLt
  have hnot1 : (stepSucc posDiagram 0 (by norm_num)).f
        ((rightLeg posDiagram ⟨0, Nat.zero_lt_succ 2⟩).f (posS0 0)) ∉
      Set.range (rightLeg posDiagram ⟨0 + 1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).f := by
    rw [stepSucc_rightLeg_mem_range_rightLeg_iff posDiagram 0 (by norm_num) (posS0 0)]
    rintro ⟨_, h0⟩
    dsimp only [posDiagram, posS0] at h0
    exact fin2_one_ne_zero h0
  have hmem := maxStage_mem_range posDiagram ((compInclusion posDiagram 0).f (posS0 0))
  have h12 : (maxStage posDiagram ((compInclusion posDiagram 0).f (posS0 0))).1 = 1 ∨
      (maxStage posDiagram ((compInclusion posDiagram 0).f (posS0 0))).1 = 2 := by omega
  rcases h12 with h1 | h2
  · have h1' : maxStage posDiagram ((compInclusion posDiagram 0).f (posS0 0)) = 1 := Fin.ext h1
    rw [h1'] at hmem; obtain ⟨s₁, hs₁⟩ := hmem
    have hc0 : (compInclusion posDiagram 0).f (posS0 0) =
        (partialTrans posDiagram 1 2 (by norm_num) le_rfl).f
          ((stepSucc posDiagram 0 (by norm_num)).f
            ((rightLeg posDiagram ⟨0, Nat.zero_lt_succ 2⟩).f (posS0 0))) := by
      have hm := congr_fun (congrArg MDP.Hom.f (compInclusion_mk posDiagram 0 (by norm_num)))
        (posS0 0)
      rw [MDP.comp_f_apply, partialTrans_succ_left posDiagram 0 2 (by norm_num) le_rfl,
        MDP.comp_f_apply] at hm
      exact hm
    have hc1 : (compInclusion posDiagram 1).f s₁ =
        (partialTrans posDiagram 1 2 (by norm_num) le_rfl).f
          ((rightLeg posDiagram ⟨0 + 1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).f s₁) :=
      congr_fun (congrArg MDP.Hom.f (compInclusion_mk posDiagram 1 (by norm_num))) s₁
    have hL : (partialTrans posDiagram 1 2 (by norm_num) le_rfl).f
          ((stepSucc posDiagram 0 (by norm_num)).f
            ((rightLeg posDiagram ⟨0, Nat.zero_lt_succ 2⟩).f (posS0 0))) =
        (partialTrans posDiagram 1 2 (by norm_num) le_rfl).f
          ((rightLeg posDiagram ⟨0 + 1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).f s₁) :=
      hc0.symm.trans (hs₁.symm.trans hc1)
    have hinj := (isSubprocessMor_iff.mp
      (isSubprocessMor_partialTrans posDiagram posDiagram_right_sub 1 2 (by norm_num) le_rfl)).1
    exact hnot1 ⟨s₁, (hinj hL).symm⟩
  · have h2' : maxStage posDiagram ((compInclusion posDiagram 0).f (posS0 0)) = 2 := Fin.ext h2
    rw [h2'] at hmem; obtain ⟨s₂, hs₂⟩ := hmem
    have hcomp0 : (compInclusion posDiagram 0).f (posS0 0) =
        (stepSucc posDiagram 1 le_rfl).f
          ((stepSucc posDiagram 0 (by norm_num)).f
            ((rightLeg posDiagram ⟨0, Nat.zero_lt_succ 2⟩).f (posS0 0))) := by
      have hm := congr_fun (congrArg MDP.Hom.f (compInclusion_mk posDiagram 0 (by norm_num)))
        (posS0 0)
      rw [MDP.comp_f_apply, partialTrans_succ_left posDiagram 0 2 (by norm_num) le_rfl,
        MDP.comp_f_apply, partialTrans_succ_left posDiagram 1 2 (by norm_num) le_rfl,
        MDP.comp_f_apply, partialTrans_refl, MDP.id_f_apply] at hm
      exact hm
    have hcomp2 : (compInclusion posDiagram 2).f s₂ =
        (rightLeg posDiagram ⟨1 + 1, Nat.lt_succ_self 2⟩).f s₂ :=
      congr_fun (congrArg MDP.Hom.f (compInclusion_last posDiagram)) s₂
    have hin : (stepSucc posDiagram 1 le_rfl).f
          ((stepSucc posDiagram 0 (by norm_num)).f
            ((rightLeg posDiagram ⟨0, Nat.zero_lt_succ 2⟩).f (posS0 0))) ∈
        Set.range (rightLeg posDiagram ⟨1 + 1, Nat.lt_succ_self 2⟩).f :=
      ⟨s₂, hcomp2.symm.trans (hs₂.trans hcomp0)⟩
    rw [stepSucc_mem_range_rightLeg_iff posDiagram 1 le_rfl] at hin
    obtain ⟨sN, hsN⟩ := hin
    change (rightLeg posDiagram ⟨0 + 1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).f
        ((posDiagram.left 1).f sN) =
      (stepSucc posDiagram 0 (by norm_num)).f
        ((rightLeg posDiagram ⟨0, Nat.zero_lt_succ 2⟩).f (posS0 0)) at hsN
    exact hnot1 ⟨(posDiagram.left 1).f sN, hsN⟩

private lemma pos_maxStage_one :
    maxStage posDiagram ((compInclusion posDiagram 1).f (posS1 0)) = 1 := by
  apply le_antisymm _ (maxStage_maximal posDiagram _ ⟨posS1 0, rfl⟩)
  by_contra hlt
  have hge : 1 < (maxStage posDiagram ((compInclusion posDiagram 1).f (posS1 0))).1 :=
    Nat.lt_of_not_le hlt
  have hlt3 : (maxStage posDiagram ((compInclusion posDiagram 1).f (posS1 0))).1 < 3 :=
    (maxStage posDiagram _).isLt
  have h2 : maxStage posDiagram ((compInclusion posDiagram 1).f (posS1 0)) = 2 :=
    Fin.ext (show (maxStage posDiagram _).1 = 2 by omega)
  have hmem := maxStage_mem_range posDiagram ((compInclusion posDiagram 1).f (posS1 0))
  rw [h2] at hmem; obtain ⟨s₂, hs₂⟩ := hmem
  have hL : (compInclusion posDiagram 1).f (posS1 0) =
      (stepSucc posDiagram 1 le_rfl).f
        ((rightLeg posDiagram ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).f (posS1 0)) := by
    have hm := congr_fun (congrArg MDP.Hom.f (compInclusion_mk posDiagram 1 (by norm_num)))
      (posS1 0)
    rw [MDP.comp_f_apply, partialTrans_succ_left posDiagram 1 2 (by norm_num) le_rfl,
      MDP.comp_f_apply, partialTrans_refl, MDP.id_f_apply] at hm
    exact hm
  have hR : (compInclusion posDiagram 2).f s₂ =
      (rightLeg posDiagram ⟨1 + 1, Nat.lt_succ_self 2⟩).f s₂ :=
    congr_fun (congrArg MDP.Hom.f (compInclusion_last posDiagram)) s₂
  have hin : (stepSucc posDiagram 1 le_rfl).f
        ((rightLeg posDiagram ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).f (posS1 0)) ∈
      Set.range (rightLeg posDiagram ⟨1 + 1, Nat.lt_succ_self 2⟩).f :=
    ⟨s₂, hR.symm.trans (hs₂.trans hL)⟩
  rw [stepSucc_rightLeg_mem_range_rightLeg_iff posDiagram 1 le_rfl (posS1 0)] at hin
  obtain ⟨_, h0⟩ := hin
  dsimp only [posDiagram, posS1] at h0
  exact fin2_one_ne_zero h0

private lemma pos_maxStage_two :
    maxStage posDiagram ((compInclusion posDiagram 2).f posS2) = 2 :=
  le_antisymm (Fin.le_last _) (maxStage_maximal posDiagram _ ⟨posS2, rfl⟩)

private noncomputable def posVStar (s : (composite posDiagram).S) : ℝ :=
  match (maxStage posDiagram s).1 with
  | 0 => 25
  | 1 => 30
  | _ => 40

private lemma posVStar_s0 : posVStar ((compInclusion posDiagram 0).f (posS0 0)) = 25 := by
  dsimp only [posVStar]; rw [pos_maxStage_zero]; rfl

private lemma posVStar_s1 : posVStar ((compInclusion posDiagram 1).f (posS1 0)) = 30 := by
  dsimp only [posVStar]; rw [pos_maxStage_one]; rfl

private lemma posVStar_s2 : posVStar ((compInclusion posDiagram 2).f posS2) = 40 := by
  dsimp only [posVStar]; rw [pos_maxStage_two]; rfl

private lemma pos_optValue_stage1 :
    bellmanActionVal (composite posDiagram) (1 / 2) posVStar
        ((compInclusion posDiagram 1).g (posA1 1)) = 30 ∧
      ∀ b : ActionAt (composite posDiagram) ((compInclusion posDiagram 1).f (posS1 0)),
        bellmanActionVal (composite posDiagram) (1 / 2) posVStar b.1 ≤ 30 := by
  have hB1 := posM1_bellman (posVStar ∘ (compInclusion posDiagram 1).f)
  refine ⟨?_, fun b ↦ ?_⟩
  · rw [bellmanActionVal_map (compInclusion posDiagram 1)]
    have heq := hB1.2.1; dsimp only [Function.comp_apply] at heq
    rw [pos_comp1_one_eq, posVStar_s2] at heq; linarith
  · obtain ⟨b₁, hb₁⟩ := exists_compInclusion_g_eq_of_maxStage_eq posDiagram
      isForwardMoving_posDiagram _ b.1 b.2 pos_maxStage_one
    have hψb₁ : (posDiagram.M 1).ψ b₁ = posS1 0 :=
      compInclusion_inj_of_maxStage_eq posDiagram pos_maxStage_one
        (by rw [← MDP.compat_ψ_apply, hb₁, b.2]) rfl
    rw [← hb₁, bellmanActionVal_map (compInclusion posDiagram 1)]
    change errM0.ψ b₁ = (0 : Fin 2) at hψb₁
    change Fin 3 at b₁
    fin_cases b₁
    · change bellmanActionVal (posDiagram.M 1) (1 / 2)
          (posVStar ∘ (compInclusion posDiagram 1).f) (posA1 0) ≤ 30
      have heq := hB1.1; dsimp only [Function.comp_apply] at heq
      rw [posVStar_s1] at heq; linarith
    · change bellmanActionVal (posDiagram.M 1) (1 / 2)
          (posVStar ∘ (compInclusion posDiagram 1).f) (posA1 1) ≤ 30
      have heq := hB1.2.1; dsimp only [Function.comp_apply] at heq
      rw [pos_comp1_one_eq, posVStar_s2] at heq; linarith
    · simp [errM0] at hψb₁

private lemma pos_optValue_stage2 :
    bellmanActionVal (composite posDiagram) (1 / 2) posVStar
        ((compInclusion posDiagram 2).g (posA2 1)) = 40 ∧
      ∀ b : ActionAt (composite posDiagram) ((compInclusion posDiagram 2).f posS2),
        bellmanActionVal (composite posDiagram) (1 / 2) posVStar b.1 ≤ 40 := by
  have hB2 := posM2_bellman (posVStar ∘ (compInclusion posDiagram 2).f)
  refine ⟨?_, fun b ↦ ?_⟩
  · rw [bellmanActionVal_map (compInclusion posDiagram 2)]
    have heq := hB2.2; dsimp only [Function.comp_apply] at heq
    rw [posVStar_s2] at heq; linarith
  · obtain ⟨b₂, hb₂⟩ := exists_compInclusion_g_eq_of_maxStage_eq posDiagram
      isForwardMoving_posDiagram _ b.1 b.2 pos_maxStage_two
    rw [← hb₂, bellmanActionVal_map (compInclusion posDiagram 2)]
    change Fin 2 at b₂
    fin_cases b₂
    · change bellmanActionVal (posDiagram.M 2) (1 / 2)
          (posVStar ∘ (compInclusion posDiagram 2).f) (posA2 0) ≤ 40
      have heq := hB2.1; dsimp only [Function.comp_apply] at heq
      rw [posVStar_s2] at heq; linarith
    · change bellmanActionVal (posDiagram.M 2) (1 / 2)
          (posVStar ∘ (compInclusion posDiagram 2).f) (posA2 1) ≤ 40
      have heq := hB2.2; dsimp only [Function.comp_apply] at heq
      rw [posVStar_s2] at heq; linarith

private lemma pos_optValue_eq :
    optValue (composite posDiagram) (surjective_ψ_composite posDiagram posDiagram_surj_ψ)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) = posVStar := by
  symm
  refine optValue_unique (composite posDiagram)
    (surjective_ψ_composite posDiagram posDiagram_surj_ψ) (by norm_num) (by norm_num) ?_
  ext s
  rcases jointly_surjective_compInclusion_S posDiagram s with ⟨i, sᵢ, rfl⟩
  fin_cases i
  · change Fin 2 at sᵢ
    fin_cases sᵢ
    · refine optBellmanOp_eq_of_witness
          (surjective_ψ_composite posDiagram posDiagram_surj_ψ) (1 / 2) posVStar
          ((compInclusion posDiagram 0).f (posS0 0))
          ⟨(compInclusion posDiagram 0).g (posA0 1), by rw [MDP.compat_ψ_apply]; rfl⟩ ?_ ?_
      · intro b
        obtain ⟨b₀, hb₀⟩ := exists_compInclusion_g_eq_of_maxStage_eq posDiagram
          isForwardMoving_posDiagram _ b.1 b.2 pos_maxStage_zero
        have hψb₀ : (posDiagram.M 0).ψ b₀ = posS0 0 :=
          compInclusion_inj_of_maxStage_eq posDiagram pos_maxStage_zero
            (by rw [← MDP.compat_ψ_apply, hb₀, b.2]) rfl
        rw [← hb₀, bellmanActionVal_map (compInclusion posDiagram 0)]
        have hB0 := posM0_bellman (posVStar ∘ (compInclusion posDiagram 0).f)
        change errM0.ψ b₀ = (0 : Fin 2) at hψb₀
        change Fin 3 at b₀
        fin_cases b₀
        · change bellmanActionVal (posDiagram.M 0) (1 / 2) _ (posA0 0) ≤ _
          have heq := hB0.1; dsimp only [Function.comp_apply] at heq
          rw [posVStar_s0] at heq ⊢; linarith
        · change bellmanActionVal (posDiagram.M 0) (1 / 2) _ (posA0 1) ≤ _
          have heq := hB0.2.1; dsimp only [Function.comp_apply] at heq
          rw [pos_comp0_one_eq, posVStar_s1] at heq
          rw [posVStar_s0]; linarith
        · simp [errM0] at hψb₀
      · rw [bellmanActionVal_map (compInclusion posDiagram 0)]
        have heq := (posM0_bellman (posVStar ∘ (compInclusion posDiagram 0).f)).2.1
        dsimp only [Function.comp_apply] at heq
        rw [pos_comp0_one_eq, posVStar_s1] at heq
        rw [posVStar_s0]; linarith
    · change optBellmanOp (composite posDiagram) _ (1 / 2) posVStar
          ((compInclusion posDiagram 0).f (posS0 1)) =
        posVStar ((compInclusion posDiagram 0).f (posS0 1))
      rw [pos_comp0_one_eq]
      refine optBellmanOp_eq_of_witness
        (surjective_ψ_composite posDiagram posDiagram_surj_ψ) (1 / 2) posVStar
        ((compInclusion posDiagram 1).f (posS1 0))
        ⟨(compInclusion posDiagram 1).g (posA1 1), by rw [MDP.compat_ψ_apply]; rfl⟩ ?_ ?_
      · intro b; exact (pos_optValue_stage1.2 b).trans_eq posVStar_s1.symm
      · exact pos_optValue_stage1.1.trans posVStar_s1.symm
  · change Fin 2 at sᵢ
    fin_cases sᵢ
    · change optBellmanOp (composite posDiagram) _ (1 / 2) posVStar
          ((compInclusion posDiagram 1).f (posS1 0)) =
        posVStar ((compInclusion posDiagram 1).f (posS1 0))
      refine optBellmanOp_eq_of_witness
        (surjective_ψ_composite posDiagram posDiagram_surj_ψ) (1 / 2) posVStar
        ((compInclusion posDiagram 1).f (posS1 0))
        ⟨(compInclusion posDiagram 1).g (posA1 1), by rw [MDP.compat_ψ_apply]; rfl⟩ ?_ ?_
      · intro b; exact (pos_optValue_stage1.2 b).trans_eq posVStar_s1.symm
      · exact pos_optValue_stage1.1.trans posVStar_s1.symm
    · change optBellmanOp (composite posDiagram) _ (1 / 2) posVStar
          ((compInclusion posDiagram 1).f (posS1 1)) =
        posVStar ((compInclusion posDiagram 1).f (posS1 1))
      rw [pos_comp1_one_eq]
      refine optBellmanOp_eq_of_witness
        (surjective_ψ_composite posDiagram posDiagram_surj_ψ) (1 / 2) posVStar
        ((compInclusion posDiagram 2).f posS2)
        ⟨(compInclusion posDiagram 2).g (posA2 1), by rw [MDP.compat_ψ_apply]; rfl⟩ ?_ ?_
      · intro b; exact (pos_optValue_stage2.2 b).trans_eq posVStar_s2.symm
      · exact pos_optValue_stage2.1.trans posVStar_s2.symm
  · change optBellmanOp (composite posDiagram) _ (1 / 2) posVStar
        ((compInclusion posDiagram 2).f sᵢ) =
      posVStar ((compInclusion posDiagram 2).f sᵢ)
    have hs : sᵢ = posS2 := rfl
    rw [hs]
    refine optBellmanOp_eq_of_witness
      (surjective_ψ_composite posDiagram posDiagram_surj_ψ) (1 / 2) posVStar
      ((compInclusion posDiagram 2).f posS2)
      ⟨(compInclusion posDiagram 2).g (posA2 1), by rw [MDP.compat_ψ_apply]; rfl⟩ ?_ ?_
    · intro b; exact (pos_optValue_stage2.2 b).trans_eq posVStar_s2.symm
    · exact pos_optValue_stage2.1.trans posVStar_s2.symm

/-- `posDiagram` satisfies `IsComponentMonotonic` at discount factor $\gamma = 1/2$. -/
theorem isComponentMonotonic_posDiagram :
    IsComponentMonotonic posDiagram posDiagram_surj_ψ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) := by
  rw [isComponentMonotonic_iff]
  intro i s hact a hmax
  rw [isMaximizingAction_iff]
  intro b
  rw [pos_optValue_eq]
  fin_cases i
  · have hs : s = posS0 0 := by
      change Fin 2 at s
      fin_cases s
      · rfl
      · exfalso
        have hnot := (isActiveState_iff.mp hact) (by norm_num)
        exact hnot ⟨PUnit.unit, rfl⟩
    subst hs
    rcases a with ⟨a₁, ha₁⟩
    change errM0.ψ a₁ = (0 : Fin 2) at ha₁
    have hle := isMaximizingAction_iff.mp hmax ⟨posA0 1, rfl⟩
    change bellmanActionVal (posDiagram.M 0) (1 / 2)
        (optValue (posDiagram.M 0) (posDiagram_surj_ψ 0) _ _) (posA0 1) ≤
      bellmanActionVal (posDiagram.M 0) (1 / 2)
        (optValue (posDiagram.M 0) (posDiagram_surj_ψ 0) _ _) a₁ at hle
    rw [posM0_optValue_eq] at hle
    have hB0_loc := posM0_bellman posM0VStar
    have hv0 : posM0VStar (posS0 0) = 10 := by dsimp [posM0VStar, posS0]
    have hv1 : posM0VStar (posS0 1) = 0 := by dsimp [posM0VStar, posS0]
    change Fin 3 at a₁
    have ha : a₁ = posA0 1 := by
      fin_cases a₁
      · change bellmanActionVal (posDiagram.M 0) (1 / 2) posM0VStar (posA0 1) ≤
          bellmanActionVal (posDiagram.M 0) (1 / 2) posM0VStar (posA0 0) at hle
        linarith [hB0_loc.1, hB0_loc.2.1, hv0, hv1]
      · rfl
      · simp [errM0] at ha₁
    subst ha
    rcases b with ⟨b₁, hb₁⟩
    change errM0.ψ b₁ = (0 : Fin 2) at hb₁
    have hB0 := posM0_bellman (posVStar ∘ (compInclusion posDiagram 0).f)
    have hact_val := hB0.2.1
    dsimp only [Function.comp_apply] at hact_val
    rw [pos_comp0_one_eq, posVStar_s1] at hact_val
    change bellmanActionVal (posDiagram.M 0) (1 / 2)
        (posVStar ∘ (compInclusion posDiagram 0).f) b₁ ≤
      bellmanActionVal (posDiagram.M 0) (1 / 2)
        (posVStar ∘ (compInclusion posDiagram 0).f) (posA0 1)
    change Fin 3 at b₁
    fin_cases b₁
    · change bellmanActionVal (posDiagram.M 0) (1 / 2)
          (posVStar ∘ (compInclusion posDiagram 0).f) (posA0 0) ≤ _
      have hb_val := hB0.1
      dsimp only [Function.comp_apply] at hb_val
      rw [posVStar_s0] at hb_val
      linarith
    · exact le_rfl
    · simp [errM0] at hb₁
  · have hs : s = posS1 0 := by
      change Fin 2 at s
      fin_cases s
      · rfl
      · exfalso
        have hnot := (isActiveState_iff.mp hact) (by norm_num)
        exact hnot ⟨PUnit.unit, rfl⟩
    subst hs
    rcases a with ⟨a₁, ha₁⟩
    change errM0.ψ a₁ = (0 : Fin 2) at ha₁
    have hle := isMaximizingAction_iff.mp hmax ⟨posA1 1, rfl⟩
    change bellmanActionVal (posDiagram.M 1) (1 / 2)
        (optValue (posDiagram.M 1) (posDiagram_surj_ψ 1) _ _) (posA1 1) ≤
      bellmanActionVal (posDiagram.M 1) (1 / 2)
        (optValue (posDiagram.M 1) (posDiagram_surj_ψ 1) _ _) a₁ at hle
    rw [posM1_optValue_eq] at hle
    have hB1_loc := posM1_bellman posM1VStar
    have hv0 : posM1VStar (posS1 0) = 10 := by dsimp [posM1VStar, posS1]
    have hv1 : posM1VStar (posS1 1) = 0 := by dsimp [posM1VStar, posS1]
    change Fin 3 at a₁
    have ha : a₁ = posA1 1 := by
      fin_cases a₁
      · change bellmanActionVal (posDiagram.M 1) (1 / 2) posM1VStar (posA1 1) ≤
          bellmanActionVal (posDiagram.M 1) (1 / 2) posM1VStar (posA1 0) at hle
        linarith [hB1_loc.1, hB1_loc.2.1, hv0, hv1]
      · rfl
      · simp [errM0] at ha₁
    subst ha
    rcases b with ⟨b₁, hb₁⟩
    change errM0.ψ b₁ = (0 : Fin 2) at hb₁
    have hB1 := posM1_bellman (posVStar ∘ (compInclusion posDiagram 1).f)
    have hact_val := hB1.2.1
    dsimp only [Function.comp_apply] at hact_val
    rw [pos_comp1_one_eq, posVStar_s2] at hact_val
    change bellmanActionVal (posDiagram.M 1) (1 / 2)
        (posVStar ∘ (compInclusion posDiagram 1).f) b₁ ≤
      bellmanActionVal (posDiagram.M 1) (1 / 2)
        (posVStar ∘ (compInclusion posDiagram 1).f) (posA1 1)
    change Fin 3 at b₁
    fin_cases b₁
    · change bellmanActionVal (posDiagram.M 1) (1 / 2)
          (posVStar ∘ (compInclusion posDiagram 1).f) (posA1 0) ≤ _
      have hb_val := hB1.1
      dsimp only [Function.comp_apply] at hb_val
      rw [posVStar_s1] at hb_val
      linarith
    · exact le_rfl
    · simp [errM0] at hb₁
  · rcases a with ⟨a₁, _⟩
    have hle := isMaximizingAction_iff.mp hmax ⟨posA2 1, rfl⟩
    change bellmanActionVal (posDiagram.M 2) (1 / 2)
        (optValue (posDiagram.M 2) (posDiagram_surj_ψ 2) _ _) (posA2 1) ≤
      bellmanActionVal (posDiagram.M 2) (1 / 2)
        (optValue (posDiagram.M 2) (posDiagram_surj_ψ 2) _ _) a₁ at hle
    rw [posM2_optValue_eq] at hle
    have hB2_loc := posM2_bellman posM2VStar
    have hv2 : posM2VStar posS2 = 40 := rfl
    change Fin 2 at a₁
    have ha : a₁ = posA2 1 := by
      fin_cases a₁
      · change bellmanActionVal (posDiagram.M 2) (1 / 2) posM2VStar (posA2 1) ≤
          bellmanActionVal (posDiagram.M 2) (1 / 2) posM2VStar (posA2 0) at hle
        linarith [hB2_loc.1, hB2_loc.2, hv2]
      · rfl
    subst ha
    rcases b with ⟨b₁, _⟩
    have hB2 := posM2_bellman (posVStar ∘ (compInclusion posDiagram 2).f)
    change bellmanActionVal (posDiagram.M 2) (1 / 2)
        (posVStar ∘ (compInclusion posDiagram 2).f) b₁ ≤
      bellmanActionVal (posDiagram.M 2) (1 / 2)
        (posVStar ∘ (compInclusion posDiagram 2).f) (posA2 1)
    change Fin 2 at b₁
    fin_cases b₁
    · change bellmanActionVal (posDiagram.M 2) (1 / 2)
          (posVStar ∘ (compInclusion posDiagram 2).f) (posA2 0) ≤ _
      linarith [hB2.1, hB2.2]
    · exact le_rfl

/-- Optimal component policies for `posDiagram` at discount factor $\gamma = 1 / 2$. -/
noncomputable def posPolicies (i : Fin 3) : Policy (posDiagram.M i) :=
  match i with
  | ⟨0, _⟩ => ⟨fun s ↦ let s' : Fin 2 := s; if s' = 0 then (1 : Fin 3) else (2 : Fin 3),
      fun s ↦ by change Fin 2 at s; fin_cases s <;> rfl⟩
  | ⟨1, _⟩ => ⟨fun s ↦ let s' : Fin 2 := s; if s' = 0 then (1 : Fin 3) else (2 : Fin 3),
      fun s ↦ by change Fin 2 at s; fin_cases s <;> rfl⟩
  | ⟨2, _⟩ => ⟨fun _ ↦ (1 : Fin 2), fun _ ↦ rfl⟩

/-- Each component policy `posPolicies i` is optimal for `posDiagram.M i` at $\gamma = 1 / 2$. -/
theorem posPolicies_optimal (i : Fin 3) :
    policyValue (posDiagram.M i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (posPolicies i) =
      optValue (posDiagram.M i) (posDiagram_surj_ψ i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) := by
  fin_cases i
  · change policyValue (posDiagram.M 0) (by norm_num) (by norm_num) (posPolicies 0) =
      optValue (posDiagram.M 0) (posDiagram_surj_ψ 0) (by norm_num) (by norm_num)
    rw [posM0_optValue_eq]; symm
    refine policyValue_unique (posDiagram.M 0) (by norm_num) (by norm_num) (posPolicies 0) ?_
    ext s; rw [policyBellmanOp_apply]
    have hB := posM0_bellman posM0VStar
    have hv0 : posM0VStar (posS0 0) = 10 := by dsimp [posM0VStar, posS0]
    have hv1 : posM0VStar (posS0 1) = 0 := by dsimp [posM0VStar, posS0]
    change Fin 2 at s
    fin_cases s
    · change bellmanActionVal (posDiagram.M 0) (1 / 2) posM0VStar (posA0 1) = posM0VStar (posS0 0)
      linarith [hB.2.1, hv0, hv1]
    · change bellmanActionVal (posDiagram.M 0) (1 / 2) posM0VStar (posA0 2) = posM0VStar (posS0 1)
      linarith [hB.2.2, hv1]
  · change policyValue (posDiagram.M 1) (by norm_num) (by norm_num) (posPolicies 1) =
      optValue (posDiagram.M 1) (posDiagram_surj_ψ 1) (by norm_num) (by norm_num)
    rw [posM1_optValue_eq]; symm
    refine policyValue_unique (posDiagram.M 1) (by norm_num) (by norm_num) (posPolicies 1) ?_
    ext s; rw [policyBellmanOp_apply]
    have hB := posM1_bellman posM1VStar
    have hv0 : posM1VStar (posS1 0) = 10 := by dsimp [posM1VStar, posS1]
    have hv1 : posM1VStar (posS1 1) = 0 := by dsimp [posM1VStar, posS1]
    change Fin 2 at s
    fin_cases s
    · change bellmanActionVal (posDiagram.M 1) (1 / 2) posM1VStar (posA1 1) = posM1VStar (posS1 0)
      linarith [hB.2.1, hv0, hv1]
    · change bellmanActionVal (posDiagram.M 1) (1 / 2) posM1VStar (posA1 2) = posM1VStar (posS1 1)
      linarith [hB.2.2, hv1]
  · change policyValue (posDiagram.M 2) (by norm_num) (by norm_num) (posPolicies 2) =
      optValue (posDiagram.M 2) (posDiagram_surj_ψ 2) (by norm_num) (by norm_num)
    rw [posM2_optValue_eq]; symm
    refine policyValue_unique (posDiagram.M 2) (by norm_num) (by norm_num) (posPolicies 2) ?_
    ext s; rw [policyBellmanOp_apply]
    have hs : s = posS2 := rfl
    rw [hs]
    have hB := posM2_bellman posM2VStar
    have hv2 : posM2VStar posS2 = 40 := rfl
    change bellmanActionVal (posDiagram.M 2) (1 / 2) posM2VStar (posA2 1) = posM2VStar posS2
    linarith [hB.2, hv2]

/-- Joint non-vacuity witness on a three-stage ($n = 2$) zig-zag diagram: `composedPolicy` of
the optimal component policies `posPolicies` attains the global optimal value function on
`composite posDiagram`. -/
theorem posDiagram_composedPolicy_optimal :
    policyValue (composite posDiagram) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (composedPolicy posDiagram posPolicies) =
      optValue (composite posDiagram) (surjective_ψ_composite posDiagram posDiagram_surj_ψ)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) :=
  theorem_zigZag_optimal posDiagram posDiagram_surj_ψ isForwardMoving_posDiagram
    (by norm_num) (by norm_num) isComponentMonotonic_posDiagram posPolicies_optimal

end PositiveThreeStageWitness

end Papers.arxiv_2408_13376
