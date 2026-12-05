module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v1), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2411_13486.MultipleMixing
public import Papers.arxiv_2411_13486.SkewProductJoining

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Symbolic Cantor Factor Coding and Clopen Cylinder Uniqueness for Multiple Mixing

This module provides the compact symbolic Cantor factor coding and clopen cylinder uniqueness
machinery used in `MultipleMixingLifting` to prove the multiple-mixing inheritance theorem of
Section 3, Theorem (\cite{97},\cite{23}) of Valery V. Ryzhikov, *Around Krygin-Atkinson,
Shneiberg theorems, the recurrence with zero integrals* (`arXiv:2411.13486v1`).

## Main declarations

- `boolCylinderSet`, `isClopen_of_mem_boolCylinderSet`, `isPiSystem_boolCylinderSet`,
  `generateFrom_boolCylinderSet_eq_pi`, `measure_eq_of_forall_isClopen_boolPi`: clopen cylinder
  $\pi$-system generating the product $\sigma$-algebra on arbitrary Boolean product spaces
  `I → Bool`.
- `BaseAlphabet`, `FiberAlphabet`, `CantorBase`, `CantorFiber`, `BaseBoolIndex`,
  `JointBoolIndex`, `baseCubeToBoolPi`, `jointCubeToBoolPi`, `opensMeasurableSpace_jointCube`,
  `borelSpace_jointCube`, `measure_eq_of_forall_isClopen_jointCube`: compact Cantor symbolic
  models and Borel/clopen measure uniqueness on `(k + 1)`-fold joint trajectory cubes.
- `baseFactorMap`, `fiberFactorMap`, `cantorShiftEquiv`, `baseFactorCocycle`,
  `approxFactorCocycle`, `baseCylSet`, `fiberCylSet`: measurable factor maps semiconjugating
  `(S, T, n)` to the shift-cocycle model `(cantorShiftEquiv, baseFactorCocycle)` together with
  continuous finite-bit truncations `approxFactorCocycle k M`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13486v1`), Section 3:
- Compact symbolic coding and finite-cocycle approximation for Theorem (\cite{97},\cite{23})
  (`main.tex` lines 175–179; Russian lines 392–396).

-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13486

open MeasureTheory

section SymbolicMultipleMixing

/-- A finite intersection of clopen sets indexed by a `Finset` is clopen. -/
lemma isClopen_biInter_finset {α β : Type*} [TopologicalSpace β] (s : Finset α)
    {f : α → Set β} (hf : ∀ i ∈ s, IsClopen (f i)) : IsClopen (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isClopen_univ]
  | @insert a s ha ih =>
    have heq : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by
      ext x; simp
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The collection of empty or finite-coordinate cylinder sets in `I → Bool`. -/
def boolCylinderSet (I : Type*) : Set (Set (I → Bool)) :=
  {S | S = ∅ ∨ ∃ (s : Finset I) (c : I → Bool), S = Set.pi (s : Set I) fun i ↦ {c i}}

/-- Membership characterization for `boolCylinderSet I`. -/
lemma mem_boolCylinderSet_iff {I : Type*} {S : Set (I → Bool)} :
    S ∈ boolCylinderSet I ↔
      S = ∅ ∨ ∃ (s : Finset I) (c : I → Bool), S = Set.pi (s : Set I) fun i ↦ {c i} :=
  Iff.rfl

/-- Every set in `boolCylinderSet I` is clopen in the product topology on `I → Bool`. -/
lemma isClopen_of_mem_boolCylinderSet {I : Type*} {S : Set (I → Bool)}
    (hS : S ∈ boolCylinderSet I) : IsClopen S := by
  rcases hS with rfl | ⟨s, c, rfl⟩
  · exact isClopen_empty
  · have heq : (Set.pi (s : Set I) fun i ↦ ({c i} : Set Bool)) =
        ⋂ i ∈ s, (fun f : I → Bool ↦ f i) ⁻¹' {c i} := by
      ext f; simp
    rw [heq]
    exact isClopen_biInter_finset s fun i _ ↦
      (isClopen_discrete ({c i} : Set Bool)).preimage (continuous_apply i)

private lemma measurableSet_of_mem_boolCylinderSet {I : Type*} {S : Set (I → Bool)}
    (hS : S ∈ boolCylinderSet I) : MeasurableSet S := by
  rcases hS with rfl | ⟨s, c, rfl⟩
  · exact MeasurableSet.empty
  · have heq : (Set.pi (s : Set I) fun i ↦ ({c i} : Set Bool)) =
        ⋂ i ∈ s, (fun f : I → Bool ↦ f i) ⁻¹' {c i} := by
      ext f; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun i _ ↦
      (measurable_pi_apply i) (measurableSet_singleton _)

/-- `boolCylinderSet I` is a $\pi$-system on `I → Bool`. -/
lemma isPiSystem_boolCylinderSet (I : Type*) : IsPiSystem (boolCylinderSet I) := by
  classical
  rintro S₁ hS₁ S₂ hS₂ hne
  rcases hS₁ with rfl | ⟨s₁, c₁, rfl⟩
  · simp at hne
  rcases hS₂ with rfl | ⟨s₂, c₂, rfl⟩
  · simp at hne
  obtain ⟨f₀, hf₀⟩ := hne
  refine Or.inr ⟨s₁ ∪ s₂, fun i ↦ if i ∈ s₁ then c₁ i else c₂ i, ?_⟩
  ext f
  simp only [mem_inter_iff, Set.mem_pi, Finset.coe_union, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩ i (hi1 | hi2)
    · have hi1' : i ∈ s₁ := Finset.mem_coe.mp hi1
      simp only [hi1', ↓reduceIte]
      exact h1 i hi1
    · by_cases hi1' : i ∈ s₁
      · simp only [hi1', ↓reduceIte]; exact h1 i (Finset.mem_coe.mpr hi1')
      · simp only [hi1', ↓reduceIte]; exact h2 i hi2
  · intro h
    refine ⟨fun i hi1 ↦ ?_, fun i hi2 ↦ ?_⟩
    · have hi1' : i ∈ s₁ := Finset.mem_coe.mp hi1
      have hi := h i (Or.inl hi1)
      simp only [hi1', ↓reduceIte] at hi
      exact hi
    · have hi := h i (Or.inr hi2)
      by_cases hi1' : i ∈ s₁
      · have hc : c₁ i = c₂ i := (hf₀.1 i (Finset.mem_coe.mpr hi1')).symm.trans (hf₀.2 i hi2)
        simp only [hi1', ↓reduceIte] at hi
        exact hi.trans hc
      · simp only [hi1', ↓reduceIte] at hi
        exact hi

/-- `boolCylinderSet I` generates the product $\sigma$-algebra on `I → Bool`. -/
lemma generateFrom_boolCylinderSet_eq_pi (I : Type*) :
    MeasurableSpace.generateFrom (boolCylinderSet I) =
      (inferInstance : MeasurableSpace (I → Bool)) := by
  classical
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun S hS ↦ measurableSet_of_mem_boolCylinderSet hS
  · refine iSup_le fun i ↦ ?_
    rintro _ ⟨E, _, rfl⟩
    have htrue : MeasurableSet[MeasurableSpace.generateFrom (boolCylinderSet I)]
        {f : I → Bool | f i = true} := by
      refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{i}, fun _ ↦ true, ?_⟩)
      ext f; simp
    have hfalse : MeasurableSet[MeasurableSpace.generateFrom (boolCylinderSet I)]
        {f : I → Bool | f i = false} := by
      refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{i}, fun _ ↦ false, ?_⟩)
      ext f; simp
    have hpre : (fun f : I → Bool ↦ f i) ⁻¹' E =
        (if true ∈ E then {f : I → Bool | f i = true} else ∅) ∪
          (if false ∈ E then {f : I → Bool | f i = false} else ∅) := by
      ext f
      cases hfi : f i <;> simp [hfi]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · by_cases ht : true ∈ E
      · simp only [ht, ↓reduceIte]; exact htrue
      · simp only [ht, ↓reduceIte]
        exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom (boolCylinderSet I))
    · by_cases hf : false ∈ E
      · simp only [hf, ↓reduceIte]; exact hfalse
      · simp only [hf, ↓reduceIte]
        exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom (boolCylinderSet I))

/-- Two probability measures on `I → Bool` agreeing on all clopen sets are equal. -/
lemma measure_eq_of_forall_isClopen_boolPi {I : Type*}
    {μ₁ μ₂ : Measure (I → Bool)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hcl : ∀ S : Set (I → Bool), IsClopen S → μ₁ S = μ₂ S) :
    μ₁ = μ₂ := by
  refine MeasureTheory.ext_of_generate_finite (boolCylinderSet I)
    (generateFrom_boolCylinderSet_eq_pi I).symm (isPiSystem_boolCylinderSet I)
    (fun S hS ↦ hcl S (isClopen_of_mem_boolCylinderSet hS)) (by simp)

/-- Symbolic alphabet encoding `(k + 1)` base set indicators and binary digits of an integer
cocycle. -/
abbrev BaseAlphabet (k : ℕ) := Fin (k + 1) ⊕ ℕ → Bool

/-- Symbolic alphabet encoding `(k + 1)` fiber set indicators. -/
abbrev FiberAlphabet (k : ℕ) := Fin (k + 1) → Bool

/-- Two-sided Cantor shift space for the base factor of multiplicity `k`. -/
abbrev CantorBase (k : ℕ) := ℤ → BaseAlphabet k

/-- Two-sided Cantor shift space for the fiber factor of multiplicity `k`. -/
abbrev CantorFiber (k : ℕ) := ℤ → FiberAlphabet k

/-- Flattened Boolean coordinate index set for `Fin (k + 1) → CantorBase k`. -/
abbrev BaseBoolIndex (k : ℕ) := Fin (k + 1) × (ℤ × (Fin (k + 1) ⊕ ℕ))

/-- Flattened Boolean coordinate index set for `Fin (k + 1) → CantorBase k × CantorFiber k`. -/
abbrev JointBoolIndex (k : ℕ) :=
  Fin (k + 1) × ((ℤ × (Fin (k + 1) ⊕ ℕ)) ⊕ (ℤ × Fin (k + 1)))

/-- Canonical homeomorphism between `Fin (k + 1) → CantorBase k` and `BaseBoolIndex k → Bool`. -/
def baseCubeToBoolPi (k : ℕ) :
    (Fin (k + 1) → CantorBase k) ≃ₜ (BaseBoolIndex k → Bool) where
  toFun u idx := u idx.1 idx.2.1 idx.2.2
  invFun v j r s := v (j, (r, s))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun idx ↦
    (continuous_apply idx.2.2).comp ((continuous_apply idx.2.1).comp (continuous_apply idx.1))
  continuous_invFun := continuous_pi fun j ↦ continuous_pi fun r ↦ continuous_pi fun s ↦
    continuous_apply (j, (r, s))

@[simp, grind =]
lemma baseCubeToBoolPi_apply (k : ℕ) (u : Fin (k + 1) → CantorBase k) (idx : BaseBoolIndex k) :
    baseCubeToBoolPi k u idx = u idx.1 idx.2.1 idx.2.2 := by
  simp [baseCubeToBoolPi]

/-- Canonical homeomorphism between `Fin (k + 1) → CantorBase k × CantorFiber k` and
`JointBoolIndex k → Bool`. -/
def jointCubeToBoolPi (k : ℕ) :
    (Fin (k + 1) → CantorBase k × CantorFiber k) ≃ₜ (JointBoolIndex k → Bool) where
  toFun ω idx := Sum.elim
    (fun p : ℤ × (Fin (k + 1) ⊕ ℕ) ↦ (ω idx.1).1 p.1 p.2)
    (fun q : ℤ × Fin (k + 1) ↦ (ω idx.1).2 q.1 q.2)
    idx.2
  invFun v j :=
    (fun r s ↦ v (j, Sum.inl (r, s)), fun r l ↦ v (j, Sum.inr (r, l)))
  left_inv ω := by funext j; exact Prod.ext rfl rfl
  right_inv v := by funext ⟨j, s⟩; cases s <;> rfl
  continuous_toFun := by
    refine continuous_pi fun ⟨j, s⟩ ↦ ?_
    cases s with
    | inl p =>
      exact (continuous_apply p.2).comp
        ((continuous_apply p.1).comp (continuous_fst.comp (continuous_apply j)))
    | inr q =>
      exact (continuous_apply q.2).comp
        ((continuous_apply q.1).comp (continuous_snd.comp (continuous_apply j)))
  continuous_invFun := by
    refine continuous_pi fun j ↦ Continuous.prodMk ?_ ?_
    · exact continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_apply (j, Sum.inl (r, s))
    · exact continuous_pi fun r ↦ continuous_pi fun l ↦ continuous_apply (j, Sum.inr (r, l))

/-- Measurability of `jointCubeToBoolPi k` with respect to the product $\sigma$-algebras. -/
lemma measurable_jointCubeToBoolPi (k : ℕ) :
    Measurable (jointCubeToBoolPi k) := by
  refine Measurable.of_eval fun ⟨j, s⟩ ↦ ?_
  have heval_j : Measurable (fun ω : Fin (k + 1) → CantorBase k × CantorFiber k ↦ ω j) :=
    measurable_pi_apply j
  cases s with
  | inl p =>
    exact ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).comp
      (measurable_fst.comp heval_j)
  | inr q =>
    exact ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1)).comp
      (measurable_snd.comp heval_j)

/-- Measurability of `(jointCubeToBoolPi k).symm` with respect to the product $\sigma$-algebras. -/
lemma measurable_jointCubeToBoolPi_symm (k : ℕ) :
    Measurable (jointCubeToBoolPi k).symm := by
  refine Measurable.of_eval fun j ↦ Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦
      measurable_pi_apply (j, Sum.inl (r, s))
  · exact Measurable.of_eval fun r ↦ Measurable.of_eval fun l ↦
      measurable_pi_apply (j, Sum.inr (r, l))

/-- Any space homeomorphic to `I → Bool` (for countable `I`) via a bimeasurable homeomorphism is
a `BorelSpace`. -/
lemma borelSpace_of_homeomorph_boolPi {α I : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [Countable I] (e : α ≃ₜ (I → Bool)) (he : Measurable e) (he_symm : Measurable e.symm) :
    BorelSpace α := by
  have hops : OpensMeasurableSpace α := by
    refine ⟨MeasurableSpace.generateFrom_le fun U hU ↦ ?_⟩
    have heq : U = e ⁻¹' (e.symm ⁻¹' U) := by ext x; simp
    rw [heq]
    exact he ((e.symm.isOpen_preimage.mpr hU).measurableSet)
  refine ⟨le_antisymm ?_ hops.borel_le⟩
  have he_borel : @Measurable _ _ (borel α) (borel (I → Bool)) e := e.continuous.borel_measurable
  have hjb : borel (I → Bool) = (inferInstance : MeasurableSpace (I → Bool)) :=
    BorelSpace.measurable_eq.symm
  rw [hjb] at he_borel
  have hid : @Measurable _ _ (borel α) (inferInstance : MeasurableSpace α) id := by
    have hcomp : (e.symm : _ → _) ∘ (e : _ → _) = id := funext e.left_inv
    rw [← hcomp]
    exact he_symm.comp he_borel
  intro S hS
  exact hid hS

/-- Open subsets of `Fin (k + 1) → CantorBase k × CantorFiber k` are product-measurable. -/
lemma opensMeasurableSpace_jointCube (k : ℕ) :
    OpensMeasurableSpace (Fin (k + 1) → CantorBase k × CantorFiber k) := by
  refine ⟨MeasurableSpace.generateFrom_le fun U hU ↦ ?_⟩
  let e := jointCubeToBoolPi k
  have heq : U = e ⁻¹' (e.symm ⁻¹' U) := by
    ext ω; simp [e]
  rw [heq]
  exact (measurable_jointCubeToBoolPi k) ((e.symm.isOpen_preimage.mpr hU).measurableSet)

/-- The product $\sigma$-algebra on `Fin (k + 1) → CantorBase k` coincides with its Borel
$\sigma$-algebra. -/
lemma borelSpace_baseCube (k : ℕ) :
    BorelSpace (Fin (k + 1) → CantorBase k) := by
  refine borelSpace_of_homeomorph_boolPi (baseCubeToBoolPi k) ?_ ?_
  · refine Measurable.of_eval fun idx ↦ ?_
    exact (measurable_pi_apply idx.2.2).comp
      ((measurable_pi_apply idx.2.1).comp (measurable_pi_apply idx.1))
  · refine Measurable.of_eval fun j ↦ Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ ?_
    exact measurable_pi_apply (j, (r, s))

/-- The product $\sigma$-algebra on `Fin (k + 1) → CantorBase k × CantorFiber k` coincides with
its Borel $\sigma$-algebra. -/
lemma borelSpace_jointCube (k : ℕ) :
    BorelSpace (Fin (k + 1) → CantorBase k × CantorFiber k) :=
  borelSpace_of_homeomorph_boolPi (jointCubeToBoolPi k)
    (measurable_jointCubeToBoolPi k) (measurable_jointCubeToBoolPi_symm k)

/-- Two probability measures on `Fin (k + 1) → CantorBase k × CantorFiber k` agreeing on all
clopen sets are equal. -/
lemma measure_eq_of_forall_isClopen_jointCube {k : ℕ}
    {μ₁ μ₂ : Measure (Fin (k + 1) → CantorBase k × CantorFiber k)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hcl : ∀ W : Set (Fin (k + 1) → CantorBase k × CantorFiber k), IsClopen W → μ₁ W = μ₂ W) :
    μ₁ = μ₂ := by
  let e := jointCubeToBoolPi k
  have he_meas : Measurable e := measurable_jointCubeToBoolPi k
  have he_symm_meas : Measurable e.symm := measurable_jointCubeToBoolPi_symm k
  have hmap1 : IsProbabilityMeasure (μ₁.map e) :=
    ⟨by rw [Measure.map_apply he_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmap2 : IsProbabilityMeasure (μ₂.map e) :=
    ⟨by rw [Measure.map_apply he_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmap_eq : μ₁.map e = μ₂.map e := by
    refine measure_eq_of_forall_isClopen_boolPi fun S hS ↦ ?_
    have hpre_cl : IsClopen (e ⁻¹' S) := ⟨hS.1.preimage e.continuous, hS.2.preimage e.continuous⟩
    rw [Measure.map_apply he_meas hS.1.measurableSet,
      Measure.map_apply he_meas hS.1.measurableSet]
    exact hcl (e ⁻¹' S) hpre_cl
  calc
    μ₁ = μ₁.map id := Measure.map_id.symm
    _ = μ₁.map (e.symm ∘ e) := by
          have hid : (e.symm : _ → _) ∘ (e : _ → _) = id := funext e.left_inv
          rw [hid]
    _ = (μ₁.map e).map e.symm := (Measure.map_map he_symm_meas he_meas).symm
    _ = (μ₂.map e).map e.symm := by rw [hmap_eq]
    _ = μ₂.map (e.symm ∘ e) := Measure.map_map he_symm_meas he_meas
    _ = μ₂ := by
          have hid : (e.symm : _ → _) ∘ (e : _ → _) = id := funext e.left_inv
          rw [hid, Measure.map_id]

/-- Symbolic itinerary factor map `X → CantorBase k` recording the orbit indicators of `A 0, ...,
A k` and the `Encodable.encode` bits of `n (S^r x)` along all `r : ℤ`. -/
noncomputable def baseFactorMap {X : Type*} [MeasurableSpace X] {k : ℕ} (S : X ≃ᵐ X)
    (A : Fin (k + 1) → Set X) (n : X → ℤ) (x : X) : CantorBase k := by
  classical
  exact fun r : ℤ ↦ Sum.elim
    (fun j : Fin (k + 1) ↦ decide ((S.toEquiv ^ r) x ∈ A j))
    (fun b : ℕ ↦ (Encodable.encode (n ((S.toEquiv ^ r) x))).testBit b)

/-- Symbolic itinerary factor map `Y → CantorFiber k` recording the orbit indicators of `B 0, ...,
B k` along all `r : ℤ`. -/
noncomputable def fiberFactorMap {Y : Type*} [MeasurableSpace Y] {k : ℕ} (T : Y ≃ᵐ Y)
    (B : Fin (k + 1) → Set Y) (y : Y) : CantorFiber k := by
  classical
  exact fun r : ℤ ↦ fun j : Fin (k + 1) ↦ decide ((T.toEquiv ^ r) y ∈ B j)

private lemma measurable_zpow_measEquiv {Z : Type*} [MeasurableSpace Z] (G : Z ≃ᵐ Z) (r : ℤ) :
    Measurable ⇑(G.toEquiv ^ r) := by
  rcases Int.eq_nat_or_neg r with ⟨m, rfl | rfl⟩
  · have h : (⇑(G.toEquiv ^ (m : ℤ)) : Z → Z) = (G : Z → Z)^[m] := by
      ext z; rw [zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]
    rw [h]; exact G.measurable.iterate m
  · have h : (⇑(G.toEquiv ^ (-(m : ℤ))) : Z → Z) = (G.symm : Z → Z)^[m] := by
      ext z; rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow]; rfl
    rw [h]; exact G.symm.measurable.iterate m

private lemma measurable_decide_mem {Z : Type*} [MeasurableSpace Z] {E : Set Z}
    (hE : MeasurableSet E) (inst : DecidablePred (· ∈ E)) :
    Measurable (fun z : Z ↦ @decide (z ∈ E) (inst z)) := by
  classical
  intro S _
  have hpre : (fun z : Z ↦ @decide (z ∈ E) (inst z)) ⁻¹' S =
      (if true ∈ S then E else ∅) ∪ (if false ∈ S then Eᶜ else ∅) := by
    ext z
    by_cases hz : z ∈ E
    · simp [hz]
    · simp [hz]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · by_cases ht : true ∈ S
    · simp only [ht, ↓reduceIte]; exact hE
    · simp only [ht, ↓reduceIte]; exact MeasurableSet.empty
  · by_cases hf : false ∈ S
    · simp only [hf, ↓reduceIte]; exact hE.compl
    · simp only [hf, ↓reduceIte]; exact MeasurableSet.empty

/-- `baseFactorMap S A n` is measurable whenever `A` is measurable and `n` is measurable. -/
lemma measurable_baseFactorMap {X : Type*} [MeasurableSpace X] {k : ℕ} (S : X ≃ᵐ X)
    {A : Fin (k + 1) → Set X} (hA : ∀ j, MeasurableSet (A j)) {n : X → ℤ} (hn : Measurable n) :
    Measurable (baseFactorMap S A n) := by
  classical
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ ?_
  cases s with
  | inl j =>
    exact measurable_decide_mem ((measurable_zpow_measEquiv S r) (hA j)) _
  | inr b =>
    have hbit : Measurable (fun z : ℤ ↦ (Encodable.encode z).testBit b) :=
      measurable_of_countable _
    exact hbit.comp (hn.comp (measurable_zpow_measEquiv S r))

/-- `fiberFactorMap T B` is measurable whenever each `B j` is measurable. -/
lemma measurable_fiberFactorMap {Y : Type*} [MeasurableSpace Y] {k : ℕ} (T : Y ≃ᵐ Y)
    {B : Fin (k + 1) → Set Y} (hB : ∀ j, MeasurableSet (B j)) :
    Measurable (fiberFactorMap T B) := by
  classical
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun j ↦ ?_
  exact measurable_decide_mem ((measurable_zpow_measEquiv T r) (hB j)) _

/-- `baseFactorMap S A n` semiconjugates `S` to the left shift `coordShift (· + 1)`. -/
lemma semiconj_baseFactorMap {X : Type*} [MeasurableSpace X] {k : ℕ} (S : X ≃ᵐ X)
    (A : Fin (k + 1) → Set X) (n : X → ℤ) :
    Semiconj (baseFactorMap S A n) S (coordShift (· + (1 : ℤ))) := by
  intro x
  funext r s
  have hiter : (S.toEquiv ^ r) (S x) = (S.toEquiv ^ (r + 1)) x := by
    have hS : S x = (S.toEquiv ^ (1 : ℤ)) x := by rw [zpow_one]; rfl
    rw [hS, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
  cases s <;> simp [baseFactorMap, coordShift_apply, hiter]

/-- `fiberFactorMap T B` semiconjugates `T` to the left shift `coordShift (· + 1)`. -/
lemma semiconj_fiberFactorMap {Y : Type*} [MeasurableSpace Y] {k : ℕ} (T : Y ≃ᵐ Y)
    (B : Fin (k + 1) → Set Y) :
    Semiconj (fiberFactorMap T B) T (coordShift (· + (1 : ℤ))) := by
  intro y
  funext r j
  have hiter : (T.toEquiv ^ r) (T y) = (T.toEquiv ^ (r + 1)) y := by
    have hT : T y = (T.toEquiv ^ (1 : ℤ)) y := by rw [zpow_one]; rfl
    rw [hT, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
  simp [fiberFactorMap, coordShift_apply, hiter]

/-- Two-sided Bernoulli shift `ω ↦ (fun r ↦ ω (r + 1))` as a measurable automorphism of `ℤ → α`. -/
def cantorShiftEquiv (α : Type*) [MeasurableSpace α] : (ℤ → α) ≃ᵐ (ℤ → α) where
  toFun := coordShift (· + (1 : ℤ))
  invFun := coordShift (· + (-1 : ℤ))
  left_inv ω := by funext r; simp [coordShift_apply]
  right_inv ω := by funext r; simp [coordShift_apply]
  measurable_toFun := measurable_coordShift (· + (1 : ℤ))
  measurable_invFun := measurable_coordShift (· + (-1 : ℤ))

@[simp, grind =]
lemma cantorShiftEquiv_apply (α : Type*) [MeasurableSpace α] (ω : ℤ → α) (r : ℤ) :
    cantorShiftEquiv α ω r = ω (r + 1) :=
  coordShift_apply (· + (1 : ℤ)) ω r

@[simp, grind =]
lemma cantorShiftEquiv_symm_apply (α : Type*) [MeasurableSpace α] (ω : ℤ → α) (r : ℤ) :
    (cantorShiftEquiv α).symm ω r = ω (r + (-1 : ℤ)) :=
  coordShift_apply (· + (-1 : ℤ)) ω r

/-- `cantorShiftEquiv α` is continuous in the product topology on `ℤ → α`. -/
lemma continuous_cantorShiftEquiv (α : Type*) [TopologicalSpace α] [MeasurableSpace α] :
    Continuous (cantorShiftEquiv α) :=
  continuous_pi fun r ↦ by
    simpa only [cantorShiftEquiv_apply] using continuous_apply (r + 1)

/-- Measurable integer cocycle decoded from the time-`0` binary digits of `ω : CantorBase k`. -/
noncomputable def baseFactorCocycle (k : ℕ) (ω : CantorBase k) : ℤ := by
  classical
  exact if h : ∃ z : ℤ, ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode z).testBit b then
    Classical.choose h
  else 0

/-- If the time-`0` binary bits of `ω` match `Encodable.encode w`, then
`baseFactorCocycle k ω = w`. -/
lemma baseFactorCocycle_eq_of_forall {k : ℕ} {ω : CantorBase k} {w : ℤ}
    (hw : ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode w).testBit b) :
    baseFactorCocycle k ω = w := by
  classical
  have hex : ∃ z : ℤ, ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode z).testBit b := ⟨w, hw⟩
  dsimp only [baseFactorCocycle]
  by_cases h : ∃ z : ℤ, ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode z).testBit b
  · simp only [h, ↓reduceDIte]
    have hspec := Classical.choose_spec h
    apply Encodable.encode_injective
    apply Nat.eq_of_testBit_eq
    intro b
    exact (hspec b).symm.trans (hw b)
  · exact (h hex).elim

/-- `baseFactorCocycle k` is Borel measurable on `CantorBase k`. -/
lemma measurable_baseFactorCocycle (k : ℕ) : Measurable (baseFactorCocycle k) := by
  intro S _
  have hpre : baseFactorCocycle k ⁻¹' S = ⋃ z ∈ S, baseFactorCocycle k ⁻¹' {z} := by
    ext ω; simp
  rw [hpre]
  refine MeasurableSet.biUnion (to_countable S) fun w _ ↦ ?_
  let bitMatch (z : ℤ) : Set (CantorBase k) :=
    ⋂ b : ℕ, (fun ω : CantorBase k ↦ ω 0 (Sum.inr b)) ⁻¹' {(Encodable.encode z).testBit b}
  have hbitMatch_meas (z : ℤ) : MeasurableSet (bitMatch z) :=
    MeasurableSet.iInter fun b ↦
      ((measurable_pi_apply (Sum.inr b)).comp (measurable_pi_apply 0))
        (measurableSet_singleton _)
  have hbitMatch_iff (z : ℤ) (ω : CantorBase k) :
      ω ∈ bitMatch z ↔ ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode z).testBit b := by
    simp [bitMatch]
  by_cases hw0 : w = 0
  · subst hw0
    have heq :
        baseFactorCocycle k ⁻¹' {(0 : ℤ)} = (⋃ z : ℤ, bitMatch z)ᶜ ∪ bitMatch 0 := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion,
        hbitMatch_iff]
      constructor
      · intro h0
        by_cases hex : ∃ z : ℤ, ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode z).testBit b
        · rcases hex with ⟨z, hz⟩
          have hzw : z = 0 := (baseFactorCocycle_eq_of_forall hz).symm.trans h0
          subst hzw
          exact Or.inr hz
        · exact Or.inl hex
      · rintro (hno | h0)
        · dsimp only [baseFactorCocycle]
          by_cases h : ∃ z : ℤ, ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode z).testBit b
          · exact (hno h).elim
          · simp only [h, ↓reduceDIte]
        · exact baseFactorCocycle_eq_of_forall h0
    rw [heq]
    exact (MeasurableSet.iUnion hbitMatch_meas).compl.union (hbitMatch_meas 0)
  · have heq : baseFactorCocycle k ⁻¹' {w} = bitMatch w := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, hbitMatch_iff]
      refine ⟨fun h ↦ ?_, baseFactorCocycle_eq_of_forall⟩
      by_cases hex : ∃ z : ℤ, ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode z).testBit b
      · rcases hex with ⟨z, hz⟩
        have hzw : z = w := (baseFactorCocycle_eq_of_forall hz).symm.trans h
        rwa [← hzw]
      · have h0 : baseFactorCocycle k ω = 0 := by
          dsimp only [baseFactorCocycle]
          by_cases h' : ∃ z : ℤ, ∀ b : ℕ, ω 0 (Sum.inr b) = (Encodable.encode z).testBit b
          · exact (hex h').elim
          · simp only [h', ↓reduceDIte]
        exact (hw0 (h.symm.trans h0)).elim
    rw [heq]
    exact hbitMatch_meas w

/-- `baseFactorCocycle k` recovers `n x` along `baseFactorMap S A n x`. -/
lemma baseFactorCocycle_comp {X : Type*} [MeasurableSpace X] {k : ℕ} (S : X ≃ᵐ X)
    (A : Fin (k + 1) → Set X) (n : X → ℤ) (x : X) :
    baseFactorCocycle k (baseFactorMap S A n x) = n x :=
  baseFactorCocycle_eq_of_forall fun b ↦ by simp [baseFactorMap]

/-- Upper bit-length bound for integers in `[-M, M]`. -/
def approxBitBound (M : ℕ) : ℕ :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)).sup Encodable.encode + 1

/-- Continuous finite-bit truncation of `baseFactorCocycle k` matching all integers in `[-M, M]`. -/
def approxFactorCocycle (k M : ℕ) (ω : CantorBase k) : ℤ :=
  ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    if ∀ b ∈ Finset.range (approxBitBound M),
      ω 0 (Sum.inr b) = (Encodable.encode z).testBit b then z else 0

/-- Every value of `approxFactorCocycle k M` lies in `Finset.Icc (-(M : ℤ)) (M : ℤ)`. -/
lemma approxFactorCocycle_mem_Icc (k M : ℕ) (ω : CantorBase k) :
    approxFactorCocycle k M ω ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
  classical
  dsimp only [approxFactorCocycle]
  by_cases hex : ∃ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∀ b ∈ Finset.range (approxBitBound M),
        ω 0 (Sum.inr b) = (Encodable.encode z).testBit b
  · rcases hex with ⟨z₀, hz₀_mem, hz₀_bits⟩
    have hsum_eq :
        (∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if ∀ b ∈ Finset.range (approxBitBound M),
            ω 0 (Sum.inr b) = (Encodable.encode z).testBit b then z else 0) = z₀ := by
      rw [Finset.sum_eq_single z₀]
      · exact ite_eq_left hz₀_bits
      · intro z hz_mem hzne
        by_cases hz_bits : ∀ b ∈ Finset.range (approxBitBound M),
            ω 0 (Sum.inr b) = (Encodable.encode z).testBit b
        · exfalso
          apply hzne
          apply Encodable.encode_injective
          apply Nat.eq_of_testBit_eq
          intro b
          by_cases hb : b < approxBitBound M
          · exact (hz_bits b (Finset.mem_range.mpr hb)).symm.trans
              (hz₀_bits b (Finset.mem_range.mpr hb))
          · have hz1 : Encodable.encode z < approxBitBound M :=
              Nat.lt_succ_of_le (Finset.le_sup hz_mem)
            have hz2 : Encodable.encode z₀ < approxBitBound M :=
              Nat.lt_succ_of_le (Finset.le_sup hz₀_mem)
            have hb1 : (Encodable.encode z).testBit b = false := Nat.testBit_lt_two_pow
              (hz1.trans_le
                (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))
            have hb2 : (Encodable.encode z₀).testBit b = false := Nat.testBit_lt_two_pow
              (hz2.trans_le
                (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))
            rw [hb1, hb2]
        · exact ite_eq_right hz_bits
      · intro hnot; exact (hnot hz₀_mem).elim
    convert hz₀_mem
  · push Not at hex
    have hsum0 :
        (∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if ∀ b ∈ Finset.range (approxBitBound M),
            ω 0 (Sum.inr b) = (Encodable.encode z).testBit b then z else 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      obtain ⟨b, hb, hne⟩ := hex z hz
      have hnot : ¬(∀ b ∈ Finset.range (approxBitBound M),
          ω 0 (Sum.inr b) = (Encodable.encode z).testBit b) :=
        fun hall ↦ hne (hall b hb)
      exact ite_eq_right hnot
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    convert h0mem

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace β] (s : Finset α)
    (f : α → β → ℤ) (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- `approxFactorCocycle k M` is continuous on `CantorBase k`. -/
lemma continuous_approxFactorCocycle (k M : ℕ) : Continuous (approxFactorCocycle k M) := by
  classical
  refine continuous_sum_finset _ _ fun z _ ↦ ?_
  have hcl : IsClopen {ω : CantorBase k |
      ∀ b ∈ Finset.range (approxBitBound M),
        ω 0 (Sum.inr b) = (Encodable.encode z).testBit b} := by
    have heq : {ω : CantorBase k |
        ∀ b ∈ Finset.range (approxBitBound M),
          ω 0 (Sum.inr b) = (Encodable.encode z).testBit b} =
        ⋂ b ∈ Finset.range (approxBitBound M),
          (fun ω : CantorBase k ↦ ω 0 (Sum.inr b)) ⁻¹' {(Encodable.encode z).testBit b} := by
      ext ω; simp
    rw [heq]
    exact isClopen_biInter_finset (Finset.range (approxBitBound M)) fun b _ ↦
      (isClopen_discrete ({(Encodable.encode z).testBit b} : Set Bool)).preimage
        ((continuous_apply (Sum.inr b)).comp (continuous_apply 0))
  exact Continuous.if
    (fun ω hfr ↦ by rw [hcl.frontier_eq] at hfr; exact False.elim hfr)
    continuous_const continuous_const

/-- Whenever `|n x| ≤ M`, `approxFactorCocycle k M (baseFactorMap S A n x)` equals `n x`. -/
lemma approxFactorCocycle_eq_of_abs_le {X : Type*} [MeasurableSpace X] {k M : ℕ}
    (S : X ≃ᵐ X) (A : Fin (k + 1) → Set X) (n : X → ℤ) {x : X} (hx : |n x| ≤ (M : ℤ)) :
    approxFactorCocycle k M (baseFactorMap S A n x) = n x := by
  classical
  have hmem : n x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
    Finset.mem_Icc.mpr (abs_le.mp hx)
  simp only [approxFactorCocycle, baseFactorMap, Sum.elim_inr]
  rw [Finset.sum_eq_single (n x)]
  · simp
  · intro z hzIcc hzne
    by_cases hcond : ∀ b ∈ Finset.range (approxBitBound M),
        (Encodable.encode (n ((S.toEquiv ^ (0 : ℤ)) x))).testBit b =
          (Encodable.encode z).testBit b
    · exfalso
      apply hzne
      apply Encodable.encode_injective
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < approxBitBound M
      · exact (hcond b (Finset.mem_range.mpr hb)).symm
      · have hz_le : Encodable.encode z < approxBitBound M :=
          Nat.lt_succ_of_le (Finset.le_sup hzIcc)
        have hnx_le : Encodable.encode (n x) < approxBitBound M :=
          Nat.lt_succ_of_le (Finset.le_sup hmem)
        have h1 : (Encodable.encode z).testBit b = false := Nat.testBit_lt_two_pow
          (hz_le.trans_le
            (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))
        have h2 : (Encodable.encode (n x)).testBit b = false := Nat.testBit_lt_two_pow
          (hnx_le.trans_le
            (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))
        rw [h1, h2]
    · simp only [hcond, ↓reduceIte]
  · intro hnot
    exact (hnot hmem).elim

/-- Time-`0` cylinder set in `CantorBase k` corresponding to `A j`. -/
def baseCylSet (k : ℕ) (j : Fin (k + 1)) : Set (CantorBase k) :=
  {ω | ω 0 (Sum.inl j) = true}

/-- Time-`0` cylinder set in `CantorFiber k` corresponding to `B j`. -/
def fiberCylSet (k : ℕ) (j : Fin (k + 1)) : Set (CantorFiber k) :=
  {ω | ω 0 j = true}

/-- `baseCylSet k j` is clopen in `CantorBase k`. -/
lemma isClopen_baseCylSet (k : ℕ) (j : Fin (k + 1)) : IsClopen (baseCylSet k j) := by
  have heval : Continuous (fun ω : CantorBase k ↦ ω 0 (Sum.inl j)) :=
    (continuous_apply (Sum.inl j)).comp (continuous_apply 0)
  exact (isClopen_discrete ({true} : Set Bool)).preimage heval

/-- `fiberCylSet k j` is clopen in `CantorFiber k`. -/
lemma isClopen_fiberCylSet (k : ℕ) (j : Fin (k + 1)) : IsClopen (fiberCylSet k j) := by
  have heval : Continuous (fun ω : CantorFiber k ↦ ω 0 j) :=
    (continuous_apply j).comp (continuous_apply 0)
  exact (isClopen_discrete ({true} : Set Bool)).preimage heval

/-- Pulling back `baseCylSet k j` along `baseFactorMap S A n` recovers `A j`. -/
lemma preimage_baseCylSet {X : Type*} [MeasurableSpace X] {k : ℕ} (S : X ≃ᵐ X)
    (A : Fin (k + 1) → Set X) (n : X → ℤ) (j : Fin (k + 1)) :
    baseFactorMap S A n ⁻¹' baseCylSet k j = A j := by
  classical
  ext x; simp [baseCylSet, baseFactorMap]

/-- Pulling back `fiberCylSet k j` along `fiberFactorMap T B` recovers `B j`. -/
lemma preimage_fiberCylSet {Y : Type*} [MeasurableSpace Y] {k : ℕ} (T : Y ≃ᵐ Y)
    (B : Fin (k + 1) → Set Y) (j : Fin (k + 1)) :
    fiberFactorMap T B ⁻¹' fiberCylSet k j = B j := by
  classical
  ext y; simp [fiberCylSet, fiberFactorMap]

end SymbolicMultipleMixing

end Papers.arxiv_2411_13486
