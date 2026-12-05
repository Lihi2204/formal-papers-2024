module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Michael Kerber and Florian Russold, "Graphcode: Learning from multiparameter persistent homology
   using graph neural networks", arXiv:2405.14302v1, https://arxiv.org/abs/2405.14302v1. Original
   paper copyright (c) 2024 Michael Kerber and Florian Russold, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Papers.arxiv_2405_14302.SimplicialHomology
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.ModularLattice
import Mathlib.Tactic.FinCases
/-!
# Simplicial Filtrations, Birth and Death Indices, and Barcode Bases over $\mathbb{Z}_2$
Finite simplicial filtrations, cycle birth/death indices, barcode bases, persistent homology
diagonalization, existence, barcode uniqueness, and the two-row benchmark under standard Lean
axioms.
## Main declarations
* `SimplicialFiltration`, `filtrationCycleSubmodule`, `filtrationBoundarySubmodule`,
  `cycleBirthIndex`, `cycleDeathIndex`, `cycleBar`, `IsAlreadyBornAt`, `IsAliveAt`, `HasDiedAt`,
  `IsLiteralDeadAt`, `BarcodeBasis`, `exists_barcodeBasis`, `BarcodeBasis.aliveHomologyBasis`,
  `BarcodeBasis.zmodTwoHomologyMap_aliveHomologyBasis`, `BarcodeBasis.exists_equiv_bar_eq`,
  `BarcodeBasis.multiset_bar_eq`, `fig3LowerFiltration`, `fig3UpperFiltration`,
  `fig3UpperFiltration_barcode_multiset_eq`, `not_exists_literalDead_basis_fig3LowerFiltration`.
## Source correspondence
* `arXiv:2405.14302v1`, Section 2 (`\label{sec:persistent_homology}`, lines 306–363) and
  Figure 3 left (`\label{fig:bifiltration}`, lines 335–344).
## Formalization Notes
* In Definition `\label{def:barcode_basis}` (lines 325–333), defining "dead at `ℓ`" as the
  literal complement `¬ IsAliveAt` classifies unborn cycles (`ℓ < birth(α)`) as dead and fails on
  the Figure 3 lower-row filtration (`not_exists_literalDead_basis_fig3LowerFiltration`); this is
  repaired by `HasDiedAt` (`death(α) ≤ ℓ`, equivalently `hasDiedAt_iff_born_and_not_alive`).
-/
@[expose] public section
namespace Papers.arxiv_2405_14302
open PreAbstractSimplicialComplex CategoryTheory
universe u
variable {V : Type u} {n : ℕ}
/-- A finite `(n + 1)`-stage simplicial filtration `F_0 ≤ F_1 ≤ ⋯ ≤ F_n` on vertex type `V`. -/
abbrev SimplicialFiltration (V : Type u) (n : ℕ) := Fin (n + 1) →o PreAbstractSimplicialComplex V
local notation "SFil" => SimplicialFiltration
local notation "ZSub" => zmodTwoCycleSubmodule
local notation "bdy_le_cyc" => zmodTwoBoundarySubmodule_le_zmodTwoCycleSubmodule
local notation "Span2" => Submodule.span (ZMod 2)
local notation "Basis2" => Module.Basis
/-- Submodule spanned over `ZMod 2` by the elements of `b` satisfying `P`. -/
noncomputable abbrev basisSubspan {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {ι : Type*}
    (b : Basis2 ι (ZMod 2) W) (P : ι → Prop) : Submodule (ZMod 2) W :=
  Span2 ((fun k : {k // P k} ↦ b k.1) '' Set.univ)
/-- Terminal cycle submodule `Z_p(F_n)` of a simplicial filtration `F`. -/
noncomputable abbrev filtrationTerminalCycle (F : SFil V n) (p : ℕ) := ZSub (F (Fin.last n)) p
/-- Triviality predicate `Subsingleton (ZModTwoHomology (F_n) p)` for terminal homology. -/
abbrev HasTrivialTerminalHomology (F : SFil V n) (p : ℕ) : Prop :=
  Subsingleton (ZModTwoHomology (F (Fin.last n)) p)
local notation "SpanP" => basisSubspan
local notation "Zlast" => filtrationTerminalCycle
local notation "TrivLast" => HasTrivialTerminalHomology
/-- Image inside `Z_p(F_n)` of the stage-`i` cycle space `Z_p(F_i)` along `F_i ≤ F_n`. -/
noncomputable def filtrationCycleSubmodule (F : SFil V n) (p : ℕ) (i : Fin (n + 1)) :
    Submodule (ZMod 2) (Zlast F p) :=
  LinearMap.range (zmodTwoCycleMap (F.monotone (Fin.le_last i)) p)
/-- Image inside `Z_p(F_n)` of the stage-`i` boundary space `B_p(F_i)` along `F_i ≤ F_n`. -/
noncomputable def filtrationBoundarySubmodule (F : SFil V n) (p : ℕ) (i : Fin (n + 1)) :
    Submodule (ZMod 2) (Zlast F p) := ((zmodTwoBoundarySubmodule (F i) p).map
  (zmodTwoChainMap (F.monotone (Fin.le_last i)) p)).comap (Zlast F p).subtype
local notation "CycSub" => filtrationCycleSubmodule
local notation "BdySub" => filtrationBoundarySubmodule
lemma filtrationCycleSubmodule_mono (F : SFil V n) (p : ℕ) : Monotone (CycSub F p) :=
  fun _ j hij _ ⟨α, hα⟩ ↦ ⟨zmodTwoCycleMap (F.monotone hij) p α, (LinearMap.congr_fun
    (zmodTwoCycleMap_comp (F.monotone hij) (F.monotone (Fin.le_last j)) p) α).trans hα⟩
lemma filtrationBoundarySubmodule_mono (F : SFil V n) (p : ℕ) : Monotone (BdySub F p) :=
  fun _ j hij _ ⟨c, hc, hcx⟩ ↦ ⟨zmodTwoChainMap (F.monotone hij) p c,
    zmodTwoChainMap_mem_zmodTwoBoundarySubmodule (F.monotone hij) hc, (LinearMap.congr_fun
      (zmodTwoChainMap_comp (F.monotone hij) (F.monotone (Fin.le_last j)) p) c).trans hcx⟩
lemma filtrationBoundarySubmodule_le_filtrationCycleSubmodule (F : SFil V n) (p : ℕ)
    (i : Fin (n + 1)) : BdySub F p i ≤ CycSub F p i :=
  fun _ ⟨c, hc, hEq⟩ ↦ ⟨⟨c, bdy_le_cyc (F i) p hc⟩, Subtype.ext hEq⟩
@[simp] lemma filtrationCycleSubmodule_last (F : SFil V n) (p : ℕ) :
    CycSub F p (Fin.last n) = ⊤ := eq_top_iff.mpr fun α _ ↦ ⟨α, by simp⟩
lemma filtrationBoundarySubmodule_last (F : SFil V n) {p : ℕ} (htriv : TrivLast F p) :
    BdySub F p (Fin.last n) = ⊤ := by
  have hBZ := (subsingleton_zmodTwoHomology_iff (F (Fin.last n)) p).mp htriv
  exact eq_top_iff.mpr fun α _ ↦ ⟨α.1, hBZ.symm ▸ α.2, by simp [zmodTwoChainMap_id]⟩
lemma mem_filtrationCycleSubmodule_iff_apply_eq_zero (F : SFil V n) (p : ℕ) (i : Fin (n + 1))
    (α : Zlast F p) :
    α ∈ CycSub F p i ↔ ∀ σ : (F (Fin.last n)).Simplex p, σ.1 ∉ F i → α.1 σ = 0 := by
  let hi := F.monotone (Fin.le_last i); refine ⟨fun ⟨β, hβ⟩ σ hσ ↦
    hβ ▸ Finsupp.mapDomain_of_notMem_range _ _ fun ⟨τ, hτ⟩ ↦ hσ (hτ ▸ τ.2.1), fun hzero ↦ ?_⟩
  have hsupp : (α.1.support : Set ((F (Fin.last n)).Simplex p)) ⊆ Set.range (Simplex.mapOfLE hi) :=
    fun σ hσ ↦ ⟨⟨σ.1, by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hσ) (hzero σ hn), σ.2.2⟩,
      Subtype.ext rfl⟩
  let c := Finsupp.comapDomain (Simplex.mapOfLE hi) α.1 (Simplex.mapOfLE_injective hi).injOn
  have hm : zmodTwoChainMap hi p c = α.1 := Finsupp.mapDomain_comapDomain (Simplex.mapOfLE hi)
    (Simplex.mapOfLE_injective hi) α.1 hsupp
  exact ⟨⟨c, (zmodTwoChainMap_mem_zmodTwoCycleSubmodule_iff hi).mp (hm.symm ▸ α.2)⟩, Subtype.ext hm⟩
/-- Birth index of `α ∈ Z_p(F_n)`, minimal `i` with `α ∈ filtrationCycleSubmodule F p i`. -/
noncomputable def cycleBirthIndex (F : SFil V n) {p : ℕ} (α : Zlast F p) : Fin (n + 1) :=
  @Fin.find (n + 1) (fun i ↦ ∀ ℓ, i ≤ ℓ → α ∈ CycSub F p ℓ) (Classical.decPred _)
    ⟨Fin.last n, fun ℓ hℓ ↦ by simp [le_antisymm (Fin.le_last ℓ) hℓ]⟩
/-- `cycleBirthIndex F α ≤ i` iff `α` lies in `filtrationCycleSubmodule F p i`. -/
@[simp, grind =] theorem cycleBirthIndex_le_iff (F : SFil V n) {p : ℕ} (α : Zlast F p)
    (i : Fin (n + 1)) : cycleBirthIndex F α ≤ i ↔ α ∈ CycSub F p i := by
  unfold cycleBirthIndex; rw [@Fin.find_le_iff _ _ (Classical.decPred _)]
  exact ⟨fun ⟨m, hmi, hm⟩ ↦ hm i hmi,
    fun hi ↦ ⟨i, le_rfl, fun ℓ hiℓ ↦ filtrationCycleSubmodule_mono F p hiℓ hi⟩⟩
/-- Death index of `α ∈ Z_p(F_n)` under trivial terminal homology. -/
noncomputable def cycleDeathIndex (F : SFil V n) {p : ℕ} (htriv : TrivLast F p)
    (α : Zlast F p) : Fin (n + 1) :=
  @Fin.find (n + 1) (fun j ↦ ∀ ℓ, j ≤ ℓ → α ∈ BdySub F p ℓ) (Classical.decPred _) ⟨Fin.last n,
    fun ℓ hℓ ↦ by simp [le_antisymm (Fin.le_last ℓ) hℓ, filtrationBoundarySubmodule_last F htriv]⟩
/-- `cycleDeathIndex F htriv α ≤ j` iff `α` lies in `filtrationBoundarySubmodule F p j`. -/
@[simp, grind =] theorem cycleDeathIndex_le_iff (F : SFil V n) {p : ℕ} (htriv : TrivLast F p)
    (α : Zlast F p) (j : Fin (n + 1)) : cycleDeathIndex F htriv α ≤ j ↔ α ∈ BdySub F p j := by
  unfold cycleDeathIndex; rw [@Fin.find_le_iff _ _ (Classical.decPred _)]
  exact ⟨fun ⟨m, hmj, hm⟩ ↦ hm j hmj,
    fun hj ↦ ⟨j, le_rfl, fun ℓ hjℓ ↦ filtrationBoundarySubmodule_mono F p hjℓ hj⟩⟩
/-- Every terminal cycle is born no later than it dies: `birth(α) ≤ death(α)`. -/
theorem cycleBirthIndex_le_cycleDeathIndex (F : SFil V n) {p : ℕ} (htriv : TrivLast F p)
    (α : Zlast F p) : cycleBirthIndex F α ≤ cycleDeathIndex F htriv α :=
  (cycleBirthIndex_le_iff F α _).mpr (filtrationBoundarySubmodule_le_filtrationCycleSubmodule F p _
    ((cycleDeathIndex_le_iff F htriv α _).mp le_rfl))
/-- Persistence bar `(birth(α), death(α))` of a terminal cycle `α ∈ Z_p(F_n)`. -/
noncomputable def cycleBar (F : SFil V n) {p : ℕ} (htriv : TrivLast F p) (α : Zlast F p) :
    Fin (n + 1) × Fin (n + 1) := (cycleBirthIndex F α, cycleDeathIndex F htriv α)
/-- Predicate stating that `α` is already born at index `ℓ` (`birth(α) ≤ ℓ`). -/
def IsAlreadyBornAt (F : SFil V n) {p : ℕ} (α : Zlast F p) (ℓ : Fin (n + 1)) : Prop :=
  cycleBirthIndex F α ≤ ℓ
/-- Predicate stating that `α` is alive at index `ℓ` (`birth(α) ≤ ℓ < death(α)`). -/
def IsAliveAt (F : SFil V n) {p : ℕ} (htriv : TrivLast F p) (α : Zlast F p)
    (ℓ : Fin (n + 1)) : Prop := cycleBirthIndex F α ≤ ℓ ∧ ℓ < cycleDeathIndex F htriv α
/-- Predicate stating that `α` has died by index `ℓ` (`death(α) ≤ ℓ`). -/
def HasDiedAt (F : SFil V n) {p : ℕ} (htriv : TrivLast F p) (α : Zlast F p)
    (ℓ : Fin (n + 1)) : Prop := cycleDeathIndex F htriv α ≤ ℓ
/-- Literal complement `¬ IsAliveAt F htriv α ℓ` of aliveness at index `ℓ`. -/
def IsLiteralDeadAt (F : SFil V n) {p : ℕ} (htriv : TrivLast F p) (α : Zlast F p)
    (ℓ : Fin (n + 1)) : Prop := ¬ IsAliveAt F htriv α ℓ
/-- `HasDiedAt` holds iff the cycle is already born and no longer alive. -/
theorem hasDiedAt_iff_born_and_not_alive (F : SFil V n) {p : ℕ} (htriv : TrivLast F p)
    (α : Zlast F p) (ℓ : Fin (n + 1)) :
    HasDiedAt F htriv α ℓ ↔ IsAlreadyBornAt F α ℓ ∧ ¬ IsAliveAt F htriv α ℓ := by
  unfold HasDiedAt IsAlreadyBornAt IsAliveAt; have h := cycleBirthIndex_le_cycleDeathIndex F htriv α
  exact ⟨fun hd ↦ ⟨h.trans hd, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hd hlt⟩,
    fun ⟨hb, hna⟩ ↦ not_lt.mp fun hlt ↦ hna ⟨hb, hlt⟩⟩
local notation "birth_le" => cycleBirthIndex_le_iff
local notation "death_le" => cycleDeathIndex_le_iff
/-- A barcode basis of `F` in degree `p` spanning stagewise boundaries and cycles. -/
structure BarcodeBasis (F : SFil V n) (p : ℕ) (htriv : TrivLast F p) (ι : Type*) where
  /-- Underlying `ZMod 2`-basis of `Z_p(F_n)`. -/
  basis : Basis2 ι (ZMod 2) (Zlast F p)
  /-- Stagewise boundary-span condition on basis elements with `HasDiedAt`. -/
  span_hasDiedAt :
    ∀ i : Fin (n + 1), SpanP basis (fun k ↦ HasDiedAt F htriv (basis k) i) = BdySub F p i
  /-- Stagewise cycle-span condition on basis elements with `IsAlreadyBornAt`. -/
  span_isAlreadyBornAt :
    ∀ i : Fin (n + 1), SpanP basis (fun k ↦ IsAlreadyBornAt F (basis k) i) = CycSub F p i
/-- Submodule basis formed by restricting a `Module.Basis` to a subset spanning `M`. -/
noncomputable def subBasisOfSpan {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {ι : Type*}
    (b : Basis2 ι (ZMod 2) W) {P : ι → Prop} {M : Submodule (ZMod 2) W}
    (hSpan : SpanP b P = M) : Basis2 {k : ι // P k} (ZMod 2) M :=
  let v : {k : ι // P k} → M := fun k ↦ ⟨b k.1, hSpan.le (Submodule.subset_span ⟨k, trivial, rfl⟩)⟩
  Module.Basis.mk (v := v) (LinearIndependent.of_comp M.subtype
      (b.linearIndependent.comp (Subtype.val : {k : ι // P k} → ι) Subtype.val_injective))
    (fun x _ ↦ Submodule.span_induction (p := fun y hy ↦ (⟨y, hSpan.le hy⟩ : M) ∈ _)
      (fun _ ⟨k, _, hk⟩ ↦ Submodule.subset_span (s := Set.range v) ⟨k, Subtype.ext hk⟩)
      (zero_mem _) (fun _ _ _ _ hu hv ↦ add_mem hu hv)
      (fun a _ _ hu ↦ Submodule.smul_mem _ a hu) (hSpan.symm.le x.2))
@[simp] lemma coe_subBasisOfSpan {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {ι : Type*}
    (b : Basis2 ι (ZMod 2) W) {P : ι → Prop} {M : Submodule (ZMod 2) W}
    (hSpan : SpanP b P = M) (k : {k : ι // P k}) : (subBasisOfSpan b hSpan k : W) = b k.1 := by
  rw [subBasisOfSpan, Module.Basis.mk_apply]
/-- Linear equivalence between `B_p(F_i)` and `filtrationBoundarySubmodule F p i`. -/
noncomputable def filtrationBoundaryLinearEquiv (F : SFil V n) (p : ℕ) (i : Fin (n + 1)) :
    zmodTwoBoundarySubmodule (F i) p ≃ₗ[ZMod 2] BdySub F p i :=
  let hi := F.monotone (Fin.le_last i)
  LinearEquiv.ofBijective (((zmodTwoCycleMap hi p).comp (Submodule.inclusion
    (bdy_le_cyc (F i) p))).codRestrict (BdySub F p i) fun x ↦ ⟨x.1, x.2, rfl⟩)
    ⟨fun _ _ hxy ↦ Subtype.ext (zmodTwoChainMap_injective hi p
      (congrArg (fun z : BdySub F p i ↦ z.1.1) hxy)),
     fun ⟨_, c, hc, hcy⟩ ↦ ⟨⟨c, hc⟩, Subtype.ext (Subtype.ext hcy)⟩⟩
namespace BarcodeBasis
variable {F : SFil V n} {p : ℕ} {htriv : TrivLast F p} {ι : Type*}
/-- Induced basis of `B_p(F_i)` indexed by `{k : ι // HasDiedAt F htriv (B.basis k) i}`. -/
noncomputable def deadBoundaryBasis (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1)) :
    Basis2 {k : ι // HasDiedAt F htriv (B.basis k) i} (ZMod 2) (zmodTwoBoundarySubmodule (F i) p) :=
  (subBasisOfSpan B.basis (B.span_hasDiedAt i)).map (filtrationBoundaryLinearEquiv F p i).symm
/-- Chain-level inclusion of `B.deadBoundaryBasis i k` equals `B.basis k.1`. -/
@[simp] theorem zmodTwoChainMap_deadBoundaryBasis (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1))
    (k : {k : ι // HasDiedAt F htriv (B.basis k) i}) :
    zmodTwoChainMap (F.monotone (Fin.le_last i)) p (B.deadBoundaryBasis i k) = (B.basis k.1).1 := by
  rw [deadBoundaryBasis, Module.Basis.map_apply]
  exact (congrArg (fun z : BdySub F p i ↦ z.1.1) ((filtrationBoundaryLinearEquiv F p
    i).apply_symm_apply (subBasisOfSpan B.basis (B.span_hasDiedAt i) k))).trans
    (congrArg Subtype.val (coe_subBasisOfSpan B.basis (B.span_hasDiedAt i) k))
/-- Induced basis of `Z_p(F_i)` indexed by `{k : ι // IsAlreadyBornAt F (B.basis k) i}`. -/
noncomputable def bornCycleBasis (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1)) :
    Basis2 {k : ι // IsAlreadyBornAt F (B.basis k) i} (ZMod 2) (ZSub (F i) p) :=
  let hi := F.monotone (Fin.le_last i); (subBasisOfSpan B.basis (B.span_isAlreadyBornAt i)).map
    (LinearEquiv.ofInjective (zmodTwoCycleMap hi p) (zmodTwoCycleMap_injective hi p)).symm
/-- Cycle-level inclusion of `B.bornCycleBasis i k` equals `B.basis k.1`. -/
@[simp] theorem zmodTwoCycleMap_bornCycleBasis (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1))
    (k : {k : ι // IsAlreadyBornAt F (B.basis k) i}) :
    zmodTwoCycleMap (F.monotone (Fin.le_last i)) p (B.bornCycleBasis i k) = B.basis k.1 := by
  let hi := F.monotone (Fin.le_last i); let sb := subBasisOfSpan B.basis (B.span_isAlreadyBornAt i)
  exact (congrArg (zmodTwoCycleMap hi p) (Module.Basis.map_apply sb _ k)).trans
    ((congrArg Subtype.val ((LinearEquiv.ofInjective (zmodTwoCycleMap hi p)
      (zmodTwoCycleMap_injective hi p)).apply_symm_apply (sb k))).trans
      (coe_subBasisOfSpan B.basis (B.span_isAlreadyBornAt i) k))
/-- At every stage `i`, `B.bornCycleBasis i` is boundary-consistent for `HasDiedAt`. -/
theorem isConsistentCycleBasis (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1)) :
    IsConsistentCycleBasis (F i) p (B.bornCycleBasis i)
      {k | HasDiedAt F htriv (B.basis k.1) i} := by
  let hi := F.monotone (Fin.le_last i); rw [isConsistentCycleBasis_def,
    ← (Submodule.map_injective_of_injective (zmodTwoCycleMap_injective hi p)).eq_iff,
    Submodule.map_span]
  have hLHS : (zmodTwoCycleMap hi p) '' ((fun s : {k : {k : ι // IsAlreadyBornAt F (B.basis k) i} //
          k ∈ {k | HasDiedAt F htriv (B.basis k.1) i}} ↦ B.bornCycleBasis i s) '' Set.univ) =
      (fun k : {k : ι // HasDiedAt F htriv (B.basis k) i} ↦ B.basis k.1) '' Set.univ := by
    ext x; simp only [Set.image_univ, ← Set.range_comp, Set.mem_range, Function.comp_apply,
      Subtype.exists]; exact ⟨fun ⟨k, hb, hd, hx⟩ ↦
        ⟨k, hd, (B.zmodTwoCycleMap_bornCycleBasis i ⟨k, hb⟩).symm.trans hx⟩,
      fun ⟨k, hk, hx⟩ ↦ ⟨k, (cycleBirthIndex_le_cycleDeathIndex F htriv _).trans hk, hk,
        (B.zmodTwoCycleMap_bornCycleBasis i _).trans hx⟩⟩
  rw [hLHS]; change SpanP B.basis _ = _; rw [B.span_hasDiedAt i, filtrationBoundarySubmodule]; ext α
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨c, hc, hEq⟩ ↦ ⟨⟨c, bdy_le_cyc (F i) p hc⟩, hc, Subtype.ext hEq⟩,
    fun ⟨β, hβ, hEq⟩ ↦ ⟨β.1, hβ, congrArg Subtype.val hEq⟩⟩
/-- Induced basis of `ZModTwoHomology (F i) p` indexed by alive basis elements at stage `i`. -/
noncomputable def aliveHomologyBasis (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1)) :
    Basis2 {k : ι // IsAliveAt F htriv (B.basis k) i} (ZMod 2) (ZModTwoHomology (F i) p) :=
  (consistentHomologyBasis (B.isConsistentCycleBasis i)).reindex
    { toFun := fun s ↦ ⟨s.1.1, ⟨s.1.2, by_contra fun hnot ↦ s.2
        ((hasDiedAt_iff_born_and_not_alive F htriv _ i).mpr ⟨s.1.2, fun ha ↦ hnot ha.2⟩)⟩⟩
      invFun := fun k ↦ ⟨⟨k.1, k.2.1⟩,
        fun hd ↦ ((hasDiedAt_iff_born_and_not_alive F htriv _ i).mp hd).2 k.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
/-- Evaluation of `B.aliveHomologyBasis i k` as the stage-`i` homology class. -/
@[simp] theorem aliveHomologyBasis_apply (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1))
    (k : {k : ι // IsAliveAt F htriv (B.basis k) i}) :
    B.aliveHomologyBasis i k = zmodTwoHomologyClass (F i) (B.bornCycleBasis i ⟨k.1, k.2.1⟩) := by
  simp [aliveHomologyBasis]
/-- Simultaneous diagonalization of persistent homology maps across `i ≤ j`. -/
theorem zmodTwoHomologyMap_aliveHomologyBasis (B : BarcodeBasis F p htriv ι) {i j : Fin (n + 1)}
    (hij : i ≤ j) (k : {k : ι // IsAliveAt F htriv (B.basis k) i}) :
    (∀ hkj : IsAliveAt F htriv (B.basis k.1) j,
      zmodTwoHomologyMap (F.monotone hij) p (B.aliveHomologyBasis i k) =
        B.aliveHomologyBasis j ⟨k.1, hkj⟩) ∧ (HasDiedAt F htriv (B.basis k.1) j →
      zmodTwoHomologyMap (F.monotone hij) p (B.aliveHomologyBasis i k) = 0) := by
  have hbj : IsAlreadyBornAt F (B.basis k.1) j := k.2.1.trans hij
  have hcyc : zmodTwoCycleMap (F.monotone hij) p (B.bornCycleBasis i ⟨k.1, k.2.1⟩) =
      B.bornCycleBasis j ⟨k.1, hbj⟩ := by
    apply zmodTwoCycleMap_injective (F.monotone (Fin.le_last j)) p
    have hc := LinearMap.congr_fun (zmodTwoCycleMap_comp (F.monotone hij)
      (F.monotone (Fin.le_last j)) p) (B.bornCycleBasis i ⟨k.1, k.2.1⟩)
    rw [LinearMap.comp_apply] at hc
    rw [hc, B.zmodTwoCycleMap_bornCycleBasis i, B.zmodTwoCycleMap_bornCycleBasis j]
  refine ⟨fun hkj ↦ by rw [aliveHomologyBasis_apply, zmodTwoHomologyMap_class, hcyc,
    aliveHomologyBasis_apply], fun hdied ↦ ?_⟩
  rw [aliveHomologyBasis_apply, zmodTwoHomologyMap_class, hcyc, zmodTwoHomologyClass_eq_zero_iff]
  rcases (death_le F htriv (B.basis k.1) j).mp hdied with ⟨c, hc, hEq⟩
  have hEq' : (B.bornCycleBasis j ⟨k.1, hbj⟩ : (F j).ZModTwoChain p) = c :=
    zmodTwoChainMap_injective (F.monotone (Fin.le_last j)) p
      ((congrArg Subtype.val (B.zmodTwoCycleMap_bornCycleBasis j ⟨k.1, hbj⟩)).trans hEq.symm)
  exact hEq'.symm ▸ hc
end BarcodeBasis
/-- Stagewise cycle-boundary intersection `Z_p(F_a) ⊓ B_p(F_b)` inside `Z_p(F_n)`. -/
noncomputable def gridSubmodule (F : SFil V n) (p : ℕ) (a b : Fin (n + 1)) :
    Submodule (ZMod 2) (Zlast F p) := CycSub F p a ⊓ BdySub F p b
/-- Predecessor cycle submodule `Z_p(F_{a - 1})` (with `⊥` at `a = 0`). -/
noncomputable def predCycleSubmodule (F : SFil V n) (p : ℕ) (a : Fin (n + 1)) :
    Submodule (ZMod 2) (Zlast F p) := if h : 0 < a.val then CycSub F p ⟨a.val - 1, by omega⟩ else ⊥
/-- Predecessor boundary submodule `B_p(F_{b - 1})` (with `⊥` at `b = 0`). -/
noncomputable def predBoundarySubmodule (F : SFil V n) (p : ℕ) (b : Fin (n + 1)) :
    Submodule (ZMod 2) (Zlast F p) := if h : 0 < b.val then BdySub F p ⟨b.val - 1, by omega⟩ else ⊥
/-- Submodule `(Z_p(F_{a - 1}) ⊓ B_p(F_b)) ⊔ (Z_p(F_a) ⊓ B_p(F_{b - 1}))` in `Z_p(F_n)`. -/
noncomputable def gridPrevSubmodule (F : SFil V n) (p : ℕ) (a b : Fin (n + 1)) :
    Submodule (ZMod 2) (Zlast F p) :=
  (predCycleSubmodule F p a ⊓ BdySub F p b) ⊔ (CycSub F p a ⊓ predBoundarySubmodule F p b)
local notation "Grid" => gridSubmodule
private lemma predCyc_le (F : SFil V n) (p : ℕ) (a : Fin (n + 1)) :
    predCycleSubmodule F p a ≤ CycSub F p a := by
  unfold predCycleSubmodule; split_ifs with h <;>
    [exact filtrationCycleSubmodule_mono F p (Fin.mk_le_of_le_val (by omega)); exact bot_le]
private lemma predBdy_le (F : SFil V n) (p : ℕ) (b : Fin (n + 1)) :
    predBoundarySubmodule F p b ≤ BdySub F p b := by
  unfold predBoundarySubmodule; split_ifs with h <;>
    [exact filtrationBoundarySubmodule_mono F p (Fin.mk_le_of_le_val (by omega)); exact bot_le]
private lemma le_predCyc_of_lt (F : SFil V n) (p : ℕ) {i a : Fin (n + 1)} (hia : i < a) :
    CycSub F p i ≤ predCycleSubmodule F p a := by
  have ha : 0 < a.val := Nat.zero_lt_of_lt hia; unfold predCycleSubmodule; simp only [ha, dite_true]
  exact filtrationCycleSubmodule_mono F p (by change i.val ≤ a.val - 1; omega)
private lemma le_predBdy_of_lt (F : SFil V n) (p : ℕ) {j b : Fin (n + 1)} (hjb : j < b) :
    BdySub F p j ≤ predBoundarySubmodule F p b := by
  have hb : 0 < b.val := Nat.zero_lt_of_lt hjb; unfold predBoundarySubmodule
  simp only [hb, dite_true]; exact filtrationBoundarySubmodule_mono F p
    (by change j.val ≤ b.val - 1; omega)
private lemma gridPrev_le (F : SFil V n) (p : ℕ) (a b : Fin (n + 1)) :
    gridPrevSubmodule F p a b ≤ Grid F p a b :=
  sup_le (inf_le_inf_right _ (predCyc_le F p a)) (inf_le_inf_left _ (predBdy_le F p b))
/-- Every finite simplicial filtration with trivial terminal homology admits a `BarcodeBasis`. -/
theorem exists_barcodeBasis (F : SFil V n) (p : ℕ) (htriv : TrivLast F p) :
    ∃ (ι : Type u), Nonempty (BarcodeBasis F p htriv ι) := by
  classical
  let W := Zlast F p; let hCompl := fun q : Fin (n + 1) × Fin (n + 1) ↦
    exists_compl_in_submodule (gridPrev_le F p q.1 q.2)
  let C : Fin (n + 1) × Fin (n + 1) → Submodule (ZMod 2) W := fun q ↦ (hCompl q).choose
  have hC_le : ∀ q, C q ≤ Grid F p q.1 q.2 := fun q ↦ (hCompl q).choose_spec.1
  have hC_sup : ∀ q, gridPrevSubmodule F p q.1 q.2 ⊔ C q = Grid F p q.1 q.2 :=
    fun q ↦ (hCompl q).choose_spec.2.1
  have hC_disj : ∀ q, Disjoint (gridPrevSubmodule F p q.1 q.2) (C q) :=
    fun q ↦ (hCompl q).choose_spec.2.2
  have hGrid_eq : ∀ a b : Fin (n + 1), Grid F p a b =
      ⨆ x : {q : Fin (n + 1) × Fin (n + 1) // q.1 ≤ a ∧ q.2 ≤ b}, C x.1 := by
    have hBound : ∀ (m : ℕ) (a b : Fin (n + 1)), a.val + b.val = m → Grid F p a b ≤
        ⨆ x : {q : Fin (n + 1) × Fin (n + 1) // q.1 ≤ a ∧ q.2 ≤ b}, C x.1 := by
      intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro a b hm; rw [← hC_sup (a, b)]; dsimp only [gridPrevSubmodule]
      refine sup_le (sup_le ?_ ?_) (le_iSup
        (fun x : {q : Fin (n + 1) × Fin (n + 1) // q.1 ≤ a ∧ q.2 ≤ b} ↦ C x.1)
        ⟨(a, b), le_rfl, le_rfl⟩)
      · unfold predCycleSubmodule; split_ifs with ha
        · exact (ih (a.val - 1 + b.val) (by omega) ⟨a.val - 1, by omega⟩ b rfl).trans
            (iSup_le fun ⟨q, hq1, hq2⟩ ↦ le_iSup
              (fun x : {q : Fin (n + 1) × Fin (n + 1) // q.1 ≤ a ∧ q.2 ≤ b} ↦ C x.1)
              ⟨q, hq1.trans (Fin.mk_le_of_le_val (by omega)), hq2⟩)
        · rw [bot_inf_eq]; exact bot_le
      · unfold predBoundarySubmodule; split_ifs with hb
        · exact (ih (a.val + (b.val - 1)) (by omega) a ⟨b.val - 1, by omega⟩ rfl).trans
            (iSup_le fun ⟨q, hq1, hq2⟩ ↦ le_iSup
              (fun x : {q : Fin (n + 1) × Fin (n + 1) // q.1 ≤ a ∧ q.2 ≤ b} ↦ C x.1)
              ⟨q, hq1, hq2.trans (Fin.mk_le_of_le_val (by omega))⟩)
        · rw [inf_bot_eq]; exact bot_le
    exact fun a b ↦ le_antisymm (hBound (a.val + b.val) a b rfl) (iSup_le fun ⟨q, hq1, hq2⟩ ↦
      (hC_le q).trans (inf_le_inf (filtrationCycleSubmodule_mono F p hq1)
        (filtrationBoundarySubmodule_mono F p hq2)))
  have hSpan : ⨆ q, C q = ⊤ := by
    rw [eq_top_iff, ← filtrationCycleSubmodule_last F p, show CycSub F p (Fin.last n) =
      Grid F p (Fin.last n) (Fin.last n) by
        simp [gridSubmodule, filtrationBoundarySubmodule_last F htriv], hGrid_eq]
    exact iSup_le fun ⟨q, _⟩ ↦ le_iSup C q
  have hInd : ∀ c : Fin (n + 1) × Fin (n + 1) → W,
      (∀ q, c q ∈ C q) → ∑ q, c q = 0 → ∀ q, c q = 0 := fun c hc hsum ↦ by
    by_contra hnot; obtain ⟨q₀, hq₀⟩ : ∃ q, c q ≠ 0 := by simpa only [not_forall] using hnot
    let S := Finset.univ.filter (fun q : Fin (n + 1) × Fin (n + 1) ↦ c q ≠ 0)
    have hS : S.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀⟩⟩
    let aStar := (S.image Prod.fst).max' (hS.image Prod.fst)
    obtain ⟨q₁, hq₁S, hq₁a⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image Prod.fst) _)
    let Sa := S.filter (fun q ↦ q.1 = aStar)
    have hSa : Sa.Nonempty := ⟨q₁, Finset.mem_filter.mpr ⟨hq₁S, hq₁a⟩⟩
    obtain ⟨qStar, hqStarSa, hqStarb⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (Sa.image Prod.snd) (hSa.image Prod.snd))
    rcases Finset.mem_filter.mp hqStarSa with ⟨hqStarS, hqStara⟩
    have hrest_mem : ∑ q ∈ Finset.univ.erase qStar, c q ∈
        (CycSub F p qStar.1 ⊓ predBoundarySubmodule F p qStar.2) ⊔
          predCycleSubmodule F p qStar.1 := by
      refine Submodule.sum_mem _ fun q hq ↦ ?_; rcases Finset.mem_erase.mp hq with ⟨hq_ne, -⟩
      by_cases hcq : c q = 0; · rw [hcq]; exact zero_mem _
      · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq⟩
        have hle1 : q.1 ≤ qStar.1 := (Finset.le_max' (S.image Prod.fst) q.1
          (Finset.mem_image_of_mem _ hqS)).trans_eq hqStara.symm; by_cases heq1 : q.1 = qStar.1
        · have hqSa : q ∈ Sa := Finset.mem_filter.mpr ⟨hqS, heq1.trans hqStara⟩
          have hle2 : q.2 ≤ qStar.2 := (Finset.le_max' (Sa.image Prod.snd) q.2
            (Finset.mem_image_of_mem _ hqSa)).trans_eq hqStarb.symm
          exact Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨heq1 ▸ (hC_le q).trans inf_le_left
            (hc q), le_predBdy_of_lt F p (lt_of_le_of_ne hle2 fun heq2 ↦
              hq_ne (Prod.ext heq1 heq2)) ((hC_le q).trans inf_le_right (hc q))⟩)
        · exact Submodule.mem_sup_right (le_predCyc_of_lt F p (lt_of_le_of_ne hle1 heq1)
            ((hC_le q).trans inf_le_left (hc q)))
    have hEqStar : c qStar = -∑ q ∈ Finset.univ.erase qStar, c q := eq_neg_iff_add_eq_zero.mpr
      ((Finset.add_sum_erase Finset.univ c (Finset.mem_univ qStar)).trans hsum)
    have hmod : ((CycSub F p qStar.1 ⊓ predBoundarySubmodule F p qStar.2) ⊔
        predCycleSubmodule F p qStar.1) ⊓ Grid F p qStar.1 qStar.2 =
        gridPrevSubmodule F p qStar.1 qStar.2 := by
      dsimp only [gridSubmodule]; rw [sup_inf_assoc_of_le _
        (inf_le_inf_left _ (predBdy_le F p qStar.2)),
        ← inf_assoc, inf_of_le_left (predCyc_le F p qStar.1), sup_comm]; rfl
    exact (Finset.mem_filter.mp hqStarS).2 (Submodule.disjoint_def.mp (hC_disj qStar) _
      (hmod ▸ Submodule.mem_inf.mpr ⟨hEqStar ▸ neg_mem hrest_mem, hC_le qStar (hc qStar)⟩)
      (hc qStar))
  let v := fun q : Fin (n + 1) × Fin (n + 1) ↦ Module.Basis.ofVectorSpace (ZMod 2) (C q)
  let b := sigmaBasisOfSubmodules C hInd hSpan v
  have hbar : ∀ x : Σ q, Module.Basis.ofVectorSpaceIndex (ZMod 2) (C q),
      cycleBar F htriv (b x) = x.1 := fun ⟨⟨a, d⟩, idx⟩ ↦ by
    have hmemC : b ⟨(a, d), idx⟩ ∈ C (a, d) := by
      rw [sigmaBasisOfSubmodules_apply]; exact (v (a, d) idx).2
    rcases Submodule.mem_inf.mp (hC_le (a, d) hmemC) with ⟨hmemZ, hmemB⟩
    refine Prod.ext (le_antisymm ((birth_le F _ a).mpr hmemZ) ?_)
      (le_antisymm ((death_le F htriv _ d).mpr hmemB) ?_)
    · exact by_contra fun hlt ↦ (b.ne_zero ⟨(a, d), idx⟩) (Submodule.disjoint_def.mp
        (hC_disj (a, d)) _ (Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨le_predCyc_of_lt F p
          (not_le.mp hlt) ((birth_le F _ _).mp le_rfl), hmemB⟩)) hmemC)
    · exact by_contra fun hlt ↦ (b.ne_zero ⟨(a, d), idx⟩) (Submodule.disjoint_def.mp
        (hC_disj (a, d)) _ (Submodule.mem_sup_right (Submodule.mem_inf.mpr ⟨hmemZ, le_predBdy_of_lt
          F p (not_le.mp hlt) ((death_le F htriv _ _).mp le_rfl)⟩)) hmemC)
  have hsp : ∀ (P : (Σ q : Fin (n + 1) × Fin (n + 1), _) → Prop) (a d : Fin (n + 1)),
      (∀ x, P x ↔ x.1.1 ≤ a ∧ x.1.2 ≤ d) → SpanP b P = Grid F p a d := fun P a d hiff ↦ by
    have hset : ((fun k : {k // P k} ↦ b (Subtype.val k)) '' Set.univ) =
        ((fun k : {k : Σ q : Fin (n + 1) × Fin (n + 1), _ // k.1.1 ≤ a ∧ k.1.2 ≤ d} ↦
          b k.1) '' Set.univ) := by
      ext w; simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨x, (hiff x).mp hx, hw⟩, fun ⟨x, hx, hw⟩ ↦ ⟨x, (hiff x).mpr hx, hw⟩⟩
    dsimp only [basisSubspan]; rw [hset, span_sigmaBasisOfSubmodules_pred C hInd hSpan v
      fun q ↦ q.1 ≤ a ∧ q.2 ≤ d, ← hGrid_eq a d]
  exact ⟨_, ⟨{ basis := b
               span_hasDiedAt := fun i ↦ (hsp _ (Fin.last n) i fun x ↦ ⟨fun hx ↦ ⟨Fin.le_last _,
                 (congrArg Prod.snd (hbar x)).symm.le.trans hx⟩, fun ⟨_, h2⟩ ↦
                 (congrArg Prod.snd (hbar x)).le.trans h2⟩).trans (by simp [gridSubmodule])
               span_isAlreadyBornAt := fun i ↦ (hsp _ i (Fin.last n) fun x ↦ ⟨fun hx ↦
                 ⟨(congrArg Prod.fst (hbar x)).symm.le.trans hx, Fin.le_last _⟩, fun ⟨h1, _⟩ ↦
                 (congrArg Prod.fst (hbar x)).le.trans h1⟩).trans
                 (by simp [gridSubmodule, filtrationBoundarySubmodule_last F htriv]) }⟩⟩
private lemma nonempty_quotient_basis_of_repr {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {ι : Type*} (b : Basis2 ι (ZMod 2) W) {P G : Submodule (ZMod 2) W} {S : Set ι}
    (hG : ∀ k ∈ S, b k ∈ G) (hker_iff : ∀ x : G, x.1 ∈ P ↔ ∀ k ∈ S, b.repr x.1 k = 0) :
    Nonempty (Basis2 S (ZMod 2) (G ⧸ P.comap G.subtype)) := by
  classical
  let φ : G →ₗ[ZMod 2] (S →₀ ZMod 2) :=
    (Finsupp.lsubtypeDomain S).comp (b.repr.toLinearMap.comp G.subtype)
  have hsurj : Function.Surjective φ := fun f ↦ ⟨⟨∑ k ∈ f.support, f k • b k.1,
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hG k.1 k.2)⟩, by
    ext j; simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply, map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, b.repr_self, smul_eq_mul]
    by_cases hj : j ∈ f.support; · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        simp [show k.1 ≠ j.1 from fun h ↦ hkj (Subtype.ext h)]) (fun h ↦ (h hj).elim)]; simp
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
        simp [show k.1 ≠ j.1 from fun h ↦ hj (Subtype.ext h ▸ hk)]),
        Finsupp.notMem_support_iff.mp hj]⟩
  have hker : P.comap G.subtype = LinearMap.ker φ := Submodule.ext fun x ↦ by
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, φ,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lsubtypeDomain_apply,
      Finsupp.ext_iff, Finsupp.subtypeDomain_apply, Finsupp.zero_apply, Subtype.forall]
    exact hker_iff x
  exact ⟨(Finsupp.basisSingleOne (R := ZMod 2)).map
    ((Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)).symm⟩
private lemma repr_pred_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {ι : Type*}
    (b : Basis2 ι (ZMod 2) W) {F_sub : Fin (n + 1) → Submodule (ZMod 2) W} {idx : ι → Fin (n + 1)}
    (hsp : ∀ i, SpanP b (fun j ↦ idx j ≤ i) = F_sub i) {a : Fin (n + 1)} {u : W}
    (hu : u ∈ if h : 0 < a.val then F_sub ⟨a.val - 1, by omega⟩ else ⊥) {k : ι} (hk : idx k = a) :
    b.repr u k = 0 := by
  split_ifs at hu with ha
  · refine (mem_span_basis_subset_iff b {j | idx j ≤ ⟨a.val - 1, by omega⟩} u).mp
      ((hsp _).symm.le hu) k fun hb ↦ ?_
    have hle : a.val ≤ a.val - 1 := hk.symm.le.trans hb; omega
  · rw [(Submodule.mem_bot (R := ZMod 2)).mp hu, map_zero, Finsupp.zero_apply]
private lemma le_of_repr_ne_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {ι : Type*}
    (b : Basis2 ι (ZMod 2) W) {M : Submodule (ZMod 2) W} {P : ι → Prop}
    (hsp : SpanP b P = M) {x : W} (hx : x ∈ M) {k : ι} (hk : b.repr x k ≠ 0) : P k :=
  by_contra fun hn ↦ hk ((mem_span_basis_subset_iff b {j | P j} x).mp (hsp.symm.le hx) k hn)
lemma nonempty_bar_quotient_basis {F : SFil V n} {p : ℕ} {htriv : TrivLast F p} {ι : Type*}
    (B : BarcodeBasis F p htriv ι) (q : Fin (n + 1) × Fin (n + 1)) :
    Nonempty (Basis2 {k : ι // cycleBar F htriv (B.basis k) = q} (ZMod 2)
      (↥(Grid F p q.1 q.2) ⧸
        (gridPrevSubmodule F p q.1 q.2).comap (Grid F p q.1 q.2).subtype)) := by
  classical
  refine nonempty_quotient_basis_of_repr B.basis
    (S := {k | cycleBar F htriv (B.basis k) = q})
    (fun k hk ↦ Submodule.mem_inf.mpr ⟨(birth_le F _ q.1).mp (congrArg Prod.fst hk).le,
      (death_le F htriv _ q.2).mp (congrArg Prod.snd hk).le⟩) fun xG ↦ ?_
  rcases xG with ⟨x, hxG⟩; dsimp only; rcases Submodule.mem_inf.mp hxG with ⟨hxC, hxB⟩
  refine ⟨fun hxPrev k hk ↦ ?_, fun hzero ↦ ?_⟩
  · rcases Submodule.mem_sup.mp hxPrev with ⟨u, hu, v, hv, rfl⟩
    rw [map_add, Finsupp.add_apply, repr_pred_zero B.basis B.span_isAlreadyBornAt
      (Submodule.mem_inf.mp hu).1 (congrArg Prod.fst hk), repr_pred_zero B.basis B.span_hasDiedAt
      (Submodule.mem_inf.mp hv).2 (congrArg Prod.snd hk), add_zero]
  · have hlc := (B.basis.linearCombination_repr x).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc
    rw [hlc]; refine Submodule.sum_mem _ fun k hk_supp ↦ Submodule.smul_mem _ _ ?_
    have hk_ne : B.basis.repr x k ≠ 0 := Finsupp.mem_support_iff.mp hk_supp
    have hba := le_of_repr_ne_zero B.basis (B.span_isAlreadyBornAt q.1) hxC hk_ne
    have hdd := le_of_repr_ne_zero B.basis (B.span_hasDiedAt q.2) hxB hk_ne
    by_cases heqa : cycleBirthIndex F (B.basis k) = q.1
    · exact Submodule.mem_sup_right (Submodule.mem_inf.mpr ⟨(birth_le F _ q.1).mp hba,
        le_predBdy_of_lt F p (lt_of_le_of_ne hdd fun heqd ↦ hk_ne (hzero k (Prod.ext heqa heqd)))
          ((death_le F htriv _ _).mp le_rfl)⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨le_predCyc_of_lt F p
        (lt_of_le_of_ne hba heqa) ((birth_le F _ _).mp le_rfl), (death_le F htriv _ q.2).mp hdd⟩)
/-- Uniqueness of persistence bars up to bijection across any two barcode bases of `F`. -/
theorem BarcodeBasis.exists_equiv_bar_eq {F : SFil V n} {p : ℕ} {htriv : TrivLast F p}
    {ι₁ ι₂ : Type*} (B₁ : BarcodeBasis F p htriv ι₁) (B₂ : BarcodeBasis F p htriv ι₂) :
    Nonempty {e : ι₁ ≃ ι₂ // ∀ k : ι₁,
      cycleBar F htriv (B₂.basis (e k)) = cycleBar F htriv (B₁.basis k)} := by
  let eqBar (q) := (Classical.choice (nonempty_bar_quotient_basis B₁ q)).indexEquiv
    (Classical.choice (nonempty_bar_quotient_basis B₂ q))
  exact ⟨⟨(Equiv.sigmaFiberEquiv fun k ↦ cycleBar F htriv (B₁.basis k)).symm.trans
    ((Equiv.sigmaCongrRight eqBar).trans (Equiv.sigmaFiberEquiv fun k ↦
      cycleBar F htriv (B₂.basis k))), fun k ↦ (eqBar _ ⟨k, rfl⟩).2⟩⟩
/-- Invariance of the persistence barcode multiset across all finite barcode bases of `F`. -/
theorem BarcodeBasis.multiset_bar_eq {F : SFil V n} {p : ℕ} {htriv : TrivLast F p}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (B₁ : BarcodeBasis F p htriv ι₁)
    (B₂ : BarcodeBasis F p htriv ι₂) : Finset.univ.val.map (fun k ↦ cycleBar F htriv (B₁.basis k)) =
      Finset.univ.val.map (fun k ↦ cycleBar F htriv (B₂.basis k)) := by
  obtain ⟨⟨e, he⟩⟩ := B₁.exists_equiv_bar_eq B₂; rw [← Finset.map_univ_equiv e, Finset.map_val,
    Multiset.map_map]; exact Multiset.map_congr rfl fun k _ ↦ (he k).symm
/-- Terminal two-triangle complex on `Fin 4` generated by `{0, 1, 3}` and `{1, 2, 3}`. -/
def fig3TerminalComplex : PreAbstractSimplicialComplex (Fin 4) :=
  ⟨{σ | σ.Nonempty ∧ (σ ⊆ {0, 1, 3} ∨ σ ⊆ {1, 2, 3})}, fun {_} ⟨hσ, h⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, h.imp (fun s _ x ↦ s (hτσ x)) (fun s _ x ↦ s (hτσ x))⟩⟩⟩
local notation "K₃" => fig3TerminalComplex
/-- Decidability of face membership in `fig3TerminalComplex`. -/
local instance instDecidableMemFig3Terminal : DecidablePred (· ∈ K₃) :=
  fun σ ↦ inferInstanceAs (Decidable (σ.Nonempty ∧ (σ ⊆ {0, 1, 3} ∨ σ ⊆ {1, 2, 3})))
/-- Face weight defining the lower row filtration on `fig3TerminalComplex`. -/
def fig3LowerWeight (σ : Finset (Fin 4)) : Fin 4 :=
  if σ = {1, 2, 3} then 3 else if {1, 3} ⊆ σ then 2 else if σ = {1, 2} ∨ σ = {2, 3} then 1 else 0
/-- Face weight defining the upper row filtration on `fig3TerminalComplex`. -/
def fig3UpperWeight (σ : Finset (Fin 4)) : Fin 4 :=
  if σ = {1, 2, 3} then 3 else if σ = {0, 1, 3} then 2 else if σ = {1, 2} ∨ σ = {2, 3} then 1 else 0
local notation "wL" => fig3LowerWeight
/-- Helper building a `Fin 4` filtration on `fig3TerminalComplex` from a face-monotone weight. -/
def mkFig3Filtration (w : Finset (Fin 4) → Fin 4) (hw : IsFaceMonotone K₃ w) : SFil (Fin 4) 3 where
  toFun i := if i = Fin.last 3 then K₃ else weightSublevel K₃ hw i
  monotone' i j hij := by
    dsimp only; split_ifs with hi hj hj <;> [exact le_rfl;
      exact absurd (le_antisymm (Fin.le_last j) (hi ▸ hij)) hj;
      exact weightSublevel_le_self K₃ hw i; exact weightSublevel_mono K₃ hw hij]
private lemma mem_mkFig3_iff {w : Finset (Fin 4) → Fin 4} (hw : IsFaceMonotone K₃ w) (i : Fin 4)
    (σ : Finset (Fin 4)) : σ ∈ mkFig3Filtration w hw i ↔ σ ∈ K₃ ∧ w σ ≤ i := by
  change σ ∈ (if i = Fin.last 3 then _ else _) ↔ _; split_ifs with hi <;>
    [exact ⟨fun h ↦ ⟨h, hi ▸ Fin.le_last _⟩, fun h ↦ h.1⟩; rfl]
/-- Lower four-stage simplicial filtration on `Fin 4`. -/
def fig3LowerFiltration : SFil (Fin 4) 3 := mkFig3Filtration wL fun σ τ hσ hτ hτσ ↦
  (by decide : ∀ s ∈ K₃, ∀ t : Finset (Fin 4), t.Nonempty → t ⊆ s → wL t ≤ wL s) σ hσ τ hτ hτσ
/-- Upper four-stage simplicial filtration on `Fin 4`. -/
def fig3UpperFiltration : SFil (Fin 4) 3 := mkFig3Filtration fig3UpperWeight fun σ τ hσ hτ hτσ ↦
  (by decide : ∀ s ∈ K₃, ∀ t : Finset (Fin 4), t.Nonempty → t ⊆ s →
    fig3UpperWeight t ≤ fig3UpperWeight s) σ hσ τ hτ hτσ
local notation "L₃" => fig3LowerFiltration
local notation "U₃" => fig3UpperFiltration
/-- Stagewise subcomplex inclusion from `fig3LowerFiltration` into `fig3UpperFiltration`. -/
theorem fig3Lower_le_fig3Upper (i : Fin 4) : L₃ i ≤ U₃ i := fun σ hσ ↦
  (mem_mkFig3_iff _ i σ).mpr ⟨((mem_mkFig3_iff _ i σ).mp hσ).1,
    ((by decide : ∀ s, fig3UpperWeight s ≤ wL s) σ).trans ((mem_mkFig3_iff _ i σ).mp hσ).2⟩
/-- Triangle `{0, 1, 3}` (`abd`) in `fig3TerminalComplex`. -/
def fig3TriABD : Simplex K₃ 2 := ⟨{0, 1, 3}, by decide⟩
/-- Triangle `{1, 2, 3}` (`bcd`) in `fig3TerminalComplex`. -/
def fig3TriBCD : Simplex K₃ 2 := ⟨{1, 2, 3}, by decide⟩
/-- Edge `{0, 1}` (`ab`) in `fig3TerminalComplex`. -/
def fig3EdgeAB : Simplex K₃ 1 := ⟨{0, 1}, by decide⟩
/-- Edge `{1, 2}` (`bc`) in `fig3TerminalComplex`. -/
def fig3EdgeBC : Simplex K₃ 1 := ⟨{1, 2}, by decide⟩
/-- Edge `{1, 3}` (`bd`) in `fig3TerminalComplex`. -/
def fig3EdgeBD : Simplex K₃ 1 := ⟨{1, 3}, by decide⟩
local notation "eAB" => fig3EdgeAB
local notation "eBC" => fig3EdgeBC
/-- The `1`-cycle `abd` in `fig3TerminalComplex`. -/
noncomputable def fig3CycleABD : ZSub K₃ 1 :=
  ⟨zmodTwoBoundaryCell K₃ fig3TriABD, bdy_le_cyc _ 1 ⟨Finsupp.single fig3TriABD 1, by simp⟩⟩
/-- The `1`-cycle `bcd` in `fig3TerminalComplex`. -/
noncomputable def fig3CycleBCD : ZSub K₃ 1 :=
  ⟨zmodTwoBoundaryCell K₃ fig3TriBCD, bdy_le_cyc _ 1 ⟨Finsupp.single fig3TriBCD 1, by simp⟩⟩
/-- The `1`-cycle `abcd` (`abd + bcd`) in `fig3TerminalComplex`. -/
noncomputable def fig3CycleABCD : ZSub K₃ 1 := fig3CycleABD + fig3CycleBCD
local notation "cABD" => fig3CycleABD
private lemma bdyCell_eq {q : ℕ} (τ : Simplex K₃ (q + 1)) (σ : Simplex K₃ q) :
    zmodTwoBoundaryCell K₃ τ σ = if σ.1 ⊆ τ.1 then 1 else 0 := by
  split_ifs with h <;>
    [exact zmodTwoBoundaryCell_apply_of_subset h; exact zmodTwoBoundaryCell_apply_of_not_subset h]
private lemma cyc_add (u v : ZSub K₃ 1) (e : Simplex K₃ 1) : (u + v).1 e = u.1 e + v.1 e := rfl
private lemma cyc_smul (a : ZMod 2) (u : ZSub K₃ 1) (e : Simplex K₃ 1) :
    (a • u).1 e = a * u.1 e := rfl
private lemma abd_ev : (cABD).1 eAB = 1 ∧ (cABD).1 eBC = 0 ∧ (cABD).1 fig3EdgeBD = 1 := by
  change zmodTwoBoundaryCell K₃ fig3TriABD _ = 1 ∧ zmodTwoBoundaryCell K₃ fig3TriABD _ = 0 ∧
    zmodTwoBoundaryCell K₃ fig3TriABD _ = 1; rw [bdyCell_eq, bdyCell_eq, bdyCell_eq]; decide
private lemma bcd_ev :
    fig3CycleBCD.1 eAB = 0 ∧ fig3CycleBCD.1 eBC = 1 ∧ fig3CycleBCD.1 fig3EdgeBD = 1 := by
  change zmodTwoBoundaryCell K₃ fig3TriBCD _ = 0 ∧ zmodTwoBoundaryCell K₃ fig3TriBCD _ = 1 ∧
    zmodTwoBoundaryCell K₃ fig3TriBCD _ = 1; rw [bdyCell_eq, bdyCell_eq, bdyCell_eq]; decide
private lemma abcd_ev :
    fig3CycleABCD.1 eAB = 1 ∧ fig3CycleABCD.1 eBC = 1 ∧ fig3CycleABCD.1 fig3EdgeBD = 0 :=
  ⟨by rw [fig3CycleABCD, cyc_add, abd_ev.1, bcd_ev.1]; rfl,
   by rw [fig3CycleABCD, cyc_add, abd_ev.2.1, bcd_ev.2.1]; rfl,
   by rw [fig3CycleABCD, cyc_add, abd_ev.2.2, bcd_ev.2.2]; decide⟩
private lemma fig3Cycle_ext {α β : ZSub K₃ 1} (hab : α.1 eAB = β.1 eAB)
    (hbc : α.1 eBC = β.1 eBC) : α = β := by
  have hfin : ∀ g : Simplex K₃ 1 → ZMod 2, g eAB = 0 → g eBC = 0 → (∀ v : Fin 4,
      ({v} : Finset (Fin 4)) ∈ K₃ → ∑ e : Simplex K₃ 1, g e * (if v ∈ e.1 then 1 else 0) = 0) →
      ∀ e, g e = 0 := by decide
  let r := α + β; have hdr := mem_zmodTwoCycleSubmodule_succ.mp r.2
  have h0eq : ∀ x y : ZMod 2, x = y → x + y = 0 := by decide
  have hr0 : ∀ e, r.1 e = 0 := hfin r.1 (h0eq _ _ hab) (h0eq _ _ hbc) fun v hv ↦ by
    let sv : Simplex K₃ 0 := ⟨{v}, hv, Finset.card_singleton v⟩
    have h0 : (zmodTwoBoundary K₃ 0 r.1) sv = 0 := by rw [hdr]; rfl
    rw [zmodTwoBoundary_def, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.finsetSum_apply] at h0
    exact (Finset.sum_congr rfl fun e _ ↦ by simp only [Finsupp.smul_apply, smul_eq_mul,
      bdyCell_eq, sv, Finset.singleton_subset_iff]).trans h0
  exact Subtype.ext (Finsupp.ext fun σ ↦
    (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ (hr0 σ))
private lemma fig3Cycle_decomp (α : ZSub K₃ 1) :
    α = α.1 eAB • cABD + α.1 eBC • fig3CycleBCD :=
  fig3Cycle_ext (by rw [cyc_add, cyc_smul, cyc_smul, abd_ev.1, bcd_ev.1]; simp)
    (by rw [cyc_add, cyc_smul, cyc_smul, abd_ev.2.1, bcd_ev.2.1]; simp)
/-- Triviality of degree-`1` homology on `fig3TerminalComplex`. -/
theorem subsingleton_zmodTwoHomology_fig3Terminal : Subsingleton (ZModTwoHomology K₃ 1) := by
  rw [subsingleton_zmodTwoHomology_iff]; refine le_antisymm (bdy_le_cyc _ 1) fun c hc ↦ ?_
  have hdec := congrArg Subtype.val (fig3Cycle_decomp ⟨c, hc⟩); change c = _ at hdec; rw [hdec]
  exact add_mem (Submodule.smul_mem _ _ ⟨Finsupp.single fig3TriABD 1, by simp [fig3CycleABD]⟩)
    (Submodule.smul_mem _ _ ⟨Finsupp.single fig3TriBCD 1, by simp [fig3CycleBCD]⟩)
local notation "htriv₃" => subsingleton_zmodTwoHomology_fig3Terminal
/-- Helper constructing a `Fin 2`-basis of `Z_1(fig3TerminalComplex)`. -/
noncomputable def mkFig3CycleBasis (u₀ u₁ : ZSub K₃ 1)
    (hdet : u₀.1 eAB * u₁.1 eBC + u₀.1 eBC * u₁.1 eAB = 1)
    (hgen : cABD ∈ Span2 (Set.range fun i : Fin 2 ↦ if i = 0 then u₀ else u₁) ∧
            fig3CycleBCD ∈ Span2 (Set.range fun i : Fin 2 ↦ if i = 0 then u₀ else u₁)) :
    Basis2 (Fin 2) (ZMod 2) (ZSub K₃ 1) :=
  Module.Basis.mk (v := fun i : Fin 2 ↦ if i = 0 then u₀ else u₁)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Fin.sum_univ_two] at hg; change g 0 • u₀ + g 1 • u₁ = 0 at hg
      have hab : g 0 * u₀.1 eAB + g 1 * u₁.1 eAB = 0 := congrArg (·.1 eAB) hg
      have hbc : g 0 * u₀.1 eBC + g 1 * u₁.1 eBC = 0 := congrArg (·.1 eBC) hg
      have hs : ∀ a0 a1 b0 b1 x0 x1 : ZMod 2, a0 * b1 + b0 * a1 = 1 → x0 * a0 + x1 * a1 = 0 →
          x0 * b0 + x1 * b1 = 0 → x0 = 0 ∧ x1 = 0 := by decide
      fin_cases i <;> [exact (hs _ _ _ _ (g 0) (g 1) hdet hab hbc).1;
        exact (hs _ _ _ _ (g 0) (g 1) hdet hab hbc).2])
    (fun α _ ↦ (by
      rw [fig3Cycle_decomp α]
      exact add_mem (Submodule.smul_mem _ _ hgen.1) (Submodule.smul_mem _ _ hgen.2)))
private lemma bcd_eq_add : fig3CycleBCD = fig3CycleABCD + cABD :=
  fig3Cycle_ext (by rw [cyc_add, abcd_ev.1, abd_ev.1, bcd_ev.1]; decide)
    (by rw [cyc_add, abcd_ev.2.1, abd_ev.2.1, bcd_ev.2.1]; decide)
/-- Cycle basis `(abcd, abd)` of `Z_1(fig3LowerFiltration 3)`. -/
noncomputable def fig3BasisABCD_ABD : Basis2 (Fin 2) (ZMod 2) (Zlast L₃ 1) :=
  mkFig3CycleBasis fig3CycleABCD cABD (by rw [abcd_ev.1, abcd_ev.2.1, abd_ev.1, abd_ev.2.1]; decide)
    ⟨Submodule.subset_span ⟨1, rfl⟩, (by
      rw [bcd_eq_add]
      exact add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))⟩
/-- Cycle basis `(abd, bcd)` of `Z_1(fig3TerminalComplex)`. -/
noncomputable def fig3BasisABD_BCD : Basis2 (Fin 2) (ZMod 2) (ZSub K₃ 1) :=
  mkFig3CycleBasis cABD fig3CycleBCD (by rw [abd_ev.1, abd_ev.2.1, bcd_ev.1, bcd_ev.2.1]; decide)
    ⟨Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩⟩
/-- Cycle basis `(abd, abcd)` of `Z_1(fig3UpperFiltration 3)`. -/
noncomputable def fig3BasisABD_ABCD : Basis2 (Fin 2) (ZMod 2) (Zlast U₃ 1) :=
  mkFig3CycleBasis cABD fig3CycleABCD (by rw [abd_ev.1, abd_ev.2.1, abcd_ev.1, abcd_ev.2.1]; decide)
    ⟨Submodule.subset_span ⟨0, rfl⟩, (by
      rw [bcd_eq_add, add_comm fig3CycleABCD cABD]
      exact add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))⟩
local notation "bLA" => fig3BasisABCD_ABD
local notation "bAB" => fig3BasisABD_BCD
local notation "bUA" => fig3BasisABD_ABCD
private lemma mkFig3_0 (u₀ u₁ d g) : mkFig3CycleBasis u₀ u₁ d g 0 = u₀ :=
  Module.Basis.mk_apply _ _ 0
lemma mkFig3_1 (u₀ u₁ d g) : mkFig3CycleBasis u₀ u₁ d g 1 = u₁ := Module.Basis.mk_apply _ _ 1
lemma bLA_ev : bLA 0 = fig3CycleABCD ∧ bLA 1 = cABD := ⟨mkFig3_0 _ _ _ _, mkFig3_1 _ _ _ _⟩
lemma bAB_ev : bAB 0 = cABD ∧ bAB 1 = fig3CycleBCD := ⟨mkFig3_0 _ _ _ _, mkFig3_1 _ _ _ _⟩
lemma bUA_0 : bUA 0 = cABD := mkFig3_0 _ _ _ _
private lemma notMem_span_other {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (b : Basis2 (Fin 2) (ZMod 2) W) {i j : Fin 2} (hij : i ≠ j) : b i ∉ Span2 {b j} := by
  rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
  have h := congrArg (fun w ↦ b.repr w i) hc; simp [b.repr_self, hij.symm] at h
/-- Stagewise `Fin 2`-span selector for threshold pairs `(a₀, a₁)`. -/
noncomputable def spanFin2Ite {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (b : Basis2 (Fin 2) (ZMod 2) W) (a₀ a₁ i : Fin 4) : Submodule (ZMod 2) W :=
  if a₀ ≤ i then (if a₁ ≤ i then ⊤ else Span2 {b 0}) else if a₁ ≤ i then Span2 {b 1} else ⊥
private lemma mem_spanFin2Ite {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (b : Basis2 (Fin 2) (ZMod 2) W) (a₀ a₁ i : Fin 4) :
    (b 0 ∈ spanFin2Ite b a₀ a₁ i ↔ a₀ ≤ i) ∧ (b 1 ∈ spanFin2Ite b a₀ a₁ i ↔ a₁ ≤ i) := by
  unfold spanFin2Ite; split_ifs with h0 h1 h1
  · exact ⟨iff_of_true trivial h0, iff_of_true trivial h1⟩
  · exact ⟨iff_of_true (Submodule.subset_span rfl) h0,
      iff_of_false (notMem_span_other b (by decide)) h1⟩
  · exact ⟨iff_of_false (notMem_span_other b (by decide)) h0,
      iff_of_true (Submodule.subset_span rfl) h1⟩
  · exact ⟨iff_of_false (by simp [b.ne_zero 0]) h0, iff_of_false (by simp [b.ne_zero 1]) h1⟩
private lemma span_eq_spanFin2Ite {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (b : Basis2 (Fin 2) (ZMod 2) W) {P : Fin 2 → Prop} {a₀ a₁ i : Fin 4}
    (h0 : P 0 ↔ a₀ ≤ i) (h1 : P 1 ↔ a₁ ≤ i) : SpanP b P = spanFin2Ite b a₀ a₁ i := by
  have hs : ∀ j, P j → (∀ k, P k → k = j) → SpanP b P = Span2 {b j} := fun j hj hall ↦
    congrArg Span2 (Set.ext fun w ↦ ⟨fun ⟨⟨k, hk⟩, _, hw⟩ ↦ Set.mem_singleton_iff.mpr
      (hw.symm.trans (congrArg b (hall k hk))),
      fun hw ↦ ⟨⟨j, hj⟩, trivial, (Set.mem_singleton_iff.mp hw).symm⟩⟩)
  unfold spanFin2Ite; split_ifs with ha0 ha1 ha1
  · rw [← b.span_eq]; exact congrArg Span2 (Set.ext fun _ ↦ ⟨fun ⟨k, _, hw⟩ ↦ ⟨k.1, hw⟩,
      fun ⟨k, hw⟩ ↦ ⟨⟨k, by fin_cases k <;> [exact h0.2 ha0; exact h1.2 ha1]⟩, trivial, hw⟩⟩)
  · exact hs 0 (h0.mpr ha0) fun k hk ↦ by fin_cases k <;> [rfl; exact (ha1 (h1.mp hk)).elim]
  · exact hs 1 (h1.mpr ha1) fun k hk ↦ by fin_cases k <;> [exact (ha0 (h0.mp hk)).elim; rfl]
  · rw [Submodule.span_eq_bot]; rintro _ ⟨⟨k, hk⟩, -, rfl⟩
    fin_cases k <;> [exact (ha0 (h0.mp hk)).elim; exact (ha1 (h1.mp hk)).elim]
lemma indices_of_spanFin2Ite {F : SFil (Fin 4) 3} (htriv : TrivLast F 1)
    (b : Basis2 (Fin 2) (ZMod 2) (Zlast F 1)) {a₀ d₀ a₁ d₁ : Fin 4}
    (hZ : ∀ i, CycSub F 1 i = spanFin2Ite b a₀ a₁ i)
    (hB : ∀ i, BdySub F 1 i = spanFin2Ite b d₀ d₁ i) :
    cycleBirthIndex F (b 0) = a₀ ∧ cycleDeathIndex F htriv (b 0) = d₀ ∧
      cycleBirthIndex F (b 1) = a₁ ∧ cycleDeathIndex F htriv (b 1) = d₁ := by
  have heq (x y : Fin 4) (h : ∀ i, x ≤ i ↔ y ≤ i) := le_antisymm ((h y).2 le_rfl) ((h x).1 le_rfl)
  exact ⟨heq _ _ fun i ↦ by rw [birth_le, hZ, (mem_spanFin2Ite b a₀ a₁ i).1],
    heq _ _ fun i ↦ by rw [death_le, hB, (mem_spanFin2Ite b d₀ d₁ i).1],
    heq _ _ fun i ↦ by rw [birth_le, hZ, (mem_spanFin2Ite b a₀ a₁ i).2],
    heq _ _ fun i ↦ by rw [death_le, hB, (mem_spanFin2Ite b d₀ d₁ i).2]⟩
/-- Helper constructing a `Fin 2` `BarcodeBasis` from `spanFin2Ite` characterizations. -/
noncomputable def barcodeBasisOfSpanFin2Ite {F : SFil (Fin 4) 3} (htriv : TrivLast F 1)
    (b : Basis2 (Fin 2) (ZMod 2) (Zlast F 1)) {a₀ d₀ a₁ d₁ : Fin 4}
    (hZ : ∀ i, CycSub F 1 i = spanFin2Ite b a₀ a₁ i)
    (hB : ∀ i, BdySub F 1 i = spanFin2Ite b d₀ d₁ i) : BarcodeBasis F 1 htriv (Fin 2) :=
  have h := indices_of_spanFin2Ite htriv b hZ hB
  ⟨b, fun i ↦ by rw [span_eq_spanFin2Ite b (by unfold HasDiedAt; rw [h.2.1])
    (by unfold HasDiedAt; rw [h.2.2.2]), hB],
    fun i ↦ by rw [span_eq_spanFin2Ite b (by unfold IsAlreadyBornAt; rw [h.1])
      (by unfold IsAlreadyBornAt; rw [h.2.2.1]), hZ]⟩
private lemma fig3_boundary_ite {w : Finset (Fin 4) → Fin 4} (hw : IsFaceMonotone K₃ w)
    (hw_tri : ∀ s : Finset (Fin 4), s.card = 3 → w s = wL s)
    (b : Basis2 (Fin 2) (ZMod 2) (Zlast (mkFig3Filtration w hw) 1)) {k : Fin 2}
    (hbk : (b k).1 = (cABD).1) {d₀ d₁ : Fin 4} (hd : ∀ i : Fin 4, spanFin2Ite b d₀ d₁ i =
      if i = 2 then Span2 {b k} else if i = 3 then ⊤ else ⊥) (i : Fin 4) :
    BdySub (mkFig3Filtration w hw) 1 i = spanFin2Ite b d₀ d₁ i := by
  let F := mkFig3Filtration w hw; rw [hd i]
  have hw1 : ∀ s : Finset (Fin 4), s ∈ K₃ → s.card = 3 → ¬ wL s ≤ 1 := by decide
  have hbot : ∀ j : Fin 4, j ≤ 1 → BdySub F 1 j = ⊥ := fun j hj ↦ eq_bot_iff.mpr
    fun α ⟨_, ⟨d, rfl⟩, hEq⟩ ↦ Subtype.ext <| hEq.symm.trans <| by
      have hempty : IsEmpty ((F j).Simplex 2) := ⟨fun τ ↦ hw1 τ.1
        ((mem_mkFig3_iff hw j τ.1).mp τ.2.1).1 τ.2.2
        ((hw_tri τ.1 τ.2.2 ▸ ((mem_mkFig3_iff hw j τ.1).mp τ.2.1).2).trans hj)⟩
      rw [show d = 0 from Finsupp.ext fun τ ↦ hempty.elim τ, map_zero, map_zero]; rfl
  fin_cases i <;> [exact hbot 0 (by decide); exact hbot 1 (by decide); skip;
    exact filtrationBoundarySubmodule_last F htriv₃]
  simp only [Fin.reduceFinMk, ↓reduceIte]; let hi := F.monotone (Fin.le_last 2)
  let τ₀ : (F 2).Simplex 2 := ⟨{0, 1, 3}, (mem_mkFig3_iff hw 2 {0, 1, 3}).mpr
    ⟨by decide, by rw [hw_tri {0, 1, 3} (by decide)]; decide⟩, by decide⟩
  have huni : ∀ τ : (F 2).Simplex 2, τ = τ₀ := fun τ ↦ Subtype.ext ((by decide :
    ∀ s : Finset (Fin 4), s ∈ K₃ → s.card = 3 → wL s ≤ 2 → s = {0, 1, 3}) τ.1
    ((mem_mkFig3_iff hw 2 τ.1).mp τ.2.1).1 τ.2.2
    (hw_tri τ.1 τ.2.2 ▸ ((mem_mkFig3_iff hw 2 τ.1).mp τ.2.1).2))
  have htr : Simplex.mapOfLE hi τ₀ = fig3TriABD := Subtype.ext rfl
  have hmap0 : zmodTwoChainMap hi 1 ((F 2).zmodTwoBoundary 1 (Finsupp.single τ₀ 1)) = (b k).1 :=
    (LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap hi 1)
      (Finsupp.single τ₀ 1)).symm.trans <|
      (congrArg ((F (Fin.last 3)).zmodTwoBoundary 1) ((zmodTwoChainMap_single hi 2 τ₀ 1).trans
        (congrArg (Finsupp.single · 1) htr))).trans <|
        (zmodTwoBoundary_single K₃ 1 fig3TriABD 1).trans <| (one_smul (ZMod 2) _).trans hbk.symm
  refine le_antisymm (fun α ⟨_, ⟨d, rfl⟩, hEq⟩ ↦ ?_) (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr ⟨_, ⟨Finsupp.single τ₀ 1, rfl⟩, hmap0⟩))
  let c := d τ₀; have hd_eq : d = c • Finsupp.single τ₀ 1 := by ext τ; rw [huni τ]; simp [c]
  exact (Subtype.ext <| hEq.symm.trans <| by rw [hd_eq, map_smul, map_smul, hmap0]; rfl :
    α = c • b k) ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
private lemma lower_bdy_ite (i : Fin 4) : BdySub L₃ 1 i = spanFin2Ite bLA 3 2 i :=
  fig3_boundary_ite _ (fun _ _ ↦ rfl) bLA (congrArg Subtype.val bLA_ev.2)
    (fun j ↦ by fin_cases j <;> simp [spanFin2Ite]) i
lemma upper_bdy_ite {b : Basis2 (Fin 2) (ZMod 2) (Zlast U₃ 1)} (hb0 : b 0 = bUA 0) (i : Fin 4) :
    BdySub U₃ 1 i = spanFin2Ite b 2 3 i := fig3_boundary_ite _ (by decide) b
  (congrArg Subtype.val (hb0.trans bUA_0)) (fun j ↦ by fin_cases j <;> simp [spanFin2Ite]) i
/-- Linear edge-weight condition characterizing degree-`1` cycles in `mkFig3Filtration w hw i`. -/
def fig3CycleCond (w : Finset (Fin 4) → Fin 4) (i : Fin 4) (x y : ZMod 2) : Prop :=
  ∀ σ : Simplex K₃ 1, ¬ w σ.1 ≤ i →
    x * (if σ.1 ⊆ {0, 1, 3} then 1 else 0) + y * (if σ.1 ⊆ {1, 2, 3} then 1 else 0) = 0
/-- Decidability of `fig3CycleCond w i x y`. -/
local instance instDecidableFig3CycleCond (w : Finset (Fin 4) → Fin 4) (i : Fin 4) (x y : ZMod 2) :
    Decidable (fig3CycleCond w i x y) := inferInstanceAs (Decidable (∀ _ : Simplex K₃ 1, _))
private lemma mem_mkFig3_cyc_iff {w : Finset (Fin 4) → Fin 4} (hw : IsFaceMonotone K₃ w)
    (i : Fin 4) (α : ZSub K₃ 1) :
    α ∈ CycSub (mkFig3Filtration w hw) 1 i ↔ fig3CycleCond w i (α.1 eAB) (α.1 eBC) := by
  refine (mem_filtrationCycleSubmodule_iff_apply_eq_zero (mkFig3Filtration w hw) 1 i α).trans
    (forall_congr' fun σ ↦ ?_)
  let τ : Simplex K₃ 1 := σ; have hd := congrArg (·.1 τ) (fig3Cycle_decomp α)
  rw [cyc_add, cyc_smul, cyc_smul] at hd
  have hα : α.1 τ = α.1 eAB * (if τ.1 ⊆ {0, 1, 3} then 1 else 0) +
      α.1 eBC * (if τ.1 ⊆ {1, 2, 3} then 1 else 0) := hd.trans (by
    change _ * zmodTwoBoundaryCell K₃ fig3TriABD τ + _ * zmodTwoBoundaryCell K₃ fig3TriBCD τ = _
    rw [bdyCell_eq, bdyCell_eq]; rfl)
  change (τ.1 ∉ mkFig3Filtration w hw i → α.1 τ = 0) ↔ _
  rw [(mem_mkFig3_iff hw i τ.1).trans (and_iff_right τ.2.1), hα]
private lemma rank1_cyc_span {w : Finset (Fin 4) → Fin 4} (hw : IsFaceMonotone K₃ w) (i : Fin 4)
    {b : Basis2 (Fin 2) (ZMod 2) (Zlast (mkFig3Filtration w hw) 1)} {u : ZSub K₃ 1}
    (hb0 : (b 0).1 = u.1) (hu : fig3CycleCond w i (u.1 eAB) (u.1 eBC))
    (hspan : ∀ α : ZSub K₃ 1, fig3CycleCond w i (α.1 eAB) (α.1 eBC) → ∃ c : ZMod 2, α = c • u) :
    CycSub (mkFig3Filtration w hw) 1 i = Span2 {b 0} := by
  refine le_antisymm (fun α hα ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · let αT : ZSub K₃ 1 := α; obtain ⟨c, hc⟩ := hspan αT ((mem_mkFig3_cyc_iff hw i αT).mp hα)
    have hEq : α = c • b 0 := Subtype.ext <| (congrArg Subtype.val hc).trans <| by
      rw [Submodule.coe_smul, Submodule.coe_smul, hb0]; rfl
    exact hEq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · let zT : ZSub K₃ 1 := b 0
    exact (mem_mkFig3_cyc_iff hw i zT).mpr (by rw [show zT.1 = u.1 from hb0]; exact hu)
private lemma fig3Lower_cycle_ite (i : Fin 4) : CycSub L₃ 1 i = spanFin2Ite bLA 1 2 i := by
  fin_cases i
  · exact eq_bot_iff.mpr fun α hα ↦ let αT : ZSub K₃ 1 := α
      have h0 := (by decide : ∀ x y, fig3CycleCond wL 0 x y → x = 0 ∧ y = 0) _ _
        ((mem_mkFig3_cyc_iff _ 0 αT).mp hα); fig3Cycle_ext h0.1 h0.2
  · simp only [Fin.mk_one, spanFin2Ite, le_rfl, ↓reduceIte, show ¬ ((2 : Fin 4) ≤ 1) by decide]
    refine rank1_cyc_span _ 1 (congrArg Subtype.val bLA_ev.1)
      (by rw [abcd_ev.1, abcd_ev.2.1]; decide) fun α hα ↦ ⟨α.1 eBC, ?_⟩
    have hab : α.1 eAB = α.1 eBC := (by decide : ∀ x y, fig3CycleCond wL 1 x y → x = y) _ _ hα
    exact fig3Cycle_ext (by rw [cyc_smul, hab, abcd_ev.1, mul_one])
      (by rw [cyc_smul, abcd_ev.2.1, mul_one])
  · exact (eq_top_iff.mpr fun α _ ↦ (mem_mkFig3_cyc_iff _ 2 α).mpr
      ((by decide : ∀ x y, fig3CycleCond wL 2 x y) _ _)).trans (by simp [spanFin2Ite])
  · exact (filtrationCycleSubmodule_last L₃ 1).trans (by simp [spanFin2Ite])
lemma fig3Upper_cycle_ite {b : Basis2 (Fin 2) (ZMod 2) (Zlast U₃ 1)} (hb0 : b 0 = bUA 0)
    (i : Fin 4) : CycSub U₃ 1 i = spanFin2Ite b 0 1 i := by
  by_cases hi0 : i = 0
  · subst hi0; simp only [spanFin2Ite, le_rfl, ↓reduceIte, show ¬ ((1 : Fin 4) ≤ 0) by decide]
    refine rank1_cyc_span _ 0 (congrArg Subtype.val (hb0.trans bUA_0))
      (by rw [abd_ev.1, abd_ev.2.1]; decide) fun α hα ↦ ⟨α.1 eAB, ?_⟩
    have hbc := (by decide : ∀ x y, fig3CycleCond fig3UpperWeight 0 x y → y = 0) _ _ hα
    exact fig3Cycle_ext (by rw [cyc_smul, abd_ev.1, mul_one])
      (by rw [cyc_smul, hbc, abd_ev.2.1, mul_zero])
  · have h1 : 1 ≤ i := (by decide : ∀ j : Fin 4, j ≠ 0 → 1 ≤ j) i hi0
    have htop : CycSub U₃ 1 i = ⊤ := eq_top_iff.mpr fun α _ ↦ (mem_mkFig3_cyc_iff _ i α).mpr
      fun (σ : Simplex K₃ 1) hσ ↦ absurd (((by decide :
        ∀ s : Finset (Fin 4), s.card = 2 → fig3UpperWeight s ≤ 1) σ.1 σ.2.2).trans h1) hσ
    simp [spanFin2Ite, h1, htop]
/-- Exact persistence bars `(1, 3)` and `(2, 2)` of `fig3BasisABCD_ABD` on `fig3LowerFiltration`. -/
theorem fig3LowerFiltration_abcd_abd_bars :
    cycleBar L₃ htriv₃ (bLA 0) = (1, 3) ∧ cycleBar L₃ htriv₃ (bLA 1) = (2, 2) := by
  have h := indices_of_spanFin2Ite htriv₃ bLA fig3Lower_cycle_ite lower_bdy_ite
  exact ⟨Prod.ext h.1 h.2.1, Prod.ext h.2.2.1 h.2.2.2⟩
/-- `{abcd, abd}` forms a `BarcodeBasis` of `fig3LowerFiltration`. -/
noncomputable def fig3LowerFiltration_abcd_abd_barcodeBasis : BarcodeBasis L₃ 1 htriv₃ (Fin 2) :=
  barcodeBasisOfSpanFin2Ite htriv₃ bLA (a₀ := 1) (d₀ := 3) (a₁ := 2) (d₁ := 2)
    (fun i ↦ by exact fig3Lower_cycle_ite i) (fun i ↦ by exact lower_bdy_ite i)
/-- `{abd, bcd}` fails the stage-`1` born-cycle span condition on `fig3LowerFiltration`. -/
theorem fig3LowerFiltration_abd_bcd_not_barcodeBasis :
    let b : Basis2 (Fin 2) (ZMod 2) (Zlast L₃ 1) := bAB
    SpanP b (fun k : Fin 2 ↦ IsAlreadyBornAt L₃ (b k) 1) ≠ CycSub L₃ 1 1 := by
  intro b hEq; have hm : bLA 0 ∈ CycSub L₃ 1 1 := by
    rw [fig3Lower_cycle_ite 1, (mem_spanFin2Ite _ 1 2 1).1]
  have hbot : SpanP b (fun k : Fin 2 ↦ IsAlreadyBornAt L₃ (b k) 1) = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro _ ⟨⟨k, hk⟩, -, rfl⟩
    have h := (mem_mkFig3_cyc_iff _ 1 (bAB k)).mp
      ((birth_le _ (b k) 1).mp hk) fig3EdgeBD (by decide)
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] at h
    · rw [bAB_ev.1, abd_ev.1, abd_ev.2.1] at h; exact absurd h (by decide)
    · rw [bAB_ev.2, bcd_ev.1, bcd_ev.2.1] at h; exact absurd h (by decide)
  exact Module.Basis.ne_zero bLA 0 ((Submodule.mem_bot (R := ZMod 2)).mp (hbot ▸ hEq.symm ▸ hm))
/-- `{abd, bcd}` forms a `BarcodeBasis` of `fig3UpperFiltration`. -/
noncomputable def fig3UpperFiltration_abd_bcd_barcodeBasis : BarcodeBasis U₃ 1 htriv₃ (Fin 2) :=
  let hb0 : (bAB : Basis2 (Fin 2) (ZMod 2) (Zlast U₃ 1)) 0 = bUA 0 :=
    Subtype.ext (congrArg Subtype.val (bAB_ev.1.trans bUA_0.symm))
  barcodeBasisOfSpanFin2Ite htriv₃ bAB (fig3Upper_cycle_ite hb0) (upper_bdy_ite hb0)
/-- `{abd, abcd}` also forms a `BarcodeBasis` of `fig3UpperFiltration`. -/
noncomputable def fig3UpperFiltration_abd_abcd_barcodeBasis : BarcodeBasis U₃ 1 htriv₃ (Fin 2) :=
  barcodeBasisOfSpanFin2Ite htriv₃ bUA (fig3Upper_cycle_ite rfl) (upper_bdy_ite rfl)
/-- Both upper barcode bases have persistence barcode multiset `{(0, 2), (1, 3)}`. -/
theorem fig3UpperFiltration_barcode_multiset_eq :
    Finset.univ.val.map (fun k : Fin 2 ↦ cycleBar U₃ htriv₃
      (fig3UpperFiltration_abd_bcd_barcodeBasis.basis k)) = {(0, 2), (1, 3)} ∧
    Finset.univ.val.map (fun k : Fin 2 ↦ cycleBar U₃ htriv₃
      (fig3UpperFiltration_abd_abcd_barcodeBasis.basis k)) = {(0, 2), (1, 3)} := by
  have h := indices_of_spanFin2Ite htriv₃ bUA (fig3Upper_cycle_ite rfl) (upper_bdy_ite rfl)
  suffices h2 : Finset.univ.val.map (fun k : Fin 2 ↦ cycleBar U₃ htriv₃
      (fig3UpperFiltration_abd_abcd_barcodeBasis.basis k)) = {(0, 2), (1, 3)} from
    ⟨(fig3UpperFiltration_abd_bcd_barcodeBasis.multiset_bar_eq _).trans h2, h2⟩
  rw [show (Finset.univ : Finset (Fin 2)).val = {0, 1} by decide]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  exact congrArg₂ Multiset.cons (Prod.ext h.1 h.2.1) (congrArg ({·}) (Prod.ext h.2.2.1 h.2.2.2))
/-- No basis of `Z_1(fig3LowerFiltration 3)` witnesses `IsLiteralDeadAt` across all stages. -/
theorem not_exists_literalDead_basis_fig3LowerFiltration :
    ¬ ∃ (ι : Type*) (b : Basis2 ι (ZMod 2) (Zlast L₃ 1)),
      (∀ i : Fin 4, SpanP b (fun k ↦ IsLiteralDeadAt L₃ htriv₃ (b k) i) = BdySub L₃ 1 i) ∧
      (∀ i : Fin 4, SpanP b (fun k ↦ IsAlreadyBornAt L₃ (b k) i) = CycSub L₃ 1 i) := by
  rintro ⟨ι, b, hDead, hBorn⟩; by_cases hall : ∀ k : ι, IsAlreadyBornAt L₃ (b k) 1
  · have htop : CycSub L₃ 1 1 = ⊤ := by
      rw [← hBorn 1, ← b.span_eq]; exact congrArg Span2 (Set.ext fun _ ↦
        ⟨fun ⟨k, _, hw⟩ ↦ ⟨k.1, hw⟩, fun ⟨k, hw⟩ ↦ ⟨⟨k, hall k⟩, trivial, hw⟩⟩)
    have hmem1 : bLA 1 ∈ spanFin2Ite bLA 1 2 1 := (fig3Lower_cycle_ite 1) ▸ htop.symm.le trivial
    exact absurd ((mem_spanFin2Ite bLA 1 2 1).2.mp hmem1) (by decide)
  · obtain ⟨k₀, hk₀⟩ := not_forall.mp hall
    have hmemB := (hDead 1).le (Submodule.subset_span ⟨⟨k₀, fun h ↦ hk₀ h.1⟩, trivial, rfl⟩)
    have hB1 : BdySub L₃ 1 1 = ⊥ := (lower_bdy_ite 1).trans (by simp [spanFin2Ite])
    exact b.ne_zero k₀ ((Submodule.mem_bot (R := ZMod 2)).mp (hB1 ▸ hmemB))
end Papers.arxiv_2405_14302
end
