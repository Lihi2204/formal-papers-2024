module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean B Nganou, "MV-frames",
   arXiv:2405.03604, https://arxiv.org/abs/2405.03604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03604.Defs
public import Papers.arxiv_2405_03604.Coherent
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Tactic.Linarith
import TauCeti.Order.CompactlyGenerated

/-!
# Nuclei of MV-Frames and Łukasiewicz Rings (`arXiv:2405.03604`, Section 3)

This module formalizes Section 3 (*Nuclei of MV-frames*) of Jean B. Nganou, *"MV-frames"*
(`arXiv:2405.03604`, lines 194–325): closure operators, nuclei, dense/inductive/MV-type nuclei,
examples on `C(X, [0, 1])`, products of finite Łukasiewicz chains, and `[0, 1]`, the algebraic
MV-frame `TwoSidedIdeal R` of a Łukasiewicz ring and its radical nucleus, and the construction of
algebraic sub-MV-frames from inductive MV-type nuclei.
-/

public section

namespace Papers.arxiv_2405_03604

universe u
open MVAlgebra

/-! ### Internal Helpers on Finite Łukasiewicz Chains and Spikes -/

private lemma coe_bot_finLukChain (n : ℕ) : ((⊥ : FinLukChain n) : ℤ) = 0 := by
  rw [IsMVFrame.bot_eq_mvZero, coe_mvZero_icc]

private lemma coe_top_finLukChain (n : ℕ) : ((⊤ : FinLukChain n) : ℤ) = (n : ℤ) + 1 := by
  rw [IsMVFrame.top_eq_mvOne, coe_mvOne_icc]

private lemma top_ne_bot_finLukChain (n : ℕ) : (⊤ : FinLukChain n) ≠ ⊥ := fun h ↦ by
  have hv := congrArg Subtype.val h; rw [coe_top_finLukChain, coe_bot_finLukChain] at hv; omega

private lemma toClosureOperator_apply {A : Type*} [SemilatticeInf A] (j : Nucleus A) (x : A) :
    j.toClosureOperator x = j x := rfl

private lemma mem_fixedSet_nucleus {A : Type*} [SemilatticeInf A] {j : Nucleus A} {x : A} :
    x ∈ fixedSet j.toClosureOperator ↔ j x = x := mem_fixedSet

private noncomputable def chainSingle {X : Type*} (n : X → ℕ) (x₀ : X)
    (v : FinLukChain (n x₀)) : ∀ x : X, FinLukChain (n x) :=
  let _ := Classical.propDecidable
  fun x ↦ if h : x = x₀ then h ▸ v else ⊥

private lemma chainSingle_eq_same {X : Type*} (n : X → ℕ) (x₀ : X) (v : FinLukChain (n x₀)) :
    chainSingle n x₀ v x₀ = v := by classical simp [chainSingle]

private lemma chainSingle_eq_of_ne {X : Type*} (n : X → ℕ) (x₀ : X) (v : FinLukChain (n x₀))
    {x : X} (hx : x ≠ x₀) : chainSingle n x₀ v x = ⊥ := by classical simp [chainSingle, hx]

private lemma chainSingle_le {X : Type*} (n : X → ℕ) (α : ∀ x : X, FinLukChain (n x)) (x₀ : X) :
    chainSingle n x₀ (α x₀) ≤ α := fun x ↦ by
  by_cases h : x = x₀
  · subst h; exact (chainSingle_eq_same n x (α x)).le
  · exact (chainSingle_eq_of_ne n x₀ (α x₀) h).trans_le bot_le

private lemma isCompactElement_chainSingle {X : Type*} (n : X → ℕ) (x₀ : X)
    (v : FinLukChain (n x₀)) : IsCompactElement (chainSingle n x₀ v) := by
  rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi]
  exact (Set.finite_singleton x₀).subset fun x hx ↦
    by_contra fun hne ↦ hx (chainSingle_eq_of_ne n x₀ v hne)

private lemma canonicalMVFrame_compl_eq_pseudocompl {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (z : A) :
    @Compl.compl A (canonicalMVFrame A).toCompl z = IsMVFrame.pseudocompl z := by
  let _ : Order.Frame A := canonicalMVFrame A
  exact le_antisymm (IsMVFrame.le_pseudocompl_iff.mpr compl_inf_eq_bot)
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (IsMVFrame.pseudocompl_inf_self z)))

/-! ### Closure Operators, Nuclei, Fixed-Point Sets, and Density -/

/-- By idempotence of a closure operator `j`, `Set.range j` equals `fixedSet j`. -/
theorem range_eq_fixedSet {A : Type*} [PartialOrder A] (j : ClosureOperator A) :
    Set.range j = fixedSet j := by
  ext x; simp only [Set.mem_range, mem_fixedSet]
  exact ⟨by rintro ⟨y, rfl⟩; exact j.idempotent y, fun hx ↦ ⟨x, hx⟩⟩

/-- For any nucleus `j`, `Set.range j` equals `fixedSet j.toClosureOperator`. -/
theorem range_nucleus_eq_fixedSet {A : Type*} [SemilatticeInf A] (j : Nucleus A) :
    Set.range j = fixedSet j.toClosureOperator := by
  ext x; simp only [Set.mem_range, mem_fixedSet_nucleus]
  exact ⟨by rintro ⟨y, rfl⟩; exact j.idempotent y, fun hx ↦ ⟨x, hx⟩⟩

/-- A nucleus `j` on an MV-frame `A` is dense iff `⊥ ∈ fixedSet j.toClosureOperator`. -/
theorem isDense_iff_bot_mem_fixedSet {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    (j : Nucleus A) :
    @Nucleus.IsDense A (canonicalMVFrame A) j ↔ (⊥ : A) ∈ fixedSet j.toClosureOperator := by
  let _ : Order.Frame A := canonicalMVFrame A; rw [Nucleus.isDense_iff, mem_fixedSet_nucleus]

/-- A nucleus `j` on an MV-frame `A` is dense iff `mvZero ∈ fixedSet j.toClosureOperator`. -/
theorem isDense_iff_mvZero_mem_fixedSet {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    (j : Nucleus A) :
    @Nucleus.IsDense A (canonicalMVFrame A) j ↔ (mvZero : A) ∈ fixedSet j.toClosureOperator := by
  rw [isDense_iff_bot_mem_fixedSet, IsMVFrame.bot_eq_mvZero]

/-! ### Concrete Closure Operators and Nuclei on MV-Algebras and MV-Frames -/

/-- Identity closure operator `x ↦ x` on a preordered type. -/
def idClosureOperator (A : Type*) [Preorder A] : ClosureOperator A := ClosureOperator.id A

theorem idClosureOperator_def (A : Type*) [Preorder A] :
    idClosureOperator A = ClosureOperator.id A := by rfl

@[simp] theorem idClosureOperator_apply {A : Type*} [Preorder A] (x : A) :
    idClosureOperator A x = x := by rfl

/-- The fixed-point set of `idClosureOperator A` is `Set.univ`. -/
@[simp] theorem fixedSet_idClosureOperator (A : Type*) [PartialOrder A] :
    fixedSet (idClosureOperator A) = Set.univ := by ext; simp

/-- Constant-top closure operator `x ↦ ⊤` (equal to `mvOne` on any MV-frame). -/
def topClosureOperator (A : Type*) [PartialOrder A] [OrderTop A] : ClosureOperator A :=
  ClosureOperator.mk' (fun _ ↦ ⊤) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_top) (fun _ ↦ le_rfl)

theorem topClosureOperator_def (A : Type*) [PartialOrder A] [OrderTop A] :
    ⇑(topClosureOperator A) = fun _ : A ↦ ⊤ := by rfl

@[simp] theorem topClosureOperator_apply {A : Type*} [PartialOrder A] [OrderTop A] (x : A) :
    topClosureOperator A x = ⊤ := by rfl

/-- On an MV-frame `A`, `topClosureOperator A` sends every element to `mvOne`. -/
theorem topClosureOperator_apply_eq_mvOne {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (x : A) : topClosureOperator A x = mvOne := by
  rw [topClosureOperator_apply, IsMVFrame.top_eq_mvOne]

/-- The fixed-point set of `topClosureOperator A` is `{⊤}`. -/
@[simp] theorem fixedSet_topClosureOperator (A : Type*) [PartialOrder A] [OrderTop A] :
    fixedSet (topClosureOperator A) = {⊤} := by ext; simp [eq_comm]

/-- Double-pseudocomplementation nucleus `x ↦ x**` on an MV-frame `A`. -/
noncomputable def doublePseudocomplNucleus (A : Type*) [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] : Nucleus A :=
  @Nucleus.doubleNegation A (canonicalMVFrame A)

theorem doublePseudocomplNucleus_def (A : Type*) [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] :
    ⇑(doublePseudocomplNucleus A) =
      fun x : A ↦ IsMVFrame.pseudocompl (IsMVFrame.pseudocompl x) := by
  ext x; let _ : Order.Frame A := canonicalMVFrame A
  change @Nucleus.doubleNegation A (canonicalMVFrame A) x = _
  rw [Nucleus.doubleNegation_apply, canonicalMVFrame_compl_eq_pseudocompl,
    canonicalMVFrame_compl_eq_pseudocompl]

@[simp] theorem doublePseudocomplNucleus_apply {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (x : A) :
    doublePseudocomplNucleus A x = IsMVFrame.pseudocompl (IsMVFrame.pseudocompl x) :=
  congrFun (doublePseudocomplNucleus_def A) x

/-- The double-pseudocomplementation nucleus on any MV-frame is dense. -/
theorem isDense_doublePseudocomplNucleus (A : Type*) [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] : @Nucleus.IsDense A (canonicalMVFrame A) (doublePseudocomplNucleus A) :=
  @Nucleus.isDense_doubleNegation A (canonicalMVFrame A)

/-- The fixed-point set of `doublePseudocomplNucleus A` is `{x : A | IsBoolean x}`. -/
theorem fixedSet_doublePseudocomplNucleus (A : Type*) [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] :
    fixedSet (doublePseudocomplNucleus A).toClosureOperator = {x : A | IsBoolean x} := by
  ext x; rw [mem_fixedSet_nucleus, Set.mem_ofPred_eq, doublePseudocomplNucleus_apply]
  exact ⟨fun hx ↦ hx ▸ IsMVFrame.isBoolean_pseudocompl _,
    IsMVFrame.pseudocompl_pseudocompl_of_isBoolean⟩

/-- Pointwise threshold nucleus `j(f)(x) = max (f x) t₀` on `C(X, unitInterval)`. -/
def maxConstNucleus (X : Type*) [TopologicalSpace X] (t₀ : unitInterval) :
    Nucleus C(X, unitInterval) where
  toFun f := f ⊔ ContinuousMap.const X t₀
  map_inf' f g := by ext x; exact congrArg Subtype.val (sup_inf_right (f x) (g x) t₀)
  idempotent' _ := by rw [sup_assoc, sup_idem]
  le_apply' _ := le_sup_left

theorem maxConstNucleus_def (X : Type*) [TopologicalSpace X] (t₀ : unitInterval) :
    ⇑(maxConstNucleus X t₀) = fun f : C(X, unitInterval) ↦ f ⊔ ContinuousMap.const X t₀ := by rfl

@[simp] theorem maxConstNucleus_apply {X : Type*} [TopologicalSpace X] (t₀ : unitInterval)
    (f : C(X, unitInterval)) (x : X) : maxConstNucleus X t₀ f x = max (f x) t₀ := by rfl

/-- The fixed-point set of `maxConstNucleus X t₀` is `{f | ∀ x, t₀ ≤ f x}`. -/
theorem fixedSet_maxConstNucleus (X : Type*) [TopologicalSpace X] (t₀ : unitInterval) :
    fixedSet (maxConstNucleus X t₀).toClosureOperator =
      {f : C(X, unitInterval) | ∀ x : X, t₀ ≤ f x} := by
  ext f; rw [mem_fixedSet_nucleus, Set.mem_ofPred_eq, ContinuousMap.ext_iff]
  exact forall_congr' fun x ↦ by rw [maxConstNucleus_apply]; exact max_eq_left_iff

/-- Parity-projection nucleus on `∀ n : ℕ, FinLukChain n` (representing `∏_{m=2}^∞ Ł_m` via
`m = n + 2`) fixing even-indexed coordinates and sending odd-indexed coordinates to `⊤`. -/
def oddTopNucleus : Nucleus (∀ n : ℕ, FinLukChain n) where
  toFun α n := if n % 2 = 0 then α n else ⊤
  map_inf' α β := funext fun n ↦ by
    change (if n % 2 = 0 then α n ⊓ β n else ⊤) =
      (if n % 2 = 0 then α n else ⊤) ⊓ (if n % 2 = 0 then β n else ⊤); split_ifs <;> simp
  idempotent' α n := by
    change (if n % 2 = 0 then (if n % 2 = 0 then α n else ⊤) else ⊤) ≤
      if n % 2 = 0 then α n else ⊤; split_ifs <;> exact le_rfl
  le_apply' α n := by change α n ≤ if n % 2 = 0 then α n else ⊤; split_ifs <;> simp

@[simp] theorem oddTopNucleus_apply_of_even {n : ℕ} (hn : Even n) (α : ∀ k : ℕ, FinLukChain k) :
    oddTopNucleus α n = α n := by
  obtain ⟨k, rfl⟩ := hn; change (if (k + k) % 2 = 0 then α (k + k) else ⊤) = α (k + k)
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (k + k) % 2 = 0) h

@[simp] theorem oddTopNucleus_apply_of_odd {n : ℕ} (hn : Odd n) (α : ∀ k : ℕ, FinLukChain k) :
    oddTopNucleus α n = ⊤ := by
  obtain ⟨k, rfl⟩ := hn; change (if (2 * k + 1) % 2 = 0 then α (2 * k + 1) else ⊤) = ⊤
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- The fixed-point set of `oddTopNucleus` is `{α | ∀ k, α (2 * k + 1) = ⊤}`. -/
theorem fixedSet_oddTopNucleus :
    fixedSet oddTopNucleus.toClosureOperator =
      {α : ∀ n : ℕ, FinLukChain n | ∀ k : ℕ, α (2 * k + 1) = ⊤} := by
  ext α; rw [mem_fixedSet_nucleus, Set.mem_ofPred_eq, funext_iff]
  refine ⟨fun h k ↦ ?_, fun h n ↦ ?_⟩
  · have hk := h (2 * k + 1); rwa [oddTopNucleus_apply_of_odd ⟨k, rfl⟩, eq_comm] at hk
  · rcases Nat.even_or_odd n with hn | ⟨k, rfl⟩
    · exact oddTopNucleus_apply_of_even hn α
    · rw [oddTopNucleus_apply_of_odd ⟨k, rfl⟩, h k]

/-- The nucleus `oddTopNucleus` is inductive. -/
theorem isInductiveNucleus_oddTopNucleus : IsInductiveNucleus oddTopNucleus := by
  rw [isInductiveNucleus_iff]; intro α
  refine le_antisymm (fun n ↦ ?_)
    (sSup_le fun _ ⟨a, ⟨_, ha⟩, hja⟩ ↦ hja ▸ oddTopNucleus.monotone ha)
  rw [sSup_apply]; rcases Nat.even_or_odd n with hn | hn
  · rw [oddTopNucleus_apply_of_even hn]
    have hja : oddTopNucleus (chainSingle id n (α n)) n = α n :=
      (oddTopNucleus_apply_of_even hn _).trans (chainSingle_eq_same id n (α n))
    exact hja.symm.le.trans
      (le_iSup (fun b : ↑(oddTopNucleus '' {x | IsCompactElement x ∧ x ≤ α}) ↦ b.1 n)
        ⟨_, ⟨_, ⟨isCompactElement_chainSingle id n (α n), chainSingle_le id α n⟩, rfl⟩⟩)
  · rw [oddTopNucleus_apply_of_odd hn]
    exact (oddTopNucleus_apply_of_odd hn ⊥).symm.le.trans
      (le_iSup (fun b : ↑(oddTopNucleus '' {x | IsCompactElement x ∧ x ≤ α}) ↦ b.1 n)
        ⟨oddTopNucleus ⊥, ⟨⊥, ⟨IsCompactElement.bot, bot_le⟩, rfl⟩⟩)

/-- `oddTopNucleus` is not of MV-type since its fixed-point set is not closed under `mvNeg`. -/
theorem not_isMVTypeNucleus_oddTopNucleus : ¬ IsMVTypeNucleus oddTopNucleus := fun hmv ↦ by
  have hneg := (isMVTypeNucleus_iff.mp hmv).1 ⊤ (map_top oddTopNucleus)
  rw [IsMVFrame.top_eq_mvOne, mvNeg_one, ← IsMVFrame.bot_eq_mvZero] at hneg
  have h1 := congrFun hneg 1; rw [oddTopNucleus_apply_of_odd (n := 1) ⟨0, rfl⟩] at h1
  exact top_ne_bot_finLukChain 1 h1

/-! ### MV-Type Nuclei, Sub-MV-Algebra Characterization, and the Ceiling Nucleus on `[0, 1]` -/

/-- The top element `mvOne` belongs to the fixed-point set of every nucleus on an MV-frame. -/
theorem mvOne_mem_fixedSet {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    (j : Nucleus A) : (mvOne : A) ∈ fixedSet j.toClosureOperator := by
  rw [mem_fixedSet_nucleus, ← IsMVFrame.top_eq_mvOne]; exact map_top j

/-- Every nucleus of MV-type on an MV-frame is dense (`j ⊥ = ⊥`). -/
theorem isDense_of_isMVTypeNucleus {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    {j : Nucleus A} (hj : IsMVTypeNucleus j) : @Nucleus.IsDense A (canonicalMVFrame A) j := by
  rw [isDense_iff_mvZero_mem_fixedSet, mem_fixedSet_nucleus, ← mvNeg_one]
  exact (isMVTypeNucleus_iff.mp hj).1 mvOne (mem_fixedSet_nucleus.mp (mvOne_mem_fixedSet j))

/-- Sub-MV-algebra of `A` with carrier `fixedSet j.toClosureOperator` for an MV-type nucleus `j`. -/
def mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    (j : Nucleus A) (hj : IsMVTypeNucleus j) : MVSubalgebra A where
  carrier := fixedSet j.toClosureOperator
  mvZero_mem' := (isDense_iff_mvZero_mem_fixedSet j).mp (isDense_of_isMVTypeNucleus hj)
  mvNeg_mem' hx := mem_fixedSet_nucleus.mpr
    ((isMVTypeNucleus_iff.mp hj).1 _ (mem_fixedSet_nucleus.mp hx))
  mvAdd_mem' hx hy := mem_fixedSet_nucleus.mpr
    ((isMVTypeNucleus_iff.mp hj).2 _ _ (mem_fixedSet_nucleus.mp hx) (mem_fixedSet_nucleus.mp hy))

@[simp] theorem coe_mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j) :
    (mvSubalgebraOfIsMVType j hj : Set A) = fixedSet j.toClosureOperator := by rfl

@[simp] theorem mem_mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] {j : Nucleus A} {hj : IsMVTypeNucleus j} {x : A} :
    x ∈ mvSubalgebraOfIsMVType j hj ↔ j x = x := mem_fixedSet_nucleus

/-- A nucleus `j` on an MV-frame `A` is of MV-type iff `jA` is a sub-MV-algebra of `A`. -/
theorem isMVTypeNucleus_iff_exists_mvSubalgebra {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) :
    IsMVTypeNucleus j ↔ ∃ S : MVSubalgebra A, (S : Set A) = fixedSet j.toClosureOperator := by
  refine ⟨fun hj ↦ ⟨mvSubalgebraOfIsMVType j hj, coe_mvSubalgebraOfIsMVType j hj⟩, ?_⟩
  rintro ⟨S, hS⟩; rw [isMVTypeNucleus_iff]
  have hmem : ∀ x : A, j x = x ↔ x ∈ S := fun x ↦ by
    rw [← SetLike.mem_coe, hS, mem_fixedSet_nucleus]
  exact ⟨fun x hx ↦ (hmem _).mpr (S.mvNeg_mem ((hmem x).mp hx)),
    fun x y hx hy ↦ (hmem _).mpr (S.mvAdd_mem ((hmem x).mp hx) ((hmem y).mp hy))⟩

local instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- The ceiling nucleus `x ↦ ⌈x⌉` on `unitInterval = [0, 1]`. -/
noncomputable def ceilNucleus : Nucleus unitInterval where
  toFun x := ⟨(⌈(x : ℝ)⌉ : ℝ), by exact_mod_cast Int.ceil_nonneg x.2.1,
    by exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast x.2.2)⟩
  map_inf' x y := by
    rcases le_total x y with h | h
    · have hR := Int.cast_mono (R := ℝ) (Int.ceil_mono (Subtype.coe_le_coe.mpr h))
      rw [inf_eq_left.mpr h]; exact Subtype.ext (min_eq_left hR).symm
    · have hR := Int.cast_mono (R := ℝ) (Int.ceil_mono (Subtype.coe_le_coe.mpr h))
      rw [inf_eq_right.mpr h]; exact Subtype.ext (min_eq_right hR).symm
  idempotent' x := by
    change ((⌈((⌈(x : ℝ)⌉ : ℤ) : ℝ)⌉ : ℤ) : ℝ) ≤ (⌈(x : ℝ)⌉ : ℝ); rw [Int.ceil_intCast]
  le_apply' x := Int.le_ceil (x : ℝ)

@[simp] theorem coe_ceilNucleus_apply (x : unitInterval) :
    ((ceilNucleus x : unitInterval) : ℝ) = (⌈(x : ℝ)⌉ : ℝ) := by rfl

private lemma ceilNucleus_eq_ite (x : unitInterval) :
    ceilNucleus x = if x = ⊥ then ⊥ else ⊤ := by
  split_ifs with hx
  · subst hx; exact Subtype.ext (by simp)
  · have hpos : (0 : ℝ) < (x : ℝ) := lt_of_le_of_ne x.2.1 fun h0 ↦ hx (Subtype.ext h0.symm)
    have h1 : ⌈(x : ℝ)⌉ = 1 :=
      le_antisymm (Int.ceil_le.mpr (by exact_mod_cast x.2.2)) (Int.ceil_pos.mpr hpos)
    exact Subtype.ext (by simp [h1])

/-- The ceiling nucleus `ceilNucleus` on `unitInterval` is dense. -/
theorem isDense_ceilNucleus :
    @Nucleus.IsDense unitInterval (canonicalMVFrame unitInterval) ceilNucleus := by
  rw [@Nucleus.isDense_iff unitInterval (canonicalMVFrame unitInterval)]
  exact Subtype.ext (by simp)

/-- The fixed-point set of `ceilNucleus` on `unitInterval` is `{⊥, ⊤}` (`Ł₂`). -/
theorem fixedSet_ceilNucleus :
    fixedSet ceilNucleus.toClosureOperator = ({⊥, ⊤} : Set unitInterval) := by
  ext x; rw [mem_fixedSet_nucleus, Set.mem_insert_iff, Set.mem_singleton_iff, ceilNucleus_eq_ite]
  by_cases hx : x = ⊥ <;> simp [hx, eq_comm]

/-- The ceiling nucleus `ceilNucleus` on `unitInterval` is of MV-type. -/
theorem isMVTypeNucleus_ceilNucleus : IsMVTypeNucleus ceilNucleus := by
  rw [isMVTypeNucleus_iff]
  have hmem : ∀ x : unitInterval, ceilNucleus x = x ↔ x = ⊥ ∨ x = ⊤ := fun x ↦ by
    rw [← mem_fixedSet_nucleus, fixedSet_ceilNucleus, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun x hx ↦ (hmem _).mpr ?_, fun x y hx hy ↦ (hmem _).mpr ?_⟩
  · rcases (hmem x).mp hx with rfl | rfl
    · exact Or.inr (by rw [IsMVFrame.bot_eq_mvZero, IsMVFrame.top_eq_mvOne, mvOne_def])
    · exact Or.inl (by rw [IsMVFrame.top_eq_mvOne, IsMVFrame.bot_eq_mvZero, mvNeg_one])
  · rcases (hmem x).mp hx with rfl | rfl <;> rcases (hmem y).mp hy with rfl | rfl
    · exact Or.inl (by rw [IsMVFrame.bot_eq_mvZero, mvAdd_zero])
    · exact Or.inr (by rw [IsMVFrame.bot_eq_mvZero, IsMVFrame.top_eq_mvOne, zero_mvAdd])
    · exact Or.inr (by rw [IsMVFrame.bot_eq_mvZero, IsMVFrame.top_eq_mvOne, mvAdd_zero])
    · exact Or.inr (by rw [IsMVFrame.top_eq_mvOne, mvAdd_one])

/-- The ceiling nucleus `ceilNucleus` on `unitInterval` is not inductive. -/
theorem not_isInductiveNucleus_ceilNucleus : ¬ IsInductiveNucleus ceilNucleus := by
  rw [isInductiveNucleus_iff]; intro hind
  let e : unitInterval ≃o (Unit → unitInterval) :=
    ⟨⟨fun u _ ↦ u, fun g ↦ g (), fun _ ↦ rfl, fun g ↦ funext fun ⟨⟩ ↦ rfl⟩,
      ⟨fun h ↦ h (), fun h _ ↦ h⟩⟩
  have hle : ceilNucleus ⊤ ≤ ⊥ := (hind ⊤).trans_le <| sSup_le <| by
    rintro _ ⟨a, ⟨ha, _⟩, rfl⟩
    have ha0 : a = ⊥ :=
      congrFun (isCompactElement_pi_unitInterval_iff.mp (e.isCompactElement ha)) ()
    rw [ha0]; exact (Subtype.ext (by simp) : ceilNucleus ⊥ = ⊥).le
  have hleR : ((ceilNucleus ⊤ : unitInterval) : ℝ) ≤ ((⊥ : unitInterval) : ℝ) := hle
  simp at hleR; linarith

/-- Witness (`x = 1/2`) showing that `ceilNucleus` does not preserve `mvNeg`. -/
theorem exists_ceilNucleus_mvNeg_ne :
    ∃ x : unitInterval, ceilNucleus (mvNeg x) ≠ mvNeg (ceilNucleus x) := by
  refine ⟨⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩, fun h ↦ ?_⟩
  have hv := congrArg Subtype.val h; simp only [coe_ceilNucleus_apply, coe_mvNeg_icc] at hv
  have hc1 : ⌈(1 : ℝ) - 1 / 2⌉ = 1 :=
    le_antisymm (Int.ceil_le.mpr (by norm_num)) (Int.ceil_pos.mpr (by norm_num))
  have hc2 : ⌈(1 : ℝ) / 2⌉ = 1 :=
    le_antisymm (Int.ceil_le.mpr (by norm_num)) (Int.ceil_pos.mpr (by norm_num))
  rw [hc1, hc2] at hv; norm_num at hv

/-! ### Dyadic Ceiling Nucleus on `∏_{n ≥ 1} Ł_{2n + 1}` -/

/-- Coordinatewise nucleus `k ↦ k + k % 2` on `FinLukChain (2 * n + 1)` (`Ł_{2(n+1)+1}`). -/
def ex35ChainNucleus (n : ℕ) : Nucleus (FinLukChain (2 * n + 1)) where
  toFun v := ⟨v.1 + v.1 % 2, Set.mem_Icc.mpr ⟨by obtain ⟨h0, _⟩ := Set.mem_Icc.mp v.2; omega,
    by obtain ⟨h0, h1⟩ := Set.mem_Icc.mp v.2; push_cast at h1; omega⟩⟩
  map_inf' u w := Subtype.ext <| by
    change min u.1 w.1 + min u.1 w.1 % 2 = min (u.1 + u.1 % 2) (w.1 + w.1 % 2)
    obtain ⟨_, _⟩ := Set.mem_Icc.mp u.2; obtain ⟨_, _⟩ := Set.mem_Icc.mp w.2; omega
  idempotent' v := by
    change (v.1 + v.1 % 2) + (v.1 + v.1 % 2) % 2 ≤ v.1 + v.1 % 2
    obtain ⟨_, _⟩ := Set.mem_Icc.mp v.2; omega
  le_apply' v := by change v.1 ≤ v.1 + v.1 % 2; obtain ⟨_, _⟩ := Set.mem_Icc.mp v.2; omega

@[simp] theorem coe_ex35ChainNucleus_apply (n : ℕ) (v : FinLukChain (2 * n + 1)) :
    ((ex35ChainNucleus n v : FinLukChain (2 * n + 1)) : ℤ) = v.1 + v.1 % 2 := by rfl

@[simp] theorem ex35ChainNucleus_bot (n : ℕ) : ex35ChainNucleus n ⊥ = ⊥ :=
  Subtype.ext (by rw [coe_ex35ChainNucleus_apply, coe_bot_finLukChain]; omega)

/-- On odd elements `2 * k - 1` (`1 ≤ k ≤ n + 1`), `ex35ChainNucleus n` evaluates to `2 * k`. -/
theorem coe_ex35ChainNucleus_odd (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    ((ex35ChainNucleus n ⟨2 * (k : ℤ) - 1, Set.mem_Icc.mpr ⟨by omega, by push_cast; omega⟩⟩ :
      FinLukChain (2 * n + 1)) : ℤ) = 2 * (k : ℤ) := by
  rw [coe_ex35ChainNucleus_apply]; change (2 * (k : ℤ) - 1) + (2 * (k : ℤ) - 1) % 2 = _; omega

/-- On even elements `2 * k` (`k ≤ n + 1`), `ex35ChainNucleus n` evaluates to `2 * k`. -/
theorem coe_ex35ChainNucleus_even (n k : ℕ) (hkn : k ≤ n + 1) :
    ((ex35ChainNucleus n ⟨2 * (k : ℤ), Set.mem_Icc.mpr ⟨by omega, by push_cast; omega⟩⟩ :
      FinLukChain (2 * n + 1)) : ℤ) = 2 * (k : ℤ) := by
  rw [coe_ex35ChainNucleus_apply]; change 2 * (k : ℤ) + (2 * (k : ℤ)) % 2 = _; omega

/-- Product nucleus `j(α)(n) = j_n(α(n))` on `∀ n : ℕ, FinLukChain (2 * n + 1)`. -/
def ex35Nucleus : Nucleus (∀ n : ℕ, FinLukChain (2 * n + 1)) where
  toFun α n := ex35ChainNucleus n (α n)
  map_inf' α β := funext fun n ↦ (ex35ChainNucleus n).map_inf' (α n) (β n)
  idempotent' α n := (ex35ChainNucleus n).idempotent' (α n)
  le_apply' α n := (ex35ChainNucleus n).le_apply' (α n)

@[simp] theorem ex35Nucleus_apply (α : ∀ n : ℕ, FinLukChain (2 * n + 1)) (n : ℕ) :
    ex35Nucleus α n = ex35ChainNucleus n (α n) := by rfl

/-- The product nucleus `ex35Nucleus` is inductive. -/
theorem isInductiveNucleus_ex35Nucleus : IsInductiveNucleus ex35Nucleus := by
  rw [isInductiveNucleus_iff]; intro α
  refine le_antisymm (fun n ↦ ?_)
    (sSup_le fun _ ⟨a, ⟨_, ha⟩, hja⟩ ↦ hja ▸ ex35Nucleus.monotone ha)
  rw [sSup_apply]
  let a := chainSingle (fun k ↦ 2 * k + 1) n (α n)
  have hja : ex35Nucleus a n = ex35Nucleus α n :=
    congrArg (ex35ChainNucleus n) (chainSingle_eq_same (fun m ↦ 2 * m + 1) n (α n))
  exact hja.symm.le.trans
    (le_iSup (fun b : ↑(ex35Nucleus '' {x | IsCompactElement x ∧ x ≤ α}) ↦ b.1 n)
      ⟨ex35Nucleus a, ⟨a, ⟨isCompactElement_chainSingle (fun k ↦ 2 * k + 1) n (α n),
        chainSingle_le (fun m ↦ 2 * m + 1) α n⟩, rfl⟩⟩)

/-- The product nucleus `ex35Nucleus` is of MV-type. -/
theorem isMVTypeNucleus_ex35Nucleus : IsMVTypeNucleus ex35Nucleus := by
  rw [isMVTypeNucleus_iff]
  have hmem : ∀ α, ex35Nucleus α = α ↔ ∀ n : ℕ, (α n : ℤ) % 2 = 0 := fun α ↦ by
    simp only [funext_iff, Subtype.ext_iff, ex35Nucleus_apply, coe_ex35ChainNucleus_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  refine ⟨fun α hα ↦ (hmem _).mpr fun n ↦ ?_, fun α β hα hβ ↦ (hmem _).mpr fun n ↦ ?_⟩
  · have hn := (hmem α).mp hα n
    change ((mvNeg (α n) : FinLukChain (2 * n + 1)) : ℤ) % 2 = 0
    rw [coe_mvNeg_icc]; push_cast; omega
  · have hαn := (hmem α).mp hα n; have hβn := (hmem β).mp hβ n
    change ((mvAdd (α n) (β n) : FinLukChain (2 * n + 1)) : ℤ) % 2 = 0; rw [coe_mvAdd_icc]
    change min ((α n : ℤ) + (β n : ℤ)) (((2 * n + 1 : ℕ) : ℤ) + 1) % 2 = 0; push_cast; omega

/-- The fixed-point sub-MV-algebra of `ex35Nucleus` is MV-isomorphic to `∀ n : ℕ, FinLukChain n`. -/
def ex35FixedMVEquiv :
    MVEquiv (mvSubalgebraOfIsMVType ex35Nucleus isMVTypeNucleus_ex35Nucleus)
      (∀ n : ℕ, FinLukChain n) where
  toFun α n := ⟨(α.1 n : ℤ) / 2, Set.mem_Icc.mpr
    ⟨by obtain ⟨_, _⟩ := Set.mem_Icc.mp (α.1 n).2; omega,
     by obtain ⟨_, h1⟩ := Set.mem_Icc.mp (α.1 n).2; push_cast at h1; omega⟩⟩
  invFun β := ⟨ex214_embedHom β, mem_mvSubalgebraOfIsMVType.mpr <| funext fun n ↦ Subtype.ext <| by
    rw [ex35Nucleus_apply, coe_ex35ChainNucleus_apply, coe_ex214_embedHom_apply]; omega⟩
  left_inv α := Subtype.ext <| funext fun n ↦ Subtype.ext <| by
    have hfix := congrArg Subtype.val (congrFun (mem_mvSubalgebraOfIsMVType.mp α.2) n)
    rw [ex35Nucleus_apply, coe_ex35ChainNucleus_apply] at hfix
    rw [coe_ex214_embedHom_apply]; change (2 * ((α.1 n : ℤ) / 2) : ℤ) = (α.1 n : ℤ); omega
  right_inv β := funext fun n ↦ Subtype.ext <| by
    change ((ex214_embedHom β n : FinLukChain (2 * n + 1)) : ℤ) / 2 = (β n : ℤ)
    rw [coe_ex214_embedHom_apply]; omega
  map_mvZero' := funext fun n ↦ Subtype.ext <| by
    change ((mvZero : FinLukChain (2 * n + 1)) : ℤ) / 2 = ((mvZero : FinLukChain n) : ℤ)
    simp [coe_mvZero_icc]
  map_mvNeg' α := funext fun n ↦ Subtype.ext <| by
    have hfix := congrArg Subtype.val (congrFun (mem_mvSubalgebraOfIsMVType.mp α.2) n)
    rw [ex35Nucleus_apply, coe_ex35ChainNucleus_apply] at hfix
    change ((mvNeg (α.1 n) : FinLukChain (2 * n + 1)) : ℤ) / 2 =
      ((mvNeg (⟨(α.1 n : ℤ) / 2, _⟩ : FinLukChain n) : FinLukChain n) : ℤ)
    rw [coe_mvNeg_icc, coe_mvNeg_icc]; push_cast; omega
  map_mvAdd' α β := funext fun n ↦ Subtype.ext <| by
    have hα := congrArg Subtype.val (congrFun (mem_mvSubalgebraOfIsMVType.mp α.2) n)
    have hβ := congrArg Subtype.val (congrFun (mem_mvSubalgebraOfIsMVType.mp β.2) n)
    rw [ex35Nucleus_apply, coe_ex35ChainNucleus_apply] at hα hβ
    change ((mvAdd (α.1 n) (β.1 n) : FinLukChain (2 * n + 1)) : ℤ) / 2 =
      ((mvAdd (⟨(α.1 n : ℤ) / 2, _⟩ : FinLukChain n)
        (⟨(β.1 n : ℤ) / 2, _⟩ : FinLukChain n) : FinLukChain n) : ℤ)
    rw [coe_mvAdd_icc, coe_mvAdd_icc]
    change min ((α.1 n : ℤ) + (β.1 n : ℤ)) (((2 * n + 1 : ℕ) : ℤ) + 1) / 2 =
      min ((α.1 n : ℤ) / 2 + (β.1 n : ℤ) / 2) ((n : ℤ) + 1)
    push_cast; omega

/-! ### Łukasiewicz Rings, Algebraicity of `Id(R)`, and the Radical Nucleus -/

private lemma idealAnnihilator_bot (R : Type*) [NonUnitalCommRing R] :
    idealAnnihilator (⊥ : TwoSidedIdeal R) = ⊤ := by ext; simp [TwoSidedIdeal.mem_bot]

private lemma idealMul_comm {R : Type*} [NonUnitalCommRing R] (I J : TwoSidedIdeal R) :
    idealMul I J = idealMul J I := by
  rw [idealMul_def, idealMul_def]; congr 1; ext z
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, (mul_comm b a).trans h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, (mul_comm a b).trans h⟩⟩

private lemma idealMul_bot_right {R : Type*} [NonUnitalCommRing R] (I : TwoSidedIdeal R) :
    idealMul I ⊥ = ⊥ := by
  refine le_bot_iff.mp ?_; rw [idealMul_def, TwoSidedIdeal.span_le]
  rintro _ ⟨a, _, b, hb, rfl⟩; change a * b ∈ (⊥ : TwoSidedIdeal R)
  rw [TwoSidedIdeal.mem_bot] at hb ⊢; rw [hb, mul_zero]

private lemma idealMul_top_right {R : Type*} [NonUnitalCommRing R] [IsLukasiewiczRing R]
    (I : TwoSidedIdeal R) : idealMul I ⊤ = I := by
  refine le_antisymm ?_ fun a ha ↦ ?_
  · rw [idealMul_def, TwoSidedIdeal.span_le]; rintro _ ⟨a, ha, b, _, rfl⟩
    exact I.mul_mem_right a b ha
  · obtain ⟨e, _, hea⟩ := IsLukasiewiczRing.exists_idempotent_mul a; rw [idealMul_def]
    exact TwoSidedIdeal.subset_span ⟨a, ha, e, TwoSidedIdeal.mem_top R, (mul_comm a e).trans hea⟩

/-- Scoped `MVAlgebra` instance on `TwoSidedIdeal R` of a Łukasiewicz ring `R`. -/
scoped instance instMVAlgebraTwoSidedIdeal {R : Type*} [NonUnitalCommRing R]
    [IsLukasiewiczRing R] : MVAlgebra (TwoSidedIdeal R) where
  mvAdd I J := idealAnnihilator (idealMul (idealAnnihilator I) (idealAnnihilator J))
  mvNeg := idealAnnihilator
  mvZero := ⊥
  mvAdd_assoc := IsLukasiewiczRing.oplus_assoc
  mvAdd_comm I J := by rw [idealMul_comm (idealAnnihilator I) (idealAnnihilator J)]
  mvAdd_zero I := by rw [idealAnnihilator_bot, idealMul_top_right, IsLukasiewiczRing.ann_ann]
  mvNeg_neg := IsLukasiewiczRing.ann_ann
  mvAdd_neg_zero I := by rw [IsLukasiewiczRing.ann_ann, idealMul_bot_right]
  lukasiewicz := IsLukasiewiczRing.lukasiewicz

/-- Scoped `IsMVFrame` instance making `TwoSidedIdeal R` an MV-frame for any Łukasiewicz ring. -/
scoped instance instIsMVFrameTwoSidedIdeal {R : Type*} [NonUnitalCommRing R]
    [IsLukasiewiczRing R] : IsMVFrame (TwoSidedIdeal R) where
  le_iff_mvLe I J := by
    rw [IsLukasiewiczRing.le_iff_mvLe, mvLe_def, mvOne_def]
    change _ = ⊤ ↔ idealAnnihilator (idealMul (idealAnnihilator (idealAnnihilator I))
      (idealAnnihilator J)) = idealAnnihilator ⊥
    rw [idealAnnihilator_bot]

/-- In `TwoSidedIdeal R` of a Łukasiewicz ring `R`, `mvMul` equals `idealMul`. -/
theorem twoSidedIdeal_mvMul_eq_idealMul {R : Type*} [NonUnitalCommRing R] [IsLukasiewiczRing R]
    (I J : TwoSidedIdeal R) : mvMul I J = idealMul I J := by
  rw [mvMul_def]
  change idealAnnihilator (idealAnnihilator (idealMul (idealAnnihilator (idealAnnihilator I))
    (idealAnnihilator (idealAnnihilator J)))) = idealMul I J
  rw [IsLukasiewiczRing.ann_ann, IsLukasiewiczRing.ann_ann, IsLukasiewiczRing.ann_ann]

/-- Every principal two-sided ideal `TwoSidedIdeal.span {a}` is compact in `TwoSidedIdeal R`. -/
theorem isCompactElement_span_singleton {R : Type*} [NonUnitalNonAssocRing R] (a : R) :
    IsCompactElement (TwoSidedIdeal.span ({a} : Set R)) := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]; intro S hle; classical
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x : R | ∃ t : Finset (TwoSidedIdeal R), (t : Set (TwoSidedIdeal R)) ⊆ S ∧ x ∈ t.sup id}
    ⟨∅, by simp, by simp⟩
    (fun ⟨t₁, h₁, hx⟩ ⟨t₂, h₂, hy⟩ ↦ ⟨t₁ ∪ t₂, by simpa using Set.union_subset h₁ h₂, by
      rw [Finset.sup_union]
      exact (t₁.sup id ⊔ t₂.sup id).add_mem (TwoSidedIdeal.mem_sup_left hx)
        (TwoSidedIdeal.mem_sup_right hy)⟩)
    (fun {x} ⟨t, ht, hx⟩ ↦ ⟨t, ht, (t.sup id).neg_mem hx⟩)
    (fun {r x} ⟨t, ht, hx⟩ ↦ ⟨t, ht, (t.sup id).mul_mem_left r x hx⟩)
    (fun {x r} ⟨t, ht, hx⟩ ↦ ⟨t, ht, (t.sup id).mul_mem_right x r hx⟩)
  have hsSup_le : sSup S ≤ K := sSup_le fun I hIS x hxI ↦ by
    rw [TwoSidedIdeal.mem_mk']; exact ⟨{I}, by simpa using hIS, by simpa using hxI⟩
  have haK : a ∈ K := (TwoSidedIdeal.span_le.mp (hle.trans hsSup_le)) (Set.mem_singleton a)
  rw [TwoSidedIdeal.mem_mk'] at haK; obtain ⟨t, htS, hat⟩ := haK
  exact ⟨t, htS, TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hat)⟩

/-- For every non-unital ring `R`, `TwoSidedIdeal R` is compactly generated (algebraic). -/
theorem isCompactlyGenerated_twoSidedIdeal (R : Type*) [NonUnitalNonAssocRing R] :
    IsCompactlyGenerated (TwoSidedIdeal R) :=
  ⟨fun I ↦ ⟨(fun a : R ↦ TwoSidedIdeal.span ({a} : Set R)) '' (I : Set R),
    by rintro _ ⟨a, _, rfl⟩; exact isCompactElement_span_singleton a,
    ⟨by rintro _ ⟨a, haI, rfl⟩; exact TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr haI),
     fun _ hJ a haI ↦ hJ ⟨a, haI, rfl⟩ (TwoSidedIdeal.subset_span (Set.mem_singleton a))⟩⟩⟩

/-- For any Łukasiewicz ring `R`, `TwoSidedIdeal R` is MV-isomorphic to `∀ x, FinLukChain (n x)`. -/
theorem exists_mvEquiv_pi_finLukChain_twoSidedIdeal (R : Type u) [NonUnitalCommRing R]
    [IsLukasiewiczRing R] :
    ∃ (X : Type u) (n : X → ℕ),
      Nonempty (MVEquiv (TwoSidedIdeal R) (∀ x : X, FinLukChain (n x))) := by
  have _ := isCompactlyGenerated_twoSidedIdeal R
  exact exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated (A := TwoSidedIdeal R)

private def chainSubTop (n : ℕ) : FinLukChain n :=
  ⟨(n : ℤ), Set.mem_Icc.mpr ⟨Nat.cast_nonneg n, le_add_of_nonneg_right zero_le_one⟩⟩

private lemma coe_mvPow_chainSubTop (n : ℕ) :
    ∀ k : ℕ, ((mvPow (chainSubTop n) k : FinLukChain n) : ℤ) = max ((n : ℤ) + 1 - (k : ℤ)) 0
  | 0 => by simp only [mvPow_zero, coe_mvOne_icc, Nat.cast_zero, sub_zero]; omega
  | k + 1 => by
    rw [mvPow_succ, coe_mvMul_icc, coe_mvPow_chainSubTop n k]
    change max (max ((n : ℤ) + 1 - (k : ℤ)) 0 + (n : ℤ) - ((n : ℤ) + 1)) 0 =
      max ((n : ℤ) + 1 - (((k + 1 : ℕ) : ℤ))) 0; push_cast; omega

private lemma orderIso_isCoatom {A B : Type*} [PartialOrder A] [OrderTop A] [PartialOrder B]
    [OrderTop B] (e : A ≃o B) {a : A} : IsCoatom (e a) ↔ IsCoatom a :=
  ⟨fun ⟨hne, hmax⟩ ↦ ⟨fun ht ↦ hne (ht ▸ e.map_top), fun x hx ↦
      e.injective ((hmax (e x) (e.strictMono hx)).trans e.map_top.symm)⟩,
   fun ⟨hne, hmax⟩ ↦ ⟨fun ht ↦ hne (e.injective (ht.trans e.map_top.symm)), fun y hy ↦ by
      have hs : e.symm y = ⊤ := hmax _ (e.symm_apply_apply a ▸ e.symm.strictMono hy)
      exact (e.apply_symm_apply y).symm.trans (hs ▸ e.map_top)⟩⟩

/-- Coatoms of `∀ x : X, FinLukChain (n x)` are precisely the functions equal to `n x₀` at a single
coordinate `x₀ : X` and equal to `⊤` elsewhere. -/
theorem isCoatom_pi_finLukChain_iff {X : Type*} {n : X → ℕ} {α : ∀ x : X, FinLukChain (n x)} :
    IsCoatom α ↔ ∃ x₀ : X, (α x₀ : ℤ) = (n x₀ : ℤ) ∧ ∀ x : X, x ≠ x₀ → α x = ⊤ := by
  constructor
  · rintro ⟨hne, hmax⟩
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, α x₀ ≠ ⊤ := by by_contra h; push Not at h; exact hne (funext h)
    classical
    let β : ∀ x : X, FinLukChain (n x) := fun x ↦ if h : x = x₀ then h ▸ chainSubTop (n x₀) else ⊤
    have hβ_ne : β ≠ ⊤ := fun ht ↦ by
      have hv := congrArg Subtype.val (congrFun ht x₀); simp only [β, ↓reduceDIte] at hv
      rw [Pi.top_apply, coe_top_finLukChain] at hv; dsimp [chainSubTop] at hv; omega
    have hle : α ≤ β := fun x ↦ by
      dsimp only [β]; split_ifs with h
      · subst h; obtain ⟨_, h1⟩ := Set.mem_Icc.mp (α x).2
        have hv : (α x : ℤ) ≠ (n x : ℤ) + 1 := fun e ↦
          hx₀ (Subtype.ext (e.trans (coe_top_finLukChain (n x)).symm))
        change (α x : ℤ) ≤ (n x : ℤ); omega
      · exact le_top
    have heq : α = β := by_contra fun h ↦ hβ_ne (hmax β (lt_of_le_of_ne hle h))
    exact ⟨x₀, by rw [heq]; simp [β, chainSubTop], fun x hx ↦ by rw [heq]; simp [β, hx]⟩
  · rintro ⟨x₀, hx₀, hrest⟩
    refine ⟨fun ht ↦ ?_, fun β hlt ↦ funext fun x ↦ ?_⟩
    · have hv := congrArg Subtype.val (congrFun ht x₀)
      rw [hx₀, Pi.top_apply, coe_top_finLukChain] at hv; omega
    · by_cases hx : x = x₀
      · subst hx; obtain ⟨_, h1⟩ := Set.mem_Icc.mp (β x).2
        have hle : (n x : ℤ) ≤ (β x : ℤ) := by
          have hax : (α x : ℤ) ≤ (β x : ℤ) := hlt.le x; rwa [hx₀] at hax
        have hne : (β x : ℤ) ≠ (n x : ℤ) := fun hv ↦ hlt.ne <| funext fun y ↦ by
          by_cases hy : y = x
          · exact hy ▸ Subtype.ext (hx₀.trans hv.symm)
          · exact (hrest y hy).trans (eq_top_iff.mpr ((hrest y hy).symm.le.trans (hlt.le y))).symm
        exact Subtype.ext (by rw [Pi.top_apply, coe_top_finLukChain]; omega)
      · exact eq_top_iff.mpr ((hrest x hx).symm.le.trans (hlt.le x))

private lemma isCoatom_of_mvMul_prime_pi {X : Type*} {n : X → ℕ}
    {f : ∀ x : X, FinLukChain (n x)} (hne : f ≠ ⊤)
    (hprime : ∀ g h : ∀ x : X, FinLukChain (n x), mvMul g h ≤ f → g ≤ f ∨ h ≤ f) :
    IsCoatom f := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, f x₀ ≠ ⊤ := by by_contra h; push Not at h; exact hne (funext h)
  have hrest : ∀ x : X, x ≠ x₀ → f x = ⊤ := fun x₁ hx₁ ↦ by_contra fun hx₁_top ↦ by
    let g := piCharFun (fun x ↦ FinLukChain (n x)) {x₀}
    let h := piCharFun (fun x ↦ FinLukChain (n x)) {x₁}
    have hmul : mvMul g h = ⊥ := funext fun x ↦ by
      change mvMul (g x) (h x) = ⊥; by_cases hx : x = x₀
      · subst hx; rw [show h x = ⊥ from piCharFun_apply_of_not_mem (Ne.symm hx₁),
          IsMVFrame.bot_eq_mvZero, mvMul_zero]
      · rw [show g x = ⊥ from piCharFun_apply_of_not_mem hx, IsMVFrame.bot_eq_mvZero, zero_mvMul]
    rcases hprime g h (hmul.trans_le bot_le) with hgf | hhf
    · have hg := hgf x₀; rw [show g x₀ = ⊤ from piCharFun_apply_of_mem (Set.mem_singleton x₀)] at hg
      exact hx₀ (eq_top_iff.mpr hg)
    · have hh := hhf x₁; rw [show h x₁ = ⊤ from piCharFun_apply_of_mem (Set.mem_singleton x₁)] at hh
      exact hx₁_top (eq_top_iff.mpr hh)
  rw [isCoatom_pi_finLukChain_iff]; refine ⟨x₀, ?_, hrest⟩
  obtain ⟨_, hf1⟩ := Set.mem_Icc.mp (f x₀).2
  have hne1 : (f x₀ : ℤ) ≠ (n x₀ : ℤ) + 1 := fun hv ↦
    hx₀ (Subtype.ext (hv.trans (coe_top_finLukChain (n x₀)).symm))
  refine le_antisymm (by omega) ?_; classical
  let g : ∀ x : X, FinLukChain (n x) := fun x ↦ if h : x = x₀ then h ▸ chainSubTop (n x₀) else ⊤
  have hpow_imp : ∀ k : ℕ, mvPow g (k + 1) ≤ f → g ≤ f := fun k ↦ by
    induction k with
    | zero => rw [mvPow_one]; exact id
    | succ k ih => intro hk; rw [mvPow_succ] at hk; exact (hprime _ g hk).elim ih id
  have hpow_le : mvPow g (n x₀ + 1) ≤ f := fun x ↦ by
    have hc : ∀ m : ℕ, mvPow g m x = mvPow (g x) m := fun m ↦ by
      induction m with | zero => rfl | succ m ih => change mvMul (mvPow g m x) _ = _; rw [ih]; rfl
    rw [hc]; by_cases hx : x = x₀
    · subst hx; simp only [g, ↓reduceDIte]
      have hbot : mvPow (chainSubTop (n x)) (n x + 1) = ⊥ := Subtype.ext (by
        rw [coe_mvPow_chainSubTop, coe_bot_finLukChain]; push_cast; omega)
      rw [hbot]; exact bot_le
    · rw [hrest x hx]; exact le_top
  have hgx : g x₀ ≤ f x₀ := hpow_imp (n x₀) hpow_le x₀
  have hgu : g x₀ = chainSubTop (n x₀) := by simp [g]
  rw [hgu] at hgx; exact hgx

private lemma exists_mul_of_mem_span_singleton {R : Type*} [NonUnitalCommRing R]
    [IsLukasiewiczRing R] {a x : R} (hx : x ∈ TwoSidedIdeal.span ({a} : Set R)) :
    ∃ r : R, x = r * a := by
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk' {z : R | ∃ r : R, z = r * a} ⟨0, (zero_mul a).symm⟩
    (fun {u v} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ + r₂, by rw [h₁, h₂, add_mul]⟩)
    (fun {u} ⟨r, hr⟩ ↦ ⟨-r, by rw [hr, neg_mul]⟩)
    (fun {r u} ⟨s, hs⟩ ↦ ⟨r * s, by rw [hs, mul_assoc]⟩)
    (fun {u r} ⟨s, hs⟩ ↦ ⟨r * s, by rw [mul_comm u r, hs, mul_assoc]⟩)
  obtain ⟨e, _, hea⟩ := IsLukasiewiczRing.exists_idempotent_mul a
  have haK : a ∈ K := by rw [TwoSidedIdeal.mem_mk']; exact ⟨e, hea.symm⟩
  have hsub : TwoSidedIdeal.span ({a} : Set R) ≤ K :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr haK)
  have hxK : x ∈ K := hsub hx; rwa [TwoSidedIdeal.mem_mk'] at hxK

/-- In any Łukasiewicz ring `R`, a two-sided ideal `P` is prime iff it is a coatom. -/
theorem isPrimeTwoSidedIdeal_iff_isCoatom {R : Type u} [NonUnitalCommRing R] [IsLukasiewiczRing R]
    {P : TwoSidedIdeal R} : IsPrimeTwoSidedIdeal P ↔ IsCoatom P := by
  obtain ⟨X, n, ⟨e⟩⟩ := exists_mvEquiv_pi_finLukChain_twoSidedIdeal R
  rw [isPrimeTwoSidedIdeal_iff, ← orderIso_isCoatom e.orderIso]
  constructor
  · rintro ⟨hne, hP⟩
    refine isCoatom_of_mvMul_prime_pi
      (fun ht ↦ hne (e.orderIso.injective (ht.trans e.orderIso.map_top.symm))) fun g h hgh ↦ ?_
    by_contra hnot; push Not at hnot
    have hg : ¬ (e.symm g ≤ P) := fun hl ↦
      hnot.1 ((e.apply_symm_apply g).symm.le.trans (e.orderIso.monotone hl))
    have hh : ¬ (e.symm h ≤ P) := fun hl ↦
      hnot.2 ((e.apply_symm_apply h).symm.le.trans (e.orderIso.monotone hl))
    rw [TwoSidedIdeal.le_iff, Set.not_subset] at hg hh
    obtain ⟨a, hag, haP⟩ := hg; obtain ⟨b, hbh, hbP⟩ := hh
    have hle : idealMul (e.symm g) (e.symm h) ≤ P := by
      rw [← twoSidedIdeal_mvMul_eq_idealMul, ← e.orderIso.le_iff_le]
      change e (mvMul _ _) ≤ e P; rwa [e.map_mvMul, e.apply_symm_apply, e.apply_symm_apply]
    have hab : a * b ∈ idealMul (e.symm g) (e.symm h) := by
      rw [idealMul_def]; exact TwoSidedIdeal.subset_span ⟨a, hag, b, hbh, rfl⟩
    exact (hP a b (hle hab)).elim haP hbP
  · intro hcoat
    refine ⟨fun ht ↦ hcoat.1 (ht ▸ e.orderIso.map_top), fun a b hab ↦ ?_⟩
    obtain ⟨x₀, hx₀, hrest⟩ := isCoatom_pi_finLukChain_iff.mp hcoat
    have hmul : mvMul (TwoSidedIdeal.span {a}) (TwoSidedIdeal.span {b}) ≤ P := by
      rw [twoSidedIdeal_mvMul_eq_idealMul, idealMul_def, TwoSidedIdeal.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      obtain ⟨r₁, rfl⟩ := exists_mul_of_mem_span_singleton hu
      obtain ⟨r₂, rfl⟩ := exists_mul_of_mem_span_singleton hv
      have heq : (r₁ * a) * (r₂ * b) = (r₁ * r₂) * (a * b) := by
        rw [← mul_assoc, mul_assoc r₁ a r₂, mul_comm a r₂, ← mul_assoc, mul_assoc]
      rw [heq]; exact P.mul_mem_left (r₁ * r₂) (a * b) hab
    have hm : mvMul (e (TwoSidedIdeal.span {a}) x₀) (e (TwoSidedIdeal.span {b}) x₀) ≤ e P x₀ := by
      have h1 : e (mvMul (TwoSidedIdeal.span {a}) (TwoSidedIdeal.span {b})) ≤ e P :=
        e.orderIso.monotone hmul
      rw [e.map_mvMul] at h1; exact h1 x₀
    have hle_x₀ : ((mvMul (e (TwoSidedIdeal.span {a}) x₀) (e (TwoSidedIdeal.span {b}) x₀) :
        FinLukChain (n x₀)) : ℤ) ≤ (n x₀ : ℤ) := (Subtype.coe_le_coe.mpr hm).trans_eq hx₀
    rw [coe_mvMul_icc] at hle_x₀
    change max ((e (TwoSidedIdeal.span {a}) x₀ : ℤ) + (e (TwoSidedIdeal.span {b}) x₀ : ℤ) -
      ((n x₀ : ℤ) + 1)) 0 ≤ (n x₀ : ℤ) at hle_x₀
    obtain ⟨_, ha1⟩ := Set.mem_Icc.mp (e (TwoSidedIdeal.span {a}) x₀).2
    obtain ⟨_, hb1⟩ := Set.mem_Icc.mp (e (TwoSidedIdeal.span {b}) x₀).2
    rcases (by omega : (e (TwoSidedIdeal.span {a}) x₀ : ℤ) ≤ n x₀ ∨
        (e (TwoSidedIdeal.span {b}) x₀ : ℤ) ≤ n x₀) with ha | hb
    · left; refine (e.orderIso.le_iff_le.mp fun x ↦ ?_)
        (TwoSidedIdeal.subset_span (Set.mem_singleton a))
      by_cases hx : x = x₀
      · subst hx; change (e (TwoSidedIdeal.span {a}) x : ℤ) ≤ (e.orderIso P x : ℤ)
        rw [hx₀]; exact ha
      · exact (hrest x hx).symm ▸ le_top
    · right; refine (e.orderIso.le_iff_le.mp fun x ↦ ?_)
        (TwoSidedIdeal.subset_span (Set.mem_singleton b))
      by_cases hx : x = x₀
      · subst hx; change (e (TwoSidedIdeal.span {b}) x : ℤ) ≤ (e.orderIso P x : ℤ)
        rw [hx₀]; exact hb
      · exact (hrest x hx).symm ▸ le_top

/-- The radical operator `I ↦ idealRadical I` as a `ClosureOperator` on `TwoSidedIdeal R`. -/
def radicalClosureOperator (R : Type*) [NonUnitalCommRing R] :
    ClosureOperator (TwoSidedIdeal R) :=
  ClosureOperator.mk' idealRadical
    (fun _ _ hIJ ↦ by
      rw [idealRadical_def, idealRadical_def]
      exact le_sInf fun _ ⟨hP, hJP⟩ ↦ sInf_le ⟨hP, hIJ.trans hJP⟩)
    (fun _ ↦ by rw [idealRadical_def]; exact le_sInf fun _ hP ↦ hP.2)
    (fun _ ↦ by
      rw [idealRadical_def, idealRadical_def]
      exact le_sInf fun _ ⟨hP, hIP⟩ ↦ sInf_le ⟨hP, sInf_le ⟨hP, hIP⟩⟩)

@[simp] theorem radicalClosureOperator_apply {R : Type*} [NonUnitalCommRing R]
    (I : TwoSidedIdeal R) : radicalClosureOperator R I = idealRadical I := by rfl

/-- The radical operator `I ↦ idealRadical I` as a `Nucleus` on `TwoSidedIdeal R`. -/
def radicalNucleus (R : Type*) [NonUnitalCommRing R] : Nucleus (TwoSidedIdeal R) where
  toFun := idealRadical
  map_inf' I J := le_antisymm
    (le_inf ((radicalClosureOperator R).monotone inf_le_left)
      ((radicalClosureOperator R).monotone inf_le_right))
    (fun r hr ↦ by
      rw [TwoSidedIdeal.mem_inf, mem_idealRadical, mem_idealRadical] at hr
      rw [mem_idealRadical]; intro P hP hIJP
      by_cases hIP : I ≤ P
      · exact hr.1 P hP hIP
      · obtain ⟨a, haI, haP⟩ := Set.not_subset.mp (TwoSidedIdeal.le_iff.not.mp hIP)
        refine hr.2 P hP fun b hbJ ↦ ?_
        have habJ : a * b ∈ I ⊓ J := by
          rw [TwoSidedIdeal.mem_inf]; exact ⟨I.mul_mem_right a b haI, J.mul_mem_left a b hbJ⟩
        exact ((isPrimeTwoSidedIdeal_iff.mp hP).2 a b (hIJP habJ)).resolve_left haP)
  idempotent' I := ((radicalClosureOperator R).idempotent I).le
  le_apply' I := (radicalClosureOperator R).le_closure I

@[simp] theorem radicalNucleus_apply {R : Type*} [NonUnitalCommRing R] (I : TwoSidedIdeal R) :
    radicalNucleus R I = idealRadical I := by rfl

@[simp] theorem toClosureOperator_radicalNucleus (R : Type*) [NonUnitalCommRing R] :
    (radicalNucleus R).toClosureOperator = radicalClosureOperator R := by
  ext I x; rw [toClosureOperator_apply, radicalNucleus_apply, radicalClosureOperator_apply]

private noncomputable def piRadicalFormula {X : Type*} (n : X → ℕ)
    (f : ∀ x : X, FinLukChain (n x)) : ∀ x : X, FinLukChain (n x) :=
  let _ := Classical.propDecidable; fun x ↦ if f x = ⊤ then ⊤ else chainSubTop (n x)

private lemma piRadicalFormula_eq_sInf_coatom {X : Type*} (n : X → ℕ)
    (f : ∀ x : X, FinLukChain (n x)) :
    sInf {α : ∀ x : X, FinLukChain (n x) | IsCoatom α ∧ f ≤ α} = piRadicalFormula n f := by
  funext x; rw [sInf_apply]; classical
  dsimp only [piRadicalFormula]; split_ifs with hfx
  · refine eq_top_iff.mpr (le_iInf fun ⟨α, hα, hfα⟩ ↦ ?_)
    obtain ⟨x₀, hx₀, hrest⟩ := isCoatom_pi_finLukChain_iff.mp hα
    by_cases hx : x = x₀
    · subst hx; have hle := hfα x; rw [hfx] at hle
      have hv := congrArg Subtype.val (eq_top_iff.mpr hle)
      rw [hx₀, coe_top_finLukChain] at hv; omega
    · exact (hrest x hx).ge
  · refine le_antisymm ?_ (le_iInf fun ⟨α, hα, _⟩ ↦ ?_)
    · let α₀ : ∀ y : X, FinLukChain (n y) := fun y ↦ if h : y = x then h ▸ chainSubTop (n x) else ⊤
      have hcoat : IsCoatom α₀ := isCoatom_pi_finLukChain_iff.mpr
        ⟨x, by simp [α₀, chainSubTop], fun y hy ↦ by simp [α₀, hy]⟩
      have hle : f ≤ α₀ := fun y ↦ by
        dsimp only [α₀]; split_ifs with hy
        · subst hy; obtain ⟨_, hf1⟩ := Set.mem_Icc.mp (f y).2
          have hv : (f y : ℤ) ≠ (n y : ℤ) + 1 := fun e ↦
            hfx (Subtype.ext (e.trans (coe_top_finLukChain (n y)).symm))
          change (f y : ℤ) ≤ (n y : ℤ); omega
        · exact le_top
      have hval : α₀ x = chainSubTop (n x) := by simp [α₀]
      exact hval ▸ iInf_le (fun β : ↑{α | IsCoatom α ∧ f ≤ α} ↦ β.1 x) ⟨α₀, hcoat, hle⟩
    · obtain ⟨x₀, hx₀, hrest⟩ := isCoatom_pi_finLukChain_iff.mp hα
      by_cases hx : x = x₀
      · subst hx; change (n x : ℤ) ≤ (α x : ℤ); omega
      · change _ ≤ α x; rw [hrest x hx]; exact le_top

private lemma mvEquiv_radicalNucleus {R : Type u} [NonUnitalCommRing R] [IsLukasiewiczRing R]
    {X : Type u} {n : X → ℕ}
    (e : MVEquiv (TwoSidedIdeal R) (∀ x : X, FinLukChain (n x))) (I : TwoSidedIdeal R) :
    e (radicalNucleus R I) = piRadicalFormula n (e I) := by
  rw [radicalNucleus_apply, idealRadical_def]
  have hset : {P : TwoSidedIdeal R | IsPrimeTwoSidedIdeal P ∧ I ≤ P} =
      {P : TwoSidedIdeal R | IsCoatom P ∧ I ≤ P} :=
    Set.ext fun _ ↦ and_congr_left' isPrimeTwoSidedIdeal_iff_isCoatom
  rw [hset]
  change e.orderIso (sInf {P : TwoSidedIdeal R | IsCoatom P ∧ I ≤ P}) = piRadicalFormula n (e I)
  rw [e.orderIso.map_sInf, ← sInf_image, ← piRadicalFormula_eq_sInf_coatom n (e I)]
  congr 1; ext α; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨P, ⟨hc, hle⟩, rfl⟩; exact ⟨(orderIso_isCoatom e.orderIso).mpr hc,
      e.orderIso.monotone hle⟩,
    fun ⟨hc, hle⟩ ↦ ⟨e.symm α, ⟨(orderIso_isCoatom e.orderIso).mp
      ((e.orderIso.apply_symm_apply α).symm ▸ hc),
      (e.symm_apply_apply I) ▸ e.symm.orderIso.monotone hle⟩, e.orderIso.apply_symm_apply α⟩⟩

/-- In any Łukasiewicz ring `R`, `radicalNucleus R` on `TwoSidedIdeal R` is inductive. -/
theorem isInductiveNucleus_radicalNucleus (R : Type u) [NonUnitalCommRing R] [IsLukasiewiczRing R] :
    IsInductiveNucleus (radicalNucleus R) := by
  obtain ⟨X, n, ⟨e⟩⟩ := exists_mvEquiv_pi_finLukChain_twoSidedIdeal R
  rw [isInductiveNucleus_iff]; intro I
  refine le_antisymm ?_ (sSup_le fun _ ⟨A, ⟨_, hAI⟩, hjA⟩ ↦ hjA ▸ (radicalNucleus R).monotone hAI)
  rw [← e.orderIso.le_iff_le, e.orderIso.map_sSup, ← sSup_image, e.orderIso_apply,
    mvEquiv_radicalNucleus e I]
  intro x; rw [sSup_apply]; classical
  by_cases hfx : e I x = ⊤
  · let α := chainSingle n x ⊤
    have hα_le : e.symm α ≤ I := by
      rw [← e.orderIso.le_iff_le, e.orderIso_apply, e.orderIso_apply, e.apply_symm_apply]
      have hα_eq : α = chainSingle n x (e I x) := by dsimp [α]; rw [hfx]
      rw [hα_eq]; exact chainSingle_le n (e I) x
    have hjα : e (radicalNucleus R (e.symm α)) x = piRadicalFormula n (e I) x := by
      rw [mvEquiv_radicalNucleus e (e.symm α), e.apply_symm_apply]
      simp [piRadicalFormula, α, chainSingle_eq_same n x ⊤, hfx]
    exact hjα.symm.le.trans
      (le_iSup (fun b : ↑(⇑e.orderIso '' (radicalNucleus R ''
          {a | IsCompactElement a ∧ a ≤ I})) ↦ b.1 x)
        ⟨_, ⟨_, ⟨e.symm α, ⟨e.symm.orderIso.isCompactElement (isCompactElement_chainSingle n x ⊤),
          hα_le⟩, rfl⟩, rfl⟩⟩)
  · have hjbot : e (radicalNucleus R ⊥) x = piRadicalFormula n (e I) x := by
      rw [mvEquiv_radicalNucleus e ⊥]
      have heb : e ⊥ x = ⊥ := by change e.orderIso ⊥ x = ⊥; rw [e.orderIso.map_bot]; rfl
      simp [piRadicalFormula, heb, Ne.symm (top_ne_bot_finLukChain (n x)), hfx]
    exact hjbot.symm.le.trans
      (le_iSup (fun b : ↑(⇑e.orderIso '' (radicalNucleus R ''
          {a | IsCompactElement a ∧ a ≤ I})) ↦ b.1 x)
        ⟨_, ⟨_, ⟨⊥, ⟨IsCompactElement.bot, bot_le⟩, rfl⟩, rfl⟩⟩)

/-- Under `e : MVEquiv (TwoSidedIdeal R) (∀ x : X, FinLukChain (n x))`, `radicalNucleus R` is dense
iff `n x = 0` for all `x : X`. -/
theorem isDense_radicalNucleus_iff {R : Type u} [NonUnitalCommRing R] [IsLukasiewiczRing R]
    {X : Type u} {n : X → ℕ}
    (e : MVEquiv (TwoSidedIdeal R) (∀ x : X, FinLukChain (n x))) :
    @Nucleus.IsDense (TwoSidedIdeal R) (canonicalMVFrame (TwoSidedIdeal R)) (radicalNucleus R) ↔
      ∀ x : X, n x = 0 := by
  rw [@Nucleus.isDense_iff (TwoSidedIdeal R) (canonicalMVFrame (TwoSidedIdeal R)),
    ← e.orderIso.injective.eq_iff, e.orderIso_apply, e.orderIso.map_bot, mvEquiv_radicalNucleus e ⊥]
  have heb : e ⊥ = ⊥ := e.orderIso.map_bot; rw [heb, funext_iff]
  refine forall_congr' fun x ↦ ?_; classical
  have hval : piRadicalFormula n ⊥ x = chainSubTop (n x) := by
    simp [piRadicalFormula, Ne.symm (top_ne_bot_finLukChain (n x))]
  rw [hval, Pi.bot_apply, Subtype.ext_iff, coe_bot_finLukChain]; exact Nat.cast_eq_zero

/-- Under `e : MVEquiv (TwoSidedIdeal R) (∀ x : X, FinLukChain (n x))`, the nuclear fixed-point set
of `radicalNucleus R` corresponds to `{f | ∀ x, (f x : ℤ) = n x ∨ f x = ⊤}`. -/
theorem image_fixedSet_radicalNucleus_eq {R : Type u} [NonUnitalCommRing R] [IsLukasiewiczRing R]
    {X : Type u} {n : X → ℕ}
    (e : MVEquiv (TwoSidedIdeal R) (∀ x : X, FinLukChain (n x))) :
    e '' fixedSet (radicalNucleus R).toClosureOperator =
      {f : ∀ x : X, FinLukChain (n x) | ∀ x : X, (f x : ℤ) = (n x : ℤ) ∨ f x = ⊤} := by
  ext f; simp only [Set.mem_image, mem_fixedSet_nucleus, Set.mem_ofPred_eq]; constructor
  · rintro ⟨I, hI, rfl⟩ x
    have heq := (mvEquiv_radicalNucleus e I ▸ congrFun (congrArg e hI) x :
      piRadicalFormula n (e I) x = e I x)
    classical dsimp only [piRadicalFormula] at heq; split_ifs at heq with htop
    · exact Or.inr htop
    · exact Or.inl (congrArg Subtype.val heq.symm)
  · intro hf; refine ⟨e.symm f, e.orderIso.injective ?_, e.apply_symm_apply f⟩
    rw [e.orderIso_apply, e.orderIso_apply, mvEquiv_radicalNucleus e (e.symm f), e.apply_symm_apply]
    funext x; classical dsimp only [piRadicalFormula]; split_ifs with htop
    · exact htop.symm
    · exact (hf x).elim (fun hnx ↦ Subtype.ext hnx.symm) fun htop' ↦ (htop htop').elim

/-- Under `e : MVEquiv (TwoSidedIdeal R) (∀ x : X, FinLukChain (n x))`, `radicalNucleus R` is of
MV-type iff `n x = 0` for all `x : X`. -/
theorem isMVTypeNucleus_radicalNucleus_iff {R : Type u} [NonUnitalCommRing R] [IsLukasiewiczRing R]
    {X : Type u} {n : X → ℕ}
    (e : MVEquiv (TwoSidedIdeal R) (∀ x : X, FinLukChain (n x))) :
    IsMVTypeNucleus (radicalNucleus R) ↔ ∀ x : X, n x = 0 := by
  refine ⟨fun hmv ↦ (isDense_radicalNucleus_iff e).mp (isDense_of_isMVTypeNucleus hmv), fun hn ↦ ?_⟩
  have hid : ∀ I : TwoSidedIdeal R, radicalNucleus R I = I := fun I ↦ e.orderIso.injective <| by
    rw [e.orderIso_apply, e.orderIso_apply, mvEquiv_radicalNucleus e I]
    funext x; obtain ⟨_, h1⟩ := Set.mem_Icc.mp (e I x).2; have hnx := hn x
    classical dsimp only [piRadicalFormula]; split_ifs with htop
    · exact htop.symm
    · have hv : (e I x : ℤ) ≠ (n x : ℤ) + 1 := fun eq ↦
        htop (Subtype.ext (eq.trans (coe_top_finLukChain (n x)).symm))
      apply Subtype.ext; change (n x : ℤ) = (e I x : ℤ); omega
  rw [isMVTypeNucleus_iff]; exact ⟨fun x _ ↦ hid (mvNeg x), fun x y _ _ ↦ hid (mvAdd x y)⟩

/-! ### Concrete Łukasiewicz Ring Witnesses (`ZMod 2` and `ZMod 4`) -/

private lemma idealMul_top_of_commRing {R : Type*} [CommRing R] (I : TwoSidedIdeal R) :
    idealMul I ⊤ = I :=
  le_antisymm
    (by rw [idealMul_def, TwoSidedIdeal.span_le]
        rintro _ ⟨a, ha, b, _, rfl⟩; exact I.mul_mem_right a b ha)
    fun a ha ↦ by
      rw [idealMul_def]
      exact TwoSidedIdeal.subset_span ⟨a, ha, 1, TwoSidedIdeal.mem_top R, mul_one a⟩

private lemma idealAnnihilator_top_of_commRing (R : Type*) [CommRing R] :
    idealAnnihilator (⊤ : TwoSidedIdeal R) = ⊥ :=
  le_bot_iff.mp fun r hr ↦ by
    rw [TwoSidedIdeal.mem_bot]; simpa using mem_idealAnnihilator.mp hr 1 (TwoSidedIdeal.mem_top R)

private lemma isLukasiewiczRing_of_equiv {R B : Type*} [CommRing R] [MVAlgebra B]
    [CompleteLattice B] [IsMVFrame B] (φ : TwoSidedIdeal R ≃ B)
    (h_bot : φ ⊥ = ⊥) (h_top : φ ⊤ = ⊤)
    (h_le_mid : ∀ I J, I ≠ ⊥ → I ≠ ⊤ → J ≠ ⊥ → J ≠ ⊤ → (I ≤ J ↔ φ I ≤ φ J))
    (h_ann_mid : ∀ I, I ≠ ⊥ → I ≠ ⊤ → φ (idealAnnihilator I) = mvNeg (φ I))
    (h_mul_mid : ∀ I J, I ≠ ⊥ → I ≠ ⊤ → J ≠ ⊥ → J ≠ ⊤ →
      φ (idealMul I J) = mvMul (φ I) (φ J)) :
    IsLukasiewiczRing R := by
  have h_le : ∀ I J : TwoSidedIdeal R, I ≤ J ↔ φ I ≤ φ J := fun I J ↦ by
    by_cases hIb : I = ⊥; · subst hIb; simp [h_bot]
    by_cases hJt : J = ⊤; · subst hJt; simp [h_top]
    by_cases hIt : I = ⊤
    · subst hIt; rw [h_top, top_le_iff, top_le_iff, ← h_top, φ.injective.eq_iff]
    by_cases hJb : J = ⊥
    · subst hJb; rw [h_bot, le_bot_iff, le_bot_iff, ← h_bot, φ.injective.eq_iff]
    exact h_le_mid I J hIb hIt hJb hJt
  have h_ann : ∀ I : TwoSidedIdeal R, φ (idealAnnihilator I) = mvNeg (φ I) := fun I ↦ by
    by_cases hIb : I = ⊥
    · subst hIb; rw [idealAnnihilator_bot, h_top, h_bot, IsMVFrame.top_eq_mvOne,
        IsMVFrame.bot_eq_mvZero, mvOne_def]
    by_cases hIt : I = ⊤
    · subst hIt; rw [idealAnnihilator_top_of_commRing, h_bot, h_top, IsMVFrame.top_eq_mvOne,
        IsMVFrame.bot_eq_mvZero, mvNeg_one]
    exact h_ann_mid I hIb hIt
  have h_mul : ∀ I J : TwoSidedIdeal R, φ (idealMul I J) = mvMul (φ I) (φ J) := fun I J ↦ by
    by_cases hIb : I = ⊥
    · subst hIb; rw [idealMul_comm, idealMul_bot_right, h_bot, IsMVFrame.bot_eq_mvZero, zero_mvMul]
    by_cases hJb : J = ⊥
    · subst hJb; rw [idealMul_bot_right, h_bot, IsMVFrame.bot_eq_mvZero, mvMul_zero]
    by_cases hIt : I = ⊤
    · subst hIt; rw [idealMul_comm, idealMul_top_of_commRing, h_top, IsMVFrame.top_eq_mvOne,
        one_mvMul]
    by_cases hJt : J = ⊤
    · subst hJt; rw [idealMul_top_of_commRing, h_top, IsMVFrame.top_eq_mvOne, mvMul_one]
    exact h_mul_mid I J hIb hIt hJb hJt
  have hop : ∀ I J : TwoSidedIdeal R,
      φ (idealAnnihilator (idealMul (idealAnnihilator I) (idealAnnihilator J))) =
        mvAdd (φ I) (φ J) := fun I J ↦ by
    rw [h_ann, h_mul, h_ann, h_ann, mvNeg_mvMul, mvNeg_neg, mvNeg_neg]
  exact
    { exists_idempotent_mul := fun r ↦ ⟨1, mul_one 1, one_mul r⟩
      oplus_assoc := fun I J K ↦ φ.injective (by rw [hop, hop, hop, hop, mvAdd_assoc])
      ann_ann := fun I ↦ φ.injective (by rw [h_ann, h_ann, mvNeg_neg])
      lukasiewicz := fun I J ↦ φ.injective (by
        rw [hop, h_ann, hop, h_ann, hop, h_ann, hop, h_ann, MVAlgebra.lukasiewicz])
      le_iff_mvLe := fun I J ↦ by
        rw [h_le, IsMVFrame.le_iff, mvLe_def, ← IsMVFrame.top_eq_mvOne, ← h_top,
          ← φ.injective.eq_iff, hop, h_ann] }

private lemma twoSidedIdeal_zmod2_cases (I : TwoSidedIdeal (ZMod 2)) : I = ⊥ ∨ I = ⊤ := by
  by_cases h1 : (1 : ZMod 2) ∈ I
  · exact Or.inr ((TwoSidedIdeal.one_mem_iff I).mp h1)
  · refine Or.inl (le_bot_iff.mp fun x hx ↦ ?_)
    rw [TwoSidedIdeal.mem_bot]; fin_cases x <;> dsimp at hx ⊢
    · rfl
    · exact (h1 hx).elim

private lemma bot_ne_top_zmod2 : (⊥ : TwoSidedIdeal (ZMod 2)) ≠ ⊤ := fun h ↦
  one_ne_zero ((TwoSidedIdeal.mem_bot (R := ZMod 2) (x := 1)).mp
    (h ▸ TwoSidedIdeal.mem_top (ZMod 2)))

/-- The field `ZMod 2` is a Łukasiewicz ring whose ideal lattice has two elements (`Ł₂`). -/
instance instIsLukasiewiczRingZMod2 : IsLukasiewiczRing (ZMod 2) := by
  classical
  let φ : TwoSidedIdeal (ZMod 2) ≃ FinLukChain 0 :=
    { toFun := fun I ↦ if I = ⊤ then ⊤ else ⊥
      invFun := fun v ↦ if v.1 = 1 then ⊤ else ⊥
      left_inv := fun I ↦ by
        rcases twoSidedIdeal_zmod2_cases I with rfl | rfl
        · dsimp; rw [ite_eq_right_iff.mpr fun h ↦ (bot_ne_top_zmod2 h).elim, coe_bot_finLukChain]
          simp
        · simp
      right_inv := fun v ↦ Subtype.ext <| by
        obtain ⟨h0, h1⟩ := Set.mem_Icc.mp v.2
        rcases (by omega : v.1 = 0 ∨ v.1 = 1) with hv | hv <;> (dsimp; rw [hv]; simp) }
  exact isLukasiewiczRing_of_equiv φ
    (by dsimp [φ]; exact ite_eq_right_iff.mpr fun h ↦ (bot_ne_top_zmod2 h).elim) (by simp [φ])
    (fun I _ hIb hIt _ _ ↦ (twoSidedIdeal_zmod2_cases I).elim (hIb · |>.elim) (hIt · |>.elim))
    (fun I hIb hIt ↦ (twoSidedIdeal_zmod2_cases I).elim (hIb · |>.elim) (hIt · |>.elim))
    (fun I _ hIb hIt _ _ ↦ (twoSidedIdeal_zmod2_cases I).elim (hIb · |>.elim) (hIt · |>.elim))

/-- On `ZMod 2`, the radical nucleus `radicalNucleus (ZMod 2)` is dense. -/
theorem isDense_radicalNucleus_zmod2 :
    @Nucleus.IsDense (TwoSidedIdeal (ZMod 2))
      (canonicalMVFrame (TwoSidedIdeal (ZMod 2))) (radicalNucleus (ZMod 2)) := by
  rw [@Nucleus.isDense_iff (TwoSidedIdeal (ZMod 2)) (canonicalMVFrame (TwoSidedIdeal (ZMod 2))),
    radicalNucleus_apply, idealRadical_def]
  refine le_bot_iff.mp (sInf_le ⟨isPrimeTwoSidedIdeal_iff.mpr ⟨bot_ne_top_zmod2, fun a b hab ↦ ?_⟩,
    le_rfl⟩)
  rw [TwoSidedIdeal.mem_bot] at hab; rw [TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
  revert a b hab; decide

private def zmod4MidIdeal : TwoSidedIdeal (ZMod 4) :=
  TwoSidedIdeal.mk' {x : ZMod 4 | x = 0 ∨ x = 2}
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)

private lemma mem_zmod4MidIdeal_iff (x : ZMod 4) : x ∈ zmod4MidIdeal ↔ x = 0 ∨ x = 2 := by
  simp [zmod4MidIdeal]

private lemma twoSidedIdeal_zmod4_cases (I : TwoSidedIdeal (ZMod 4)) :
    I = ⊥ ∨ I = zmod4MidIdeal ∨ I = ⊤ := by
  have hx4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  by_cases h1 : (1 : ZMod 4) ∈ I
  · exact Or.inr (Or.inr ((TwoSidedIdeal.one_mem_iff I).mp h1))
  · have h3 : (3 : ZMod 4) ∉ I := fun h3I ↦
      h1 ((show -(3 : ZMod 4) = 1 by decide) ▸ I.neg_mem h3I)
    by_cases h2 : (2 : ZMod 4) ∈ I
    · refine Or.inr (Or.inl (TwoSidedIdeal.ext fun x ↦ ?_))
      rw [mem_zmod4MidIdeal_iff]; rcases hx4 x with rfl | rfl | rfl | rfl
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ I.zero_mem⟩
      · exact ⟨fun hx ↦ (h1 hx).elim, fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h2⟩
      · exact ⟨fun hx ↦ (h3 hx).elim, fun h ↦ absurd h (by decide)⟩
    · refine Or.inl (TwoSidedIdeal.ext fun x ↦ ?_)
      rw [TwoSidedIdeal.mem_bot]; rcases hx4 x with rfl | rfl | rfl | rfl
      · exact ⟨fun _ ↦ rfl, fun _ ↦ I.zero_mem⟩
      · exact ⟨fun hx ↦ (h1 hx).elim, fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun hx ↦ (h2 hx).elim, fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun hx ↦ (h3 hx).elim, fun h ↦ absurd h (by decide)⟩

private lemma zmod4_ann_mid : idealAnnihilator zmod4MidIdeal = zmod4MidIdeal := by
  ext r; simp only [mem_idealAnnihilator, mem_zmod4MidIdeal_iff]; revert r; decide

private lemma zmod4_mul_mid_mid : idealMul zmod4MidIdeal zmod4MidIdeal = ⊥ := by
  refine le_bot_iff.mp ?_; rw [idealMul_def, TwoSidedIdeal.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change a * b ∈ (⊥ : TwoSidedIdeal (ZMod 4)); rw [TwoSidedIdeal.mem_bot]
  rw [mem_zmod4MidIdeal_iff] at ha hb; revert a b ha hb; decide

/-- The Artinian chain ring `ZMod 4` is a Łukasiewicz ring whose ideal lattice has three elements
(`Ł₃`). -/
instance instIsLukasiewiczRingZMod4 : IsLukasiewiczRing (ZMod 4) := by
  have hbm : (⊥ : TwoSidedIdeal (ZMod 4)) ≠ zmod4MidIdeal := fun h ↦ by
    have h2 : (2 : ZMod 4) ∈ (⊥ : TwoSidedIdeal (ZMod 4)) :=
      h ▸ (mem_zmod4MidIdeal_iff 2).mpr (Or.inr rfl)
    rw [TwoSidedIdeal.mem_bot] at h2; revert h2; decide
  have hmt : zmod4MidIdeal ≠ (⊤ : TwoSidedIdeal (ZMod 4)) := fun h ↦
    absurd ((mem_zmod4MidIdeal_iff 1).mp (h ▸ TwoSidedIdeal.mem_top (ZMod 4))) (by decide)
  have hbt : (⊥ : TwoSidedIdeal (ZMod 4)) ≠ ⊤ := fun h ↦
    absurd ((TwoSidedIdeal.mem_bot (R := ZMod 4) (x := 1)).mp
      (h ▸ TwoSidedIdeal.mem_top (ZMod 4))) (by decide)
  have hmid : ∀ I, I ≠ ⊥ → I ≠ ⊤ → I = zmod4MidIdeal := fun I hb ht ↦ by
    rcases twoSidedIdeal_zmod4_cases I with rfl | rfl | rfl
    · exact (hb rfl).elim
    · rfl
    · exact (ht rfl).elim
  classical
  let c1 : FinLukChain 1 := ⟨1, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let φ : TwoSidedIdeal (ZMod 4) ≃ FinLukChain 1 :=
    { toFun := fun I ↦ if I = ⊤ then ⊤ else if I = zmod4MidIdeal then c1 else ⊥
      invFun := fun v ↦ if v.1 = 2 then ⊤ else if v.1 = 1 then zmod4MidIdeal else ⊥
      left_inv := fun I ↦ by
        rcases twoSidedIdeal_zmod4_cases I with rfl | rfl | rfl <;>
          (dsimp; simp [hbm, hmt, hbt, c1])
      right_inv := fun v ↦ Subtype.ext <| by
        obtain ⟨h0, h1⟩ := Set.mem_Icc.mp v.2
        rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2) with hv | hv | hv <;>
          (dsimp; rw [hv]; simp [hbm, hmt, hbt, c1]) }
  have hφm : φ zmod4MidIdeal = c1 := by dsimp [φ]; simp [hmt]
  have hφb : φ ⊥ = ⊥ := by dsimp [φ]; simp [hbt, hbm]
  refine isLukasiewiczRing_of_equiv φ hφb (by simp [φ])
    (fun I J hIb hIt hJb hJt ↦ by rw [hmid I hIb hIt, hmid J hJb hJt]; simp)
    (fun I hIb hIt ↦ by
      rw [hmid I hIb hIt, zmod4_ann_mid, hφm]; exact Subtype.ext (by simp [c1, coe_mvNeg_icc]))
    (fun I J hIb hIt hJb hJt ↦ by
      rw [hmid I hIb hIt, hmid J hJb hJt, zmod4_mul_mid_mid, hφb, hφm]
      exact Subtype.ext (by simp [c1, coe_mvMul_icc]))

/-- On `ZMod 4`, the radical nucleus `radicalNucleus (ZMod 4)` is not dense
(`√{0} = {0, 2} ≠ {0}`). -/
theorem not_isDense_radicalNucleus_zmod4 :
    ¬ @Nucleus.IsDense (TwoSidedIdeal (ZMod 4))
      (canonicalMVFrame (TwoSidedIdeal (ZMod 4))) (radicalNucleus (ZMod 4)) := by
  intro hd
  rw [@Nucleus.isDense_iff (TwoSidedIdeal (ZMod 4)) (canonicalMVFrame (TwoSidedIdeal (ZMod 4)))]
    at hd
  have h2_mem : (2 : ZMod 4) ∈ radicalNucleus (ZMod 4) ⊥ := by
    rw [radicalNucleus_apply, mem_idealRadical]; intro P hP _
    rcases twoSidedIdeal_zmod4_cases P with rfl | rfl | rfl
    · rcases (isPrimeTwoSidedIdeal_iff.mp hP).2 2 2
        (by rw [TwoSidedIdeal.mem_bot]; decide) with h2 | h2 <;>
        (rw [TwoSidedIdeal.mem_bot] at h2; exact absurd h2 (by decide))
    · exact (mem_zmod4MidIdeal_iff 2).mpr (Or.inr rfl)
    · exact ((isPrimeTwoSidedIdeal_iff.mp hP).1 rfl).elim
  rw [hd, TwoSidedIdeal.mem_bot] at h2_mem; exact absurd h2_mem (by decide)

/-! ### Algebraic Sub-MV-Frames from Inductive MV-Type Nuclei -/

/-- For any MV-type nucleus `j` on an MV-frame `A`, its fixed-point sub-MV-algebra
`mvSubalgebraOfIsMVType j hj` is a complete MV-subalgebra of `A`. -/
theorem isCompleteSubalgebra_mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j) :
    (mvSubalgebraOfIsMVType j hj).IsCompleteSubalgebra := by
  rw [MVSubalgebra.isCompleteSubalgebra_iff_sInf]; intro T hT; rw [mem_mvSubalgebraOfIsMVType]
  exact le_antisymm
    (le_sInf fun t ht ↦ (j.monotone (sInf_le ht)).trans_eq (mem_mvSubalgebraOfIsMVType.mp (hT ht)))
    j.le_apply

private lemma le_mvSubalgebraOfIsMVType_iff {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j) (x y : mvSubalgebraOfIsMVType j hj) :
    @LE.le (mvSubalgebraOfIsMVType j hj)
      (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice.toLE x y ↔ x.1 ≤ y.1 := by
  let instCL := (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice
  let instMVF := (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).isMVFrame
  rw [@IsMVFrame.le_iff _ _ instCL instMVF, IsMVFrame.le_iff, mvLe_def, mvLe_def, Subtype.ext_iff]
  rfl

private lemma preorder_completeLattice_eq {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j) :
    (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice.toPreorder =
      Subtype.preorder _ :=
  Preorder.ext fun x y ↦ le_mvSubalgebraOfIsMVType_iff j hj x y

/-- Arbitrary joins in `mvSubalgebraOfIsMVType j hj` coincide with arbitrary joins in `A`. -/
@[simp] theorem coe_sSup_mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j)
    (T : Set (mvSubalgebraOfIsMVType j hj)) :
    ((@SupSet.sSup (mvSubalgebraOfIsMVType j hj)
      (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice.toSupSet T :
      mvSubalgebraOfIsMVType j hj) : A) = sSup (Subtype.val '' T) := by
  let hS := isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj
  let instCL := hS.completeLattice
  let u : mvSubalgebraOfIsMVType j hj :=
    ⟨sSup (Subtype.val '' T), hS _ (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [← le_mvSubalgebraOfIsMVType_iff j hj (@SupSet.sSup _ instCL.toSupSet T) u]
    exact @sSup_le _ instCL.toCompleteSemilatticeSup T u fun x hx ↦
      (le_mvSubalgebraOfIsMVType_iff j hj x u).mpr (le_sSup ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    rw [← le_mvSubalgebraOfIsMVType_iff j hj x (@SupSet.sSup _ instCL.toSupSet T)]
    exact @le_sSup _ instCL.toCompleteSemilatticeSup T x hx

/-- Arbitrary meets in `mvSubalgebraOfIsMVType j hj` coincide with arbitrary meets in `A`. -/
@[simp] theorem coe_sInf_mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j)
    (T : Set (mvSubalgebraOfIsMVType j hj)) :
    ((@InfSet.sInf (mvSubalgebraOfIsMVType j hj)
      (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice.toInfSet T :
      mvSubalgebraOfIsMVType j hj) : A) = sInf (Subtype.val '' T) := by
  let hS := isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj
  let instCL := hS.completeLattice
  let u : mvSubalgebraOfIsMVType j hj := ⟨sInf (Subtype.val '' T),
    ((mvSubalgebraOfIsMVType j hj).isCompleteSubalgebra_iff_sInf.mp hS) _
      (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← le_mvSubalgebraOfIsMVType_iff j hj (@InfSet.sInf _ instCL.toInfSet T) x]
    exact @sInf_le _ instCL.toCompleteSemilatticeInf T x hx
  · rw [← le_mvSubalgebraOfIsMVType_iff j hj u (@InfSet.sInf _ instCL.toInfSet T)]
    exact @le_sInf _ instCL.toCompleteSemilatticeInf T u fun x hx ↦
      (le_mvSubalgebraOfIsMVType_iff j hj u x).mpr (sInf_le ⟨x, hx, rfl⟩)

private lemma coe_finsetSup_mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j)
    (t : Finset (mvSubalgebraOfIsMVType j hj)) :
    ((@Finset.sup _ _
      (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice.toSemilatticeSup
      (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice.toOrderBot t id :
      mvSubalgebraOfIsMVType j hj) : A) = t.sup Subtype.val := by
  let instCL := (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice
  let instMVF := (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).isMVFrame
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, @IsMVFrame.bot_eq_mvZero _ _ instCL instMVF]
    exact IsMVFrame.bot_eq_mvZero.symm
  | insert b s _ ih =>
    simp only [Finset.sup_insert, id_eq, @IsMVFrame.sup_eq_mvSup _ _ instCL instMVF]
    change mvSup b.1 ((@Finset.sup _ _ instCL.toSemilatticeSup instCL.toOrderBot s id :
      mvSubalgebraOfIsMVType j hj) : A) = b.1 ⊔ s.sup Subtype.val
    rw [ih, ← IsMVFrame.sup_eq_mvSup]

/-- For any MV-type nucleus `j` on an MV-frame `A`, `j` sends compact elements of `A` to compact
elements of `mvSubalgebraOfIsMVType j hj`. -/
theorem isCompactElement_mvSubalgebraOfIsMVType_apply {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j) {a : A} (ha : IsCompactElement a) :
    IsCompactElement (⟨j a, mem_mvSubalgebraOfIsMVType.mpr (j.idempotent a)⟩ :
      mvSubalgebraOfIsMVType j hj) := by
  rw [← preorder_completeLattice_eq j hj]
  let instCL := (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice
  rw [@isCompactElement_iff_exists_le_sSup_of_le_sSup _ instCL]; intro T hle
  have hle' : j a ≤ sSup (Subtype.val '' T) :=
    coe_sSup_mvSubalgebraOfIsMVType j hj T ▸ (le_mvSubalgebraOfIsMVType_iff j hj _ _).mp hle
  obtain ⟨t, ht_sub, hat⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup a).mp ha _ (j.le_apply.trans hle')
  classical
  let t' : Finset (mvSubalgebraOfIsMVType j hj) :=
    t.preimage Subtype.val Subtype.val_injective.injOn
  refine ⟨t', fun b hb ↦ ?_, ?_⟩
  · obtain ⟨s, hsT, hse⟩ := ht_sub (Finset.mem_preimage.mp hb)
    exact Subtype.val_injective hse ▸ hsT
  · let sup_t' := @Finset.sup _ _ instCL.toSemilatticeSup instCL.toOrderBot t' id
    have ha_sup : a ≤ sup_t'.1 := hat.trans <| by
      rw [coe_finsetSup_mvSubalgebraOfIsMVType j hj t']; refine Finset.sup_le fun x hx ↦ ?_
      obtain ⟨s, _, rfl⟩ := ht_sub hx
      exact Finset.le_sup (f := Subtype.val) (Finset.mem_preimage.mpr hx)
    rw [le_mvSubalgebraOfIsMVType_iff j hj _ sup_t']
    exact (j.monotone ha_sup).trans_eq (mem_mvSubalgebraOfIsMVType.mp sup_t'.2)

private def mvSubApproxSet {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    (j : Nucleus A) (hj : IsMVTypeNucleus j) (x : mvSubalgebraOfIsMVType j hj) :
    Set (mvSubalgebraOfIsMVType j hj) :=
  (fun a : {z : A // IsCompactElement z ∧ z ≤ x.1} ↦
    ⟨j a.1, mem_mvSubalgebraOfIsMVType.mpr (j.idempotent a.1)⟩) '' Set.univ

private lemma image_val_mvSubApproxSet {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    (j : Nucleus A) (hj : IsMVTypeNucleus j) (x : mvSubalgebraOfIsMVType j hj) :
    Subtype.val '' mvSubApproxSet j hj x = j '' {z : A | IsCompactElement z ∧ z ≤ x.1} :=
  Set.ext fun _ ↦ ⟨by rintro ⟨_, ⟨a, _, rfl⟩, rfl⟩; exact ⟨a.1, a.2, rfl⟩,
    by rintro ⟨a, ha, rfl⟩; exact ⟨⟨j a, mem_mvSubalgebraOfIsMVType.mpr (j.idempotent a)⟩,
      ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩, rfl⟩⟩

/-- When `j` is an inductive nucleus of MV-type on an MV-frame `A`, the compact elements of the
sub-MV-frame `jA` are precisely the `j`-images of compact elements of `A` (`j(k(A)) = k(jA)`). -/
theorem image_isCompactElement_mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j) (hind : IsInductiveNucleus j) :
    Subtype.val '' {b : mvSubalgebraOfIsMVType j hj | IsCompactElement b} =
      j '' {a : A | IsCompactElement a} := by
  let instCL := (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨b, hb_comp, rfl⟩
    rw [← preorder_completeLattice_eq j hj] at hb_comp
    have hb_le :
        @LE.le _ instCL.toLE b (@SupSet.sSup _ instCL.toSupSet (mvSubApproxSet j hj b)) := by
      rw [le_mvSubalgebraOfIsMVType_iff j hj, coe_sSup_mvSubalgebraOfIsMVType j hj,
        image_val_mvSubApproxSet, ← isInductiveNucleus_iff.mp hind b.1,
        mem_mvSubalgebraOfIsMVType.mp b.2]
    obtain ⟨t, ht_sub, hbt⟩ := (@isCompactElement_iff_exists_le_sSup_of_le_sSup _ instCL b).mp
      hb_comp (mvSubApproxSet j hj b) hb_le
    classical
    choose g _ hg_eq using fun u : t ↦ ht_sub u.2
    let a₀ : A := t.attach.sup fun u ↦ (g u).1
    have ha₀_comp : IsCompactElement a₀ := by
      dsimp only [a₀]; induction t.attach using Finset.induction_on with
      | empty => exact IsCompactElement.bot
      | insert u s _ ih => rw [Finset.sup_insert]; exact (g u).2.1.sup ih
    refine ⟨a₀, ha₀_comp, le_antisymm
      ((j.monotone (Finset.sup_le fun u _ ↦ (g u).2.2)).trans_eq
        (mem_mvSubalgebraOfIsMVType.mp b.2)) ?_⟩
    have hbt' : b.1 ≤ t.sup Subtype.val :=
      coe_finsetSup_mvSubalgebraOfIsMVType j hj t ▸ (le_mvSubalgebraOfIsMVType_iff j hj _ _).mp hbt
    refine hbt'.trans (Finset.sup_le fun x hx ↦ ?_)
    rw [congrArg Subtype.val (hg_eq ⟨x, hx⟩).symm]
    exact j.monotone (Finset.le_sup (f := fun u ↦ (g u).1) (Finset.mem_attach t ⟨x, hx⟩))
  · rintro ⟨a, ha_comp, rfl⟩
    exact ⟨⟨j a, mem_mvSubalgebraOfIsMVType.mpr (j.idempotent a)⟩,
      isCompactElement_mvSubalgebraOfIsMVType_apply j hj ha_comp, rfl⟩

/-- If `A` is any MV-frame and `j : Nucleus A` is an inductive nucleus of MV-type, then its
fixed-point sub-MV-frame `mvSubalgebraOfIsMVType j hj` is an algebraic MV-frame
(`IsCompactlyGenerated`). -/
theorem isCompactlyGenerated_mvSubalgebraOfIsMVType {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (j : Nucleus A) (hj : IsMVTypeNucleus j) (hind : IsInductiveNucleus j) :
    IsCompactlyGenerated (mvSubalgebraOfIsMVType j hj) := by
  let instCL := (isCompleteSubalgebra_mvSubalgebraOfIsMVType j hj).completeLattice
  rw [← preorder_completeLattice_eq j hj]
  refine @IsCompactlyGenerated.mk (mvSubalgebraOfIsMVType j hj) instCL.toPreorder fun x ↦
    ⟨mvSubApproxSet j hj x, fun _ ⟨a, _, h⟩ ↦ h ▸ ?_, ?_⟩
  · rw [preorder_completeLattice_eq j hj]
    exact isCompactElement_mvSubalgebraOfIsMVType_apply j hj a.2.1
  · refine (@isLUB_iff_sSup_eq _ instCL.toCompleteSemilatticeSup _ x).mpr (Subtype.ext ?_)
    rw [coe_sSup_mvSubalgebraOfIsMVType j hj, image_val_mvSubApproxSet,
      ← isInductiveNucleus_iff.mp hind x.1, mem_mvSubalgebraOfIsMVType.mp x.2]

end Papers.arxiv_2405_03604
