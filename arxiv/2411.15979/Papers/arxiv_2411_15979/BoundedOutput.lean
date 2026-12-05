module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15979.Automata

/-!
# Representable Relations, Bounded-Output Terms, and Sufficient Conditions

This module formalizes Section 4 (`sec:relations`, `main.tex:1007–1085`) and Section 5.2
(`sec:bounded-output`, `main.tex:1356–1602`) of `arXiv:2411.15979v1` in `FreePreKA`, under
standard Lean axioms:

* The next-trace image operator `nextTraces` (`\Next_e`), its iterates `nextTracesIter`, bounded
  unions `nextTracesLt`, and finite trace-sum utilities `finsetSumOfS`.
* `RepresentableRel` (`def:representable-relation`, repaired with `finsetSumOfS Λ ≤ L` in the
  residue condition) and `RepresentableRelUnconstrained` (the original unconstrained condition,
  retained for counterexample analysis), together with `representable_star`
  (`lem:representable-star`) and `representable_star_finite` (`thm:representable-star-finite`).
* `HasBoundedOutput` (`def:bounded-output`), step finiteness `HasBoundedOutput.step_bound` and
  `HasBoundedOutput.finite_nextTraces` (`lem:step-finite`), closure under all pre-Kleene algebra
  operations (`lem:bounded-output-closure`), and bounded-output prefix expansion
  `expansion_of_boundedOutput` (`lem:expansion-bounded-output`).
* `IsPrefixFree` (`def:prefix-free`), the mismatch bound `mismatch_le` (`lem:mismatch`), and
  `representable_of_prefixFree_of_finiteState_of_boundedOutput` (`lem:representable-sufficient`).

## Main declarations

* `Papers.arxiv_2411_15979.nextTraces`, `Papers.arxiv_2411_15979.nextTracesIter`,
  `Papers.arxiv_2411_15979.nextTracesLt`, `Papers.arxiv_2411_15979.finsetSumOfS`:
  next-trace operators and finite trace sums.
* `Papers.arxiv_2411_15979.RepresentableRel`,
  `Papers.arxiv_2411_15979.RepresentableRelUnconstrained`,
  `Papers.arxiv_2411_15979.representable_star`,
  `Papers.arxiv_2411_15979.representable_star_finite`: representable relations and star
  iteration bounds.
* `Papers.arxiv_2411_15979.HasBoundedOutput`, `Papers.arxiv_2411_15979.hasBoundedOutput_zero`,
  `Papers.arxiv_2411_15979.hasBoundedOutput_one`, `Papers.arxiv_2411_15979.hasBoundedOutput_of`,
  `Papers.arxiv_2411_15979.HasBoundedOutput.add`,
  `Papers.arxiv_2411_15979.HasBoundedOutput.mul`,
  `Papers.arxiv_2411_15979.HasBoundedOutput.kstar`,
  `Papers.arxiv_2411_15979.expansion_of_boundedOutput`: bounded-output terms, closure, and
  expansion.
* `Papers.arxiv_2411_15979.IsPrefixFree`, `Papers.arxiv_2411_15979.mismatch_le`,
  `Papers.arxiv_2411_15979.representable_of_prefixFree_of_finiteState_of_boundedOutput`:
  prefix-free terms, mismatch bound, and representability criterion.

## Source correspondence

* `arXiv:2411.15979v1`, Section 4 (`\label{sec:relations}`, `main.tex:1007–1085`).
* `arXiv:2411.15979v1`, Section 5.2 (`\label{sec:bounded-output}`, `main.tex:1356–1602`).

## Formalization Notes

* In `arXiv:2411.15979v1`, Section 4 (`\label{def:representable-relation}`, `main.tex:1024–1025`),
  condition 4 states `Λ_r e ≤ Λ Next_e(Λ)_r + Σ^* Σ^{≠} ρ` for every finite `Λ`, omitting the
  assumption `Λ ≤ L`. The proof of `\label{lem:representable-sufficient}` (`main.tex:1564–1566`)
  uses prefix-freeness of `L` on `s ∈ Λ`, which requires `Λ ≤ L`; without `Λ ≤ L` the sufficient
  criterion fails when `s ∉ L` is a strict prefix of a trace in `L`. Here `RepresentableRel`
  restricts condition 4 to `finsetSumOfS Λ ≤ L` (matching the hypothesis of
  `\label{lem:representable-star}` and `\label{thm:representable-star-finite}`), while
  `RepresentableRelUnconstrained` records the original unconstrained wording.
-/

public section

namespace Papers.arxiv_2411_15979

open scoped Computability

universe u v

/-! ### Next-Trace Operators and Finite Trace-Sum Helpers -/

section NextTraces

private theorem finset_sum_mul_left' {ι α : Type*} [NonUnitalNonAssocSemiring α]
    (s : Finset ι) (a : α) (f : ι → α) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, mul_add, ih, Finset.sum_insert hi]

private theorem finset_sum_mul_right' {ι α : Type*} [NonUnitalNonAssocSemiring α]
    (s : Finset ι) (f : ι → α) (b : α) :
    (∑ i ∈ s, f i) * b = ∑ i ∈ s, f i * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_mul, ih, Finset.sum_insert hi]

private theorem preKleeneHom_map_finset_sum {α β ι : Type*} [PreKleeneAlgebra α]
    [PreKleeneAlgebra β] (f : α →ₚₖ β) (s : Finset ι) (g : ι → α) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, map_add, ih, Finset.sum_insert hi]

/-- Image `\Next_e(Λ)` of a set of traces `Λ` under the relation induced by `e`. -/
def nextTraces {X : CommSet.{u}} {Y : CommSet.{v}} (e : FreePreKA (X.oplus Y))
    (Λ : Set (TraceMonoid X)) : Set (TraceMonoid Y) :=
  { s' | ∃ s ∈ Λ, Relates e s s' }

theorem nextTraces_def {X : CommSet.{u}} {Y : CommSet.{v}} (e : FreePreKA (X.oplus Y))
    (Λ : Set (TraceMonoid X)) :
    nextTraces e Λ = { s' | ∃ s ∈ Λ, Relates e s s' } := by
  rfl

@[simp] theorem mem_nextTraces {X : CommSet.{u}} {Y : CommSet.{v}}
    {e : FreePreKA (X.oplus Y)} {Λ : Set (TraceMonoid X)} {s' : TraceMonoid Y} :
    s' ∈ nextTraces e Λ ↔ ∃ s ∈ Λ, Relates e s s' :=
  Iff.rfl

@[simp] theorem nextTraces_empty {X : CommSet.{u}} {Y : CommSet.{v}}
    (e : FreePreKA (X.oplus Y)) : nextTraces e ∅ = ∅ := by
  ext s'; simp

theorem nextTraces_singleton {X : CommSet.{u}} {Y : CommSet.{v}}
    (e : FreePreKA (X.oplus Y)) (s : TraceMonoid X) :
    nextTraces e {s} = { s' | Relates e s s' } := by
  ext s'; simp

theorem nextTraces_union {X : CommSet.{u}} {Y : CommSet.{v}}
    (e : FreePreKA (X.oplus Y)) (Λ₁ Λ₂ : Set (TraceMonoid X)) :
    nextTraces e (Λ₁ ∪ Λ₂) = nextTraces e Λ₁ ∪ nextTraces e Λ₂ := by
  ext s'
  simp only [mem_nextTraces, Set.mem_union]
  constructor
  · rintro ⟨s, hs₁ | hs₂, hrel⟩
    · exact Or.inl ⟨s, hs₁, hrel⟩
    · exact Or.inr ⟨s, hs₂, hrel⟩
  · rintro (⟨s, hs, hrel⟩ | ⟨s, hs, hrel⟩)
    · exact ⟨s, Or.inl hs, hrel⟩
    · exact ⟨s, Or.inr hs, hrel⟩

theorem nextTraces_biUnion {X : CommSet.{u}} {Y : CommSet.{v}} {ι : Type*}
    (e : FreePreKA (X.oplus Y)) (I : Set ι) (f : ι → Set (TraceMonoid X)) :
    nextTraces e (⋃ i ∈ I, f i) = ⋃ i ∈ I, nextTraces e (f i) := by
  ext s'
  simp only [mem_nextTraces, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨i, hi, hsi⟩, hrel⟩; exact ⟨i, hi, s, hsi, hrel⟩
  · rintro ⟨i, hi, s, hsi, hrel⟩; exact ⟨s, ⟨i, hi, hsi⟩, hrel⟩

theorem nextTraces_mono {X : CommSet.{u}} {Y : CommSet.{v}}
    (e : FreePreKA (X.oplus Y)) {Λ₁ Λ₂ : Set (TraceMonoid X)} (h : Λ₁ ⊆ Λ₂) :
    nextTraces e Λ₁ ⊆ nextTraces e Λ₂ :=
  fun _ ⟨s, hs, hrel⟩ ↦ ⟨s, h hs, hrel⟩

/-- `n`-fold iterate `\Next_e^n(Λ)` of `nextTraces e`. -/
def nextTracesIter {X : CommSet.{u}} (e : FreePreKA X.double) :
    ℕ → Set (TraceMonoid X) → Set (TraceMonoid X)
  | 0, Λ => Λ
  | n + 1, Λ => nextTraces e (nextTracesIter e n Λ)

@[simp] theorem nextTracesIter_zero {X : CommSet.{u}} (e : FreePreKA X.double)
    (Λ : Set (TraceMonoid X)) : nextTracesIter e 0 Λ = Λ := by
  rfl

@[simp] theorem nextTracesIter_succ {X : CommSet.{u}} (e : FreePreKA X.double) (n : ℕ)
    (Λ : Set (TraceMonoid X)) :
    nextTracesIter e (n + 1) Λ = nextTraces e (nextTracesIter e n Λ) := by
  rfl

theorem nextTracesIter_succ_left {X : CommSet.{u}} (e : FreePreKA X.double) (n : ℕ)
    (Λ : Set (TraceMonoid X)) :
    nextTracesIter e (n + 1) Λ = nextTracesIter e n (nextTraces e Λ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nextTracesIter_succ, ih, nextTracesIter_succ]

/-- Bounded union `\Next_e^{<n}(Λ) = ⋃ i < n, \Next_e^i(Λ)`. -/
def nextTracesLt {X : CommSet.{u}} (e : FreePreKA X.double) (n : ℕ)
    (Λ : Set (TraceMonoid X)) : Set (TraceMonoid X) :=
  ⋃ i < n, nextTracesIter e i Λ

theorem nextTracesLt_def {X : CommSet.{u}} (e : FreePreKA X.double) (n : ℕ)
    (Λ : Set (TraceMonoid X)) :
    nextTracesLt e n Λ = ⋃ i < n, nextTracesIter e i Λ := by
  rfl

@[simp] theorem mem_nextTracesLt {X : CommSet.{u}} {e : FreePreKA X.double} {n : ℕ}
    {Λ : Set (TraceMonoid X)} {s : TraceMonoid X} :
    s ∈ nextTracesLt e n Λ ↔ ∃ i < n, s ∈ nextTracesIter e i Λ := by
  simp [nextTracesLt]

@[simp] theorem nextTracesLt_zero {X : CommSet.{u}} (e : FreePreKA X.double)
    (Λ : Set (TraceMonoid X)) : nextTracesLt e 0 Λ = ∅ := by
  ext s; simp

theorem nextTracesLt_succ {X : CommSet.{u}} (e : FreePreKA X.double) (n : ℕ)
    (Λ : Set (TraceMonoid X)) :
    nextTracesLt e (n + 1) Λ = Λ ∪ nextTracesLt e n (nextTraces e Λ) := by
  ext s
  simp only [mem_nextTracesLt, Set.mem_union]
  constructor
  · rintro ⟨i, hi, hsi⟩
    cases i with
    | zero => exact Or.inl hsi
    | succ i =>
        rw [nextTracesIter_succ_left] at hsi
        exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, hsi⟩
  · rintro (hs | ⟨i, hi, hsi⟩)
    · exact ⟨0, Nat.zero_lt_succ n, hs⟩
    · refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      rwa [nextTracesIter_succ_left]

/-- Finite sum `∑ s ∈ Λ, FreePreKA.ofS s` representing a finite set of traces as a term. -/
def finsetSumOfS {X : CommSet.{u}} (Λ : Finset (TraceMonoid X)) : FreePreKA X :=
  ∑ s ∈ Λ, FreePreKA.ofS s

theorem finsetSumOfS_def {X : CommSet.{u}} (Λ : Finset (TraceMonoid X)) :
    finsetSumOfS Λ = ∑ s ∈ Λ, FreePreKA.ofS s := by
  rfl

@[simp] theorem finsetSumOfS_empty {X : CommSet.{u}} :
    finsetSumOfS (∅ : Finset (TraceMonoid X)) = 0 := by
  rw [finsetSumOfS_def, Finset.sum_empty]

@[simp] theorem finsetSumOfS_singleton {X : CommSet.{u}} (s : TraceMonoid X) :
    finsetSumOfS ({s} : Finset (TraceMonoid X)) = FreePreKA.ofS s := by
  rw [finsetSumOfS_def, Finset.sum_singleton]

theorem finsetSumOfS_le_iff {X : CommSet.{u}} {Λ : Finset (TraceMonoid X)} {e : FreePreKA X} :
    finsetSumOfS Λ ≤ e ↔ ∀ s ∈ Λ, FreePreKA.ofS s ≤ e := by
  rw [finsetSumOfS_def, finset_sum_le_iff]

theorem finsetSumOfS_mono {X : CommSet.{u}} {Λ₁ Λ₂ : Finset (TraceMonoid X)} (h : Λ₁ ⊆ Λ₂) :
    finsetSumOfS Λ₁ ≤ finsetSumOfS Λ₂ :=
  finsetSumOfS_le_iff.mpr fun _ hs ↦ le_finset_sum_of_mem (h hs)

theorem finsetSumOfS_union {X : CommSet.{u}} [DecidableEq (TraceMonoid X)]
    (Λ₁ Λ₂ : Finset (TraceMonoid X)) :
    finsetSumOfS (Λ₁ ∪ Λ₂) = finsetSumOfS Λ₁ + finsetSumOfS Λ₂ := by
  refine le_antisymm ?_ (sup_le (finsetSumOfS_mono Finset.subset_union_left)
    (finsetSumOfS_mono Finset.subset_union_right))
  refine finsetSumOfS_le_iff.mpr fun s hs ↦ ?_
  rcases Finset.mem_union.mp hs with hs₁ | hs₂
  · exact (le_finset_sum_of_mem hs₁).trans le_sup_left
  · exact (le_finset_sum_of_mem hs₂).trans le_sup_right

theorem finsetSumOfS_union_le {X : CommSet.{u}} [DecidableEq (TraceMonoid X)]
    (Λ₁ Λ₂ : Finset (TraceMonoid X)) :
    finsetSumOfS (Λ₁ ∪ Λ₂) ≤ finsetSumOfS Λ₁ + finsetSumOfS Λ₂ :=
  (finsetSumOfS_union Λ₁ Λ₂).le

theorem inlT_finsetSumOfS {X : CommSet.{u}} {Y : CommSet.{v}}
    (Λ : Finset (TraceMonoid X)) :
    (inlT (finsetSumOfS Λ) : FreePreKA (X.oplus Y)) = ∑ s ∈ Λ, inlT (FreePreKA.ofS s) := by
  rw [finsetSumOfS_def, preKleeneHom_map_finset_sum]

theorem inrT_finsetSumOfS {X : CommSet.{u}} {Y : CommSet.{v}}
    (Λ : Finset (TraceMonoid Y)) :
    (inrT (finsetSumOfS Λ) : FreePreKA (X.oplus Y)) = ∑ s ∈ Λ, inrT (FreePreKA.ofS s) := by
  rw [finsetSumOfS_def, preKleeneHom_map_finset_sum]

theorem diagT_finsetSumOfS {X : CommSet.{u}} (Λ : Finset (TraceMonoid X)) :
    diagT (finsetSumOfS Λ) = ∑ s ∈ Λ, diagT (FreePreKA.ofS s) := by
  rw [finsetSumOfS_def, preKleeneHom_map_finset_sum]

theorem one_le_diagT_allTrace (X : CommSet.{u}) [Fintype X] :
    (1 : FreePreKA X.double) ≤ diagT (allTrace X) := by
  have h1 : (1 : FreePreKA X) ≤ allTrace X := by
    rw [allTrace_def]; exact one_le_preKstar _
  simpa only [map_one] using diagT.mono h1

theorem diagT_ofS_mul_diagT_allTrace_le {X : CommSet.{u}} [Fintype X] (s : TraceMonoid X) :
    diagT (FreePreKA.ofS s) * diagT (allTrace X) ≤ diagT (allTrace X) := by
  rw [← map_mul]
  exact diagT.mono (mul_allTrace_le_allTrace_of_ofS s)

theorem finsetSumOfS_mul_diagT_allTrace_le {X : CommSet.{u}} [Fintype X]
    (Λ : Finset (TraceMonoid X)) :
    diagT (finsetSumOfS Λ) * diagT (allTrace X) ≤ diagT (allTrace X) := by
  rw [← map_mul, finsetSumOfS_def, finset_sum_mul_right']
  exact diagT.mono (finset_sum_le_iff.mpr fun s _ ↦ mul_allTrace_le_allTrace_of_ofS s)

theorem of_inr_mul_of_inl_le_neqTerm {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {x y : X} (hxy : x ≠ y) :
    FreePreKA.of (X := X.double) (Sum.inr x) * FreePreKA.of (X := X.double) (Sum.inl y) ≤
      neqTerm X := by
  let xR : X.double := Sum.inr x
  let yL : X.double := Sum.inl y
  have hcomm : X.double.comm xR yL := CommSet.oplus_comm_inr_inl x y
  have heq :
      FreePreKA.of (X := X.double) xR * FreePreKA.of (X := X.double) yL =
        FreePreKA.of (X := X.double) yL * FreePreKA.of (X := X.double) xR := by
    calc
      FreePreKA.of (X := X.double) xR * FreePreKA.of (X := X.double) yL
        = FreePreKA.ofS (TraceMonoid.of xR) * FreePreKA.ofS (TraceMonoid.of yL) := by
            rw [FreePreKA.ofS_of, FreePreKA.ofS_of]
      _ = FreePreKA.ofS (TraceMonoid.of xR * TraceMonoid.of yL) := (map_mul _ _ _).symm
      _ = FreePreKA.ofS (TraceMonoid.of yL * TraceMonoid.of xR) := by
            rw [TraceMonoid.of_comm hcomm]
      _ = FreePreKA.of (X := X.double) yL * FreePreKA.of (X := X.double) xR := by
            rw [map_mul, FreePreKA.ofS_of, FreePreKA.ofS_of]
  change FreePreKA.of (X := X.double) xR * FreePreKA.of (X := X.double) yL ≤ neqTerm X
  rw [heq]
  exact of_neq_le_neqTerm hxy.symm

end NextTraces

/-! ### Representable Relations (`def:representable-relation`, `lem:representable-star`) -/

section Representable

/-- A term `e : FreePreKA X.double` is a **representable relation** on `L : FreePreKA X`
(`def:representable-relation`, repaired with `finsetSumOfS Λ ≤ L` in condition 4). -/
def RepresentableRel {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    (L : FreePreKA X) (e : FreePreKA X.double) : Prop :=
  projLeftT e ≤ L ∧
    projRightT e ≤ L ∧
    (∀ Λ : Finset (TraceMonoid X), (nextTraces e (Λ : Set (TraceMonoid X))).Finite) ∧
    ∃ ρ : FreePreKA X.double,
      ∀ (Λ : Finset (TraceMonoid X))
        (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite),
        finsetSumOfS Λ ≤ L →
          inrT (finsetSumOfS Λ) * e ≤
            diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
              diagT (allTrace X) * neqTerm X * ρ

theorem representableRel_def {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    (L : FreePreKA X) (e : FreePreKA X.double) :
    RepresentableRel L e =
      (projLeftT e ≤ L ∧
        projRightT e ≤ L ∧
        (∀ Λ : Finset (TraceMonoid X), (nextTraces e (Λ : Set (TraceMonoid X))).Finite) ∧
        ∃ ρ : FreePreKA X.double,
          ∀ (Λ : Finset (TraceMonoid X))
            (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite),
            finsetSumOfS Λ ≤ L →
              inrT (finsetSumOfS Λ) * e ≤
                diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
                  diagT (allTrace X) * neqTerm X * ρ) := by
  rfl

theorem representableRel_iff {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} :
    RepresentableRel L e ↔
      projLeftT e ≤ L ∧
        projRightT e ≤ L ∧
        (∀ Λ : Finset (TraceMonoid X), (nextTraces e (Λ : Set (TraceMonoid X))).Finite) ∧
        ∃ ρ : FreePreKA X.double,
          ∀ (Λ : Finset (TraceMonoid X))
            (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite),
            finsetSumOfS Λ ≤ L →
              inrT (finsetSumOfS Λ) * e ≤
                diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
                  diagT (allTrace X) * neqTerm X * ρ :=
  Iff.rfl

/-- The original unconstrained wording of `def:representable-relation` (`main.tex:1024–1025`),
quantifying condition 4 over all finite `Λ` without `finsetSumOfS Λ ≤ L`. -/
def RepresentableRelUnconstrained {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    (L : FreePreKA X) (e : FreePreKA X.double) : Prop :=
  projLeftT e ≤ L ∧
    projRightT e ≤ L ∧
    (∀ Λ : Finset (TraceMonoid X), (nextTraces e (Λ : Set (TraceMonoid X))).Finite) ∧
    ∃ ρ : FreePreKA X.double,
      ∀ (Λ : Finset (TraceMonoid X))
        (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite),
          inrT (finsetSumOfS Λ) * e ≤
            diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
              diagT (allTrace X) * neqTerm X * ρ

theorem representableRelUnconstrained_def {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    (L : FreePreKA X) (e : FreePreKA X.double) :
    RepresentableRelUnconstrained L e =
      (projLeftT e ≤ L ∧
        projRightT e ≤ L ∧
        (∀ Λ : Finset (TraceMonoid X), (nextTraces e (Λ : Set (TraceMonoid X))).Finite) ∧
        ∃ ρ : FreePreKA X.double,
          ∀ (Λ : Finset (TraceMonoid X))
            (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite),
              inrT (finsetSumOfS Λ) * e ≤
                diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
                  diagT (allTrace X) * neqTerm X * ρ) := by
  rfl

theorem representableRelUnconstrained_iff {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} :
    RepresentableRelUnconstrained L e ↔
      projLeftT e ≤ L ∧
        projRightT e ≤ L ∧
        (∀ Λ : Finset (TraceMonoid X), (nextTraces e (Λ : Set (TraceMonoid X))).Finite) ∧
        ∃ ρ : FreePreKA X.double,
          ∀ (Λ : Finset (TraceMonoid X))
            (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite),
              inrT (finsetSumOfS Λ) * e ≤
                diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
                  diagT (allTrace X) * neqTerm X * ρ :=
  Iff.rfl

theorem RepresentableRelUnconstrained.toRepresentableRel {X : CommSet.{u}} [Fintype X]
    [DecidableEq X] {L : FreePreKA X} {e : FreePreKA X.double}
    (h : RepresentableRelUnconstrained L e) : RepresentableRel L e := by
  obtain ⟨hl, hr, hfin, ρ, hρ⟩ := h
  exact ⟨hl, hr, hfin, ρ, fun Λ hΛ _ ↦ hρ Λ hΛ⟩

theorem RepresentableRel.finite_nextTraces {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} (he : RepresentableRel L e)
    {Λ : Set (TraceMonoid X)} (hΛ : Λ.Finite) : (nextTraces e Λ).Finite := by
  have h := he.2.2.1 hΛ.toFinset
  rwa [Set.Finite.coe_toFinset] at h

theorem RepresentableRel.finite_nextTracesIter {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} (he : RepresentableRel L e)
    (n : ℕ) {Λ : Set (TraceMonoid X)} (hΛ : Λ.Finite) :
    (nextTracesIter e n Λ).Finite := by
  induction n with
  | zero => exact hΛ
  | succ n ih => exact he.finite_nextTraces ih

theorem RepresentableRel.finite_nextTracesLt {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} (he : RepresentableRel L e)
    (n : ℕ) {Λ : Set (TraceMonoid X)} (hΛ : Λ.Finite) :
    (nextTracesLt e n Λ).Finite := by
  rw [nextTracesLt_def]
  exact (Set.finite_lt_nat n).biUnion fun i _ ↦ he.finite_nextTracesIter i hΛ

theorem RepresentableRel.nextTraces_le {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} (he : RepresentableRel L e)
    (Λ : Finset (TraceMonoid X)) (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite) :
    finsetSumOfS hfin.toFinset ≤ L := by
  rw [finsetSumOfS_le_iff]
  intro s' hs'
  rw [Set.Finite.mem_toFinset, mem_nextTraces] at hs'
  obtain ⟨s, _, hrel⟩ := hs'
  have h2 := projRightT.mono (relates_iff.mp hrel)
  rw [projRightT_ofS, map_mul, projRightS_inlS, projRightS_inrS, one_mul] at h2
  exact h2.trans he.2.1

theorem RepresentableRel.nextTracesIter_le {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} (he : RepresentableRel L e)
    (n : ℕ) (Λ : Finset (TraceMonoid X)) (hΛ : finsetSumOfS Λ ≤ L)
    (hfin : (nextTracesIter e n (Λ : Set (TraceMonoid X))).Finite) :
    finsetSumOfS hfin.toFinset ≤ L := by
  cases n with
  | zero =>
      have heq : hfin.toFinset = Λ := by ext s; simp
      rwa [heq]
  | succ n =>
      have hfin' : (nextTracesIter e n (Λ : Set (TraceMonoid X))).Finite :=
        he.finite_nextTracesIter n Λ.finite_toSet
      have hfin1 : (nextTraces e (hfin'.toFinset : Set (TraceMonoid X))).Finite := by
        simpa [Set.Finite.coe_toFinset] using hfin
      have heq : hfin.toFinset = hfin1.toFinset := by
        ext s; simp [Set.Finite.coe_toFinset]
      rw [heq]
      exact he.nextTraces_le hfin'.toFinset hfin1

/-- **Iterated representability lemma (`lem:representable-star`)**: if `e` is a representable
relation on `L`, then there is a residue `ρ` such that for all `n : ℕ` and finite `Λ ≤ L`,
`Λ_r e∗ ≤ Σ∗ Next_e^{<n}(Λ)_r + Σ∗ Next_e^n(Λ)_r e∗ + Σ∗ Σ^{≠} ρ`. -/
theorem representable_star {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} (he : RepresentableRel L e) :
    ∃ ρ : FreePreKA X.double,
      ∀ (n : ℕ) (Λ : Finset (TraceMonoid X))
        (hfinLt : (nextTracesLt e n (Λ : Set (TraceMonoid X))).Finite)
        (hfinN : (nextTracesIter e n (Λ : Set (TraceMonoid X))).Finite),
        finsetSumOfS Λ ≤ L →
          inrT (finsetSumOfS Λ) * e∗ ≤
            diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
              diagT (allTrace X) * inrT (finsetSumOfS hfinN.toFinset) * e∗ +
              diagT (allTrace X) * neqTerm X * ρ := by
  classical
  obtain ⟨ρ', hρ'⟩ := he.2.2.2
  refine ⟨ρ' * e∗, fun n ↦ ?_⟩
  let ε : FreePreKA X.double := diagT (allTrace X) * neqTerm X * (ρ' * e∗)
  induction n with
  | zero =>
      intro Λ hfinLt hfinN _
      have heqN : hfinN.toFinset = Λ := by ext s; simp
      rw [heqN]
      calc
        inrT (finsetSumOfS Λ) * e∗
          = 1 * inrT (finsetSumOfS Λ) * e∗ := by rw [one_mul]
        _ ≤ diagT (allTrace X) * inrT (finsetSumOfS Λ) * e∗ :=
            mul_left_mono (mul_left_mono (one_le_diagT_allTrace X))
        _ ≤ diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
              diagT (allTrace X) * inrT (finsetSumOfS Λ) * e∗ := le_add_self
        _ ≤ diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
              diagT (allTrace X) * inrT (finsetSumOfS Λ) * e∗ + ε := le_self_add
  | succ n ih =>
      intro Λ hfinLt hfinN hΛ
      have hfin1 : (nextTraces e (Λ : Set (TraceMonoid X))).Finite := he.2.2.1 Λ
      let Λ' : Finset (TraceMonoid X) := hfin1.toFinset
      have hΛ'_coe : (Λ' : Set (TraceMonoid X)) = nextTraces e (Λ : Set (TraceMonoid X)) :=
        Set.Finite.coe_toFinset hfin1
      have hΛ'_le : finsetSumOfS Λ' ≤ L := he.nextTraces_le Λ hfin1
      have hfinLt' : (nextTracesLt e n (Λ' : Set (TraceMonoid X))).Finite :=
        he.finite_nextTracesLt n Λ'.finite_toSet
      have hfinN' : (nextTracesIter e n (Λ' : Set (TraceMonoid X))).Finite :=
        he.finite_nextTracesIter n Λ'.finite_toSet
      have heqN : hfinN'.toFinset = hfinN.toFinset := by
        ext s
        simp only [Set.Finite.mem_toFinset, hΛ'_coe, nextTracesIter_succ_left]
      have heqLt : hfinLt.toFinset = Λ ∪ hfinLt'.toFinset := by
        ext s
        simp only [Set.Finite.mem_toFinset, Finset.mem_union, nextTracesLt_succ, Set.mem_union,
          Finset.mem_coe, hΛ'_coe]
      have hih := ih Λ' hfinLt' hfinN' hΛ'_le
      have hstep : inrT (finsetSumOfS Λ) * e * e∗ ≤
          diagT (finsetSumOfS Λ) * (inrT (finsetSumOfS Λ') * e∗) + ε := by
        calc
          inrT (finsetSumOfS Λ) * e * e∗
            ≤ (diagT (finsetSumOfS Λ) * inrT (finsetSumOfS Λ') +
                diagT (allTrace X) * neqTerm X * ρ') * e∗ :=
              mul_left_mono (hρ' Λ hfin1 hΛ)
          _ = diagT (finsetSumOfS Λ) * (inrT (finsetSumOfS Λ') * e∗) + ε := by
              rw [add_mul, mul_assoc, mul_assoc]
      have habs₁ :
          diagT (finsetSumOfS Λ) * (diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset)) ≤
            diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset) := by
        rw [← mul_assoc]
        exact mul_left_mono (finsetSumOfS_mul_diagT_allTrace_le Λ)
      have habs₂ :
          diagT (finsetSumOfS Λ) *
              (diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗) ≤
            diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗ := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_left_mono (mul_left_mono (finsetSumOfS_mul_diagT_allTrace_le Λ))
      have habs₃ : diagT (finsetSumOfS Λ) * ε ≤ ε := by
        dsimp only [ε]
        calc
          diagT (finsetSumOfS Λ) * (diagT (allTrace X) * neqTerm X * (ρ' * e∗))
            = (diagT (finsetSumOfS Λ) * diagT (allTrace X)) * neqTerm X * (ρ' * e∗) := by
                simp only [mul_assoc]
          _ ≤ diagT (allTrace X) * neqTerm X * (ρ' * e∗) :=
                mul_left_mono (mul_left_mono (finsetSumOfS_mul_diagT_allTrace_le Λ))
      have hfirst : inrT (finsetSumOfS Λ) ≤ diagT (allTrace X) * inrT (finsetSumOfS Λ) := by
        calc
          inrT (finsetSumOfS Λ) = 1 * inrT (finsetSumOfS Λ) := (one_mul _).symm
          _ ≤ diagT (allTrace X) * inrT (finsetSumOfS Λ) :=
              mul_left_mono (one_le_diagT_allTrace X)
      have hlt_sum :
          diagT (allTrace X) * inrT (finsetSumOfS Λ) +
              diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset) =
            diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) := by
        rw [heqLt, finsetSumOfS_union, map_add, mul_add]
      calc
        inrT (finsetSumOfS Λ) * e∗
          = inrT (finsetSumOfS Λ) * (1 + e * e∗) := by
              nth_rw 1 [preKstar_eq_one_add_mul e]
        _ = inrT (finsetSumOfS Λ) + inrT (finsetSumOfS Λ) * e * e∗ := by
            rw [mul_add, mul_one, mul_assoc]
        _ ≤ inrT (finsetSumOfS Λ) +
              (diagT (finsetSumOfS Λ) * (inrT (finsetSumOfS Λ') * e∗) + ε) :=
            add_le_add le_rfl hstep
        _ ≤ inrT (finsetSumOfS Λ) +
              (diagT (finsetSumOfS Λ) *
                (diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset) +
                  diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗ + ε) + ε) :=
            add_le_add le_rfl (add_le_add (mul_right_mono hih) le_rfl)
        _ = inrT (finsetSumOfS Λ) +
              ((diagT (finsetSumOfS Λ) *
                  (diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset)) +
                diagT (finsetSumOfS Λ) *
                  (diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗)) +
                (diagT (finsetSumOfS Λ) * ε + ε)) := by
            rw [mul_add, mul_add, add_assoc]
        _ ≤ diagT (allTrace X) * inrT (finsetSumOfS Λ) +
              ((diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset) +
                diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗) + (ε + ε)) :=
            add_le_add hfirst (add_le_add (add_le_add habs₁ habs₂) (add_le_add habs₃ le_rfl))
        _ = (diagT (allTrace X) * inrT (finsetSumOfS Λ) +
              diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset)) +
              diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗ + ε := by
            rw [add_idem, ← add_assoc, ← add_assoc]
        _ = diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
              diagT (allTrace X) * inrT (finsetSumOfS hfinN.toFinset) * e∗ + ε := by
            rw [hlt_sum, heqN]

/-- **Terminating representability theorem (`thm:representable-star-finite`)**: if `e` is a
representable relation on `L` and `\Next_e^n(Λ) = ∅` for finite `Λ ≤ L`, then
`Λ_r e∗ ≤ Σ∗ Next_e^{<n}(Λ)_r + Σ∗ Σ^{≠} ρ`. -/
theorem representable_star_finite {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e : FreePreKA X.double} (he : RepresentableRel L e) :
    ∃ ρ : FreePreKA X.double,
      ∀ (n : ℕ) (Λ : Finset (TraceMonoid X))
        (hfinLt : (nextTracesLt e n (Λ : Set (TraceMonoid X))).Finite),
        finsetSumOfS Λ ≤ L →
        nextTracesIter e n (Λ : Set (TraceMonoid X)) = ∅ →
          inrT (finsetSumOfS Λ) * e∗ ≤
            diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
              diagT (allTrace X) * neqTerm X * ρ := by
  obtain ⟨ρ, hρ⟩ := representable_star he
  refine ⟨ρ, fun n Λ hfinLt hΛ hempty ↦ ?_⟩
  have hfinN : (nextTracesIter e n (Λ : Set (TraceMonoid X))).Finite := by
    rw [hempty]; exact Set.finite_empty
  have hbound := hρ n Λ hfinLt hfinN hΛ
  have hemptyFin : hfinN.toFinset = ∅ := by
    ext s; simp [hempty]
  rw [hemptyFin, finsetSumOfS_empty, map_zero, mul_zero, zero_mul, add_zero] at hbound
  exact hbound

end Representable

/-! ### Bounded-Output Terms, Closure, and Expansion (`sec:bounded-output`) -/

section BoundedOutput

/-- A term `e : FreePreKA (X.oplus Y)` has **bounded output** (`def:bounded-output`) if there is
a fanout `k : ℕ` with `|π_r(s)| ≤ (|π_l(s)| + 1) * k` for every trace `ofS s ≤ e`. -/
def HasBoundedOutput {X : CommSet.{u}} {Y : CommSet.{v}} (e : FreePreKA (X.oplus Y)) : Prop :=
  ∃ k : ℕ, ∀ s : TraceMonoid (X.oplus Y),
    FreePreKA.ofS s ≤ e →
      TraceMonoid.wordLength (projRightS s) ≤
        (TraceMonoid.wordLength (projLeftS s) + 1) * k

theorem hasBoundedOutput_def {X : CommSet.{u}} {Y : CommSet.{v}} (e : FreePreKA (X.oplus Y)) :
    HasBoundedOutput e =
      (∃ k : ℕ, ∀ s : TraceMonoid (X.oplus Y),
        FreePreKA.ofS s ≤ e →
          TraceMonoid.wordLength (projRightS s) ≤
            (TraceMonoid.wordLength (projLeftS s) + 1) * k) := by
  rfl

theorem hasBoundedOutput_iff {X : CommSet.{u}} {Y : CommSet.{v}} {e : FreePreKA (X.oplus Y)} :
    HasBoundedOutput e ↔
      ∃ k : ℕ, ∀ s : TraceMonoid (X.oplus Y),
        FreePreKA.ofS s ≤ e →
          TraceMonoid.wordLength (projRightS s) ≤
            (TraceMonoid.wordLength (projLeftS s) + 1) * k :=
  Iff.rfl

/-- Output-length bound for `nextTraces` of a bounded-output term (`lem:step-finite`). -/
theorem HasBoundedOutput.step_bound {X : CommSet.{u}} {Y : CommSet.{v}}
    {e : FreePreKA (X.oplus Y)} {k : ℕ}
    (hk : ∀ s : TraceMonoid (X.oplus Y), FreePreKA.ofS s ≤ e →
      TraceMonoid.wordLength (projRightS s) ≤
        (TraceMonoid.wordLength (projLeftS s) + 1) * k)
    {Λ : Finset (TraceMonoid X)} {s : TraceMonoid Y}
    (hs : s ∈ nextTraces e (Λ : Set (TraceMonoid X))) :
    TraceMonoid.wordLength s ≤ (Λ.sup TraceMonoid.wordLength + 1) * k := by
  obtain ⟨s', hs', hrel⟩ := hs
  have hb := hk (inlS s' * inrS s) (relates_iff.mp hrel)
  simp only [map_mul, projRightS_inlS, projRightS_inrS, one_mul,
    projLeftS_inlS, projLeftS_inrS, mul_one] at hb
  have hm : TraceMonoid.wordLength s' ≤ Λ.sup TraceMonoid.wordLength :=
    Finset.le_sup (f := TraceMonoid.wordLength) hs'
  exact hb.trans (Nat.mul_le_mul_right k (Nat.add_le_add_right hm 1))

/-- Finiteness of `nextTraces e Λ` for finite `Y`, finite `Λ`, and bounded-output `e`
(`lem:step-finite`). -/
theorem HasBoundedOutput.finite_nextTraces {X : CommSet.{u}} {Y : CommSet.{v}} [Finite Y]
    {e : FreePreKA (X.oplus Y)} (he : HasBoundedOutput e)
    {Λ : Set (TraceMonoid X)} (hΛ : Λ.Finite) :
    (nextTraces e Λ).Finite := by
  obtain ⟨k, hk⟩ := he
  let m := hΛ.toFinset.sup TraceMonoid.wordLength
  refine (TraceMonoid.finite_setOf_wordLength_lt (X := Y) ((m + 1) * k + 1)).subset fun s hs ↦ ?_
  have hs' : s ∈ nextTraces e (hΛ.toFinset : Set (TraceMonoid X)) := by
    rwa [Set.Finite.coe_toFinset]
  exact Nat.lt_succ_of_le (HasBoundedOutput.step_bound hk hs')

/-- `0` has bounded output (`lem:bounded-output-closure`). -/
@[simp] theorem hasBoundedOutput_zero {X : CommSet.{u}} {Y : CommSet.{v}} :
    HasBoundedOutput (0 : FreePreKA (X.oplus Y)) := by
  refine ⟨0, fun s hs ↦ ?_⟩
  have hmem := ofS_le_iff_mem_langHom.mp hs
  rw [map_zero] at hmem
  exact (RegMonoidLang.notMem_zero s hmem).elim

/-- `1` has bounded output (`lem:bounded-output-closure`). -/
@[simp] theorem hasBoundedOutput_one {X : CommSet.{u}} {Y : CommSet.{v}} :
    HasBoundedOutput (1 : FreePreKA (X.oplus Y)) := by
  refine ⟨0, fun s hs ↦ ?_⟩
  have hmem := ofS_le_iff_mem_langHom.mp hs
  rw [map_one, RegMonoidLang.mem_one] at hmem
  simp [hmem]

/-- Every generator `FreePreKA.of a` has bounded output (`lem:bounded-output-closure`). -/
@[simp] theorem hasBoundedOutput_of {X : CommSet.{u}} {Y : CommSet.{v}} (a : X.oplus Y) :
    HasBoundedOutput (FreePreKA.of a) := by
  refine ⟨1, fun s hs ↦ ?_⟩
  have hmem := ofS_le_iff_mem_langHom.mp hs
  rw [langHom_of, RegLang.mem_of] at hmem
  subst hmem
  cases a with
  | inl x => simp
  | inr y => simp

/-- Bounded-output terms are closed under `+` (`lem:bounded-output-closure`). -/
theorem HasBoundedOutput.add {X : CommSet.{u}} {Y : CommSet.{v}}
    {e₁ e₂ : FreePreKA (X.oplus Y)}
    (h₁ : HasBoundedOutput e₁) (h₂ : HasBoundedOutput e₂) :
    HasBoundedOutput (e₁ + e₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine ⟨max k₁ k₂, fun s hs ↦ ?_⟩
  have hmem := ofS_le_iff_mem_langHom.mp hs
  rw [map_add, RegMonoidLang.mem_add] at hmem
  rcases hmem with hmem₁ | hmem₂
  · exact (hk₁ s (ofS_le_iff_mem_langHom.mpr hmem₁)).trans
      (Nat.mul_le_mul_left _ (le_max_left k₁ k₂))
  · exact (hk₂ s (ofS_le_iff_mem_langHom.mpr hmem₂)).trans
      (Nat.mul_le_mul_left _ (le_max_right k₁ k₂))

/-- Bounded-output terms are closed under `*` (`lem:bounded-output-closure`). -/
theorem HasBoundedOutput.mul {X : CommSet.{u}} {Y : CommSet.{v}}
    {e₁ e₂ : FreePreKA (X.oplus Y)}
    (h₁ : HasBoundedOutput e₁) (h₂ : HasBoundedOutput e₂) :
    HasBoundedOutput (e₁ * e₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  let k := max k₁ k₂
  refine ⟨2 * k, fun s hs ↦ ?_⟩
  have hmem := ofS_le_iff_mem_langHom.mp hs
  rw [map_mul, RegMonoidLang.mem_mul] at hmem
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hmem
  have hb₁ := (hk₁ s₁ (ofS_le_iff_mem_langHom.mpr hs₁)).trans
    (Nat.mul_le_mul_left _ (le_max_left k₁ k₂))
  have hb₂ := (hk₂ s₂ (ofS_le_iff_mem_langHom.mpr hs₂)).trans
    (Nat.mul_le_mul_left _ (le_max_right k₁ k₂))
  rw [map_mul, map_mul, TraceMonoid.wordLength_mul, TraceMonoid.wordLength_mul]
  have hsum :
      (TraceMonoid.wordLength (projLeftS s₁) + 1) * k +
          (TraceMonoid.wordLength (projLeftS s₂) + 1) * k =
        (TraceMonoid.wordLength (projLeftS s₁) +
          TraceMonoid.wordLength (projLeftS s₂) + 2) * k := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have h2 :
      TraceMonoid.wordLength (projLeftS s₁) + TraceMonoid.wordLength (projLeftS s₂) + 2 ≤
        (TraceMonoid.wordLength (projLeftS s₁) +
          TraceMonoid.wordLength (projLeftS s₂) + 1) * 2 := by
    omega
  calc
    TraceMonoid.wordLength (projRightS s₁) + TraceMonoid.wordLength (projRightS s₂)
      ≤ (TraceMonoid.wordLength (projLeftS s₁) + 1) * k +
          (TraceMonoid.wordLength (projLeftS s₂) + 1) * k := Nat.add_le_add hb₁ hb₂
    _ = (TraceMonoid.wordLength (projLeftS s₁) +
          TraceMonoid.wordLength (projLeftS s₂) + 2) * k := hsum
    _ ≤ ((TraceMonoid.wordLength (projLeftS s₁) +
          TraceMonoid.wordLength (projLeftS s₂) + 1) * 2) * k := Nat.mul_le_mul_right k h2
    _ = (TraceMonoid.wordLength (projLeftS s₁) +
          TraceMonoid.wordLength (projLeftS s₂) + 1) * (2 * k) := mul_assoc _ _ _

/-- Bounded-output terms with non-empty left projections (`|π_l(s)| ≥ 1` for all `s ≤ e`) are
closed under Kleene star (`lem:bounded-output-closure`). -/
theorem HasBoundedOutput.kstar {X : CommSet.{u}} {Y : CommSet.{v}}
    {e : FreePreKA (X.oplus Y)} (h : HasBoundedOutput e)
    (hpos : ∀ s : TraceMonoid (X.oplus Y), FreePreKA.ofS s ≤ e →
      1 ≤ TraceMonoid.wordLength (projLeftS s)) :
    HasBoundedOutput (e∗) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨2 * k, fun s hs ↦ ?_⟩
  have hmem := ofS_le_iff_mem_langHom.mp hs
  rw [langHom.map_kstar, RegMonoidLang.mem_kstar] at hmem
  obtain ⟨n, hsn⟩ := hmem
  have hpow : ∀ (m : ℕ) (t : TraceMonoid (X.oplus Y)),
      t ∈ (langHom e) ^ m →
        TraceMonoid.wordLength (projRightS t) ≤ TraceMonoid.wordLength (projLeftS t) * (2 * k) := by
    intro m
    induction m with
    | zero =>
        intro t ht
        rw [pow_zero, RegMonoidLang.mem_one] at ht
        simp [ht]
    | succ m ih =>
        intro t ht
        rw [pow_succ, RegMonoidLang.mem_mul] at ht
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
        have h₁ := ih t₁ ht₁
        have hle₂ : FreePreKA.ofS t₂ ≤ e := ofS_le_iff_mem_langHom.mpr ht₂
        have hb₂ := hk t₂ hle₂
        have hp₂ := hpos t₂ hle₂
        have h₂ : TraceMonoid.wordLength (projRightS t₂) ≤
            TraceMonoid.wordLength (projLeftS t₂) * (2 * k) := by
          have hstep : TraceMonoid.wordLength (projLeftS t₂) + 1 ≤
              TraceMonoid.wordLength (projLeftS t₂) * 2 := by omega
          calc
            TraceMonoid.wordLength (projRightS t₂)
              ≤ (TraceMonoid.wordLength (projLeftS t₂) + 1) * k := hb₂
            _ ≤ (TraceMonoid.wordLength (projLeftS t₂) * 2) * k := Nat.mul_le_mul_right k hstep
            _ = TraceMonoid.wordLength (projLeftS t₂) * (2 * k) := mul_assoc _ _ _
        rw [map_mul, map_mul, TraceMonoid.wordLength_mul, TraceMonoid.wordLength_mul, Nat.add_mul]
        exact Nat.add_le_add h₁ h₂
  exact (hpow n s hsn).trans (Nat.mul_le_mul_right (2 * k) (Nat.le_succ _))

/-- **Bounded-output expansion lemma (`lem:expansion-bounded-output`)**: for a bounded-output
state `e` of a `FiniteAutomaton A`, there is a fanout `k` such that every depth-`n` prefix
expansion restricts the exact-length sum to prefixes satisfying `|π_r(s)| ≤ (|π_l(s)| + 1) * k`. -/
theorem expansion_of_boundedOutput {X : CommSet.{u}}
    [Fintype X.double]
    (A : FiniteAutomaton X.double) {e : FreePreKA X.double}
    (he : e ∈ A.states) (hb : HasBoundedOutput e) :
    ∃ k : ℕ,
      (∀ s : TraceMonoid X.double, FreePreKA.ofS s ≤ e →
        TraceMonoid.wordLength (projRightS s) ≤
          (TraceMonoid.wordLength (projLeftS s) + 1) * k) ∧
      ∀ n : ℕ, ∃ res : TraceMonoid X.double → FreePreKA X.double,
        (∀ s : TraceMonoid X.double, res s ∈ A.states) ∧
          e = (∑ s ∈ traceFinsetLeLt e n, FreePreKA.ofS s) +
            ∑ s ∈ (traceFinsetExact X.double n).filter
              (fun s ↦ TraceMonoid.wordLength (projRightS s) ≤
                (TraceMonoid.wordLength (projLeftS s) + 1) * k),
              FreePreKA.ofS s * res s := by
  classical
  obtain ⟨k₀, hk₀⟩ := hb
  let wLen : FreePreKA X.double → ℕ := fun a ↦
    if ha : a ≠ 0 then
      TraceMonoid.wordLength (projLeftS (exists_ofS_le_of_ne_zero ha).choose)
    else 0
  let m : ℕ := A.states.sup wLen
  let k : ℕ := (m + 1) * k₀
  refine ⟨k, fun s hs ↦ ?_, fun n ↦ ?_⟩
  · have hle : k₀ ≤ k := Nat.le_mul_of_pos_left k₀ (Nat.succ_pos m)
    exact (hk₀ s hs).trans (Nat.mul_le_mul_left _ hle)
  · obtain ⟨res, hres_mem, hdecomp⟩ := expansion_of_finiteAutomaton A he n
    refine ⟨res, hres_mem, ?_⟩
    let p : TraceMonoid X.double → Prop := fun s ↦
      TraceMonoid.wordLength (projRightS s) ≤ (TraceMonoid.wordLength (projLeftS s) + 1) * k
    have hzero :
        (∑ s ∈ (traceFinsetExact X.double n).filter (fun s ↦ ¬ p s),
          FreePreKA.ofS s * res s) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      by_cases hne : res s = 0
      · rw [hne, mul_zero]
      · exfalso
        let w : TraceMonoid X.double := (exists_ofS_le_of_ne_zero hne).choose
        have hw : FreePreKA.ofS w ≤ res s := (exists_ofS_le_of_ne_zero hne).choose_spec
        have hwm : TraceMonoid.wordLength (projLeftS w) ≤ m := by
          have h1 : wLen (res s) ≤ m := Finset.le_sup (f := wLen) (hres_mem s)
          simpa [wLen, hne, w] using h1
        have hsw_le : FreePreKA.ofS (s * w) ≤ e := by
          calc
            FreePreKA.ofS (s * w)
              = FreePreKA.ofS s * FreePreKA.ofS w := map_mul FreePreKA.ofS s w
            _ ≤ FreePreKA.ofS s * res s := mul_right_mono hw
            _ ≤ ∑ t ∈ traceFinsetExact X.double n, FreePreKA.ofS t * res t :=
                le_finset_sum_of_mem (f := fun t ↦ FreePreKA.ofS t * res t) hs.1
            _ ≤ (∑ t ∈ traceFinsetLeLt e n, FreePreKA.ofS t) +
                  ∑ t ∈ traceFinsetExact X.double n, FreePreKA.ofS t * res t := le_add_self
            _ = e := hdecomp.symm
        have hbd := hk₀ (s * w) hsw_le
        rw [map_mul, map_mul, TraceMonoid.wordLength_mul, TraceMonoid.wordLength_mul] at hbd
        have hlin : TraceMonoid.wordLength (projLeftS s) + m + 1 ≤
            (TraceMonoid.wordLength (projLeftS s) + 1) * (m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one]; omega
        have hps : p s := by
          dsimp only [p, k]
          calc
            TraceMonoid.wordLength (projRightS s)
              ≤ TraceMonoid.wordLength (projRightS s) +
                  TraceMonoid.wordLength (projRightS w) := Nat.le_add_right _ _
            _ ≤ (TraceMonoid.wordLength (projLeftS s) +
                  TraceMonoid.wordLength (projLeftS w) + 1) * k₀ := hbd
            _ ≤ (TraceMonoid.wordLength (projLeftS s) + m + 1) * k₀ :=
                Nat.mul_le_mul_right k₀ (by omega)
            _ ≤ ((TraceMonoid.wordLength (projLeftS s) + 1) * (m + 1)) * k₀ :=
                Nat.mul_le_mul_right k₀ hlin
            _ = (TraceMonoid.wordLength (projLeftS s) + 1) * ((m + 1) * k₀) := mul_assoc _ _ _
        exact hs.2 hps
    calc
      e = (∑ s ∈ traceFinsetLeLt e n, FreePreKA.ofS s) +
            ∑ s ∈ traceFinsetExact X.double n, FreePreKA.ofS s * res s := hdecomp
      _ = (∑ s ∈ traceFinsetLeLt e n, FreePreKA.ofS s) +
            ((∑ s ∈ (traceFinsetExact X.double n).filter p, FreePreKA.ofS s * res s) +
              ∑ s ∈ (traceFinsetExact X.double n).filter (fun s ↦ ¬ p s),
                FreePreKA.ofS s * res s) := by
          rw [Finset.sum_filter_add_sum_filter_not]
      _ = (∑ s ∈ traceFinsetLeLt e n, FreePreKA.ofS s) +
            ∑ s ∈ (traceFinsetExact X.double n).filter p, FreePreKA.ofS s * res s := by
          rw [hzero, add_zero]

end BoundedOutput

/-! ### Prefix-Free Terms, Mismatch Lemma, and Sufficient Condition -/

section PrefixFreeAndSufficient

/-- A term `L : FreePreKA X` is **prefix-free** (`def:prefix-free`) if no trace `s₁ ≤ L` is a
strict prefix of another trace `s₂ ≤ L`. -/
def IsPrefixFree {X : CommSet.{u}} (L : FreePreKA X) : Prop :=
  ∀ s₁ s₂ : TraceMonoid X, FreePreKA.ofS s₁ ≤ L → FreePreKA.ofS s₂ ≤ L →
    IsTracePrefix s₁ s₂ → s₁ = s₂

theorem isPrefixFree_def {X : CommSet.{u}} (L : FreePreKA X) :
    IsPrefixFree L =
      (∀ s₁ s₂ : TraceMonoid X, FreePreKA.ofS s₁ ≤ L → FreePreKA.ofS s₂ ≤ L →
        IsTracePrefix s₁ s₂ → s₁ = s₂) := by
  rfl

theorem isPrefixFree_iff {X : CommSet.{u}} {L : FreePreKA X} :
    IsPrefixFree L ↔
      ∀ s₁ s₂ : TraceMonoid X, FreePreKA.ofS s₁ ≤ L → FreePreKA.ofS s₂ ≤ L →
        IsTracePrefix s₁ s₂ → s₁ = s₂ :=
  Iff.rfl

private theorem mismatch_of_decomp_mul_allTrace_le {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    [Fintype X.double]
    {s s' s₀ s₁ s₁' : TraceMonoid X} {x x' : X}
    (hneq : x ≠ x') (hs : s = s₀ * TraceMonoid.of x * s₁)
    (hs' : s' = s₀ * TraceMonoid.of x' * s₁') :
    inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS s') * allTrace X.double ≤
      diagT (allTrace X) * neqTerm X * allTrace X.double := by
  have hfactor :
      inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS s') =
        diagT (FreePreKA.ofS s₀) *
          (FreePreKA.of (X := X.double) (Sum.inl x') * FreePreKA.of (X := X.double) (Sum.inr x)) *
          FreePreKA.ofS (inrS s₁ * inlS s₁') := by
    rw [hs, hs', inrT_ofS, inlT_ofS, ← map_mul]
    let x'L : X.double := Sum.inl x'
    let xR : X.double := Sum.inr x
    have htrace :
        inrS (s₀ * TraceMonoid.of x * s₁) * inlS (s₀ * TraceMonoid.of x' * s₁') =
          diagS s₀ * (TraceMonoid.of x'L * TraceMonoid.of xR) * (inrS s₁ * inlS s₁') := by
      simp only [map_mul, diagS_eq_inlS_mul_inrS]
      have hperm1 :
          (inrS (Y := X) s₀ * inrS (Y := X) (TraceMonoid.of x) * inrS (Y := X) s₁) *
              (inlS (X := X) s₀ * inlS (X := X) (TraceMonoid.of x') * inlS (X := X) s₁') =
            (inrS (Y := X) s₀ * inlS (X := X) s₀) *
              (inrS (Y := X) (TraceMonoid.of x) * inlS (X := X) (TraceMonoid.of x')) *
              (inrS (Y := X) s₁ * inlS (X := X) s₁') := by
        calc
          (inrS (Y := X) s₀ * inrS (Y := X) (TraceMonoid.of x) * inrS (Y := X) s₁) *
              (inlS (X := X) s₀ * inlS (X := X) (TraceMonoid.of x') * inlS (X := X) s₁')
            = inrS s₀ * inrS (TraceMonoid.of x) *
                (inrS s₁ * (inlS s₀ * inlS (TraceMonoid.of x'))) * inlS s₁' := by
                simp only [mul_assoc]
          _ = inrS s₀ * inrS (TraceMonoid.of x) *
                ((inlS s₀ * inlS (TraceMonoid.of x')) * inrS s₁) * inlS s₁' := by
                rw [← map_mul (inlS (X := X)), ← inlS_mul_inrS_comm, map_mul (inlS (X := X))]
          _ = inrS s₀ * (inrS (TraceMonoid.of x) * inlS s₀) *
                inlS (TraceMonoid.of x') * (inrS s₁ * inlS s₁') := by
                simp only [mul_assoc]
          _ = inrS s₀ * (inlS s₀ * inrS (TraceMonoid.of x)) *
                inlS (TraceMonoid.of x') * (inrS s₁ * inlS s₁') := by
                rw [← inlS_mul_inrS_comm]
          _ = (inrS s₀ * inlS s₀) *
                (inrS (TraceMonoid.of x) * inlS (TraceMonoid.of x')) *
                (inrS s₁ * inlS s₁') := by
                simp only [mul_assoc]
      rw [hperm1, ← inlS_mul_inrS_comm s₀ s₀]
      have hx :
          inrS (Y := X) (TraceMonoid.of x) * inlS (X := X) (TraceMonoid.of x') =
            TraceMonoid.of x'L * TraceMonoid.of xR := by
        rw [← inlS_mul_inrS_comm, inlS_of, inrS_of]
      rw [hx]
    change FreePreKA.ofS (inrS (s₀ * TraceMonoid.of x * s₁) * inlS (s₀ * TraceMonoid.of x' * s₁')) =
      diagT (FreePreKA.ofS s₀) *
        (FreePreKA.of (X := X.double) x'L * FreePreKA.of (X := X.double) xR) *
        FreePreKA.ofS (inrS s₁ * inlS s₁')
    rw [htrace, map_mul (FreePreKA.ofS (X := X.double)), map_mul (FreePreKA.ofS (X := X.double)),
      map_mul (FreePreKA.ofS (X := X.double)), FreePreKA.ofS_of, FreePreKA.ofS_of, diagT_ofS]
  rw [hfactor, mul_assoc]
  exact mul_le_mul'
    (mul_le_mul' (diagT.mono (ofS_le_allTrace s₀)) (of_neq_le_neqTerm hneq.symm))
    (mul_allTrace_le_allTrace_of_ofS (inrS s₁ * inlS s₁'))

/-- **Mismatch lemma (`lem:mismatch`)**: if neither `s` nor `s'` is a trace prefix of the other,
then `s_r * s'_l * (X ⊕ X)∗ ≤ X∗ * X^{≠} * (X ⊕ X)∗`. -/
theorem mismatch_le {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    [Fintype X.double]
    {s s' : TraceMonoid X} (h₁ : ¬ IsTracePrefix s s') (h₂ : ¬ IsTracePrefix s' s) :
    inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS s') * allTrace X.double ≤
      diagT (allTrace X) * neqTerm X * allTrace X.double := by
  obtain ⟨s₀, s₁, s₁', x, x', hneq, _, hs, hs'⟩ := exists_common_prefix_mismatch h₁ h₂
  exact mismatch_of_decomp_mul_allTrace_le hneq hs hs'

/-- **Sufficient condition for representability (`lem:representable-sufficient`)**: over a finite
commutable set `X`, any finite-state bounded-output term `e : FreePreKA X.double` whose
projections lie below a prefix-free term `L` is a representable relation on `L`. -/
theorem representable_of_prefixFree_of_finiteState_of_boundedOutput
    {X : CommSet.{u}} [Fintype X] [DecidableEq X] [Fintype X.double]
    {L : FreePreKA X} {e : FreePreKA X.double}
    (hL_left : projLeftT e ≤ L) (hL_right : projRightT e ≤ L)
    (hpf : IsPrefixFree L) (hfs : IsFiniteState e) (hbo : HasBoundedOutput e) :
    RepresentableRel L e := by
  classical
  refine ⟨hL_left, hL_right, fun Λ ↦ hbo.finite_nextTraces Λ.finite_toSet, ?_⟩
  obtain ⟨A, heA⟩ := isFiniteState_iff.mp hfs
  obtain ⟨k, hk_fanout, hexp⟩ := expansion_of_boundedOutput A heA hbo
  let ρe : FreePreKA X.double := ∑ a ∈ A.states, a
  have h1_le_ρe : (1 : FreePreKA X.double) ≤ ρe :=
    le_finset_sum_of_mem (f := fun a ↦ a) A.one_mem
  have ha_le_ρe : ∀ a ∈ A.states, a ≤ ρe := fun _ ha ↦
    le_finset_sum_of_mem (f := fun a ↦ a) ha
  let ρ : FreePreKA X.double := allTrace X.double * ρe
  let ε : FreePreKA X.double := diagT (allTrace X) * neqTerm X * ρ
  have hsingle : ∀ (s : TraceMonoid X), FreePreKA.ofS s ≤ L →
      ∀ (hfin_s : (nextTraces e ({s} : Set (TraceMonoid X))).Finite),
        inrT (FreePreKA.ofS s) * e ≤
          diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) + ε := by
    intro s hsL hfin_s
    let n : ℕ := TraceMonoid.wordLength s
    let p : ℕ := (k + 1) * (n + 1)
    obtain ⟨res, hres_mem, hdecomp⟩ := hexp (p + 1)
    let S₁ : Finset (TraceMonoid X.double) :=
      (traceFinsetLeLt e (p + 1)).filter (fun s' ↦ projLeftS s' = s)
    let S₂ : Finset (TraceMonoid X.double) :=
      (traceFinsetLeLt e (p + 1)).filter (fun s' ↦ ¬ projLeftS s' = s)
    let S₃ : Finset (TraceMonoid X.double) :=
      (traceFinsetExact X.double (p + 1)).filter
        (fun s' ↦ TraceMonoid.wordLength (projRightS s') ≤
          (TraceMonoid.wordLength (projLeftS s') + 1) * k)
    have hgoal1 :
        inrT (FreePreKA.ofS s) * ∑ s' ∈ S₁, FreePreKA.ofS s' =
          diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) := by
      have hbij :
          (∑ s' ∈ S₁, FreePreKA.ofS s') =
            ∑ t ∈ hfin_s.toFinset, inlT (FreePreKA.ofS s) * inrT (FreePreKA.ofS t) := by
        refine Finset.sum_bij (fun s' _ ↦ projRightS s') ?_ ?_ ?_ ?_
        · intro s' hs'
          rw [Finset.mem_filter, mem_traceFinsetLeLt] at hs'
          rw [Set.Finite.mem_toFinset, mem_nextTraces]
          refine ⟨s, Set.mem_singleton s, relates_iff.mpr ?_⟩
          rw [← hs'.2, inlS_projLeftS_mul_inrS_projRightS]
          exact hs'.1.1
        · intro s₁ hs₁ s₂ hs₂ hpr
          rw [Finset.mem_filter] at hs₁ hs₂
          rw [← inlS_projLeftS_mul_inrS_projRightS s₁, ← inlS_projLeftS_mul_inrS_projRightS s₂,
            hs₁.2, hs₂.2, hpr]
        · intro t ht
          rw [Set.Finite.mem_toFinset, mem_nextTraces] at ht
          obtain ⟨s₀, hs₀, hrel⟩ := ht
          rw [Set.mem_singleton_iff] at hs₀
          rw [hs₀] at hrel
          refine ⟨inlS s * inrS t, ?_, by simp⟩
          rw [Finset.mem_filter, mem_traceFinsetLeLt]
          have hle : FreePreKA.ofS (inlS s * inrS t) ≤ e := relates_iff.mp hrel
          have hbd := hk_fanout (inlS s * inrS t) hle
          simp only [map_mul, projRightS_inlS, projRightS_inrS, one_mul,
            projLeftS_inlS, projLeftS_inrS, mul_one] at hbd
          refine ⟨⟨hle, ?_⟩, by simp⟩
          rw [TraceMonoid.wordLength_mul, wordLength_inlS, wordLength_inrS]
          have hp_eq : p = (n + 1) * k + n + 1 := by
            dsimp only [p]
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k (n + 1)]
            omega
          dsimp only [n] at hp_eq hbd
          omega
        · intro s' hs'
          rw [Finset.mem_filter] at hs'
          rw [inlT_ofS, inrT_ofS, ← map_mul, ← hs'.2, inlS_projLeftS_mul_inrS_projRightS]
      rw [hbij, finset_sum_mul_left']
      calc
        ∑ t ∈ hfin_s.toFinset,
            inrT (FreePreKA.ofS s) * (inlT (FreePreKA.ofS s) * inrT (FreePreKA.ofS t))
          = ∑ t ∈ hfin_s.toFinset,
              (inlT (FreePreKA.ofS s) * inrT (FreePreKA.ofS s)) * inrT (FreePreKA.ofS t) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [← mul_assoc, ← inlT_ofS_mul_inrT_ofS_comm]
        _ = (inlT (FreePreKA.ofS s) * inrT (FreePreKA.ofS s)) *
              ∑ t ∈ hfin_s.toFinset, inrT (FreePreKA.ofS t) :=
              (finset_sum_mul_left' _ _ _).symm
        _ = diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) := by
              rw [diagT_ofS, diagS_eq_inlS_mul_inrS, map_mul, ← inlT_ofS, ← inrT_ofS,
                inrT_finsetSumOfS]
    have hgoal2 : inrT (FreePreKA.ofS s) * ∑ s' ∈ S₂, FreePreKA.ofS s' ≤ ε := by
      rw [finset_sum_mul_left']
      refine finset_sum_le_iff.mpr fun s' hs' ↦ ?_
      rw [Finset.mem_filter, mem_traceFinsetLeLt] at hs'
      have hpl_le : FreePreKA.ofS (projLeftS s') ≤ L := by
        simpa only [projLeftT_ofS] using (projLeftT.mono hs'.1.1).trans hL_left
      have hnp₁ : ¬ IsTracePrefix s (projLeftS s') :=
        fun hp ↦ hs'.2 (hpf s (projLeftS s') hsL hpl_le hp).symm
      have hnp₂ : ¬ IsTracePrefix (projLeftS s') s :=
        fun hp ↦ hs'.2 (hpf (projLeftS s') s hpl_le hsL hp)
      have hsplit : FreePreKA.ofS s' =
          inlT (FreePreKA.ofS (projLeftS s')) * FreePreKA.ofS (inrS (projRightS s')) := by
        rw [inlT_ofS, ← map_mul, inlS_projLeftS_mul_inrS_projRightS]
      calc
        inrT (FreePreKA.ofS s) * FreePreKA.ofS s'
          = inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS (projLeftS s')) *
              FreePreKA.ofS (inrS (projRightS s')) * 1 := by
              rw [hsplit, ← mul_assoc, mul_one]
        _ ≤ inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS (projLeftS s')) *
              allTrace X.double * ρe :=
              mul_le_mul' (mul_right_mono (ofS_le_allTrace _)) h1_le_ρe
        _ ≤ diagT (allTrace X) * neqTerm X * allTrace X.double * ρe :=
              mul_left_mono (mismatch_le hnp₁ hnp₂)
        _ = ε := mul_assoc _ _ _
    have hgoal3 : inrT (FreePreKA.ofS s) * ∑ s' ∈ S₃, FreePreKA.ofS s' * res s' ≤ ε := by
      rw [finset_sum_mul_left']
      refine finset_sum_le_iff.mpr fun s' hs' ↦ ?_
      have hs'_mem := hs'
      rw [Finset.mem_filter, mem_traceFinsetExact] at hs'
      by_cases hres0 : res s' = 0
      · rw [hres0, mul_zero, mul_zero]; exact bot_le
      · obtain ⟨s'', hs''⟩ := exists_ofS_le_of_ne_zero hres0
        have hlen_gt : n < TraceMonoid.wordLength (projLeftS s') := by
          by_contra hle
          have hle' : TraceMonoid.wordLength (projLeftS s') ≤ n := Nat.le_of_not_lt hle
          have hsum := wordLength_eq_add_proj s'
          have h1 : TraceMonoid.wordLength s' ≤
              (TraceMonoid.wordLength (projLeftS s') + 1) * (k + 1) := by
            have := hs'.2
            rw [Nat.mul_add, Nat.mul_one]
            omega
          have h2 : (TraceMonoid.wordLength (projLeftS s') + 1) * (k + 1) ≤ (n + 1) * (k + 1) :=
            Nat.mul_le_mul_right (k + 1) (Nat.add_le_add_right hle' 1)
          have hp_comm : (n + 1) * (k + 1) = p := Nat.mul_comm (n + 1) (k + 1)
          omega
        have hs's''_le : FreePreKA.ofS (s' * s'') ≤ e := by
          calc
            FreePreKA.ofS (s' * s'')
              = FreePreKA.ofS s' * FreePreKA.ofS s'' := map_mul FreePreKA.ofS s' s''
            _ ≤ FreePreKA.ofS s' * res s' := mul_right_mono hs''
            _ ≤ ∑ t ∈ S₃, FreePreKA.ofS t * res t :=
                le_finset_sum_of_mem (f := fun t ↦ FreePreKA.ofS t * res t) hs'_mem
            _ ≤ (∑ t ∈ traceFinsetLeLt e (p + 1), FreePreKA.ofS t) +
                  ∑ t ∈ S₃, FreePreKA.ofS t * res t := le_add_self
            _ = e := hdecomp.symm
        have hpl_le : FreePreKA.ofS (projLeftS (s' * s'')) ≤ L := by
          simpa only [projLeftT_ofS] using (projLeftT.mono hs's''_le).trans hL_left
        have hnp₁ : ¬ IsTracePrefix s (projLeftS s') := by
          intro hp
          obtain ⟨t, ht⟩ := isTracePrefix_iff.mp hp
          have hp' : IsTracePrefix s (projLeftS (s' * s'')) :=
            isTracePrefix_iff.mpr ⟨t * projLeftS s'', by rw [map_mul, ← mul_assoc, ht]⟩
          have heq := hpf s (projLeftS (s' * s'')) hsL hpl_le hp'
          have hl := congrArg TraceMonoid.wordLength heq
          rw [map_mul, TraceMonoid.wordLength_mul] at hl
          dsimp only [n] at hlen_gt
          omega
        have hnp₂ : ¬ IsTracePrefix (projLeftS s') s := fun hp ↦ by
          have hl := hp.wordLength_le
          dsimp only [n] at hlen_gt
          omega
        have hsplit : FreePreKA.ofS s' =
            inlT (FreePreKA.ofS (projLeftS s')) * FreePreKA.ofS (inrS (projRightS s')) := by
          rw [inlT_ofS, ← map_mul, inlS_projLeftS_mul_inrS_projRightS]
        calc
          inrT (FreePreKA.ofS s) * (FreePreKA.ofS s' * res s')
            = inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS (projLeftS s')) *
                FreePreKA.ofS (inrS (projRightS s')) * res s' := by
                rw [hsplit, ← mul_assoc, ← mul_assoc]
          _ ≤ inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS (projLeftS s')) *
                allTrace X.double * ρe :=
                mul_le_mul' (mul_right_mono (ofS_le_allTrace _)) (ha_le_ρe _ (hres_mem s'))
          _ ≤ diagT (allTrace X) * neqTerm X * allTrace X.double * ρe :=
                mul_left_mono (mismatch_le hnp₁ hnp₂)
          _ = ε := mul_assoc _ _ _
    have hsplit_e : e =
        ((∑ s' ∈ S₁, FreePreKA.ofS s') + ∑ s' ∈ S₂, FreePreKA.ofS s') +
          ∑ s' ∈ S₃, FreePreKA.ofS s' * res s' := by
      rw [hdecomp, Finset.sum_filter_add_sum_filter_not]
    calc
      inrT (FreePreKA.ofS s) * e
        = (inrT (FreePreKA.ofS s) * ∑ s' ∈ S₁, FreePreKA.ofS s') +
            (inrT (FreePreKA.ofS s) * ∑ s' ∈ S₂, FreePreKA.ofS s') +
            (inrT (FreePreKA.ofS s) * ∑ s' ∈ S₃, FreePreKA.ofS s' * res s') := by
            rw [hsplit_e, mul_add, mul_add]
      _ ≤ diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) + ε + ε :=
            add_le_add (add_le_add hgoal1.le hgoal2) hgoal3
      _ = diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) + ε := by
            rw [add_assoc, add_idem]
  refine ⟨ρ, fun Λ hfin hΛ ↦ ?_⟩
  rw [inrT_finsetSumOfS, finset_sum_mul_right']
  refine finset_sum_le_iff.mpr fun s hs ↦ ?_
  have hsL : FreePreKA.ofS s ≤ L := finsetSumOfS_le_iff.mp hΛ s hs
  have hfin_s : (nextTraces e ({s} : Set (TraceMonoid X))).Finite :=
    hbo.finite_nextTraces (Set.finite_singleton s)
  refine (hsingle s hsL hfin_s).trans (add_le_add ?_ le_rfl)
  refine mul_le_mul' (diagT.mono (le_finset_sum_of_mem hs)) (inrT.mono (finsetSumOfS_mono ?_))
  intro t ht
  rw [Set.Finite.mem_toFinset] at ht ⊢
  exact nextTraces_mono e (Set.singleton_subset_iff.mpr hs) ht

end PrefixFreeAndSufficient

end Papers.arxiv_2411_15979
