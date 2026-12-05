module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.GreenPolynomial
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2403_09909.Defs
public import Papers.arxiv_2403_09909.FlagMeasures
public import Papers.arxiv_2403_09909.HallLittlewoodBridge

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Papers.arxiv_2403_09909.QuotientCount
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Joint Type Distribution and Hall--Littlewood Formula (Proposition 5.1)

Formalization of Section 5 Proposition 5.1, Equation (5.2), and concrete
non-vacuity witnesses for Yifeng Huang, *Cokernels of random matrix products and flag
Cohen--Lenstra heuristic* (`arXiv:2403.09909`):

- **Flag type predicate** (`FlagClass.HasType`): $\mathbf{G} \sim (\lambda^{(1)}, \dots,
  \lambda^{(k)})$ meaning each $G_j \simeq G_{\lambda^{(j)}}$ as finite abelian $p$-groups
  (equivalently $\mathbb{Z}_p$-modules), where $\lambda^{(0)} = \emptyset$.
- **Exact orbit-stabilizer chain count (`sum_inv_autCard_hasType`)**: for any tuple of Young
  diagrams $\lambda : \mathrm{Fin}\,k \to \mathrm{YoungDiagram}$ with $\lambda^{(0)} := \emptyset$,
  $$\sum_{\mathbf{G} \sim (\lambda^{(1)}, \dots, \lambda^{(k)})}
    \frac{1}{|\mathrm{Aut}(\mathbf{G})|}
  = \frac{1}{|\mathrm{Aut}(G_{\lambda^{(k)}})|}
  \prod_{j = 1}^{k}
    \#\{K \le G_{\lambda^{(j)}} : G_{\lambda^{(j)}} / K \simeq G_{\lambda^{(j-1)}}\},$$
  proved directly by counting chains of submodules of $G_{\lambda^{(k)}}$ modulo
  $\mathrm{Aut}(G_{\lambda^{(k)}})$ (note the $j = 1$ factor is $1$).
- **Hall--Littlewood process formula (Proposition 5.1)**: combining
  `sum_inv_autCard_hasType`, `natCard_addEquiv_pGroupOfDiagram`, `hallLittlewoodQ_eval_geom`, and
  `skewHallLittlewoodPEval_eq_quotSubgroupCount` yields the exact Hall--Littlewood process formula
  of Van Peski (`\cite[Prop.~2.6]{vanpeski2021limits}` with $q = 0$, $a^{(i)}_j = t_i p^{-j}$,
  $\mathbf{b} = (1, p^{-1}, \dots, p^{-(n-1)})$, $t = p^{-1}$) for both $P_{n, (t_1, \dots, t_k)}$
  and $P_{\infty, (t_1, \dots, t_k)}$ (`jointTypeProbFinite_eq_hl`, `jointTypeProbInf_eq_hl`),
  together with the $t_i = 1$ specialization (`jointTypeProbFinite_one_eq_hl`, corresponding to
  `\cite[Cor.~3.4]{vanpeski2021limits}`) and Equation (5.2)
  (`jointTypeProbFinite_eq_ratio_mul_one`).
- **Non-vacuity witnesses**: explicit computations for $p = 2$, $k = 2$, $n = 2$ verifying the
  main formulas on concrete non-degenerate finite $p$-group flags.

## Main declarations

- `diagramExt`, `FlagClass.HasType`, `FlagClass.hasType_toFlagClass_iff`,
  `FlagClass.isFinite_of_hasType`, `FlagClass.objCard_of_hasType`, `FlagClass.rank_of_hasType`,
  `FlagClass.stepExp_of_hasType`, `finite_flagClass_hasType`.
- `sum_inv_autCard_hasType`, `sum_inv_autCard_hasType_eq_hl`.
- `hlJointProbFinite`, `hlJointProbInf`.
- `jointTypeProbFinite_eq_hl`, `jointTypeProbFinite_one_eq_hl`,
  `jointTypeProbFinite_eq_ratio_mul_one`, `jointTypeProbInf_eq_hl`.
- `sum_inv_autCard_hasType_two_witness`, `jointTypeProbFinite_two_witness`.

## Source correspondence

- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`):
  - Section 5 (`\mathbf{G} \sim (\lambda^{(1)}, \dots, \lambda^{(k)})`): `FlagClass.HasType`.
  - Section 5 Proposition 5.1: `hlJointProbFinite`,
    `jointTypeProbFinite_eq_hl`, `jointTypeProbFinite_one_eq_hl`, `jointTypeProbInf_eq_hl`.
  - Section 5 Equation (5.2): `jointTypeProbFinite_eq_ratio_mul_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09909

open Finset MeasureTheory YoungDiagram
open scoped Matrix PadicInt
open TauCeti (hlB hlCentralizerA hallLittlewoodP principalPsumSpec shapePartition
  stableHallLittlewoodQ)

/-! ### 1. Flag Type Predicate and Diagram Extension -/

section TypePredicate

/-- Extend a $k$-tuple of Young diagrams $\lambda^{(1)}, \dots, \lambda^{(k)}$ by setting
$\lambda^{(0)} := \emptyset$ (`⊥`). -/
@[expose] def diagramExt {k : ℕ} (lam : Fin k → YoungDiagram) : Fin (k + 1) → YoungDiagram :=
  Fin.cases ⊥ lam

@[simp] theorem diagramExt_zero {k : ℕ} (lam : Fin k → YoungDiagram) :
    diagramExt lam 0 = ⊥ := rfl

@[simp] theorem diagramExt_succ {k : ℕ} (lam : Fin k → YoungDiagram) (j : Fin k) :
    diagramExt lam j.succ = lam j := rfl

/-- Predicate $\mathbf{G} \sim (\lambda^{(1)}, \dots, \lambda^{(k)})$ that each module $G_j$
($1 \le j \le k$) of a flag class $x \in \mathbf{Fl}_k(\mathbb{Z}_p)$ has finite abelian
$p$-group type $\lambda^{(j)}$. -/
def FlagClass.HasType (p : ℕ) [Fact p.Prime] {k : ℕ} (x : FlagClass ℤ_[p] k)
    (lam : Fin k → YoungDiagram) : Prop :=
  ∀ j : Fin k, Nonempty (x.rep.obj j.succ ≃+ pGroupOfDiagram p (lam j))

/-- A concrete $k$-surjective flag $\mathbf{G}$ has class satisfying `HasType p lam` iff each
$G_j \simeq_+ G_{\lambda^{(j)}}$. -/
theorem FlagClass.hasType_toFlagClass_iff (p : ℕ) [Fact p.Prime] {k : ℕ} (G : SurjFlag ℤ_[p] k)
    (lam : Fin k → YoungDiagram) :
    (toFlagClass G).HasType p lam ↔
      ∀ j : Fin k, Nonempty (G.obj j.succ ≃+ pGroupOfDiagram p (lam j)) := by
  obtain ⟨e⟩ := nonempty_surjFlagEquiv_rep G
  constructor
  · intro h j
    obtain ⟨f⟩ := h j
    exact ⟨(e.equiv j.succ).toAddEquiv.symm.trans f⟩
  · intro h j
    obtain ⟨f⟩ := h j
    exact ⟨(e.equiv j.succ).toAddEquiv.trans f⟩

/-- Every step $i \in \mathrm{Fin}(k+1)$ of a flag of type `lam` is additively isomorphic to
`pGroupOfDiagram p (diagramExt lam i)`. -/
theorem FlagClass.nonempty_addEquiv_diagramExt {p : ℕ} [Fact p.Prime] {k : ℕ}
    {x : FlagClass ℤ_[p] k} {lam : Fin k → YoungDiagram} (hx : x.HasType p lam)
    (i : Fin (k + 1)) :
    Nonempty (x.rep.obj i ≃+ pGroupOfDiagram p (diagramExt lam i)) := by
  refine Fin.cases ?_ (fun j ↦ hx j) i
  have _ : Subsingleton (x.rep.obj 0) := x.rep.subsingleton_zero
  have _ : Unique (x.rep.obj 0) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have _ : Subsingleton (pGroupOfDiagram p (diagramExt lam 0)) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [diagramExt_zero, natCard_pGroupOfDiagram]; simp)).1
  have _ : Unique (pGroupOfDiagram p (diagramExt lam 0)) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact ⟨AddEquiv.mk (Equiv.ofUnique _ _) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- Every flag class of type `lam` has finite top module $G_k$. -/
theorem FlagClass.isFinite_of_hasType {p : ℕ} [Fact p.Prime] {k : ℕ}
    {x : FlagClass ℤ_[p] k} {lam : Fin k → YoungDiagram} (hx : x.HasType p lam) :
    x.IsFinite := by
  obtain ⟨e⟩ := FlagClass.nonempty_addEquiv_diagramExt hx (Fin.last k)
  have : Finite (pGroupOfDiagram p (diagramExt lam (Fin.last k))) :=
    finite_pGroupOfDiagram p _
  rw [← toFlagClass_rep x, FlagClass.isFinite_toFlagClass_iff]
  exact Finite.of_equiv _ e.symm.toEquiv

/-- Cardinality of each module in a flag of type `lam`. -/
theorem FlagClass.objCard_of_hasType {p : ℕ} [Fact p.Prime] {k : ℕ}
    {x : FlagClass ℤ_[p] k} {lam : Fin k → YoungDiagram} (hx : x.HasType p lam)
    (i : Fin (k + 1)) :
    x.objCard i = p ^ (diagramExt lam i).card := by
  obtain ⟨e⟩ := FlagClass.nonempty_addEquiv_diagramExt hx i
  rw [← toFlagClass_rep x, FlagClass.objCard_toFlagClass, Nat.card_congr e.toEquiv,
    natCard_pGroupOfDiagram]

/-- The $\mathbb{Z}_p$-rank $r(G_k)$ of a flag of type `lam` equals $\ell(\lambda^{(k)})$. -/
theorem FlagClass.rank_of_hasType {p : ℕ} [Fact p.Prime] {k : ℕ}
    {x : FlagClass ℤ_[p] k} {lam : Fin k → YoungDiagram} (hx : x.HasType p lam) :
    x.rank p = (diagramExt lam (Fin.last k)).colLen 0 := by
  obtain ⟨e⟩ := FlagClass.nonempty_addEquiv_diagramExt hx (Fin.last k)
  have : Finite (x.rep.obj (Fin.last k)) := by
    have hfin := FlagClass.isFinite_of_hasType hx
    rwa [← toFlagClass_rep x, FlagClass.isFinite_toFlagClass_iff] at hfin
  rw [← toFlagClass_rep x, FlagClass.rank_toFlagClass, padicRank_eq_pRank,
    AddCommGroup.pRank_congr e p, AddCommGroup.pRank_pGroupOfDiagram]

/-- In a flag of type `lam`, the diagram sizes are weakly increasing:
$|\lambda^{(j)}| \le |\lambda^{(j+1)}|$. -/
theorem FlagClass.card_le_of_hasType {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    {x : FlagClass ℤ_[p] k} {lam : Fin k → YoungDiagram} (hx : x.HasType p lam) (j : Fin k) :
    (diagramExt lam j.castSucc).card ≤ (diagramExt lam j.succ).card := by
  have hfin : x.IsFinite := FlagClass.isFinite_of_hasType hx
  have hdvd := FlagClass.objCard_step_dvd hfin j
  rw [FlagClass.objCard_of_hasType hx j.castSucc, FlagClass.objCard_of_hasType hx j.succ] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd

/-- Step exponent $n_j(\mathbf{G}) = |\lambda^{(j)}| - |\lambda^{(j-1)}|$ for a flag of type
`lam`. -/
theorem FlagClass.stepExp_of_hasType {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    {x : FlagClass ℤ_[p] k} {lam : Fin k → YoungDiagram} (hx : x.HasType p lam) (j : Fin k) :
    x.stepExp p j = (diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card := by
  have hle := FlagClass.card_le_of_hasType hx j
  rw [FlagClass.stepExp_def, FlagClass.objCard_of_hasType hx j.succ,
    FlagClass.objCard_of_hasType hx j.castSucc,
    Nat.pow_div hle hp.out.pos, hp.out.factorization_pow, Finsupp.single_eq_same]

/-- There are only finitely many flag classes $x \in \mathbf{Fl}_k(\mathbb{Z}_p)$ of a prescribed
type `lam`. -/
theorem finite_flagClass_hasType {p : ℕ} [Fact p.Prime] (k : ℕ) (lam : Fin k → YoungDiagram) :
    Finite {x : FlagClass ℤ_[p] k // x.HasType p lam} := by
  let e : Fin k → ℕ := fun j ↦ (diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card
  have : Finite {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    finite_flagClass_stepExp_eq k e
  let ι : {x : FlagClass ℤ_[p] k // x.HasType p lam} →
      {x : FlagClass ℤ_[p] k // x.IsFinite ∧ ∀ j, x.stepExp p j = e j} :=
    fun x ↦ ⟨x.1, FlagClass.isFinite_of_hasType x.2, fun j ↦ FlagClass.stepExp_of_hasType x.2 j⟩
  exact Finite.of_injective ι fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)

end TypePredicate

/-! ### 2. Orbit-Stabilizer Chain Count for Flags of Prescribed Type -/

section ChainCount

/-- A descending chain of additive subgroups $K_k \le \dots \le K_0$ of $G_{\lambda^{(k)}}$ with
$K_0 = G_{\lambda^{(k)}}$, $K_k = 0$, and $G_{\lambda^{(k)}} / K_i \simeq_+ G_{\lambda^{(i)}}$ for
all $i \in \mathrm{Fin}(k + 1)$. -/
@[ext]
private structure SubChain (p : ℕ) {k : ℕ} (lam : Fin k → YoungDiagram) where
  sub : Fin (k + 1) → AddSubgroup (pGroupOfDiagram p (diagramExt lam (Fin.last k)))
  sub_zero : sub 0 = ⊤
  sub_last : sub (Fin.last k) = ⊥
  step_le : ∀ j : Fin k, sub j.succ ≤ sub j.castSucc
  quot_type : ∀ i : Fin (k + 1),
    Nonempty ((pGroupOfDiagram p (diagramExt lam (Fin.last k)) ⧸ sub i) ≃+
      pGroupOfDiagram p (diagramExt lam i))

private lemma SubChain.antitone_sub {p : ℕ} {k : ℕ} {lam : Fin k → YoungDiagram}
    (C : SubChain p lam) : Antitone C.sub := by
  intro i j hij
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    obtain rfl : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hij)
    exact le_rfl
  | succ j ih =>
    by_cases hEq : i.1 = j + 1
    · obtain rfl : i = ⟨j + 1, hj⟩ := Fin.ext hEq
      exact le_rfl
    · have hile : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hij hEq)
      exact (C.step_le ⟨j, Nat.lt_of_succ_lt_succ hj⟩).trans (ih (Nat.lt_of_succ_lt hj) hile)

private lemma finite_subChain (p : ℕ) [Fact p.Prime] {k : ℕ} (lam : Fin k → YoungDiagram) :
    Finite (SubChain p lam) := by
  have _ : Finite (pGroupOfDiagram p (diagramExt lam (Fin.last k))) := finite_pGroupOfDiagram p _
  have _ : Finite (AddSubgroup (pGroupOfDiagram p (diagramExt lam (Fin.last k)))) :=
    Finite.of_injective
      (fun H : AddSubgroup (pGroupOfDiagram p (diagramExt lam (Fin.last k))) ↦
        (H : Set (pGroupOfDiagram p (diagramExt lam (Fin.last k)))))
      SetLike.coe_injective
  exact Finite.of_injective (fun C : SubChain p lam ↦ C.sub) fun _ _ h ↦ SubChain.ext h

/-- Lift an additive equivalence between finite $\mathbb{Z}_p$-modules to a $\mathbb{Z}_p$-linear
equivalence. -/
private def addEquivToPadicLinEquiv (p : ℕ) [Fact p.Prime] {A B : Type*}
    [AddCommGroup A] [Finite A] [Module ℤ_[p] A]
    [AddCommGroup B] [Finite B] [Module ℤ_[p] B] (e : A ≃+ B) : A ≃ₗ[ℤ_[p]] B where
  toEquiv := e.toEquiv
  map_add' := e.map_add
  map_smul' c x := addMonoidHom_map_padicInt_smul p e.toAddMonoidHom c x

/-- Every additive subgroup of a finite $\mathbb{Z}_p$-module is a $\mathbb{Z}_p$-submodule. -/
private def addSubgroupToPadicSubmodule (p : ℕ) [Fact p.Prime] {A : Type*}
    [AddCommGroup A] [Finite A] [Module ℤ_[p] A] (K : AddSubgroup A) : Submodule ℤ_[p] A where
  toAddSubmonoid := K.toAddSubmonoid
  smul_mem' c x hx := by
    have hcard : Nat.card A = p ^ (Nat.card A).factorization p :=
      natCard_eq_pow_factorization_of_finite_padicInt (p := p) A
    let N := (Nat.card A).factorization p
    have hkill : ∀ z : A, p ^ N • z = 0 := fun z ↦ by
      rw [← hcard]; exact card_nsmul_eq_zero'
    obtain ⟨d, hd⟩ : (p : ℤ_[p]) ^ N ∣ ((PadicInt.toZModPow N c).val : ℤ_[p]) - c := by
      rw [← PadicInt.toZModPow_eq_iff_dvd_sub]
      have : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
      simp
    have hEq : c • x = (PadicInt.toZModPow N c).val • x := by
      conv_lhs =>
        rw [show c = ((PadicInt.toZModPow N c).val : ℤ_[p]) - (p : ℤ_[p]) ^ N * d by
          linear_combination -hd]
      rw [sub_smul, Nat.cast_smul_eq_nsmul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
        hkill, sub_zero]
    rw [hEq]
    exact K.nsmul_mem hx _

/-- The `SurjFlag ℤ_[p] k` associated to a subgroup chain `C : SubChain p lam`. -/
private noncomputable def flagOfSubChain (p : ℕ) [Fact p.Prime] {k : ℕ}
    {lam : Fin k → YoungDiagram} (C : SubChain p lam) : SurjFlag.{0, 0} ℤ_[p] k :=
  let _ : Module ℤ_[p] (pGroupOfDiagram p (diagramExt lam (Fin.last k))) :=
    padicIntModulePGroupOfDiagram p (diagramExt lam (Fin.last k))
  have _ : Finite (pGroupOfDiagram p (diagramExt lam (Fin.last k))) := finite_pGroupOfDiagram p _
  let subM : Fin (k + 1) → Submodule ℤ_[p] (pGroupOfDiagram p (diagramExt lam (Fin.last k))) :=
    fun i ↦ addSubgroupToPadicSubmodule p (C.sub i)
  have hle : ∀ j : Fin k, subM j.succ ≤ subM j.castSucc := fun j _ hx ↦ C.step_le j hx
  { obj := fun i ↦ (pGroupOfDiagram p (diagramExt lam (Fin.last k))) ⧸ subM i
    addCommGroup := fun _ ↦ inferInstance
    module := fun _ ↦ inferInstance
    finite := fun _ ↦ Module.Finite.of_finite
    subsingleton_zero := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact (Submodule.Quotient.eq _).mpr (show a - b ∈ C.sub 0 by rw [C.sub_zero]; trivial)
    map := fun j ↦ Submodule.factor (hle j)
    surjective := fun j ↦ Submodule.factor_surjective (hle j) }

private lemma flagOfSubChain_hasType (p : ℕ) [Fact p.Prime] {k : ℕ}
    {lam : Fin k → YoungDiagram} (C : SubChain p lam) :
    (toFlagClass (flagOfSubChain p C)).HasType p lam := by
  rw [FlagClass.hasType_toFlagClass_iff]
  intro j
  exact C.quot_type j.succ

private lemma flagOfSubChain_toObj_mk (p : ℕ) [Fact p.Prime] {k : ℕ}
    {lam : Fin k → YoungDiagram} (C : SubChain p lam) (i : Fin (k + 1))
    (g : pGroupOfDiagram p (diagramExt lam (Fin.last k))) :
    let _ : Module ℤ_[p] (pGroupOfDiagram p (diagramExt lam (Fin.last k))) :=
      padicIntModulePGroupOfDiagram p (diagramExt lam (Fin.last k))
    have _ : Finite (pGroupOfDiagram p (diagramExt lam (Fin.last k))) := finite_pGroupOfDiagram p _
    (flagOfSubChain p C).toObj i
        (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) g) =
      Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub i)) g := by
  let _ : Module ℤ_[p] (pGroupOfDiagram p (diagramExt lam (Fin.last k))) :=
    padicIntModulePGroupOfDiagram p (diagramExt lam (Fin.last k))
  have _ : Finite (pGroupOfDiagram p (diagramExt lam (Fin.last k))) := finite_pGroupOfDiagram p _
  have hcomp : ∀ (j : Fin (k + 1)) (hij : i ≤ j),
      (flagOfSubChain p C).compMap hij
          (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub j)) g) =
        Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub i)) g := by
    intro ⟨j, hj⟩ hij
    induction j with
    | zero =>
      obtain rfl : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hij)
      rw [SurjFlag.compMap_refl]; rfl
    | succ j ih =>
      by_cases hEq : i.1 = j + 1
      · obtain rfl : i = ⟨j + 1, hj⟩ := Fin.ext hEq
        rw [SurjFlag.compMap_refl]; rfl
      · have hile : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hij hEq)
        let m : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        have h1 : (flagOfSubChain p C).compMap hij =
            ((flagOfSubChain p C).compMap hile).comp ((flagOfSubChain p C).map m) :=
          (flagOfSubChain p C).compMap_succ (m := m) hile
        rw [h1]
        exact ih (Nat.lt_of_succ_lt hj) hile
  rw [SurjFlag.toObj_def]
  exact hcomp (Fin.last k) (Fin.le_last i)

/-- Left action of `Multiplicative (AddAut (pGroupOfDiagram p (diagramExt lam (Fin.last k))))`
on `SubChain p lam` by mapping subgroups (`φ • C` applies `φ.toAdd` via `(C.sub i).map`). -/
@[instance_reducible]
private def instMulActionAutSubChain (p : ℕ) {k : ℕ} (lam : Fin k → YoungDiagram) :
    MulAction (Multiplicative (AddAut (pGroupOfDiagram p (diagramExt lam (Fin.last k)))))
      (SubChain p lam) where
  smul φ C :=
    let ψ : AddAut (pGroupOfDiagram p (diagramExt lam (Fin.last k))) := φ.toAdd
    { sub := fun i ↦ (C.sub i).map ψ.toAddMonoidHom
      sub_zero := by
        rw [C.sub_zero]
        ext x
        simp only [AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, iff_true]
        exact ⟨ψ.symm x, ψ.apply_symm_apply x⟩
      sub_last := by
        rw [C.sub_last]
        ext x
        simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot, exists_eq_left, map_zero, eq_comm]
      step_le := fun j ↦ AddSubgroup.map_mono (C.step_le j)
      quot_type := fun i ↦ (C.quot_type i).map fun e ↦
        (QuotientAddGroup.congr (C.sub i) ((C.sub i).map ψ.toAddMonoidHom) ψ rfl).symm.trans e }
  one_smul C := by
    ext i x
    change x ∈ (C.sub i).map (AddEquiv.refl _).toAddMonoidHom ↔ x ∈ C.sub i
    simp
  mul_smul φ ψ C := by
    ext i x
    change x ∈ (C.sub i).map (ψ.toAdd.trans φ.toAdd).toAddMonoidHom ↔
      x ∈ ((C.sub i).map ψ.toAdd.toAddMonoidHom).map φ.toAdd.toAddMonoidHom
    rw [AddSubgroup.map_map]
    rfl

/-- Canonical identification $G \simeq_+ G / K_k$ when $K_k = 0$. -/
private noncomputable def topEquivFlagOfSubChainLast (p : ℕ) [Fact p.Prime] {k : ℕ}
    {lam : Fin k → YoungDiagram} (C : SubChain p lam) :
    pGroupOfDiagram p (diagramExt lam (Fin.last k)) ≃+ (flagOfSubChain p C).obj (Fin.last k) :=
  (QuotientAddGroup.quotientBot (G := pGroupOfDiagram p (diagramExt lam (Fin.last k)))).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq C.sub_last.symm)

private lemma exists_smul_subChain_iff_toFlagClass_eq (p : ℕ) [Fact p.Prime] {k : ℕ}
    {lam : Fin k → YoungDiagram} (C₁ C₂ : SubChain p lam) :
    let _ := instMulActionAutSubChain p lam
    (∃ φ : Multiplicative (AddAut (pGroupOfDiagram p (diagramExt lam (Fin.last k)))),
        φ • C₁ = C₂) ↔
      toFlagClass (flagOfSubChain p C₁) = toFlagClass (flagOfSubChain p C₂) := by
  let _ := instMulActionAutSubChain p lam
  let G := pGroupOfDiagram p (diagramExt lam (Fin.last k))
  let _ : Module ℤ_[p] G := padicIntModulePGroupOfDiagram p (diagramExt lam (Fin.last k))
  have _ : Finite G := finite_pGroupOfDiagram p _
  rw [toFlagClass_eq_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨{
      equiv := fun i ↦
        have _ : Finite ((flagOfSubChain p C₁).obj i) := Quotient.finite _
        have _ : Finite ((flagOfSubChain p (φ • C₁)).obj i) := Quotient.finite _
        addEquivToPadicLinEquiv p
          (QuotientAddGroup.congr (C₁.sub i) ((φ • C₁).sub i) φ.toAdd rfl)
      comm := fun j x ↦ by
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl }⟩
  · rintro ⟨e⟩
    let ψ : AddAut G :=
      ((topEquivFlagOfSubChainLast p C₁).trans (e.equiv (Fin.last k)).toAddEquiv).trans
        (topEquivFlagOfSubChainLast p C₂).symm
    let φ : Multiplicative (AddAut G) := Multiplicative.ofAdd ψ
    have hφ_mk : ∀ g : G,
        e.equiv (Fin.last k)
          (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C₁.sub (Fin.last k))) g) =
        Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C₂.sub (Fin.last k))) (ψ g) :=
      fun g ↦ by
        have h1 : topEquivFlagOfSubChainLast p C₁ g =
            Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C₁.sub (Fin.last k))) g :=
          rfl
        have h2 : topEquivFlagOfSubChainLast p C₂ (ψ g) =
            e.equiv (Fin.last k) (topEquivFlagOfSubChainLast p C₁ g) := by
          simp [ψ]
        rw [← h1, ← h2]
        rfl
    refine ⟨φ, ?_⟩
    ext i x
    change x ∈ (C₁.sub i).map ψ.toAddMonoidHom ↔ x ∈ C₂.sub i
    constructor
    · rintro ⟨g, hg, rfl⟩
      have h0 : (flagOfSubChain p C₁).toObj i
          (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C₁.sub (Fin.last k))) g) =
          0 := by
        rw [flagOfSubChain_toObj_mk]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hg
      have hcomm := e.comm_toObj i
        (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C₁.sub (Fin.last k))) g)
      rw [h0, map_zero, hφ_mk, flagOfSubChain_toObj_mk] at hcomm
      exact (Submodule.Quotient.mk_eq_zero _).mp hcomm.symm
    · intro hx
      refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
      have h0 : (flagOfSubChain p C₂).toObj i
          (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C₂.sub (Fin.last k)))
            (ψ (ψ.symm x))) = 0 := by
        rw [ψ.apply_symm_apply, flagOfSubChain_toObj_mk]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx
      have hcomm := e.comm_toObj i
        (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C₁.sub (Fin.last k)))
          (ψ.symm x))
      rw [hφ_mk, h0] at hcomm
      have hzero : (flagOfSubChain p C₁).toObj i
          (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C₁.sub (Fin.last k)))
            (ψ.symm x)) = 0 := (e.equiv i).injective (hcomm.trans (map_zero _).symm)
      rw [flagOfSubChain_toObj_mk] at hzero
      exact (Submodule.Quotient.mk_eq_zero _).mp hzero

private lemma exists_subChain_of_flagClass_hasType (p : ℕ) [Fact p.Prime] {k : ℕ}
    {lam : Fin k → YoungDiagram} (x : FlagClass ℤ_[p] k) (hx : x.HasType p lam) :
    ∃ C : SubChain p lam, toFlagClass (flagOfSubChain p C) = x := by
  let G := pGroupOfDiagram p (diagramExt lam (Fin.last k))
  let _ : Module ℤ_[p] G := padicIntModulePGroupOfDiagram p (diagramExt lam (Fin.last k))
  have _ : Finite G := finite_pGroupOfDiagram p _
  have _ : Finite (x.rep.obj (Fin.last k)) := by
    have hfin := FlagClass.isFinite_of_hasType hx
    rwa [← toFlagClass_rep x, FlagClass.isFinite_toFlagClass_iff] at hfin
  obtain ⟨eTop⟩ := FlagClass.nonempty_addEquiv_diagramExt hx (Fin.last k)
  let eL : G ≃ₗ[ℤ_[p]] x.rep.obj (Fin.last k) := addEquivToPadicLinEquiv p eTop.symm
  let C : SubChain p lam :=
    { sub := fun i ↦ ((x.rep.toObj i).comp eL.toLinearMap).toAddMonoidHom.ker
      sub_zero := by
        ext g
        simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_top, iff_true]
        exact Subsingleton.elim _ 0
      sub_last := by
        ext g
        change x.rep.toObj (Fin.last k) (eL g) = 0 ↔ g = 0
        rw [SurjFlag.toObj_last, LinearMap.id_apply]
        exact map_eq_zero_iff eL eL.injective
      step_le := fun j g hg ↦ by
        change x.rep.toObj j.succ (eL g) = 0 at hg
        change x.rep.toObj j.castSucc (eL g) = 0
        rw [← x.rep.map_toObj j, hg, map_zero]
      quot_type := fun i ↦ by
        obtain ⟨ei⟩ := FlagClass.nonempty_addEquiv_diagramExt hx i
        have hsurj : Function.Surjective ((x.rep.toObj i).comp eL.toLinearMap).toAddMonoidHom :=
          (x.rep.toObj_surjective i).comp eL.surjective
        exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).trans ei⟩ }
  refine ⟨C, ?_⟩
  conv_rhs => rw [← toFlagClass_rep x]
  rw [toFlagClass_eq_iff]
  refine ⟨{
    equiv := fun i ↦
      have hsurj : Function.Surjective ((x.rep.toObj i).comp eL.toLinearMap) :=
        (x.rep.toObj_surjective i).comp eL.surjective
      let hEq : addSubgroupToPadicSubmodule p (C.sub i) =
          LinearMap.ker ((x.rep.toObj i).comp eL.toLinearMap) := by
        ext g; rfl
      (Submodule.quotEquivOfEq _ _ hEq).trans
        (((x.rep.toObj i).comp eL.toLinearMap).quotKerEquivOfSurjective hsurj)
    comm := fun j y ↦ by
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change x.rep.toObj j.castSucc (eL g) = x.rep.map j (x.rep.toObj j.succ (eL g))
      exact (x.rep.map_toObj j (eL g)).symm }⟩

/-- Stabilizer of a chain `C : SubChain p lam` under `Aut(G_{\lambda^{(k)}})` is isomorphic to
`SurjFlagAut (flagOfSubChain p C)`. -/
private noncomputable def stabilizerSubChainEquivAut (p : ℕ) [Fact p.Prime] {k : ℕ}
    {lam : Fin k → YoungDiagram} (C : SubChain p lam) :
    let _ := instMulActionAutSubChain p lam
    MulAction.stabilizer
      (Multiplicative (AddAut (pGroupOfDiagram p (diagramExt lam (Fin.last k))))) C ≃*
      SurjFlagAut (flagOfSubChain p C) :=
  let _ := instMulActionAutSubChain p lam
  let G := pGroupOfDiagram p (diagramExt lam (Fin.last k))
  let _ : Module ℤ_[p] G := padicIntModulePGroupOfDiagram p (diagramExt lam (Fin.last k))
  have _ : Finite G := finite_pGroupOfDiagram p _
  let toF :
      MulAction.stabilizer (Multiplicative (AddAut G)) C → SurjFlagAut (flagOfSubChain p C) :=
    fun ⟨φ, hφ⟩ ↦
      { equiv := fun i ↦
          have _ : Finite ((flagOfSubChain p C).obj i) := Quotient.finite _
          addEquivToPadicLinEquiv p
            (QuotientAddGroup.congr (C.sub i) (C.sub i) φ.toAdd
              (congrArg (fun D : SubChain p lam ↦ D.sub i) hφ))
        comm := fun j x ↦ by
          obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
  have htoF_last : ∀ (χ : MulAction.stabilizer (Multiplicative (AddAut G)) C) (g : G),
      (toF χ).equiv (Fin.last k)
        (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) g) =
      Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k)))
        (χ.1.toAdd g) := fun ⟨_, _⟩ _ ↦ rfl
  { toFun := toF
    invFun := fun σ ↦
      let ψ : AddAut G :=
        ((topEquivFlagOfSubChainLast p C).trans (σ.equiv (Fin.last k)).toAddEquiv).trans
          (topEquivFlagOfSubChainLast p C).symm
      have hφ_mk : ∀ g : G,
          σ.equiv (Fin.last k)
            (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) g) =
          Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) (ψ g) :=
        fun g ↦ by
          have h1 : topEquivFlagOfSubChainLast p C g =
              Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) g :=
            rfl
          have h2 : topEquivFlagOfSubChainLast p C (ψ g) =
              σ.equiv (Fin.last k) (topEquivFlagOfSubChainLast p C g) := by
            simp [ψ]
          rw [← h1, ← h2]
          rfl
      ⟨Multiplicative.ofAdd ψ, by
        ext i x
        change x ∈ (C.sub i).map ψ.toAddMonoidHom ↔ x ∈ C.sub i
        constructor
        · rintro ⟨g, hg, rfl⟩
          have h0 : (flagOfSubChain p C).toObj i
              (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) g) =
              0 := by
            rw [flagOfSubChain_toObj_mk]
            exact (Submodule.Quotient.mk_eq_zero _).mpr hg
          have hcomm := σ.comm_toObj i
            (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) g)
          rw [h0, map_zero, hφ_mk, flagOfSubChain_toObj_mk] at hcomm
          exact (Submodule.Quotient.mk_eq_zero _).mp hcomm.symm
        · intro hx
          refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
          have h0 : (flagOfSubChain p C).toObj i
              (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k)))
                (ψ (ψ.symm x))) = 0 := by
            rw [ψ.apply_symm_apply, flagOfSubChain_toObj_mk]
            exact (Submodule.Quotient.mk_eq_zero _).mpr hx
          have hcomm := σ.comm_toObj i
            (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k)))
              (ψ.symm x))
          rw [hφ_mk, h0] at hcomm
          have hzero : (flagOfSubChain p C).toObj i
              (Submodule.Quotient.mk (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k)))
                (ψ.symm x)) = 0 := (σ.equiv i).injective (hcomm.trans (map_zero _).symm)
          rw [flagOfSubChain_toObj_mk] at hzero
          exact (Submodule.Quotient.mk_eq_zero _).mp hzero⟩
    left_inv := fun ⟨φ, _⟩ ↦ by
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      ext g
      rfl
    right_inv := fun σ ↦ by
      apply SurjFlagEquiv.ext_last
      ext x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change topEquivFlagOfSubChainLast p C
          ((topEquivFlagOfSubChainLast p C).symm
            (σ.equiv (Fin.last k) (topEquivFlagOfSubChainLast p C g))) =
        σ.equiv (Fin.last k) (topEquivFlagOfSubChainLast p C g)
      exact (topEquivFlagOfSubChainLast p C).apply_symm_apply _
    map_mul' := fun φ ψ ↦ by
      apply SurjFlagEquiv.ext_last
      ext x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h1 := htoF_last (φ * ψ) g
      have h2 := htoF_last ψ g
      have h3 := htoF_last φ (ψ.1.toAdd g)
      have hmul : ((toF φ * toF ψ).equiv (Fin.last k))
            (Submodule.Quotient.mk
              (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) g) =
          (toF φ).equiv (Fin.last k) ((toF ψ).equiv (Fin.last k)
            (Submodule.Quotient.mk
              (p := addSubgroupToPadicSubmodule p (C.sub (Fin.last k))) g)) := by
        rw [SurjFlagAut.mul_equiv]
        rfl
      exact h1.trans (by rw [hmul, h2, h3]; rfl) }

/-- Canonical bijection between `Aut(G_{\lambda^{(k)}})`-orbits on `SubChain p lam` and flag
isomorphism classes of type `lam`. -/
private noncomputable def orbitQuotientSubChainEquivHasType (p : ℕ) [Fact p.Prime] {k : ℕ}
    (lam : Fin k → YoungDiagram) :
    let _ := instMulActionAutSubChain p lam
    MulAction.orbitRel.Quotient
      (Multiplicative (AddAut (pGroupOfDiagram p (diagramExt lam (Fin.last k))))) (SubChain p lam) ≃
      {x : FlagClass ℤ_[p] k // x.HasType p lam} :=
  let _ := instMulActionAutSubChain p lam
  let f : SubChain p lam → {x : FlagClass ℤ_[p] k // x.HasType p lam} :=
    fun C ↦ ⟨toFlagClass (flagOfSubChain p C), flagOfSubChain_hasType p C⟩
  let qf := Quotient.lift f fun C₁ C₂ hrel ↦ by
    obtain ⟨φ, hφ⟩ := MulAction.orbitRel_apply.mp hrel
    exact Subtype.ext ((exists_smul_subChain_iff_toFlagClass_eq p C₂ C₁).mp ⟨φ, hφ⟩).symm
  Equiv.ofBijective qf ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun C₁ C₂ h ↦ by
      obtain ⟨φ, hφ⟩ := (exists_smul_subChain_iff_toFlagClass_eq p C₂ C₁).mpr
        (congrArg Subtype.val h).symm
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨φ, hφ⟩)) hab,
    fun y ↦ by
      obtain ⟨C, hC⟩ := exists_subChain_of_flagClass_hasType p y.1 y.2
      exact ⟨Quotient.mk _ C, Subtype.ext hC⟩⟩

private def addEquivPGroupOfEq (p : ℕ) {μ ν : YoungDiagram} (h : μ = ν) :
    pGroupOfDiagram p μ ≃+ pGroupOfDiagram p ν :=
  h ▸ AddEquiv.refl _

/-- Fiber of `C ↦ C.sub (Fin.last k).castSucc` over a fixed subgroup `K` of `G_{\lambda^{(k+1)}}`
with `G_{\lambda^{(k+1)}} / K ≃+ G_{\lambda^{(k)}}` is in bijection with `SubChain p lam'`. -/
private noncomputable def subChainFiberEquiv (p : ℕ) {k : ℕ}
    (lam : Fin (k + 1) → YoungDiagram)
    (K : {K : AddSubgroup (pGroupOfDiagram p (diagramExt lam (Fin.last (k + 1)))) //
      Nonempty ((pGroupOfDiagram p (diagramExt lam (Fin.last (k + 1))) ⧸ K) ≃+
        pGroupOfDiagram p (diagramExt lam (Fin.last k).castSucc))}) :
    {C : SubChain p lam // C.sub (Fin.last k).castSucc = K.1} ≃
      SubChain p (fun j : Fin k ↦ lam j.castSucc) :=
  let lam' : Fin k → YoungDiagram := fun j ↦ lam j.castSucc
  let G := pGroupOfDiagram p (diagramExt lam (Fin.last (k + 1)))
  have hPrevExt : diagramExt lam (Fin.last k).castSucc = diagramExt lam' (Fin.last k) := by
    cases k with
    | zero => rfl
    | succ _ => rfl
  have hPrefix : ∀ i : Fin (k + 1), diagramExt lam i.castSucc = diagramExt lam' i := fun i ↦
    Fin.cases rfl (fun _ ↦ rfl) i
  let eK : (G ⧸ K.1) ≃+ pGroupOfDiagram p (diagramExt lam' (Fin.last k)) :=
    K.2.some.trans (addEquivPGroupOfEq p hPrevExt)
  let π : G →+ pGroupOfDiagram p (diagramExt lam' (Fin.last k)) :=
    eK.toAddMonoidHom.comp (QuotientAddGroup.mk' K.1)
  have hπ_surj : Function.Surjective π :=
    eK.surjective.comp (QuotientAddGroup.mk'_surjective K.1)
  have hker_π : π.ker = K.1 := by
    ext g
    simp only [π, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      map_eq_zero_iff eK eK.injective]
    exact QuotientAddGroup.eq_zero_iff g
  have hmap_comap : ∀ H : AddSubgroup (pGroupOfDiagram p (diagramExt lam' (Fin.last k))),
      (H.comap π).map π = H := fun H ↦
    AddSubgroup.map_comap_eq_self (by
      rw [AddMonoidHom.range_eq_top.mpr hπ_surj]; exact le_top)
  { toFun := fun ⟨C, hCK⟩ ↦
      { sub := fun i ↦ (C.sub i.castSucc).map π
        sub_zero := by
          rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl, C.sub_zero]
          ext y
          simp only [AddSubgroup.mem_top, iff_true]
          obtain ⟨g, rfl⟩ := hπ_surj y
          exact ⟨g, trivial, rfl⟩
        sub_last := by
          rw [hCK]
          ext y
          simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot]
          constructor
          · rintro ⟨g, hg, rfl⟩
            exact AddMonoidHom.mem_ker.mp (hker_π.symm ▸ hg)
          · rintro rfl
            exact ⟨0, K.1.zero_mem, map_zero π⟩
        step_le := fun j ↦ AddSubgroup.map_mono (C.step_le j.castSucc)
        quot_type := fun i ↦ by
          have hKle : K.1 ≤ C.sub i.castSucc :=
            hCK ▸ C.antitone_sub (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
          have hmap_eq : (C.sub i.castSucc).map π =
              ((C.sub i.castSucc).map (QuotientAddGroup.mk' K.1)).map eK.toAddMonoidHom := by
            rw [← AddSubgroup.map_map]
          obtain ⟨ei⟩ := C.quot_type i.castSucc
          have h1 := (QuotientAddGroup.congr
            ((C.sub i.castSucc).map (QuotientAddGroup.mk' K.1))
            ((C.sub i.castSucc).map π) eK hmap_eq.symm).symm
          have h2 := QuotientAddGroup.quotientQuotientEquivQuotient K.1 (C.sub i.castSucc) hKle
          exact ⟨(h1.trans h2).trans (ei.trans (addEquivPGroupOfEq p (hPrefix i)))⟩ }
    invFun := fun C' ↦
      ⟨{ sub := Fin.lastCases (motive := fun _ ↦ AddSubgroup G) ⊥ fun i ↦ (C'.sub i).comap π
         sub_zero := by
           rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl,
             Fin.lastCases_castSucc, C'.sub_zero]
           rfl
         sub_last := Fin.lastCases_last
         step_le := fun j ↦ by
           refine Fin.lastCases ?_ (fun j' ↦ ?_) j
           · rw [Fin.succ_last, Fin.lastCases_last]; exact bot_le
           · rw [show j'.castSucc.succ = j'.succ.castSucc from rfl,
               Fin.lastCases_castSucc, Fin.lastCases_castSucc]
             exact AddSubgroup.comap_mono (C'.step_le j')
         quot_type := fun i ↦ by
           refine Fin.lastCases ?_ (fun i' ↦ ?_) i
           · rw [Fin.lastCases_last]
             exact ⟨QuotientAddGroup.quotientBot⟩
           · rw [Fin.lastCases_castSucc]
             obtain ⟨ei'⟩ := C'.quot_type i'
             have hKle : K.1 ≤ (C'.sub i').comap π := fun g hg ↦ by
               change π g ∈ C'.sub i'
               have hg0 : π g = 0 := AddMonoidHom.mem_ker.mp (hker_π.symm ▸ hg)
               rw [hg0]
               exact (C'.sub i').zero_mem
             have hmap : ((C'.sub i').comap π).map π = C'.sub i' := hmap_comap (C'.sub i')
             have hmap2 : ((C'.sub i').comap π).map π =
                 (((C'.sub i').comap π).map (QuotientAddGroup.mk' K.1)).map
                   eK.toAddMonoidHom := by
               rw [← AddSubgroup.map_map]
             have h1 := QuotientAddGroup.quotientQuotientEquivQuotient K.1
               ((C'.sub i').comap π) hKle
             have h2 := QuotientAddGroup.congr
               (((C'.sub i').comap π).map (QuotientAddGroup.mk' K.1))
               (C'.sub i') eK (hmap2.symm.trans hmap)
             exact ⟨((h1.symm.trans h2).trans ei').trans
               (addEquivPGroupOfEq p (hPrefix i').symm)⟩ },
       by
         change Fin.lastCases (motive := fun _ ↦ AddSubgroup G) ⊥
           (fun i ↦ (C'.sub i).comap π) (Fin.last k).castSucc = K.1
         rw [Fin.lastCases_castSucc, C'.sub_last]
         exact hker_π⟩
    left_inv := fun ⟨C, hCK⟩ ↦ Subtype.ext <| by
      apply SubChain.ext
      funext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · change Fin.lastCases (motive := fun _ ↦ AddSubgroup G) ⊥
            (fun j ↦ ((C.sub j.castSucc).map π).comap π)
            (Fin.last (k + 1)) = C.sub (Fin.last (k + 1))
        rw [Fin.lastCases_last, C.sub_last]
      · change Fin.lastCases (motive := fun _ ↦ AddSubgroup G) ⊥
            (fun j ↦ ((C.sub j.castSucc).map π).comap π)
            i'.castSucc = C.sub i'.castSucc
        rw [Fin.lastCases_castSucc]
        have hKle : K.1 ≤ C.sub i'.castSucc :=
          hCK ▸ C.antitone_sub (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i'))
        ext x
        change π x ∈ (C.sub i'.castSucc).map π ↔ x ∈ C.sub i'.castSucc
        constructor
        · rintro ⟨g, hg, hgx⟩
          have hsub : x - g ∈ K.1 := by
            have h0 : π (x - g) = 0 := by rw [map_sub, hgx, sub_self]
            exact hker_π ▸ AddMonoidHom.mem_ker.mpr h0
          have := (C.sub i'.castSucc).add_mem (hKle hsub) hg
          rwa [sub_add_cancel] at this
        · intro hx
          exact ⟨x, hx, rfl⟩
    right_inv := fun C' ↦ by
      apply SubChain.ext
      funext i
      change (Fin.lastCases (motive := fun _ ↦ AddSubgroup G) ⊥
          (fun j ↦ (C'.sub j).comap π) i.castSucc).map π = C'.sub i
      rw [Fin.lastCases_castSucc]
      exact hmap_comap (C'.sub i) }

/-- Exact cardinality of `SubChain p lam`: the product of quotient subgroup counts along the
chain $\lambda^{(k)} \to \lambda^{(k-1)} \to \dots \to \lambda^{(1)} \to \emptyset$. -/
private lemma natCard_subChain (p : ℕ) [Fact p.Prime] :
    ∀ {k : ℕ} (lam : Fin k → YoungDiagram),
      Nat.card (SubChain p lam) =
        ∏ j : Fin k, quotSubgroupCount p (diagramExt lam j.succ) (diagramExt lam j.castSucc)
  | 0, lam => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hlast0 : diagramExt lam (Fin.last 0) = ⊥ := rfl
    have hbot : (⊤ : AddSubgroup (pGroupOfDiagram p (diagramExt lam (Fin.last 0)))) = ⊥ := by
      have : Subsingleton (pGroupOfDiagram p (diagramExt lam (Fin.last 0))) :=
        (Nat.card_eq_one_iff_unique.mp (by rw [hlast0, natCard_pGroupOfDiagram]; simp)).1
      ext x
      simp only [AddSubgroup.mem_top, AddSubgroup.mem_bot, true_iff]
      exact Subsingleton.elim x 0
    have : Unique (SubChain p lam) :=
      { default :=
          { sub := fun _ ↦ ⊥
            sub_zero := hbot.symm
            sub_last := rfl
            step_le := fun j ↦ j.elim0
            quot_type := fun i ↦ by
              obtain rfl : i = 0 := Fin.eq_zero i
              exact ⟨QuotientAddGroup.quotientBot⟩ }
        uniq := fun C ↦ by
          ext i x
          obtain rfl : i = Fin.last 0 := Fin.eq_zero i
          rw [C.sub_last] }
    exact Nat.card_unique
  | k + 1, lam => by
    classical
    let lam' : Fin k → YoungDiagram := fun j ↦ lam j.castSucc
    let G := pGroupOfDiagram p (diagramExt lam (Fin.last (k + 1)))
    have _ : Finite G := finite_pGroupOfDiagram p _
    let Hk := {K : AddSubgroup G //
      Nonempty ((G ⧸ K) ≃+ pGroupOfDiagram p (diagramExt lam (Fin.last k).castSucc))}
    have _ : Finite (AddSubgroup G) :=
      Finite.of_injective (fun H : AddSubgroup G ↦ (H : Set G)) SetLike.coe_injective
    have _ : Fintype Hk := Fintype.ofFinite Hk
    have _ : Finite (SubChain p lam) := finite_subChain p lam
    have _ : ∀ K : Hk, Finite {C : SubChain p lam // C.sub (Fin.last k).castSucc = K.1} :=
      fun _ ↦ inferInstance
    let proj : SubChain p lam → Hk := fun C ↦
      ⟨C.sub (Fin.last k).castSucc, C.quot_type (Fin.last k).castSucc⟩
    let eSig : SubChain p lam ≃
        Σ K : Hk, {C : SubChain p lam // C.sub (Fin.last k).castSucc = K.1} :=
      { toFun := fun C ↦ ⟨proj C, ⟨C, rfl⟩⟩
        invFun := fun z ↦ z.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨K, ⟨C, hC⟩⟩ ↦ by
          have hproj : proj C = K := Subtype.ext hC
          cases hproj
          rfl }
    have hcard_eq : Nat.card (SubChain p lam) = Nat.card Hk * Nat.card (SubChain p lam') := by
      rw [Nat.card_congr eSig, Nat.card_sigma]
      have hfib : ∀ K : Hk,
          Nat.card {C : SubChain p lam // C.sub (Fin.last k).castSucc = K.1} =
            Nat.card (SubChain p lam') := fun K ↦
        Nat.card_congr (subChainFiberEquiv p lam K)
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    rw [hcard_eq, natCard_subChain p lam', Fin.prod_univ_castSucc, mul_comm]
    have hHk : Nat.card Hk =
        quotSubgroupCount p (diagramExt lam (Fin.last k).succ)
          (diagramExt lam (Fin.last k).castSucc) := rfl
    rw [hHk]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : diagramExt lam' j.succ = diagramExt lam j.castSucc.succ := rfl
    have h2 : diagramExt lam' j.castSucc = diagramExt lam j.castSucc.castSucc :=
      (Fin.cases rfl (fun _ ↦ rfl) j.castSucc :
        diagramExt lam j.castSucc.castSucc = diagramExt lam' j.castSucc).symm
    rw [h1, h2]

private lemma sum_inv_stabilizer_eq_card_div_real {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] [Fintype (MulAction.orbitRel.Quotient G X)] :
    ∑ ω : MulAction.orbitRel.Quotient G X,
        (Nat.card (MulAction.stabilizer G (Quotient.out ω)) : ℝ)⁻¹ =
      (Nat.card X : ℝ) / Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype X := Fintype.ofFinite X
  have hGne : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have horb_stab : ∀ ω : MulAction.orbitRel.Quotient G X,
      (Nat.card (MulAction.stabilizer G (Quotient.out ω)) : ℝ)⁻¹ =
        (Nat.card (MulAction.orbit G (Quotient.out ω)) : ℝ) / Nat.card G := fun ω ↦ by
    have hmul : Nat.card (MulAction.orbit G (Quotient.out ω)) *
        Nat.card (MulAction.stabilizer G (Quotient.out ω)) = Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (Quotient.out ω)
    have hstab_ne : (Nat.card (MulAction.stabilizer G (Quotient.out ω)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := MulAction.stabilizer G (Quotient.out ω))).ne'
    have hq : (Nat.card (MulAction.orbit G (Quotient.out ω)) : ℝ) *
        Nat.card (MulAction.stabilizer G (Quotient.out ω)) = Nat.card G := by exact_mod_cast hmul
    rw [inv_eq_one_div, div_eq_div_iff hstab_ne hGne, one_mul, hq]
  simp_rw [horb_stab, ← Finset.sum_div]
  congr 1
  have hpart : ∑ ω : MulAction.orbitRel.Quotient G X,
      Nat.card (MulAction.orbit G (Quotient.out ω)) = Nat.card X := by
    let eFib := (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel G X))).symm
    have hfib : ∀ ω : MulAction.orbitRel.Quotient G X,
        {x : X // Quotient.mk (MulAction.orbitRel G X) x = ω} ≃
          MulAction.orbit G (Quotient.out ω) := fun ω ↦
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, MulAction.orbitRel_apply.mp
          (Quotient.exact (hx.trans (Quotient.out_eq ω).symm))⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, (Quotient.sound (MulAction.orbitRel_apply.mpr hx)).trans
          (Quotient.out_eq ω)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard := Nat.card_congr eFib
    rw [Nat.card_sigma] at hcard
    rw [hcard]
    exact Finset.sum_congr rfl fun ω _ ↦ (Nat.card_congr (hfib ω)).symm
  exact_mod_cast hpart

/-- **Exact orbit-stabilizer chain count for flags of prescribed type**:
$$\sum_{\mathbf{G} \sim (\lambda^{(1)}, \dots, \lambda^{(k)})} \frac{1}{|\mathrm{Aut}(\mathbf{G})|}
= \frac{1}{|\mathrm{Aut}(G_{\lambda^{(k)}})|}
\prod_{j = 1}^k \#\{K \le G_{\lambda^{(j)}} : G_{\lambda^{(j)}} / K \simeq G_{\lambda^{(j-1)}}\}.$$
-/
theorem sum_inv_autCard_hasType (p : ℕ) [Fact p.Prime] {k : ℕ} (lam : Fin k → YoungDiagram)
    [Fintype {x : FlagClass ℤ_[p] k // x.HasType p lam}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.HasType p lam}, (x.1.autCard : ℝ)⁻¹) =
      (Nat.card (pGroupOfDiagram p (diagramExt lam (Fin.last k)) ≃+
          pGroupOfDiagram p (diagramExt lam (Fin.last k))) : ℝ)⁻¹ *
        ∏ j : Fin k,
          (quotSubgroupCount p (diagramExt lam j.succ) (diagramExt lam j.castSucc) : ℝ) := by
  let _ := instMulActionAutSubChain p lam
  let G := pGroupOfDiagram p (diagramExt lam (Fin.last k))
  let AutG := Multiplicative (AddAut G)
  have _ : Finite G := finite_pGroupOfDiagram p _
  have _ : Finite AutG := Finite.of_equiv _ Multiplicative.ofAdd
  have _ : Finite (SubChain p lam) := finite_subChain p lam
  let eOrb := orbitQuotientSubChainEquivHasType p lam
  let _ : Fintype (MulAction.orbitRel.Quotient AutG (SubChain p lam)) :=
    Fintype.ofEquiv _ eOrb.symm
  rw [← Equiv.sum_comp eOrb]
  have hterm : ∀ ω : MulAction.orbitRel.Quotient AutG (SubChain p lam),
      ((eOrb ω).1.autCard : ℝ)⁻¹ =
        (Nat.card (MulAction.stabilizer AutG (Quotient.out ω)) : ℝ)⁻¹ :=
    fun ω ↦ by
      have hval : (eOrb ω).1 = toFlagClass (flagOfSubChain p (Quotient.out ω)) := by
        conv_lhs => rw [(Quotient.out_eq ω).symm]
        rfl
      rw [hval, FlagClass.autCard_toFlagClass,
        ← Nat.card_congr (stabilizerSubChainEquivAut p (Quotient.out ω)).toEquiv]
  simp_rw [hterm]
  have hcardAut : Nat.card AutG = Nat.card (G ≃+ G) := Nat.card_congr Multiplicative.toAdd
  rw [sum_inv_stabilizer_eq_card_div_real, natCard_subChain p lam, Nat.cast_prod, div_eq_inv_mul,
    hcardAut]

/-- **Hall--Littlewood identity for `sum_inv_autCard_hasType`**: for any prime $p$, $k \in
\mathbb{N}$, parameters $t : \mathrm{Fin}\,k \to \mathbb{R}$, and Young diagrams
$\lambda^{(1)}, \dots, \lambda^{(k)}$ (with $\lambda^{(0)} = \emptyset$), telescoping the
intermediate $a_{\lambda^{(j)}}(p)$ and $p^{n(\lambda^{(j)})}$ factors gives
$$\sum_{\mathbf{G} \sim \lambda}
  \frac{\prod_{j=1}^k t_j^{n_j(\mathbf{G})}}{|\mathrm{Aut}(\mathbf{G})|}
= p^{-n(\lambda^{(k)})} \prod_{j=1}^k
    P_{\lambda^{(j)}/\lambda^{(j-1)}}(t_j p^{-1}, t_j p^{-2}, \dots; p^{-1}).$$ -/
theorem sum_inv_autCard_hasType_eq_hl (p : ℕ) [hp : Fact p.Prime] {k : ℕ}
    (t : Fin k → ℝ) (lam : Fin k → YoungDiagram)
    [Fintype {x : FlagClass ℤ_[p] k // x.HasType p lam}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.HasType p lam},
        (∏ j : Fin k, t j ^ x.1.stepExp p j) / (x.1.autCard : ℝ)) =
      (p : ℝ) ^ (-((diagramExt lam (Fin.last k)).rowWeight : ℤ)) *
        ∏ j : Fin k, skewHallLittlewoodPEval p (diagramExt lam j.succ)
          (diagramExt lam j.castSucc) (t j) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hstep : ∀ x : {x : FlagClass ℤ_[p] k // x.HasType p lam},
      (∏ j : Fin k, t j ^ x.1.stepExp p j) / (x.1.autCard : ℝ) =
        (∏ j : Fin k, t j ^ ((diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card)) *
          (x.1.autCard : ℝ)⁻¹ := fun x ↦ by
    rw [div_eq_mul_inv]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [FlagClass.stepExp_of_hasType x.2 j]
  simp_rw [hstep, ← Finset.mul_sum, sum_inv_autCard_hasType p lam,
    natCard_addEquiv_pGroupOfDiagram p (diagramExt lam (Fin.last k))]
  have hskew : ∀ j : Fin k,
      skewHallLittlewoodPEval p (diagramExt lam j.succ) (diagramExt lam j.castSucc) (t j) =
        t j ^ ((diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card) *
          (hlCentralizerA (diagramExt lam j.castSucc) (p : ℝ) /
            hlCentralizerA (diagramExt lam j.succ) (p : ℝ)) *
          (p : ℝ) ^ (((diagramExt lam j.succ).rowWeight : ℤ) -
            ((diagramExt lam j.castSucc).rowWeight : ℤ)) *
          (quotSubgroupCount p (diagramExt lam j.succ) (diagramExt lam j.castSucc) : ℝ) := fun j ↦
    skewHallLittlewoodPEval_eq_quotSubgroupCount p _ _ (t j)
  simp_rw [hskew, Finset.prod_mul_distrib]
  have htelA : (∏ j : Fin k,
      hlCentralizerA (diagramExt lam j.castSucc) (p : ℝ) /
        hlCentralizerA (diagramExt lam j.succ) (p : ℝ)) =
      (hlCentralizerA (diagramExt lam (Fin.last k)) (p : ℝ))⁻¹ := by
    have hA_ne : ∀ i : Fin (k + 1), hlCentralizerA (diagramExt lam i) (p : ℝ) ≠ 0 := fun i ↦
      (TauCeti.hlCentralizerA_pos (diagramExt lam i) hp1).ne'
    have hprod : ∀ m : ℕ, ∀ (f : Fin (m + 1) → ℝ), (∀ i, f i ≠ 0) →
        (∏ j : Fin m, f j.castSucc / f j.succ) = f 0 / f (Fin.last m) := by
      intro m
      induction m with
      | zero => intro f hf; simp [div_self (hf 0)]
      | succ m ih =>
        intro f hf
        rw [Fin.prod_univ_castSucc]
        have hstep_eq : (∏ i : Fin m, f i.castSucc.castSucc / f i.castSucc.succ) =
            ∏ i : Fin m, f i.castSucc.castSucc / f i.succ.castSucc :=
          Finset.prod_congr rfl fun _ _ ↦ rfl
        rw [hstep_eq, ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)]
        have h1 : f (Fin.last m).castSucc ≠ 0 := hf _
        have hcast0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 1 + 1)) := rfl
        have hsuccL : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hcast0, hsuccL]
        field_simp [h1, hf (Fin.last (m + 1))]
    rw [hprod k (fun i ↦ hlCentralizerA (diagramExt lam i) (p : ℝ)) hA_ne,
      diagramExt_zero, TauCeti.hlCentralizerA_bot, one_div]
  have htelP : (∏ j : Fin k,
      (p : ℝ) ^ (((diagramExt lam j.succ).rowWeight : ℤ) -
        ((diagramExt lam j.castSucc).rowWeight : ℤ))) =
      (p : ℝ) ^ ((diagramExt lam (Fin.last k)).rowWeight : ℤ) := by
    have hprod : ∀ m : ℕ, ∀ (f : Fin (m + 1) → ℤ),
        (∏ j : Fin m, (p : ℝ) ^ (f j.succ - f j.castSucc)) = (p : ℝ) ^ (f (Fin.last m) - f 0) := by
      intro m
      induction m with
      | zero => intro f; simp
      | succ m ih =>
        intro f
        rw [Fin.prod_univ_castSucc]
        have hstep_eq : (∏ i : Fin m, (p : ℝ) ^ (f i.castSucc.succ - f i.castSucc.castSucc)) =
            ∏ i : Fin m, (p : ℝ) ^ (f i.succ.castSucc - f i.castSucc.castSucc) :=
          Finset.prod_congr rfl fun _ _ ↦ rfl
        rw [hstep_eq, ih (fun i ↦ f i.castSucc), ← zpow_add₀ hp0]
        congr 1
        have hcast0 : f (Fin.castSucc (0 : Fin (m + 1))) = f 0 := rfl
        have hsuccL : f (Fin.last m).succ = f (Fin.last (m + 1)) := rfl
        rw [hcast0, hsuccL]
        ring
    have hbot_rw : (⊥ : YoungDiagram).rowWeight = 0 := by
      rw [YoungDiagram.rowWeight_eq_sum_range_rowLen_zero]
      simp
    rw [hprod k (fun i ↦ ((diagramExt lam i).rowWeight : ℤ)), diagramExt_zero,
      hbot_rw, Nat.cast_zero, sub_zero]
  rw [htelA, htelP]
  have hcancel : (p : ℝ) ^ (-((diagramExt lam (Fin.last k)).rowWeight : ℤ)) *
      (p : ℝ) ^ ((diagramExt lam (Fin.last k)).rowWeight : ℤ) = 1 := by
    rw [← zpow_add₀ hp0, neg_add_cancel, zpow_zero]
  calc (∏ j : Fin k, t j ^ ((diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card)) *
        ((hlCentralizerA (diagramExt lam (Fin.last k)) (p : ℝ))⁻¹ *
          ∏ j : Fin k,
            (quotSubgroupCount p (diagramExt lam j.succ) (diagramExt lam j.castSucc) : ℝ))
      = 1 * ((∏ j : Fin k,
          t j ^ ((diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card)) *
          (hlCentralizerA (diagramExt lam (Fin.last k)) (p : ℝ))⁻¹ *
          ∏ j : Fin k,
            (quotSubgroupCount p (diagramExt lam j.succ) (diagramExt lam j.castSucc) : ℝ)) := by
        ring
    _ = _ := by rw [← hcancel]; ring

end ChainCount

/-! ### 3. Proposition 5.1 and Equation (5.2) -/

section Proposition51

/-- **Van Peski / Hall--Littlewood process formula (finite $n$)**
(`\cite[Prop.~2.6]{vanpeski2021limits}` with $q = 0$, $a^{(i)}_j = t_i p^{-j}$,
$\mathbf{b} = (1, p^{-1}, \dots, p^{-(n-1)})$, $t = p^{-1}$):
$$\left(\prod_{j=1}^k \prod_{i=1}^n (1 - p^{-i} t_j)\right)
  Q_{\lambda^{(k)}}(1, p^{-1}, \dots, p^{-(n-1)}; p^{-1})
  \prod_{j=1}^k P_{\lambda^{(j)} / \lambda^{(j-1)}}(t_j p^{-1}, t_j p^{-2}, \dots; p^{-1}),$$
where $Q_\mu(\mathbf{b}; p^{-1}) = b_\mu(p^{-1})\, P_\mu(\mathbf{b}; p^{-1})$. -/
noncomputable def hlJointProbFinite (p : ℕ) (n k : ℕ) (t : Fin k → ℝ)
    (lam : Fin k → YoungDiagram) : ℝ :=
  (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j)) *
    (hlB (diagramExt lam (Fin.last k)) (p : ℝ)⁻¹ *
      MvPolynomial.eval (fun i : Fin n ↦ ((p : ℝ)⁻¹) ^ (i : ℕ))
        (hallLittlewoodP ℝ n (diagramExt lam (Fin.last k)) (p : ℝ)⁻¹)) *
    ∏ j : Fin k, skewHallLittlewoodPEval p (diagramExt lam j.succ)
      (diagramExt lam j.castSucc) (t j)

/-- **Van Peski / Hall--Littlewood process formula (limiting $n \to \infty$ form)**:
$$\left(\prod_{j=1}^k \prod_{i=1}^\infty (1 - p^{-i} t_j)\right)
  \left(p^{|\lambda^{(k)}|} Q_{\lambda^{(k)}}(p^{-1}, p^{-2}, \dots; p^{-1})\right)
  \prod_{j=1}^k P_{\lambda^{(j)} / \lambda^{(j-1)}}(t_j p^{-1}, t_j p^{-2}, \dots; p^{-1}),$$
where $p^{|\mu|} Q_\mu(p^{-1}, p^{-2}, \dots; p^{-1}) = Q_\mu(1, p^{-1}, p^{-2}, \dots; p^{-1}) =
p^{-n(\mu)}$. -/
noncomputable def hlJointProbInf (p : ℕ) (k : ℕ) (t : Fin k → ℝ)
    (lam : Fin k → YoungDiagram) : ℝ :=
  (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)) *
    ((p : ℝ) ^ (diagramExt lam (Fin.last k)).card *
      principalPsumSpec ℝ (p : ℝ)
        (DirectSum.of _ (diagramExt lam (Fin.last k)).card
          (stableHallLittlewoodQ ℝ (shapePartition (diagramExt lam (Fin.last k))) (p : ℝ)⁻¹))) *
    ∏ j : Fin k, skewHallLittlewoodPEval p (diagramExt lam j.succ)
      (diagramExt lam j.castSucc) (t j)

/-- **Proposition 5.1**: for any prime $p$, $n, k \in \mathbb{N}$,
parameters $t : \mathrm{Fin}\,k \to \mathbb{R}$, and partitions $\lambda^{(1)}, \dots,
\lambda^{(k)}$, the joint type probability under $P_{n, (t_1, \dots, t_k)}$ equals the
Hall--Littlewood process weight of Van Peski (`\cite[Prop.~2.6]{vanpeski2021limits}` with
$q = 0$, $a^{(i)}_j = t_i p^{-j}$, $\mathbf{b} = (1, p^{-1}, \dots, p^{-(n-1)})$, $t = p^{-1}$):
$$\sum_{\mathbf{G} \sim (\lambda^{(1)}, \dots, \lambda^{(k)})} P_{n, (t_1, \dots, t_k)}(\mathbf{G})
= \left(\prod_{j=1}^k \prod_{i=1}^n (1 - p^{-i} t_j)\right)
  Q_{\lambda^{(k)}}(1, p^{-1}, \dots, p^{-(n-1)}; p^{-1})
  \prod_{j=1}^k P_{\lambda^{(j)} / \lambda^{(j-1)}}(t_j p^{-1}, t_j p^{-2}, \dots; p^{-1}).$$ -/
theorem jointTypeProbFinite_eq_hl (p : ℕ) [hp : Fact p.Prime] (n k : ℕ) (t : Fin k → ℝ)
    (lam : Fin k → YoungDiagram)
    [Fintype {x : FlagClass ℤ_[p] k // x.HasType p lam}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.HasType p lam}, flagWeightFinite p n k t x.1) =
      hlJointProbFinite p n k t lam := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have ht0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hp1)
  have ht1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  unfold hlJointProbFinite
  rw [hallLittlewoodQ_eval_geom n (diagramExt lam (Fin.last k)) ht0 ht1]
  by_cases hlen : (diagramExt lam (Fin.last k)).colLen 0 ≤ n
  · rw [ite_eq_left hlen]
    have hterm : ∀ x : {x : FlagClass ℤ_[p] k // x.HasType p lam},
        flagWeightFinite p n k t x.1 =
          ((∏ j : Fin k, t j ^ x.1.stepExp p j) / (x.1.autCard : ℝ)) *
            ((∏ i ∈ Finset.Icc (n - (diagramExt lam (Fin.last k)).colLen 0 + 1) n,
                (1 - (p : ℝ)⁻¹ ^ i)) *
              (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j))) := fun x ↦ by
      have hfin : x.1.IsFinite := FlagClass.isFinite_of_hasType x.2
      have hrk : x.1.rank p = (diagramExt lam (Fin.last k)).colLen 0 :=
        FlagClass.rank_of_hasType x.2
      rw [flagWeightFinite_of_isFinite_le hfin (hrk ▸ hlen), hrk, mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, sum_inv_autCard_hasType_eq_hl p t lam]
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    ring
  · rw [ite_eq_right hlen, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hrk : x.1.rank p = (diagramExt lam (Fin.last k)).colLen 0 :=
      FlagClass.rank_of_hasType x.2
    exact flagWeightFinite_eq_zero_of_not fun h ↦ hlen (hrk ▸ h.2)

/-- **Proposition 5.1 (`\label{prop:joint}`, $t_i = 1$ specialization / Van Peski Cor. 3.4)**:
for independent Haar-random square matrices $M_1, \dots, M_k \in \mathrm{Mat}_n(\mathbb{Z}_p)$,
the joint probability that $\mathrm{coker}(M_1 \cdots M_j) \simeq G_{\lambda^{(j)}}$ for all $j$
equals the $t_j = 1$ specialization of the Hall--Littlewood process formula. -/
theorem jointTypeProbFinite_one_eq_hl (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (n k : ℕ) (lam : Fin k → YoungDiagram)
    [Fintype {x : FlagClass ℤ_[p] k // x.HasType p lam}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.HasType p lam},
        (Measure.addHaarProb (Fin k → Matrix (Fin n) (Fin n) ℤ_[p])).real
          {M | toFlagClass (cokerFlag (d := fun _ ↦ n) M) = x.1}) =
      hlJointProbFinite p n k (fun _ ↦ 1) lam := by
  have h1 := jointTypeProbFinite_eq_hl p n k (fun _ ↦ 1) lam
  simp_rw [flagWeightFinite_one_eq_prob_sq p n k] at h1
  exact h1

/-- **Equation (5.2)**: ratio identity relating the general-$t$ joint type probability under
$P_{n, (t_1, \dots, t_k)}$ to the $t_j = 1$ specialization $P_{n, (1, \dots, 1)}$:
$$\sum_{\mathbf{G} \sim \lambda} P_{n, (t_1, \dots, t_k)}(\mathbf{G}) =
  \left(\prod_{j=1}^k t_j^{|\lambda^{(j)}| - |\lambda^{(j-1)}|}
    \prod_{i=1}^n \frac{1 - p^{-i} t_j}{1 - p^{-i}}\right)
  \sum_{\mathbf{G} \sim \lambda} P_{n, (1, \dots, 1)}(\mathbf{G}).$$ -/
theorem jointTypeProbFinite_eq_ratio_mul_one (p : ℕ) [hp : Fact p.Prime] (n k : ℕ)
    (t : Fin k → ℝ) (lam : Fin k → YoungDiagram)
    [Fintype {x : FlagClass ℤ_[p] k // x.HasType p lam}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.HasType p lam}, flagWeightFinite p n k t x.1) =
      (∏ j : Fin k,
          t j ^ ((diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card) *
            ∏ i ∈ Finset.Icc 1 n, ((1 - (p : ℝ)⁻¹ ^ i * t j) / (1 - (p : ℝ)⁻¹ ^ i))) *
        (∑ x : {x : FlagClass ℤ_[p] k // x.HasType p lam},
          flagWeightFinite p n k (fun _ ↦ 1) x.1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hdenom : ∀ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i : ℝ) ≠ 0 := fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hlt : (p : ℝ)⁻¹ ^ i < 1 := pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ hp1) (by omega)
    linarith
  have hprod_div : ∀ j : Fin k,
      (∏ i ∈ Finset.Icc 1 n, ((1 - (p : ℝ)⁻¹ ^ i * t j) / (1 - (p : ℝ)⁻¹ ^ i))) *
        (∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) =
      ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j) := fun j ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ div_mul_cancel₀ _ (hdenom i hi)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hfin : x.1.IsFinite := FlagClass.isFinite_of_hasType x.2
  by_cases hrk : x.1.rank p ≤ n
  · rw [flagWeightFinite_of_isFinite_le hfin hrk, flagWeightFinite_of_isFinite_le hfin hrk]
    simp only [one_pow, Finset.prod_const_one, mul_one]
    have hstep : ∏ j : Fin k, t j ^ x.1.stepExp p j =
        ∏ j : Fin k, t j ^ ((diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [FlagClass.stepExp_of_hasType x.2 j]
    rw [hstep, Finset.prod_mul_distrib]
    have hprod_all : (∏ j : Fin k,
          ∏ i ∈ Finset.Icc 1 n, ((1 - (p : ℝ)⁻¹ ^ i * t j) / (1 - (p : ℝ)⁻¹ ^ i))) *
        (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i)) =
        ∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i * t j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ hprod_div j
    calc _ = ((∏ j : Fin k,
              t j ^ ((diagramExt lam j.succ).card - (diagramExt lam j.castSucc).card)) /
            (x.1.autCard : ℝ)) *
          (∏ i ∈ Finset.Icc (n - x.1.rank p + 1) n, (1 - (p : ℝ)⁻¹ ^ i)) *
          ((∏ j : Fin k,
              ∏ i ∈ Finset.Icc 1 n, ((1 - (p : ℝ)⁻¹ ^ i * t j) / (1 - (p : ℝ)⁻¹ ^ i))) *
            (∏ j : Fin k, ∏ i ∈ Finset.Icc 1 n, (1 - (p : ℝ)⁻¹ ^ i))) := by
          rw [hprod_all]
      _ = _ := by ring
  · rw [flagWeightFinite_eq_zero_of_not fun h ↦ hrk h.2,
      flagWeightFinite_eq_zero_of_not fun h ↦ hrk h.2, mul_zero]

/-- **Proposition 5.1 (limiting $P_{\infty, t}$ form)**:
$$\sum_{\mathbf{G} \sim (\lambda^{(1)}, \dots, \lambda^{(k)})}
  P_{\infty, (t_1, \dots, t_k)}(\mathbf{G})
= \left(\prod_{j=1}^k \prod_{i=1}^\infty (1 - p^{-i} t_j)\right)
  \left(p^{|\lambda^{(k)}|} Q_{\lambda^{(k)}}(p^{-1}, p^{-2}, \dots; p^{-1})\right)
  \prod_{j=1}^k P_{\lambda^{(j)} / \lambda^{(j-1)}}(t_j p^{-1}, t_j p^{-2}, \dots; p^{-1}).$$ -/
theorem jointTypeProbInf_eq_hl (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (t : Fin k → ℝ)
    (lam : Fin k → YoungDiagram)
    [Fintype {x : FlagClass ℤ_[p] k // x.HasType p lam}] :
    (∑ x : {x : FlagClass ℤ_[p] k // x.HasType p lam}, flagWeightInf p k t x.1) =
      hlJointProbInf p k t lam := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hterm : ∀ x : {x : FlagClass ℤ_[p] k // x.HasType p lam},
      flagWeightInf p k t x.1 =
        ((∏ j : Fin k, t j ^ x.1.stepExp p j) / (x.1.autCard : ℝ)) *
          (∏ j : Fin k, ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1) * t j)) := fun x ↦
    flagWeightInf_of_isFinite (FlagClass.isFinite_of_hasType x.2)
  simp_rw [hterm, ← Finset.sum_mul, sum_inv_autCard_hasType_eq_hl p t lam]
  unfold hlJointProbInf
  rw [principalPsumSpec_stableHallLittlewoodQ, TauCeti.ofPartition_shapePartition]
  have hpow : (p : ℝ) ^ (diagramExt lam (Fin.last k)).card *
      ((p : ℝ)⁻¹) ^ ((diagramExt lam (Fin.last k)).card +
        (diagramExt lam (Fin.last k)).rowWeight) =
      (p : ℝ) ^ (-((diagramExt lam (Fin.last k)).rowWeight : ℤ)) := by
    rw [pow_add, inv_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul,
      ← zpow_natCast, ← zpow_neg]
  rw [hpow]
  ring

end Proposition51

/-! ### 4. Concrete Non-Vacuity Witnesses ($p = 2$, $k = 2$, $n = 2$) -/

section Witnesses

/-- Concrete Young diagram for the cyclic $p$-group $\mathbb{Z}/p\mathbb{Z}$ (single box `(1)`). -/
def singleBoxDiagram : YoungDiagram :=
  YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)

private lemma singleBoxDiagram_eq_singleCol : singleBoxDiagram = TauCeti.singleCol 1 := by
  ext ⟨i, j⟩
  change (i, j) ∈ singleBoxDiagram ↔ (i, j) ∈ TauCeti.singleCol 1
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    singleBoxDiagram, YoungDiagram.rowLen_ofPartition, TauCeti.rowLen_singleCol]
  have hsort : (Nat.Partition.indiscrete 1).parts.sort (· ≥ ·) = [1] := by
    simp [Nat.Partition.indiscrete]
  rw [hsort]
  rcases i with _ | i <;> simp

private lemma singleBoxDiagram_card : singleBoxDiagram.card = 1 :=
  YoungDiagram.card_ofPartition (Nat.Partition.indiscrete 1)

private lemma singleBoxDiagram_rowLen_zero : singleBoxDiagram.rowLen 0 = 1 := by
  rw [singleBoxDiagram_eq_singleCol, TauCeti.rowLen_singleCol]
  simp

private lemma singleBoxDiagram_colLen_zero : singleBoxDiagram.colLen 0 = 1 := by
  rw [singleBoxDiagram_eq_singleCol, TauCeti.colLen_zero_singleCol]

private lemma singleBoxDiagram_rowWeight : singleBoxDiagram.rowWeight = 0 := by
  rw [YoungDiagram.rowWeight_eq_sum_range_rowLen_zero, singleBoxDiagram_rowLen_zero]
  simp [singleBoxDiagram_colLen_zero]

private lemma quotSubgroupCount_bot_eq_one (p : ℕ) [Fact p.Prime] (lam : YoungDiagram) :
    quotSubgroupCount p lam ⊥ = 1 := by
  have _ : Subsingleton (pGroupOfDiagram p ⊥) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [natCard_pGroupOfDiagram]; simp)).1
  have _ : Unique (pGroupOfDiagram p ⊥) := Unique.mk' _
  have _ : Subsingleton (pGroupOfDiagram p lam ⧸ (⊤ : AddSubgroup (pGroupOfDiagram p lam))) :=
    ⟨Quotient.ind₂ fun _ _ ↦ QuotientAddGroup.eq.mpr trivial⟩
  have _ : Unique (pGroupOfDiagram p lam ⧸ (⊤ : AddSubgroup (pGroupOfDiagram p lam))) :=
    Unique.mk' _
  have _ : Unique {K : AddSubgroup (pGroupOfDiagram p lam) //
      Nonempty ((pGroupOfDiagram p lam ⧸ K) ≃+ pGroupOfDiagram p ⊥)} :=
    { default := ⟨⊤, ⟨AddEquiv.mk (Equiv.ofUnique _ _) (fun _ _ ↦ Subsingleton.elim _ _)⟩⟩
      uniq := fun ⟨K, ⟨e⟩⟩ ↦ Subtype.ext <| eq_top_iff.mpr fun x _ ↦
        (QuotientAddGroup.eq_zero_iff x).mp (e.injective (Subsingleton.elim _ _)) }
  exact Nat.card_unique

private lemma quotSubgroupCount_self (p : ℕ) [hp : Fact p.Prime] (lam : YoungDiagram) :
    quotSubgroupCount p lam lam = 1 := by
  have _ : Finite (pGroupOfDiagram p lam) := finite_pGroupOfDiagram p lam
  have hbot : ∀ (K : AddSubgroup (pGroupOfDiagram p lam)),
      (pGroupOfDiagram p lam ⧸ K) ≃+ pGroupOfDiagram p lam → K = ⊥ := fun K e ↦ by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    rw [Nat.card_congr e.toEquiv, natCard_pGroupOfDiagram] at hlag
    have hK1 : Nat.card K = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos lam.card) (by rw [mul_one, ← hlag])
    have _ : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hK1).1
    exact eq_bot_iff.mpr fun x hx ↦
      AddSubgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 0))
  have _ : Unique {K : AddSubgroup (pGroupOfDiagram p lam) //
      Nonempty ((pGroupOfDiagram p lam ⧸ K) ≃+ pGroupOfDiagram p lam)} :=
    ⟨⟨⟨⊥, ⟨QuotientAddGroup.quotientBot⟩⟩⟩, fun ⟨K, ⟨e⟩⟩ ↦ Subtype.ext (hbot K e)⟩
  exact Nat.card_unique

private lemma hlCentralizerA_singleBox_two : hlCentralizerA singleBoxDiagram ((2 : ℕ) : ℝ) = 1 := by
  rw [TauCeti.hlCentralizerA_def, singleBoxDiagram_card, singleBoxDiagram_rowWeight,
    TauCeti.hlB_eq_prod_Icc, singleBoxDiagram_rowLen_zero]
  have hcol1 : singleBoxDiagram.colLen 1 = 0 :=
    TauCeti.colLen_eq_zero_of_rowLen_le (by rw [singleBoxDiagram_rowLen_zero])
  simp [singleBoxDiagram_colLen_zero, hcol1]
  norm_num

/-- Concrete non-vacuity witness for $p = 2$, $k = 2$, and the non-trivial flag type
$(\lambda^{(1)}, \lambda^{(2)}) = ((1), (1))$ (corresponding to
$\mathbb{Z}/2\mathbb{Z} \twoheadrightarrow \mathbb{Z}/2\mathbb{Z} \twoheadrightarrow 0$):
$\sum_{\mathbf{G} \sim ((1), (1))} |\mathrm{Aut}(\mathbf{G})|^{-1} = 1$. -/
theorem sum_inv_autCard_hasType_two_witness (p : ℕ) [Fact p.Prime] (hp : p = 2)
    [Fintype {x : FlagClass ℤ_[p] 2 // x.HasType p (fun _ : Fin 2 ↦ singleBoxDiagram)}] :
    (∑ x : {x : FlagClass ℤ_[p] 2 // x.HasType p (fun _ : Fin 2 ↦ singleBoxDiagram)},
      (x.1.autCard : ℝ)⁻¹) = 1 := by
  subst hp
  let lam : Fin 2 → YoungDiagram := fun _ ↦ singleBoxDiagram
  rw [sum_inv_autCard_hasType 2 lam, natCard_addEquiv_pGroupOfDiagram 2, Fin.prod_univ_two]
  have hlast : diagramExt lam (Fin.last 2) = singleBoxDiagram := rfl
  rw [hlast, hlCentralizerA_singleBox_two,
    show diagramExt lam (0 : Fin 2).succ = singleBoxDiagram from rfl,
    show diagramExt lam (0 : Fin 2).castSucc = ⊥ from rfl,
    show diagramExt lam (1 : Fin 2).succ = singleBoxDiagram from rfl,
    show diagramExt lam (1 : Fin 2).castSucc = singleBoxDiagram from rfl,
    quotSubgroupCount_bot_eq_one 2 singleBoxDiagram,
    quotSubgroupCount_self 2 singleBoxDiagram]
  norm_num

/-- Concrete non-vacuity witness for **Theorem 1.1** and **Proposition 5.1** at $p = 2$, $n = 2$,
$k = 2$, $t = (1, 1)$, and the non-trivial flag type $\lambda = ((1), (1))$ (i.e.
$\mathbb{Z}/2\mathbb{Z} \twoheadrightarrow \mathbb{Z}/2\mathbb{Z} \twoheadrightarrow 0$):
both the Haar-random $2 \times 2$ matrix product cokernel probability and the Hall--Littlewood
process weight `hlJointProbFinite 2 2 2 (fun _ ↦ 1) lam` equal
$(1 - 2^{-2})(1 - 2^{-1})^2 (1 - 2^{-2})^2 = \frac{27}{256}$. -/
theorem jointTypeProbFinite_two_witness (p : ℕ) [Fact p.Prime] (hp : p = 2)
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    [Fintype {x : FlagClass ℤ_[p] 2 // x.HasType p (fun _ : Fin 2 ↦ singleBoxDiagram)}] :
    (∑ x : {x : FlagClass ℤ_[p] 2 // x.HasType p (fun _ : Fin 2 ↦ singleBoxDiagram)},
        (Measure.addHaarProb (Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[p])).real
          {M | toFlagClass (cokerFlag (d := fun _ ↦ 2) M) = x.1}) = 27 / 256 ∧
      hlJointProbFinite p 2 2 (fun _ ↦ 1) (fun _ ↦ singleBoxDiagram) = 27 / 256 := by
  subst hp
  let lam : Fin 2 → YoungDiagram := fun _ ↦ singleBoxDiagram
  have hhl : (∑ x : {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam},
      (Measure.addHaarProb (Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[2])).real
        {M | toFlagClass (cokerFlag (d := fun _ ↦ 2) M) = x.1}) =
      hlJointProbFinite 2 2 2 (fun _ ↦ 1) lam :=
    jointTypeProbFinite_one_eq_hl 2 2 2 lam
  have hval : (∑ x : {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam},
      flagWeightFinite 2 2 2 (fun _ ↦ 1) x.1) = 27 / 256 := by
    have hterm : ∀ x : {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam},
        flagWeightFinite 2 2 2 (fun _ ↦ 1) x.1 =
          (x.1.autCard : ℝ)⁻¹ * (27 / 256 : ℝ) := fun x ↦ by
      have hfin : x.1.IsFinite := FlagClass.isFinite_of_hasType x.2
      have hrk : x.1.rank 2 = 1 := by
        rw [FlagClass.rank_of_hasType x.2]
        exact singleBoxDiagram_colLen_zero
      rw [flagWeightFinite_of_isFinite_le hfin (by omega), hrk]
      simp only [one_pow, Finset.prod_const_one, one_div, mul_one,
        show Finset.Icc (2 - 1 + 1) 2 = {2} from by decide,
        show Finset.Icc 1 2 = {1, 2} from by decide,
        Finset.prod_singleton, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
        Fin.prod_univ_two]
      norm_num
      ring
    calc
      (∑ x : {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam},
          flagWeightFinite 2 2 2 (fun _ ↦ 1) x.1)
        = ∑ x : {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam},
            (x.1.autCard : ℝ)⁻¹ * (27 / 256 : ℝ) := Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = (∑ x : {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam}, (x.1.autCard : ℝ)⁻¹) *
            (27 / 256 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 27 / 256 := by
        rw [sum_inv_autCard_hasType_two_witness 2 rfl, one_mul]
  have hprob : (∑ x : {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam},
      (Measure.addHaarProb (Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[2])).real
        {M | toFlagClass (cokerFlag (d := fun _ ↦ 2) M) = x.1}) = 27 / 256 := by
    simp_rw [← flagWeightFinite_one_eq_prob_sq 2 2 2]
    exact hval
  exact ⟨hprob, hhl.symm.trans hprob⟩

/-- Unconditional non-vacuity witness for **Theorem 1.1**, **Equation (5.2)**, and
**Proposition 5.1** at $p = 2$, $k = 2$, $n = 2$, and $\lambda = ((1), (1))$: there exists a
concrete non-trivial flag class $x \in \mathbf{Fl}_2(\mathbb{Z}_2)$ of type `((1), (1))` with
$r(x) = 1$ and $|\mathrm{Aut}(x)| = 1$, and both the Haar-random $2 \times 2$ matrix-product
cokernel probability and `hlJointProbFinite 2 2 2 (fun _ ↦ 1) lam` equal $27 / 256$. -/
theorem exists_jointTypeProbFinite_two_witness :
    let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
    have _ : BorelSpace ℤ_[2] := ⟨rfl⟩
    let lam : Fin 2 → YoungDiagram := fun _ ↦ singleBoxDiagram
    let _ : Fintype {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam} :=
      @Fintype.ofFinite _ (finite_flagClass_hasType 2 lam)
    (∃ x : FlagClass ℤ_[2] 2, x.HasType 2 lam ∧ x.rank 2 = 1 ∧ x.autCard = 1) ∧
      (∑ x : {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam},
          (Measure.addHaarProb (Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[2])).real
            {M | toFlagClass (cokerFlag (d := fun _ ↦ 2) M) = x.1}) = 27 / 256 ∧
      hlJointProbFinite 2 2 2 (fun _ ↦ 1) lam = 27 / 256 := by
  let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  have _ : BorelSpace ℤ_[2] := ⟨rfl⟩
  let lam : Fin 2 → YoungDiagram := fun _ ↦ singleBoxDiagram
  let _ : Fintype {x : FlagClass ℤ_[2] 2 // x.HasType 2 lam} :=
    @Fintype.ofFinite _ (finite_flagClass_hasType 2 lam)
  have hcardSub : Nat.card (SubChain 2 lam) = 1 := by
    rw [natCard_subChain 2 lam, Fin.prod_univ_two,
      show diagramExt lam (0 : Fin 2).succ = singleBoxDiagram from rfl,
      show diagramExt lam (0 : Fin 2).castSucc = ⊥ from rfl,
      show diagramExt lam (1 : Fin 2).succ = singleBoxDiagram from rfl,
      show diagramExt lam (1 : Fin 2).castSucc = singleBoxDiagram from rfl,
      quotSubgroupCount_bot_eq_one 2 singleBoxDiagram,
      quotSubgroupCount_self 2 singleBoxDiagram, mul_one]
  have _ : Finite (SubChain 2 lam) := finite_subChain 2 lam
  obtain ⟨C⟩ := (Nat.card_pos_iff.mp (by rw [hcardSub]; exact one_pos)).1
  have hx : (toFlagClass (flagOfSubChain 2 C)).HasType 2 lam := flagOfSubChain_hasType 2 C
  have hrk : (toFlagClass (flagOfSubChain 2 C)).rank 2 = 1 :=
    (FlagClass.rank_of_hasType hx).trans singleBoxDiagram_colLen_zero
  have haut : (toFlagClass (flagOfSubChain 2 C)).autCard = 1 := by
    let _ := instMulActionAutSubChain 2 lam
    let G := pGroupOfDiagram 2 (diagramExt lam (Fin.last 2))
    let AutG := Multiplicative (AddAut G)
    have hAut_real : (Nat.card (G ≃+ G) : ℝ) = 1 := by
      change (Nat.card (pGroupOfDiagram 2 singleBoxDiagram ≃+
          pGroupOfDiagram 2 singleBoxDiagram) : ℝ) = 1
      rw [natCard_addEquiv_pGroupOfDiagram 2, hlCentralizerA_singleBox_two]
    have hAut_card : Nat.card AutG = 1 := by
      rw [Nat.card_congr Multiplicative.toAdd]
      exact_mod_cast hAut_real
    have _ : Finite AutG := Nat.finite_of_card_ne_zero (by rw [hAut_card]; decide)
    have hsub_dvd : Nat.card (MulAction.stabilizer AutG C) ∣ Nat.card AutG :=
      Subgroup.card_subgroup_dvd_card _
    rw [hAut_card, Nat.dvd_one] at hsub_dvd
    rw [FlagClass.autCard_toFlagClass, ← Nat.card_congr (stabilizerSubChainEquivAut 2 C).toEquiv]
    exact hsub_dvd
  exact ⟨⟨toFlagClass (flagOfSubChain 2 C), hx, hrk, haut⟩,
    jointTypeProbFinite_two_witness 2 rfl⟩

end Witnesses

end Papers.arxiv_2403_09909
