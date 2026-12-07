module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Bounding the Optimal Number
   of Policies for Robust K-Adaptability", arXiv:2409.12630, https://arxiv.org/abs/2409.12630v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12630.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.SetCover
public import Mathlib.Basic.Real.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Uncertainty Sets and Complexity of Explicit $k$-Equivalence

Formalizes Section 5.1 (Theorem 29, `main.tex:816-845`) of Jannis Kurtz,
*"Bounding the Optimal Number of Policies for Robust K-Adaptability"*, `arXiv:2409.12630v3`:

- **Explicit finite `(2RO-C)`/`(k-ARO-C)` & canonical Euclidean embedding**:
  `ExplicitFiniteKROInstance`, `twoStageFiniteVal`, `kAdaptFiniteVal`, `kEquivLanguage`,
  `explicitFiniteSys`, `explicitFiniteObj`, `twoStageConstrOptVal_explicitFinite`,
  `kAdaptConstrOptVal_explicitFinite`, and `encodeExplicitFiniteKRO`.
- **$\mathrm{NP}$-completeness (Theorem 29, `main.tex:840-842`)**: `kEquivLanguage_inNP`, Karp
  reduction `setCoverToKRO` matching objective-uncertainty `(2RO)`/`(k-ARO)`
  (`setCoverToKRO_eq_objectiveRO`), `computableInPolyTime_setCoverToKRO`, and
  `kEquivLanguage_isNPComplete`.

See `Papers.arxiv_2409_12630.FiniteUncertaintyImplicit` for implicit 0--1 ILP `coNP`-hardness
(`README.md#formalization-notes`), and `Papers.arxiv_2409_12630.FiniteUncertaintyGreedy` for Section
5.2.
-/

public section

namespace Papers.arxiv_2409_12630

open scoped BigOperators Finset Matrix RealInnerProductSpace
open Computability

/-! ### Helper Lemmas -/

section Helpers

private lemma exists_eq_iInf_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → EReal) : ∃ i : ι, (⨅ j : ι, f j) = f i := by
  have := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨i, le_antisymm (iInf_le f i) (le_iInf fun j ↦ hi ▸ Finset.inf'_le f (Finset.mem_univ j))⟩

private lemma exists_eq_iSup_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → EReal) : ∃ i : ι, (⨆ j : ι, f j) = f i := by
  have := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i, le_antisymm (iSup_le fun j ↦ hi ▸ Finset.le_sup' f (Finset.mem_univ j)) (le_iSup f i)⟩

private lemma iInf_le_iff_exists_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → EReal) (a : EReal) : (⨅ j : ι, f j) ≤ a ↔ ∃ i : ι, f i ≤ a :=
  ⟨fun h ↦ let ⟨i, hi⟩ := exists_eq_iInf_of_nonempty f; ⟨i, hi ▸ h⟩,
   fun ⟨i, hi⟩ ↦ (iInf_le f i).trans hi⟩

private lemma le_iSup_iff_exists_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → EReal) (a : EReal) : a ≤ (⨆ j : ι, f j) ↔ ∃ i : ι, a ≤ f i :=
  ⟨fun h ↦ let ⟨i, hi⟩ := exists_eq_iSup_of_nonempty f; ⟨i, hi ▸ h⟩,
   fun ⟨i, hi⟩ ↦ hi.trans (le_iSup f i)⟩

private lemma iInf_fin_eq_zero {α : Type*} [CompleteLattice α] {n : ℕ} (hn : n = 1)
    (f : Fin n → α) : (⨅ x : Fin n, f x) = f ⟨0, by omega⟩ := by
  subst hn; rw [iInf_unique]; rfl

private lemma prodList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
  Prod.ext
    (ha (by simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h))
    (hb (by simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getRight?) h))

private lemma unaryUnit_inj : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa [length_unaryUnit] using congrArg List.length h

private lemma getElem?_flatMap_const_fu {α β : Type*} (xs : List α) (f : α → List β) (k : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length = k) {i j : ℕ} (hi : i < xs.length) (hj : j < k) :
    (xs.flatMap f)[i * k + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (f x).length = k := hlen x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact List.getElem?_append_left (hx ▸ hj)
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * k + j = (f x).length + (i' * k + j) by rw [hx, Nat.succ_mul]; omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) (Nat.lt_of_succ_lt_succ hi)

private lemma of_encode_eq_fu {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g) (heq : ∀ x, eb (f x) = g x) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section PolyComb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private abbrev CP {X Y A B : Type} (eX : X → List A) (eY : Y → List B) (f : X → Y) :=
  ComputableInPolyTime eX eY f
private lemma pfst [Finite αΓ] [Finite βΓ] : CP (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CP (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CP ea id f) (hg : CP ea unaryUnit g) :
    CP ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end PolyComb

end Helpers

/-! ### 1. Explicit Finite `(2RO-C)`/`(k-ARO-C)` Carrier, Embedding, and Encoding -/

section ExplicitFiniteKRO

/-- Explicit tabular finite `(2RO-C)`/`(k-ARO-C)` instance with `numX` first-stage choices,
`numY` second-stage choices, `numXi` scenarios, integer objective table `obj`, and Boolean
feasibility table `feas`. -/
structure ExplicitFiniteKROInstance where
  /-- Number of first-stage decisions. -/
  numX : ℕ
  /-- Number of second-stage decisions. -/
  numY : ℕ
  /-- Number of finite uncertainty scenarios. -/
  numXi : ℕ
  /-- Second-stage integer objective values `g(x, y, ξ)`. -/
  obj : Fin numX → Fin numY → Fin numXi → ℤ
  /-- Second-stage feasibility indicator `A(ξ) x + B(ξ) y ≥ h(ξ)`. -/
  feas : Fin numX → Fin numY → Fin numXi → Bool

/-- Extensionality for `ExplicitFiniteKROInstance`. -/
@[ext] theorem ExplicitFiniteKROInstance.ext {I₁ I₂ : ExplicitFiniteKROInstance}
    (hx : I₁.numX = I₂.numX) (hy : I₁.numY = I₂.numY) (hu : I₁.numXi = I₂.numXi)
    (ho : HEq I₁.obj I₂.obj) (hf : HEq I₁.feas I₂.feas) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hx hy hu ho hf
  subst hx; subst hy; subst hu; cases ho; cases hf; rfl

/-- Decision carrier for the explicit finite `k`-equivalence problem. -/
abbrev ExplicitFiniteKRODecisionInstance : Type := ExplicitFiniteKROInstance × ℕ

/-- Extended-real cell value `f(ix, iy, iξ)` (`obj` if feasible, `⊤` otherwise). -/
noncomputable def finiteCell (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) (iy : Fin inst.numY) (iξ : Fin inst.numXi) : EReal :=
  if inst.feas ix iy iξ then ((inst.obj ix iy iξ : ℝ) : EReal) else ⊤

lemma finiteCell_def (inst : ExplicitFiniteKROInstance) (ix : Fin inst.numX) (iy : Fin inst.numY)
    (iξ : Fin inst.numXi) : finiteCell inst ix iy iξ =
      if inst.feas ix iy iξ then ((inst.obj ix iy iξ : ℝ) : EReal) else ⊤ := by
  let _ := inst.numX
  simp only [finiteCell]

/-- Inner `(2RO-C)` value for fixed first-stage index `ix`. -/
noncomputable def twoStageFiniteInner (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) : EReal :=
  ⨆ iξ : Fin inst.numXi, ⨅ iy : Fin inst.numY, finiteCell inst ix iy iξ

/-- Optimal `(2RO-C)` value of an `ExplicitFiniteKROInstance`. -/
noncomputable def twoStageFiniteVal (inst : ExplicitFiniteKROInstance) : EReal :=
  ⨅ ix : Fin inst.numX, twoStageFiniteInner inst ix

/-- Inner `(k-ARO-C)` value for fixed first-stage index `ix` and `k` second-stage indices `ys`. -/
noncomputable def kAdaptFiniteInner (inst : ExplicitFiniteKROInstance) (k : ℕ)
    (ix : Fin inst.numX) (ys : Fin k → Fin inst.numY) : EReal :=
  ⨆ iξ : Fin inst.numXi, ⨅ i : Fin k, finiteCell inst ix (ys i) iξ

/-- Optimal `(k-ARO-C)` value of an `ExplicitFiniteKROInstance`. -/
noncomputable def kAdaptFiniteVal (inst : ExplicitFiniteKROInstance) (k : ℕ) : EReal :=
  ⨅ ix : Fin inst.numX, ⨅ ys : Fin k → Fin inst.numY, kAdaptFiniteInner inst k ix ys

/-- Two-stage optimal value never exceeds `k`-adaptability optimal value. -/
theorem twoStageFiniteVal_le_kAdaptFiniteVal (inst : ExplicitFiniteKROInstance) (k : ℕ) :
    twoStageFiniteVal inst ≤ kAdaptFiniteVal inst k := by
  let _ := inst.numX
  exact le_iInf fun ix ↦ le_iInf fun ys ↦
    (iInf_le _ ix).trans (iSup_mono fun _ ↦ le_iInf fun i ↦ iInf_le _ (ys i))

/-- Canonical decision language for explicit finite `k`-equivalence. -/
def kEquivLanguage : Set ExplicitFiniteKRODecisionInstance :=
  {I | twoStageFiniteVal I.1 = kAdaptFiniteVal I.1 I.2}

lemma kEquivLanguage_def : kEquivLanguage = {I : ExplicitFiniteKRODecisionInstance |
    twoStageFiniteVal I.1 = kAdaptFiniteVal I.1 I.2} := by simp only [kEquivLanguage]

@[simp] lemma mem_kEquivLanguage_iff {I : ExplicitFiniteKRODecisionInstance} :
    I ∈ kEquivLanguage ↔ twoStageFiniteVal I.1 = kAdaptFiniteVal I.1 I.2 :=
  kEquivLanguage_def ▸ Iff.rfl

/-- Standard Euclidean basis vector `e_i ∈ EuclidVec n`. -/
noncomputable def stdBasisVec (n : ℕ) (i : Fin n) : EuclidVec n :=
  WithLp.toLp 2 fun j ↦ if j = i then 1 else 0

@[simp] lemma stdBasisVec_apply (n : ℕ) (i j : Fin n) :
    stdBasisVec n i j = if j = i then 1 else 0 := by simp only [stdBasisVec]

/-- Standard integer basis vector `e_i : Fin n → ℤ`. -/
def stdBasisIntVec (n : ℕ) (i : Fin n) : Fin n → ℤ := fun j ↦ if j = i then 1 else 0

@[simp] lemma stdBasisIntVec_apply (n : ℕ) (i j : Fin n) :
    stdBasisIntVec n i j = if j = i then 1 else 0 := by simp only [stdBasisIntVec]

/-- Canonical `AffineConstrSystem` realizing `inst.feas ix iy iξ` on standard basis vectors. -/
noncomputable def explicitFiniteSys (inst : ExplicitFiniteKROInstance) :
    AffineConstrSystem inst.numX inst.numY inst.numXi (inst.numX * inst.numY) where
  A0 := Matrix.of fun l a ↦ if a.1 = l.1 / inst.numY then -1 else 0
  Ai := fun _ ↦ 0
  B0 := Matrix.of fun l b ↦ if b.1 = l.1 % inst.numY then -1 else 0
  Bi := fun _ ↦ 0
  h0 := fun _ ↦ -1
  Hi := Matrix.of fun l iξ ↦
    if hy : 0 < inst.numY then
      have hx : l.1 / inst.numY < inst.numX :=
        Nat.div_lt_of_lt_mul (Nat.mul_comm inst.numX inst.numY ▸ l.2)
      if inst.feas ⟨l.1 / inst.numY, hx⟩ ⟨l.1 % inst.numY, Nat.mod_lt _ hy⟩ iξ then -1 else 0
    else 0

/-- Multilinear continuous objective extending `inst.obj` from standard basis triples. -/
noncomputable def explicitFiniteObj (inst : ExplicitFiniteKROInstance)
    (x : EuclidVec inst.numX) (y : Fin inst.numY → ℤ) (ξ : EuclidVec inst.numXi) : ℝ :=
  ∑ ix : Fin inst.numX, ∑ iy : Fin inst.numY, ∑ iξ : Fin inst.numXi,
    x ix * (y iy : ℝ) * ξ iξ * (inst.obj ix iy iξ : ℝ)

theorem explicitFiniteSys_isFeasible_iff (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) (iy : Fin inst.numY) (iξ : Fin inst.numXi) :
    (explicitFiniteSys inst).IsFeasible
      (stdBasisVec inst.numX ix) (stdBasisIntVec inst.numY iy) (stdBasisVec inst.numXi iξ) ↔
      inst.feas ix iy iξ = true := by
  have hy : 0 < inst.numY := lt_of_le_of_lt (Nat.zero_le _) iy.2
  have hdiv_lt (l : Fin (inst.numX * inst.numY)) : l.1 / inst.numY < inst.numX :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm inst.numX inst.numY ▸ l.2)
  rw [AffineConstrSystem.isFeasible_iff]
  have hA (l : Fin (inst.numX * inst.numY)) :
      ((explicitFiniteSys inst).evalA (stdBasisVec inst.numXi iξ) *ᵥ
        (stdBasisVec inst.numX ix).ofLp) l = if ix.1 = l.1 / inst.numY then -1 else 0 := by
    rw [AffineConstrSystem.evalA_def]
    simp only [explicitFiniteSys, Finset.sum_const_zero, smul_zero, add_zero, Matrix.mulVec,
      dotProduct, Matrix.of_apply, stdBasisVec]
    rw [Finset.sum_eq_single ix] <;> simp_all
  have hB (l : Fin (inst.numX * inst.numY)) :
      ((explicitFiniteSys inst).evalB (stdBasisVec inst.numXi iξ) *ᵥ
        (intToEuclid (stdBasisIntVec inst.numY iy)).ofLp) l =
        if iy.1 = l.1 % inst.numY then -1 else 0 := by
    rw [AffineConstrSystem.evalB_def]
    simp only [explicitFiniteSys, Finset.sum_const_zero, smul_zero, add_zero, Matrix.mulVec,
      dotProduct, Matrix.of_apply, intToEuclid_def, stdBasisIntVec]
    rw [Finset.sum_eq_single iy] <;> simp_all
  have hH (l : Fin (inst.numX * inst.numY)) :
      (explicitFiniteSys inst).evalH (stdBasisVec inst.numXi iξ) l =
        -1 - if inst.feas ⟨l.1 / inst.numY, hdiv_lt l⟩
            ⟨l.1 % inst.numY, Nat.mod_lt _ hy⟩ iξ then 1 else 0 := by
    rw [AffineConstrSystem.evalH_def]
    simp only [explicitFiniteSys, Matrix.mulVec, dotProduct, Matrix.of_apply, stdBasisVec,
      Pi.add_apply]
    rw [Finset.sum_eq_single iξ] <;> simp_all; split_ifs <;> ring
  constructor
  · intro h
    have hl_lt : ix.1 * inst.numY + iy.1 < inst.numX * inst.numY := by
      have := ix.2; nlinarith [iy.2]
    let l : Fin (inst.numX * inst.numY) := ⟨ix.1 * inst.numY + iy.1, hl_lt⟩
    have hdiv : l.1 / inst.numY = ix.1 := by
      dsimp [l]; rw [Nat.mul_comm, Nat.mul_add_div hy, Nat.div_eq_of_lt iy.2, add_zero]
    have hmod : l.1 % inst.numY = iy.1 := by
      dsimp [l]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt iy.2]
    have hl := h l; rw [hA l, hB l, hH l] at hl
    have hix' : (⟨l.1 / inst.numY, hdiv_lt l⟩ : Fin inst.numX) = ix := Fin.ext hdiv
    have hiy' : (⟨l.1 % inst.numY, Nat.mod_lt _ hy⟩ : Fin inst.numY) = iy := Fin.ext hmod
    rw [hix', hiy', hdiv, hmod] at hl; simp only [↓reduceIte] at hl
    by_contra hfalse; simp [hfalse] at hl; linarith
  · intro hfeas l; rw [hA l, hB l, hH l]
    by_cases hx : ix.1 = l.1 / inst.numY <;> by_cases hy' : iy.1 = l.1 % inst.numY
    · have hix' : (⟨l.1 / inst.numY, hdiv_lt l⟩ : Fin inst.numX) = ix := Fin.ext hx.symm
      have hiy' : (⟨l.1 % inst.numY, Nat.mod_lt _ hy⟩ : Fin inst.numY) = iy := Fin.ext hy'.symm
      rw [hix', hiy', hfeas]; simp [hx, hy']
    all_goals simp only [hx, hy', ↓reduceIte]; split_ifs <;> linarith

theorem explicitFiniteObj_basis (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) (iy : Fin inst.numY) (iξ : Fin inst.numXi) :
    explicitFiniteObj inst
      (stdBasisVec inst.numX ix) (stdBasisIntVec inst.numY iy) (stdBasisVec inst.numXi iξ) =
      (inst.obj ix iy iξ : ℝ) := by
  let _ := inst.obj
  dsimp only [explicitFiniteObj]
  rw [Finset.sum_eq_single ix, Finset.sum_eq_single iy, Finset.sum_eq_single iξ] <;>
    simp_all [Finset.mem_univ]

private lemma constrObj_explicitFinite (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) (iy : Fin inst.numY) (iξ : Fin inst.numXi) :
    constrObj (explicitFiniteObj inst) (explicitFiniteSys inst)
      (stdBasisVec inst.numX ix) (stdBasisIntVec inst.numY iy) (stdBasisVec inst.numXi iξ) =
      finiteCell inst ix iy iξ := by
  rw [finiteCell_def]
  by_cases h : inst.feas ix iy iξ = true
  · rw [constrObj_of_isFeasible ((explicitFiniteSys_isFeasible_iff inst ix iy iξ).mpr h),
      explicitFiniteObj_basis, ite_eq_left h]
  · rw [constrObj_of_not_isFeasible (fun hf ↦ h ((explicitFiniteSys_isFeasible_iff ..).mp hf)),
      Bool.eq_false_iff.mpr h]; rfl

/-- Exact equality between `(2RO-C)` on the canonical Euclidean embedding and
`twoStageFiniteVal`. -/
theorem twoStageConstrOptVal_explicitFinite (inst : ExplicitFiniteKROInstance) :
    twoStageConstrOptVal (Set.range (stdBasisVec inst.numX)) (Set.range (stdBasisVec inst.numXi))
      (fun _ ↦ Set.range (stdBasisIntVec inst.numY))
      (constrObj (explicitFiniteObj inst) (explicitFiniteSys inst)) =
      twoStageFiniteVal inst := by
  rw [twoStageConstrOptVal_def, iInf_range, twoStageFiniteVal]
  refine iInf_congr fun ix ↦ ?_; rw [twoStageConstrInnerVal_def, iSup_range, twoStageFiniteInner]
  refine iSup_congr fun iξ ↦ ?_; rw [iInf_range]
  exact iInf_congr fun iy ↦ constrObj_explicitFinite inst ix iy iξ

/-- Exact equality between `(k-ARO-C)` on the canonical Euclidean embedding and
`kAdaptFiniteVal`. -/
theorem kAdaptConstrOptVal_explicitFinite (inst : ExplicitFiniteKROInstance) (k : ℕ) :
    kAdaptConstrOptVal (Set.range (stdBasisVec inst.numX)) (Set.range (stdBasisVec inst.numXi))
      (fun _ ↦ Set.range (stdBasisIntVec inst.numY))
      (constrObj (explicitFiniteObj inst) (explicitFiniteSys inst)) k =
      kAdaptFiniteVal inst k := by
  rw [kAdaptConstrOptVal_def, iInf_range, kAdaptFiniteVal]
  refine iInf_congr fun ix ↦ ?_; rw [kAdaptConstrInnerVal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ys ↦ (iInf_le _ (fun i ↦ stdBasisIntVec inst.numY (ys i))).trans
      ((iInf_le _ (fun i ↦ ⟨ys i, rfl⟩)).trans (by
        rw [iSup_range]
        exact iSup_mono fun iξ ↦ iInf_mono fun i ↦
          (constrObj_explicitFinite inst ix (ys i) iξ).le))
  · refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_; choose ys hys using hy
    refine (iInf_le _ ys).trans (by
      rw [iSup_range]
      exact iSup_mono fun iξ ↦ iInf_mono fun i ↦
        (hys i ▸ constrObj_explicitFinite inst ix (ys i) iξ).ge)

/-- Exact equivalence of `kEquivLanguage` with `twoStageConstrOptVal = kAdaptConstrOptVal`. -/
theorem mem_kEquivLanguage_iff_constrOptVal (I : ExplicitFiniteKRODecisionInstance) :
    I ∈ kEquivLanguage ↔
      twoStageConstrOptVal (Set.range (stdBasisVec I.1.numX))
        (Set.range (stdBasisVec I.1.numXi)) (fun _ ↦ Set.range (stdBasisIntVec I.1.numY))
        (constrObj (explicitFiniteObj I.1) (explicitFiniteSys I.1)) =
      kAdaptConstrOptVal (Set.range (stdBasisVec I.1.numX))
        (Set.range (stdBasisVec I.1.numXi)) (fun _ ↦ Set.range (stdBasisIntVec I.1.numY))
        (constrObj (explicitFiniteObj I.1) (explicitFiniteSys I.1)) I.2 := by
  rw [mem_kEquivLanguage_iff, twoStageConstrOptVal_explicitFinite,
    kAdaptConstrOptVal_explicitFinite]

/-- Row-major flattening of a 3-dimensional table `Fin nx → Fin ny → Fin nu → α`. -/
def flatTable {α : Type*} (nx ny nu : ℕ) (f : Fin nx → Fin ny → Fin nu → α) : List α :=
  (List.finRange nx).flatMap fun ix ↦
    (List.finRange ny).flatMap fun iy ↦ (List.finRange nu).map fun iξ ↦ f ix iy iξ

lemma flatTable_def {α : Type*} (nx ny nu : ℕ) (f : Fin nx → Fin ny → Fin nu → α) :
    flatTable nx ny nu f = (List.finRange nx).flatMap fun ix ↦
      (List.finRange ny).flatMap fun iy ↦ (List.finRange nu).map fun iξ ↦ f ix iy iξ := by
  simp only [flatTable]

private lemma length_flatTable {α : Type*} (nx ny nu : ℕ) (f : Fin nx → Fin ny → Fin nu → α) :
    (flatTable nx ny nu f).length = nx * ny * nu := by
  simp only [flatTable_def, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]; ring

private lemma flatTable_getElem? {α : Type*} (nx ny nu : ℕ) (f : Fin nx → Fin ny → Fin nu → α)
    {ix iy iξ : ℕ} (hx : ix < nx) (hy : iy < ny) (hu : iξ < nu) :
    (flatTable nx ny nu f)[(ix * ny + iy) * nu + iξ]? =
      some (f ⟨ix, hx⟩ ⟨iy, hy⟩ ⟨iξ, hu⟩) := by
  rw [flatTable_def]
  have h1 := getElem?_flatMap_const_fu (List.finRange nx)
    (fun a ↦ (List.finRange ny).flatMap fun b ↦ (List.finRange nu).map fun c ↦ f a b c)
    (ny * nu) (fun _ ↦ by simp [List.length_flatMap, List.map_const'])
    (i := ix) (j := iy * nu + iξ) (by simpa using hx)
    (by have := Nat.mul_le_mul_right nu hy; linarith)
  rw [show (ix * ny + iy) * nu + iξ = ix * (ny * nu) + (iy * nu + iξ) by ring, h1]
  simp only [List.getElem_finRange]
  have h2 := getElem?_flatMap_const_fu (List.finRange ny)
    (fun b ↦ (List.finRange nu).map fun c ↦ f ⟨ix, hx⟩ b c) nu (fun _ ↦ by simp)
    (i := iy) (j := iξ) (by simpa using hy) hu
  simpa [hx, hy, hu] using h2

namespace ExplicitFiniteKROInstance

/-- Row-major feasibility bits of `inst`. -/
def feasBits (inst : ExplicitFiniteKROInstance) : List Bool :=
  flatTable inst.numX inst.numY inst.numXi inst.feas

lemma feasBits_def (inst : ExplicitFiniteKROInstance) :
    inst.feasBits = flatTable inst.numX inst.numY inst.numXi inst.feas := by simp only [feasBits]

@[simp] lemma length_feasBits (inst : ExplicitFiniteKROInstance) :
    inst.feasBits.length = inst.numX * inst.numY * inst.numXi := by
  rw [feasBits_def]; exact length_flatTable _ _ _ _

/-- Row-major integer objective entries of `inst`. -/
def objEntries (inst : ExplicitFiniteKROInstance) : List ℤ :=
  flatTable inst.numX inst.numY inst.numXi inst.obj

lemma objEntries_def (inst : ExplicitFiniteKROInstance) :
    inst.objEntries = flatTable inst.numX inst.numY inst.numXi inst.obj := by simp only [objEntries]

@[simp] lemma length_objEntries (inst : ExplicitFiniteKROInstance) :
    inst.objEntries.length = inst.numX * inst.numY * inst.numXi := by
  rw [objEntries_def]; exact length_flatTable _ _ _ _

/-- Sign bits of `inst.objEntries` (`true` iff strictly negative). -/
def objSigns (inst : ExplicitFiniteKROInstance) : List Bool :=
  inst.objEntries.map fun z ↦ decide (z < 0)

lemma objSigns_def (inst : ExplicitFiniteKROInstance) :
    inst.objSigns = inst.objEntries.map fun z ↦ decide (z < 0) := by simp only [objSigns]

@[simp] lemma length_objSigns (inst : ExplicitFiniteKROInstance) :
    inst.objSigns.length = inst.numX * inst.numY * inst.numXi := by simp [objSigns_def]

/-- Natural-number magnitudes of `inst.objEntries`. -/
def objMags (inst : ExplicitFiniteKROInstance) : List ℕ := inst.objEntries.map Int.natAbs

lemma objMags_def (inst : ExplicitFiniteKROInstance) :
    inst.objMags = inst.objEntries.map Int.natAbs := by simp only [objMags]

@[simp] lemma length_objMags (inst : ExplicitFiniteKROInstance) :
    inst.objMags.length = inst.numX * inst.numY * inst.numXi := by simp [objMags_def]

end ExplicitFiniteKROInstance

/-- Finite alphabet for `encodeExplicitFiniteKRO`. -/
abbrev ExplicitFiniteKROAlphabet : Type := (((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ (Bool ⊕ Bool)

/-- Canonical finite-alphabet encoding of `ExplicitFiniteKROInstance`. -/
def encodeExplicitFiniteKRO (inst : ExplicitFiniteKROInstance) :
    List ExplicitFiniteKROAlphabet :=
  encodeProdList
    (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
      (id : List Bool → List Bool))
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    ((((inst.numX, inst.numY), inst.numXi), inst.feasBits),
      (inst.objSigns, inst.objMags.flatMap encodeUnaryNat))

lemma encodeExplicitFiniteKRO_def (inst : ExplicitFiniteKROInstance) :
    encodeExplicitFiniteKRO inst =
      encodeProdList
        (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
          (id : List Bool → List Bool))
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
        ((((inst.numX, inst.numY), inst.numXi), inst.feasBits),
          (inst.objSigns, inst.objMags.flatMap encodeUnaryNat)) := by
  let _ := inst.numX
  simp only [encodeExplicitFiniteKRO]

@[simp] lemma length_encodeExplicitFiniteKRO (inst : ExplicitFiniteKROInstance) :
    (encodeExplicitFiniteKRO inst).length = inst.numX + inst.numY + inst.numXi +
      inst.numX * inst.numY * inst.numXi + inst.numX * inst.numY * inst.numXi +
      (inst.objMags.flatMap encodeUnaryNat).length := by
  let _ := inst.numX
  simp [encodeExplicitFiniteKRO_def, Nat.add_assoc]

/-- `encodeExplicitFiniteKRO` is injective on `ExplicitFiniteKROInstance`. -/
theorem encodeExplicitFiniteKRO_injective : Function.Injective encodeExplicitFiniteKRO := by
  intro I₁ I₂ h
  have hinj := prodList_inj
    (prodList_inj (prodList_inj (prodList_inj unaryUnit_inj unaryUnit_inj) unaryUnit_inj)
      Function.injective_id)
    (prodList_inj Function.injective_id Function.injective_id) h
  rcases I₁ with ⟨nx₁, ny₁, nu₁, o₁, f₁⟩; rcases I₂ with ⟨nx₂, ny₂, nu₂, o₂, f₂⟩
  simp only [Prod.mk.injEq] at hinj
  rcases hinj with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hfeas⟩, ⟨hsigns, hmagBits⟩⟩
  have hobj : (ExplicitFiniteKROInstance.mk nx₁ ny₁ nu₁ o₁ f₁).objEntries =
      (ExplicitFiniteKROInstance.mk nx₁ ny₁ nu₁ o₂ f₂).objEntries := by
    refine List.ext_getElem (by simp) fun idx hk₁ hk₂ ↦ ?_
    have hs := congrArg (fun L : List Bool ↦ L[idx]?) hsigns
    have hm := congrArg (fun L : List Bool ↦ nthUnaryToken L idx) hmagBits
    rw [nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at hm
    simp only [ExplicitFiniteKROInstance.objSigns_def, ExplicitFiniteKROInstance.objMags_def,
      List.getElem?_map, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
      Option.map_some, Option.some.injEq, List.getD_eq_getElem?_getD, Option.getD_some] at hs hm
    by_cases hneg : (ExplicitFiniteKROInstance.mk nx₁ ny₁ nu₁ o₁ f₁).objEntries[idx] < 0
    · have : (ExplicitFiniteKROInstance.mk nx₁ ny₁ nu₁ o₂ f₂).objEntries[idx] < 0 := by
        simpa [hneg] using hs
      omega
    · have : ¬ (ExplicitFiniteKROInstance.mk nx₁ ny₁ nu₁ o₂ f₂).objEntries[idx] < 0 := by
        simpa [hneg] using hs
      omega
  congr 1 <;> funext ix iy iξ
  · have := congrArg (fun L : List ℤ ↦ L[(ix.1 * ny₁ + iy.1) * nu₁ + iξ.1]?) hobj
    rw [ExplicitFiniteKROInstance.objEntries_def, ExplicitFiniteKROInstance.objEntries_def,
      flatTable_getElem? nx₁ ny₁ nu₁ o₁ ix.2 iy.2 iξ.2,
      flatTable_getElem? nx₁ ny₁ nu₁ o₂ ix.2 iy.2 iξ.2] at this
    exact Option.some.inj this
  · have := congrArg (fun L : List Bool ↦ L[(ix.1 * ny₁ + iy.1) * nu₁ + iξ.1]?) hfeas
    rw [ExplicitFiniteKROInstance.feasBits_def, ExplicitFiniteKROInstance.feasBits_def,
      flatTable_getElem? nx₁ ny₁ nu₁ f₁ ix.2 iy.2 iξ.2,
      flatTable_getElem? nx₁ ny₁ nu₁ f₂ ix.2 iy.2 iξ.2] at this
    exact Option.some.inj this

/-- Canonical encoding of `(inst, k) : ExplicitFiniteKRODecisionInstance`. -/
def encodeExplicitFiniteKRODecision :
    ExplicitFiniteKRODecisionInstance → List (ExplicitFiniteKROAlphabet ⊕ Unit) :=
  encodeProdList encodeExplicitFiniteKRO unaryUnit

lemma encodeExplicitFiniteKRODecision_def (I : ExplicitFiniteKRODecisionInstance) :
    encodeExplicitFiniteKRODecision I = encodeProdList encodeExplicitFiniteKRO unaryUnit I := by
  simp only [encodeExplicitFiniteKRODecision]

@[simp] lemma length_encodeExplicitFiniteKRODecision (I : ExplicitFiniteKRODecisionInstance) :
    (encodeExplicitFiniteKRODecision I).length = (encodeExplicitFiniteKRO I.1).length + I.2 := by
  simp [encodeExplicitFiniteKRODecision_def]

/-- `encodeExplicitFiniteKRODecision` is injective. -/
theorem encodeExplicitFiniteKRODecision_injective :
    Function.Injective encodeExplicitFiniteKRODecision :=
  prodList_inj encodeExplicitFiniteKRO_injective unaryUnit_inj

end ExplicitFiniteKRO

/-! ### 2. `InNP`, Set Cover Reduction, and $\mathrm{NP}$-Completeness (Theorem 29) -/

section ExplicitNPComplete

private lemma twoStageFiniteInner_eq_top_iff (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) :
    twoStageFiniteInner inst ix = ⊤ ↔
      ∃ iξ : Fin inst.numXi, ∀ iy : Fin inst.numY, inst.feas ix iy iξ = false := by
  by_cases hxi : 0 < inst.numXi
  · have : Nonempty (Fin inst.numXi) := ⟨⟨0, hxi⟩⟩
    rw [twoStageFiniteInner]
    constructor
    · intro h
      obtain ⟨iξ, hiξ⟩ := exists_eq_iSup_of_nonempty
        (fun j ↦ ⨅ iy : Fin inst.numY, finiteCell inst ix iy j)
      refine ⟨iξ, fun iy ↦ ?_⟩
      have hle : (⊤ : EReal) ≤ finiteCell inst ix iy iξ := (hiξ.symm.trans h) ▸ iInf_le _ iy
      rw [finiteCell_def] at hle; by_contra ht
      rw [ite_eq_left (Bool.eq_true_of_not_eq_false ht)] at hle
      exact (EReal.coe_lt_top _).not_ge hle
    · rintro ⟨iξ, hiξ⟩
      exact top_le_iff.mp ((le_iSup (fun j ↦ ⨅ iy, finiteCell inst ix iy j) iξ).trans'
        (le_iInf fun iy ↦ by simp [finiteCell_def, hiξ iy]))
  · have hxi0 : inst.numXi = 0 := Nat.eq_zero_of_not_pos hxi
    have hbot : twoStageFiniteInner inst ix = ⊥ :=
      le_bot_iff.mp (iSup_le fun iξ ↦ Fin.elim0 (hxi0 ▸ iξ))
    simp only [hbot, bot_ne_top]
    exact ⟨False.elim, fun ⟨iξ, _⟩ ↦ Fin.elim0 (hxi0 ▸ iξ)⟩

private lemma twoStageFiniteVal_eq_top_iff (inst : ExplicitFiniteKROInstance) :
    twoStageFiniteVal inst = ⊤ ↔
      ∀ ix : Fin inst.numX, ∃ iξ : Fin inst.numXi, ∀ iy : Fin inst.numY,
        inst.feas ix iy iξ = false := by
  rw [twoStageFiniteVal, iInf_eq_top]
  exact forall_congr' fun ix ↦ twoStageFiniteInner_eq_top_iff inst ix

private lemma mem_kEquivLanguage_iff_witness (inst : ExplicitFiniteKROInstance) (k : ℕ) :
    (inst, k) ∈ kEquivLanguage ↔
      (∀ ix : Fin inst.numX, ∃ iξ : Fin inst.numXi, ∀ iy : Fin inst.numY,
        inst.feas ix iy iξ = false) ∨
      (inst.numXi = 0 ∧ (k = 0 ∨ 0 < inst.numY)) ∨
      ∃ (ix : Fin inst.numX) (ys : Fin k → Fin inst.numY),
        ∀ iξ : Fin inst.numXi, ∃ i : Fin k,
          inst.feas ix (ys i) iξ = true ∧
          ∀ ix' : Fin inst.numX, ∃ iξ' : Fin inst.numXi, ∀ iy' : Fin inst.numY,
            inst.feas ix' iy' iξ' = false ∨ inst.obj ix (ys i) iξ ≤ inst.obj ix' iy' iξ' := by
  rw [mem_kEquivLanguage_iff]
  by_cases htop : ∀ ix : Fin inst.numX, ∃ iξ : Fin inst.numXi, ∀ iy : Fin inst.numY,
      inst.feas ix iy iξ = false
  · have h2 : twoStageFiniteVal inst = ⊤ := (twoStageFiniteVal_eq_top_iff inst).mpr htop
    have hk : kAdaptFiniteVal inst k = ⊤ :=
      top_le_iff.mp (h2 ▸ twoStageFiniteVal_le_kAdaptFiniteVal inst k)
    simp [htop, h2, hk]
  · by_cases hxi0 : inst.numXi = 0
    · obtain ⟨ix, _⟩ := not_forall.mp htop
      have h2 : twoStageFiniteVal inst = ⊥ :=
        le_bot_iff.mp ((iInf_le _ ix).trans (iSup_le fun iξ ↦ Fin.elim0 (hxi0 ▸ iξ)))
      by_cases hky : k = 0 ∨ 0 < inst.numY
      · have ⟨ys⟩ : Nonempty (Fin k → Fin inst.numY) := by
          rcases hky with rfl | hy; exacts [⟨Fin.elim0⟩, ⟨fun _ ↦ ⟨0, hy⟩⟩]
        have hk : kAdaptFiniteVal inst k = ⊥ := le_bot_iff.mp
          ((iInf_le _ ix).trans ((iInf_le _ ys).trans (iSup_le fun iξ ↦ Fin.elim0 (hxi0 ▸ iξ))))
        simp [hxi0, hky, h2, hk]
      · have hkpos : 0 < k ∧ inst.numY = 0 := by omega
        have hk : kAdaptFiniteVal inst k = ⊤ := iInf_eq_top.mpr fun _ ↦
          iInf_eq_top.mpr fun ys ↦ Fin.elim0 (hkpos.2 ▸ ys ⟨0, hkpos.1⟩)
        simp only [htop, hxi0, hky, h2, hk, bot_ne_top, and_false, false_or, false_iff]
        rintro ⟨_, ys, _⟩; exact Fin.elim0 (hkpos.2 ▸ ys ⟨0, hkpos.1⟩)
    · have hx : 0 < inst.numX := by
        by_contra hx0; exact htop fun ix ↦ Fin.elim0 (Nat.eq_zero_of_not_pos hx0 ▸ ix)
      have hxi : 0 < inst.numXi := Nat.pos_of_ne_zero hxi0
      have hy : 0 < inst.numY := by
        obtain ⟨ix, hix⟩ := not_forall.mp htop
        exact lt_of_le_of_lt (Nat.zero_le _) (not_forall.mp (not_exists.mp hix ⟨0, hxi⟩)).choose.2
      have : Nonempty (Fin inst.numX) := ⟨⟨0, hx⟩⟩; have : Nonempty (Fin inst.numY) := ⟨⟨0, hy⟩⟩
      have : Nonempty (Fin inst.numXi) := ⟨⟨0, hxi⟩⟩
      have hlt_top : twoStageFiniteVal inst < ⊤ :=
        lt_top_iff_ne_top.mpr fun h ↦ htop ((twoStageFiniteVal_eq_top_iff inst).mp h)
      have hle_iff : kAdaptFiniteVal inst k = twoStageFiniteVal inst ↔
          kAdaptFiniteVal inst k ≤ twoStageFiniteVal inst :=
        ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (twoStageFiniteVal_le_kAdaptFiniteVal inst k)⟩
      simp only [htop, hxi0, false_and, false_or]
      rw [eq_comm, hle_iff, kAdaptFiniteVal, iInf_le_iff_exists_of_nonempty]
      refine exists_congr fun ix ↦ ?_; rw [iInf_le_iff_exists_of_nonempty]
      refine exists_congr fun ys ↦ ?_; rw [kAdaptFiniteInner, iSup_le_iff]
      refine forall_congr' fun iξ ↦ ?_
      constructor
      · intro h
        have hne : Nonempty (Fin k) := by
          by_contra hk0
          have hk0' : k = 0 := Nat.eq_zero_of_not_pos fun hp ↦ hk0 ⟨⟨0, hp⟩⟩
          have htop' : (⨅ i : Fin k, finiteCell inst ix (ys i) iξ) = ⊤ :=
            iInf_eq_top.mpr fun i ↦ Fin.elim0 (hk0' ▸ i)
          exact hlt_top.not_ge (htop' ▸ h)
        obtain ⟨i, hi⟩ := (iInf_le_iff_exists_of_nonempty _ _).mp h
        have hfin : finiteCell inst ix (ys i) iξ < ⊤ := hi.trans_lt hlt_top
        have hfeas : inst.feas ix (ys i) iξ = true := by
          by_contra hnf
          rw [finiteCell_def, Bool.eq_false_iff.mpr hnf] at hfin; exact lt_irrefl (⊤ : EReal) hfin
        refine ⟨i, hfeas, fun ix' ↦ ?_⟩
        rw [finiteCell_def, ite_eq_left hfeas, twoStageFiniteVal] at hi
        obtain ⟨iξ', hiξ'⟩ := (le_iSup_iff_exists_of_nonempty _ _).mp (hi.trans (iInf_le _ ix'))
        refine ⟨iξ', fun iy' ↦ ?_⟩
        have hle := hiξ'.trans (iInf_le _ iy')
        rw [finiteCell_def] at hle
        cases hf' : inst.feas ix' iy' iξ'
        · exact Or.inl rfl
        · rw [ite_eq_left hf', EReal.coe_le_coe_iff] at hle; exact Or.inr (by exact_mod_cast hle)
      · rintro ⟨i, hfeas, hbound⟩
        refine (iInf_le _ i).trans ?_; rw [finiteCell_def, ite_eq_left hfeas, twoStageFiniteVal]
        refine le_iInf fun ix' ↦ ?_; rw [twoStageFiniteInner, le_iSup_iff_exists_of_nonempty]
        obtain ⟨iξ', hiξ'⟩ := hbound ix'; refine ⟨iξ', le_iInf fun iy' ↦ ?_⟩; rw [finiteCell_def]
        rcases hiξ' iy' with hf' | hle
        · simp [hf']
        · by_cases hft : inst.feas ix' iy' iξ' = true
          · rw [ite_eq_left hft, EReal.coe_le_coe_iff]; exact_mod_cast hle
          · simp [Bool.eq_false_iff.mpr hft]

private lemma poly_kro_tuple :
    ComputableInPolyTime encodeExplicitFiniteKRO
      (encodeProdList
        (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
          (id : List Bool → List Bool))
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun inst ↦ ((((inst.numX, inst.numY), inst.numXi), inst.feasBits),
        (inst.objSigns, inst.objMags.flatMap encodeUnaryNat))) :=
  (computableInPolyTime_id
    (id : List ExplicitFiniteKROAlphabet → List ExplicitFiniteKROAlphabet)).reencode fun _ ↦ rfl

private lemma poly_kro_numX :
    ComputableInPolyTime encodeExplicitFiniteKRO unaryUnit ExplicitFiniteKROInstance.numX :=
  ((((poly_kro_tuple.comp pfst).comp pfst).comp pfst).comp pfst).of_eq fun _ ↦ rfl
private lemma poly_kro_numY :
    ComputableInPolyTime encodeExplicitFiniteKRO unaryUnit ExplicitFiniteKROInstance.numY :=
  ((((poly_kro_tuple.comp pfst).comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma poly_kro_numXi :
    ComputableInPolyTime encodeExplicitFiniteKRO unaryUnit ExplicitFiniteKROInstance.numXi :=
  (((poly_kro_tuple.comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma poly_kro_feasBits :
    ComputableInPolyTime encodeExplicitFiniteKRO (id : List Bool → List Bool)
      ExplicitFiniteKROInstance.feasBits :=
  ((poly_kro_tuple.comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma poly_kro_objSigns :
    ComputableInPolyTime encodeExplicitFiniteKRO (id : List Bool → List Bool)
      ExplicitFiniteKROInstance.objSigns :=
  ((poly_kro_tuple.comp psnd).comp pfst).of_eq fun _ ↦ rfl
private lemma poly_kro_objMagBits :
    ComputableInPolyTime encodeExplicitFiniteKRO (id : List Bool → List Bool)
      (fun inst ↦ inst.objMags.flatMap encodeUnaryNat) :=
  ((poly_kro_tuple.comp psnd).comp psnd).of_eq fun _ ↦ rfl

private lemma mkExplicitFiniteKRO_poly {X Γ : Type} {eX : X → List Γ}
    {f : X → ExplicitFiniteKROInstance} {fnx fny fnu : X → ℕ} {ff fs fb : X → List Bool}
    (hx : ComputableInPolyTime eX unaryUnit fnx) (hy : ComputableInPolyTime eX unaryUnit fny)
    (hu : ComputableInPolyTime eX unaryUnit fnu)
    (hf : ComputableInPolyTime eX (id : List Bool → List Bool) ff)
    (hs : ComputableInPolyTime eX (id : List Bool → List Bool) fs)
    (hb : ComputableInPolyTime eX (id : List Bool → List Bool) fb)
    (heq_x : ∀ x, (f x).numX = fnx x) (heq_y : ∀ x, (f x).numY = fny x)
    (heq_u : ∀ x, (f x).numXi = fnu x) (heq_f : ∀ x, (f x).feasBits = ff x)
    (heq_s : ∀ x, (f x).objSigns = fs x)
    (heq_b : ∀ x, (f x).objMags.flatMap encodeUnaryNat = fb x) :
    ComputableInPolyTime eX encodeExplicitFiniteKRO f :=
  of_encode_eq_fu
    (((((hx.prodMk hy).prodMk hu).prodMk hf).prodMk (hs.prodMk hb)).comp
      ((computableInPolyTime_id
        (id : List ExplicitFiniteKROAlphabet → List ExplicitFiniteKROAlphabet)).reencode
        (ea := encodeProdList
          (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
            (id : List Bool → List Bool))
          (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
        (eb := id) fun _ ↦ rfl))
    fun a ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [encodeExplicitFiniteKRO_def, heq_x a, heq_y a, heq_u a, heq_f a, heq_s a, heq_b a]

private def kroLeTable (inst : ExplicitFiniteKROInstance) (ix iy iξ ix' iy' iξ' : ℕ) : Bool :=
  let idx₁ := (ix * inst.numY + iy) * inst.numXi + iξ
  let idx₂ := (ix' * inst.numY + iy') * inst.numXi + iξ'
  let s₁ := inst.objSigns.getD idx₁ false; let s₂ := inst.objSigns.getD idx₂ false
  let m₁ := nthUnaryToken (inst.objMags.flatMap encodeUnaryNat) idx₁
  let m₂ := nthUnaryToken (inst.objMags.flatMap encodeUnaryNat) idx₂
  if s₁ then (if s₂ then decide (m₂ ≤ m₁) else true) else (if s₂ then false else decide (m₁ ≤ m₂))

private def kroTwoStageTop (inst : ExplicitFiniteKROInstance) : Bool :=
  (List.range inst.numX).all fun ix ↦ (List.range inst.numXi).any fun iξ ↦
    (List.range inst.numY).all fun iy ↦
      !(inst.feasBits.getD ((ix * inst.numY + iy) * inst.numXi + iξ) false)

private def kroLeTwoStage (inst : ExplicitFiniteKROInstance) (ix iy iξ : ℕ) : Bool :=
  (List.range inst.numX).all fun ix' ↦ (List.range inst.numXi).any fun iξ' ↦
    (List.range inst.numY).all fun iy' ↦
      !(inst.feasBits.getD ((ix' * inst.numY + iy') * inst.numXi + iξ') false) ||
        kroLeTable inst ix iy iξ ix' iy' iξ'

private lemma poly_kro_feasAt {α αΓ : Type} {ea : α → List αΓ}
    {fInst : α → ExplicitFiniteKROInstance} {fix fiy fiξ : α → ℕ}
    (hInst : ComputableInPolyTime ea encodeExplicitFiniteKRO fInst)
    (hix : ComputableInPolyTime ea unaryUnit fix) (hiy : ComputableInPolyTime ea unaryUnit fiy)
    (hiξ : ComputableInPolyTime ea unaryUnit fiξ) :
    ComputableInPolyTime ea encodeBool (fun a ↦
      (fInst a).feasBits.getD ((fix a * (fInst a).numY + fiy a) * (fInst a).numXi + fiξ a) false) :=
  pgetD (hInst.comp poly_kro_feasBits)
    (padd (pmul (padd (pmul hix (hInst.comp poly_kro_numY)) hiy) (hInst.comp poly_kro_numXi)) hiξ)

private lemma poly_kro_leTable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fInst : α → ExplicitFiniteKROInstance} {fix₁ fiy₁ fiξ₁ fix₂ fiy₂ fiξ₂ : α → ℕ}
    (hInst : ComputableInPolyTime ea encodeExplicitFiniteKRO fInst)
    (hx₁ : ComputableInPolyTime ea unaryUnit fix₁) (hy₁ : ComputableInPolyTime ea unaryUnit fiy₁)
    (hu₁ : ComputableInPolyTime ea unaryUnit fiξ₁) (hx₂ : ComputableInPolyTime ea unaryUnit fix₂)
    (hy₂ : ComputableInPolyTime ea unaryUnit fiy₂)
    (hu₂ : ComputableInPolyTime ea unaryUnit fiξ₂) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ kroLeTable (fInst a) (fix₁ a) (fiy₁ a) (fiξ₁ a) (fix₂ a) (fiy₂ a) (fiξ₂ a)) := by
  have hi₁ := padd (pmul (padd (pmul hx₁ (hInst.comp poly_kro_numY)) hy₁)
    (hInst.comp poly_kro_numXi)) hu₁
  have hi₂ := padd (pmul (padd (pmul hx₂ (hInst.comp poly_kro_numY)) hy₂)
    (hInst.comp poly_kro_numXi)) hu₂
  have hs₁ := pgetD (hInst.comp poly_kro_objSigns) hi₁
  have hs₂ := pgetD (hInst.comp poly_kro_objSigns) hi₂
  have hm₁ := ((hInst.comp poly_kro_objMagBits).prodMk hi₁).comp computableInPolyTime_nthUnaryToken
  have hm₂ := ((hInst.comp poly_kro_objMagBits).prodMk hi₂).comp computableInPolyTime_nthUnaryToken
  exact (ComputableInPolyTime.ite hs₁
    (ComputableInPolyTime.ite hs₂ (ple hm₂ hm₁) (pconst true))
    (ComputableInPolyTime.ite hs₂ (pconst false) (ple hm₁ hm₂))).of_eq fun _ ↦ rfl

private lemma poly_kro_twoStageTop :
    ComputableInPolyTime encodeExplicitFiniteKRO encodeBool kroTwoStageTop :=
  (poly_kro_numX.forall_lt ((pfst.comp poly_kro_numXi).exists_lt
    (((pfst.comp pfst).comp poly_kro_numY).forall_lt
      ((poly_kro_feasAt (pfst.comp (pfst.comp pfst)) (pfst.comp (pfst.comp psnd)) psnd
        (pfst.comp psnd)).not)))).of_eq fun _ ↦ rfl

private lemma poly_kro_leTwoStage :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encodeExplicitFiniteKRO unaryUnit) unaryUnit)
        unaryUnit)
      encodeBool (fun p ↦ kroLeTwoStage p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let e0 := encodeProdList (encodeProdList (encodeProdList encodeExplicitFiniteKRO unaryUnit)
    unaryUnit) unaryUnit
  let e1 := encodeProdList e0 unaryUnit; let e2 := encodeProdList e1 unaryUnit
  let e3 := encodeProdList e2 unaryUnit
  let Q := (((((ExplicitFiniteKROInstance × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ
  have hInst : ComputableInPolyTime e3 encodeExplicitFiniteKRO (fun q : Q ↦ q.1.1.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp (pfst.comp pfst))))
  have hx₁ : ComputableInPolyTime e3 unaryUnit (fun q : Q ↦ q.1.1.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp (pfst.comp psnd))))
  have hy₁ : ComputableInPolyTime e3 unaryUnit (fun q : Q ↦ q.1.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp psnd)))
  have hu₁ : ComputableInPolyTime e3 unaryUnit (fun q : Q ↦ q.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hx₂ : ComputableInPolyTime e3 unaryUnit (fun q : Q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hu₂ : ComputableInPolyTime e3 unaryUnit (fun q : Q ↦ q.1.2) := pfst.comp psnd
  have hIn := (poly_kro_feasAt hInst hx₂ psnd hu₂).not.or
    (poly_kro_leTable hInst hx₁ hy₁ hu₁ hx₂ psnd hu₂)
  exact (((pfst.comp (pfst.comp pfst)).comp poly_kro_numX).forall_lt
    (((pfst.comp (pfst.comp (pfst.comp pfst))).comp poly_kro_numXi).exists_lt
      (((pfst.comp (pfst.comp (pfst.comp (pfst.comp pfst)))).comp poly_kro_numY).forall_lt
        hIn))).of_eq fun _ ↦ rfl

private lemma kro_feasBit_spec (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) (iy : Fin inst.numY) (iξ : Fin inst.numXi) :
    inst.feasBits.getD ((ix.1 * inst.numY + iy.1) * inst.numXi + iξ.1) false =
      inst.feas ix iy iξ := by
  rw [List.getD_eq_getElem?_getD, ExplicitFiniteKROInstance.feasBits_def,
    flatTable_getElem? _ _ _ _ ix.2 iy.2 iξ.2]; rfl

private lemma kroLeTable_spec (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) (iy : Fin inst.numY) (iξ : Fin inst.numXi)
    (ix' : Fin inst.numX) (iy' : Fin inst.numY) (iξ' : Fin inst.numXi) :
    kroLeTable inst ix.1 iy.1 iξ.1 ix'.1 iy'.1 iξ'.1 =
      decide (inst.obj ix iy iξ ≤ inst.obj ix' iy' iξ') := by
  have hs (a : Fin inst.numX) (b : Fin inst.numY) (c : Fin inst.numXi) :
      inst.objSigns.getD ((a.1 * inst.numY + b.1) * inst.numXi + c.1) false =
        decide (inst.obj a b c < 0) := by
    rw [List.getD_eq_getElem?_getD, ExplicitFiniteKROInstance.objSigns_def, List.getElem?_map,
      ExplicitFiniteKROInstance.objEntries_def, flatTable_getElem? _ _ _ _ a.2 b.2 c.2]; rfl
  have hm (a : Fin inst.numX) (b : Fin inst.numY) (c : Fin inst.numXi) :
      nthUnaryToken (inst.objMags.flatMap encodeUnaryNat)
        ((a.1 * inst.numY + b.1) * inst.numXi + c.1) = (inst.obj a b c).natAbs := by
    rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD,
      ExplicitFiniteKROInstance.objMags_def, List.getElem?_map,
      ExplicitFiniteKROInstance.objEntries_def, flatTable_getElem? _ _ _ _ a.2 b.2 c.2]; rfl
  dsimp only [kroLeTable]
  rw [hs ix iy iξ, hs ix' iy' iξ', hm ix iy iξ, hm ix' iy' iξ']
  apply Bool.eq_iff_iff.mpr
  by_cases h1 : inst.obj ix iy iξ < 0 <;> by_cases h2 : inst.obj ix' iy' iξ' < 0 <;>
    simp [h1, h2] <;> omega

private lemma kroTwoStageTop_iff (inst : ExplicitFiniteKROInstance) :
    kroTwoStageTop inst = true ↔
      ∀ ix : Fin inst.numX, ∃ iξ : Fin inst.numXi, ∀ iy : Fin inst.numY,
        inst.feas ix iy iξ = false := by
  simp only [kroTwoStageTop, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.not_eq_true']
  exact ⟨fun h ix ↦ let ⟨iξ, hξ, hy⟩ := h ix.1 ix.2;
      ⟨⟨iξ, hξ⟩, fun iy ↦ kro_feasBit_spec inst ix iy ⟨iξ, hξ⟩ ▸ hy iy.1 iy.2⟩,
    fun h ix hx ↦ let ⟨iξ, hy⟩ := h ⟨ix, hx⟩;
      ⟨iξ.1, iξ.2, fun iy hy' ↦ (kro_feasBit_spec inst ⟨ix, hx⟩ ⟨iy, hy'⟩ iξ).symm ▸ hy ⟨iy, hy'⟩⟩⟩

private lemma kroLeTwoStage_iff (inst : ExplicitFiniteKROInstance)
    (ix : Fin inst.numX) (iy : Fin inst.numY) (iξ : Fin inst.numXi) :
    kroLeTwoStage inst ix.1 iy.1 iξ.1 = true ↔
      ∀ ix' : Fin inst.numX, ∃ iξ' : Fin inst.numXi, ∀ iy' : Fin inst.numY,
        inst.feas ix' iy' iξ' = false ∨ inst.obj ix iy iξ ≤ inst.obj ix' iy' iξ' := by
  simp only [kroLeTwoStage, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h ix'
    obtain ⟨iξ', hξ', hy'⟩ := h ix'.1 ix'.2
    refine ⟨⟨iξ', hξ'⟩, fun iy' ↦ ?_⟩
    rcases hy' iy'.1 iy'.2 with hf | hle
    · exact Or.inl (kro_feasBit_spec inst ix' iy' ⟨iξ', hξ'⟩ ▸ hf)
    · rw [kroLeTable_spec inst ix iy iξ ix' iy' ⟨iξ', hξ'⟩] at hle
      exact Or.inr (of_decide_eq_true hle)
  · intro h ix' hx'
    obtain ⟨iξ', hy'⟩ := h ⟨ix', hx'⟩
    refine ⟨iξ'.1, iξ'.2, fun iy' hy'' ↦ ?_⟩
    rcases hy' ⟨iy', hy''⟩ with hf | hle
    · exact Or.inl ((kro_feasBit_spec inst ⟨ix', hx'⟩ ⟨iy', hy''⟩ iξ').symm ▸ hf)
    · right; rw [kroLeTable_spec inst ix iy iξ ⟨ix', hx'⟩ ⟨iy', hy''⟩ iξ']
      exact decide_eq_true hle

/-- `kEquivLanguage` belongs to `InNP encodeExplicitFiniteKRODecision`. -/
theorem kEquivLanguage_inNP : InNP encodeExplicitFiniteKRODecision kEquivLanguage := by
  let enc := encodeProdList encodeExplicitFiniteKRODecision (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit; let encUU := encodeProdList encU unaryUnit
  let Q₁ := (ExplicitFiniteKRODecisionInstance × List Bool) × ℕ; let Q₂ := Q₁ × ℕ
  have hInst : ComputableInPolyTime enc encodeExplicitFiniteKRO (fun p ↦ p.1.1) := pfst.comp pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hTop := hInst.comp poly_kro_twoStageTop
  have hXi0 := (peq (hInst.comp poly_kro_numXi) (pconst 0)).and
    ((peq hk (pconst 0)).or (plt (pconst 0) (hInst.comp poly_kro_numY)))
  have hix : ComputableInPolyTime enc unaryUnit (fun p ↦ nthUnaryToken p.2 0) :=
    ((psnd.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun _ ↦ rfl
  have hixLt := plt hix (hInst.comp poly_kro_numX)
  have hInstU : ComputableInPolyTime encU encodeExplicitFiniteKRO (fun q ↦ q.1.1.1) :=
    pfst.comp hInst
  have hysU : ComputableInPolyTime encU unaryUnit (fun q : Q₁ ↦ nthUnaryToken q.1.2 (q.2 + 1)) :=
    (((pfst.comp psnd).prodMk (padd psnd (pconst 1))).comp
      computableInPolyTime_nthUnaryToken).of_eq fun _ ↦ rfl
  have hysLt := hk.forall_lt (plt hysU (hInstU.comp poly_kro_numY))
  have hInstUU : ComputableInPolyTime encUU encodeExplicitFiniteKRO (fun q ↦ q.1.1.1.1) :=
    pfst.comp hInstU
  have hixUU : ComputableInPolyTime encUU unaryUnit (fun q : Q₂ ↦ nthUnaryToken q.1.1.2 0) :=
    (pfst.comp (pfst.comp hix)).of_eq fun _ ↦ rfl
  have hiyUU : ComputableInPolyTime encUU unaryUnit
      (fun q : Q₂ ↦ nthUnaryToken q.1.1.2 (q.2 + 1)) :=
    (((pfst.comp (pfst.comp psnd)).prodMk (padd psnd (pconst 1))).comp
      computableInPolyTime_nthUnaryToken).of_eq fun _ ↦ rfl
  have hiξUU : ComputableInPolyTime encUU unaryUnit (fun q : Q₂ ↦ q.1.2) := pfst.comp psnd
  have hStep := (poly_kro_feasAt hInstUU hixUU hiyUU hiξUU).and
    ((((hInstUU.prodMk hixUU).prodMk hiyUU).prodMk hiξUU).comp poly_kro_leTwoStage)
  have hCov := (hInst.comp poly_kro_numXi).forall_lt ((pfst.comp hk).exists_lt hStep)
  have hV := (hTop.or hXi0).or (hixLt.and (hysLt.and hCov))
  refine inNP_iff.mpr ⟨Polynomial.X + Polynomial.X * Polynomial.X, _, hV, fun ⟨inst, k⟩ ↦ ?_⟩
  rw [mem_kEquivLanguage_iff_witness]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Function.comp_apply,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range]
  constructor
  · rintro (htop | ⟨hxi0, hky⟩ | ⟨ix, ys, hcov⟩)
    · exact ⟨[], Nat.zero_le _, Or.inl (Or.inl ((kroTwoStageTop_iff inst).mpr htop))⟩
    · exact ⟨[], Nat.zero_le _, Or.inl (Or.inr ⟨hxi0, hky⟩)⟩
    · let w : List Bool := (ix.1 :: (List.finRange k).map fun i ↦ (ys i).1).flatMap encodeUnaryNat
      have hw0 : nthUnaryToken w 0 = ix.1 := by
        dsimp only [w]; rw [nthUnaryToken_flatMap_encodeUnaryNat]; rfl
      have hwi (i : ℕ) (hi : i < k) : nthUnaryToken w (i + 1) = (ys ⟨i, hi⟩).1 := by
        dsimp only [w]
        rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using hi), List.getElem_finRange]; rfl
      have hlen_tail : ∀ L : List (Fin k),
          ((L.map fun i ↦ (ys i).1).flatMap encodeUnaryNat).length ≤ L.length * inst.numY := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          have ha : (ys a).1 + 1 ≤ inst.numY := (ys a).2
          simp only [List.map_cons, List.flatMap_cons, List.length_append, length_encodeUnaryNat,
            List.length_cons, Nat.succ_mul]; omega
      let Llen := (encodeExplicitFiniteKRODecision (inst, k)).length
      have hw_len : w.length ≤ Llen + Llen * Llen := by
        have ht := hlen_tail (List.finRange k); simp only [List.length_finRange] at ht
        have hw1 : w.length ≤ inst.numX + k * inst.numY := by
          dsimp only [w]; rw [List.flatMap_cons, List.length_append, length_encodeUnaryNat]
          have hix1 : ix.1 + 1 ≤ inst.numX := ix.2; omega
        have hL : inst.numX ≤ Llen ∧ inst.numY ≤ Llen ∧ k ≤ Llen := by
          simp only [Llen, length_encodeExplicitFiniteKRODecision, length_encodeExplicitFiniteKRO]
          omega
        exact hw1.trans (Nat.add_le_add hL.1 (Nat.mul_le_mul hL.2.2 hL.2.1))
      refine ⟨w, hw_len, Or.inr ⟨hw0 ▸ ix.2, fun i hi ↦ hwi i hi ▸ (ys ⟨i, hi⟩).2, fun iξ hiξ ↦ ?_⟩⟩
      obtain ⟨i, hfeas, hle⟩ := hcov ⟨iξ, hiξ⟩
      refine ⟨i.1, i.2, ?_⟩; rw [hw0, hwi i.1 i.2]
      exact ⟨kro_feasBit_spec inst ix (ys i) ⟨iξ, hiξ⟩ ▸ hfeas,
        (kroLeTwoStage_iff inst ix (ys i) ⟨iξ, hiξ⟩).mpr hle⟩
  · rintro ⟨w, _, (htop | ⟨hxi0, hky⟩) | ⟨hix, hys, hcov⟩⟩
    · exact Or.inl ((kroTwoStageTop_iff inst).mp htop)
    · exact Or.inr (Or.inl ⟨hxi0, hky⟩)
    · right; right
      let ix : Fin inst.numX := ⟨nthUnaryToken w 0, hix⟩
      let ys : Fin k → Fin inst.numY := fun i ↦ ⟨nthUnaryToken w (i.1 + 1), hys i.1 i.2⟩
      refine ⟨ix, ys, fun iξ ↦ ?_⟩
      obtain ⟨i, hi, hfeas, hle⟩ := hcov iξ.1 iξ.2
      exact ⟨⟨i, hi⟩, kro_feasBit_spec inst ix (ys ⟨i, hi⟩) iξ ▸ hfeas,
        (kroLeTwoStage_iff inst ix (ys ⟨i, hi⟩) iξ).mp hle⟩

/-- Fixed trivial 1-scenario YES-instance for `kEquivLanguage`. -/
def oneScenarioYesKRO : ExplicitFiniteKROInstance where
  numX := 1; numY := 1; numXi := 1
  obj := fun _ _ _ ↦ 0; feas := fun _ _ _ ↦ true

theorem oneScenarioYesKRO_mem : (oneScenarioYesKRO, 1) ∈ kEquivLanguage := by
  have hnx : oneScenarioYesKRO.numX = 1 := by simp [oneScenarioYesKRO]
  have hny : oneScenarioYesKRO.numY = 1 := by simp [oneScenarioYesKRO]
  rw [mem_kEquivLanguage_iff, twoStageFiniteVal, kAdaptFiniteVal,
    iInf_fin_eq_zero hnx, iInf_fin_eq_zero hnx]
  refine le_antisymm
    (le_iInf fun ys ↦ iSup_mono fun _ ↦ le_iInf fun i ↦ iInf_le _ (ys i))
    ((iInf_le _ (fun _ : Fin 1 ↦ (⟨0, hny ▸ Nat.zero_lt_one⟩ :
        Fin oneScenarioYesKRO.numY))).trans
      (iSup_mono fun _ ↦ (iInf_le _ 0).trans
        (le_iInf fun _ ↦ by simp [finiteCell, oneScenarioYesKRO])))

/-- Fixed 2-scenario, 2-policy NO-instance for `kEquivLanguage`. -/
def twoScenarioNoKRO : ExplicitFiniteKROInstance where
  numX := 1; numY := 2; numXi := 2
  obj := fun _ iy iξ ↦ if iy.1 = iξ.1 then -1 else 0
  feas := fun _ _ _ ↦ true

theorem twoScenarioNoKRO_not_mem : (twoScenarioNoKRO, 1) ∉ kEquivLanguage := by
  have hnx : twoScenarioNoKRO.numX = 1 := by simp [twoScenarioNoKRO]
  have hny : twoScenarioNoKRO.numY = 2 := by simp [twoScenarioNoKRO]
  have hnu : twoScenarioNoKRO.numXi = 2 := by simp [twoScenarioNoKRO]
  rw [mem_kEquivLanguage_iff]
  have h2 : twoStageFiniteVal twoScenarioNoKRO = ((-1 : ℝ) : EReal) := by
    rw [twoStageFiniteVal, iInf_fin_eq_zero hnx, twoStageFiniteInner]
    refine le_antisymm
      (iSup_le fun iξ ↦ (iInf_le _ ⟨iξ.1, by have := iξ.2; omega⟩).trans
        (by simp [finiteCell, twoScenarioNoKRO]))
      ((le_iSup _ ⟨0, by omega⟩).trans' (le_iInf fun iy ↦ ?_))
    simp only [finiteCell, twoScenarioNoKRO, ↓reduceIte]
    rcases (by have := iy.2; omega : iy.1 = 0 ∨ iy.1 = 1) with h0 | h0 <;> simp [h0]
  have h1 : kAdaptFiniteVal twoScenarioNoKRO 1 = (0 : EReal) := by
    rw [kAdaptFiniteVal, iInf_fin_eq_zero hnx]
    refine le_antisymm
      ((iInf_le _ (fun _ ↦ ⟨0, by omega⟩)).trans (iSup_le fun iξ ↦ (iInf_le _ 0).trans ?_))
      (le_iInf fun ys ↦ ?_)
    · simp only [finiteCell, twoScenarioNoKRO, ↓reduceIte]
      rcases (by have := iξ.2; omega : iξ.1 = 0 ∨ iξ.1 = 1) with h0 | h0 <;> simp [h0]
    · rcases (by have := (ys 0).2; omega : (ys 0).1 = 0 ∨ (ys 0).1 = 1) with h0 | h1'
      · refine (le_iSup _ ⟨1, by omega⟩).trans' (le_iInf fun i ↦ ?_)
        fin_cases i; simp [finiteCell, twoScenarioNoKRO, h0]
      · refine (le_iSup _ ⟨0, by omega⟩).trans' (le_iInf fun i ↦ ?_)
        fin_cases i; simp [finiteCell, twoScenarioNoKRO, h1']
  rw [h2, h1]; intro h
  have : (-1 : ℝ) = 0 := EReal.coe_eq_coe_iff.mp h; norm_num at this

private def setCoverYesKRO (H : SetCoverInstance) : ExplicitFiniteKROInstance where
  numX := 1; numY := H.numSets; numXi := H.numElems
  obj := fun _ iy iξ ↦ if iξ ∈ H.sets iy then -1 else 0
  feas := fun _ _ _ ↦ true

/-- Polynomial-time reduction from Set Cover to explicit finite `k`-equivalence (`main.tex:844`). -/
noncomputable def setCoverToKRO (I : SetCoverDecisionInstance) :
    ExplicitFiniteKRODecisionInstance :=
  if I.1.numElems = 0 then (oneScenarioYesKRO, 1)
  else if I.1.IsCoverable then (setCoverYesKRO I.1, I.2)
  else (twoScenarioNoKRO, 1)

theorem setCoverToKRO_mem_iff (I : SetCoverDecisionInstance) :
    setCoverToKRO I ∈ kEquivLanguage ↔ I ∈ setCoverLanguage := by
  rcases I with ⟨H, κ⟩
  dsimp only [setCoverToKRO]
  by_cases he : H.numElems = 0
  · rw [ite_eq_left he]
    exact ⟨fun _ ↦ ⟨∅, fun v ↦ Fin.elim0 (he ▸ v), by simp⟩, fun _ ↦ oneScenarioYesKRO_mem⟩
  · have hpos : 0 < H.numElems := Nat.pos_of_ne_zero he
    by_cases hcov : H.IsCoverable
    · rw [ite_eq_right he, ite_eq_left hcov, mem_kEquivLanguage_iff, mem_setCoverLanguage_iff]
      have hspos : 0 < H.numSets :=
        let ⟨_, hC⟩ := hcov; let ⟨j, _, _⟩ := hC ⟨0, hpos⟩; lt_of_le_of_lt (Nat.zero_le _) j.2
      have : Nonempty (Fin (setCoverYesKRO H).numY) := ⟨⟨0, hspos⟩⟩
      have : Nonempty (Fin (setCoverYesKRO H).numXi) := ⟨⟨0, hpos⟩⟩
      have h2 : twoStageFiniteVal (setCoverYesKRO H) = ((-1 : ℝ) : EReal) := by
        rw [twoStageFiniteVal, iInf_fin_eq_zero (rfl : (setCoverYesKRO H).numX = 1),
          twoStageFiniteInner]
        refine le_antisymm (iSup_le fun v ↦ ?_)
          ((le_iSup _ ⟨0, hpos⟩).trans' (le_iInf fun j ↦ ?_))
        · obtain ⟨j, _, hv⟩ := (H.isCoverable_iff_isCover_univ.mp hcov) v
          exact (iInf_le _ (j : Fin (setCoverYesKRO H).numY)).trans
            (by simp [setCoverYesKRO, finiteCell, hv])
        · simp only [setCoverYesKRO, finiteCell, ↓reduceIte]; split_ifs <;> simp
      let ix0 : Fin (setCoverYesKRO H).numX := ⟨0, by simp [setCoverYesKRO]⟩
      have hk_eq : kAdaptFiniteVal (setCoverYesKRO H) κ =
          ⨅ ys : Fin κ → Fin (setCoverYesKRO H).numY,
            kAdaptFiniteInner (setCoverYesKRO H) κ ix0 ys := by
        rw [kAdaptFiniteVal, iInf_fin_eq_zero (rfl : (setCoverYesKRO H).numX = 1)]
      have hle_iff : kAdaptFiniteVal (setCoverYesKRO H) κ = ((-1 : ℝ) : EReal) ↔
          kAdaptFiniteVal (setCoverYesKRO H) κ ≤ ((-1 : ℝ) : EReal) :=
        ⟨fun h ↦ h.le,
         fun h ↦ le_antisymm h (h2 ▸ twoStageFiniteVal_le_kAdaptFiniteVal (setCoverYesKRO H) κ)⟩
      rw [h2, eq_comm, hle_iff, hk_eq, iInf_le_iff_exists_of_nonempty]
      constructor
      · rintro ⟨ys, hys⟩
        refine ⟨Finset.univ.image ys, fun v ↦ ?_,
          (Finset.card_image_le).trans_eq (Fintype.card_fin κ)⟩
        have hkpos : Nonempty (Fin κ) := by
          by_contra hk0
          have hk0' : κ = 0 := Nat.eq_zero_of_not_pos fun hp ↦ hk0 ⟨⟨0, hp⟩⟩
          have htop : (⨅ i : Fin κ, finiteCell (setCoverYesKRO H) ix0 (ys i) v) = ⊤ :=
            iInf_eq_top.mpr fun i ↦ Fin.elim0 (hk0' ▸ i)
          exact (EReal.coe_lt_top (-1 : ℝ)).not_ge (htop ▸ (iSup_le_iff.mp hys v))
        obtain ⟨i, hi⟩ := (iInf_le_iff_exists_of_nonempty _ _).mp (iSup_le_iff.mp hys v)
        have hmem : v ∈ H.sets (ys i) := by
          by_contra hnm
          simp only [setCoverYesKRO, finiteCell, ↓reduceIte] at hi
          rw [ite_eq_right hnm] at hi
          linarith [show (0 : ℝ) ≤ -1 from EReal.coe_le_coe_iff.mp (by simpa using hi)]
        exact ⟨ys i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hmem⟩
      · rintro ⟨C, hC, hcard⟩
        dsimp only at hC hcard
        have hCne : C.Nonempty := let ⟨j, hj, _⟩ := hC ⟨0, hpos⟩; ⟨j, hj⟩
        let L := C.toList
        have hLlen : 0 < L.length := (Finset.length_toList C).symm ▸ hCne.card_pos
        let ys : Fin κ → Fin (setCoverYesKRO H).numY :=
          fun i ↦ L[min i.1 (L.length - 1)]'(by omega)
        refine ⟨ys, iSup_le fun v ↦ ?_⟩
        obtain ⟨j, hjC, hvj⟩ := hC v
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hjC)
        have hidx_k : idx < κ := hidx.trans_le ((Finset.length_toList C).symm ▸ hcard)
        have hvj' : v ∈ H.sets L[idx] := hvj
        refine (iInf_le _ ⟨idx, hidx_k⟩).trans ?_
        have heq : ys ⟨idx, hidx_k⟩ = L[idx] := by
          dsimp [ys]; congr 1; exact min_eq_left (Nat.le_sub_one_of_lt hidx)
        rw [finiteCell_def]; simp only [setCoverYesKRO, ↓reduceIte, heq]
        split_ifs with hmem
        · norm_num
        · exact False.elim (hmem hvj')
    · rw [ite_eq_right he, ite_eq_right hcov]
      exact ⟨fun h ↦ absurd h twoScenarioNoKRO_not_mem,
        fun h ↦ False.elim (hcov ((mem_setCoverLanguage_iff_isCoverable_and_le _).mp h).1)⟩

/-- Direct match between `setCoverToKRO` and objective-uncertainty `(2RO)` / `(k-ARO)`
(`main.tex:844`: `X = {0}`, `U = {e_v}`, `Y = {y^S}`, `g = -ξᵀ y`). -/
theorem setCoverToKRO_eq_objectiveRO (H : SetCoverInstance) (hcov : H.IsCoverable)
    (hne : 0 < H.numElems) (κ : ℕ) :
    let U : Set (EuclidVec H.numElems) := Set.range (stdBasisVec H.numElems)
    let yVec : Fin H.numSets → (Fin H.numElems → ℤ) := fun j v ↦ if v ∈ H.sets j then 1 else 0
    let Y : Set (Fin H.numElems → ℤ) := Set.range yVec
    let g : EuclidVec 1 → (Fin H.numElems → ℤ) → EuclidVec H.numElems → ℝ :=
      fun _ y ξ ↦ -⟪intToEuclid y, ξ⟫
    twoStageOptVal {(0 : EuclidVec 1)} U (fun _ ↦ Y) g = -1 ∧
    (kAdaptOptVal {(0 : EuclidVec 1)} U (fun _ ↦ Y) g κ = -1 ↔
      (H, κ) ∈ setCoverLanguage) := by
  intro U yVec Y g
  have hdot (j : Fin H.numSets) (v : Fin H.numElems) :
      g 0 (yVec j) (stdBasisVec H.numElems v) = if v ∈ H.sets j then -1 else 0 := by
    dsimp only [g]; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, stdBasisVec_apply, intToEuclid_apply, yVec]
    rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte]; split_ifs <;> simp
    · intro u _ hu; simp [hu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2_inner (v : Fin H.numElems) :
      sInf ((fun y ↦ g 0 y (stdBasisVec H.numElems v)) '' Y) = -1 := by
    obtain ⟨j₀, _, hv₀⟩ := (H.isCoverable_iff_isCover_univ.mp hcov) v
    have hbdd : BddBelow ((fun y ↦ g 0 y (stdBasisVec H.numElems v)) '' Y) :=
      ⟨-1, fun r ⟨_, ⟨j, rfl⟩, hr⟩ ↦ by
        rw [← hr]; dsimp only; rw [hdot]; split_ifs <;> norm_num⟩
    refine le_antisymm (csInf_le hbdd
        ⟨yVec j₀, ⟨j₀, rfl⟩, by dsimp only; rw [hdot, ite_eq_left hv₀]⟩)
      (le_csInf ⟨_, ⟨yVec j₀, ⟨j₀, rfl⟩, rfl⟩⟩ fun _ ⟨_, ⟨j, hj⟩, hr⟩ ↦ by
        subst hj; rw [← hr]; dsimp only; rw [hdot]; split_ifs <;> norm_num)
  have h2 : twoStageOptVal {(0 : EuclidVec 1)} U (fun _ ↦ Y) g = -1 := by
    rw [twoStageOptVal_def, Set.image_singleton, csInf_singleton, twoStageInnerVal_def]
    have himg : ((fun ξ ↦ sInf ((fun y ↦ g 0 y ξ) '' Y)) '' U) = {-1} := by
      ext r; simp only [Set.mem_image, U, Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, ⟨v, rfl⟩, hr⟩ ↦ by rw [← hr, h2_inner v],
        fun hr ↦ ⟨stdBasisVec H.numElems ⟨0, hne⟩, ⟨⟨0, hne⟩, rfl⟩, by rw [hr, h2_inner]⟩⟩
    rw [himg, csSup_singleton]
  refine ⟨h2, ?_⟩
  rw [kAdaptOptVal_def, Set.image_singleton, csInf_singleton, kAdaptInnerVal_def,
    mem_setCoverLanguage_iff]
  have hspos : 0 < H.numSets :=
    let ⟨_, hC⟩ := hcov; let ⟨j, _, _⟩ := hC ⟨0, hne⟩; lt_of_le_of_lt (Nat.zero_le _) j.2
  have hneY : {y : Fin κ → (Fin H.numElems → ℤ) | ∀ i, y i ∈ Y}.Nonempty :=
    ⟨fun _ ↦ yVec ⟨0, hspos⟩, fun _ ↦ ⟨⟨0, hspos⟩, rfl⟩⟩
  have hbdd_i (y : Fin κ → (Fin H.numElems → ℤ)) (hy : ∀ i, y i ∈ Y) (v : Fin H.numElems) :
      BddBelow (Set.range fun i : Fin κ ↦ g 0 (y i) (stdBasisVec H.numElems v)) :=
    ⟨-1, fun _ ⟨i, hr⟩ ↦ hr ▸ by
      obtain ⟨ji, hji⟩ := hy i; dsimp only; rw [← hji, hdot]; split_ifs <;> norm_num⟩
  have hbdd_sup (y : Fin κ → (Fin H.numElems → ℤ)) (hy : ∀ i, y i ∈ Y) :
      BddAbove ((fun ξ ↦ sInf (Set.range fun i : Fin κ ↦ g 0 (y i) ξ)) '' U) := by
    refine ⟨1, ?_⟩; rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    by_cases hk0 : κ = 0
    · subst hk0; simp
    · obtain ⟨j₀, hj₀⟩ := hy ⟨0, Nat.pos_of_ne_zero hk0⟩
      refine (csInf_le (hbdd_i y hy v) ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, rfl⟩).trans ?_
      dsimp only; rw [← hj₀, hdot]; split_ifs <;> norm_num
  have hsup_ge (y : Fin κ → (Fin H.numElems → ℤ)) (hy : ∀ i, y i ∈ Y) :
      -1 ≤ sSup ((fun ξ ↦ sInf (Set.range fun i : Fin κ ↦ g 0 (y i) ξ)) '' U) := by
    refine le_trans ?_
      (le_csSup (hbdd_sup y hy) ⟨stdBasisVec H.numElems ⟨0, hne⟩, ⟨⟨0, hne⟩, rfl⟩, rfl⟩)
    by_cases hk0 : κ = 0
    · subst hk0; simp
    · exact le_csInf ⟨_, ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, rfl⟩⟩ fun _ ⟨i, hr⟩ ↦ hr ▸ by
        obtain ⟨ji, hji⟩ := hy i; dsimp only; rw [← hji, hdot]; split_ifs <;> norm_num
  have hk_bnd : BddBelow ((fun y : Fin κ → (Fin H.numElems → ℤ) ↦
      sSup ((fun ξ ↦ sInf (Set.range fun i : Fin κ ↦ g 0 (y i) ξ)) '' U)) ''
      {y : Fin κ → (Fin H.numElems → ℤ) | ∀ i, y i ∈ Y}) :=
    ⟨-1, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hsup_ge y hy⟩
  constructor
  · intro heq
    have hlt : sInf ((fun y : Fin κ → (Fin H.numElems → ℤ) ↦
        sSup ((fun ξ ↦ sInf (Set.range fun i : Fin κ ↦ g 0 (y i) ξ)) '' U)) ''
        {y : Fin κ → (Fin H.numElems → ℤ) | ∀ i, y i ∈ Y}) < 0 := by rw [heq]; norm_num
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := (csInf_lt_iff hk_bnd (hneY.image _)).mp hlt
    have hkpos : 0 < κ := by
      by_contra hk0
      have hk0' : κ = 0 := Nat.eq_zero_of_not_pos hk0
      have himg : (fun ξ ↦ sInf (Set.range fun i : Fin κ ↦ g 0 (y i) ξ)) '' U = {0} := by
        ext r; simp only [Set.mem_image, U, Set.mem_range, Set.mem_singleton_iff]
        have h0 : ∀ v : Fin H.numElems,
            (Set.range fun i : Fin κ ↦ g 0 (y i) (stdBasisVec H.numElems v)) = ∅ := by
          intro v; ext; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
          rintro ⟨i, _⟩; exact Fin.elim0 (hk0' ▸ i)
        exact ⟨fun ⟨_, ⟨v, rfl⟩, hr⟩ ↦ by rw [← hr, h0 v, Real.sInf_empty],
          fun hr ↦ ⟨stdBasisVec H.numElems ⟨0, hne⟩, ⟨⟨0, hne⟩, rfl⟩,
            by rw [hr, h0 _, Real.sInf_empty]⟩⟩
      dsimp only at hy_lt; rw [himg, csSup_singleton] at hy_lt; exact lt_irrefl (0 : ℝ) hy_lt
    choose ys hys using hy
    refine ⟨Finset.univ.image ys, fun v ↦ ?_, Finset.card_image_le.trans_eq (Fintype.card_fin κ)⟩
    have hv_lt : sInf (Set.range fun i : Fin κ ↦ g 0 (y i) (stdBasisVec H.numElems v)) < 0 :=
      (le_csSup (hbdd_sup y fun i ↦ ⟨ys i, hys i⟩)
        ⟨stdBasisVec H.numElems v, ⟨v, rfl⟩, rfl⟩).trans_lt hy_lt
    obtain ⟨_, ⟨i, rfl⟩, hi_lt⟩ :=
      (csInf_lt_iff (hbdd_i y (fun i ↦ ⟨ys i, hys i⟩) v) ⟨_, ⟨⟨0, hkpos⟩, rfl⟩⟩).mp hv_lt
    dsimp only at hi_lt; rw [← hys i, hdot] at hi_lt
    have hv_mem : v ∈ H.sets (ys i) := by
      by_contra hnm; rw [ite_eq_right hnm] at hi_lt; exact lt_irrefl (0 : ℝ) hi_lt
    exact ⟨ys i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hv_mem⟩
  · rintro ⟨C, hC, hcard⟩
    have hCne : C.Nonempty := let ⟨j, hj, _⟩ := hC ⟨0, hne⟩; ⟨j, hj⟩
    let L := C.toList
    have hLlen : 0 < L.length := (Finset.length_toList C).symm ▸ hCne.card_pos
    let ys : Fin κ → Fin H.numSets := fun i ↦ L[min i.1 (L.length - 1)]'(by omega)
    refine le_antisymm (csInf_le hk_bnd ⟨fun i ↦ yVec (ys i), fun i ↦ ⟨ys i, rfl⟩, ?_⟩)
      (le_csInf (hneY.image _) fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hsup_ge y hy)
    have hval (v : Fin H.numElems) :
        sInf (Set.range fun i : Fin κ ↦ g 0 (yVec (ys i)) (stdBasisVec H.numElems v)) = -1 := by
      obtain ⟨j, hjC, hvj⟩ := hC v
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hjC)
      have hidx_k : idx < κ := hidx.trans_le ((Finset.length_toList C).symm ▸ hcard)
      have heq : ys ⟨idx, hidx_k⟩ = C.toList[idx] := by
        dsimp [ys]; congr 1; exact min_eq_left (Nat.le_sub_one_of_lt hidx)
      refine le_antisymm
        (csInf_le (hbdd_i (fun i ↦ yVec (ys i)) (fun i ↦ ⟨ys i, rfl⟩) v)
          ⟨⟨idx, hidx_k⟩, by dsimp; rw [heq, hdot, ite_eq_left hvj]⟩)
        (le_csInf ⟨_, ⟨⟨idx, hidx_k⟩, rfl⟩⟩ fun _ ⟨i, hr⟩ ↦ hr ▸ by
          dsimp only; rw [hdot]; split_ifs <;> norm_num)
    have himg : ((fun ξ ↦ sInf (Set.range fun i : Fin κ ↦ g 0 (yVec (ys i)) ξ)) '' U) = {-1} := by
      ext r; simp only [Set.mem_image, U, Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, ⟨v, rfl⟩, hr⟩ ↦ by rw [← hr, hval v],
        fun hr ↦ ⟨stdBasisVec H.numElems ⟨0, hne⟩, ⟨⟨0, hne⟩, rfl⟩, by rw [hr, hval]⟩⟩
    exact (congrArg sSup himg).trans (@csSup_singleton ℝ _ (-1))

/-- `setCoverToKRO` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_setCoverToKRO :
    ComputableInPolyTime encodeSetCoverDecision encodeExplicitFiniteKRODecision setCoverToKRO := by
  let enc := encodeSetCoverDecision
  have hH : ComputableInPolyTime enc encodeSetCover Prod.fst := pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hn := hH.comp computableInPolyTime_numElems_setCover
  have hm := hH.comp computableInPolyTime_numSets_setCover
  have hbits := hH.comp computableInPolyTime_bits_setCover
  have hZero := peq hn (pconst 0)
  have hmem := (((pfst.comp (pfst.comp hH)).prodMk psnd).prodMk (pfst.comp psnd)).comp
    computableInPolyTime_mem_setCover
  have hCov : ComputableInPolyTime enc encodeBool
      (fun I ↦ (List.range I.1.numElems).all fun v ↦
        (List.range I.1.numSets).any fun j ↦
          decide (j < I.1.numSets) &&
            (decide (v < I.1.numElems) &&
              (setCoverBits I.1).getD (j * I.1.numElems + v) false)) :=
    hn.forall_lt ((pfst.comp hm).exists_lt hmem)
  have hSize := pmul hm hn
  have hFeas := (hSize.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hMag := hSize.build_flatMap_bool
    (ComputableInPolyTime.ite
      ((pfst.comp hbits).prodMk psnd |>.comp computableInPolyTime_list_getD)
      (pconst [true, false]) (pconst [false]))
  have hInstYes : ComputableInPolyTime enc encodeExplicitFiniteKRO
      (fun I ↦ setCoverYesKRO I.1) := by
    refine mkExplicitFiniteKRO_poly (pconst 1) hm hn hFeas hbits hMag
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun I ↦ ?_) (fun I ↦ ?_) (fun I ↦ ?_)
    · have hfr1 : List.finRange 1 = [(0 : Fin 1)] := rfl
      rw [ExplicitFiniteKROInstance.feasBits_def]
      dsimp only [setCoverYesKRO]
      rw [flatTable_def, hfr1, List.flatMap_singleton]
      refine List.ext_getElem
        (by simp [List.length_flatMap, List.map_const']) fun idx h1 _ ↦ ?_
      have h1' : idx < I.1.numSets * I.1.numElems := by
        simpa [List.length_flatMap, List.map_const'] using h1
      have hj : idx / I.1.numElems < I.1.numSets := Nat.div_lt_of_lt_mul (by linarith)
      have hv : idx % I.1.numElems < I.1.numElems :=
        Nat.mod_lt _ (by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h1')
      have hget := getElem?_flatMap_const_fu (List.finRange I.1.numSets)
        (fun _ ↦ (List.finRange I.1.numElems).map fun _ ↦ true) I.1.numElems
        (fun _ ↦ by simp) (i := idx / I.1.numElems) (j := idx % I.1.numElems)
        (by simpa using hj) hv
      rw [show idx / I.1.numElems * I.1.numElems + idx % I.1.numElems = idx by
        rw [mul_comm]; exact Nat.div_add_mod idx I.1.numElems, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem (by simpa using hv)] at hget
      simp only [List.getElem_map, Option.some.injEq] at hget
      dsimp only [Function.comp_apply]
      simp only [List.getElem_replicate, hget]
    · have hfr1 : List.finRange 1 = [(0 : Fin 1)] := rfl
      dsimp only [Function.comp_apply]
      rw [ExplicitFiniteKROInstance.objSigns_def, ExplicitFiniteKROInstance.objEntries_def]
      dsimp only [setCoverYesKRO]
      rw [flatTable_def, hfr1, List.flatMap_singleton, setCoverBits_def, List.map_flatMap]
      refine List.flatMap_congr fun j _ ↦ ?_
      rw [List.map_map]; refine List.map_congr_left fun v _ ↦ ?_
      dsimp only [Function.comp_def]
      by_cases hv : v ∈ I.1.sets j <;> simp [hv]
    · have hmag : (setCoverYesKRO I.1).objMags =
          (List.range (I.1.numSets * I.1.numElems)).map
            (fun idx ↦ if (setCoverBits I.1).getD idx false then 1 else 0) := by
        refine List.ext_getElem (by simp [setCoverYesKRO]) fun idx h1 h2 ↦ ?_
        have h1' : idx < (setCoverYesKRO I.1).objEntries.length := by
          simpa [ExplicitFiniteKROInstance.objMags_def] using h1
        simp only [ExplicitFiniteKROInstance.objMags_def, ExplicitFiniteKROInstance.objEntries_def,
          List.length_map, length_flatTable, setCoverYesKRO, one_mul, List.length_range] at h1 h2
        have hj : idx / I.1.numElems < I.1.numSets := Nat.div_lt_of_lt_mul (by linarith)
        have hv : idx % I.1.numElems < I.1.numElems :=
          Nat.mod_lt _ (by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h1)
        have hidx : (0 * I.1.numSets + idx / I.1.numElems) * I.1.numElems + idx % I.1.numElems =
            idx := by rw [zero_mul, zero_add, mul_comm, Nat.div_add_mod]
        have htab := flatTable_getElem? 1 I.1.numSets I.1.numElems
          (fun _ iy iξ ↦ if iξ ∈ I.1.sets iy then (-1 : ℤ) else 0) Nat.zero_lt_one hj hv
        rw [hidx] at htab
        have htab' : (setCoverYesKRO I.1).objEntries[idx] =
            if ⟨idx % I.1.numElems, hv⟩ ∈ I.1.sets ⟨idx / I.1.numElems, hj⟩ then (-1 : ℤ)
            else 0 := Option.some.inj <| by
          rw [← List.getElem?_eq_getElem h1', ExplicitFiniteKROInstance.objEntries_def]; exact htab
        have hbit := setCoverBits_getD_entry I.1 ⟨idx / I.1.numElems, hj⟩ ⟨idx % I.1.numElems, hv⟩
        rw [show (idx / I.1.numElems) * I.1.numElems + idx % I.1.numElems = idx by
          rw [mul_comm]; exact Nat.div_add_mod _ _] at hbit
        simp only [ExplicitFiniteKROInstance.objMags_def, List.getElem_map, List.getElem_range]
        rw [htab', hbit]
        by_cases hmem : ⟨idx % I.1.numElems, hv⟩ ∈ I.1.sets ⟨idx / I.1.numElems, hj⟩ <;>
          simp [hmem]
      rw [hmag, List.flatMap_map]
      refine List.flatMap_congr fun idx _ ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hb : (setCoverBits I.1).getD idx false = true <;>
        simp only [hb, ↓reduceIte, Bool.false_eq_true, encodeUnaryNat_def] <;> rfl
  refine (ComputableInPolyTime.ite hZero (pconst (oneScenarioYesKRO, 1))
    (ComputableInPolyTime.ite hCov (hInstYes.prodMk hk)
      (pconst (twoScenarioNoKRO, 1)))).of_eq fun I ↦ ?_
  dsimp only [setCoverToKRO, Function.comp_apply]
  by_cases he : I.1.numElems = 0
  · simp [he]
  · have hcov_eq :
        ((List.range I.1.numElems).all fun v ↦ (List.range I.1.numSets).any fun j ↦
          decide (j < I.1.numSets) && (decide (v < I.1.numElems) &&
            (setCoverBits I.1).getD (j * I.1.numElems + v) false)) = decide I.1.IsCoverable := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, SetCoverInstance.isCoverable_iff_isCover_univ,
        SetCoverInstance.isCover_iff, Finset.mem_univ, true_and]
      exact ⟨fun h v ↦ let ⟨j, hj, _, _, hb⟩ := h v.1 v.2;
          ⟨⟨j, hj⟩, of_decide_eq_true (setCoverBits_getD_entry I.1 ⟨j, hj⟩ v ▸ hb)⟩,
        fun h v hv ↦ let ⟨j, hvj⟩ := h ⟨v, hv⟩;
          ⟨j.1, j.2, j.2, hv, setCoverBits_getD_entry I.1 j ⟨v, hv⟩ ▸ decide_eq_true hvj⟩⟩
    simp only [he, ↓reduceIte, hcov_eq]
    by_cases hcov : I.1.IsCoverable <;>
      simp only [hcov, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Polynomial-time many-one reduction from `setCoverLanguage` to `kEquivLanguage`. -/
theorem polyTimeManyOneReducible_setCover_kEquiv :
    PolyTimeManyOneReducible encodeSetCoverDecision encodeExplicitFiniteKRODecision
      setCoverLanguage kEquivLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToKRO, computableInPolyTime_setCoverToKRO, fun I ↦ (setCoverToKRO_mem_iff I).symm⟩

/-- `kEquivLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem kEquivLanguage_isNPHard : IsNPHard encodeExplicitFiniteKRODecision kEquivLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_setCover.trans polyTimeManyOneReducible_setCover_kEquiv)

/-- **Theorem**: `kEquivLanguage` is unconditionally
$\mathrm{NP}$-complete for explicit finite `(2RO-C)`/`(k-ARO-C)` instances. -/
theorem kEquivLanguage_isNPComplete :
    IsNPComplete encodeExplicitFiniteKRODecision kEquivLanguage :=
  IsNPComplete.of_threeSAT_reducible kEquivLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_setCover.trans polyTimeManyOneReducible_setCover_kEquiv)

end ExplicitNPComplete

end Papers.arxiv_2409_12630
