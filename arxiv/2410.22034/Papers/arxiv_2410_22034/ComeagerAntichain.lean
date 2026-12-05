module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Marks, Dino Rossegger, Theodore
   Slaman, "Hausdorff dimension and countable Borel equivalence relations", arXiv:2410.22034,
   https://arxiv.org/abs/2410.22034, DOI: https://doi.org/10.1090/proc/17496. Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2410_22034.GaugesAndMeasure
public import TauCeti.SetTheory.Descriptive.BorelReducibility

import PaperLib.SetTheory.Descriptive.BorelGraph
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Locally Countable Borel Quasi-Orders, Comeager Generic Trees, and Cantor Antichains

This module formalizes Sections 2 and 3 of Marks, Rossegger, and Slaman, *Hausdorff dimension and
countable Borel equivalence relations* (arXiv:2410.22034):

1. **Locally countable Borel quasi-orders and antichains**:
   defines `IsLocallyCountableBorelPreorder` and `IsQuasiOrderAntichain`, proves conversion from
   `Setoid.IsCountableBorel` via `setoidPreorder`, pullback under measurable injections, smoothness
   of restricted countable Borel equivalence relations on antichains
   (`IsQuasiOrderAntichain.isSmooth_subtype`), and Lusin–Novikov Borel generator extraction
   (`exists_borel_generators_of_isLocallyCountableBorelPreorder`).
2. **Comeager generic forced trees (`comeager_good`)**:
   proves by Baire category on $2^{<\omega} \to 2$ that for every infinite $A \subseteq \mathbb{N}$
   and every countable family of Borel functions $(f_i)_{i \in \omega}$ on Cantor space
   $2^\omega$, comeagerly many selectors $y$ satisfy $\mu_{A,y}$-almost surely that
   $f_i(x) \notin [T_{A,y}]$ whenever $f_i(x) \neq x$.
3. **Closed antichains and smooth subsets on Cantor space**:
   proves `exists_closed_antichain_of_higherOrder`, `exists_closed_smooth_of_countableBorel`,
   `dimH_cantor_le_one`, `exists_closed_smooth_dimH_eq_one`, and
   `exists_closed_antichain_dimH_eq_one`.

## Main declarations

- `IsLocallyCountableBorelPreorder`, `setoidPreorder`, `IsQuasiOrderAntichain`,
  `IsQuasiOrderAntichain.isSmooth_subtype`,
  `exists_borel_generators_of_isLocallyCountableBorelPreorder`
- `comeager_good`
- `exists_closed_antichain_of_higherOrder`, `exists_closed_smooth_of_countableBorel`,
  `dimH_cantor_le_one`, `exists_closed_smooth_dimH_eq_one`, `exists_closed_antichain_dimH_eq_one`

## Source correspondence

- `main.tex`:
  - Section 2: `IsLocallyCountableBorelPreorder`, `IsQuasiOrderAntichain`,
    `exists_borel_generators_of_isLocallyCountableBorelPreorder`.
  - Section 3, `lem:comeager_good`: `comeager_good`.
  - Section 3, `thm:main_thm`: `exists_closed_antichain_of_higherOrder`.
  - Section 1 & Section 3, `thm:bigthm`: `exists_closed_smooth_of_countableBorel`,
    `dimH_cantor_le_one`, `exists_closed_smooth_dimH_eq_one`.
  - Section 3, `cor:quasi-orderantichain`: `exists_closed_antichain_dimH_eq_one`.
-/

open Filter MeasureTheory PiNat Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_22034

open scoped Papers.arxiv_2410_22034

@[expose] public section

/-! ### Locally Countable Borel Quasi-Orders and Antichains -/

section QuasiOrdersAndLusinNovikov

/-- A preorder `q` on a measurable space `X` is a **locally countable Borel quasi-order** if its
order graph `{(x, y) | q.le x y}` is measurable in `X × X` and every principal lower set
`{x | q.le x y}` is countable. -/
def IsLocallyCountableBorelPreorder {X : Type*} [MeasurableSpace X] (q : Preorder X) : Prop :=
  MeasurableSet {p : X × X | q.le p.1 p.2} ∧ ∀ y : X, {x : X | q.le x y}.Countable

/-- Definitional unfolding of `IsLocallyCountableBorelPreorder`. -/
theorem isLocallyCountableBorelPreorder_def {X : Type*} [MeasurableSpace X] (q : Preorder X) :
    IsLocallyCountableBorelPreorder q =
      (MeasurableSet {p : X × X | q.le p.1 p.2} ∧ ∀ y : X, {x : X | q.le x y}.Countable) :=
  rfl

/-- Equivalence characterizing `IsLocallyCountableBorelPreorder q`. -/
@[simp, grind =]
theorem isLocallyCountableBorelPreorder_iff {X : Type*} [MeasurableSpace X] {q : Preorder X} :
    IsLocallyCountableBorelPreorder q ↔
      MeasurableSet {p : X × X | q.le p.1 p.2} ∧ ∀ y : X, {x : X | q.le x y}.Countable :=
  Iff.rfl

/-- The order graph of a locally countable Borel quasi-order is measurable in `X × X`. -/
theorem IsLocallyCountableBorelPreorder.measurableSet_graph {X : Type*} [MeasurableSpace X]
    {q : Preorder X} (hq : IsLocallyCountableBorelPreorder q) :
    MeasurableSet {p : X × X | q.le p.1 p.2} :=
  hq.1

/-- Every principal lower set `{x | q.le x y}` of a locally countable Borel quasi-order is
countable. -/
theorem IsLocallyCountableBorelPreorder.countable_lowerSet {X : Type*} [MeasurableSpace X]
    {q : Preorder X} (hq : IsLocallyCountableBorelPreorder q) (y : X) :
    {x : X | q.le x y}.Countable :=
  hq.2 y

/-- The preorder associated to an equivalence relation `E : Setoid X`, with `le := E`. -/
@[instance_reducible]
def setoidPreorder {X : Type*} (E : Setoid X) : Preorder X where
  le := E
  le_refl := E.refl
  le_trans _ _ _ h₁ h₂ := E.trans h₁ h₂

/-- Definitional unfolding of `setoidPreorder`. -/
theorem setoidPreorder_def {X : Type*} (E : Setoid X) :
    setoidPreorder E =
      { le := E
        le_refl := E.refl
        le_trans := fun _ _ _ h₁ h₂ ↦ E.trans h₁ h₂ } :=
  rfl

/-- Order relation in `setoidPreorder E`. -/
@[simp, grind =]
theorem setoidPreorder_le {X : Type*} (E : Setoid X) (x y : X) :
    (setoidPreorder E).le x y ↔ E x y :=
  Iff.rfl

/-- Every countable Borel equivalence relation induces a locally countable Borel quasi-order. -/
theorem IsLocallyCountableBorelPreorder.of_isCountableBorel {X : Type*} [MeasurableSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel) :
    IsLocallyCountableBorelPreorder (setoidPreorder E) := by
  refine ⟨hE.measurableSet_graph, fun y ↦ ?_⟩
  have heq : {x : X | (setoidPreorder E).le x y} = {x : X | E y x} := by
    ext x
    exact ⟨fun h ↦ E.symm h, fun h ↦ E.symm h⟩
  rw [heq]
  exact hE.countable_equivClass y

/-- Pullback of a locally countable Borel quasi-order along a measurable injective map is a
locally countable Borel quasi-order. -/
theorem IsLocallyCountableBorelPreorder.comap {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {q : Preorder Y} (hq : IsLocallyCountableBorelPreorder q)
    {f : X → Y} (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    IsLocallyCountableBorelPreorder (@Preorder.lift X Y q f) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · have hpre : {p : X × X | (@Preorder.lift X Y q f).le p.1 p.2} =
        Prod.map f f ⁻¹' {p : Y × Y | q.le p.1 p.2} := by
      ext ⟨x₁, x₂⟩
      rfl
    rw [hpre]
    exact hq.measurableSet_graph.preimage (hf_meas.prodMap hf_meas)
  · have hpre : {x : X | (@Preorder.lift X Y q f).le x y} =
        f ⁻¹' {z : Y | q.le z (f y)} := by
      ext x
      rfl
    rw [hpre]
    exact (hq.countable_lowerSet (f y)).preimage hf_inj

/-- Positive witness: `TauCeti.eZero` induces a locally countable Borel quasi-order on Cantor
space `ℕ → Bool`. -/
theorem isLocallyCountableBorelPreorder_eZero :
    IsLocallyCountableBorelPreorder (setoidPreorder TauCeti.eZero) :=
  IsLocallyCountableBorelPreorder.of_isCountableBorel TauCeti.instIsCountableBorelEZero

/-- Negative witness: the indiscrete preorder `setoidPreorder ⊤` on Cantor space `ℕ → Bool` is
not locally countable. -/
theorem not_isLocallyCountableBorelPreorder_top_cantor :
    ¬ IsLocallyCountableBorelPreorder (setoidPreorder (⊤ : Setoid (ℕ → Bool))) := fun h ↦
  Descriptive.not_isCountableBorel_top_cantor
    ((Setoid.isCountableBorel_iff _).mpr ⟨h.measurableSet_graph, fun y ↦ h.countable_lowerSet y⟩)

/-- A subset `B ⊆ X` is an **antichain** for a quasi-order `q : Preorder X` if no two distinct
elements of `B` are `q`-comparable. -/
def IsQuasiOrderAntichain {X : Type*} (q : Preorder X) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, q.le x y → x = y

/-- Definitional unfolding of `IsQuasiOrderAntichain`. -/
theorem isQuasiOrderAntichain_def {X : Type*} (q : Preorder X) (B : Set X) :
    IsQuasiOrderAntichain q B = ∀ x ∈ B, ∀ y ∈ B, q.le x y → x = y :=
  rfl

/-- Equivalence characterizing `IsQuasiOrderAntichain q B`. -/
@[simp, grind =]
theorem isQuasiOrderAntichain_iff {X : Type*} {q : Preorder X} {B : Set X} :
    IsQuasiOrderAntichain q B ↔ ∀ x ∈ B, ∀ y ∈ B, q.le x y → x = y :=
  Iff.rfl

/-- Every subset of a `q`-antichain is a `q`-antichain. -/
theorem IsQuasiOrderAntichain.mono {X : Type*} {q : Preorder X} {A B : Set X}
    (hB : IsQuasiOrderAntichain q B) (hAB : A ⊆ B) : IsQuasiOrderAntichain q A :=
  fun x hx y hy hxy ↦ hB x (hAB hx) y (hAB hy) hxy

/-- If `E` is an equivalence relation on a countably separated measurable space `X` and
`B ⊆ X` is an `E`-antichain, then `E` restricted to `B` is smooth. -/
theorem IsQuasiOrderAntichain.isSmooth_subtype {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {E : Setoid X} {B : Set X}
    (hB : IsQuasiOrderAntichain (setoidPreorder E) B) :
    (E.comap (Subtype.val : B → X)).IsSmooth := by
  have heq : E.comap (Subtype.val : B → X) = (⊥ : Setoid B) := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨fun hxy ↦ Subtype.ext (hB x hx y hy hxy), fun hxy ↦ by
      cases hxy
      exact E.refl x⟩
  rw [heq]
  exact Setoid.isSmooth_bot_iff.mpr (@MeasurableSpace.Subtype.countablySeparated X _ _ B)

/-- **Lusin–Novikov generator extraction**: every locally countable Borel quasi-order `q` on a
nonempty standard Borel space `X` is generated by a countable family of Borel functions
`f : ℕ → X → X` such that `q.le y x ↔ ∃ i, f i x = y`. -/
theorem exists_borel_generators_of_isLocallyCountableBorelPreorder {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] {q : Preorder X}
    (hq : IsLocallyCountableBorelPreorder q) :
    ∃ f : ℕ → X → X, (∀ i : ℕ, Measurable (f i)) ∧ ∀ x y : X, q.le y x ↔ ∃ i : ℕ, f i x = y := by
  let R : Set (X × X) := {p : X × X | q.le p.2 p.1}
  have hR_meas : MeasurableSet R := by
    have hpre : R = Prod.swap ⁻¹' {p : X × X | q.le p.1 p.2} := by
      ext ⟨x, y⟩
      rfl
    rw [hpre]
    exact hq.measurableSet_graph.preimage measurable_swap
  have hR_cnt : ∀ x : X, (Descriptive.verticalSection R x).Countable := fun x ↦ by
    have heq : Descriptive.verticalSection R x = {y : X | q.le y x} := by
      ext y
      rw [Descriptive.mem_verticalSection]
      rfl
    rw [heq]
    exact hq.countable_lowerSet x
  obtain ⟨P, hPm, hPsec, hPcov⟩ := hR_meas.exists_countable_encard_verticalSection_le_one hR_cnt
  let f : ℕ → X → X := Descriptive.countableUnionSectionFn P (fun _ ↦ 1)
  refine ⟨f, fun i ↦ Descriptive.measurable_countableUnionSectionFn hPm (fun n x ↦ by
    simpa using hPsec n x) i, fun x y ↦ ?_⟩
  have hx : x ∈ Prod.fst '' (⋃ n : ℕ, P n) := by
    rw [hPcov]
    exact ⟨(x, x), q.le_refl x, rfl⟩
  have hrange := Descriptive.range_countableUnionSectionFn_eq_verticalSection (R := P)
    (M := fun _ ↦ 1) (fun n z ↦ by simpa using hPsec n z) hx
  change q.le y x ↔ ∃ i : ℕ, f i x = y
  have hy_mem : q.le y x ↔ y ∈ Descriptive.verticalSection (⋃ n : ℕ, P n) x := by
    rw [hPcov]
    rfl
  rw [hy_mem, ← hrange]
  exact Set.mem_range.symm

end QuasiOrdersAndLusinNovikov

/-! ### Comeager Generic Forced Trees (`lem:comeager_good`) -/

section ComeagerGood

private def badSet (A : Set ℕ) (s : List Bool) (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (i : ℕ)
    (y : List Bool → Bool) : Set (ℕ → Bool) :=
  {x ∈ treeBranches A y | x ∈ PiNat.wordCylinder s ∧ f i x ∉ PiNat.wordCylinder s ∧
    ∀ n : ℕ, n ∈ A → f i x n = y (PiNat.res (f i x) n).reverse}

private def badApprox (A : Set ℕ) (s : List Bool) (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (i : ℕ)
    (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) (y : List Bool → Bool) :
    Set (ℕ → Bool) :=
  {x ∈ treeBranches A y | x ∈ PiNat.wordCylinder s ∧ f i x ∉ PiNat.wordCylinder s ∧
    ∀ (n : ℕ) (hn : n ≤ k), n ∈ A →
      f i x n = p ⟨(PiNat.res (f i x) n).reverse, by simpa using hn⟩}

private def badApproxBit (A : Set ℕ) (s : List Bool) (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (i : ℕ)
    (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) (n : ℕ) (b : Bool)
    (y : List Bool → Bool) : Set (ℕ → Bool) :=
  {x ∈ badApprox A s f i k p y | f i x n = b}

private def badApproxTail (A : Set ℕ) (s : List Bool) (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (i : ℕ)
    (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | x ∈ PiNat.wordCylinder s ∧ f i x ∉ PiNat.wordCylinder s ∧
    ∀ (n : ℕ) (hn : n ≤ k), n ∈ A →
      f i x n = p ⟨(PiNat.res (f i x) n).reverse, by simpa using hn⟩}

private lemma badApprox_eq_inter (A : Set ℕ) (s : List Bool)
    (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (i k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool)
    (y : List Bool → Bool) :
    badApprox A s f i k p y = treeBranches A y ∩ badApproxTail A s f i k p :=
  rfl

private lemma badApproxBit_eq_inter (A : Set ℕ) (s : List Bool)
    (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (i k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool)
    (n : ℕ) (b : Bool) (y : List Bool → Bool) :
    badApproxBit A s f i k p n b y =
      treeBranches A y ∩ (badApproxTail A s f i k p ∩ {x : ℕ → Bool | f i x n = b}) := by
  ext x
  simp [badApproxBit, badApprox_eq_inter, and_assoc]

private lemma measurableSet_badApproxTail {A : Set ℕ} {s : List Bool}
    {f : ℕ → (ℕ → Bool) → (ℕ → Bool)} {i : ℕ} (hf : Measurable (f i))
    {k : ℕ} (p : {t : List Bool // t.length ≤ k} → Bool) :
    MeasurableSet (badApproxTail A s f i k p) := by
  classical
  have h1 : MeasurableSet (PiNat.wordCylinder s) := PiNat.measurableSet_wordCylinder s
  have h2 : MeasurableSet (f i ⁻¹' (PiNat.wordCylinder s)ᶜ) :=
    hf (PiNat.measurableSet_wordCylinder s).compl
  have h3 : MeasurableSet {x : ℕ → Bool | ∀ (n : ℕ) (hn : n ≤ k), n ∈ A →
      f i x n = p ⟨(PiNat.res (f i x) n).reverse, by simpa using hn⟩} := by
    have heq : {x : ℕ → Bool | ∀ (n : ℕ) (hn : n ≤ k), n ∈ A →
        f i x n = p ⟨(PiNat.res (f i x) n).reverse, by simpa using hn⟩} =
        ⋂ n : Fin (k + 1), {x : ℕ → Bool | n.1 ∈ A →
          f i x n.1 = p ⟨(PiNat.res (f i x) n.1).reverse, by
            simpa using Nat.le_of_lt_succ n.2⟩} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h n hnA ↦ h n.1 (Nat.le_of_lt_succ n.2) hnA,
        fun h n hn hnA ↦ h ⟨n, Nat.lt_succ_of_le hn⟩ hnA⟩
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ ?_
    by_cases hnA : n.1 ∈ A
    · simp only [hnA, true_implies]
      have hvec : {x : ℕ → Bool | f i x n.1 = p ⟨(PiNat.res (f i x) n.1).reverse, by
          simpa using Nat.le_of_lt_succ n.2⟩} =
          ⋃ v : List.Vector Bool n.1,
            (f i ⁻¹' PiNat.wordCylinder v.toList) ∩
              {x : ℕ → Bool | f i x n.1 = p ⟨v.toList, by
                simpa [v.toList_length] using Nat.le_of_lt_succ n.2⟩} := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
        constructor
        · intro hx
          let v : List.Vector Bool n.1 := ⟨(PiNat.res (f i x) n.1).reverse, by simp⟩
          refine ⟨v, ?_, hx⟩
          change f i x ∈ PiNat.wordCylinder (PiNat.res (f i x) n.1).reverse
          rw [PiNat.wordCylinder_reverse_res]
          exact PiNat.self_mem_cylinder _ _
        · rintro ⟨v, hxv, hfx⟩
          have hres : (PiNat.res (f i x) n.1).reverse = v.toList := by
            rw [PiNat.reverse_res]
            refine List.ext_getElem (by simp [v.toList_length]) fun j hj₁ hj₂ ↦ ?_
            have hj : j < v.toList.length := by simpa using hj₂
            rw [List.getElem_ofFn]
            exact PiNat.mem_wordCylinder_iff.mp hxv j hj
          simpa [hres] using hfx
      rw [hvec]
      refine MeasurableSet.iUnion fun v ↦ ?_
      refine (hf (PiNat.measurableSet_wordCylinder v.toList)).inter ?_
      exact ((measurable_pi_apply n.1).comp hf) (measurableSet_singleton _)
    · simp [hnA]
  exact h1.inter (h2.inter h3)

private lemma measurableSet_badApproxBit {A : Set ℕ} {s : List Bool}
    {f : ℕ → (ℕ → Bool) → (ℕ → Bool)} {i : ℕ} (hf : Measurable (f i))
    {k : ℕ} (p : {t : List Bool // t.length ≤ k} → Bool) (n : ℕ) (b : Bool)
    (y : List Bool → Bool) :
    MeasurableSet (badApproxBit A s f i k p n b y) := by
  rw [badApproxBit_eq_inter]
  exact (measurableSet_treeBranches A y).inter
    ((measurableSet_badApproxTail hf p).inter (((measurable_pi_apply n).comp hf)
      (measurableSet_singleton b)))

private lemma measurable_treeUniformMeasure_inter {A : Set ℕ} {T : Set (ℕ → Bool)}
    (hT : MeasurableSet T) :
    Measurable (fun y : List Bool → Bool ↦ treeUniformMeasure A y (treeBranches A y ∩ T)) := by
  let S_prod : Set ((List Bool → Bool) × (ℕ → Bool)) :=
    (fun q : (List Bool → Bool) × (ℕ → Bool) ↦ branchOf A q.1 q.2) ⁻¹' T
  have hS_prod : MeasurableSet S_prod := hT.preimage (measurable_branchOf A)
  have heq : (fun y : List Bool → Bool ↦ treeUniformMeasure A y (treeBranches A y ∩ T)) =
      fun y : List Bool → Bool ↦ cantorUniformMeasure (Prod.mk y ⁻¹' S_prod) := by
    ext y
    rw [← map_branchOf_cantorUniformMeasure A y,
      Measure.map_apply (measurable_branchOf_snd A y) ((measurableSet_treeBranches A y).inter hT)]
    congr 1
    ext z
    simp only [mem_preimage, mem_inter_iff, S_prod]
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨branchOf_mem_treeBranches A y z, hz⟩⟩
  rw [heq]
  exact _root_.measurable_measure_prodMk_left hS_prod

private lemma measurable_badApprox {A : Set ℕ} {s : List Bool}
    {f : ℕ → (ℕ → Bool) → (ℕ → Bool)} {i : ℕ} (hf : Measurable (f i))
    {k : ℕ} (p : {t : List Bool // t.length ≤ k} → Bool) :
    Measurable (fun y : List Bool → Bool ↦ treeUniformMeasure A y (badApprox A s f i k p y)) :=
  measurable_treeUniformMeasure_inter (measurableSet_badApproxTail hf p)

private lemma measurable_badApproxBit {A : Set ℕ} {s : List Bool}
    {f : ℕ → (ℕ → Bool) → (ℕ → Bool)} {i : ℕ} (hf : Measurable (f i))
    {k : ℕ} (p : {t : List Bool // t.length ≤ k} → Bool) (n : ℕ) (b : Bool) :
    Measurable
      (fun y : List Bool → Bool ↦ treeUniformMeasure A y (badApproxBit A s f i k p n b y)) := by
  have heq :
      (fun y : List Bool → Bool ↦ treeUniformMeasure A y (badApproxBit A s f i k p n b y)) =
        fun y ↦ treeUniformMeasure A y
          (treeBranches A y ∩ (badApproxTail A s f i k p ∩ {x : ℕ → Bool | f i x n = b})) := by
    ext y
    rw [badApproxBit_eq_inter]
  rw [heq]
  exact measurable_treeUniformMeasure_inter ((measurableSet_badApproxTail hf p).inter
    (((measurable_pi_apply n).comp hf) (measurableSet_singleton b)))

private lemma finite_length_le (k : ℕ) : Finite {t : List Bool // t.length ≤ k} := by
  let φ : {t : List Bool // t.length ≤ k} → (Fin k → Option Bool) := fun t j ↦ t.1[j.1]?
  refine Finite.of_injective φ fun t₁ t₂ h ↦ Subtype.ext (List.ext_getElem? fun j ↦ ?_)
  by_cases hj : j < k
  · exact congr_fun h ⟨j, hj⟩
  · have h1 : t₁.1.length ≤ j := t₁.2.trans (not_lt.mp hj)
    have h2 : t₂.1.length ≤ j := t₂.2.trans (not_lt.mp hj)
    simp [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

private def treeCyl (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) :
    Set (List Bool → Bool) :=
  {y : List Bool → Bool | ∀ t : {t : List Bool // t.length ≤ k}, y t.1 = p t}

private lemma isOpen_treeCyl (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) :
    IsOpen (treeCyl k p) := by
  have : Finite {t : List Bool // t.length ≤ k} := finite_length_le k
  have heq : treeCyl k p = ⋂ t : {t : List Bool // t.length ≤ k},
      (fun y : List Bool → Bool ↦ y t.1) ⁻¹' {p t} := by
    ext y
    simp [treeCyl]
  rw [heq]
  exact isOpen_iInter_of_finite fun t ↦ (isOpen_discrete _).preimage (continuous_apply t.1)

private lemma nonempty_treeCyl (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) :
    (treeCyl k p).Nonempty := by
  classical
  refine ⟨fun t ↦ if h : t.length ≤ k then p ⟨t, h⟩ else false, fun t ↦ ?_⟩
  simp [t.2]

private lemma exists_treeCyl_subset_of_open {k : ℕ} {p : {t : List Bool // t.length ≤ k} → Bool}
    {V : Set (List Bool → Bool)} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hV_sub : V ⊆ treeCyl k p) :
    ∃ (k' : ℕ) (p' : {t : List Bool // t.length ≤ k'} → Bool),
      ∃ hk : k < k',
        (∀ t : {t : List Bool // t.length ≤ k}, p' ⟨t.1, t.2.trans hk.le⟩ = p t) ∧
          treeCyl k' p' ⊆ V := by
  obtain ⟨y₀, hy₀⟩ := hV_ne
  obtain ⟨F, u, hu, hFu⟩ := isOpen_pi_iff.mp hV_open y₀ hy₀
  let k' : ℕ := max (k + 1) (F.sup List.length)
  have hk_lt : k < k' := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
  let p' : {t : List Bool // t.length ≤ k'} → Bool := fun t ↦ y₀ t.1
  refine ⟨k', p', hk_lt, fun t ↦ (hV_sub hy₀) t, fun y hy ↦ hFu fun t htF ↦ ?_⟩
  have hlen : t.length ≤ k' := (Finset.le_sup (f := List.length) htF).trans (le_max_right _ _)
  have hy_eq : y t = y₀ t := hy ⟨t, hlen⟩
  rw [hy_eq]
  exact (hu t htF).2

private lemma branchOf_eq_on_wordCylinder {A : Set ℕ} {s : List Bool} {y₁ y₂ : List Bool → Bool}
    (hy : ∀ t : List Bool, (t.length < s.length ∨ s <+: t) → y₁ t = y₂ t) (z : ℕ → Bool) :
    (∀ m : ℕ, m < s.length → branchOf A y₁ z m = branchOf A y₂ z m) ∧
      (branchOf A y₁ z ∈ PiNat.wordCylinder s → branchOf A y₁ z = branchOf A y₂ z) := by
  have hlt : ∀ m : ℕ, m < s.length → branchOf A y₁ z m = branchOf A y₂ z m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hmA : m ∈ A
      · rw [branchOf_apply_mem y₁ z hmA, branchOf_apply_mem y₂ z hmA]
        have hlist : (List.ofFn fun i : Fin m ↦ branchOf A y₁ z i.1) =
            List.ofFn fun i : Fin m ↦ branchOf A y₂ z i.1 :=
          List.ofFn_inj.mpr (funext fun i ↦ ih i.1 i.2 (i.2.trans hm))
        rw [hlist]
        refine hy _ (Or.inl ?_)
        simpa using hm
      · rw [branchOf_apply_notMem y₁ z hmA, branchOf_apply_notMem y₂ z hmA]
  refine ⟨hlt, fun hz ↦ ?_⟩
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m s.length with hm | hm
    · exact hlt m hm
    · by_cases hmA : m ∈ A
      · rw [branchOf_apply_mem y₁ z hmA, branchOf_apply_mem y₂ z hmA]
        have hlist : (List.ofFn fun i : Fin m ↦ branchOf A y₁ z i.1) =
            List.ofFn fun i : Fin m ↦ branchOf A y₂ z i.1 :=
          List.ofFn_inj.mpr (funext fun i ↦ ih i.1 i.2)
        rw [hlist]
        refine hy _ (Or.inr ?_)
        refine List.prefix_iff_eq_take.mpr (List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_)
        · simp [hm]
        · have hj_lt : j < m := hj₁.trans_le hm
          have hget₁ : (List.ofFn fun i : Fin m ↦ branchOf A y₂ z i.1)[j]'(by
              simpa using hj_lt) = branchOf A y₂ z j := by
            simp
          rw [List.getElem_take, hget₁, ← ih j hj_lt]
          exact (PiNat.mem_wordCylinder_iff.mp hz j hj₁).symm
      · rw [branchOf_apply_notMem y₁ z hmA, branchOf_apply_notMem y₂ z hmA]

private lemma treeUniformMeasure_inter_wordCylinder_eq {A : Set ℕ} {s : List Bool}
    {y₁ y₂ : List Bool → Bool}
    (hy : ∀ t : List Bool, (t.length < s.length ∨ s <+: t) → y₁ t = y₂ t)
    {T : Set (ℕ → Bool)} (hT : MeasurableSet T) (hT_sub : T ⊆ PiNat.wordCylinder s) :
    treeUniformMeasure A y₁ (treeBranches A y₁ ∩ T) =
      treeUniformMeasure A y₂ (treeBranches A y₂ ∩ T) := by
  have hy' : ∀ t : List Bool, (t.length < s.length ∨ s <+: t) → y₂ t = y₁ t :=
    fun t ht ↦ (hy t ht).symm
  rw [← map_branchOf_cantorUniformMeasure A y₁, ← map_branchOf_cantorUniformMeasure A y₂,
    Measure.map_apply (measurable_branchOf_snd A y₁) ((measurableSet_treeBranches A y₁).inter hT),
    Measure.map_apply (measurable_branchOf_snd A y₂) ((measurableSet_treeBranches A y₂).inter hT)]
  congr 1
  ext z
  simp only [mem_preimage, mem_inter_iff]
  constructor
  · rintro ⟨_, hzT⟩
    have hbr := (branchOf_eq_on_wordCylinder hy z).2 (hT_sub hzT)
    exact ⟨branchOf_mem_treeBranches A y₂ z, hbr ▸ hzT⟩
  · rintro ⟨_, hzT⟩
    have hbr := (branchOf_eq_on_wordCylinder hy' z).2 (hT_sub hzT)
    exact ⟨branchOf_mem_treeBranches A y₁ z, hbr ▸ hzT⟩

private lemma isMeagre_diff_of_locally_meagre {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U S : Set X} (hU : IsOpen U) (hS : BaireMeasurableSet S)
    (hloc : ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ U →
      ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ IsMeagre (W \ S)) :
    IsMeagre (U \ S) := by
  obtain ⟨O, hO_open, hSO⟩ := hS.residualEq_isOpen
  have hO_diff : IsMeagre (O \ S) := by
    filter_upwards [hSO] with x hx
    exact fun hxOS ↦ hxOS.2 (hx.mpr hxOS.1)
  have hS_diff : IsMeagre (S \ O) := by
    filter_upwards [hSO] with x hx
    exact fun hxSO ↦ hxSO.2 (hx.mp hxSO.1)
  have hcl : IsMeagre (closure O \ O) := by
    filter_upwards [closure_residualEq hO_open.isLocallyClosed] with x hx
    exact fun hxcl ↦ hxcl.2 (hx.mp hxcl.1)
  have hV_empty : U \ closure O = ∅ := by
    by_contra hne
    obtain ⟨W, hWV, hW_open, hW_ne, hWS⟩ := hloc (U \ closure O)
      (hU.sdiff isClosed_closure) (nonempty_iff_ne_empty.mpr hne) sdiff_subset
    have hW_disj : W ∩ O = ∅ := eq_empty_of_forall_notMem fun x ⟨hxW, hxO⟩ ↦
      (hWV hxW).2 (subset_closure hxO)
    have hW_sub : W ⊆ (W \ S) ∪ (S \ O) := fun x hxW ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, fun hxO ↦ notMem_empty x (hW_disj ▸ ⟨hxW, hxO⟩)⟩
      · exact Or.inl ⟨hxW, hxS⟩
    exact not_isMeagre_of_isOpen hW_open hW_ne ((hWS.union hS_diff).mono hW_sub)
  have hsub : U \ S ⊆ (O \ S) ∪ (closure O \ O) := fun x ⟨hxU, hxS⟩ ↦ by
    have hx_cl : x ∈ closure O := by
      by_contra hnc
      exact notMem_empty x (hV_empty ▸ ⟨hxU, hnc⟩)
    by_cases hxO : x ∈ O
    · exact Or.inl ⟨hxO, hxS⟩
    · exact Or.inr ⟨hx_cl, hxO⟩
  exact (hO_diff.union hcl).mono hsub

private lemma ennreal_sub_half_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hle : 2⁻¹ * (a + b) ≤ a) :
    b ≤ 2⁻¹ * (a + b) := by
  have hsum : a + b = 2⁻¹ * (a + b) + 2⁻¹ * (a + b) := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hadd : a + b ≤ a + 2⁻¹ * (a + b) := calc
    a + b = 2⁻¹ * (a + b) + 2⁻¹ * (a + b) := hsum
    _ ≤ a + 2⁻¹ * (a + b) := add_le_add hle le_rfl
  exact (ENNReal.add_le_add_iff_left ha).mp hadd

private def goodExt (A : Set ℕ) (s : List Bool) (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (i : ℕ)
    (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) : Set (List Bool → Bool) :=
  {y : List Bool → Bool |
    ∃ (m : ℕ) (q : {t : List Bool // t.length ≤ m} → Bool),
      ∃ (hkm : k < m),
        (∀ t : {t : List Bool // t.length ≤ k}, q ⟨t.1, t.2.trans hkm.le⟩ = p t) ∧
        y ∈ treeCyl m q ∧
        treeUniformMeasure A y (badApprox A s f i m q y) ≤
          2⁻¹ * treeUniformMeasure A y (badApprox A s f i k p y)}

private lemma measurableSet_goodExt {A : Set ℕ} {s : List Bool}
    {f : ℕ → (ℕ → Bool) → (ℕ → Bool)} {i : ℕ} (hf : Measurable (f i))
    (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) :
    MeasurableSet (goodExt A s f i k p) := by
  have heq : goodExt A s f i k p = ⋃ (m : ℕ) (hkm : k < m)
      (q : {t : List Bool // t.length ≤ m} → Bool)
      (_ : ∀ t : {t : List Bool // t.length ≤ k}, q ⟨t.1, t.2.trans hkm.le⟩ = p t),
      treeCyl m q ∩
        {y : List Bool → Bool | treeUniformMeasure A y (badApprox A s f i m q y) ≤
          2⁻¹ * treeUniformMeasure A y (badApprox A s f i k p y)} := by
    ext y
    simp only [goodExt, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨m, q, hkm, hq, hy, hle⟩ ↦ ⟨m, hkm, q, hq, hy, hle⟩,
      fun ⟨m, hkm, q, hq, hy, hle⟩ ↦ ⟨m, q, hkm, hq, hy, hle⟩⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have : Finite {t : List Bool // t.length ≤ m} := finite_length_le m
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  refine (isOpen_treeCyl m q).measurableSet.inter ?_
  exact measurableSet_le (measurable_badApprox hf q) ((measurable_badApprox hf p).const_mul 2⁻¹)

private lemma comeager_good_flip_step {A : Set ℕ} {s : List Bool}
    {f : ℕ → (ℕ → Bool) → (ℕ → Bool)} {i : ℕ} (hf : Measurable (f i))
    {k : ℕ} {p : {t : List Bool // t.length ≤ k} → Bool}
    {k' : ℕ} {p' : {t : List Bool // t.length ≤ k'} → Bool}
    (hk_lt : k < k')
    (hp'_ext : ∀ t : {t : List Bool // t.length ≤ k}, p' ⟨t.1, t.2.trans hk_lt.le⟩ = p t)
    {V : Set (List Bool → Bool)} (hcyl'_sub : treeCyl k' p' ⊆ V)
    {n : ℕ} (hnA : n ∈ A) (hk'_lt_n : k' < n) (hs_le_n : s.length ≤ n)
    (b : Bool) {m : ℕ} (hnm : n ≤ m) (q' : {t : List Bool // t.length ≤ m} → Bool)
    (hq'_ext : ∀ t : {t : List Bool // t.length ≤ k'},
      q' ⟨t.1, t.2.trans (hk'_lt_n.le.trans hnm)⟩ = p' t)
    (hmeagre_q' : IsMeagre (treeCyl m q' ∩
      (if b = false then
        {y : List Bool → Bool |
          treeUniformMeasure A y (badApproxBit A s f i k p n false y) <
            2⁻¹ * treeUniformMeasure A y (badApprox A s f i k p y)}ᶜ
      else
        {y : List Bool → Bool |
          treeUniformMeasure A y (badApproxBit A s f i k p n false y) <
            2⁻¹ * treeUniformMeasure A y (badApprox A s f i k p y)}))) :
    ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ IsMeagre (W \ goodExt A s f i k p) := by
  classical
  let C : Set (List Bool → Bool) :=
    {y : List Bool → Bool |
      treeUniformMeasure A y (badApproxBit A s f i k p n false y) <
        2⁻¹ * treeUniformMeasure A y (badApprox A s f i k p y)}
  have hkm : k < m := hk_lt.trans (hk'_lt_n.trans_le hnm)
  let q : {t : List Bool // t.length ≤ m} → Bool := fun t ↦
    if t.1.length = n ∧ ¬(s <+: t.1) then b else q' t
  have hq_ext_p' : ∀ t : {t : List Bool // t.length ≤ k'},
      q ⟨t.1, t.2.trans (hk'_lt_n.le.trans hnm)⟩ = p' t := fun t ↦ by
    have hne : t.1.length ≠ n := (t.2.trans_lt hk'_lt_n).ne
    simp only [q, hne, false_and, ↓reduceIte]
    exact hq'_ext t
  have hq_ext_p : ∀ t : {t : List Bool // t.length ≤ k},
      q ⟨t.1, t.2.trans hkm.le⟩ = p t := fun t ↦ by
    rw [hq_ext_p' ⟨t.1, t.2.trans hk_lt.le⟩, hp'_ext t]
  have hcyl_q_sub : treeCyl m q ⊆ V := fun y hy ↦ hcyl'_sub fun t ↦ by
    rw [← hq_ext_p' t]
    exact hy ⟨t.1, t.2.trans (hk'_lt_n.le.trans hnm)⟩
  let D : Set (List Bool) := {t : List Bool |
    ∃ ht : t.length ≤ m, t.length = n ∧ ¬(s <+: t) ∧ q' ⟨t, ht⟩ ≠ b}
  let Hfun : (List Bool → Bool) → (List Bool → Bool) := fun y t ↦
    if t ∈ D then !(y t) else y t
  have hH_inv : Function.Involutive Hfun := fun y ↦ by
    ext t
    dsimp [Hfun]
    split_ifs <;> simp
  let H : (List Bool → Bool) ≃ₜ (List Bool → Bool) :=
    { toFun := Hfun
      invFun := Hfun
      left_inv := hH_inv
      right_inv := hH_inv
      continuous_toFun := continuous_pi fun t ↦ by
        dsimp [Hfun]
        split_ifs
        · exact continuous_of_discreteTopology.comp (continuous_apply t)
        · exact continuous_apply t
      continuous_invFun := continuous_pi fun t ↦ by
        dsimp [Hfun]
        split_ifs
        · exact continuous_of_discreteTopology.comp (continuous_apply t)
        · exact continuous_apply t }
  have hH_apply (y : List Bool → Bool) (t : List Bool) :
      H y t = if t ∈ D then !(y t) else y t :=
    rfl
  have hH_cyl : H ⁻¹' treeCyl m q' = treeCyl m q := by
    ext y
    simp only [mem_preimage, treeCyl, mem_ofPred_eq]
    refine forall_congr' fun t ↦ ?_
    rw [hH_apply]
    by_cases htD : t.1 ∈ D
    · have ⟨_, hlen, hns, hne⟩ := htD
      have hq't : q' t = !b := by
        cases hqb : q' t <;> cases b <;> simp_all
      have hqt : q t = b := by simp [q, hlen, hns]
      split_ifs
      rw [hq't, hqt]
      cases y t.1 <;> cases b <;> decide
    · have hqt : q t = q' t := by
        dsimp [q]
        split_ifs with h
        · by_contra hne
          exact htD ⟨t.2, h.1, h.2, fun heq ↦ hne heq.symm⟩
        · rfl
      split_ifs
      rw [hqt]
  have hH_C : H ⁻¹' C = C := by
    ext y
    have hy_agree : ∀ t : List Bool, (t.length < s.length ∨ s <+: t) → H y t = y t := fun t ht ↦ by
      have htD : t ∉ D := by
        rintro ⟨_, hlen, hns, -⟩
        rcases ht with hlt | hpref
        · exact (hlt.trans_le hs_le_n).ne hlen
        · exact hns hpref
      rw [hH_apply]
      split_ifs
      rfl
    have hT_all : badApproxTail A s f i k p ⊆ PiNat.wordCylinder s := fun x hx ↦ hx.1
    have hT_zero : (badApproxTail A s f i k p ∩ {x : ℕ → Bool | f i x n = false}) ⊆
        PiNat.wordCylinder s := fun x hx ↦ hx.1.1
    have hm_all : treeUniformMeasure A (H y) (badApprox A s f i k p (H y)) =
        treeUniformMeasure A y (badApprox A s f i k p y) := by
      rw [badApprox_eq_inter, badApprox_eq_inter]
      exact treeUniformMeasure_inter_wordCylinder_eq hy_agree
        (measurableSet_badApproxTail hf p) hT_all
    have hm_zero : treeUniformMeasure A (H y) (badApproxBit A s f i k p n false (H y)) =
        treeUniformMeasure A y (badApproxBit A s f i k p n false y) := by
      rw [badApproxBit_eq_inter, badApproxBit_eq_inter]
      exact treeUniformMeasure_inter_wordCylinder_eq hy_agree
        ((measurableSet_badApproxTail hf p).inter
          (((measurable_pi_apply n).comp hf) (measurableSet_singleton false)))
        hT_zero
    simp only [mem_preimage, C, mem_ofPred_eq, hm_zero, hm_all]
  have hmeagre_q : IsMeagre (treeCyl m q ∩ (if b = false then Cᶜ else C)) := by
    have hpre_eq : H ⁻¹' (treeCyl m q' ∩ (if b = false then Cᶜ else C)) =
        treeCyl m q ∩ (if b = false then Cᶜ else C) := by
      rw [preimage_inter, hH_cyl]
      cases b <;> simp [hH_C]
    rw [← hpre_eq]
    exact hmeagre_q'.preimage_of_isOpenMap H.continuous H.isOpenMap
  have hbad_sub : ∀ y ∈ treeCyl m q, badApprox A s f i m q y ⊆ badApproxBit A s f i k p n b y := by
    intro y hy x hx
    refine ⟨⟨hx.1, hx.2.1, hx.2.2.1, fun m' hm' hm'A ↦ ?_⟩, ?_⟩
    · rw [← hq_ext_p ⟨(PiNat.res (f i x) m').reverse, by simpa using hm'⟩]
      exact hx.2.2.2 m' (hm'.trans hkm.le) hm'A
    · have hfx_n := hx.2.2.2 n hnm hnA
      let t : List Bool := (PiNat.res (f i x) n).reverse
      have hns : ¬(s <+: t) := by
        intro hpref
        apply hx.2.2.1
        refine PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ ?_
        have hj_t : j < t.length := hj.trans_le (by simpa [t] using hs_le_n)
        have hget := hpref.getElem hj
        have hfxj : t[j]'hj_t = f i x j := by
          simp only [t, PiNat.reverse_res, List.getElem_ofFn]
        exact hfxj.symm.trans hget.symm
      have hqt : q ⟨t, by simpa [t] using hnm⟩ = b := by
        simp [q, t, hns]
      exact hfx_n.trans hqt
  have hdiff_sub : treeCyl m q \ goodExt A s f i k p ⊆
      treeCyl m q ∩ (if b = false then Cᶜ else C) := by
    intro y ⟨hy_cyl, hy_ngood⟩
    refine ⟨hy_cyl, ?_⟩
    cases b
    · simp only [↓reduceIte, mem_compl_iff]
      intro hyC
      apply hy_ngood
      refine ⟨m, q, hkm, hq_ext_p, hy_cyl, ?_⟩
      exact (measure_mono (hbad_sub y hy_cyl)).trans hyC.le
    · simp only [Bool.true_eq_false, ↓reduceIte]
      by_contra hy_nC
      apply hy_ngood
      refine ⟨m, q, hkm, hq_ext_p, hy_cyl, ?_⟩
      have hsplit : badApprox A s f i k p y =
          badApproxBit A s f i k p n false y ∪ badApproxBit A s f i k p n true y := by
        ext x
        simp only [badApproxBit, mem_union, mem_ofPred_eq]
        cases f i x n <;> simp
      have hdisj : Disjoint (badApproxBit A s f i k p n false y)
          (badApproxBit A s f i k p n true y) := by
        refine disjoint_left.mpr fun x hx0 hx1 ↦ ?_
        have h0 : f i x n = false := hx0.2
        have h1 : f i x n = true := hx1.2
        exact Bool.false_ne_true (h0.symm.trans h1)
      have hsum_meas : treeUniformMeasure A y (badApprox A s f i k p y) =
          treeUniformMeasure A y (badApproxBit A s f i k p n false y) +
            treeUniformMeasure A y (badApproxBit A s f i k p n true y) := by
        rw [hsplit]
        exact measure_union hdisj (measurableSet_badApproxBit hf p n true y)
      have hle_half0 : 2⁻¹ * treeUniformMeasure A y (badApprox A s f i k p y) ≤
          treeUniformMeasure A y (badApproxBit A s f i k p n false y) :=
        not_lt.mp hy_nC
      rw [hsum_meas] at hle_half0 ⊢
      have hle_half1 : treeUniformMeasure A y (badApproxBit A s f i k p n true y) ≤
          2⁻¹ * (treeUniformMeasure A y (badApproxBit A s f i k p n false y) +
            treeUniformMeasure A y (badApproxBit A s f i k p n true y)) :=
        ennreal_sub_half_le (measure_ne_top _ _) hle_half0
      exact (measure_mono (hbad_sub y hy_cyl)).trans hle_half1
  exact ⟨treeCyl m q, hcyl_q_sub, isOpen_treeCyl m q, nonempty_treeCyl m q,
    hmeagre_q.mono hdiff_sub⟩

private lemma comeager_good_approx_mem_residual {A : Set ℕ} (hA : A.Infinite)
    (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (hf : ∀ i, Measurable (f i)) (i : ℕ) (s : List Bool)
    (k : ℕ) (p : {t : List Bool // t.length ≤ k} → Bool) :
    ((treeCyl k p)ᶜ ∪ goodExt A s f i k p) ∈ residual (List Bool → Bool) := by
  classical
  have hmeagre_diff : IsMeagre (treeCyl k p \ goodExt A s f i k p) := by
    refine isMeagre_diff_of_locally_meagre (isOpen_treeCyl k p)
      (measurableSet_goodExt (hf i) k p).baireMeasurableSet fun V hV_open hV_ne hV_sub ↦ ?_
    obtain ⟨k', p', hk_lt, hp'_ext, hcyl'_sub⟩ :=
      exists_treeCyl_subset_of_open hV_open hV_ne hV_sub
    obtain ⟨n, hnA, hn_gt⟩ := hA.exists_gt (max k' s.length)
    have hk'_lt_n : k' < n := (le_max_left _ _).trans_lt hn_gt
    have hs_le_n : s.length ≤ n := (le_max_right _ _).trans hn_gt.le
    let C : Set (List Bool → Bool) :=
      {y : List Bool → Bool |
        treeUniformMeasure A y (badApproxBit A s f i k p n false y) <
          2⁻¹ * treeUniformMeasure A y (badApprox A s f i k p y)}
    have hC_meas : MeasurableSet C :=
      measurableSet_lt (measurable_badApproxBit (hf i) p n false)
        ((measurable_badApprox (hf i) p).const_mul 2⁻¹)
    by_cases hC_meagre : IsMeagre (treeCyl k' p' ∩ C)
    · let q' : {t : List Bool // t.length ≤ n} → Bool := fun t ↦
        if h : t.1.length ≤ k' then p' ⟨t.1, h⟩ else false
      have hq'_ext : ∀ t : {t : List Bool // t.length ≤ k'},
          q' ⟨t.1, t.2.trans hk'_lt_n.le⟩ = p' t := fun t ↦ by
        simp [q', t.2]
      have hcyl'_sub_q' : treeCyl n q' ⊆ treeCyl k' p' := fun y hy t ↦ by
        rw [← hq'_ext t]
        exact hy ⟨t.1, t.2.trans hk'_lt_n.le⟩
      exact comeager_good_flip_step (hf i) hk_lt hp'_ext hcyl'_sub hnA hk'_lt_n hs_le_n true
        le_rfl q' hq'_ext (hC_meagre.mono (inter_subset_inter_left C hcyl'_sub_q'))
    · obtain ⟨U, hU_open, hCU⟩ := hC_meas.baireMeasurableSet.residualEq_isOpen
      have hUC : IsMeagre (U \ C) := by
        filter_upwards [hCU] with x hx
        exact fun hxUC ↦ hxUC.2 (hx.mpr hxUC.1)
      have hCU_diff : IsMeagre (C \ U) := by
        filter_upwards [hCU] with x hx
        exact fun hxCU ↦ hxCU.2 (hx.mp hxCU.1)
      have hVU_ne : (treeCyl k' p' ∩ U).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : treeCyl k' p' ∩ C ⊆ C \ U := fun y ⟨hy1, hy2⟩ ↦
          ⟨hy2, fun hyU ↦ notMem_empty y (hemp ▸ ⟨hy1, hyU⟩)⟩
        exact hC_meagre (hCU_diff.mono hsub)
      obtain ⟨m₀, q₀, hk'_m₀, hq₀_ext, hcyl_q₀_sub⟩ :=
        exists_treeCyl_subset_of_open ((isOpen_treeCyl k' p').inter hU_open) hVU_ne
          inter_subset_left
      let m : ℕ := max m₀ n
      let q' : {t : List Bool // t.length ≤ m} → Bool := fun t ↦
        if h : t.1.length ≤ m₀ then q₀ ⟨t.1, h⟩ else false
      have hq'_ext_q₀ : ∀ t : {t : List Bool // t.length ≤ m₀},
          q' ⟨t.1, t.2.trans (le_max_left m₀ n)⟩ = q₀ t := fun t ↦ by
        simp [q', t.2]
      have hq'_ext_p' : ∀ t : {t : List Bool // t.length ≤ k'},
          q' ⟨t.1, t.2.trans (hk'_lt_n.le.trans (le_max_right m₀ n))⟩ = p' t := fun t ↦ by
        rw [hq'_ext_q₀ ⟨t.1, t.2.trans hk'_m₀.le⟩, hq₀_ext t]
      have hcyl_q'_sub_U : treeCyl m q' ⊆ U := fun y hy ↦ by
        have hy_q₀ : y ∈ treeCyl m₀ q₀ := fun t ↦ by
          rw [← hq'_ext_q₀ t]
          exact hy ⟨t.1, t.2.trans (le_max_left m₀ n)⟩
        exact (hcyl_q₀_sub hy_q₀).2
      have hsub_q' : treeCyl m q' ∩ Cᶜ ⊆ U \ C := fun y hy ↦ ⟨hcyl_q'_sub_U hy.1, hy.2⟩
      have hmeagre_q' : IsMeagre (treeCyl m q' ∩ Cᶜ) := hUC.mono hsub_q'
      exact comeager_good_flip_step (hf i) hk_lt hp'_ext hcyl'_sub hnA hk'_lt_n hs_le_n false
        (le_max_right m₀ n) q' hq'_ext_p' hmeagre_q'
  have heq : ((treeCyl k p)ᶜ ∪ goodExt A s f i k p) = (treeCyl k p \ goodExt A s f i k p)ᶜ := by
    ext y
    simp only [mem_union, mem_compl_iff, Set.mem_sdiff]
    tauto
  rw [heq]
  exact hmeagre_diff

private lemma comeager_good_single {A : Set ℕ} (hA : A.Infinite)
    (f : ℕ → (ℕ → Bool) → (ℕ → Bool)) (hf : ∀ i, Measurable (f i)) (i : ℕ) (s : List Bool) :
    {y : List Bool → Bool | treeUniformMeasure A y (badSet A s f i y) = 0} ∈
      residual (List Bool → Bool) := by
  classical
  have : ∀ k : ℕ, Finite ({t : List Bool // t.length ≤ k} → Bool) := fun k ↦ by
    have := finite_length_le k
    exact inferInstance
  have hres : (⋂ k : ℕ, ⋂ p : {t : List Bool // t.length ≤ k} → Bool,
      ((treeCyl k p)ᶜ ∪ goodExt A s f i k p)) ∈ residual (List Bool → Bool) :=
    countable_iInter_mem.mpr fun k ↦ countable_iInter_mem.mpr fun p ↦
      comeager_good_approx_mem_residual hA f hf i s k p
  refine mem_of_superset hres fun y hy ↦ ?_
  simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, goodExt] at hy
  let pk : ∀ k : ℕ, {t : List Bool // t.length ≤ k} → Bool := fun k t ↦ y t.1
  have hy_cyl : ∀ k : ℕ, y ∈ treeCyl k (pk k) := fun k _ ↦ rfl
  have hstep : ∀ k : ℕ, ∃ m : ℕ, k < m ∧
      treeUniformMeasure A y (badApprox A s f i m (pk m) y) ≤
        2⁻¹ * treeUniformMeasure A y (badApprox A s f i k (pk k) y) := fun k ↦ by
    rcases hy k (pk k) with hnot | ⟨m, q, hkm, _, hym, hmeas⟩
    · exact (hnot (hy_cyl k)).elim
    · have hq_eq : q = pk m := funext fun t ↦ (hym t).symm
      rw [hq_eq] at hmeas
      exact ⟨m, hkm, hmeas⟩
  choose next hnext_gt hnext_le using hstep
  let kseq : ℕ → ℕ := Nat.rec 0 fun _ cur ↦ next cur
  have hpow : ∀ r : ℕ,
      treeUniformMeasure A y (badApprox A s f i (kseq r) (pk (kseq r)) y) ≤
        (2⁻¹ : ℝ≥0∞) ^ r := fun r ↦ by
    induction r with
    | zero =>
      simp only [pow_zero]
      exact measure_mono (subset_univ _) |>.trans_eq measure_univ
    | succ r ih =>
      calc
        treeUniformMeasure A y (badApprox A s f i (kseq (r + 1)) (pk (kseq (r + 1))) y)
            ≤ 2⁻¹ * treeUniformMeasure A y (badApprox A s f i (kseq r) (pk (kseq r)) y) :=
          hnext_le (kseq r)
        _ ≤ 2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ r := mul_le_mul_right ih 2⁻¹
        _ = (2⁻¹ : ℝ≥0∞) ^ (r + 1) := by rw [pow_succ']
  have hbad_sub : ∀ r : ℕ, badSet A s f i y ⊆ badApprox A s f i (kseq r) (pk (kseq r)) y :=
    fun r x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1, fun n _ hnA ↦ hx.2.2.2 n hnA⟩
  have hle_pow : ∀ r : ℕ, treeUniformMeasure A y (badSet A s f i y) ≤ (2⁻¹ : ℝ≥0∞) ^ r :=
    fun r ↦ (measure_mono (hbad_sub r)).trans (hpow r)
  have htend : Filter.Tendsto (fun r : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ r) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall hle_pow))

/-- For any infinite `A ⊆ ℕ` and any countable family of Borel functions `(f i)_{i : ℕ}` on
Cantor space `ℕ → Bool`, for comeagerly many selectors `y : List Bool → Bool`,
`treeUniformMeasure A y`-almost every `x ∈ [T_{A, y}]` satisfies `f i x ∉ [T_{A, y}]` for
every `i` with `f i x ≠ x`. -/
theorem comeager_good {A : Set ℕ} (hA : A.Infinite) (f : ℕ → (ℕ → Bool) → (ℕ → Bool))
    (hf : ∀ i, Measurable (f i)) :
    {y : List Bool → Bool | ∀ᵐ x ∂(treeUniformMeasure A y),
      ∀ i : ℕ, f i x ≠ x → f i x ∉ treeBranches A y} ∈ residual (List Bool → Bool) := by
  have hres : (⋂ i : ℕ, ⋂ s : List Bool,
      {y : List Bool → Bool | treeUniformMeasure A y (badSet A s f i y) = 0}) ∈
      residual (List Bool → Bool) :=
    countable_iInter_mem.mpr fun i ↦ countable_iInter_mem.mpr fun s ↦
      comeager_good_single hA f hf i s
  refine mem_of_superset hres fun y hy ↦ ?_
  simp only [mem_iInter, mem_ofPred_eq] at hy
  have hae_branches : ∀ᵐ x ∂(treeUniformMeasure A y), x ∈ treeBranches A y := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_treeBranches A y)).mpr
      (treeUniformMeasure_treeBranches A y)
  have hae_not_bad : ∀ᵐ x ∂(treeUniformMeasure A y),
      ∀ (i : ℕ) (s : List Bool), x ∉ badSet A s f i y := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro s
    rw [ae_iff]
    simpa using hy i s
  filter_upwards [hae_branches, hae_not_bad] with x hx_br hx_nb i hne hfx_br
  have hdiff : ∃ m : ℕ, f i x m ≠ x m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨m, hm⟩ := hdiff
  let s : List Bool := (PiNat.res x (m + 1)).reverse
  have hxs : x ∈ PiNat.wordCylinder s := by
    change x ∈ PiNat.wordCylinder (PiNat.res x (m + 1)).reverse
    rw [PiNat.wordCylinder_reverse_res]
    exact PiNat.self_mem_cylinder x (m + 1)
  have hfxs : f i x ∉ PiNat.wordCylinder s := by
    intro hmem
    have hget := PiNat.mem_wordCylinder_iff.mp hmem m (by simp [s])
    have hs_m : s[m]'(by simp [s]) = x m := by
      simp only [s, PiNat.reverse_res, List.getElem_ofFn]
    exact hm (hget.trans hs_m)
  exact hx_nb i s ⟨hx_br, hxs, hfxs, fun n hnA ↦ hfx_br n hnA⟩

end ComeagerGood

/-! ### Main Theorems and Hausdorff Dimension 1 Corollaries -/

section MainTheorems

/-- If `q` is a locally countable Borel quasi-order on Cantor space `ℕ → Bool` and `g` is a
gauge function with `g ≺ id`, then there exists a closed `q`-antichain `B ⊆ ℕ → Bool` with
`0 < gaugeHausdorffMeasure g B`. -/
theorem exists_closed_antichain_of_higherOrder {q : Preorder (ℕ → Bool)}
    (hq : IsLocallyCountableBorelPreorder q) {g : ℝ → ℝ} (hg : IsGauge g)
    (hg_ord : HigherOrder g id) :
    ∃ B : Set (ℕ → Bool), IsClosed B ∧ IsQuasiOrderAntichain q B ∧
      0 < gaugeHausdorffMeasure g B := by
  obtain ⟨f, hf, hgen⟩ := exists_borel_generators_of_isLocallyCountableBorelPreorder hq
  obtain ⟨A, hA_inf, hA_sparse⟩ := exists_infinite_sparse_set hg hg_ord
  have hres := comeager_good hA_inf f hf
  obtain ⟨y, hy⟩ := (dense_of_mem_residual hres).nonempty
  let C : Set (ℕ → Bool) :=
    {x ∈ treeBranches A y | ∀ i : ℕ, f i x ≠ x → f i x ∉ treeBranches A y}
  have hC_meas : MeasurableSet C := by
    have heq : C = treeBranches A y ∩ ⋂ i : ℕ,
        ({x : ℕ → Bool | f i x = x} ∪ (f i ⁻¹' (treeBranches A y)ᶜ)) := by
      ext x
      simp only [C, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_preimage,
        mem_compl_iff]
      refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
      tauto
    rw [heq]
    refine (measurableSet_treeBranches A y).inter (MeasurableSet.iInter fun i ↦ ?_)
    exact ((hf i).measurableSet_eq_of_standardBorel measurable_id).union
      (hf i (measurableSet_treeBranches A y).compl)
  have hC_ae : ∀ᵐ x ∂(treeUniformMeasure A y), x ∈ C := by
    have hae_br : ∀ᵐ x ∂(treeUniformMeasure A y), x ∈ treeBranches A y := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (measurableSet_treeBranches A y)).mpr
        (treeUniformMeasure_treeBranches A y)
    filter_upwards [hae_br, hy] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hμC : treeUniformMeasure A y C = 1 :=
    (prob_compl_eq_zero_iff hC_meas).mp (ae_iff.mp hC_ae)
  have hμC_pos : (0 : ℝ≥0∞) < treeUniformMeasure A y C := by simp [hμC]
  obtain ⟨B, hBC, hB_closed, hμB_pos⟩ :=
    hC_meas.exists_lt_isClosed_of_ne_top (measure_ne_top _ C) hμC_pos
  refine ⟨B, hB_closed, fun x₁ hx₁ x₂ hx₂ hle ↦ ?_, ?_⟩
  · by_contra hne
    obtain ⟨i, hi⟩ := (hgen x₂ x₁).mp hle
    have hx₂_C : x₂ ∈ C := hBC hx₂
    have hx₁_br : x₁ ∈ treeBranches A y := (hBC hx₁).1
    exact hx₂_C.2 i (fun heq ↦ hne (hi.symm.trans heq)) (hi ▸ hx₁_br)
  · exact gaugeHausdorffMeasure_pos_of_sparse hg hA_sparse y hμB_pos

/-- Every countable Borel equivalence relation `E` on Cantor space `ℕ → Bool` is smooth on a
closed set `A` with `0 < gaugeHausdorffMeasure g A` for any gauge function `g ≺ id`. -/
theorem exists_closed_smooth_of_countableBorel {E : Setoid (ℕ → Bool)} (hE : E.IsCountableBorel)
    {g : ℝ → ℝ} (hg : IsGauge g) (hg_ord : HigherOrder g id) :
    ∃ A : Set (ℕ → Bool), IsClosed A ∧ (E.comap (Subtype.val : A → ℕ → Bool)).IsSmooth ∧
      0 < gaugeHausdorffMeasure g A := by
  obtain ⟨A, hA_closed, hA_anti, hA_pos⟩ :=
    exists_closed_antichain_of_higherOrder (IsLocallyCountableBorelPreorder.of_isCountableBorel hE)
      hg hg_ord
  exact ⟨A, hA_closed, hA_anti.isSmooth_subtype, hA_pos⟩

/-- Cantor space `ℕ → Bool` equipped with the dyadic ultrametric `instMetricSpaceCantor` has
Hausdorff dimension at most `1`. -/
theorem dimH_cantor_le_one : dimH (Set.univ : Set (ℕ → Bool)) ≤ 1 := by
  have hμ_le : μH[(1 : ℝ≥0)] (Set.univ : Set (ℕ → Bool)) ≤ 1 := by
    rw [Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ ?_
    have htend : Filter.Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hr)).exists
    let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
    let t : ℕ → Set (ℕ → Bool) := fun k ↦
      if hk : k < 2 ^ n then PiNat.wordCylinder (List.ofFn (e.symm ⟨k, hk⟩)) else ∅
    have hcov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ k, t k := fun x _ ↦ by
      let w : Fin n → Bool := fun i ↦ x i.1
      let k : Fin (2 ^ n) := e w
      refine mem_iUnion.mpr ⟨k.1, ?_⟩
      change x ∈ if hk : k.1 < 2 ^ n then
        PiNat.wordCylinder (List.ofFn (e.symm ⟨k.1, hk⟩)) else ∅
      split_ifs with hk
      · have hk_eq : e.symm ⟨k.1, hk⟩ = w := by
          have hk_eta : (⟨k.1, hk⟩ : Fin (2 ^ n)) = k := Fin.eta k hk
          rw [hk_eta]
          exact e.symm_apply_apply w
        rw [hk_eq]
        refine PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ ?_
        rw [List.getElem_ofFn]
      · exact False.elim (hk k.2)
    have hdiam : ∀ k : ℕ, Metric.ediam (t k) ≤ r := fun k ↦ by
      by_cases hk : k < 2 ^ n
      · simp only [t, hk, ↓reduceDIte, cantor_ediam_wordCylinder, List.length_ofFn]
        exact hn.le
      · simp [t, hk]
    refine iInf_le_of_le t <| iInf_le_of_le hcov <| iInf_le_of_le hdiam ?_
    have hzero : ∀ k : ℕ, k ∉ Finset.range (2 ^ n) →
        (⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ ((1 : ℝ≥0) : ℝ)) = 0 := fun k hk ↦ by
      have hk_ge : ¬ k < 2 ^ n := by simpa [Finset.mem_range] using hk
      simp [t, hk_ge]
    rw [tsum_eq_sum hzero]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        (⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ ((1 : ℝ≥0) : ℝ)) ≤ (2⁻¹ : ℝ≥0∞) ^ n :=
      fun k hk ↦ by
        have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
        refine iSup_le fun _ ↦ ?_
        simp only [t, hk_lt, ↓reduceDIte, cantor_ediam_wordCylinder, List.length_ofFn,
          NNReal.coe_one, ENNReal.rpow_one, le_rfl]
    calc
      ∑ k ∈ Finset.range (2 ^ n),
          ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ ((1 : ℝ≥0) : ℝ)
          ≤ ∑ _k ∈ Finset.range (2 ^ n), (2⁻¹ : ℝ≥0∞) ^ n := Finset.sum_le_sum hterm
      _ = (2 ^ n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          rw [← mul_pow, show (2 : ℝ≥0∞) * 2⁻¹ = 1 from
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hne_top : μH[(1 : ℝ≥0)] (Set.univ : Set (ℕ → Bool)) ≠ ⊤ :=
    (hμ_le.trans_lt ENNReal.one_lt_top).ne
  simpa using dimH_le_of_hausdorffMeasure_ne_top hne_top

private lemma dimH_eq_one_of_gaugeHausdorffMeasure_logGauge_pos {B : Set (ℕ → Bool)}
    (hB : 0 < gaugeHausdorffMeasure logGauge B) : dimH B = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ B)).trans dimH_cantor_le_one) ?_
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  lift r to ℝ≥0 using (lt_trans hr ENNReal.one_lt_top).ne
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast ENNReal.coe_lt_one_iff.mp hr
  let s : ℝ≥0 := (r + 1) / 2
  have hs_coe : (s : ℝ) = ((r : ℝ) + 1) / 2 := by simp [s]
  have hs0 : (0 : ℝ) < s := by
    rw [hs_coe]
    linarith [r.coe_nonneg]
  have hs1 : (s : ℝ) < 1 := by
    rw [hs_coe]
    linarith
  have hrs : r ≤ s := by
    rw [← NNReal.coe_le_coe, hs_coe]
    linarith
  have hpos_s : 0 < gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ (s : ℝ)) B :=
    gaugeHausdorffMeasure_pos_of_higherOrder (isGauge_rpow hs0)
      (higherOrder_rpow_logGauge hs1) hB
  rw [gaugeHausdorffMeasure_rpow hs0] at hpos_s
  have hdim_s : (s : ℝ≥0∞) ≤ dimH B := le_dimH_of_hausdorffMeasure_ne_zero hpos_s.ne'
  exact (ENNReal.coe_le_coe.mpr hrs).trans hdim_s

/-- Every countable Borel equivalence relation `E` on Cantor space `ℕ → Bool` is smooth on a
closed set `A` of Hausdorff dimension `1`. -/
theorem exists_closed_smooth_dimH_eq_one {E : Setoid (ℕ → Bool)} (hE : E.IsCountableBorel) :
    ∃ A : Set (ℕ → Bool), IsClosed A ∧ (E.comap (Subtype.val : A → ℕ → Bool)).IsSmooth ∧
      dimH A = 1 := by
  obtain ⟨A, hA_closed, hA_smooth, hA_pos⟩ :=
    exists_closed_smooth_of_countableBorel hE isGauge_logGauge higherOrder_logGauge_id
  exact ⟨A, hA_closed, hA_smooth, dimH_eq_one_of_gaugeHausdorffMeasure_logGauge_pos hA_pos⟩

/-- Every locally countable Borel quasi-order `q` on Cantor space `ℕ → Bool` admits a closed
`q`-antichain `B` of Hausdorff dimension `1`. -/
theorem exists_closed_antichain_dimH_eq_one {q : Preorder (ℕ → Bool)}
    (hq : IsLocallyCountableBorelPreorder q) :
    ∃ B : Set (ℕ → Bool), IsClosed B ∧ IsQuasiOrderAntichain q B ∧ dimH B = 1 := by
  obtain ⟨B, hB_closed, hB_anti, hB_pos⟩ :=
    exists_closed_antichain_of_higherOrder hq isGauge_logGauge higherOrder_logGauge_id
  exact ⟨B, hB_closed, hB_anti, dimH_eq_one_of_gaugeHausdorffMeasure_logGauge_pos hB_pos⟩

end MainTheorems

end

end Papers.arxiv_2410_22034
