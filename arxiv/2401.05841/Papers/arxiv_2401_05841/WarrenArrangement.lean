module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2401_05841.WeakBezout
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.ConnectedComponents

/-!
# Warren's General-Position Hypersurface Arrangement Bound (`arXiv:2401.05841`)

This module proves Warren's general-position connected-component bound for real algebraic
hypersurface arrangements (`warren_general_position_bound`), combining the finite connected-graph
inequality `|V| ≤ 1 + |E|` with the Euclidean inverse function theorem and semialgebraic finiteness.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators ContDiff Topology
open Set Filter MeasureTheory

/-! ### Part 1: Finite Connected-Graph Inequality `|V| ≤ 1 + |E|` -/

/-- If a finite set of vertices `Fin m` (`m ≥ 1`) with `e` edges `u, v : Fin e → Fin m` has no
nontrivial cut (every nonempty proper subset `S` has an edge crossing between `S` and `Sᶜ`), then
`m ≤ 1 + e`. -/
private theorem card_vertices_le_one_add_edges {m e : ℕ} (hm : 1 ≤ m)
    (u v : Fin e → Fin m)
    (hconn : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ →
      ∃ q : Fin e, (u q ∈ S ∧ v q ∉ S) ∨ (u q ∉ S ∧ v q ∈ S)) :
    m ≤ 1 + e := by
  -- Reachability equivalence relation on `Fin m` using the first `t` edges (`t ≤ e`).
  let adj (t : ℕ) (x y : Fin m) : Prop :=
    ∃ q : Fin e, q.val < t ∧ ((u q = x ∧ v q = y) ∨ (u q = y ∧ v q = x))
  let reach (t : ℕ) : Fin m → Fin m → Prop := Relation.ReflTransGen (adj t)
  have hreach_symm : ∀ t x y, reach t x y → reach t y x := by
    intro t x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨q, hqt, hdir⟩ := hstep
      exact Relation.ReflTransGen.head ⟨q, hqt, hdir.symm⟩ ih
  -- Count equivalence classes of `reach t` as the cardinality of the set of reach-components.
  classical
  let comp (t : ℕ) (x : Fin m) : Finset (Fin m) := Finset.univ.filter (reach t x)
  let comps (t : ℕ) : Finset (Finset (Fin m)) := Finset.univ.image (comp t)
  have hmem_comp : ∀ t x, x ∈ comp t x := fun t x ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩
  have hcomp_eq : ∀ t x y, reach t x y → comp t x = comp t y := by
    intro t x y hxy
    ext z
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxz ↦ (hreach_symm t x y hxy).trans hxz, fun hyz ↦ hxy.trans hyz⟩
  have hcomp_zero : (comps 0).card = m := by
    have hinj : Function.Injective (comp 0) := by
      intro x y hxy
      have hy : y ∈ comp 0 x := hxy ▸ hmem_comp 0 y
      have h0 : reach 0 x y := (Finset.mem_filter.mp hy).2
      cases h0 with
      | refl => rfl
      | tail _ hstep => obtain ⟨q, hq, _⟩ := hstep; omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcomp_step : ∀ t < e, (comps t).card ≤ (comps (t + 1)).card + 1 := by
    intro t ht
    let qt : Fin e := ⟨t, ht⟩
    -- Every `comp t x` maps into `comp (t+1) x`; at most `comp t (u qt)` and `comp t (v qt)` merge!
    let f : Finset (Fin m) → Finset (Fin m) := fun C ↦
      if h : C.Nonempty then comp (t + 1) h.choose else ∅
    have hf_mem : ∀ x, f (comp t x) = comp (t + 1) x := by
      intro x
      have hne : (comp t x).Nonempty := ⟨x, hmem_comp t x⟩
      simp only [f, hne, ↓reduceDIte]
      have hx : reach t x hne.choose := (Finset.mem_filter.mp hne.choose_spec).2
      have hmono : ∀ y, reach t x y → reach (t + 1) x y := by
        intro y hy
        induction hy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          obtain ⟨q, hq, hd⟩ := hstep
          exact ih.tail ⟨q, by omega, hd⟩
      have hx' : reach (t + 1) x hne.choose := hmono _ hx
      exact (hcomp_eq (t + 1) x _ hx').symm
    have hreach_succ : ∀ x y, reach (t + 1) x y →
        reach t x y ∨
        (reach t x (u qt) ∧ reach t (v qt) y) ∨
        (reach t x (v qt) ∧ reach t (u qt) y) := by
      intro x y h
      induction h with
      | refl => exact Or.inl Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        obtain ⟨q, hq, hdir⟩ := hbc
        by_cases hqt : q.val < t
        · have hstep : reach t b c := Relation.ReflTransGen.single ⟨q, hqt, hdir⟩
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (h1.trans hstep)
          · exact Or.inr (Or.inl ⟨h1, h2.trans hstep⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.trans hstep⟩)
        · have hqeq : q = qt := Fin.ext (by dsimp [qt]; omega)
          subst hqeq
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inl h1
          · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
    -- `f` is injective on `(comps t).erase (comp t (v qt))`!
    have hinj_erase : Set.InjOn f ((comps t).erase (comp t (v qt))) := by
      intro C₁ hC₁ C₂ hC₂ hfeq
      obtain ⟨hneq1, hmem1⟩ := Finset.mem_erase.mp hC₁
      obtain ⟨hneq2, hmem2⟩ := Finset.mem_erase.mp hC₂
      obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp hmem1
      obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp hmem2
      rw [hf_mem, hf_mem] at hfeq
      have h12 : reach (t + 1) x₁ x₂ := by
        have : x₂ ∈ comp (t + 1) x₁ := hfeq ▸ hmem_comp (t + 1) x₂
        exact (Finset.mem_filter.mp this).2
      rcases hreach_succ x₁ x₂ h12 with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hcomp_eq t x₁ x₂ h1
      · exfalso; exact hneq2 (hcomp_eq t (v qt) x₂ h2).symm
      · exfalso; exact hneq1 (hcomp_eq t x₁ (v qt) h1)
    have hsub : ((comps t).erase (comp t (v qt))).image f ⊆ comps (t + 1) := by
      intro D hD
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hC)
      rw [hf_mem]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hcard1 : ((comps t).erase (comp t (v qt))).card ≤ (comps (t + 1)).card := by
      rw [← Finset.card_image_of_injOn hinj_erase]
      exact Finset.card_le_card hsub
    have hmemv : comp t (v qt) ∈ comps t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hcard_er := Finset.card_erase_of_mem hmemv
    omega
  have hcomp_ind : ∀ t ≤ e, m ≤ (comps t).card + t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := hcomp_step t (by omega)
      omega
  -- At `t = e`, `reach e` has a single component (`(comps e).card = 1`) by `hconn`!
  have hcomp_end : (comps e).card = 1 := by
    let x0 : Fin m := ⟨0, by omega⟩
    have hall : comp e x0 = Finset.univ := by
      by_contra hne
      obtain ⟨q, hq⟩ := hconn (comp e x0) ⟨x0, hmem_comp e x0⟩ hne
      rcases hq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hru : reach e x0 (u q) := (Finset.mem_filter.mp hu).2
        have hrv : reach e x0 (v q) := hru.tail ⟨q, q.isLt, Or.inl ⟨rfl, rfl⟩⟩
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv⟩)
      · have hrv : reach e x0 (v q) := (Finset.mem_filter.mp hv).2
        have hru : reach e x0 (u q) := hrv.tail ⟨q, q.isLt, Or.inr ⟨rfl, rfl⟩⟩
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩)
    have heq : comps e = {Finset.univ} := by
      ext C
      simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        have hrx : reach e x0 x := by
          have : x ∈ comp e x0 := by rw [hall]; exact Finset.mem_univ x
          exact (Finset.mem_filter.mp this).2
        rw [← hcomp_eq e x0 x hrx, hall]
      · rintro rfl
        exact ⟨x0, hall⟩
    rw [heq, Finset.card_singleton]
  have hfinal := hcomp_ind e le_rfl
  omega

/-! ### Part 2: Warren's General-Position Arrangement Bound -/

/-- A finite family `P : Fin M → MvPolynomial (Fin s) ℝ` is in **general position** if for every
subset `I : Finset (Fin M)`, `0` is a regular value of `x ↦ (eval x (P a))_{a ∈ I}`. -/
def IsGeneralPosition {s M : ℕ} (P : Fin M → MvPolynomial (Fin s) ℝ) : Prop :=
  ∀ (I : Finset (Fin M)) (x : Fin s → ℝ),
    (∀ a ∈ I, MvPolynomial.eval x (P a) = 0) →
      Function.Surjective (fderiv ℝ (fun y (a : I) ↦ MvPolynomial.eval y (P a)) x)

/-- Characterization of `IsGeneralPosition`. -/
theorem isGeneralPosition_iff {s M : ℕ} {P : Fin M → MvPolynomial (Fin s) ℝ} :
    IsGeneralPosition P ↔
      ∀ (I : Finset (Fin M)) (x : Fin s → ℝ),
        (∀ a ∈ I, MvPolynomial.eval x (P a) = 0) →
          Function.Surjective (fderiv ℝ (fun y (a : I) ↦ MvPolynomial.eval y (P a)) x) :=
  Iff.rfl

/-- Common zero set `Z(J) = {x | ∀ a ∈ J, eval x (P a) = 0}`. -/
def commonZeroSet {s M : ℕ} (P : Fin M → MvPolynomial (Fin s) ℝ)
    (J : Finset (Fin M)) : Set (Fin s → ℝ) :=
  {x | ∀ a ∈ J, MvPolynomial.eval x (P a) = 0}

/-- Membership characterization for `commonZeroSet`. -/
theorem mem_commonZeroSet_iff {s M : ℕ} {P : Fin M → MvPolynomial (Fin s) ℝ}
    {J : Finset (Fin M)} {x : Fin s → ℝ} :
    x ∈ commonZeroSet P J ↔ ∀ a ∈ J, MvPolynomial.eval x (P a) = 0 :=
  Iff.rfl

/-- Complement `U(J, A) = Z(J) \ ⋃ a ∈ A, {P a = 0}`. -/
def strataOpenSet {s M : ℕ} (P : Fin M → MvPolynomial (Fin s) ℝ)
    (J A : Finset (Fin M)) : Set (Fin s → ℝ) :=
  commonZeroSet P J \ ⋃ a ∈ A, {x | MvPolynomial.eval x (P a) = 0}

/-- Membership characterization for `strataOpenSet`. -/
theorem mem_strataOpenSet_iff {s M : ℕ} {P : Fin M → MvPolynomial (Fin s) ℝ}
    {J A : Finset (Fin M)} {x : Fin s → ℝ} :
    x ∈ strataOpenSet P J A ↔
      (∀ a ∈ J, MvPolynomial.eval x (P a) = 0) ∧
        ∀ a ∈ A, MvPolynomial.eval x (P a) ≠ 0 := by
  simp [strataOpenSet, commonZeroSet]

theorem isSemialgebraic_commonZeroSet {s M : ℕ} (P : Fin M → MvPolynomial (Fin s) ℝ)
    (J : Finset (Fin M)) : TauCeti.IsSemialgebraic (commonZeroSet P J) := by
  have heq : commonZeroSet P J = ⋂ a : J, {x | MvPolynomial.eval x (P a) = 0} := by
    ext x; simp [commonZeroSet]
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun a ↦ by
    simpa using TauCeti.isSemialgebraic_eval_eq (P a) 0

theorem isSemialgebraic_strataOpenSet {s M : ℕ} (P : Fin M → MvPolynomial (Fin s) ℝ)
    (J A : Finset (Fin M)) : TauCeti.IsSemialgebraic (strataOpenSet P J A) := by
  refine (isSemialgebraic_commonZeroSet P J).sdiff ?_
  have heq : (⋃ a ∈ A, {x : Fin s → ℝ | MvPolynomial.eval x (P a) = 0}) =
      ⋃ a : A, {x | MvPolynomial.eval x (P a) = 0} := by
    ext x; simp
  rw [heq]
  exact TauCeti.IsSemialgebraic.iUnion fun a ↦ by
    simpa using TauCeti.isSemialgebraic_eval_eq (P a) 0

/-- Every connected component of a set with finitely many connected components is open in it. -/
theorem isOpen_connectedComponentIn_of_finite {α : Type*} [TopologicalSpace α]
    {S : Set α} (hfin : (connectedComponentIn S '' S).Finite) {x : α} (_hx : x ∈ S) :
    ∃ U : Set α, IsOpen U ∧ connectedComponentIn S x = S ∩ U := by
  let rest : Set α := S \ connectedComponentIn S x
  have hcomp_closed : ∀ y ∈ S, ∃ C, IsClosed C ∧ connectedComponentIn S y = S ∩ C := by
    intro y hy
    refine ⟨closure (connectedComponentIn S y), isClosed_closure, ?_⟩
    ext z
    constructor
    · intro hz; exact ⟨connectedComponentIn_subset S y hz, subset_closure hz⟩
    · rintro ⟨hzS, hzcl⟩
      have hcl : IsClosed (connectedComponent (⟨y, hy⟩ : S)) := isClosed_connectedComponent
      have hval : (⟨z, hzS⟩ : S) ∈
          closure ((Subtype.val : S → α) ⁻¹' connectedComponentIn S y) := by
        rw [mem_closure_iff]
        intro U hUo hzU
        rw [isOpen_induced_iff] at hUo
        obtain ⟨V, hVo, rfl⟩ := hUo
        obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.mp hzcl V hVo hzU
        exact ⟨⟨w, connectedComponentIn_subset S y hwC⟩, hwV, hwC⟩
      have hcl' : IsClosed ((Subtype.val : S → α) ⁻¹' connectedComponentIn S y) := by
        convert hcl using 1
        ext ⟨w, hw⟩; simp [connectedComponentIn, hy]
      rw [hcl'.closure_eq] at hval
      exact hval
  let otherComps := (connectedComponentIn S '' S) \ {connectedComponentIn S x}
  have hfin_other : otherComps.Finite := hfin.sdiff
  let K : Set α := ⋃ C ∈ otherComps, closure C
  have hK_closed : IsClosed K := hfin_other.isClosed_biUnion fun _ _ ↦ isClosed_closure
  refine ⟨Kᶜ, hK_closed.isOpen_compl, ?_⟩
  ext z
  constructor
  · intro hz
    refine ⟨connectedComponentIn_subset S x hz, fun hzK ↦ ?_⟩
    simp only [K, mem_iUnion] at hzK
    obtain ⟨C, hC, hzcl⟩ := hzK
    obtain ⟨⟨y, hyS, rfl⟩, hne⟩ := hC
    obtain ⟨F, hFc, hFeq⟩ := hcomp_closed y hyS
    have hsub : closure (connectedComponentIn S y) ⊆ F :=
      closure_minimal (hFeq ▸ Set.inter_subset_right) hFc
    have hzy : z ∈ connectedComponentIn S y :=
      hFeq ▸ ⟨connectedComponentIn_subset S x hz, hsub hzcl⟩
    exact hne ((connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hz).symm)
  · rintro ⟨hzS, hznc⟩
    by_contra hzx
    apply hznc
    simp only [K, mem_iUnion]
    refine ⟨connectedComponentIn S z, ⟨⟨z, hzS, rfl⟩, fun heq ↦ hzx ?_⟩,
      subset_closure (mem_connectedComponentIn hzS)⟩
    exact heq ▸ mem_connectedComponentIn hzS

/-- Single-hypersurface splitting lemma (Warren 1968): for a general-position polynomial family
`P`, a connected component `W` of `U(J, A')` cut by `H = {P a₀ = 0}` (`a₀ ∉ J ∪ A'`) satisfies
`b₀(W \ H) ≤ 1 + b₀(W ∩ H)`. -/
private theorem card_components_sdiff_hyper_le {s M : ℕ}
    {P : Fin M → MvPolynomial (Fin s) ℝ} (hGP : IsGeneralPosition P)
    {J : Finset (Fin M)} {a₀ : Fin M} (ha₀J : a₀ ∉ J)
    {W : Set (Fin s → ℝ)} (hW_conn : IsPreconnected W) (hW_sa : TauCeti.IsSemialgebraic W)
    (hW_open : ∃ U₀ : Set (Fin s → ℝ), IsOpen U₀ ∧ W = commonZeroSet P J ∩ U₀) :
    let H : Set (Fin s → ℝ) := {x | MvPolynomial.eval x (P a₀) = 0}
    (connectedComponentIn (W \ H) '' (W \ H)).ncard ≤
      1 + (connectedComponentIn (W ∩ H) '' (W ∩ H)).ncard := by
  intro H
  have hH_sa : TauCeti.IsSemialgebraic H := by
    simpa [H] using TauCeti.isSemialgebraic_eval_eq (P a₀) 0
  have hfin_V : (connectedComponentIn (W \ H) '' (W \ H)).Finite :=
    (hW_sa.sdiff hH_sa).finite_image_connectedComponentIn
  have hfin_F : (connectedComponentIn (W ∩ H) '' (W ∩ H)).Finite :=
    (hW_sa.inter hH_sa).finite_image_connectedComponentIn
  set m := (connectedComponentIn (W \ H) '' (W \ H)).ncard
  set e := (connectedComponentIn (W ∩ H) '' (W ∩ H)).ncard
  by_cases hm1 : m ≤ 1
  · omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨U₀, hU₀_open, hW_eq⟩ := hW_open
  -- Enumerate components `V : Fin m → Set (Fin s → ℝ)` of `W \ H` and `F : Fin e → Set` of `W ∩ H`.
  have hcardV : hfin_V.toFinset.card = m := (Set.ncard_eq_toFinset_card _ hfin_V).symm
  let eV : Fin m ≃ hfin_V.toFinset := (Fintype.equivFinOfCardEq (by simp [hcardV])).symm
  let V : Fin m → Set (Fin s → ℝ) := fun i ↦ (eV i).1
  have hV_mem : ∀ i, V i ∈ connectedComponentIn (W \ H) '' (W \ H) :=
    fun i ↦ hfin_V.mem_toFinset.mp (eV i).2
  have hV_inj : Function.Injective V := fun i₁ i₂ h ↦ eV.injective (Subtype.ext h)
  have hV_sub : ∀ i, V i ⊆ W \ H := fun i ↦ by
    obtain ⟨x, -, hx⟩ := hV_mem i; exact hx ▸ connectedComponentIn_subset _ x
  have hV_ne : ∀ i, (V i).Nonempty := fun i ↦ by
    obtain ⟨x, hx, h1⟩ := hV_mem i; exact ⟨x, h1 ▸ mem_connectedComponentIn hx⟩
  have hV_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (V i₁) (V i₂) := by
    intro i₁ i₂ hne
    obtain ⟨x₁, -, h1⟩ := hV_mem i₁
    obtain ⟨x₂, -, h2⟩ := hV_mem i₂
    rw [Set.disjoint_left]; intro y hy₁ hy₂
    rw [← h1] at hy₁; rw [← h2] at hy₂
    exact hne (hV_inj (h1.symm.trans ((connectedComponentIn_eq hy₁).trans
      ((connectedComponentIn_eq hy₂).symm.trans h2))))
  have hV_union : W \ H = ⋃ i : Fin m, V i := by
    ext x
    constructor
    · intro hx
      have hmem : connectedComponentIn (W \ H) x ∈ hfin_V.toFinset :=
        hfin_V.mem_toFinset.mpr ⟨x, hx, rfl⟩
      let i : Fin m := eV.symm ⟨connectedComponentIn (W \ H) x, hmem⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have hi : V i = connectedComponentIn (W \ H) x := by simp [V, i]
      rw [hi]; exact mem_connectedComponentIn hx
    · intro hx; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; exact hV_sub i hi
  have hV_open_in_W : ∀ i, ∃ O : Set (Fin s → ℝ), IsOpen O ∧ V i = W ∩ O := by
    intro i
    obtain ⟨x, hx, h1⟩ := hV_mem i
    obtain ⟨O, hO_open, hO_eq⟩ := isOpen_connectedComponentIn_of_finite hfin_V hx
    have hHc : IsOpen Hᶜ :=
      (isClosed_singleton.preimage (contDiff_mvPolynomial_eval (P a₀)).continuous).isOpen_compl
    refine ⟨O ∩ Hᶜ, hO_open.inter hHc, ?_⟩
    rw [← h1, hO_eq]
    ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]; tauto
  have hcardF : hfin_F.toFinset.card = e := (Set.ncard_eq_toFinset_card _ hfin_F).symm
  let eF : Fin e ≃ hfin_F.toFinset := (Fintype.equivFinOfCardEq (by simp [hcardF])).symm
  let F : Fin e → Set (Fin s → ℝ) := fun q ↦ (eF q).1
  have hF_mem : ∀ q, F q ∈ connectedComponentIn (W ∩ H) '' (W ∩ H) :=
    fun q ↦ hfin_F.mem_toFinset.mp (eF q).2
  have hF_sub : ∀ q, F q ⊆ W ∩ H := fun q ↦ by
    obtain ⟨x, -, hx⟩ := hF_mem q; exact hx ▸ connectedComponentIn_subset _ x
  have hF_ne : ∀ q, (F q).Nonempty := fun q ↦ by
    obtain ⟨x, hx, h1⟩ := hF_mem q; exact ⟨x, h1 ▸ mem_connectedComponentIn hx⟩
  have hF_conn : ∀ q, IsPreconnected (F q) := fun q ↦ by
    obtain ⟨x, -, h1⟩ := hF_mem q; exact h1 ▸ isPreconnected_connectedComponentIn
  have hF_union : W ∩ H = ⋃ q : Fin e, F q := by
    ext x
    constructor
    · intro hx
      have hmem : connectedComponentIn (W ∩ H) x ∈ hfin_F.toFinset :=
        hfin_F.mem_toFinset.mpr ⟨x, hx, rfl⟩
      let q : Fin e := eF.symm ⟨connectedComponentIn (W ∩ H) x, hmem⟩
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      have hq : F q = connectedComponentIn (W ∩ H) x := by simp [F, q]
      rw [hq]; exact mem_connectedComponentIn hx
    · intro hx; obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx; exact hF_sub q hq
  -- Local IFT product chart at every `x ∈ W ∩ H`!
  have hchart : ∀ x ∈ W ∩ H, ∃ B : Set (Fin s → ℝ), IsOpen B ∧ x ∈ B ∧ B ⊆ U₀ ∧
      IsPreconnected (B ∩ (W ∩ H)) ∧
      (B ∩ {y ∈ commonZeroSet P J | 0 < MvPolynomial.eval y (P a₀)}).Nonempty ∧
      IsPreconnected (B ∩ {y ∈ commonZeroSet P J | 0 < MvPolynomial.eval y (P a₀)}) ∧
      (B ∩ {y ∈ commonZeroSet P J | MvPolynomial.eval y (P a₀) < 0}).Nonempty ∧
      IsPreconnected (B ∩ {y ∈ commonZeroSet P J | MvPolynomial.eval y (P a₀) < 0}) ∧
      ∀ y ∈ B ∩ (W ∩ H), ∀ B' : Set (Fin s → ℝ), IsOpen B' → y ∈ B' →
        (B' ∩ (B ∩ {z ∈ commonZeroSet P J | 0 < MvPolynomial.eval z (P a₀)})).Nonempty ∧
        (B' ∩ (B ∩ {z ∈ commonZeroSet P J | MvPolynomial.eval z (P a₀) < 0})).Nonempty := by
    intro x ⟨hxW, hxH⟩
    have hxZ : x ∈ commonZeroSet P J := (hW_eq ▸ hxW).1
    have hxU₀ : x ∈ U₀ := (hW_eq ▸ hxW).2
    -- `G : (Fin s → ℝ) → (J → ℝ) × ℝ` has surjective derivative at `x` by `hGP (insert a₀ J)`!
    let G : (Fin s → ℝ) → (J → ℝ) × ℝ :=
      fun y ↦ (fun a : J ↦ MvPolynomial.eval y (P a), MvPolynomial.eval y (P a₀))
    have hG_smooth : ContDiff ℝ ∞ G :=
      (contDiff_pi.mpr fun a : J ↦ contDiff_mvPolynomial_eval (P a.1)).prodMk
        (contDiff_mvPolynomial_eval (P a₀))
    let L : (Fin s → ℝ) →L[ℝ] ((J → ℝ) × ℝ) := fderiv ℝ G x
    have hL_surj : Function.Surjective L := by
      have hGP' := hGP (insert a₀ J) x (fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | haJ
        · exact hxH
        · exact hxZ a haJ)
      let eI : (↥(insert a₀ J) → ℝ) ≃L[ℝ] ((J → ℝ) × ℝ) :=
        { toFun := fun v ↦ (fun a : J ↦ v ⟨a.1, Finset.mem_insert_of_mem a.2⟩,
            v ⟨a₀, Finset.mem_insert_self a₀ J⟩)
          invFun := fun p a ↦
            if h : a.1 = a₀ then p.2
            else p.1 ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left h⟩
          left_inv := fun v ↦ by
            funext ⟨a, ha⟩
            by_cases h : a = a₀
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨u, t⟩ ↦ by
            refine Prod.ext (funext fun ⟨a, ha⟩ ↦ ?_) (by simp)
            have hne : a ≠ a₀ := fun h ↦ ha₀J (h ▸ ha)
            simp [hne]
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp
          continuous_toFun := (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_apply _)
          continuous_invFun := continuous_pi fun ⟨a, ha⟩ ↦ by
            by_cases h : a = a₀
            · simpa [h] using continuous_snd
            · simp only [h, ↓reduceDIte]
              exact (continuous_apply _).comp continuous_fst }
      have hG_eq : G = fun y ↦ eI (fun a : ↥(insert a₀ J) ↦ MvPolynomial.eval y (P a)) := by
        funext y; rfl
      have hder : fderiv ℝ G x = (eI : (↥(insert a₀ J) → ℝ) →L[ℝ] ((J → ℝ) × ℝ)).comp
          (fderiv ℝ (fun y (a : ↥(insert a₀ J)) ↦ MvPolynomial.eval y (P a)) x) := by
        rw [hG_eq]
        exact (eI.hasFDerivAt.comp x
          ((contDiff_pi.mpr fun a : ↥(insert a₀ J) ↦
            contDiff_mvPolynomial_eval (P a.1)).differentiable (by simp) x).hasFDerivAt).fderiv
      change Function.Surjective (fderiv ℝ G x)
      rw [hder]
      exact eI.surjective.comp hGP'
    let K : Submodule ℝ (Fin s → ℝ) := LinearMap.ker L.toLinearMap
    obtain ⟨S_compl, hcompl⟩ := Submodule.exists_isCompl K
    let πK_lin : (Fin s → ℝ) →ₗ[ℝ] K := Submodule.projectionOnto K S_compl hcompl
    let πK : (Fin s → ℝ) →L[ℝ] K := πK_lin.toContinuousLinearMap
    let Φ : (Fin s → ℝ) → ((J → ℝ) × ℝ) × K := fun y ↦ (G y, πK (y - x))
    have hΦ_smooth : ContDiff ℝ ∞ Φ :=
      hG_smooth.prodMk (πK.contDiff.comp (contDiff_id.sub contDiff_const))
    let dΦ : (Fin s → ℝ) →L[ℝ] (((J → ℝ) × ℝ) × K) := L.prod πK
    have hΦ_der : HasFDerivAt Φ dΦ x :=
      ((hG_smooth.differentiable (by simp) x).hasFDerivAt).prodMk
        (πK.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
    have hdΦ_bij : Function.Bijective dΦ := by
      constructor
      · intro v₁ v₂ hv
        have hL0 : L (v₁ - v₂) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst hv
        have hπ0 : πK (v₁ - v₂) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd hv
        have hmemK : v₁ - v₂ ∈ K := hL0
        have heqK : (πK (v₁ - v₂) : Fin s → ℝ) = v₁ - v₂ :=
          congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨v₁ - v₂, hmemK⟩)
        rw [hπ0] at heqK
        exact sub_eq_zero.mp heqK.symm
      · rintro ⟨w, u⟩
        obtain ⟨v₀, hv₀⟩ := hL_surj w
        let v : Fin s → ℝ := v₀ + ((u : Fin s → ℝ) - (πK v₀ : Fin s → ℝ))
        have hdiffK : (u : Fin s → ℝ) - (πK v₀ : Fin s → ℝ) ∈ K := K.sub_mem u.2 (πK v₀).2
        refine ⟨v, Prod.ext ?_ ?_⟩
        · change L v = w
          rw [map_add, hv₀,
            show L ((u : Fin s → ℝ) - (πK v₀ : Fin s → ℝ)) = 0 from hdiffK, add_zero]
        · change πK v = u
          rw [map_add]
          have hproj : πK ((u : Fin s → ℝ) - (πK v₀ : Fin s → ℝ)) = u - πK v₀ :=
            Submodule.projectionOnto_apply_left hcompl ⟨_, hdiffK⟩
          rw [hproj, add_sub_cancel]
    let edΦ : (Fin s → ℝ) ≃L[ℝ] (((J → ℝ) × ℝ) × K) :=
      ContinuousLinearEquiv.ofBijective dΦ
        (LinearMap.ker_eq_bot.mpr hdΦ_bij.1) (LinearMap.range_eq_top.mpr hdΦ_bij.2)
    have hstr : HasStrictFDerivAt Φ (edΦ : (Fin s → ℝ) →L[ℝ] (((J → ℝ) × ℝ) × K)) x :=
      hΦ_smooth.contDiffAt.hasStrictFDerivAt hΦ_der (by simp)
    let φ := hstr.toOpenPartialHomeomorph Φ
    have hΦx : Φ x = (0 : ((J → ℝ) × ℝ) × K) := by
      refine Prod.ext (Prod.ext (funext fun a ↦ hxZ a.1 a.2) hxH) (by simp [Φ])
    have hx_src : x ∈ φ.source := hstr.mem_toOpenPartialHomeomorph_source
    have hopen_img : IsOpen (φ '' (φ.source ∩ U₀)) :=
      φ.isOpen_image_of_subset_source (φ.open_source.inter hU₀_open) Set.inter_subset_left
    have h0_mem : (0 : ((J → ℝ) × ℝ) × K) ∈ φ '' (φ.source ∩ U₀) := by
      rw [← hΦx]; exact ⟨x, ⟨hx_src, hxU₀⟩, rfl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_img _ h0_mem
    have hball_tgt : Metric.ball (0 : ((J → ℝ) × ℝ) × K) r ⊆ φ.target :=
      hr_sub.trans (Set.image_subset_iff.mpr fun z hz ↦ φ.map_source hz.1)
    let B : Set (Fin s → ℝ) := φ.symm '' Metric.ball (0 : ((J → ℝ) × ℝ) × K) r
    have hB_open : IsOpen B :=
      φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_tgt
    have hx_B : x ∈ B := by
      refine ⟨0, Metric.mem_ball_self hr_pos, ?_⟩
      rw [← hΦx]; exact φ.left_inv hx_src
    have hB_sub_U₀ : B ⊆ U₀ := by
      rintro y ⟨w, hw, rfl⟩
      obtain ⟨z, ⟨hzs, hzU⟩, hzw⟩ := hr_sub hw
      have hzy : φ.symm w = z := by rw [← hzw]; exact φ.left_inv hzs
      rwa [hzy]
    have hB_sub_src : B ⊆ φ.source := by
      rintro y ⟨w, hw, rfl⟩; exact φ.map_target (hball_tgt hw)
    have hmem_B_iff : ∀ y ∈ B,
        φ y ∈ Metric.ball (0 : ((J → ℝ) × ℝ) × K) r ∧ φ y = Φ y := by
      rintro y ⟨w, hw, rfl⟩
      exact ⟨by rwa [φ.right_inv (hball_tgt hw)], rfl⟩
    -- Helper: exact characterization of `B ∩ {Z(J) & sign(P a₀)}`:
    have hB_eq_zero : B ∩ (W ∩ H) =
        (fun u : K ↦ φ.symm ((0, 0), u)) '' Metric.ball (0 : K) r := by
      ext y
      constructor
      · rintro ⟨hyB, ⟨hyW, hyH⟩⟩
        have hball := (hmem_B_iff y hyB).1
        have hyZ : y ∈ commonZeroSet P J := (hW_eq ▸ hyW).1
        have hG0 : G y = (0, 0) := Prod.ext (funext fun a ↦ hyZ a.1 a.2) hyH
        have hu_ball : (φ y).2 ∈ Metric.ball (0 : K) r := by
          rw [Metric.mem_ball, dist_zero_right] at hball ⊢
          exact (le_max_right _ _).trans_lt hball
        refine ⟨(φ y).2, hu_ball, ?_⟩
        dsimp only
        have hφy : φ y = ((0, 0), (φ y).2) := Prod.ext hG0 rfl
        rw [← hφy]; exact φ.left_inv (hB_sub_src hyB)
      · rintro ⟨u, hu, rfl⟩
        have hw : (((0 : J → ℝ), (0 : ℝ)), u) ∈ Metric.ball (0 : ((J → ℝ) × ℝ) × K) r := by
          rw [Metric.mem_ball, dist_zero_right] at hu ⊢
          simp only [Prod.norm_def, norm_zero, max_lt_iff]
          exact ⟨⟨hr_pos, hr_pos⟩, hu⟩
        have hsymB : φ.symm ((0, 0), u) ∈ B := ⟨_, hw, rfl⟩
        have hΦeq : Φ (φ.symm ((0, 0), u)) = ((0, 0), u) := φ.right_inv (hball_tgt hw)
        have hG0 : G (φ.symm ((0, 0), u)) = (0, 0) := congrArg Prod.fst hΦeq
        have hZ : φ.symm ((0, 0), u) ∈ commonZeroSet P J := fun a ha ↦
          congrFun (congrArg Prod.fst hG0) ⟨a, ha⟩
        have hH : φ.symm ((0, 0), u) ∈ H := congrArg Prod.snd hG0
        exact ⟨hsymB, ⟨hW_eq ▸ ⟨hZ, hB_sub_U₀ hsymB⟩, hH⟩⟩
    have hB_eq_pos : B ∩ {y ∈ commonZeroSet P J | 0 < MvPolynomial.eval y (P a₀)} =
        (fun p : ℝ × K ↦ φ.symm ((0, p.1), p.2)) '' (Ioo 0 r ×ˢ Metric.ball (0 : K) r) := by
      ext y
      constructor
      · rintro ⟨hyB, ⟨hyZ, hypos⟩⟩
        have hball := (hmem_B_iff y hyB).1
        rw [Metric.mem_ball, dist_zero_right] at hball
        have ht_lt : (φ y).1.2 < r := by
          have h1 : ‖(φ y).1.2‖ < r := (le_max_right _ _).trans_lt
            ((le_max_left _ _).trans_lt hball)
          exact (le_abs_self _).trans_lt h1
        have hu_ball : (φ y).2 ∈ Metric.ball (0 : K) r := by
          rw [Metric.mem_ball, dist_zero_right]; exact (le_max_right _ _).trans_lt hball
        refine ⟨((φ y).1.2, (φ y).2), ⟨⟨hypos, ht_lt⟩, hu_ball⟩, ?_⟩
        dsimp only
        have hG1 : (φ y).1.1 = 0 := funext fun a ↦ hyZ a.1 a.2
        have hφy : φ y = ((0, (φ y).1.2), (φ y).2) := Prod.ext (Prod.ext hG1 rfl) rfl
        rw [← hφy]; exact φ.left_inv (hB_sub_src hyB)
      · rintro ⟨⟨t, u⟩, ⟨⟨ht0, htr⟩, hu⟩, rfl⟩
        have hw : (((0 : J → ℝ), t), u) ∈ Metric.ball (0 : ((J → ℝ) × ℝ) × K) r := by
          rw [Metric.mem_ball, dist_zero_right] at hu ⊢
          simp only [Prod.norm_def, norm_zero, max_lt_iff, Real.norm_eq_abs, abs_of_pos ht0]
          exact ⟨⟨hr_pos, htr⟩, hu⟩
        have hsymB : φ.symm ((0, t), u) ∈ B := ⟨_, hw, rfl⟩
        have hΦeq : Φ (φ.symm ((0, t), u)) = ((0, t), u) := φ.right_inv (hball_tgt hw)
        have hG0 : G (φ.symm ((0, t), u)) = (0, t) := congrArg Prod.fst hΦeq
        exact ⟨hsymB, fun a ha ↦ congrFun (congrArg Prod.fst hG0) ⟨a, ha⟩,
          by rw [show MvPolynomial.eval (φ.symm ((0, t), u)) (P a₀) = t from
            congrArg Prod.snd hG0]; exact ht0⟩
    have hB_eq_neg : B ∩ {y ∈ commonZeroSet P J | MvPolynomial.eval y (P a₀) < 0} =
        (fun p : ℝ × K ↦ φ.symm ((0, p.1), p.2)) '' (Ioo (-r) 0 ×ˢ Metric.ball (0 : K) r) := by
      ext y
      constructor
      · rintro ⟨hyB, ⟨hyZ, hyneg⟩⟩
        have hball := (hmem_B_iff y hyB).1
        rw [Metric.mem_ball, dist_zero_right] at hball
        have ht_gt : -r < (φ y).1.2 := by
          have h1 : ‖(φ y).1.2‖ < r := (le_max_right _ _).trans_lt
            ((le_max_left _ _).trans_lt hball)
          rw [Real.norm_eq_abs, abs_lt] at h1; exact h1.1
        have hu_ball : (φ y).2 ∈ Metric.ball (0 : K) r := by
          rw [Metric.mem_ball, dist_zero_right]; exact (le_max_right _ _).trans_lt hball
        refine ⟨((φ y).1.2, (φ y).2), ⟨⟨ht_gt, hyneg⟩, hu_ball⟩, ?_⟩
        dsimp only
        have hG1 : (φ y).1.1 = 0 := funext fun a ↦ hyZ a.1 a.2
        have hφy : φ y = ((0, (φ y).1.2), (φ y).2) := Prod.ext (Prod.ext hG1 rfl) rfl
        rw [← hφy]; exact φ.left_inv (hB_sub_src hyB)
      · rintro ⟨⟨t, u⟩, ⟨⟨htr, ht0⟩, hu⟩, rfl⟩
        have hw : (((0 : J → ℝ), t), u) ∈ Metric.ball (0 : ((J → ℝ) × ℝ) × K) r := by
          rw [Metric.mem_ball, dist_zero_right] at hu ⊢
          simp only [Prod.norm_def, norm_zero, max_lt_iff, Real.norm_eq_abs, abs_of_neg ht0]
          exact ⟨⟨hr_pos, neg_lt.mp htr⟩, hu⟩
        have hsymB : φ.symm ((0, t), u) ∈ B := ⟨_, hw, rfl⟩
        have hΦeq : Φ (φ.symm ((0, t), u)) = ((0, t), u) := φ.right_inv (hball_tgt hw)
        have hG0 : G (φ.symm ((0, t), u)) = (0, t) := congrArg Prod.fst hΦeq
        exact ⟨hsymB, fun a ha ↦ congrFun (congrArg Prod.fst hG0) ⟨a, ha⟩,
          by rw [show MvPolynomial.eval (φ.symm ((0, t), u)) (P a₀) = t from
            congrArg Prod.snd hG0]; exact ht0⟩
    have hcont_zero : ContinuousOn (fun u : K ↦ φ.symm ((0, 0), u)) (Metric.ball (0 : K) r) := by
      refine φ.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro u hu
      apply hball_tgt
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      simp only [Prod.norm_def, norm_zero, max_lt_iff]
      exact ⟨⟨hr_pos, hr_pos⟩, hu⟩
    have hcont_pos : ContinuousOn (fun p : ℝ × K ↦ φ.symm ((0, p.1), p.2))
        (Ioo 0 r ×ˢ Metric.ball (0 : K) r) := by
      refine φ.continuousOn_symm.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn ?_
      rintro ⟨t, u⟩ ⟨⟨ht0, htr⟩, hu⟩
      apply hball_tgt
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      simp only [Prod.norm_def, norm_zero, max_lt_iff, Real.norm_eq_abs, abs_of_pos ht0]
      exact ⟨⟨hr_pos, htr⟩, hu⟩
    have hcont_neg : ContinuousOn (fun p : ℝ × K ↦ φ.symm ((0, p.1), p.2))
        (Ioo (-r) 0 ×ˢ Metric.ball (0 : K) r) := by
      refine φ.continuousOn_symm.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn ?_
      rintro ⟨t, u⟩ ⟨⟨htr, ht0⟩, hu⟩
      apply hball_tgt
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      simp only [Prod.norm_def, norm_zero, max_lt_iff, Real.norm_eq_abs, abs_of_neg ht0]
      exact ⟨⟨hr_pos, neg_lt.mp htr⟩, hu⟩
    refine ⟨B, hB_open, hx_B, hB_sub_U₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hB_eq_zero]
      exact (convex_ball (0 : K) r).isPreconnected.image _ hcont_zero
    · rw [hB_eq_pos]
      exact ⟨_, ⟨(r / 2, 0), ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hr_pos⟩, rfl⟩⟩
    · rw [hB_eq_pos]
      exact ((convex_Ioo (0 : ℝ) r).isPreconnected.prod
        (convex_ball (0 : K) r).isPreconnected).image _ hcont_pos
    · rw [hB_eq_neg]
      exact ⟨_, ⟨(-(r / 2), 0), ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self hr_pos⟩, rfl⟩⟩
    · rw [hB_eq_neg]
      exact ((convex_Ioo (-r) (0 : ℝ)).isPreconnected.prod
        (convex_ball (0 : K) r).isPreconnected).image _ hcont_neg
    · intro y hy B' hB'_open hyB'
      have hyB : y ∈ B := hy.1
      have hopen_y : IsOpen (φ '' (φ.source ∩ (B ∩ B'))) :=
        φ.isOpen_image_of_subset_source (φ.open_source.inter (hB_open.inter hB'_open))
          Set.inter_subset_left
      have hφy_mem : φ y ∈ φ '' (φ.source ∩ (B ∩ B')) :=
        ⟨y, ⟨hB_sub_src hyB, hyB, hyB'⟩, rfl⟩
      obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hopen_y (φ y) hφy_mem
      have hy_ball : (φ y).2 ∈ Metric.ball (0 : K) r := by
        have hb := (hmem_B_iff y hyB).1
        rw [Metric.mem_ball, dist_zero_right] at hb ⊢
        exact (le_max_right _ _).trans_lt hb
      have hφy_eq : φ y = ((0, 0), (φ y).2) := by
        have hyZ : y ∈ commonZeroSet P J := (hW_eq ▸ hy.2.1).1
        exact Prod.ext (Prod.ext (funext fun a ↦ hyZ a.1 a.2) hy.2.2) rfl
      let t0 : ℝ := min (r / 2) (r' / 2)
      have ht0_pos : 0 < t0 := lt_min (by linarith) (by linarith)
      have ht0_r : t0 < r := (min_le_left _ _).trans_lt (by linarith)
      have ht0_r' : t0 < r' := (min_le_right _ _).trans_lt (by linarith)
      constructor
      · have hdist : dist (((0 : J → ℝ), t0), (φ y).2) (φ y) < r' := by
          rw [hφy_eq, Prod.dist_eq, Prod.dist_eq]
          simp [abs_of_pos ht0_pos, ht0_r', hr'_pos]
        obtain ⟨z, ⟨hzs, hzB, hzB'⟩, hzw⟩ := hr'_sub hdist
        have hzeq : z = φ.symm ((0, t0), (φ y).2) := by rw [← hzw]; exact (φ.left_inv hzs).symm
        refine ⟨z, hzB', ?_⟩
        rw [hB_eq_pos, hzeq]
        exact ⟨(t0, (φ y).2), ⟨⟨ht0_pos, ht0_r⟩, hy_ball⟩, rfl⟩
      · have hdist : dist (((0 : J → ℝ), -t0), (φ y).2) (φ y) < r' := by
          rw [hφy_eq, Prod.dist_eq, Prod.dist_eq]
          simp [abs_of_pos ht0_pos, ht0_r', hr'_pos]
        obtain ⟨z, ⟨hzs, hzB, hzB'⟩, hzw⟩ := hr'_sub hdist
        have hzeq : z = φ.symm ((0, -t0), (φ y).2) := by rw [← hzw]; exact (φ.left_inv hzs).symm
        refine ⟨z, hzB', ?_⟩
        rw [hB_eq_neg, hzeq]
        exact ⟨(-t0, (φ y).2), ⟨⟨by linarith, by linarith⟩, hy_ball⟩, rfl⟩
  -- For each `q : Fin e`, extract the two adjacent components `u q, v q : Fin m` of `W \ H`!
  have hedges : ∀ q : Fin e, ∃ uq vq : Fin m,
      ∀ x ∈ F q, ∃ B : Set (Fin s → ℝ), IsOpen B ∧ x ∈ B ∧
        B ∩ W ⊆ F q ∪ V uq ∪ V vq := by
    intro q
    -- Pick a local chart `B_x` at each `x ∈ F q` and its unique `(α x, β x) : Fin m × Fin m`.
    have hloc_side : ∀ x : F q, ∃ (B : Set (Fin s → ℝ)) (i j : Fin m),
        IsOpen B ∧ x.1 ∈ B ∧ B ⊆ U₀ ∧
        B ∩ (W ∩ H) ⊆ F q ∧
        B ∩ {y ∈ commonZeroSet P J | 0 < MvPolynomial.eval y (P a₀)} ⊆ V i ∧
        B ∩ {y ∈ commonZeroSet P J | MvPolynomial.eval y (P a₀) < 0} ⊆ V j ∧
        ∀ y ∈ B ∩ (W ∩ H), ∀ B' : Set (Fin s → ℝ), IsOpen B' → y ∈ B' →
          (B' ∩ (B ∩ {z ∈ commonZeroSet P J | 0 < MvPolynomial.eval z (P a₀)})).Nonempty ∧
          (B' ∩ (B ∩ {z ∈ commonZeroSet P J | MvPolynomial.eval z (P a₀) < 0})).Nonempty := by
      intro ⟨x, hxF⟩
      obtain ⟨B, hBo, hxB, hBU₀, hB0c, hBpne, hBpc, hBnne, hBnc, hBdens⟩ :=
        hchart x (hF_sub q hxF)
      have hB0_sub : B ∩ (W ∩ H) ⊆ F q := by
        obtain ⟨x₀, -, hx₀⟩ := hF_mem q
        rw [← hx₀] at hxF ⊢
        rw [connectedComponentIn_eq hxF]
        exact hB0c.subset_connectedComponentIn ⟨hxB, hF_sub q (hx₀ ▸ hxF)⟩ Set.inter_subset_right
      obtain ⟨zp, hzp⟩ := hBpne
      have hzp_WH : zp ∈ W \ H :=
        ⟨hW_eq ▸ ⟨hzp.2.1, hBU₀ hzp.1⟩,
          fun h ↦ by linarith [hzp.2.2, show MvPolynomial.eval zp (P a₀) = 0 from h]⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hV_union ▸ hzp_WH)
      have hBp_sub : B ∩ {y ∈ commonZeroSet P J | 0 < MvPolynomial.eval y (P a₀)} ⊆ V i := by
        obtain ⟨x₁, -, hx₁⟩ := hV_mem i
        rw [← hx₁] at hi ⊢
        rw [connectedComponentIn_eq hi]
        refine hBpc.subset_connectedComponentIn hzp ?_
        rintro y ⟨hyB, hyZ, hypos⟩
        exact ⟨hW_eq ▸ ⟨hyZ, hBU₀ hyB⟩,
          fun h ↦ by linarith [hypos, show MvPolynomial.eval y (P a₀) = 0 from h]⟩
      obtain ⟨zn, hzn⟩ := hBnne
      have hzn_WH : zn ∈ W \ H :=
        ⟨hW_eq ▸ ⟨hzn.2.1, hBU₀ hzn.1⟩,
          fun h ↦ by linarith [hzn.2.2, show MvPolynomial.eval zn (P a₀) = 0 from h]⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hV_union ▸ hzn_WH)
      have hBn_sub : B ∩ {y ∈ commonZeroSet P J | MvPolynomial.eval y (P a₀) < 0} ⊆ V j := by
        obtain ⟨x₂, -, hx₂⟩ := hV_mem j
        rw [← hx₂] at hj ⊢
        rw [connectedComponentIn_eq hj]
        refine hBnc.subset_connectedComponentIn hzn ?_
        rintro y ⟨hyB, hyZ, hyneg⟩
        exact ⟨hW_eq ▸ ⟨hyZ, hBU₀ hyB⟩,
          fun h ↦ by linarith [hyneg, show MvPolynomial.eval y (P a₀) = 0 from h]⟩
      exact ⟨B, i, j, hBo, hxB, hBU₀, hB0_sub, hBp_sub, hBn_sub, hBdens⟩
    choose Bx αx βx hBo hxB hBU₀ hB0 hBp hBn hBdens using hloc_side
    -- Show `(αx, βx)` is locally constant on connected `F q`!
    have hconst : ∀ x₁ x₂ : F q, αx x₁ = αx x₂ ∧ βx x₁ = βx x₂ := by
      intro x₁ x₂
      let S_eq : Set (Fin s → ℝ) := ⋃ (x : F q) (_ : αx x = αx x₁ ∧ βx x = βx x₁), Bx x
      let S_ne : Set (Fin s → ℝ) := ⋃ (x : F q) (_ : ¬(αx x = αx x₁ ∧ βx x = βx x₁)), Bx x
      have hS_eq_open : IsOpen S_eq := isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hBo x
      have hS_ne_open : IsOpen S_ne := isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hBo x
      have hcov : F q ⊆ S_eq ∪ S_ne := by
        intro y hy
        by_cases h : αx ⟨y, hy⟩ = αx x₁ ∧ βx ⟨y, hy⟩ = βx x₁
        · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Set.mem_iUnion.mpr ⟨h, hxB ⟨y, hy⟩⟩⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Set.mem_iUnion.mpr ⟨h, hxB ⟨y, hy⟩⟩⟩)
      have hdisj_S : (F q ∩ (S_eq ∩ S_ne)).Nonempty → False := by
        rintro ⟨y, hyF, hy1, hy2⟩
        obtain ⟨z₁, hz₁⟩ := Set.mem_iUnion.mp hy1
        obtain ⟨heq1, hyB1⟩ := Set.mem_iUnion.mp hz₁
        obtain ⟨z₂, hz₂⟩ := Set.mem_iUnion.mp hy2
        obtain ⟨hne2, hyB2⟩ := Set.mem_iUnion.mp hz₂
        obtain ⟨⟨zp, hzpB2, hzpB1⟩, ⟨zn, hznB2, hznB1⟩⟩ :=
          hBdens z₁ y ⟨hyB1, hF_sub q hyF⟩ (Bx z₂) (hBo z₂) hyB2
        have hα : αx z₁ = αx z₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hV_disj _ _ hne) (hBp z₁ hzpB1)
            (hBp z₂ ⟨hzpB2, hzpB1.2⟩)
        have hβ : βx z₁ = βx z₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hV_disj _ _ hne) (hBn z₁ hznB1)
            (hBn z₂ ⟨hznB2, hznB1.2⟩)
        exact hne2 ⟨hα.symm.trans heq1.1, hβ.symm.trans heq1.2⟩
      have hx₁_in : x₁.1 ∈ F q ∩ S_eq :=
        ⟨x₁.2, Set.mem_iUnion.mpr ⟨x₁, Set.mem_iUnion.mpr ⟨⟨rfl, rfl⟩, hxB x₁⟩⟩⟩
      by_contra hne
      have hx₂_in : x₂.1 ∈ F q ∩ S_ne :=
        ⟨x₂.2, Set.mem_iUnion.mpr
          ⟨x₂, Set.mem_iUnion.mpr ⟨fun h ↦ hne ⟨h.1.symm, h.2.symm⟩, hxB x₂⟩⟩⟩
      exact hdisj_S (hF_conn q S_eq S_ne hS_eq_open hS_ne_open hcov ⟨_, hx₁_in⟩ ⟨_, hx₂_in⟩)
    obtain ⟨x₀, hx₀⟩ := hF_ne q
    refine ⟨αx ⟨x₀, hx₀⟩, βx ⟨x₀, hx₀⟩, fun x hxF ↦ ?_⟩
    refine ⟨Bx ⟨x, hxF⟩, hBo ⟨x, hxF⟩, hxB ⟨x, hxF⟩, ?_⟩
    rintro y ⟨hyB, hyW⟩
    have hyZ : y ∈ commonZeroSet P J := (hW_eq ▸ hyW).1
    have hsame := hconst ⟨x, hxF⟩ ⟨x₀, hx₀⟩
    rcases lt_trichotomy (MvPolynomial.eval y (P a₀)) 0 with hlt | heq | hgt
    · exact Or.inr (hsame.2 ▸ hBn ⟨x, hxF⟩ ⟨hyB, hyZ, hlt⟩)
    · exact Or.inl (Or.inl (hB0 ⟨x, hxF⟩ ⟨hyB, hyW, heq⟩))
    · exact Or.inl (Or.inr (hsame.1 ▸ hBp ⟨x, hxF⟩ ⟨hyB, hyZ, hgt⟩))
  choose u v hF_nbhd using hedges
  -- Show the finite graph `(Fin m, u, v)` has NO nontrivial cut (by connectedness of `W`)!
  refine card_vertices_le_one_add_edges (by omega) u v ?_
  intro S hSne hSuniv
  by_contra hnocut
  push Not at hnocut
  have hS_edge : ∀ q : Fin e, u q ∈ S ↔ v q ∈ S := by
    intro q
    have hq := hnocut q
    tauto
  -- Build two open sets `O₁, O₂` in `ℝ^s` partitioning `W`!
  choose OV hOV_open hOV_eq using hV_open_in_W
  have hF_open_S : ∀ q : Fin e, ∃ OF : Set (Fin s → ℝ), IsOpen OF ∧ F q ⊆ OF ∧
      OF ∩ W ⊆ F q ∪ V (u q) ∪ V (v q) := by
    intro q
    choose Bx hBo hxB hBsub using hF_nbhd q
    refine ⟨⋃ x : F q, Bx x.1 x.2, isOpen_iUnion fun x ↦ hBo x.1 x.2,
      fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxB y hy⟩, ?_⟩
    rintro y ⟨hyU, hyW⟩
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hyU
    exact hBsub x.1 x.2 ⟨hx, hyW⟩
  choose OF hOF_open hOF_sup hOF_sub using hF_open_S
  let O₁ : Set (Fin s → ℝ) := (⋃ i ∈ S, OV i) ∪ (⋃ (q : Fin e) (_ : u q ∈ S), OF q)
  let O₂ : Set (Fin s → ℝ) := (⋃ i ∈ Sᶜ, OV i) ∪ (⋃ (q : Fin e) (_ : u q ∉ S), OF q)
  have hO₁_open : IsOpen O₁ :=
    (isOpen_biUnion fun i _ ↦ hOV_open i).union
      (isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ hOF_open q)
  have hO₂_open : IsOpen O₂ :=
    (isOpen_biUnion fun i _ ↦ hOV_open i).union
      (isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ hOF_open q)
  have hW_cov : W ⊆ O₁ ∪ O₂ := by
    intro y hyW
    by_cases hyH : y ∈ H
    · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hF_union ▸ (show y ∈ W ∩ H from ⟨hyW, hyH⟩))
      by_cases huS : u q ∈ S
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨huS, hOF_sup q hq⟩⟩))
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨huS, hOF_sup q hq⟩⟩))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hV_union ▸ (show y ∈ W \ H from ⟨hyW, hyH⟩))
      have hyOV : y ∈ OV i := by rw [hOV_eq i] at hi; exact hi.2
      by_cases hiS : i ∈ S
      · exact Or.inl (Or.inl (Set.mem_biUnion hiS hyOV))
      · exact Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_compl.mpr hiS) hyOV))
  have hO₁_ne : (W ∩ O₁).Nonempty := by
    obtain ⟨i, hiS⟩ := hSne
    obtain ⟨y, hyV⟩ := hV_ne i
    exact ⟨y, (hV_sub i hyV).1, Or.inl (Set.mem_biUnion hiS (hOV_eq i ▸ hyV).2)⟩
  have hO₂_ne : (W ∩ O₂).Nonempty := by
    have hc_ne : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h0
      exact hSuniv (by rw [← compl_compl S, h0, Finset.compl_empty])
    obtain ⟨j, hjSc⟩ := hc_ne
    obtain ⟨y, hyV⟩ := hV_ne j
    exact ⟨y, (hV_sub j hyV).1, Or.inl (Set.mem_biUnion hjSc (hOV_eq j ▸ hyV).2)⟩
  obtain ⟨y, hyW, hyO₁, hyO₂⟩ := hW_conn O₁ O₂ hO₁_open hO₂_open hW_cov hO₁_ne hO₂_ne
  -- Show `y ∈ W ∩ O₁` forces `y ∈ (⋃_{i ∈ S} V i) ∪ (⋃_{u q ∈ S} F q)` and similarly for `O₂`!
  have hy_in_1 : (∃ i ∈ S, y ∈ V i) ∨ (∃ q : Fin e, u q ∈ S ∧ y ∈ F q) := by
    rcases hyO₁ with hyV | hyF
    · obtain ⟨i, hiS, hyOV⟩ := Set.mem_iUnion₂.mp hyV
      exact Or.inl ⟨i, hiS, hOV_eq i ▸ ⟨hyW, hyOV⟩⟩
    · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hyF
      obtain ⟨huS, hyOF⟩ := Set.mem_iUnion.mp hq
      rcases hOF_sub q ⟨hyOF, hyW⟩ with (hyFq | hyVu) | hyVv
      · exact Or.inr ⟨q, huS, hyFq⟩
      · exact Or.inl ⟨u q, huS, hyVu⟩
      · exact Or.inl ⟨v q, (hS_edge q).mp huS, hyVv⟩
  have hy_in_2 : (∃ j ∉ S, y ∈ V j) ∨ (∃ q : Fin e, u q ∉ S ∧ y ∈ F q) := by
    rcases hyO₂ with hyV | hyF
    · obtain ⟨j, hjSc, hyOV⟩ := Set.mem_iUnion₂.mp hyV
      exact Or.inl ⟨j, Finset.mem_compl.mp hjSc, hOV_eq j ▸ ⟨hyW, hyOV⟩⟩
    · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hyF
      obtain ⟨huS, hyOF⟩ := Set.mem_iUnion.mp hq
      rcases hOF_sub q ⟨hyOF, hyW⟩ with (hyFq | hyVu) | hyVv
      · exact Or.inr ⟨q, huS, hyFq⟩
      · exact Or.inl ⟨u q, huS, hyVu⟩
      · exact Or.inl ⟨v q, fun hvS ↦ huS ((hS_edge q).mpr hvS), hyVv⟩
  rcases hy_in_1 with ⟨i, hiS, hyVi⟩ | ⟨q₁, hq₁S, hyFq₁⟩
  · rcases hy_in_2 with ⟨j, hjS, hyVj⟩ | ⟨q₂, _, hyFq₂⟩
    · exact Set.disjoint_left.mp (hV_disj i j (fun h ↦ hjS (h ▸ hiS))) hyVi hyVj
    · exact (hV_sub i hyVi).2 (hF_sub q₂ hyFq₂).2
  · rcases hy_in_2 with ⟨j, _, hyVj⟩ | ⟨q₂, hq₂S, hyFq₂⟩
    · exact (hV_sub j hyVj).2 (hF_sub q₁ hyFq₁).2
    · -- Both `y ∈ F q₁` and `y ∈ F q₂` ⇒ `q₁ = q₂`, contradicting `u q₁ ∈ S` and `u q₂ ∉ S`!
      obtain ⟨x₁, -, h1⟩ := hF_mem q₁
      obtain ⟨x₂, -, h2⟩ := hF_mem q₂
      rw [← h1] at hyFq₁; rw [← h2] at hyFq₂
      have heqF : F q₁ = F q₂ :=
        h1.symm.trans ((connectedComponentIn_eq hyFq₁).trans
          ((connectedComponentIn_eq hyFq₂).symm.trans h2))
      have hqeq : q₁ = q₂ := eF.injective (Subtype.ext heqF)
      exact hq₂S (hqeq ▸ hq₁S)

/-- **Warren's General-Position Arrangement Bound**: for any general-position polynomial family
`P : Fin M → MvPolynomial (Fin s) ℝ` and disjoint `J, A : Finset (Fin M)`,
`b₀(U(J, A)) ≤ ∑_{I ⊆ A, |J| + |I| ≤ s} b₀(Z(J ∪ I))`. -/
theorem warren_general_position_bound {s M : ℕ}
    {P : Fin M → MvPolynomial (Fin s) ℝ} (hGP : IsGeneralPosition P)
    (A : Finset (Fin M)) :
    ∀ (J : Finset (Fin M)), Disjoint J A →
      (connectedComponentIn (strataOpenSet P J A) '' strataOpenSet P J A).ncard ≤
        ∑ I ∈ A.powerset.filter (fun I ↦ J.card + I.card ≤ s),
          (connectedComponentIn (commonZeroSet P (J ∪ I)) '' commonZeroSet P (J ∪ I)).ncard := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro J _
    have hU : strataOpenSet P J ∅ = commonZeroSet P J := by
      simp [strataOpenSet]
    rw [hU]
    by_cases hJs : J.card ≤ s
    · have hfilt : (∅ : Finset (Fin M)).powerset.filter (fun I ↦ J.card + I.card ≤ s) = {∅} := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa [h] using hJs⟩⟩
      rw [hfilt, Finset.sum_singleton, Finset.union_empty]
    · have hemp : commonZeroSet P J = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]
        intro hx
        have hsurj := hGP J x hx
        have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
        rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
        omega
      simp [hemp]
  | @insert a₀ A' ha₀ ih =>
    intro J hdisj
    have ha₀J : a₀ ∉ J := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a₀ A')
    have hdisj' : Disjoint J A' :=
      Finset.disjoint_right.mpr fun a ha hJ ↦
        Finset.disjoint_left.mp hdisj hJ (Finset.mem_insert_of_mem ha)
    have hdisj_ins : Disjoint (insert a₀ J) A' := by
      rw [Finset.disjoint_insert_left]
      exact ⟨ha₀, hdisj'⟩
    let X : Set (Fin s → ℝ) := strataOpenSet P J A'
    let H : Set (Fin s → ℝ) := {x | MvPolynomial.eval x (P a₀) = 0}
    have hX_sdiff : strataOpenSet P J (insert a₀ A') = X \ H := by
      ext x; simp [strataOpenSet, X, H]; tauto
    have hX_inter : strataOpenSet P (insert a₀ J) A' = X ∩ H := by
      ext x; simp [strataOpenSet, commonZeroSet, X, H]; tauto
    -- Split `X` into its finitely many connected components `W_1, ..., W_r` and sum!
    have hX_sa : TauCeti.IsSemialgebraic X := isSemialgebraic_strataOpenSet P J A'
    have hfin_X : (connectedComponentIn X '' X).Finite := hX_sa.finite_image_connectedComponentIn
    have hX_open_Z : ∃ U_X : Set (Fin s → ℝ), IsOpen U_X ∧ X = commonZeroSet P J ∩ U_X := by
      refine ⟨(⋃ a ∈ A', {x | MvPolynomial.eval x (P a) = 0})ᶜ, ?_, rfl⟩
      exact (isClosed_biUnion_finset fun a _ ↦
        isClosed_singleton.preimage (contDiff_mvPolynomial_eval (P a)).continuous).isOpen_compl
    obtain ⟨U_X, hUX_open, hX_eq_Z⟩ := hX_open_Z
    have hsplit : (connectedComponentIn (X \ H) '' (X \ H)).ncard ≤
        (connectedComponentIn X '' X).ncard +
        (connectedComponentIn (X ∩ H) '' (X ∩ H)).ncard := by
      have hH_sa : TauCeti.IsSemialgebraic H := by
        simpa [H] using TauCeti.isSemialgebraic_eval_eq (P a₀) 0
      have hfin_XH : (connectedComponentIn (X \ H) '' (X \ H)).Finite :=
        (hX_sa.sdiff hH_sa).finite_image_connectedComponentIn
      have hfin_XiH : (connectedComponentIn (X ∩ H) '' (X ∩ H)).Finite :=
        (hX_sa.inter hH_sa).finite_image_connectedComponentIn
      -- Map each component of `X \ H` (resp. `X ∩ H`) to the unique component of `X` containing it!
      have hsub_sdiff : connectedComponentIn (X \ H) '' (X \ H) ⊆
          ⋃ W ∈ hfin_X.toFinset, connectedComponentIn (W \ H) '' (W \ H) := by
        rintro C ⟨x, hx, rfl⟩
        have hWmem : connectedComponentIn X x ∈ hfin_X.toFinset :=
          hfin_X.mem_toFinset.mpr ⟨x, hx.1, rfl⟩
        refine Set.mem_biUnion hWmem ⟨x, ⟨mem_connectedComponentIn hx.1, hx.2⟩, ?_⟩
        ext y
        constructor
        · intro hy
          have hsub : connectedComponentIn (connectedComponentIn X x \ H) x ⊆
              connectedComponentIn (X \ H) x :=
            connectedComponentIn_mono _
              (Set.sdiff_subset_sdiff_left (connectedComponentIn_subset X x))
          exact hsub hy
        · intro hy
          have hsub : connectedComponentIn (X \ H) x ⊆ connectedComponentIn X x :=
            connectedComponentIn_mono _ Set.sdiff_subset
          have hsub2 : connectedComponentIn (X \ H) x ⊆ connectedComponentIn X x \ H :=
            fun z hz ↦ ⟨hsub hz, (connectedComponentIn_subset _ _ hz).2⟩
          exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn hx) hsub2 hy
      have hle_sum : (connectedComponentIn (X \ H) '' (X \ H)).ncard ≤
          ∑ W ∈ hfin_X.toFinset, (connectedComponentIn (W \ H) '' (W \ H)).ncard := by
        calc (connectedComponentIn (X \ H) '' (X \ H)).ncard
            ≤ (⋃ W ∈ hfin_X.toFinset, connectedComponentIn (W \ H) '' (W \ H)).ncard :=
              Set.ncard_le_ncard hsub_sdiff (hfin_X.toFinset.finite_toSet.biUnion fun W hW ↦ by
                obtain ⟨x, -, rfl⟩ := hfin_X.mem_toFinset.mp hW
                exact ((hX_sa.connectedComponentIn x).sdiff
                  hH_sa).finite_image_connectedComponentIn)
          _ ≤ ∑ W ∈ hfin_X.toFinset, (connectedComponentIn (W \ H) '' (W \ H)).ncard := by
              clear hsub_sdiff
              induction hfin_X.toFinset using Finset.induction_on with
              | empty => simp
              | @insert W S hWS ihS =>
                rw [Finset.set_biUnion_insert, Finset.sum_insert hWS]
                exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihS _)
      have hterm : ∀ W ∈ hfin_X.toFinset,
          (connectedComponentIn (W \ H) '' (W \ H)).ncard ≤
            1 + (connectedComponentIn (W ∩ H) '' (W ∩ H)).ncard := by
        intro W hW
        obtain ⟨x, hxX, rfl⟩ := hfin_X.mem_toFinset.mp hW
        obtain ⟨O, hO_open, hO_eq⟩ := isOpen_connectedComponentIn_of_finite hfin_X hxX
        exact card_components_sdiff_hyper_le hGP ha₀J isPreconnected_connectedComponentIn
          (hX_sa.connectedComponentIn x)
          ⟨U_X ∩ O, hUX_open.inter hO_open, by rw [hO_eq, hX_eq_Z, Set.inter_assoc]⟩
      have hsum_inter : ∑ W ∈ hfin_X.toFinset,
          (connectedComponentIn (W ∩ H) '' (W ∩ H)).ncard ≤
          (connectedComponentIn (X ∩ H) '' (X ∩ H)).ncard := by
        have hdisj_W : Pairwise (Function.onFun Disjoint fun W : hfin_X.toFinset ↦
            connectedComponentIn (W.1 ∩ H) '' (W.1 ∩ H)) := by
          intro W₁ W₂ hne
          change Disjoint _ _
          rw [Set.disjoint_left]
          rintro C ⟨x₁, hx₁, h1⟩ ⟨x₂, hx₂, h2⟩
          obtain ⟨y₁, -, hW1⟩ := hfin_X.mem_toFinset.mp W₁.2
          obtain ⟨y₂, -, hW2⟩ := hfin_X.mem_toFinset.mp W₂.2
          have hx₁_in : x₁ ∈ connectedComponentIn (W₂.1 ∩ H) x₂ := by
            rw [h2, ← h1]; exact mem_connectedComponentIn hx₁
          have hx₁_W2 : x₁ ∈ connectedComponentIn X y₂ :=
            hW2 ▸ (connectedComponentIn_subset _ _ hx₁_in).1
          have hx₁_W1 : x₁ ∈ connectedComponentIn X y₁ := hW1 ▸ hx₁.1
          have heq : connectedComponentIn X y₁ = connectedComponentIn X y₂ :=
            (connectedComponentIn_eq hx₁_W1).trans (connectedComponentIn_eq hx₁_W2).symm
          exact hne (Subtype.ext (hW1.symm.trans (heq.trans hW2)))
        have hsub_inter : (⋃ W : hfin_X.toFinset, connectedComponentIn (W.1 ∩ H) '' (W.1 ∩ H)) ⊆
            connectedComponentIn (X ∩ H) '' (X ∩ H) := by
          rintro C hC
          obtain ⟨W, ⟨x, hx, rfl⟩⟩ := Set.mem_iUnion.mp hC
          obtain ⟨y, -, hWy⟩ := hfin_X.mem_toFinset.mp W.2
          have hxXH : x ∈ X ∩ H := ⟨connectedComponentIn_subset X y (hWy ▸ hx.1), hx.2⟩
          refine ⟨x, hxXH, ?_⟩
          ext z
          constructor
          · intro hz
            have hsub1 : connectedComponentIn (X ∩ H) x ⊆ connectedComponentIn X x :=
              connectedComponentIn_mono _ Set.inter_subset_left
            have hW_eq : W.1 = connectedComponentIn X x :=
              hWy.symm.trans (connectedComponentIn_eq (hWy ▸ hx.1))
            have hsub2 : connectedComponentIn (X ∩ H) x ⊆ W.1 ∩ H :=
              fun w hw ↦ ⟨hW_eq ▸ hsub1 hw, (connectedComponentIn_subset _ _ hw).2⟩
            exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
              (mem_connectedComponentIn hxXH) hsub2 hz
          · intro hz
            have hsub : W.1 ∩ H ⊆ X ∩ H :=
              Set.inter_subset_inter_left H (hWy ▸ connectedComponentIn_subset X y)
            exact connectedComponentIn_mono _ hsub hz
        have hfin_each : ∀ W : hfin_X.toFinset,
            (connectedComponentIn (W.1 ∩ H) '' (W.1 ∩ H)).Finite := fun W ↦ by
          obtain ⟨y, -, hWy⟩ := hfin_X.mem_toFinset.mp W.2
          rw [← hWy]
          exact ((hX_sa.connectedComponentIn y).inter hH_sa).finite_image_connectedComponentIn
        have hnc_sum : ∑ W ∈ hfin_X.toFinset,
            (connectedComponentIn (W ∩ H) '' (W ∩ H)).ncard =
            (⋃ W : hfin_X.toFinset, connectedComponentIn (W.1 ∩ H) '' (W.1 ∩ H)).ncard := by
          rw [← Finset.sum_coe_sort]
          have : ∀ (T : Finset hfin_X.toFinset),
              ∑ W ∈ T, (connectedComponentIn (W.1 ∩ H) '' (W.1 ∩ H)).ncard =
              (⋃ W ∈ T, connectedComponentIn (W.1 ∩ H) '' (W.1 ∩ H)).ncard := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | @insert W S hWS ihS =>
              rw [Finset.sum_insert hWS, Finset.set_biUnion_insert, ihS]
              exact (Set.ncard_union_eq (by
                rw [Set.disjoint_iUnion_right]
                intro W'; rw [Set.disjoint_iUnion_right]; intro hW'S
                exact hdisj_W (fun h ↦ hWS (h ▸ hW'S))) (hfin_each W)
                (S.finite_toSet.biUnion fun W' _ ↦ hfin_each W')).symm
          simpa using this Finset.univ
        rw [hnc_sum]
        exact Set.ncard_le_ncard hsub_inter hfin_XiH
      calc (connectedComponentIn (X \ H) '' (X \ H)).ncard
          ≤ ∑ W ∈ hfin_X.toFinset, (connectedComponentIn (W \ H) '' (W \ H)).ncard := hle_sum
        _ ≤ ∑ W ∈ hfin_X.toFinset, (1 + (connectedComponentIn (W ∩ H) '' (W ∩ H)).ncard) :=
            Finset.sum_le_sum hterm
        _ = hfin_X.toFinset.card + ∑ W ∈ hfin_X.toFinset,
              (connectedComponentIn (W ∩ H) '' (W ∩ H)).ncard := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ (connectedComponentIn X '' X).ncard +
              (connectedComponentIn (X ∩ H) '' (X ∩ H)).ncard := by
            rw [Set.ncard_eq_toFinset_card _ hfin_X]
            exact Nat.add_le_add_left hsum_inter _
    -- Apply induction hypothesis to both `J` and `insert a₀ J` over `A'`!
    have h1 := ih J hdisj'
    have h2 := ih (insert a₀ J) hdisj_ins
    have hsum_eq :
        (∑ I ∈ A'.powerset.filter (fun I ↦ J.card + I.card ≤ s),
            (connectedComponentIn (commonZeroSet P (J ∪ I)) '' commonZeroSet P (J ∪ I)).ncard) +
        (∑ I ∈ A'.powerset.filter (fun I ↦ (insert a₀ J).card + I.card ≤ s),
            (connectedComponentIn (commonZeroSet P (insert a₀ J ∪ I)) ''
              commonZeroSet P (insert a₀ J ∪ I)).ncard) =
        ∑ I ∈ (insert a₀ A').powerset.filter (fun I ↦ J.card + I.card ≤ s),
            (connectedComponentIn (commonZeroSet P (J ∪ I)) '' commonZeroSet P (J ∪ I)).ncard := by
      let S₁ := A'.powerset.filter (fun I ↦ J.card + I.card ≤ s)
      let S₂ := (A'.powerset.filter (fun I ↦ (insert a₀ J).card + I.card ≤ s)).image (insert a₀)
      have hdisj_S : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro I hI₁ hI₂
        obtain ⟨I', hI', rfl⟩ := Finset.mem_image.mp hI₂
        exact ha₀ (Finset.mem_powerset.mp (Finset.mem_filter.mp hI₁).1
          (Finset.mem_insert_self a₀ I'))
      have hunion_S : S₁ ∪ S₂ = (insert a₀ A').powerset.filter (fun I ↦ J.card + I.card ≤ s) := by
        ext I
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_image]
        constructor
        · rintro (⟨hsub, hcard⟩ | ⟨I', ⟨hsub, hcard⟩, rfl⟩)
          · exact ⟨hsub.trans (Finset.subset_insert a₀ A'), hcard⟩
          · have ha₀I' : a₀ ∉ I' := fun h ↦ ha₀ (hsub h)
            refine ⟨Finset.insert_subset_insert a₀ hsub, ?_⟩
            rw [Finset.card_insert_of_notMem ha₀J] at hcard
            rw [Finset.card_insert_of_notMem ha₀I']; omega
        · rintro ⟨hsub, hcard⟩
          by_cases ha₀I : a₀ ∈ I
          · right
            refine ⟨I.erase a₀, ⟨?_, ?_⟩, Finset.insert_erase ha₀I⟩
            · intro x hx
              have h1 := hsub (Finset.mem_of_mem_erase hx)
              exact (Finset.mem_insert.mp h1).resolve_left (Finset.ne_of_mem_erase hx)
            · rw [Finset.card_insert_of_notMem ha₀J, Finset.card_erase_of_mem ha₀I]
              have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨a₀, ha₀I⟩
              omega
          · left
            refine ⟨fun x hx ↦ (Finset.mem_insert.mp (hsub hx)).resolve_left
              (fun h ↦ ha₀I (h ▸ hx)), hcard⟩
      rw [← hunion_S, Finset.sum_union hdisj_S]
      congr 1
      rw [Finset.sum_image (by
        intro I₁ hI₁ I₂ hI₂ heq
        have h1 : a₀ ∉ I₁ := fun h ↦ ha₀ (Finset.mem_powerset.mp (Finset.mem_filter.mp hI₁).1 h)
        have h2 : a₀ ∉ I₂ := fun h ↦ ha₀ (Finset.mem_powerset.mp (Finset.mem_filter.mp hI₂).1 h)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a₀) heq)]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hu : J ∪ insert a₀ I = insert a₀ J ∪ I := by ext x; simp
      rw [hu]
    rw [hX_sdiff]
    rw [hX_inter] at h2
    calc (connectedComponentIn (X \ H) '' (X \ H)).ncard
        ≤ (connectedComponentIn X '' X).ncard +
            (connectedComponentIn (X ∩ H) '' (X ∩ H)).ncard := hsplit
      _ ≤ _ := Nat.add_le_add h1 h2
      _ = _ := hsum_eq


end Papers.arxiv_2401_05841
