module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Shirdareh Haghighi, Amir
   Mohammad Ghazanfari, Seyed Ali Reza Talebpour Shirazi Fard, "Distinguishing Polynomials of
   Graphs", arXiv:2403.19264v1, https://arxiv.org/abs/2403.19264v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19264.Defs
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Distinguishing Polynomials of Disconnected Graphs, Complete Multipartite Graphs, and Joins

Formalizes Section 3 of Shirdareh Haghighi, Ghazanfari, and Talebpour Shirazi Fard,
*Distinguishing Polynomials of Graphs* (`arXiv:2403.19264`):

* Self-union $mG$ (`disjointCopies`), its automorphism decomposition (`disjointCopiesAutEquiv`),
  Lemma 3.2 (`card_aut_disjointCopies`), Lemma 3.1 (`nonEquivDistinguishingCount_disjointCopies`),
  and Corollary 3.3 (`distinguishingPoly_disjointCopies`).
* Theorem 3.4 (`distinguishingPoly_multiDisjointUnion`): distinguishing polynomial of a disjoint
  union $\bigcup_i m_i G_i$ of mutually non-isomorphic connected graphs.
* Theorem 3.5 (`distinguishingPoly_completeMultipartiteGraph`): distinguishing polynomial of a
  complete multipartite graph with $m_i$ parts of distinct positive orders $n_i$.
* Example 3.6 (`distinguishingPoly_K23`, `distinguishingPoly_K33`, `distinguishingPoly_K222`)
  and the erratum counterexample (`erratum_example_K222_factorization_counterexample`) refuting
  the printed `(k - 2)^2` typo for $K_{2,2,2}$.
* Distinguishing polynomials of graph joins (`distinguishingPoly_join`), wheels
  (`distinguishingPoly_wheel`, `distinguishingPoly_wheel_of_four_le`), and fans
  (`distinguishingPoly_fan`, `distinguishingPoly_fan_of_four_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19264

open Polynomial SimpleGraph

variable {V W C : Type*}

/-! ### Reachability and Automorphisms of Indexed Disjoint Unions -/

private def castSnd {ι : Type*} {U : ι → Type*} {x : Σ k, U k} {j : ι}
    (h : x.1 = j) : U j :=
  h ▸ x.2

private lemma sigma_mk_castSnd_eq {ι : Type*} {U : ι → Type*} {x : Σ k, U k} {j : ι}
    (h : x.1 = j) : (⟨j, castSnd h⟩ : Σ k, U k) = x := by
  rcases x with ⟨k, w⟩; dsimp at h; subst h; rfl

private lemma castSnd_eq_of_eq {ι : Type*} {U : ι → Type*} {x : Σ k, U k} {i : ι} {u : U i}
    (h : x.1 = i) (hx : x = ⟨i, u⟩) : castSnd h = u := by
  subst hx; rfl

private lemma castSnd_const {ι V : Type*} {x : Σ _ : ι, V} {j : ι} (h : x.1 = j) :
    castSnd (U := fun _ ↦ V) h = x.2 := by
  rcases x with ⟨k, v⟩; dsimp at h; subst h; rfl

/-- Vertices in an indexed disjoint union of connected graphs are reachable from one another if
and only if they lie in the same indexed component. -/
private lemma sigmaGraph_reachable_iff {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} (hconn : ∀ i, (F i).Connected) (x y : Σ i, U i) :
    (SimpleGraph.sigmaGraph F).Reachable x y ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u v w hadj _ ih =>
      exact ((SimpleGraph.sigmaGraph_adj_iff F u v).mp hadj).1.trans ih
  · intro h
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩; dsimp at h; subst h
    obtain ⟨p⟩ := (hconn i).preconnected u v
    let hom : F i →g SimpleGraph.sigmaGraph F :=
      { toFun := fun w ↦ ⟨i, w⟩
        map_rel' := fun hadj ↦ (SimpleGraph.sigmaGraph_adj_mk_mk F _ _).mpr hadj }
    exact ⟨p.map hom⟩

/-- An automorphism of an indexed disjoint union of connected graphs maps any two vertices in the
same component into the same image component. -/
private lemma aut_sigmaGraph_fst_eq {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} (hconn : ∀ i, (F i).Connected)
    (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) {i : ι} (u v : U i) :
    (ψ ⟨i, u⟩).1 = (ψ ⟨i, v⟩).1 := by
  obtain ⟨p⟩ := (sigmaGraph_reachable_iff hconn ⟨i, u⟩ ⟨i, v⟩).mpr rfl
  exact (sigmaGraph_reachable_iff hconn _ _).mp ⟨p.map ψ.toHom⟩

/-- The permutation of component indices induced by an automorphism of an indexed disjoint union
of connected graphs. -/
private def autSigmaPerm {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} (hconn : ∀ i, (F i).Connected)
    (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) : Equiv.Perm ι where
  toFun i := (ψ ⟨i, (hconn i).nonempty.some⟩).1
  invFun j := (ψ.symm ⟨j, (hconn j).nonempty.some⟩).1
  left_inv i := by
    let x := ψ ⟨i, (hconn i).nonempty.some⟩
    have h1 := aut_sigmaGraph_fst_eq hconn ψ.symm (hconn x.1).nonempty.some x.2
    exact h1.trans (congrArg Sigma.fst (ψ.symm_apply_apply _))
  right_inv j := by
    let x := ψ.symm ⟨j, (hconn j).nonempty.some⟩
    have h1 := aut_sigmaGraph_fst_eq hconn ψ (hconn x.1).nonempty.some x.2
    exact h1.trans (congrArg Sigma.fst (ψ.apply_symm_apply _))

private lemma aut_sigmaGraph_fst_eq_perm {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} (hconn : ∀ i, (F i).Connected)
    (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) (x : Σ i, U i) :
    (ψ x).1 = autSigmaPerm hconn ψ x.1 := by
  rcases x with ⟨i, u⟩
  exact aut_sigmaGraph_fst_eq hconn ψ u (hconn i).nonempty.some

private lemma aut_sigmaGraph_symm_fst_eq_perm {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} (hconn : ∀ i, (F i).Connected)
    (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) (x : Σ i, U i) :
    (ψ.symm x).1 = (autSigmaPerm hconn ψ).symm x.1 := by
  rcases x with ⟨j, v⟩
  exact aut_sigmaGraph_fst_eq hconn ψ.symm v (hconn j).nonempty.some

/-- Restricting an automorphism of an indexed disjoint union of connected graphs to component `i`
yields an isomorphism from `F i` to `F (autSigmaPerm hconn ψ i)`. -/
private def autSigmaFiberIso {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} (hconn : ∀ i, (F i).Connected)
    (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) (i : ι) :
    F i ≃g F (autSigmaPerm hconn ψ i) where
  toFun u := castSnd (aut_sigmaGraph_fst_eq_perm hconn ψ ⟨i, u⟩)
  invFun v := castSnd
    ((aut_sigmaGraph_symm_fst_eq_perm hconn ψ ⟨autSigmaPerm hconn ψ i, v⟩).trans
      ((autSigmaPerm hconn ψ).symm_apply_apply i))
  left_inv u := by
    refine castSnd_eq_of_eq _ ?_
    rw [sigma_mk_castSnd_eq (aut_sigmaGraph_fst_eq_perm hconn ψ ⟨i, u⟩), ψ.symm_apply_apply]
  right_inv v := by
    refine castSnd_eq_of_eq _ ?_
    dsimp only
    rw [sigma_mk_castSnd_eq _, ψ.apply_symm_apply]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk]
    rw [← SimpleGraph.sigmaGraph_adj_mk_mk F,
      sigma_mk_castSnd_eq (aut_sigmaGraph_fst_eq_perm hconn ψ ⟨i, u⟩),
      sigma_mk_castSnd_eq (aut_sigmaGraph_fst_eq_perm hconn ψ ⟨i, v⟩),
      ψ.map_rel_iff, SimpleGraph.sigmaGraph_adj_mk_mk]

/-! ### Self-Union $mG$: Automorphisms and Distinguishing Polynomial -/

/-- The disjoint union $mG$ of `m` copies of a graph `G`. -/
def disjointCopies (m : ℕ) (G : SimpleGraph V) : SimpleGraph (Σ _ : Fin m, V) :=
  SimpleGraph.sigmaGraph (fun _ : Fin m ↦ G)

/-- Definitional expansion of `disjointCopies`. -/
lemma disjointCopies_def (m : ℕ) (G : SimpleGraph V) :
    disjointCopies m G = SimpleGraph.sigmaGraph (fun _ : Fin m ↦ G) := by
  unfold disjointCopies; rfl

/-- Adjacency in `disjointCopies m G` holds iff both vertices lie in the same copy and are
adjacent in `G`. -/
@[simp]
lemma disjointCopies_adj_iff (m : ℕ) (G : SimpleGraph V) (x y : Σ _ : Fin m, V) :
    (disjointCopies m G).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
  rw [disjointCopies_def, SimpleGraph.sigmaGraph_adj_mk]
  exact ⟨fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, hadj⟩,
    fun ⟨h, hadj⟩ ↦ by dsimp at h; subst h; exact ⟨rfl, hadj⟩⟩

/-- For a connected graph `G`, automorphisms of $mG$ are in canonical bijection with pairs of a
permutation of the `m` copies and an `m`-tuple of automorphisms of `G`. -/
def disjointCopiesAutEquiv (m : ℕ) {G : SimpleGraph V} (hG : G.Connected) :
    (disjointCopies m G ≃g disjointCopies m G) ≃
      Equiv.Perm (Fin m) × (Fin m → (G ≃g G)) where
  toFun ψ := (autSigmaPerm (fun _ : Fin m ↦ hG) ψ, fun i ↦ autSigmaFiberIso (fun _ ↦ hG) ψ i)
  invFun p :=
    SimpleGraph.sigmaGraphCongrIso (G := fun _ : Fin m ↦ G) (G' := fun _ : Fin m ↦ G) p.1 p.2
  left_inv ψ := by
    refine RelIso.ext fun ⟨i, v⟩ ↦ ?_
    change SimpleGraph.sigmaGraphCongrIso (G := fun _ : Fin m ↦ G) (G' := fun _ : Fin m ↦ G)
      (autSigmaPerm (fun _ ↦ hG) ψ) (fun j ↦ autSigmaFiberIso (fun _ ↦ hG) ψ j) ⟨i, v⟩ =
      ψ ⟨i, v⟩
    rw [SimpleGraph.sigmaGraphCongrIso_apply]
    exact sigma_mk_castSnd_eq (aut_sigmaGraph_fst_eq_perm (fun _ : Fin m ↦ hG) ψ ⟨i, v⟩)
  right_inv := by
    rintro ⟨π, f⟩
    apply Prod.ext
    · refine Equiv.ext fun i ↦ ?_
      change (SimpleGraph.sigmaGraphCongrIso (G := fun _ : Fin m ↦ G) (G' := fun _ : Fin m ↦ G)
        π f ⟨i, hG.nonempty.some⟩).1 = π i
      rw [SimpleGraph.sigmaGraphCongrIso_apply]
    · funext i
      refine RelIso.ext fun v ↦ ?_
      simp only [autSigmaFiberIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, castSnd_const,
        SimpleGraph.sigmaGraphCongrIso_apply]

/-- Evaluating the inverse of `disjointCopiesAutEquiv` on a vertex `⟨i, v⟩`. -/
lemma disjointCopiesAutEquiv_symm_apply (m : ℕ) {G : SimpleGraph V} (hG : G.Connected)
    (π : Equiv.Perm (Fin m)) (f : Fin m → (G ≃g G)) (i : Fin m) (v : V) :
    (disjointCopiesAutEquiv m hG).symm (π, f) ⟨i, v⟩ = ⟨π i, f i v⟩ :=
  SimpleGraph.sigmaGraphCongrIso_apply (G := fun _ : Fin m ↦ G)
    (G' := fun _ : Fin m ↦ G) π f ⟨i, v⟩

/-- For a connected finite graph `G`, $|\mathrm{Aut}(mG)| = m!\,|\mathrm{Aut}(G)|^m$. -/
theorem card_aut_disjointCopies (m : ℕ) {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    Nat.card (disjointCopies m G ≃g disjointCopies m G) =
      m.factorial * (Nat.card (G ≃g G)) ^ m := by
  have : Finite (G ≃g G) := finite_aut G
  rw [Nat.card_congr (disjointCopiesAutEquiv m hG), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m)), Fintype.card_perm, Fintype.card_fin,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]

/-- A coloring of $mG$ (for connected `G`) is distinguishing if and only if its restriction to each
copy is distinguishing and no two distinct copies receive equivalent colorings. -/
theorem isDistinguishingColoring_disjointCopies_iff (m : ℕ) {G : SimpleGraph V} (hG : G.Connected)
    (c : (Σ _ : Fin m, V) → C) :
    (disjointCopies m G).IsDistinguishingColoring c ↔
      (∀ i : Fin m, G.IsDistinguishingColoring (fun v ↦ c ⟨i, v⟩)) ∧
      Pairwise (fun i j : Fin m ↦
        ¬ ColoringEquiv G (fun v ↦ c ⟨i, v⟩) (fun v ↦ c ⟨j, v⟩)) := by
  classical
  constructor
  · intro hc
    refine ⟨fun i φ hφ ↦ ?_, fun i j hij heq ↦ ?_⟩
    · let f : Fin m → (G ≃g G) := fun k ↦ if k = i then φ else 1
      let ψ := (disjointCopiesAutEquiv m hG).symm (1, f)
      have hψ : ψ = 1 := hc ψ fun ⟨k, v⟩ ↦ by
        rw [disjointCopiesAutEquiv_symm_apply]
        by_cases hk : k = i
        · subst hk; simp [f, hφ v]
        · simp [f, hk]
      refine RelIso.ext fun v ↦ ?_
      have hv := congrArg (fun p : disjointCopies m G ≃g disjointCopies m G ↦ (p ⟨i, v⟩).2) hψ
      simpa [ψ, f, disjointCopiesAutEquiv_symm_apply] using hv
    · rw [coloringEquiv_def] at heq
      obtain ⟨φ, hφ⟩ := heq
      let π : Equiv.Perm (Fin m) := Equiv.swap i j
      let f : Fin m → (G ≃g G) := fun k ↦ if k = i then φ else if k = j then φ.symm else 1
      let ψ := (disjointCopiesAutEquiv m hG).symm (π, f)
      have hψ : ψ = 1 := hc ψ fun ⟨k, v⟩ ↦ by
        rw [disjointCopiesAutEquiv_symm_apply]
        by_cases hki : k = i
        · subst hki; simp [π, f, hφ v]
        · by_cases hkj : k = j
          · subst hkj
            simpa [π, f, hki] using (hφ (φ.symm v)).symm
          · simp [π, f, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hidx := congrArg
        (fun p : disjointCopies m G ≃g disjointCopies m G ↦ (p ⟨i, hG.nonempty.some⟩).1) hψ
      simp only [ψ, disjointCopiesAutEquiv_symm_apply, π, Equiv.swap_apply_left,
        RelIso.coe_one, id_eq] at hidx
      exact hij hidx.symm
  · rintro ⟨hdist, hpair⟩ ψ hψ
    let p := disjointCopiesAutEquiv m hG ψ
    have hψ_eq : ψ = (disjointCopiesAutEquiv m hG).symm p :=
      ((disjointCopiesAutEquiv m hG).symm_apply_apply ψ).symm
    have hπ : p.1 = 1 := by
      refine Equiv.ext fun i ↦ ?_
      change p.1 i = i
      by_contra hne
      have heq : ColoringEquiv G (fun v ↦ c ⟨i, v⟩) (fun v ↦ c ⟨p.1 i, v⟩) := by
        rw [coloringEquiv_def]
        refine ⟨p.2 i, fun v ↦ ?_⟩
        have hv := hψ ⟨i, v⟩
        rw [hψ_eq, disjointCopiesAutEquiv_symm_apply] at hv
        exact hv
      exact hpair (Ne.symm hne) heq
    have hf : ∀ i, p.2 i = 1 := fun i ↦ by
      apply hdist i (p.2 i)
      intro v
      have hv := hψ ⟨i, v⟩
      rw [hψ_eq, disjointCopiesAutEquiv_symm_apply, hπ, Equiv.Perm.coe_one, id_eq] at hv
      exact hv
    refine RelIso.ext fun ⟨i, v⟩ ↦ ?_
    rw [hψ_eq, disjointCopiesAutEquiv_symm_apply, hπ, hf i]
    rfl

/-- Evaluation of `descPochhammer ℤ m` as a finite product over `Finset.range m`. -/
private lemma descPochhammer_eval_eq_prod (m : ℕ) (x : ℤ) :
    (descPochhammer ℤ m).eval x = ∏ i ∈ Finset.range m, (x - (i : ℤ)) := by
  induction m with
  | zero => simp [descPochhammer_zero]
  | succ m ih =>
    rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast, ih,
      Finset.prod_range_succ]

/-- Local setoid of distinguishing colorings modulo `ColoringEquiv`. -/
private def localDistColoringSetoid (G : SimpleGraph V) (C : Type*) :
    Setoid {c : V → C // G.IsDistinguishingColoring c} where
  r x y := ColoringEquiv G x.1 y.1
  iseqv :=
    ⟨fun x ↦ (coloringEquiv_equivalence G C).refl x.1,
     fun h ↦ (coloringEquiv_equivalence G C).symm h,
     fun h₁ h₂ ↦ (coloringEquiv_equivalence G C).trans h₁ h₂⟩

/-- Cardinality of a fiber of the quotient map on distinguishing colorings of `G`. -/
private lemma natCard_localDistColoring_fiber (G : SimpleGraph V) (k : ℕ)
    (q : Quotient (localDistColoringSetoid G (Fin k))) :
    Nat.card {x : {c : V → Fin k // G.IsDistinguishingColoring c} //
        Quotient.mk (localDistColoringSetoid G (Fin k)) x = q} =
      Nat.card (G ≃g G) := by
  refine Quotient.inductionOn q fun x ↦ ?_
  let s := localDistColoringSetoid G (Fin k)
  let e : {y : {c : V → Fin k // G.IsDistinguishingColoring c} //
      Quotient.mk s y = Quotient.mk s x} ≃ {c' : V → Fin k // ColoringEquiv G x.1 c'} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, (coloringEquiv_equivalence G (Fin k)).symm (Quotient.exact hy)⟩
      invFun := fun ⟨c', hc'⟩ ↦
        ⟨⟨c', hc'.isDistinguishingColoring_iff.mp x.2⟩,
         Quotient.sound ((coloringEquiv_equivalence G (Fin k)).symm hc')⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, natCard_coloringEquivClass_of_isDistinguishing x.2]

/-- The quotient cardinality under `localDistColoringSetoid` equals
`nonEquivDistinguishingCount G k`. -/
private lemma natCard_localDistColoring_quotient (G : SimpleGraph V) [Finite V] (k : ℕ) :
    Nat.card (Quotient (localDistColoringSetoid G (Fin k))) =
      nonEquivDistinguishingCount G k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let s := localDistColoringSetoid G (Fin k)
  let X := {c : V → Fin k // G.IsDistinguishingColoring c}
  have : Fintype X := Fintype.ofFinite X
  have : Fintype (Quotient s) := Quotient.fintype s
  have hpos : 0 < Nat.card (G ≃g G) := by
    have : Nonempty (G ≃g G) := ⟨1⟩
    have : Finite (G ≃g G) := finite_aut G
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← (distinguishingCount_eq_sum_nonEquiv_and_Phi G k).2, distinguishingCount_eq_natCard]
  have heq : Nat.card X = Nat.card (Σ q : Quotient s, {x : X // Quotient.mk s x = q}) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨Quotient.mk s x, ⟨x, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨q, ⟨x, hx⟩⟩ ↦ by subst hx; rfl }
  rw [heq, Nat.card_eq_fintype_card (α := Quotient s),
    Nat.card_eq_fintype_card (α := Σ q : Quotient s, {x : X // Quotient.mk s x = q}),
    Fintype.card_sigma]
  have hfib : ∀ q : Quotient s,
      Fintype.card {x : X // Quotient.mk s x = q} = Nat.card (G ≃g G) := fun q ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_localDistColoring_fiber G k q
  simp [hfib]

/-- The number of distinguishing $k$-colorings of $mG$ for a connected finite graph `G` equals
$\Phi_k(G)_{(m)} \cdot |\mathrm{Aut}(G)|^m$. -/
theorem distinguishingCount_disjointCopies (m : ℕ) {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (k : ℕ) :
    distinguishingCount (disjointCopies m G) k =
      (nonEquivDistinguishingCount G k).descFactorial m * (Nat.card (G ≃g G)) ^ m := by
  classical
  let s := localDistColoringSetoid G (Fin k)
  let X := {c : V → Fin k // G.IsDistinguishingColoring c}
  let Q := Quotient s
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Q := Quotient.fintype s
  have e1 : {c : (Σ _ : Fin m, V) → Fin k // (disjointCopies m G).IsDistinguishingColoring c} ≃
      Σ q : Fin m ↪ Q, ∀ i : Fin m, {x : X // Quotient.mk s x = q i} :=
    { toFun := fun ⟨c, hc⟩ ↦
        let ⟨hdist, hpair⟩ := (isDistinguishingColoring_disjointCopies_iff m hG c).mp hc
        let f : Fin m → X := fun i ↦ ⟨fun v ↦ c ⟨i, v⟩, hdist i⟩
        have hinj : Function.Injective (fun i ↦ Quotient.mk s (f i)) := by
          intro i j hij
          by_contra hne
          exact hpair hne (Quotient.exact hij)
        ⟨⟨fun i ↦ Quotient.mk s (f i), hinj⟩, fun i ↦ ⟨f i, rfl⟩⟩
      invFun := fun ⟨q, t⟩ ↦
        ⟨fun x ↦ (t x.1).1.1 x.2,
          (isDistinguishingColoring_disjointCopies_iff m hG _).mpr
            ⟨fun i ↦ (t i).1.2, fun i j hij heq ↦ by
              have hmk : Quotient.mk s (t i).1 = Quotient.mk s (t j).1 := Quotient.sound heq
              rw [(t i).2, (t j).2] at hmk
              exact hij (q.injective hmk)⟩⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun ⟨q, t⟩ ↦ by
        refine Sigma.ext (by ext i; exact (t i).2) ?_
        refine Function.hfunext rfl fun i j hij ↦ ?_
        cases hij
        dsimp only
        refine (Subtype.heq_iff_coe_eq fun x ↦ ?_).mpr rfl
        change Quotient.mk s x = Quotient.mk s (t i).1 ↔ Quotient.mk s x = q i
        rw [(t i).2] }
  rw [distinguishingCount_eq_natCard, Nat.card_congr e1, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hfib : ∀ q : Fin m ↪ Q,
      Fintype.card (∀ i : Fin m, {x : X // Quotient.mk s x = q i}) =
        (Nat.card (G ≃g G)) ^ m := fun q ↦ by
    rw [Fintype.card_pi]
    have hterm : ∀ i : Fin m,
        Fintype.card {x : X // Quotient.mk s x = q i} = Nat.card (G ≃g G) := fun i ↦ by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_localDistColoring_fiber G k (q i)
    simp [hterm]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin]
  have hQ : Fintype.card Q = nonEquivDistinguishingCount G k := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_localDistColoring_quotient G k
  rw [hQ]

/-- For a connected finite graph `G`, $m!\,\Phi_k(mG) = \Phi_k(G)_{(m)}$. -/
theorem nonEquivDistinguishingCount_disjointCopies (m : ℕ) {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (k : ℕ) :
    m.factorial * nonEquivDistinguishingCount (disjointCopies m G) k =
      (nonEquivDistinguishingCount G k).descFactorial m := by
  have : Fintype V := Fintype.ofFinite V
  have hpos : 0 < (Nat.card (G ≃g G)) ^ m := by
    have : Nonempty (G ≃g G) := ⟨1⟩
    have : Finite (G ≃g G) := finite_aut G
    exact pow_pos Nat.card_pos m
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := (distinguishingCount_eq_sum_nonEquiv_and_Phi (disjointCopies m G) k).2
  rw [card_aut_disjointCopies m hG] at h1
  have h2 := distinguishingCount_disjointCopies m hG k
  linarith

/-- Rational form of the self-union identity:
$\Phi_k(mG) = \frac{1}{m!}\prod_{i=0}^{m-1} (\Phi_k(G) - i)$. -/
theorem nonEquivDistinguishingCount_disjointCopies_rat (m : ℕ) {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (k : ℕ) :
    (nonEquivDistinguishingCount (disjointCopies m G) k : ℚ) =
      (1 / (m.factorial : ℚ)) *
        ∏ i ∈ Finset.range m, ((nonEquivDistinguishingCount G k : ℚ) - (i : ℚ)) := by
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnat := nonEquivDistinguishingCount_disjointCopies m hG k
  have hprod : ((nonEquivDistinguishingCount G k).descFactorial m : ℚ) =
      ∏ i ∈ Finset.range m, ((nonEquivDistinguishingCount G k : ℚ) - (i : ℚ)) := by
    have hz : ((nonEquivDistinguishingCount G k).descFactorial m : ℤ) =
        ∏ i ∈ Finset.range m, ((nonEquivDistinguishingCount G k : ℤ) - (i : ℤ)) := by
      rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod]
    simpa [Int.cast_prod] using congrArg (Int.cast (R := ℚ)) hz
  have hq : (m.factorial : ℚ) * (nonEquivDistinguishingCount (disjointCopies m G) k : ℚ) =
      ∏ i ∈ Finset.range m, ((nonEquivDistinguishingCount G k : ℚ) - (i : ℚ)) := by
    rw [← hprod]
    exact_mod_cast hnat
  field_simp [hm_ne]
  linarith

/-- For a connected finite graph `G`,
$\mathfrak{D}_{mG}(X) = \prod_{i=0}^{m-1} (\mathfrak{D}_G(X) - i\,|\mathrm{Aut}(G)|)$. -/
theorem distinguishingPoly_disjointCopies (m : ℕ) {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) :
    distinguishingPoly (disjointCopies m G) =
      ∏ i ∈ Finset.range m,
        (distinguishingPoly G - Polynomial.C (i * Nat.card (G ≃g G) : ℤ)) := by
  symm
  apply eq_distinguishingPoly_of_eval_nat
  intro k
  rw [show (∏ i ∈ Finset.range m,
      (distinguishingPoly G - Polynomial.C (i * Nat.card (G ≃g G) : ℤ))).eval (k : ℤ) =
      ∏ i ∈ Finset.range m,
        ((distinguishingPoly G - Polynomial.C (i * Nat.card (G ≃g G) : ℤ)).eval (k : ℤ)) from
      map_prod (Polynomial.evalRingHom (k : ℤ)) _ _]
  simp only [eval_sub, eval_C, distinguishingPoly_eval_nat]
  have hPhi_z : (distinguishingCount G k : ℤ) =
      (nonEquivDistinguishingCount G k : ℤ) * (Nat.card (G ≃g G) : ℤ) := by
    exact_mod_cast (distinguishingCount_eq_sum_nonEquiv_and_Phi G k).2
  simp_rw [hPhi_z, ← sub_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← descPochhammer_eval_eq_prod, descPochhammer_eval_eq_descFactorial]
  exact_mod_cast (distinguishingCount_disjointCopies m hG k).symm

/-! ### General Disjoint Unions of Connected Graphs -/

/-- When every automorphism of `sigmaGraph F` preserves each component index, the automorphism
group decomposes as the direct product of component automorphism groups. -/
private def sigmaGraphAutEquivOfPreserves {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)}
    (hpres : ∀ (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) (x : Σ i, U i),
      (ψ x).1 = x.1) :
    (SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) ≃ ∀ i : ι, (F i ≃g F i) where
  toFun ψ i :=
    { toFun := fun u ↦ castSnd (hpres ψ ⟨i, u⟩)
      invFun := fun v ↦ castSnd (hpres ψ.symm ⟨i, v⟩)
      left_inv := fun u ↦ by
        refine castSnd_eq_of_eq _ ?_
        rw [sigma_mk_castSnd_eq (hpres ψ ⟨i, u⟩), ψ.symm_apply_apply]
      right_inv := fun v ↦ by
        refine castSnd_eq_of_eq _ ?_
        rw [sigma_mk_castSnd_eq (hpres ψ.symm ⟨i, v⟩), ψ.apply_symm_apply]
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.coe_fn_mk]
        rw [← SimpleGraph.sigmaGraph_adj_mk_mk F,
          sigma_mk_castSnd_eq (hpres ψ ⟨i, u⟩),
          sigma_mk_castSnd_eq (hpres ψ ⟨i, v⟩),
          ψ.map_rel_iff, SimpleGraph.sigmaGraph_adj_mk_mk] }
  invFun f := SimpleGraph.sigmaGraphCongrIso (Equiv.refl ι) f
  left_inv ψ := by
    refine RelIso.ext fun ⟨i, u⟩ ↦ ?_
    let f : ∀ j, F j ≃g F j := fun j ↦
      { toFun := fun w ↦ castSnd (hpres ψ ⟨j, w⟩)
        invFun := fun w ↦ castSnd (hpres ψ.symm ⟨j, w⟩)
        left_inv := fun w ↦ castSnd_eq_of_eq _ (by rw [sigma_mk_castSnd_eq, ψ.symm_apply_apply])
        right_inv := fun w ↦ castSnd_eq_of_eq _ (by rw [sigma_mk_castSnd_eq, ψ.apply_symm_apply])
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.coe_fn_mk]
          rw [← SimpleGraph.sigmaGraph_adj_mk_mk F, sigma_mk_castSnd_eq, sigma_mk_castSnd_eq,
            ψ.map_rel_iff, SimpleGraph.sigmaGraph_adj_mk_mk] }
    change SimpleGraph.sigmaGraphCongrIso (Equiv.refl ι) f ⟨i, u⟩ = ψ ⟨i, u⟩
    exact (SimpleGraph.sigmaGraphCongrIso_apply (Equiv.refl ι) f ⟨i, u⟩).trans
      (sigma_mk_castSnd_eq (hpres ψ ⟨i, u⟩))
  right_inv f := by
    funext i
    refine RelIso.ext fun u ↦ ?_
    simp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    exact castSnd_eq_of_eq _ (SimpleGraph.sigmaGraphCongrIso_apply (Equiv.refl ι) f ⟨i, u⟩)

private lemma sigmaGraphAutEquivOfPreserves_symm_apply {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)}
    (hpres : ∀ (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) (x : Σ i, U i),
      (ψ x).1 = x.1) (f : ∀ i, F i ≃g F i) (i : ι) (u : U i) :
    (sigmaGraphAutEquivOfPreserves hpres).symm f ⟨i, u⟩ = ⟨i, f i u⟩ :=
  SimpleGraph.sigmaGraphCongrIso_apply (Equiv.refl ι) f ⟨i, u⟩

/-- When every automorphism of `sigmaGraph F` preserves component indices, a coloring is
distinguishing if and only if its restriction to every component is distinguishing. -/
private lemma isDistinguishingColoring_sigmaGraph_of_preserves {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)}
    (hpres : ∀ (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) (x : Σ i, U i),
      (ψ x).1 = x.1) (c : (Σ i, U i) → C) :
    (SimpleGraph.sigmaGraph F).IsDistinguishingColoring c ↔
      ∀ i : ι, (F i).IsDistinguishingColoring (fun u ↦ c ⟨i, u⟩) := by
  classical
  let e := sigmaGraphAutEquivOfPreserves hpres
  constructor
  · intro hc i φ hφ
    let f : ∀ j, F j ≃g F j := fun j ↦ if h : j = i then h ▸ φ else 1
    let ψ := e.symm f
    have hψ : ψ = 1 := hc ψ fun ⟨j, u⟩ ↦ by
      rw [show ψ ⟨j, u⟩ = ⟨j, f j u⟩ from sigmaGraphAutEquivOfPreserves_symm_apply hpres f j u]
      by_cases hj : j = i
      · subst hj; simpa [f] using hφ u
      · simp [f, hj]
    have hval := congrArg (fun g ↦ e g i) hψ
    have h1 : e 1 i = 1 := RelIso.ext fun u ↦ by
      simp only [e, sigmaGraphAutEquivOfPreserves, Equiv.coe_fn_mk, RelIso.coe_fn_mk]
      exact castSnd_eq_of_eq _ rfl
    have hf : e ψ i = φ := by
      have : e ψ = f := e.apply_symm_apply f
      rw [this]; simp [f]
    rw [hf, h1] at hval
    exact hval
  · intro hdist ψ hψ
    have hf : ∀ i, e ψ i = 1 := fun i ↦ by
      apply hdist i
      intro u
      have hv := hψ ⟨i, u⟩
      have hψeq : ψ = e.symm (e ψ) := (e.symm_apply_apply ψ).symm
      rw [hψeq, sigmaGraphAutEquivOfPreserves_symm_apply] at hv
      exact hv
    have hψeq : ψ = e.symm (fun _ ↦ 1) := by
      rw [← funext hf, e.symm_apply_apply]
    refine RelIso.ext fun ⟨i, u⟩ ↦ ?_
    rw [hψeq, sigmaGraphAutEquivOfPreserves_symm_apply]
    rfl

/-- When every automorphism of `sigmaGraph F` preserves component indices, the distinguishing
polynomial factors as the product of the component distinguishing polynomials. -/
private lemma distinguishingPoly_sigmaGraph_of_preserves {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] {F : ∀ i, SimpleGraph (U i)}
    (hpres : ∀ (ψ : SimpleGraph.sigmaGraph F ≃g SimpleGraph.sigmaGraph F) (x : Σ i, U i),
      (ψ x).1 = x.1) :
    distinguishingPoly (SimpleGraph.sigmaGraph F) = ∏ i : ι, distinguishingPoly (F i) := by
  symm
  apply eq_distinguishingPoly_of_eval_nat
  intro k
  rw [show (∏ i : ι, distinguishingPoly (F i)).eval (k : ℤ) =
      ∏ i : ι, (distinguishingPoly (F i)).eval (k : ℤ) from
      map_prod (Polynomial.evalRingHom (k : ℤ)) _ _]
  simp_rw [distinguishingPoly_eval_nat]
  rw [← Nat.cast_prod]
  congr 1
  symm
  rw [distinguishingCount_eq_natCard]
  let e : {c : (Σ i, U i) → Fin k // (SimpleGraph.sigmaGraph F).IsDistinguishingColoring c} ≃
      ∀ i : ι, {c : U i → Fin k // (F i).IsDistinguishingColoring c} :=
    { toFun := fun ⟨c, hc⟩ i ↦
        ⟨fun u ↦ c ⟨i, u⟩, (isDistinguishingColoring_sigmaGraph_of_preserves hpres c).mp hc i⟩
      invFun := fun f ↦
        ⟨fun x ↦ (f x.1).1 x.2,
          (isDistinguishingColoring_sigmaGraph_of_preserves hpres _).mpr fun i ↦ (f i).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (distinguishingCount_eq_natCard (F i) k).symm

/-- The disjoint union $\bigcup_{i} m_i G_i$ of $m_i$ copies of each graph $G_i$. -/
def multiDisjointUnion {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (m : ι → ℕ) :
    SimpleGraph (Σ i : ι, Σ _ : Fin (m i), U i) :=
  SimpleGraph.sigmaGraph (fun i : ι ↦ disjointCopies (m i) (G i))

/-- Definitional expansion of `multiDisjointUnion`. -/
lemma multiDisjointUnion_def {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (m : ι → ℕ) :
    multiDisjointUnion G m = SimpleGraph.sigmaGraph (fun i : ι ↦ disjointCopies (m i) (G i)) := by
  unfold multiDisjointUnion; rfl

/-- Reassociating `multiDisjointUnion G m` into a single indexed disjoint union over
`Σ i, Fin (m i)`. -/
private def multiDisjointUnionSigmaAssocIso {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (m : ι → ℕ) :
    multiDisjointUnion G m ≃g SimpleGraph.sigmaGraph (fun p : Σ i : ι, Fin (m i) ↦ G p.1) where
  toEquiv :=
    { toFun := fun ⟨i, ⟨r, u⟩⟩ ↦ ⟨⟨i, r⟩, u⟩
      invFun := fun ⟨⟨i, r⟩, u⟩ ↦ ⟨i, ⟨r, u⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨i₁, ⟨r₁, u₁⟩⟩ ⟨i₂, ⟨r₂, u₂⟩⟩
    simp only [Equiv.coe_fn_mk, multiDisjointUnion_def,
      SimpleGraph.sigmaGraph_adj_mk, disjointCopies_adj_iff]
    constructor
    · rintro ⟨hp, hadj⟩
      rcases Sigma.mk.inj_iff.mp hp with ⟨hi, hr⟩
      subst hi; cases eq_of_heq hr; exact ⟨rfl, rfl, hadj⟩
    · rintro ⟨hi, hr, hadj⟩
      subst hi; dsimp at hr hadj; subst hr; exact ⟨rfl, hadj⟩

/-- For mutually non-isomorphic connected graphs `G i`, the distinguishing polynomial of
$\bigcup_i m_i G_i$ equals the product of $\mathfrak{D}_{m_i G_i}(X)$ and expands into the
double product $\prod_i \prod_{j=0}^{m_i-1} (\mathfrak{D}_{G_i}(X) - j\,|\mathrm{Aut}(G_i)|)$. -/
theorem distinguishingPoly_multiDisjointUnion {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (G : ∀ i, SimpleGraph (U i)) (m : ι → ℕ)
    (hconn : ∀ i, (G i).Connected)
    (hnoniso : ∀ i j, i ≠ j → IsEmpty (G i ≃g G j)) :
    distinguishingPoly (multiDisjointUnion G m) =
        ∏ i : ι, distinguishingPoly (disjointCopies (m i) (G i)) ∧
      distinguishingPoly (multiDisjointUnion G m) =
        ∏ i : ι, ∏ j ∈ Finset.range (m i),
          (distinguishingPoly (G i) - Polynomial.C (j * Nat.card (G i ≃g G i) : ℤ)) := by
  have hpres : ∀ (ψ : SimpleGraph.sigmaGraph (fun i : ι ↦ disjointCopies (m i) (G i)) ≃g
      SimpleGraph.sigmaGraph (fun i : ι ↦ disjointCopies (m i) (G i)))
      (x : Σ i : ι, Σ _ : Fin (m i), U i), (ψ x).1 = x.1 := by
    intro ψ ⟨i, ⟨r, u⟩⟩
    let e := multiDisjointUnionSigmaAssocIso G m
    let ψ' := e.symm.trans (ψ.trans e)
    have hconn' : ∀ p : Σ k : ι, Fin (m k), (G p.1).Connected := fun p ↦ hconn p.1
    let iso : G i ≃g G (autSigmaPerm hconn' ψ' ⟨i, r⟩).1 :=
      autSigmaFiberIso hconn' ψ' ⟨i, r⟩
    have hfst := aut_sigmaGraph_fst_eq_perm hconn' ψ' ⟨⟨i, r⟩, u⟩
    have heq_idx : (autSigmaPerm hconn' ψ' ⟨i, r⟩).1 = i := by
      by_contra hne
      exact (hnoniso i _ (Ne.symm hne)).false iso
    change (ψ' ⟨⟨i, r⟩, u⟩).1.1 = i
    rw [hfst, heq_idx]
  have h1 : distinguishingPoly (multiDisjointUnion G m) =
      ∏ i : ι, distinguishingPoly (disjointCopies (m i) (G i)) := by
    rw [multiDisjointUnion_def]
    exact distinguishingPoly_sigmaGraph_of_preserves hpres
  refine ⟨h1, ?_⟩
  rw [h1]
  exact Finset.prod_congr rfl fun i _ ↦ distinguishingPoly_disjointCopies (m i) (hconn i)

/-! ### Complete Multipartite Graphs and Worked Examples -/

private lemma card_aut_top (r : ℕ) :
    Nat.card ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) = r.factorial := by
  let e : ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) ≃ Equiv.Perm (Fin r) :=
    { toFun := fun φ ↦ φ.toEquiv
      invFun := fun σ ↦ { toEquiv := σ, map_rel_iff' := by simp }
      left_inv := fun _ ↦ RelIso.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma distinguishingPoly_top (r : ℕ) :
    distinguishingPoly (⊤ : SimpleGraph (Fin r)) = descPochhammer ℤ r := by
  symm
  apply eq_distinguishingPoly_of_eval_nat
  intro k
  rw [descPochhammer_eval_eq_descFactorial, distinguishingCount_eq_natCard]
  let e : {c : Fin r → Fin k // (⊤ : SimpleGraph (Fin r)).IsDistinguishingColoring c} ≃
      (Fin r ↪ Fin k) :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, (SimpleGraph.isDistinguishingColoring_top_iff c).mp hc⟩
      invFun := fun f ↦ ⟨f, (SimpleGraph.isDistinguishingColoring_top_iff f).mpr f.injective⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin]

private lemma connected_top_fin {r : ℕ} (hr : 0 < r) :
    (⊤ : SimpleGraph (Fin r)).Connected where
  preconnected u v := by
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (by simp [h])
  nonempty := Fin.pos_iff_nonempty.mp hr

/-- The complement of a complete multipartite graph with `m i` parts of size `n i` is isomorphic
to the disjoint union $\bigcup_i m_i K_{n_i}$. -/
def complCompleteMultipartiteGraphIso {ι : Type*} (n m : ι → ℕ) :
    (SimpleGraph.completeMultipartiteGraph
        (fun p : Σ i : ι, Fin (m i) ↦ Fin (n p.1)))ᶜ ≃g
      multiDisjointUnion (fun i ↦ (⊤ : SimpleGraph (Fin (n i)))) m where
  toEquiv :=
    { toFun := fun ⟨⟨i, r⟩, u⟩ ↦ ⟨i, ⟨r, u⟩⟩
      invFun := fun ⟨i, ⟨r, u⟩⟩ ↦ ⟨⟨i, r⟩, u⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨⟨i₁, r₁⟩, u₁⟩ ⟨⟨i₂, r₂⟩, u₂⟩
    simp only [Equiv.coe_fn_mk, multiDisjointUnion_def, SimpleGraph.sigmaGraph_adj_mk,
      disjointCopies_adj_iff, compl_adj, SimpleGraph.completeMultipartiteGraph, comap_adj, top_adj,
      not_not]
    constructor
    · rintro ⟨hi, hr, hu⟩
      subst hi; dsimp at hr hu; subst hr
      exact ⟨fun h ↦ hu (eq_of_heq (Sigma.mk.inj_iff.mp h).2), rfl⟩
    · rintro ⟨hne, hp⟩
      rcases Sigma.mk.inj_iff.mp hp with ⟨hi, hr⟩
      subst hi; cases eq_of_heq hr
      exact ⟨rfl, rfl, fun hu ↦ hne (by subst hu; rfl)⟩

/-- For distinct positive part sizes `n i` with multiplicities `m i`, the distinguishing polynomial
of the complete multipartite graph with `m i` parts of size `n i` is
$\prod_i \prod_{j=0}^{m_i - 1} (X_{(n_i)} - j\,n_i!)$. -/
theorem distinguishingPoly_completeMultipartiteGraph {ι : Type*} [Fintype ι]
    (n m : ι → ℕ) (hn_inj : Function.Injective n) (hn_pos : ∀ i, 0 < n i) :
    distinguishingPoly
        (SimpleGraph.completeMultipartiteGraph
          (fun p : Σ i : ι, Fin (m i) ↦ Fin (n p.1))) =
      ∏ i : ι, ∏ j ∈ Finset.range (m i),
        (descPochhammer ℤ (n i) - Polynomial.C (j * (n i).factorial : ℤ)) := by
  rw [← distinguishingPoly_compl,
    distinguishingPoly_eq_of_iso (complCompleteMultipartiteGraphIso n m)]
  have hconn : ∀ i, (⊤ : SimpleGraph (Fin (n i))).Connected := fun i ↦ connected_top_fin (hn_pos i)
  have hnoniso : ∀ i j, i ≠ j →
      IsEmpty ((⊤ : SimpleGraph (Fin (n i))) ≃g (⊤ : SimpleGraph (Fin (n j)))) := by
    intro i j hij
    refine ⟨fun e ↦ hij (hn_inj ?_)⟩
    simpa [Fintype.card_fin] using Fintype.card_congr e.toEquiv
  rw [(distinguishingPoly_multiDisjointUnion _ m hconn hnoniso).2]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [distinguishingPoly_top, card_aut_top]

/-- Distinguishing polynomial of a complete equipartite graph with `m` parts of size `r > 0`. -/
private lemma distinguishingPoly_equipartite (m r : ℕ) (hr : 0 < r) :
    distinguishingPoly (SimpleGraph.completeMultipartiteGraph (fun _ : Fin m ↦ Fin r)) =
      ∏ j ∈ Finset.range m, (descPochhammer ℤ r - Polynomial.C (j * r.factorial : ℤ)) := by
  let n : Fin 1 → ℕ := fun _ ↦ r
  let mm : Fin 1 → ℕ := fun _ ↦ m
  have e : SimpleGraph.completeMultipartiteGraph (fun _ : Fin m ↦ Fin r) ≃g
      SimpleGraph.completeMultipartiteGraph
        (fun p : Σ i : Fin 1, Fin (mm i) ↦ Fin (n p.1)) :=
    { toEquiv :=
        { toFun := fun ⟨k, u⟩ ↦ ⟨⟨0, k⟩, u⟩
          invFun := fun ⟨⟨_, k⟩, u⟩ ↦ ⟨k, u⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨i, _⟩, _⟩ ↦ by fin_cases i; rfl }
      map_rel_iff' := by
        rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩
        simp [SimpleGraph.completeMultipartiteGraph] }
  rw [distinguishingPoly_eq_of_iso e,
    distinguishingPoly_completeMultipartiteGraph n mm (fun i j _ ↦ Subsingleton.elim i j)
      (fun _ ↦ hr), Fin.prod_univ_one]

/-- Distinguishing polynomial of the complete bipartite graph $K_{2,3}$. -/
theorem distinguishingPoly_K23 :
    let K23 := SimpleGraph.completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (![2, 3] i))
    distinguishingPoly K23 = X ^ 2 * (X - 1) ^ 2 * (X - 2) ∧
    distinguishingPoly K23 = X ^ 5 - 4 * X ^ 4 + 5 * X ^ 3 - 2 * X ^ 2 := by
  intro K23
  let n : Fin 2 → ℕ := ![2, 3]
  let m : Fin 2 → ℕ := ![1, 1]
  have e : K23 ≃g SimpleGraph.completeMultipartiteGraph
      (fun p : Σ i : Fin 2, Fin (m i) ↦ Fin (n p.1)) :=
    { toEquiv :=
        { toFun := fun ⟨i, u⟩ ↦ ⟨⟨i, ⟨0, by fin_cases i <;> decide⟩⟩, u⟩
          invFun := fun ⟨⟨i, _⟩, u⟩ ↦ ⟨i, u⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨i, r⟩, _⟩ ↦ by fin_cases i <;> fin_cases r <;> rfl }
      map_rel_iff' := by
        rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
        simp only [Equiv.coe_fn_mk, K23, SimpleGraph.completeMultipartiteGraph, comap_adj, top_adj]
        fin_cases i₁ <;> fin_cases i₂ <;> simp }
  have h := distinguishingPoly_completeMultipartiteGraph n m
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp [n] at hij ⊢)
    (by intro i; fin_cases i <;> decide)
  rw [distinguishingPoly_eq_of_iso e, h]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Finset.prod_range_one, Nat.cast_zero, zero_mul, map_zero, sub_zero,
    descPochhammer_succ_right, descPochhammer_zero, one_mul, n, m]
  constructor <;> ring

/-- Distinguishing polynomial of the complete bipartite graph $K_{3,3}$. -/
theorem distinguishingPoly_K33 :
    let K33 := SimpleGraph.completeMultipartiteGraph (fun _ : Fin 2 ↦ Fin 3)
    distinguishingPoly K33 = X * (X - 1) * (X - 2) * (X - 3) * (X ^ 2 + 2) ∧
    distinguishingPoly K33 =
      X ^ 6 - 6 * X ^ 5 + 13 * X ^ 4 - 18 * X ^ 3 + 22 * X ^ 2 - 12 * X := by
  intro K33
  rw [distinguishingPoly_equipartite 2 3 (by decide)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial,
    descPochhammer_succ_right, descPochhammer_zero]
  norm_num
  constructor <;> ring

/-- Distinguishing polynomial of the complete tripartite graph $K_{2,2,2}$. -/
theorem distinguishingPoly_K222 :
    let K222 := SimpleGraph.completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 2)
    distinguishingPoly K222 = X * (X - 1) * (X - 2) * (X + 1) * (X ^ 2 - X - 4) ∧
    distinguishingPoly K222 =
      X ^ 6 - 3 * X ^ 5 - 3 * X ^ 4 + 11 * X ^ 3 + 2 * X ^ 2 - 8 * X := by
  intro K222
  rw [distinguishingPoly_equipartite 3 2 (by decide)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial,
    descPochhammer_succ_right, descPochhammer_zero]
  norm_num
  constructor <;> ring

/-- Counterexample refuting the printed squared factor $(k - 2)^2$ in the factorization of
$\mathfrak{D}_k(K_{2,2,2})$: evaluating at $k = 4$ gives $960 \neq 1920$, and the printed
product has degree $7 \neq 6$. -/
theorem erratum_example_K222_factorization_counterexample :
    let K222 := SimpleGraph.completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 2)
    let printed : Polynomial ℤ :=
      X * (X - 1) * (X - 2) ^ 2 * (X + 1) * (X ^ 2 - X - 4)
    (distinguishingPoly K222).eval 4 ≠ printed.eval 4 ∧
      distinguishingPoly K222 ≠ printed := by
  intro K222 printed
  have heval : (distinguishingPoly K222).eval 4 ≠ printed.eval 4 := by
    rw [distinguishingPoly_K222.1]
    simp only [printed, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
    norm_num
  exact ⟨heval, fun h ↦ heval (congrArg (fun p ↦ p.eval 4) h)⟩

/-! ### Joins, Wheels, and Fans -/

/-- The distinguishing polynomial of the join of two graphs equals the distinguishing polynomial
of the disjoint union of their complements. -/
theorem distinguishingPoly_join [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    distinguishingPoly (G.join H) = distinguishingPoly (Gᶜ ⊕g Hᶜ) := by
  rw [← distinguishingPoly_compl (G.join H), SimpleGraph.compl_join_eq_sum_compl]

/-- If a finite graph `G` has no universal vertex (every vertex has a distinct non-neighbor),
then joining `G` with a single vertex multiplies its distinguishing polynomial by `X`. -/
theorem distinguishingPoly_join_top_unit_of_no_universal [Fintype V]
    (G : SimpleGraph V) (hno : ∀ v : V, ∃ w : V, v ≠ w ∧ ¬ G.Adj v w) :
    distinguishingPoly (G.join (⊤ : SimpleGraph Unit)) = X * distinguishingPoly G := by
  rw [distinguishingPoly_join]
  let S := Gᶜ ⊕g (⊤ : SimpleGraph Unit)ᶜ
  have hfix : ∀ (ψ : S ≃g S) (u : Unit), ψ (Sum.inr u) = Sum.inr () := by
    intro ψ u
    cases h : ψ (Sum.inr u) with
    | inr u' => rfl
    | inl v =>
      obtain ⟨w, hvw, hnotadj⟩ := hno v
      have hadj : S.Adj (Sum.inl v) (Sum.inl w) := by
        simpa [S] using And.intro hvw hnotadj
      rw [← h] at hadj
      have hadj' : S.Adj (Sum.inr u) (ψ.symm (Sum.inl w)) := by
        have hmap := (ψ.map_rel_iff (a := Sum.inr u) (b := ψ.symm (Sum.inl w))).mp
        rw [ψ.apply_symm_apply] at hmap
        exact hmap hadj
      cases hy : ψ.symm (Sum.inl w) with
      | inl z => rw [hy] at hadj'; simp [S] at hadj'
      | inr z => rw [hy] at hadj'; simp [S] at hadj'
  have hdist : ∀ (k : ℕ) (c : V ⊕ Unit → Fin k),
      S.IsDistinguishingColoring c ↔ Gᶜ.IsDistinguishingColoring (fun v ↦ c (Sum.inl v)) := by
    intro k c
    constructor
    · intro hc φ hφ
      let ψ : S ≃g S := SimpleGraph.Iso.sumCongr φ (RelIso.refl _)
      have hψ : ψ = 1 := hc ψ fun x ↦ by
        cases x with
        | inl v => exact hφ v
        | inr u => rfl
      refine RelIso.ext fun v ↦ ?_
      have hv := congrArg (fun p : S ≃g S ↦ p (Sum.inl v)) hψ
      exact Sum.inl.inj hv
    · intro hc ψ hψ
      have hinl : ∀ v : V, ∃ v' : V, ψ (Sum.inl v) = Sum.inl v' := fun v ↦ by
        cases h : ψ (Sum.inl v) with
        | inl v' => exact ⟨v', rfl⟩
        | inr u =>
          have h1 : ψ (Sum.inr ()) = Sum.inr () := hfix ψ ()
          have hinj := ψ.injective (h.trans (by cases u; exact h1.symm))
          exact absurd hinj (by simp)
      have hinl_symm : ∀ v : V, ∃ v' : V, ψ.symm (Sum.inl v) = Sum.inl v' := fun v ↦ by
        cases h : ψ.symm (Sum.inl v) with
        | inl v' => exact ⟨v', rfl⟩
        | inr u =>
          have h1 : ψ.symm (Sum.inr ()) = Sum.inr () := hfix ψ.symm ()
          have hinj := ψ.symm.injective (h.trans (by cases u; exact h1.symm))
          exact absurd hinj (by simp)
      let φ : Gᶜ ≃g Gᶜ :=
        { toFun := fun v ↦ (hinl v).choose
          invFun := fun v ↦ (hinl_symm v).choose
          left_inv := fun v ↦ by
            have h1 := (hinl v).choose_spec
            have h2 := (hinl_symm (hinl v).choose).choose_spec
            have h3 : (Sum.inl v : V ⊕ Unit) = Sum.inl (hinl_symm (hinl v).choose).choose := by
              calc (Sum.inl v : V ⊕ Unit) = ψ.symm (ψ (Sum.inl v)) := (ψ.symm_apply_apply _).symm
                _ = ψ.symm (Sum.inl (hinl v).choose) := congrArg ψ.symm h1
                _ = Sum.inl (hinl_symm (hinl v).choose).choose := h2
            exact (Sum.inl.inj h3).symm
          right_inv := fun v ↦ by
            have h1 := (hinl_symm v).choose_spec
            have h2 := (hinl (hinl_symm v).choose).choose_spec
            have h3 : (Sum.inl v : V ⊕ Unit) = Sum.inl (hinl (hinl_symm v).choose).choose := by
              calc (Sum.inl v : V ⊕ Unit) = ψ (ψ.symm (Sum.inl v)) := (ψ.apply_symm_apply _).symm
                _ = ψ (Sum.inl (hinl_symm v).choose) := congrArg ψ h1
                _ = Sum.inl (hinl (hinl_symm v).choose).choose := h2
            exact (Sum.inl.inj h3).symm
          map_rel_iff' := fun {a b} ↦ by
            have ha := (hinl a).choose_spec
            have hb := (hinl b).choose_spec
            change Gᶜ.Adj (hinl a).choose (hinl b).choose ↔ Gᶜ.Adj a b
            have hrel := ψ.map_rel_iff (a := Sum.inl a) (b := Sum.inl b)
            rw [ha, hb] at hrel
            simpa [S] using hrel }
      have hφ : φ = 1 := hc φ fun v ↦ by
        have h1 := (hinl v).choose_spec
        have h2 := hψ (Sum.inl v)
        rw [h1] at h2
        exact h2
      refine RelIso.ext fun x ↦ ?_
      cases x with
      | inl v =>
        rw [(hinl v).choose_spec]
        have hv : (hinl v).choose = v := congrArg (fun g : Gᶜ ≃g Gᶜ ↦ g v) hφ
        rw [hv]; rfl
      | inr u =>
        cases u
        exact hfix ψ ()
  symm
  apply eq_distinguishingPoly_of_eval_nat
  intro k
  rw [eval_mul, eval_X, distinguishingPoly_eval_nat, ← distinguishingCount_compl G k,
    distinguishingCount_eq_natCard, distinguishingCount_eq_natCard]
  let e : {c : V ⊕ Unit → Fin k // S.IsDistinguishingColoring c} ≃
      Fin k × {c : V → Fin k // Gᶜ.IsDistinguishingColoring c} :=
    { toFun := fun ⟨c, hc⟩ ↦ (c (Sum.inr ()), ⟨fun v ↦ c (Sum.inl v), (hdist k c).mp hc⟩)
      invFun := fun ⟨col, ⟨c, hc⟩⟩ ↦
        ⟨Sum.elim c (fun _ ↦ col), (hdist k _).mpr hc⟩
      left_inv := fun ⟨c, _⟩ ↦ by
        apply Subtype.ext; funext x; cases x with
        | inl _ => rfl
        | inr u => cases u; rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]
  push_cast
  rfl

/-- The distinguishing polynomial of the wheel $W_n = C_n \vee K_1$ equals that of
$C_n^c \cup K_1$. -/
theorem distinguishingPoly_wheel (n : ℕ) :
    distinguishingPoly ((cycleGraph n).join (⊤ : SimpleGraph Unit)) =
      distinguishingPoly ((cycleGraph n)ᶜ ⊕g (⊤ : SimpleGraph Unit)ᶜ) :=
  distinguishingPoly_join (cycleGraph n) (⊤ : SimpleGraph Unit)

/-- For $n \ge 4$, the distinguishing polynomial of the wheel $W_n = C_n \vee K_1$ is
$X \cdot \mathfrak{D}_{C_n}(X)$. -/
theorem distinguishingPoly_wheel_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    distinguishingPoly ((cycleGraph n).join (⊤ : SimpleGraph Unit)) =
      X * distinguishingPoly (cycleGraph n) := by
  apply distinguishingPoly_join_top_unit_of_no_universal
  intro v
  have : NeZero n := ⟨by omega⟩
  refine ⟨v + ⟨2, by omega⟩, ?_, ?_⟩
  · intro heq
    have h2 : (⟨2, by omega⟩ : Fin n) = 0 := by
      have := congrArg (fun x ↦ x - v) heq
      simpa using this.symm
    have hval := congrArg Fin.val h2
    simp at hval
  · rw [SimpleGraph.cycleGraph_adj']
    rintro (h1 | h2)
    · have : (v - (v + ⟨2, by omega⟩)).val = n - 2 := by
        have hsub : v - (v + ⟨2, by omega⟩) = - (⟨2, by omega⟩ : Fin n) := by abel
        rw [hsub, Fin.val_neg]
        simp
      omega
    · have : ((v + ⟨2, by omega⟩) - v).val = 2 := by
        have hsub : (v + ⟨2, by omega⟩) - v = ⟨2, by omega⟩ := by abel
        rw [hsub]
      omega

/-- The distinguishing polynomial of the fan $F_n = P_n \vee K_1$ equals that of
$P_n^c \cup K_1$. -/
theorem distinguishingPoly_fan (n : ℕ) :
    distinguishingPoly ((pathGraph n).join (⊤ : SimpleGraph Unit)) =
      distinguishingPoly ((pathGraph n)ᶜ ⊕g (⊤ : SimpleGraph Unit)ᶜ) :=
  distinguishingPoly_join (pathGraph n) (⊤ : SimpleGraph Unit)

/-- For $n \ge 4$, the distinguishing polynomial of the fan $F_n = P_n \vee K_1$ is
$X \cdot \mathfrak{D}_{P_n}(X)$. -/
theorem distinguishingPoly_fan_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    distinguishingPoly ((pathGraph n).join (⊤ : SimpleGraph Unit)) =
      X * distinguishingPoly (pathGraph n) := by
  apply distinguishingPoly_join_top_unit_of_no_universal
  intro v
  by_cases hv : 2 ≤ v.val
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · simp [SimpleGraph.pathGraph_adj]; omega
  · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · simp [SimpleGraph.pathGraph_adj]; omega

end Papers.arxiv_2403_19264

end
