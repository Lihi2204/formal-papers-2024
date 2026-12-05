module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10557.Defs
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.FinEquiv

/-!
# Classical Graph Families Realized as $H_m$-Joins

Formalization of Subsection 2.2 (`\label{Otherfamilies}`, L392–433) of R. Ganeshbabu and
G. Arunkumar, *"On the spectrum of generalized $H$-join operation constrained by indexing maps
-- I"* (`arXiv:2402.10557`), realizing five graph families as `hmJoin`:
1. Cartesian products `boxProd_hmJoin_iso_left` / `_right` (ladders, grids, prisms, books, stacked
   books, hypercubes, generalized books, generalized ladders).
2. Generalized Petersen graphs `P(n, k)` via `[peter]` Lemma 2.1 (`generalizedPetersen_outer_iso`,
   `generalizedPetersen_inner_iso`, `generalizedPetersen_hmJoin_iso`).
3. Wheel graphs `wheelGraph_hmJoin_iso` and generalized helm graphs `genHelmGraph` with repaired
   `(K_2)_{n+2}`-join `genHelmGraph_hmJoin_iso` (`main.tex` L421 falsely claims `(K_2)_3`).
4. Generalized web graphs `genWebGraph` on `(t + 1)n + 1` vertices (`card_genWebGraph_eq`) with
   repaired `(P_{t+1})_{n+1}`-join `genWebGraph_hmJoin_iso` (`main.tex` L427).
5. Bridge joins `bridgeJoin_hmJoin_iso`, `lollipopGraph`, and `tadpoleGraph` as `(K_2)_3`-joins.
-/

public section

namespace Papers.arxiv_2402_10557

open SimpleGraph

/-! ### 0. Shared Two-Component Block Infrastructure -/

section TwoBlock
universe u
/-- Vertex type family for a 2-component `hmJoin` indexed by `Fin 2`. -/
abbrev twoBlockV (V₁ V₂ : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => V₁ | ⟨_ + 1, _⟩ => V₂

/-- Equivalence identifying `V₁ ⊕ V₂` with `Σ i : Fin 2, twoBlockV V₁ V₂ i`. -/
def twoBlockVEquiv (V₁ V₂ : Type u) : V₁ ⊕ V₂ ≃ Σ i : Fin 2, twoBlockV V₁ V₂ i where
  toFun | .inl v => ⟨0, v⟩ | .inr w => ⟨1, w⟩
  invFun | ⟨⟨0, _⟩, v⟩ => .inl v | ⟨⟨_ + 1, _⟩, w⟩ => .inr w
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv x := by rcases x with ⟨⟨i, _⟩, _⟩; interval_cases i <;> rfl

@[simp] theorem twoBlockVEquiv_apply_inl {V₁ V₂ : Type u} (v : V₁) :
    twoBlockVEquiv V₁ V₂ (.inl v) = ⟨0, v⟩ := by rfl
@[simp] theorem twoBlockVEquiv_apply_inr {V₁ V₂ : Type u} (w : V₂) :
    twoBlockVEquiv V₁ V₂ (.inr w) = ⟨1, w⟩ := by rfl

/-- Graph family for a 2-component `hmJoin` built from `G₁` and `G₂`. -/
def twoBlockGraph {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ∀ i : Fin 2, SimpleGraph (twoBlockV V₁ V₂ i)
  | ⟨0, _⟩ => G₁ | ⟨_ + 1, _⟩ => G₂

/-- Indexing map family for a 2-component `hmJoin` built from `I₁` and `I₂`. -/
def twoBlockIndex {V₁ V₂ : Type u} {κ : Type*} (I₁ : V₁ → κ) (I₂ : V₂ → κ) :
    ∀ i : Fin 2, twoBlockV V₁ V₂ i → κ
  | ⟨0, _⟩ => I₁ | ⟨_ + 1, _⟩ => I₂

/-- `Fintype` instance for `twoBlockV V₁ V₂ i`. -/
instance instFintypeTwoBlockV (V₁ V₂ : Type u) [Fintype V₁] [Fintype V₂] :
    ∀ i : Fin 2, Fintype (twoBlockV V₁ V₂ i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype V₁) | ⟨_ + 1, _⟩ => inferInstanceAs (Fintype V₂)
/-- `DecidableEq` instance for `twoBlockV V₁ V₂ i`. -/
instance instDecidableEqTwoBlockV (V₁ V₂ : Type u) [DecidableEq V₁] [DecidableEq V₂] :
    ∀ i : Fin 2, DecidableEq (twoBlockV V₁ V₂ i)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq V₁) | ⟨_ + 1, _⟩ => inferInstanceAs (DecidableEq V₂)
/-- Decidable adjacency instance for `twoBlockGraph G₁ G₂ i`. -/
instance instDecidableRelTwoBlockGraphAdj {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    ∀ i : Fin 2, DecidableRel (twoBlockGraph G₁ G₂ i).Adj
  | ⟨0, _⟩ => inferInstanceAs (DecidableRel G₁.Adj)
  | ⟨_ + 1, _⟩ => inferInstanceAs (DecidableRel G₂.Adj)

@[simp] theorem twoBlockGraph_adj_zero {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u v : V₁) : (twoBlockGraph G₁ G₂ 0).Adj u v ↔ G₁.Adj u v := by rfl
@[simp] theorem twoBlockGraph_adj_one {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u v : V₂) : (twoBlockGraph G₁ G₂ 1).Adj u v ↔ G₂.Adj u v := by rfl
@[simp] theorem twoBlockIndex_apply_zero {V₁ V₂ : Type u} {κ : Type*} (I₁ : V₁ → κ)
    (I₂ : V₂ → κ) (v : V₁) : twoBlockIndex I₁ I₂ 0 v = I₁ v := by rfl
@[simp] theorem twoBlockIndex_apply_one {V₁ V₂ : Type u} {κ : Type*} (I₁ : V₁ → κ)
    (I₂ : V₂ → κ) (w : V₂) : twoBlockIndex I₁ I₂ 1 w = I₂ w := by rfl

private theorem hmJoin_twoBlock_adj {V₁ V₂ : Type u} {κ : Type*} (H : SimpleGraph (Fin 2))
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (I₁ : V₁ → κ) (I₂ : V₂ → κ) (x y : V₁ ⊕ V₂) :
    (hmJoin H (twoBlockGraph G₁ G₂) (twoBlockIndex I₁ I₂)).Adj
        (twoBlockVEquiv V₁ V₂ x) (twoBlockVEquiv V₁ V₂ y) ↔
      match x, y with
      | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂ | .inl u, .inr v => H.Adj 0 1 ∧ I₁ u = I₂ v
      | .inr v, .inl u => H.Adj 1 0 ∧ I₂ v = I₁ u | .inr v₁, .inr v₂ => G₂.Adj v₁ v₂ := by
  rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂ <;>
    simp [twoBlockVEquiv_apply_inl, twoBlockVEquiv_apply_inr, hmJoin_adj_iff,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, IsEmpty.exists_iff]
end TwoBlock

/-! ### 1. Cartesian Product of Graphs (Subsection 2.2, Item 1) -/

section CartesianProduct
variable {V₁ V₂ : Type*}
/-- Realization of `A₁ □ A₂` as the `(A₁)_{n₂}`-join of `V₁`-indexed copies of `A₂` with
identity indexing maps `fun _ v ↦ v` (Subsection 2.2, Item 1). -/
def boxProd_hmJoin_iso_left (A₁ : SimpleGraph V₁) (A₂ : SimpleGraph V₂) :
    A₁ □ A₂ ≃g hmJoin A₁ (fun _ : V₁ ↦ A₂) (fun _ v ↦ v) where
  toEquiv := (Equiv.sigmaEquivProd V₁ V₂).symm
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, v₁⟩; rcases y with ⟨u₂, v₂⟩
    by_cases hu : u₁ = u₂
    · subst hu; simp [boxProd_adj]
    · simp [hmJoin_adj_mk_of_ne hu, boxProd_adj, hu]

@[simp] theorem boxProd_hmJoin_iso_left_apply (A₁ : SimpleGraph V₁) (A₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : boxProd_hmJoin_iso_left A₁ A₂ (u, v) = ⟨u, v⟩ := by rfl
@[simp] theorem boxProd_hmJoin_iso_left_symm_apply (A₁ : SimpleGraph V₁) (A₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : (boxProd_hmJoin_iso_left A₁ A₂).symm ⟨u, v⟩ = (u, v) := by rfl

/-- Realization of `A₁ □ A₂` as the `(A₂)_{n₁}`-join of `V₂`-indexed copies of `A₁` with
identity indexing maps `fun _ u ↦ u` (Subsection 2.2, Item 1). -/
def boxProd_hmJoin_iso_right (A₁ : SimpleGraph V₁) (A₂ : SimpleGraph V₂) :
    A₁ □ A₂ ≃g hmJoin A₂ (fun _ : V₂ ↦ A₁) (fun _ u ↦ u) :=
  (SimpleGraph.boxProdComm (G := A₁) (H := A₂)).trans (boxProd_hmJoin_iso_left A₂ A₁)

@[simp] theorem boxProd_hmJoin_iso_right_apply (A₁ : SimpleGraph V₁) (A₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : boxProd_hmJoin_iso_right A₁ A₂ (u, v) = ⟨v, u⟩ := by
  simp [boxProd_hmJoin_iso_right]
@[simp] theorem boxProd_hmJoin_iso_right_symm_apply (A₁ : SimpleGraph V₁) (A₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : (boxProd_hmJoin_iso_right A₁ A₂).symm ⟨v, u⟩ = (u, v) := by
  simp [boxProd_hmJoin_iso_right]

private def hypercubeOneIsoPathTwo : hypercubeGraph 1 ≃g pathGraph 2 where
  toFun x := if x 0 then 1 else 0
  invFun i _ := decide (i = 1)
  left_inv x := by ext j; rw [Fin.eq_zero j]; dsimp; cases x 0 <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rw [show x = fun _ ↦ x 0 from funext fun j ↦ by fin_cases j; rfl,
      show y = fun _ ↦ y 0 from funext fun j ↦ by fin_cases j; rfl, hypercubeGraph_adj]
    cases x 0 <;> cases y 0 <;> decide

/-- Ladder graph `pathGraph n □ pathGraph 2` as a `(pathGraph n)_2`-join (`main.tex` L409). -/
def ladder_hmJoin_iso (n : ℕ) : pathGraph n □ pathGraph 2 ≃g
    hmJoin (pathGraph n) (fun _ ↦ pathGraph 2) (fun _ v ↦ v) := boxProd_hmJoin_iso_left _ _
/-- Planar grid `pathGraph n □ pathGraph m` as a `(pathGraph n)_m`-join (`main.tex` L409). -/
def planarGrid_hmJoin_iso (n m : ℕ) : pathGraph n □ pathGraph m ≃g
    hmJoin (pathGraph n) (fun _ ↦ pathGraph m) (fun _ v ↦ v) := boxProd_hmJoin_iso_left _ _
/-- Torus/prism `cycleGraph n □ cycleGraph m` as a `(cycleGraph n)_m`-join (`main.tex` L409). -/
def prism_hmJoin_iso (n m : ℕ) : cycleGraph n □ cycleGraph m ≃g
    hmJoin (cycleGraph n) (fun _ ↦ cycleGraph m) (fun _ v ↦ v) := boxProd_hmJoin_iso_left _ _
/-- Book graph `starGraph (0 : Fin n) □ pathGraph 2` as an $H_m$-join (`main.tex` L409). -/
def book_hmJoin_iso (n : ℕ) [NeZero n] : starGraph (0 : Fin n) □ pathGraph 2 ≃g
    hmJoin (starGraph (0 : Fin n)) (fun _ ↦ pathGraph 2) (fun _ v ↦ v) :=
  boxProd_hmJoin_iso_left _ _
/-- Stacked book graph `starGraph (0 : Fin n) □ pathGraph m` as an $H_m$-join (`main.tex` L409). -/
def stackedBook_hmJoin_iso (n m : ℕ) [NeZero n] : starGraph (0 : Fin n) □ pathGraph m ≃g
    hmJoin (starGraph (0 : Fin n)) (fun _ ↦ pathGraph m) (fun _ v ↦ v) :=
  boxProd_hmJoin_iso_left _ _
/-- Hypercube `hypercubeGraph (m + n)` as a `(hypercubeGraph m)_{2^n}`-join. -/
def hypercubeAdd_hmJoin_iso (m n : ℕ) : hypercubeGraph (m + n) ≃g
    hmJoin (hypercubeGraph m) (fun _ ↦ hypercubeGraph n) (fun _ v ↦ v) :=
  (hypercubeGraphAddIsoBoxProd m n).trans (boxProd_hmJoin_iso_left _ _)
/-- Hypercube `hypercubeGraph (n + 1)` as a `(hypercubeGraph n)_2`-join of `pathGraph 2`. -/
def hypercubeSucc_hmJoin_iso (n : ℕ) : hypercubeGraph (n + 1) ≃g
    hmJoin (hypercubeGraph n) (fun _ ↦ pathGraph 2) (fun _ v ↦ v) :=
  (hypercubeGraphAddIsoBoxProd n 1).trans ((RelIso.mk
    (Equiv.prodCongr (Equiv.refl _) hypercubeOneIsoPathTwo.toEquiv) fun {x y} ↦ by
      simp [Equiv.prodCongr_apply, boxProd_adj, hypercubeOneIsoPathTwo.map_rel_iff,
        hypercubeOneIsoPathTwo.injective.eq_iff]).trans (boxProd_hmJoin_iso_left _ _))
/-- Generalized book `starGraph (0 : Fin (2 * n)) □ hypercubeGraph m` as an $H_m$-join. -/
def genBook_hmJoin_iso (n m : ℕ) [NeZero n] : starGraph (0 : Fin (2 * n)) □ hypercubeGraph m ≃g
    hmJoin (starGraph (0 : Fin (2 * n))) (fun _ ↦ hypercubeGraph m) (fun _ v ↦ v) :=
  boxProd_hmJoin_iso_left _ _
/-- Generalized ladder `pathGraph (2 * m + 1) □ hypercubeGraph n` as an $H_m$-join. -/
def genLadder_hmJoin_iso (m n : ℕ) : pathGraph (2 * m + 1) □ hypercubeGraph n ≃g
    hmJoin (pathGraph (2 * m + 1)) (fun _ ↦ hypercubeGraph n) (fun _ v ↦ v) :=
  boxProd_hmJoin_iso_left _ _
end CartesianProduct

/-! ### 2. Generalized Petersen Graph $P(n, k)$ (Subsection 2.2, Item 2; `[peter]` Lemma 2.1) -/

section GeneralizedPetersen
private theorem cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i ≠ j ∧ (j = i + 1 ∨ i = j + 1) := by
  have h1 : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have h10 : (1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [h1, Fin.val_zero] at hv; exact one_ne_zero hv
  rw [cycleGraph_adj']
  refine ⟨fun h ↦ h.elim (fun h ↦ ?_) (fun h ↦ ?_), fun ⟨_, h⟩ ↦ ?_⟩
  · have e : i = j + 1 := (eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))).trans (add_comm 1 j)
    exact ⟨fun he ↦ h10 (by simpa [he] using e.symm), Or.inr e⟩
  · have e : j = i + 1 := (eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))).trans (add_comm 1 i)
    exact ⟨fun he ↦ h10 (by simpa [he] using e.symm), Or.inl e⟩
  · rcases h with rfl | rfl <;> [right; left] <;> (rw [add_sub_cancel_left]; exact h1)

private theorem outer_zmod_adj_iff {n k : ℕ} [NeZero n] (i j : Fin n) :
    (generalizedPetersenGraph n k).Adj (.inl (ZMod.finEquiv n i)) (.inl (ZMod.finEquiv n j)) ↔
      (cycleGraph n).Adj i j := by
  rw [generalizedPetersenGraph_adj_inl_inl]
  by_cases hn1 : n = 1
  · subst hn1; cases Subsingleton.elim i j; simp
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    have hadd (a b : Fin n) : (ZMod.finEquiv n a = ZMod.finEquiv n b + 1) ↔ a = b + 1 := by
      rw [← map_one (ZMod.finEquiv n), ← map_add, (ZMod.finEquiv n).injective.eq_iff]
    rw [cycleGraph_adj_iff_add_one hn2]
    simp only [ne_eq, (ZMod.finEquiv n).injective.eq_iff, hadd j i, hadd i j]

/-- Outer cycle isomorphism (`[peter]` Lemma 2.1): induced subgraph on `Set.range Sum.inl`. -/
def generalizedPetersen_outer_iso (n k : ℕ) (hn : 1 ≤ n) :
    (generalizedPetersenGraph n k).induce (Set.range Sum.inl) ≃g cycleGraph n :=
  have : NeZero n := ⟨by omega⟩
  { toFun := fun x ↦ (ZMod.finEquiv n).symm (match x.1 with | .inl z => z | .inr _ => 0)
    invFun := fun i ↦ ⟨.inl (ZMod.finEquiv n i), ZMod.finEquiv n i, rfl⟩
    left_inv := fun ⟨_, _, rfl⟩ ↦ by simp
    right_inv := (ZMod.finEquiv n).symm_apply_apply
    map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨_, a, rfl⟩; rcases y with ⟨_, b, rfl⟩
      change (cycleGraph n).Adj ((ZMod.finEquiv n).symm a) ((ZMod.finEquiv n).symm b) ↔ _
      simpa using (outer_zmod_adj_iff (k := k) ((ZMod.finEquiv n).symm a)
        ((ZMod.finEquiv n).symm b)).symm }

@[simp] theorem generalizedPetersen_outer_iso_symm_apply (n k : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    ((generalizedPetersen_outer_iso n k hn).symm i : ZMod n ⊕ ZMod n) = .inl (i.val : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  change Sum.inl (ZMod.finEquiv n i) = Sum.inl (i.val : ZMod n); simp

private theorem gcd_div_ge_three {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) :
    3 ≤ n / Nat.gcd n k := by
  have hd := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  have hn := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k); nlinarith

private def gpInnerMap (n k : ℕ) : (Σ _ : Fin (Nat.gcd n k), Fin (n / Nat.gcd n k)) → ZMod n
  | ⟨r, j⟩ => ((r.val + k * j.val : ℕ) : ZMod n)

private theorem gpInnerMap_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (gpInnerMap n k) := by
  set d := Nat.gcd n k; have hdp := Nat.gcd_pos_of_pos_right n hk
  have hdn := Nat.gcd_dvd_left n k; have hdk := Nat.gcd_dvd_right n k
  rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hEq
  have hz : (n : ℤ) ∣ ((r₂.val : ℤ) - r₁.val) + (k : ℤ) * ((j₂.val : ℤ) - j₁.val) := by
    have h := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hEq))
    push_cast at h; convert h using 1; ring
  have hr : r₁ = r₂ := Fin.ext (by
    have h := (dvd_add_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdk) _)).mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr hdn) hz)
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨by omega, by omega⟩); omega)
  subst hr; simp only [sub_self, zero_add] at hz
  have hnz : (n : ℤ) = (d : ℤ) * (n / d : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hdn).symm
  have hkz : (k : ℤ) = (d : ℤ) * (k / d : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hdk).symm
  rw [hnz, hkz, mul_assoc] at hz
  have hm_dvd := (Nat.coprime_div_gcd_div_gcd hdp).isCoprime.dvd_of_dvd_mul_left
    ((Int.mul_dvd_mul_iff_left (by positivity)).mp hz)
  have hj0 := Int.eq_zero_of_abs_lt_dvd hm_dvd (abs_lt.mpr
    ⟨by have := Nat.cast_lt (α := ℤ).mpr j₂.isLt; omega,
     by have := Nat.cast_lt (α := ℤ).mpr j₁.isLt; omega⟩)
  exact congrArg (Sigma.mk r₁) (Fin.ext (by omega))

private theorem gpInnerMap_step {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    [NeZero (n / Nat.gcd n k)] (r : Fin (Nat.gcd n k)) (j : Fin (n / Nat.gcd n k)) :
    gpInnerMap n k ⟨r, j + 1⟩ = gpInnerMap n k ⟨r, j⟩ + (k : ZMod n) := by
  have hm1 : (1 : Fin (n / Nat.gcd n k)).val = 1 :=
    (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by have := gcd_div_ge_three hk hnk; omega))
  have hkm : k * (n / Nat.gcd n k) = (k / Nat.gcd n k) * n := by
    nth_rw 1 [← Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)]
    rw [mul_assoc, mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)]
  have hmod : (k * ((j.val + 1) % (n / Nat.gcd n k))) % n = (k * (j.val + 1)) % n := by
    rw [← Nat.mul_mod_mul_left, hkm, Nat.mod_mod_of_dvd _ (dvd_mul_left n _)]
  have hz := (ZMod.natCast_eq_natCast_iff _ _ n).mpr hmod
  simp only [gpInnerMap, Fin.val_add, hm1]; push_cast at hz ⊢; linear_combination hz

private noncomputable def gpInnerEquiv (n k : ℕ) (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (Σ _ : Fin (Nat.gcd n k), Fin (n / Nat.gcd n k)) ≃ ZMod n :=
  have : NeZero n := ⟨by omega⟩
  Equiv.ofBijective (gpInnerMap n k)
    ((Fintype.bijective_iff_injective_and_card (gpInnerMap n k)).mpr
      ⟨gpInnerMap_injective hk, by simp [ZMod.card, Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)]⟩)

private theorem inner_zmod_adj_iff {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (x y : Σ _ : Fin (Nat.gcd n k), Fin (n / Nat.gcd n k)) :
    (generalizedPetersenGraph n k).Adj (.inr (gpInnerMap n k x)) (.inr (gpInnerMap n k y)) ↔
      ((⊥ : SimpleGraph (Fin (Nat.gcd n k))).subst
        (fun _ ↦ cycleGraph (n / Nat.gcd n k))).Adj x y := by
  have hm := gcd_div_ge_three hk hnk; have : NeZero (n / Nat.gcd n k) := ⟨by omega⟩
  rcases x with ⟨r₁, j₁⟩; rcases y with ⟨r₂, j₂⟩; rw [generalizedPetersenGraph_adj_inr_inr]
  have hstep {a b : Fin (Nat.gcd n k)} {u v : Fin (n / Nat.gcd n k)}
      (h : gpInnerMap n k ⟨a, u⟩ = gpInnerMap n k ⟨b, v⟩ + k) : a = b ∧ u = v + 1 := by
    rw [← gpInnerMap_step hk hnk b v] at h
    rcases Sigma.mk.inj (gpInnerMap_injective hk h) with ⟨rfl, hj⟩; exact ⟨rfl, eq_of_heq hj⟩
  constructor
  · rintro ⟨hne, h | h⟩ <;> rcases hstep h with ⟨rfl, rfl⟩ <;>
      rw [subst_adj_mk_same, cycleGraph_adj_iff_add_one (by omega)] <;>
      exact ⟨fun he ↦ hne (congrArg (fun t ↦ gpInnerMap n k ⟨_, t⟩) he), by simp⟩
  · intro hadj; by_cases hr : r₁ = r₂
    · subst hr; rw [subst_adj_mk_same, cycleGraph_adj_iff_add_one (by omega)] at hadj
      rcases hadj with ⟨hj, rfl | rfl⟩ <;>
        exact ⟨fun hE ↦ hj (congrArg Sigma.snd (gpInnerMap_injective hk hE)),
          by simp [gpInnerMap_step hk hnk]⟩
    · simp [subst_adj_mk_of_ne hr] at hadj

/-- Inner cycle decomposition (`[peter]` Lemma 2.1): for `1 ≤ k`, `2 * k < n`, induced subgraph on
`Set.range Sum.inr` is isomorphic to `gcd(n, k)` disjoint copies of `cycleGraph (n / gcd(n, k))`. -/
noncomputable def generalizedPetersen_inner_iso (n k : ℕ) (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).induce (Set.range Sum.inr) ≃g
      (⊥ : SimpleGraph (Fin (Nat.gcd n k))).subst (fun _ ↦ cycleGraph (n / Nat.gcd n k)) :=
  let e := gpInnerEquiv n k hk hnk
  Iso.symm
    { toFun := fun x ↦ ⟨.inr (e x), e x, rfl⟩
      invFun := fun y ↦ e.symm (match y.1 with | .inr z => z | .inl _ => 0)
      left_inv := fun _ ↦ by simp
      right_inv := fun ⟨_, _, rfl⟩ ↦ by simp
      map_rel_iff' := fun {x y} ↦ inner_zmod_adj_iff hk hnk x y }

@[simp] theorem generalizedPetersen_inner_iso_symm_apply (n k : ℕ) (hk : 1 ≤ k) (hnk : 2 * k < n)
    (r : Fin (Nat.gcd n k)) (j : Fin (n / Nat.gcd n k)) :
    ((generalizedPetersen_inner_iso n k hk hnk).symm ⟨r, j⟩ : ZMod n ⊕ ZMod n) =
      .inr ((r.val + k * j.val : ℕ) : ZMod n) := by rfl

/-- Indexing map on `d C_{n/d}` for realizing `P(n, k)` as a `(K_2)_n`-join. -/
def gpInnerIndex (n k : ℕ) (hn : 0 < n)
    (x : Σ _ : Fin (Nat.gcd n k), Fin (n / Nat.gcd n k)) : Fin n :=
  ⟨(x.1.val + k * x.2.val) % n, Nat.mod_lt _ hn⟩
@[simp] theorem gpInnerIndex_apply (n k : ℕ) (hn : 0 < n) (r : Fin (Nat.gcd n k))
    (j : Fin (n / Nat.gcd n k)) :
    gpInnerIndex n k hn ⟨r, j⟩ = ⟨(r.val + k * j.val) % n, Nat.mod_lt _ hn⟩ := by rfl

/-- Realization of `P(n, k)` (`1 ≤ k`, `2 * k < n`) as the `(K_2)_n`-join of `cycleGraph n` and
`d C_{n/d}` (`d = gcd(n, k)`) (Subsection 2.2, Item 2). -/
noncomputable def generalizedPetersen_hmJoin_iso (n k : ℕ) (hk : 1 ≤ k) (hnk : 2 * k < n) :
    generalizedPetersenGraph n k ≃g hmJoin (completeGraph (Fin 2))
      (twoBlockGraph (cycleGraph n)
        ((⊥ : SimpleGraph (Fin (Nat.gcd n k))).subst (fun _ ↦ cycleGraph (n / Nat.gcd n k))))
      (twoBlockIndex id (gpInnerIndex n k (by omega))) :=
  have : NeZero n := ⟨by omega⟩
  let eOut := ZMod.finEquiv n; let eIn := gpInnerEquiv n k hk hnk
  { toEquiv := (Equiv.sumCongr eOut.symm eIn.symm).trans (twoBlockVEquiv _ _)
    map_rel_iff' {u v} := by
      have hspoke (z₁ z₂ : ZMod n) :
          (eOut.symm z₁ = gpInnerIndex n k (by omega) (eIn.symm z₂)) ↔ z₁ = z₂ := by
        have h1 : gpInnerIndex n k (by omega) (eIn.symm z₂) = eOut.symm z₂ := by
          apply eOut.injective; rcases h : eIn.symm z₂ with ⟨r, j⟩
          have hz : eOut (gpInnerIndex n k (by omega) ⟨r, j⟩) = gpInnerMap n k ⟨r, j⟩ := by
            simp [eOut, ZMod.finEquiv_apply, gpInnerMap, ZMod.natCast_mod]
          exact hz.trans ((h ▸ eIn.apply_symm_apply z₂).trans (eOut.apply_symm_apply z₂).symm)
        rw [h1, eOut.symm.injective.eq_iff]
      dsimp only [Equiv.trans_apply]; rw [hmJoin_twoBlock_adj]
      rcases u with z₁ | z₁ <;> rcases v with z₂ | z₂ <;>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      · have h := (outer_zmod_adj_iff (k := k) (eOut.symm z₁) (eOut.symm z₂)).symm
        rwa [eOut.apply_symm_apply, eOut.apply_symm_apply] at h
      · simp [completeGraph_eq_top, hspoke]
      · simp only [completeGraph_eq_top, Fin.isValue, top_adj, ne_eq, one_ne_zero,
          not_false_eq_true, RingEquiv.coe_toEquiv_symm, RingEquiv.coe_coe_toEquiv_symm, id_eq,
          true_and, generalizedPetersenGraph_adj_inr_inl]
        rw [eq_comm, hspoke, eq_comm]
      · have hin (z) : gpInnerMap n k (eIn.symm z) = z := eIn.apply_symm_apply z
        have h := (inner_zmod_adj_iff hk hnk (eIn.symm z₁) (eIn.symm z₂)).symm
        change _ ↔ (generalizedPetersenGraph n k).Adj (.inr z₁) (.inr z₂)
        rwa [hin z₁, hin z₂] at h }
end GeneralizedPetersen

/-! ### 3. Wheel Graph $W_n$ and Generalized Helm Graph $H_n^m$ (Subsection 2.2, Item 3) -/

section WheelAndHelm
/-- Realization of `wheelGraph n` as the $K_2$-join of `cycleGraph n` and
`completeGraph (Fin 1)` (Subsection 2.2, Item 3, sentence 1). -/
def wheelGraph_hmJoin_iso (n : ℕ) : wheelGraph n ≃g
    hmJoin (completeGraph (Fin 2)) (twoBlockGraph (cycleGraph n) (completeGraph (Fin 1)))
      (fun _ _ ↦ (0 : Fin 1)) where
  toFun | none => ⟨1, (0 : Fin 1)⟩ | some i => ⟨0, i⟩
  invFun | ⟨⟨0, _⟩, i⟩ => some i | ⟨⟨_ + 1, _⟩, _⟩ => none
  left_inv | none => rfl | some _ => rfl
  right_inv x := by
    rcases x with ⟨⟨i, _⟩, x⟩; interval_cases i
    · rfl
    · dsimp [twoBlockV] at x; fin_cases x; rfl
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> rw [hmJoin_adj_iff] <;>
      simp [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, IsEmpty.exists_iff]

@[simp] theorem wheelGraph_hmJoin_iso_apply_none (n : ℕ) :
    wheelGraph_hmJoin_iso n none = ⟨1, (0 : Fin 1)⟩ := by rfl
@[simp] theorem wheelGraph_hmJoin_iso_apply_some (n : ℕ) (i : Fin n) :
    wheelGraph_hmJoin_iso n (some i) = ⟨0, i⟩ := by rfl

/-- The **generalized helm graph** $H_n^m$ on `Option (Fin n) ⊕ (Fin n × Fin (m + 1))`, obtained
from `wheelGraph n` by joining each rim vertex `some i` to `(i, 0)` of `pathGraph (m + 1)`. -/
def genHelmGraph (n m : ℕ) : SimpleGraph (Option (Fin n) ⊕ (Fin n × Fin (m + 1))) where
  Adj
    | .inl x, .inl y => (wheelGraph n).Adj x y
    | .inr p, .inr q => p.1 = q.1 ∧ (pathGraph (m + 1)).Adj p.2 q.2
    | .inl (some i), .inr (i', j') => i = i' ∧ j'.val = 0
    | .inr (i', j'), .inl (some i) => i = i' ∧ j'.val = 0
    | .inl none, .inr _ | .inr _, .inl none => False
  symm.symm
    | .inl _, .inl _, h => (wheelGraph n).adj_symm h
    | .inr _, .inr _, ⟨h1, h2⟩ => ⟨h1.symm, (pathGraph (m + 1)).adj_symm h2⟩
    | .inl (some _), .inr (_, _), h | .inr (_, _), .inl (some _), h => h
    | .inl none, .inr _, h | .inr _, .inl none, h => h
  loopless.irrefl
    | .inl x, h => (wheelGraph n).loopless.irrefl x h
    | .inr p, ⟨_, h⟩ => (pathGraph (m + 1)).loopless.irrefl p.2 h

/-- Definitional expansion of adjacency in `genHelmGraph`. -/
theorem genHelmGraph_def (n m : ℕ) : (genHelmGraph n m).Adj = fun x y ↦ match x, y with
    | .inl a, .inl b => (wheelGraph n).Adj a b
    | .inr p, .inr q => p.1 = q.1 ∧ (pathGraph (m + 1)).Adj p.2 q.2
    | .inl (some i), .inr (i', j') => i = i' ∧ j'.val = 0
    | .inr (i', j'), .inl (some i) => i = i' ∧ j'.val = 0
    | .inl none, .inr _ | .inr _, .inl none => False := by rfl

@[simp] theorem genHelmGraph_adj_inl_inl (n m : ℕ) (x y : Option (Fin n)) :
    (genHelmGraph n m).Adj (.inl x) (.inl y) ↔ (wheelGraph n).Adj x y := by rfl
@[simp] theorem genHelmGraph_adj_inr_inr (n m : ℕ) (p q : Fin n × Fin (m + 1)) :
    (genHelmGraph n m).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ (pathGraph (m + 1)).Adj p.2 q.2 := by rfl
@[simp] theorem genHelmGraph_adj_inl_inr (n m : ℕ) (a : Option (Fin n)) (p) :
    (genHelmGraph n m).Adj (.inl a) (.inr p) ↔ a = some p.1 ∧ p.2.val = 0 := by
  cases a <;> simp [genHelmGraph_def]
@[simp] theorem genHelmGraph_adj_inr_inl (n m : ℕ) (p) (a : Option (Fin n)) :
    (genHelmGraph n m).Adj (.inr p) (.inl a) ↔ a = some p.1 ∧ p.2.val = 0 := by
  cases a <;> simp [genHelmGraph_def]

/-- Decidability of adjacency in `genHelmGraph n m`. -/
instance instDecidableRelGenHelmGraphAdj (n m : ℕ) : DecidableRel (genHelmGraph n m).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable ((wheelGraph n).Adj x y))
  | .inr p, .inr q => inferInstanceAs (Decidable (p.1 = q.1 ∧ (pathGraph (m + 1)).Adj p.2 q.2))
  | .inl a, .inr p => decidable_of_iff _ (genHelmGraph_adj_inl_inr n m a p).symm
  | .inr p, .inl a => decidable_of_iff _ (genHelmGraph_adj_inr_inl n m p a).symm

/-- Indexing map on `wheelGraph n` into `Fin (n + 2)` for `genHelmGraph_hmJoin_iso`. -/
def genHelmLeftIndex (n : ℕ) : Option (Fin n) → Fin (n + 2)
  | none => ⟨n, by omega⟩ | some i => ⟨i.val, by omega⟩
@[simp] theorem genHelmLeftIndex_none (n : ℕ) :
    genHelmLeftIndex n none = ⟨n, by omega⟩ := by rfl
@[simp] theorem genHelmLeftIndex_some (n : ℕ) (i : Fin n) :
    genHelmLeftIndex n (some i) = ⟨i.val, by omega⟩ := by rfl
/-- Indexing map on `n P_{m+1}` (`Fin n × Fin (m + 1)`) into `Fin (n + 2)`. -/
def genHelmRightIndex (n m : ℕ) (p : Fin n × Fin (m + 1)) : Fin (n + 2) :=
  if p.2.val = 0 then ⟨p.1.val, by omega⟩ else ⟨n + 1, by omega⟩
@[simp] theorem genHelmRightIndex_apply (n m : ℕ) (i : Fin n) (j : Fin (m + 1)) :
    genHelmRightIndex n m (i, j) =
      if j.val = 0 then ⟨i.val, by omega⟩ else ⟨n + 1, by omega⟩ := by rfl

private theorem genHelmIndex_eq_iff (n m : ℕ) (a : Option (Fin n)) (p : Fin n × Fin (m + 1)) :
    genHelmLeftIndex n a = genHelmRightIndex n m p ↔
      (genHelmGraph n m).Adj (.inl a) (.inr p) := by
  rcases p with ⟨i', j'⟩; cases a with
  | none =>
    simp only [genHelmLeftIndex_none, genHelmRightIndex_apply, genHelmGraph_adj_inl_inr,
      reduceCtorEq, false_and, iff_false]
    split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  | some i =>
    simp only [genHelmLeftIndex_some, genHelmRightIndex_apply, genHelmGraph_adj_inl_inr,
      Option.some.injEq]
    by_cases h0 : j'.val = 0 <;> simp [Fin.ext_iff, h0]; omega

/-- Repaired realization of `genHelmGraph n m` as a $(K_2)_{n+2}$-join of `wheelGraph n` and
`(⊥ : SimpleGraph (Fin n)) □ pathGraph (m + 1)` (`main.tex` L421 falsely claims `(K_2)_3`). -/
def genHelmGraph_hmJoin_iso (n m : ℕ) : genHelmGraph n m ≃g
    hmJoin (completeGraph (Fin 2))
      (twoBlockGraph (wheelGraph n) ((⊥ : SimpleGraph (Fin n)) □ pathGraph (m + 1)))
      (twoBlockIndex (genHelmLeftIndex n) (genHelmRightIndex n m)) where
  toEquiv := twoBlockVEquiv (Option (Fin n)) (Fin n × Fin (m + 1))
  map_rel_iff' {x y} := by
    rw [hmJoin_twoBlock_adj]; rcases x with a | p <;> rcases y with b | q
    · simp
    · simp [genHelmIndex_eq_iff]
    · simp only [completeGraph_eq_top, Fin.isValue, top_adj, ne_eq, one_ne_zero,
        not_false_eq_true, true_and, (genHelmGraph n m).adj_comm]
      rw [eq_comm, genHelmIndex_eq_iff]
    · simp [boxProd_adj, and_comm]
end WheelAndHelm

/-! ### 4. Generalized Web Graph $W(t, n)$ (Subsection 2.2, Item 4) -/

section GeneralizedWeb
/-- The **generalized web graph** $W(t, n)$ on `Option (Fin n) ⊕ (Fin t × Fin n)` (`(t + 1)n + 1`
vertices): `wheelGraph n` plus `t` radial layers (`cycleGraph n` for `l + 1 < t`, `⊥` outer). -/
def genWebGraph (t n : ℕ) : SimpleGraph (Option (Fin n) ⊕ (Fin t × Fin n)) where
  Adj
    | .inl x, .inl y => (wheelGraph n).Adj x y
    | .inr (l₁, i₁), .inr (l₂, i₂) =>
        (l₁ = l₂ ∧ l₁.val + 1 < t ∧ (cycleGraph n).Adj i₁ i₂) ∨
          ((l₁.val + 1 = l₂.val ∨ l₂.val + 1 = l₁.val) ∧ i₁ = i₂)
    | .inl (some i), .inr (l, i') | .inr (l, i'), .inl (some i) => l.val = 0 ∧ i = i'
    | .inl none, .inr _ | .inr _, .inl none => False
  symm.symm
    | .inl _, .inl _, h => (wheelGraph n).adj_symm h
    | .inr (_, _), .inr (_, _), Or.inl ⟨hl, ht, h⟩ =>
        Or.inl ⟨hl.symm, hl ▸ ht, (cycleGraph n).adj_symm h⟩
    | .inr (_, _), .inr (_, _), Or.inr ⟨hl, hi⟩ => Or.inr ⟨hl.symm, hi.symm⟩
    | .inl (some _), .inr (_, _), h | .inr (_, _), .inl (some _), h => h
    | .inl none, .inr _, h | .inr _, .inl none, h => h
  loopless.irrefl
    | .inl x, h => (wheelGraph n).loopless.irrefl x h
    | .inr (_, i), Or.inl ⟨_, _, h⟩ => (cycleGraph n).loopless.irrefl i h
    | .inr (_, _), Or.inr ⟨_, _⟩ => by omega

/-- Definitional expansion of adjacency in `genWebGraph`. -/
theorem genWebGraph_def (t n : ℕ) : (genWebGraph t n).Adj = fun x y ↦ match x, y with
    | .inl a, .inl b => (wheelGraph n).Adj a b
    | .inr (l₁, i₁), .inr (l₂, i₂) =>
        (l₁ = l₂ ∧ l₁.val + 1 < t ∧ (cycleGraph n).Adj i₁ i₂) ∨
          ((l₁.val + 1 = l₂.val ∨ l₂.val + 1 = l₁.val) ∧ i₁ = i₂)
    | .inl (some i), .inr (l, i') | .inr (l, i'), .inl (some i) => l.val = 0 ∧ i = i'
    | .inl none, .inr _ | .inr _, .inl none => False := by rfl

@[simp] theorem genWebGraph_adj_inl_inl (t n : ℕ) (x y : Option (Fin n)) :
    (genWebGraph t n).Adj (.inl x) (.inl y) ↔ (wheelGraph n).Adj x y := by rfl
@[simp] theorem genWebGraph_adj_inr_inr (t n : ℕ) (l₁ l₂ : Fin t) (i₁ i₂ : Fin n) :
    (genWebGraph t n).Adj (.inr (l₁, i₁)) (.inr (l₂, i₂)) ↔
      (l₁ = l₂ ∧ l₁.val + 1 < t ∧ (cycleGraph n).Adj i₁ i₂) ∨
        ((l₁.val + 1 = l₂.val ∨ l₂.val + 1 = l₁.val) ∧ i₁ = i₂) := by rfl
@[simp] theorem genWebGraph_adj_inl_inr (t n : ℕ) (a : Option (Fin n)) (l : Fin t) (i' : Fin n) :
    (genWebGraph t n).Adj (.inl a) (.inr (l, i')) ↔ l.val = 0 ∧ a = some i' := by
  cases a <;> simp [genWebGraph_def, eq_comm]
@[simp] theorem genWebGraph_adj_inr_inl (t n : ℕ) (l : Fin t) (i' : Fin n) (a : Option (Fin n)) :
    (genWebGraph t n).Adj (.inr (l, i')) (.inl a) ↔ l.val = 0 ∧ a = some i' := by
  cases a <;> simp [genWebGraph_def, eq_comm]

/-- Decidability of adjacency in `genWebGraph t n`. -/
instance instDecidableRelGenWebGraphAdj (t n : ℕ) : DecidableRel (genWebGraph t n).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable ((wheelGraph n).Adj x y))
  | .inr (l₁, i₁), .inr (l₂, i₂) => inferInstanceAs (Decidable
      ((l₁ = l₂ ∧ l₁.val + 1 < t ∧ (cycleGraph n).Adj i₁ i₂) ∨
        ((l₁.val + 1 = l₂.val ∨ l₂.val + 1 = l₁.val) ∧ i₁ = i₂)))
  | .inl a, .inr (l, i') => decidable_of_iff _ (genWebGraph_adj_inl_inr t n a l i').symm
  | .inr (l, i'), .inl a => decidable_of_iff _ (genWebGraph_adj_inr_inl t n l i' a).symm

/-- Vertex count identity `|V(W(t, n))| = (t + 1) * n + 1` (`main.tex` L425). -/
theorem card_genWebGraph_eq (t n : ℕ) :
    Fintype.card (Option (Fin n) ⊕ (Fin t × Fin n)) = (t + 1) * n + 1 := by
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_prod]; ring

/-- `W(1, n)` is isomorphic to the classical helm graph `H_n = genHelmGraph n 0`. -/
def genWebGraph_one_iso_genHelm_zero (n : ℕ) : genWebGraph 1 n ≃g genHelmGraph n 0 where
  toFun | .inl x => .inl x | .inr (_, i) => .inr (i, 0)
  invFun | .inl x => .inl x | .inr (i, _) => .inr (0, i)
  left_inv | .inl _ => rfl | .inr (l, _) => by fin_cases l; rfl
  right_inv | .inl _ => rfl | .inr (_, j) => by fin_cases j; rfl
  map_rel_iff' {x y} := by
    rcases x with a | ⟨l₁, i₁⟩ <;> rcases y with b | ⟨l₂, i₂⟩
    · simp
    · cases a <;> simp [Fin.eq_zero l₂]
    · cases b <;> simp [Fin.eq_zero l₁]
    · fin_cases l₁; fin_cases l₂; simp

/-- Block vertex type family for the repaired `(pathGraph (t + 1))_{n+1}`-join realization. -/
abbrev genWebBlockV (t n : ℕ) : Fin (t + 1) → Type
  | ⟨0, _⟩ => Option (Fin n) | ⟨_ + 1, _⟩ => Fin n

/-- Equivalence identifying `Option (Fin n) ⊕ (Fin t × Fin n)` with `Σ k, genWebBlockV t n k`. -/
def genWebBlockVEquiv (t n : ℕ) :
    Option (Fin n) ⊕ (Fin t × Fin n) ≃ Σ k : Fin (t + 1), genWebBlockV t n k where
  toFun | .inl x => ⟨0, x⟩ | .inr (l, i) => ⟨l.succ, i⟩
  invFun | ⟨⟨0, _⟩, x⟩ => .inl x | ⟨⟨l + 1, hl⟩, i⟩ => .inr (⟨l, Nat.succ_lt_succ_iff.mp hl⟩, i)
  left_inv | .inl _ => rfl | .inr (_, _) => rfl
  right_inv | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨_ + 1, _⟩, _⟩ => rfl

@[simp] theorem genWebBlockVEquiv_apply_inl (t n : ℕ) (a : Option (Fin n)) :
    genWebBlockVEquiv t n (.inl a) = ⟨0, a⟩ := by rfl
@[simp] theorem genWebBlockVEquiv_apply_inr (t n : ℕ) (l : Fin t) (i : Fin n) :
    genWebBlockVEquiv t n (.inr (l, i)) = ⟨l.succ, i⟩ := by rfl

/-- `Fintype` instance for `genWebBlockV t n k`. -/
instance instFintypeGenWebBlockV (t n : ℕ) : ∀ k : Fin (t + 1), Fintype (genWebBlockV t n k)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Option (Fin n)))
  | ⟨_ + 1, _⟩ => inferInstanceAs (Fintype (Fin n))
/-- `DecidableEq` instance for `genWebBlockV t n k`. -/
instance instDecidableEqGenWebBlockV (t n : ℕ) :
    ∀ k : Fin (t + 1), DecidableEq (genWebBlockV t n k)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Option (Fin n)))
  | ⟨_ + 1, _⟩ => inferInstanceAs (DecidableEq (Fin n))

/-- Block graph family for `genWebGraph t n`: `wheelGraph n`, `cycleGraph n` layers, and `⊥`. -/
def genWebBlockGraph (t n : ℕ) : ∀ k : Fin (t + 1), SimpleGraph (genWebBlockV t n k)
  | ⟨0, _⟩ => wheelGraph n | ⟨l + 1, _⟩ => if l + 1 < t then cycleGraph n else ⊥

@[simp] theorem genWebBlockGraph_adj_zero (t n : ℕ) (a b : Option (Fin n)) :
    (genWebBlockGraph t n 0).Adj a b ↔ (wheelGraph n).Adj a b := by rfl
@[simp] theorem genWebBlockGraph_adj_succ (t n : ℕ) (l : Fin t) (a b : Fin n) :
    (genWebBlockGraph t n l.succ).Adj a b ↔
      (if l.val + 1 < t then cycleGraph n else ⊥).Adj a b := by rfl
private theorem genWebBlockGraph_adj_mk_succ (t n l : ℕ) (hl : l + 1 < t + 1) (a b : Fin n) :
    (genWebBlockGraph t n ⟨l + 1, hl⟩).Adj a b ↔
      (if l + 1 < t then cycleGraph n else ⊥).Adj a b := by rfl

/-- Decidable adjacency instance for `genWebBlockGraph t n k`. -/
instance instDecidableRelGenWebBlockGraphAdj (t n : ℕ) :
    ∀ k : Fin (t + 1), DecidableRel (genWebBlockGraph t n k).Adj
  | ⟨0, _⟩ => inferInstanceAs (DecidableRel (wheelGraph n).Adj)
  | ⟨l + 1, _⟩ => fun a b ↦ if hlt : l + 1 < t then
      decidable_of_iff ((cycleGraph n).Adj a b) (by simp [genWebBlockGraph_adj_mk_succ, hlt])
    else
      decidable_of_iff ((⊥ : SimpleGraph (Fin n)).Adj a b)
        (by simp [genWebBlockGraph_adj_mk_succ, hlt])

/-- Block `0` of `genWebBlockGraph t n` is isomorphic to `wheelGraph n`. -/
def genWebBlockGraph_zero_iso (t n : ℕ) : genWebBlockGraph t n 0 ≃g wheelGraph n := Iso.refl
/-- Every intermediate layer `l.succ` (`l.val + 1 < t`) is isomorphic to `cycleGraph n`. -/
def genWebBlockGraph_succ_iso_cycle {t n : ℕ} (l : Fin t) (hl : l.val + 1 < t) :
    genWebBlockGraph t n l.succ ≃g cycleGraph n :=
  ⟨Equiv.refl _, fun {a b} ↦ by dsimp only [genWebBlockV] at a b; simp [hl]⟩
/-- For `t ≥ 1`, the outermost layer `⟨(t - 1) + 1, _⟩` is isomorphic to `⊥`. -/
def genWebBlockGraph_last_iso_bot {t n : ℕ} (ht : 1 ≤ t) :
    genWebBlockGraph t n ⟨(t - 1) + 1, by omega⟩ ≃g (⊥ : SimpleGraph (Fin n)) :=
  ⟨Equiv.refl _, fun {a b} ↦ by
    dsimp only [genWebBlockV] at a b
    simp [genWebBlockGraph_adj_mk_succ, show ¬ ((t - 1) + 1 < t) by omega]⟩

/-- Indexing map family `Fin (n + 1)` for `genWebBlockGraph t n`: `none ↦ 0`, `i ↦ i.succ`. -/
def genWebIndex (t n : ℕ) : ∀ k : Fin (t + 1), genWebBlockV t n k → Fin (n + 1)
  | ⟨0, _⟩, none => 0 | ⟨0, _⟩, some i => i.succ | ⟨_ + 1, _⟩, i => i.succ
@[simp] theorem genWebIndex_zero_none (t n : ℕ) : genWebIndex t n 0 none = 0 := by rfl
@[simp] theorem genWebIndex_zero_some (t n : ℕ) (i : Fin n) :
    genWebIndex t n 0 (some i) = i.succ := by rfl
@[simp] theorem genWebIndex_succ (t n : ℕ) (l : Fin t) (i : Fin n) :
    genWebIndex t n l.succ i = i.succ := by rfl

private theorem genWeb_inl_inr_adj_iff (t n : ℕ) (a : Option (Fin n)) (l : Fin t) (i' : Fin n) :
    (hmJoin (pathGraph (t + 1)) (genWebBlockGraph t n) (genWebIndex t n)).Adj
        (genWebBlockVEquiv t n (.inl a)) (genWebBlockVEquiv t n (.inr (l, i'))) ↔
      (genWebGraph t n).Adj (.inl a) (.inr (l, i')) := by
  rw [genWebBlockVEquiv_apply_inl, genWebBlockVEquiv_apply_inr, hmJoin_adj_iff]
  cases a <;> simp [(Fin.succ_ne_zero l).symm, (Fin.succ_ne_zero i').symm, IsEmpty.exists_iff,
    pathGraph_adj]

/-- Repaired realization of `genWebGraph t n` as a `(pathGraph (t + 1))_{n+1}`-join
(`main.tex` L427 falsely claims `(P_{t+2})_{n+1}`, which has `(t + 2)n + 1` vertices). -/
def genWebGraph_hmJoin_iso (t n : ℕ) :
    genWebGraph t n ≃g hmJoin (pathGraph (t + 1)) (genWebBlockGraph t n) (genWebIndex t n) where
  toEquiv := genWebBlockVEquiv t n
  map_rel_iff' {x y} := by
    rcases x with a | ⟨l₁, i₁⟩ <;> rcases y with b | ⟨l₂, i₂⟩
    · simp [hmJoin_adj_iff]
    · exact genWeb_inl_inr_adj_iff t n a l₂ i₂
    · rw [(hmJoin _ _ _).adj_comm, (genWebGraph t n).adj_comm]
      exact genWeb_inl_inr_adj_iff t n b l₁ i₁
    · rw [genWebBlockVEquiv_apply_inr, genWebBlockVEquiv_apply_inr, hmJoin_adj_iff]; dsimp only
      by_cases hl : l₁ = l₂
      · subst hl; by_cases hlt : l₁.val + 1 < t <;> simp [hlt]
      · simp [Fin.succ_inj.ne.mpr hl, pathGraph_adj, hl]
end GeneralizedWeb

/-! ### 5. Lollipop $L_{m,n}$ and Tadpole $T_{m,n}$ (Subsection 2.2, Item 5) -/

section LollipopAndTadpole
/-- Left indexing map for a bridge join into `Fin 3`, sending `a ↦ 1` and others to `0`. -/
def bridgeLeftIndex {V₁ : Type*} [DecidableEq V₁] (a u : V₁) : Fin 3 := if u = a then 1 else 0
/-- Right indexing map for a bridge join into `Fin 3`, sending `b ↦ 1` and others to `2`. -/
def bridgeRightIndex {V₂ : Type*} [DecidableEq V₂] (b v : V₂) : Fin 3 := if v = b then 1 else 2
@[simp] theorem bridgeLeftIndex_apply {V₁ : Type*} [DecidableEq V₁] (a u : V₁) :
    bridgeLeftIndex a u = if u = a then 1 else 0 := by rfl
@[simp] theorem bridgeRightIndex_apply {V₂ : Type*} [DecidableEq V₂] (b v : V₂) :
    bridgeRightIndex b v = if v = b then 1 else 2 := by rfl

private theorem bridgeIndex_eq_iff {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (a u : V₁) (b v : V₂) : bridgeLeftIndex a u = bridgeRightIndex b v ↔ u = a ∧ v = b := by
  simp only [bridgeLeftIndex_apply, bridgeRightIndex_apply]
  split_ifs with h1 h2 h2 <;> simp [h1, h2]

/-- General realization of `SimpleGraph.bridgeJoin G₁ G₂ a b` as a `(K_2)_3`-join with `{0, 1}`-
and `{1, 2}`-valued indexing maps meeting uniquely at `1`. -/
def bridgeJoin_hmJoin_iso.{v} {V₁ V₂ : Type v} [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a : V₁) (b : V₂) :
    SimpleGraph.bridgeJoin G₁ G₂ a b ≃g
      hmJoin (completeGraph (Fin 2)) (twoBlockGraph G₁ G₂)
        (twoBlockIndex (bridgeLeftIndex a) (bridgeRightIndex b)) where
  toEquiv := twoBlockVEquiv V₁ V₂
  map_rel_iff' {x y} := by
    rw [hmJoin_twoBlock_adj]; rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
    · simp
    · simp only [completeGraph_eq_top, Fin.isValue, top_adj, ne_eq, zero_ne_one,
        not_false_eq_true, bridgeJoin_adj_inl_inr, true_and, bridgeIndex_eq_iff]
    · simp only [completeGraph_eq_top, Fin.isValue, top_adj, ne_eq, one_ne_zero,
        not_false_eq_true, bridgeJoin_adj_inr_inl, true_and]
      rw [eq_comm, bridgeIndex_eq_iff, and_comm]
    · simp

/-- The **lollipop graph** $L_{m,n}$ (`m, n ≥ 1`), joining vertex `0` of `completeGraph (Fin m)`
to vertex `0` of `pathGraph n` via `SimpleGraph.bridgeJoin` (Subsection 2.2, Item 5). -/
def lollipopGraph (m n : ℕ) [NeZero m] [NeZero n] : SimpleGraph (Fin m ⊕ Fin n) :=
  SimpleGraph.bridgeJoin (completeGraph (Fin m)) (pathGraph n) 0 0
/-- Definitional expansion of `lollipopGraph`. -/
theorem lollipopGraph_def (m n : ℕ) [NeZero m] [NeZero n] : lollipopGraph m n =
    SimpleGraph.bridgeJoin (completeGraph (Fin m)) (pathGraph n) 0 0 := by rfl
@[simp] theorem lollipopGraph_adj_inl_inl (m n : ℕ) [NeZero m] [NeZero n] (u v : Fin m) :
    (lollipopGraph m n).Adj (.inl u) (.inl v) ↔ u ≠ v := by simp [lollipopGraph_def]
@[simp] theorem lollipopGraph_adj_inr_inr (m n : ℕ) [NeZero m] [NeZero n] (u v : Fin n) :
    (lollipopGraph m n).Adj (.inr u) (.inr v) ↔ (pathGraph n).Adj u v := by simp [lollipopGraph_def]
@[simp] theorem lollipopGraph_adj_inl_inr (m n : ℕ) [NeZero m] [NeZero n] (u) (v) :
    (lollipopGraph m n).Adj (.inl u) (.inr v) ↔ u = 0 ∧ v = 0 := by simp [lollipopGraph_def]
@[simp] theorem lollipopGraph_adj_inr_inl (m n : ℕ) [NeZero m] [NeZero n] (v) (u) :
    (lollipopGraph m n).Adj (.inr v) (.inl u) ↔ u = 0 ∧ v = 0 := by simp [lollipopGraph_def]
/-- Decidability of adjacency in `lollipopGraph m n`. -/
instance instDecidableRelLollipopGraphAdj (m n : ℕ) [NeZero m] [NeZero n] :
    DecidableRel (lollipopGraph m n).Adj :=
  inferInstanceAs (DecidableRel ((completeGraph (Fin m)).bridgeJoin (pathGraph n) 0 0).Adj)
/-- Realization of `lollipopGraph m n` as a `(K_2)_3`-join (Subsection 2.2, Item 5). -/
def lollipopGraph_hmJoin_iso (m n : ℕ) [NeZero m] [NeZero n] : lollipopGraph m n ≃g
    hmJoin (completeGraph (Fin 2)) (twoBlockGraph (completeGraph (Fin m)) (pathGraph n))
      (twoBlockIndex (bridgeLeftIndex (0 : Fin m)) (bridgeRightIndex (0 : Fin n))) :=
  bridgeJoin_hmJoin_iso (completeGraph (Fin m)) (pathGraph n) 0 0

/-- The **tadpole graph** $T_{m,n}$ (`m, n ≥ 1`), joining vertex `0` of `cycleGraph m` to vertex
`0` of `pathGraph n` via `SimpleGraph.bridgeJoin` (Subsection 2.2, Item 5). -/
def tadpoleGraph (m n : ℕ) [NeZero m] [NeZero n] : SimpleGraph (Fin m ⊕ Fin n) :=
  SimpleGraph.bridgeJoin (cycleGraph m) (pathGraph n) 0 0
/-- Definitional expansion of `tadpoleGraph`. -/
theorem tadpoleGraph_def (m n : ℕ) [NeZero m] [NeZero n] :
    tadpoleGraph m n = SimpleGraph.bridgeJoin (cycleGraph m) (pathGraph n) 0 0 := by rfl
@[simp] theorem tadpoleGraph_adj_inl_inl (m n : ℕ) [NeZero m] [NeZero n] (u v : Fin m) :
    (tadpoleGraph m n).Adj (.inl u) (.inl v) ↔ (cycleGraph m).Adj u v := by simp [tadpoleGraph_def]
@[simp] theorem tadpoleGraph_adj_inr_inr (m n : ℕ) [NeZero m] [NeZero n] (u v : Fin n) :
    (tadpoleGraph m n).Adj (.inr u) (.inr v) ↔ (pathGraph n).Adj u v := by simp [tadpoleGraph_def]
@[simp] theorem tadpoleGraph_adj_inl_inr (m n : ℕ) [NeZero m] [NeZero n] (u) (v) :
    (tadpoleGraph m n).Adj (.inl u) (.inr v) ↔ u = 0 ∧ v = 0 := by simp [tadpoleGraph_def]
@[simp] theorem tadpoleGraph_adj_inr_inl (m n : ℕ) [NeZero m] [NeZero n] (v) (u) :
    (tadpoleGraph m n).Adj (.inr v) (.inl u) ↔ u = 0 ∧ v = 0 := by simp [tadpoleGraph_def]
/-- Decidability of adjacency in `tadpoleGraph m n`. -/
instance instDecidableRelTadpoleGraphAdj (m n : ℕ) [NeZero m] [NeZero n] :
    DecidableRel (tadpoleGraph m n).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.bridgeJoin (cycleGraph m) (pathGraph n) 0 0).Adj)
/-- Realization of `tadpoleGraph m n` as a `(K_2)_3`-join (Subsection 2.2, Item 5). -/
def tadpoleGraph_hmJoin_iso (m n : ℕ) [NeZero m] [NeZero n] : tadpoleGraph m n ≃g
    hmJoin (completeGraph (Fin 2)) (twoBlockGraph (cycleGraph m) (pathGraph n))
      (twoBlockIndex (bridgeLeftIndex (0 : Fin m)) (bridgeRightIndex (0 : Fin n))) :=
  bridgeJoin_hmJoin_iso (cycleGraph m) (pathGraph n) 0 0
end LollipopAndTadpole

end Papers.arxiv_2402_10557
