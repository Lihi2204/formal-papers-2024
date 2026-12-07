module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Combinatorics.RibbonGraph.Basic

import Mathlib.Dynamics.PeriodicPts.Defs
import TauCeti.GroupTheory.Perm.Basic

/-!
# Preliminary Definitions for Rank-$N$ Dimer Models on Surfaces

Formalizes the foundational ribbon-graph, ciliation, and connection carriers of Section II.A of
Sri Tata, *Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`), stated on canonical finite
bipartite ribbon graphs (`TauCeti.BipartiteRibbonGraph`):

1. **Incidence fibers and cyclic orderings (`IncidentBlack`, `IncidentWhite`)**: clockwise
   single-step rotation `rotBInvFiber` (`Γ.rotB⁻¹`) at black vertices and counterclockwise
   single-step rotation `rotWFiber` (`Γ.rotW`) at white vertices.
2. **Dimer covers (`DimerCover`)**: perfect matchings on a finite bipartite ribbon graph `Γ`,
   their black-to-white vertex bijections, and the induced vertex-index permutations.
3. **Ciliations (`Ciliation`)**: cyclic-compatible linear orderings of incident edges around each
   black vertex (clockwise `Γ.rotB⁻¹`) and white vertex (counterclockwise `Γ.rotW`), single-step
   ciliation clicks, and the canonical positive ciliation `DimerCover.ciliation` determined by a
   reference dimer cover `ℛ`.
4. **Graph connections and loop monodromy (`GraphConnection`, `GLConnection`)**: matrix-valued and
   `GL_N`-valued connections on `Γ` together with oriented cycle monodromy `GLConnection.monodromy`.

Multiwebs, blowup matchings, and edge/vertex sign permutations (Eqs. (10)–(13)) are formalized in
`Papers.arxiv_2408_12066.Blowup`.

## Main declarations

- `Papers.arxiv_2408_12066.DimerCover`
- `Papers.arxiv_2408_12066.Ciliation`
- `Papers.arxiv_2408_12066.DimerCover.ciliation`
- `Papers.arxiv_2408_12066.GraphConnection`, `Papers.arxiv_2408_12066.GLConnection`,
  `Papers.arxiv_2408_12066.BipartiteLoop`, `Papers.arxiv_2408_12066.GLConnection.monodromy`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section II.A (lines 197–267 and 339–348).

## Formalization Notes

None in this module (see `WebTrace.lean` and `README.md#formalization-notes` for the transpose
convention in Eq. (6)).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv TauCeti

universe u v

/-! ### 1. Incidence Fibers and Cyclic Vertex Orderings -/

section Incidence

variable (Γ : BipartiteRibbonGraph.{u})

/-- Subtype of edges of `Γ` incident to a black vertex `b : Γ.B`. -/
abbrev IncidentBlack (b : Γ.B) : Type u := {e : Γ.E // Γ.blackEnd e = b}

/-- Subtype of edges of `Γ` incident to a white vertex `w : Γ.W`. -/
abbrev IncidentWhite (w : Γ.W) : Type u := {e : Γ.E // Γ.whiteEnd e = w}

/-- Clockwise single-step rotation `Γ.rotB⁻¹` restricted to the edges incident to `b`. -/
def rotBInvFiber (b : Γ.B) : Equiv.Perm (IncidentBlack Γ b) where
  toFun x := ⟨Γ.rotB.symm x.1, by
    have h := Γ.blackEnd_rotB (Γ.rotB.symm x.1)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans x.2⟩
  invFun x := ⟨Γ.rotB x.1, (Γ.blackEnd_rotB x.1).trans x.2⟩
  left_inv x := Subtype.ext (Γ.rotB.apply_symm_apply x.1)
  right_inv x := Subtype.ext (Γ.rotB.symm_apply_apply x.1)

/-- Counterclockwise single-step rotation `Γ.rotW` restricted to the edges incident to `w`. -/
def rotWFiber (w : Γ.W) : Equiv.Perm (IncidentWhite Γ w) where
  toFun x := ⟨Γ.rotW x.1, (Γ.whiteEnd_rotW x.1).trans x.2⟩
  invFun x := ⟨Γ.rotW.symm x.1, by
    have h := Γ.whiteEnd_rotW (Γ.rotW.symm x.1)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans x.2⟩
  left_inv x := Subtype.ext (Γ.rotW.symm_apply_apply x.1)
  right_inv x := Subtype.ext (Γ.rotW.apply_symm_apply x.1)

@[simp]
theorem coe_rotBInvFiber_apply (b : Γ.B) (x : IncidentBlack Γ b) :
    (rotBInvFiber Γ b x).1 = Γ.rotB⁻¹ x.1 := by rfl

@[simp]
theorem coe_rotBInvFiber_symm_apply (b : Γ.B) (x : IncidentBlack Γ b) :
    ((rotBInvFiber Γ b).symm x).1 = Γ.rotB x.1 := by rfl

@[simp]
theorem coe_rotWFiber_apply (w : Γ.W) (x : IncidentWhite Γ w) :
    (rotWFiber Γ w x).1 = Γ.rotW x.1 := by rfl

@[simp]
theorem coe_rotWFiber_symm_apply (w : Γ.W) (x : IncidentWhite Γ w) :
    ((rotWFiber Γ w).symm x).1 = Γ.rotW⁻¹ x.1 := by rfl

@[simp]
theorem coe_rotBInvFiber_pow (b : Γ.B) (k : ℕ) (x : IncidentBlack Γ b) :
    (((rotBInvFiber Γ b) ^ k) x).1 = ((Γ.rotB⁻¹ ^ k) x.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact congrArg (⇑Γ.rotB⁻¹) ih

@[simp]
theorem coe_rotWFiber_pow (w : Γ.W) (k : ℕ) (x : IncidentWhite Γ w) :
    (((rotWFiber Γ w) ^ k) x).1 = ((Γ.rotW ^ k) x.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact congrArg (⇑Γ.rotW) ih

private lemma coe_rotBInvFiber_zpow (b : Γ.B) (m : ℤ) (x : IncidentBlack Γ b) :
    (((rotBInvFiber Γ b) ^ m) x).1 = ((Γ.rotB⁻¹ ^ m) x.1) :=
  Function.Semiconj.perm_zpow_right (g := Subtype.val)
    (σ := rotBInvFiber Γ b) (τ := Γ.rotB⁻¹) (fun _ ↦ rfl) m x

private lemma coe_rotWFiber_zpow (w : Γ.W) (m : ℤ) (x : IncidentWhite Γ w) :
    (((rotWFiber Γ w) ^ m) x).1 = ((Γ.rotW ^ m) x.1) :=
  Function.Semiconj.perm_zpow_right (g := Subtype.val)
    (σ := rotWFiber Γ w) (τ := Γ.rotW) (fun _ ↦ rfl) m x

private lemma forall_sameCycle_rotBInvFiber (b : Γ.B) (x y : IncidentBlack Γ b) :
    (rotBInvFiber Γ b).SameCycle x y := by
  obtain ⟨k, hk⟩ := (Γ.blackEnd_eq_blackEnd_iff).mp (x.2.trans y.2.symm)
  refine ⟨-k, Subtype.ext ?_⟩
  change (((rotBInvFiber Γ b) ^ (-k)) x).1 = y.1
  rw [coe_rotBInvFiber_zpow, inv_zpow, zpow_neg, inv_inv]
  exact hk

private lemma forall_sameCycle_rotWFiber (w : Γ.W) (x y : IncidentWhite Γ w) :
    (rotWFiber Γ w).SameCycle x y := by
  obtain ⟨k, hk⟩ := (Γ.whiteEnd_eq_whiteEnd_iff).mp (x.2.trans y.2.symm)
  exact ⟨k, Subtype.ext ((coe_rotWFiber_zpow Γ w k x).trans hk)⟩

private lemma minimalPeriod_rotBInvFiber (b : Γ.B) (x : IncidentBlack Γ b) :
    Function.minimalPeriod (rotBInvFiber Γ b) x = Γ.blackDegree b := by
  rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle (rotBInvFiber Γ b)
      (forall_sameCycle_rotBInvFiber Γ b x),
    Nat.card_eq_fintype_card, Γ.blackDegree_def]

private lemma minimalPeriod_rotWFiber (w : Γ.W) (x : IncidentWhite Γ w) :
    Function.minimalPeriod (rotWFiber Γ w) x = Γ.whiteDegree w := by
  rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle (rotWFiber Γ w)
      (forall_sameCycle_rotWFiber Γ w x),
    Nat.card_eq_fintype_card, Γ.whiteDegree_def]

private noncomputable def cyclePowerEquiv {α : Type*} [Fintype α] (σ : Equiv.Perm α)
    (x₀ : α) (hcyc : ∀ x y : α, σ.SameCycle x y) : Fin (Fintype.card α) ≃ α := by
  have hper : Function.minimalPeriod σ x₀ = Fintype.card α := by
    rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle σ (hcyc x₀),
      Nat.card_eq_fintype_card]
  have hinj : Function.Injective (fun k : Fin (Fintype.card α) ↦ (σ ^ k.val) x₀) := by
    intro i j hij
    ext
    have hlt1 : i.val ∈ Set.Iio (Function.minimalPeriod σ x₀) := hper.symm ▸ i.isLt
    have hlt2 : j.val ∈ Set.Iio (Function.minimalPeriod σ x₀) := hper.symm ▸ j.isLt
    simp only [Equiv.Perm.coe_pow] at hij
    exact Function.iterate_injOn_Iio_minimalPeriod hlt1 hlt2 hij
  exact Equiv.ofBijective (fun k ↦ (σ ^ k.val) x₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩)

private lemma cyclePowerEquiv_apply {α : Type*} [Fintype α] (σ : Equiv.Perm α)
    (x₀ : α) (hcyc : ∀ x y : α, σ.SameCycle x y) (k : Fin (Fintype.card α)) :
    cyclePowerEquiv σ x₀ hcyc k = (σ ^ k.val) x₀ := by rfl

/-- Clockwise cyclic enumeration `Fin (Γ.blackDegree b) ≃ IncidentBlack Γ b` starting at `x₀`. -/
noncomputable def blackCyclicOrder (b : Γ.B) (x₀ : IncidentBlack Γ b) :
    Fin (Γ.blackDegree b) ≃ IncidentBlack Γ b :=
  (finCongr (Γ.blackDegree_def b)).trans
    (cyclePowerEquiv (rotBInvFiber Γ b) x₀ (forall_sameCycle_rotBInvFiber Γ b))

@[simp]
theorem blackCyclicOrder_apply (b : Γ.B) (x₀ : IncidentBlack Γ b) (k : Fin (Γ.blackDegree b)) :
    (blackCyclicOrder Γ b x₀ k).1 = (Γ.rotB⁻¹ ^ k.val) x₀.1 := by
  simp [blackCyclicOrder, cyclePowerEquiv_apply]

/-- Counterclockwise cyclic enumeration `Fin (Γ.whiteDegree w) ≃ IncidentWhite Γ w` starting at
`x₀`. -/
noncomputable def whiteCyclicOrder (w : Γ.W) (x₀ : IncidentWhite Γ w) :
    Fin (Γ.whiteDegree w) ≃ IncidentWhite Γ w :=
  (finCongr (Γ.whiteDegree_def w)).trans
    (cyclePowerEquiv (rotWFiber Γ w) x₀ (forall_sameCycle_rotWFiber Γ w))

@[simp]
theorem whiteCyclicOrder_apply (w : Γ.W) (x₀ : IncidentWhite Γ w) (k : Fin (Γ.whiteDegree w)) :
    (whiteCyclicOrder Γ w x₀ k).1 = (Γ.rotW ^ k.val) x₀.1 := by
  simp [whiteCyclicOrder, cyclePowerEquiv_apply]

/-- Full clockwise period around `b` fixes every incident edge. -/
theorem rotBInv_pow_blackDegree (b : Γ.B) (x : IncidentBlack Γ b) :
    (Γ.rotB⁻¹ ^ Γ.blackDegree b) x.1 = x.1 := by
  have h : ((rotBInvFiber Γ b) ^ Function.minimalPeriod (rotBInvFiber Γ b) x) x = x := by
    rw [Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod (rotBInvFiber Γ b) x
  rw [minimalPeriod_rotBInvFiber] at h
  simpa using congrArg Subtype.val h

/-- Full counterclockwise period around `w` fixes every incident edge. -/
theorem rotW_pow_whiteDegree (w : Γ.W) (x : IncidentWhite Γ w) :
    (Γ.rotW ^ Γ.whiteDegree w) x.1 = x.1 := by
  have h : ((rotWFiber Γ w) ^ Function.minimalPeriod (rotWFiber Γ w) x) x = x := by
    rw [Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod (rotWFiber Γ w) x
  rw [minimalPeriod_rotWFiber] at h
  simpa using congrArg Subtype.val h

end Incidence

/-! ### 2. Dimer Covers and Ciliations -/

section DimerAndCiliation

variable (Γ : BipartiteRibbonGraph.{u})

/-- A **dimer cover** (perfect matching) on a finite bipartite ribbon graph `Γ` is a subset of
edges covering each black vertex once and each white vertex once. -/
@[ext]
structure DimerCover where
  /-- Underlying finite set of matched edges. -/
  edges : Finset Γ.E
  /-- Every black vertex is incident to a unique edge in `edges`. -/
  existsUnique_black : ∀ b : Γ.B, ∃! e : Γ.E, e ∈ edges ∧ Γ.blackEnd e = b
  /-- Every white vertex is incident to a unique edge in `edges`. -/
  existsUnique_white : ∀ w : Γ.W, ∃! e : Γ.E, e ∈ edges ∧ Γ.whiteEnd e = w

namespace DimerCover

variable {Γ}

/-- Finite enumeration of dimer covers via injection into `Finset Γ.E`. -/
noncomputable instance instFintype : Fintype (DimerCover Γ) :=
  Fintype.ofInjective DimerCover.edges fun _ _ h ↦ DimerCover.ext h

/-- Decidable equality of dimer covers via their edge sets. -/
instance instDecidableEq : DecidableEq (DimerCover Γ) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.edges = M₂.edges) DimerCover.ext_iff.symm

/-- Unique matched edge incident to a black vertex `b` in `M`. -/
noncomputable def blackEdge (M : DimerCover Γ) (b : Γ.B) : IncidentBlack Γ b :=
  ⟨(M.existsUnique_black b).choose, (M.existsUnique_black b).choose_spec.1.2⟩

/-- Unique matched edge incident to a white vertex `w` in `M`. -/
noncomputable def whiteEdge (M : DimerCover Γ) (w : Γ.W) : IncidentWhite Γ w :=
  ⟨(M.existsUnique_white w).choose, (M.existsUnique_white w).choose_spec.1.2⟩

@[simp]
theorem blackEdge_mem (M : DimerCover Γ) (b : Γ.B) : (M.blackEdge b).1 ∈ M.edges :=
  (M.existsUnique_black b).choose_spec.1.1

@[simp]
theorem whiteEdge_mem (M : DimerCover Γ) (w : Γ.W) : (M.whiteEdge w).1 ∈ M.edges :=
  (M.existsUnique_white w).choose_spec.1.1

/-- Uniqueness characterization of `DimerCover.blackEdge`. -/
theorem eq_blackEdge_of_mem {M : DimerCover Γ} {e : Γ.E} {b : Γ.B}
    (he : e ∈ M.edges) (hb : Γ.blackEnd e = b) : e = (M.blackEdge b).1 :=
  (M.existsUnique_black b).choose_spec.2 e ⟨he, hb⟩

/-- Uniqueness characterization of `DimerCover.whiteEdge`. -/
theorem eq_whiteEdge_of_mem {M : DimerCover Γ} {e : Γ.E} {w : Γ.W}
    (he : e ∈ M.edges) (hw : Γ.whiteEnd e = w) : e = (M.whiteEdge w).1 :=
  (M.existsUnique_white w).choose_spec.2 e ⟨he, hw⟩

/-- Bijection `Γ.B ≃ Γ.W` induced by a dimer cover `M`. -/
noncomputable def toEquiv (M : DimerCover Γ) : Γ.B ≃ Γ.W where
  toFun b := Γ.whiteEnd (M.blackEdge b).1
  invFun w := Γ.blackEnd (M.whiteEdge w).1
  left_inv b := by
    have h := eq_whiteEdge_of_mem (M.blackEdge_mem b) rfl
    exact (congrArg Γ.blackEnd h.symm).trans (M.blackEdge b).2
  right_inv w := by
    have h := eq_blackEdge_of_mem (M.whiteEdge_mem w) rfl
    exact (congrArg Γ.whiteEnd h.symm).trans (M.whiteEdge w).2

@[simp]
theorem toEquiv_apply (M : DimerCover Γ) (b : Γ.B) :
    M.toEquiv b = Γ.whiteEnd (M.blackEdge b).1 := by rfl

@[simp]
theorem toEquiv_symm_apply (M : DimerCover Γ) (w : Γ.W) :
    M.toEquiv.symm w = Γ.blackEnd (M.whiteEdge w).1 := by rfl

@[simp]
theorem whiteEdge_toEquiv (M : DimerCover Γ) (b : Γ.B) :
    (M.whiteEdge (M.toEquiv b)).1 = (M.blackEdge b).1 :=
  (eq_whiteEdge_of_mem (M.blackEdge_mem b) rfl).symm

/-- Bijection `Γ.B ≃ M.edges` sending `b` to its unique matched edge. -/
noncomputable def blackEquivEdges (M : DimerCover Γ) : Γ.B ≃ M.edges where
  toFun b := ⟨(M.blackEdge b).1, M.blackEdge_mem b⟩
  invFun e := Γ.blackEnd e.1
  left_inv b := (M.blackEdge b).2
  right_inv e := Subtype.ext (eq_blackEdge_of_mem e.2 rfl).symm

/-- Every dimer cover has `Fintype.card Γ.B` edges. -/
theorem card_edges (M : DimerCover Γ) : M.edges.card = Fintype.card Γ.B := by
  simpa using (Fintype.card_congr M.blackEquivEdges).symm

/-- Existence of a dimer cover implies `|B| = |W|`. -/
theorem card_black_eq_card_white (M : DimerCover Γ) :
    Fintype.card Γ.B = Fintype.card Γ.W :=
  Fintype.card_congr M.toEquiv

/-- Permutation `σ ∈ Sym(ι)` associated to a dimer cover `M` under vertex labelings
`bIdx : ι ≃ Γ.B` and `wIdx : ι ≃ Γ.W` (`b_k` is matched to `w_{σ(k)}`). -/
noncomputable def matchingPerm {ι : Type*} (M : DimerCover Γ)
    (bIdx : ι ≃ Γ.B) (wIdx : ι ≃ Γ.W) : Equiv.Perm ι :=
  bIdx.trans (M.toEquiv.trans wIdx.symm)

@[simp]
theorem matchingPerm_apply {ι : Type*} (M : DimerCover Γ)
    (bIdx : ι ≃ Γ.B) (wIdx : ι ≃ Γ.W) (i : ι) :
    M.matchingPerm bIdx wIdx i = wIdx.symm (M.toEquiv (bIdx i)) := by rfl

end DimerCover

/-- A **ciliation** on a bipartite ribbon graph `Γ` selects a starting incident edge at every
black and white vertex, ordering incident edges clockwise (`Γ.rotB⁻¹`) at black vertices and
counterclockwise (`Γ.rotW`) at white vertices. -/
@[ext]
structure Ciliation where
  /-- First incident edge in the clockwise order at each black vertex. -/
  firstBlack : ∀ b : Γ.B, IncidentBlack Γ b
  /-- First incident edge in the counterclockwise order at each white vertex. -/
  firstWhite : ∀ w : Γ.W, IncidentWhite Γ w

namespace Ciliation

variable {Γ}

/-- Clockwise linear ordering `Fin (Γ.blackDegree b) ≃ IncidentBlack Γ b` induced by `cil`. -/
noncomputable def blackOrder (cil : Ciliation Γ) (b : Γ.B) :
    Fin (Γ.blackDegree b) ≃ IncidentBlack Γ b :=
  blackCyclicOrder Γ b (cil.firstBlack b)

/-- Counterclockwise linear ordering `Fin (Γ.whiteDegree w) ≃ IncidentWhite Γ w` induced by
`cil`. -/
noncomputable def whiteOrder (cil : Ciliation Γ) (w : Γ.W) :
    Fin (Γ.whiteDegree w) ≃ IncidentWhite Γ w :=
  whiteCyclicOrder Γ w (cil.firstWhite w)

@[simp]
theorem blackOrder_apply (cil : Ciliation Γ) (b : Γ.B) (k : Fin (Γ.blackDegree b)) :
    (cil.blackOrder b k).1 = (Γ.rotB⁻¹ ^ k.val) (cil.firstBlack b).1 :=
  blackCyclicOrder_apply Γ b (cil.firstBlack b) k

@[simp]
theorem whiteOrder_apply (cil : Ciliation Γ) (w : Γ.W) (k : Fin (Γ.whiteDegree w)) :
    (cil.whiteOrder w k).1 = (Γ.rotW ^ k.val) (cil.firstWhite w).1 :=
  whiteCyclicOrder_apply Γ w (cil.firstWhite w) k

/-- Position `0, …, d_b - 1` of an edge `e` in the clockwise ciliation order at `Γ.blackEnd e`. -/
noncomputable def blackPos (cil : Ciliation Γ) (e : Γ.E) : Fin (Γ.blackDegree (Γ.blackEnd e)) :=
  (cil.blackOrder (Γ.blackEnd e)).symm ⟨e, rfl⟩

/-- Position `0, …, d_w - 1` of an edge `e` in the counterclockwise ciliation order at
`Γ.whiteEnd e`. -/
noncomputable def whitePos (cil : Ciliation Γ) (e : Γ.E) : Fin (Γ.whiteDegree (Γ.whiteEnd e)) :=
  (cil.whiteOrder (Γ.whiteEnd e)).symm ⟨e, rfl⟩

/-- Definitional unfolding of `Ciliation.blackOrder`. -/
theorem blackOrder_def (cil : Ciliation Γ) (b : Γ.B) :
    cil.blackOrder b = blackCyclicOrder Γ b (cil.firstBlack b) := by rfl

/-- Definitional unfolding of `Ciliation.whiteOrder`. -/
theorem whiteOrder_def (cil : Ciliation Γ) (w : Γ.W) :
    cil.whiteOrder w = whiteCyclicOrder Γ w (cil.firstWhite w) := by rfl

/-- Definitional unfolding of `Ciliation.blackPos`. -/
theorem blackPos_def (cil : Ciliation Γ) (e : Γ.E) :
    cil.blackPos e = (cil.blackOrder (Γ.blackEnd e)).symm ⟨e, rfl⟩ := by rfl

/-- Definitional unfolding of `Ciliation.whitePos`. -/
theorem whitePos_def (cil : Ciliation Γ) (e : Γ.E) :
    cil.whitePos e = (cil.whiteOrder (Γ.whiteEnd e)).symm ⟨e, rfl⟩ := by rfl

/-- Single clockwise ciliation **click** at a black vertex `b₀`, advancing `firstBlack b₀` by
`rotBInvFiber Γ b₀`. -/
def clickBlack (cil : Ciliation Γ) (b₀ : Γ.B) : Ciliation Γ where
  firstBlack b :=
    if h : b = b₀ then h ▸ rotBInvFiber Γ b₀ (cil.firstBlack b₀) else cil.firstBlack b
  firstWhite := cil.firstWhite

@[simp]
theorem clickBlack_firstBlack_self (cil : Ciliation Γ) (b₀ : Γ.B) :
    (cil.clickBlack b₀).firstBlack b₀ = rotBInvFiber Γ b₀ (cil.firstBlack b₀) := by
  change (if h : b₀ = b₀ then h ▸ rotBInvFiber Γ b₀ (cil.firstBlack b₀) else
    cil.firstBlack b₀) = _
  simp

theorem clickBlack_firstBlack_of_ne (cil : Ciliation Γ) {b b₀ : Γ.B} (h : b ≠ b₀) :
    (cil.clickBlack b₀).firstBlack b = cil.firstBlack b := by
  change (if h' : b = b₀ then h' ▸ rotBInvFiber Γ b₀ (cil.firstBlack b₀) else
    cil.firstBlack b) = _
  simp [h]

@[simp]
theorem clickBlack_firstWhite (cil : Ciliation Γ) (b₀ : Γ.B) :
    (cil.clickBlack b₀).firstWhite = cil.firstWhite := by rfl

/-- Single counterclockwise ciliation **click** at a white vertex `w₀`, advancing `firstWhite w₀`
by `rotWFiber Γ w₀`. -/
def clickWhite (cil : Ciliation Γ) (w₀ : Γ.W) : Ciliation Γ where
  firstBlack := cil.firstBlack
  firstWhite w :=
    if h : w = w₀ then h ▸ rotWFiber Γ w₀ (cil.firstWhite w₀) else cil.firstWhite w

@[simp]
theorem clickWhite_firstWhite_self (cil : Ciliation Γ) (w₀ : Γ.W) :
    (cil.clickWhite w₀).firstWhite w₀ = rotWFiber Γ w₀ (cil.firstWhite w₀) := by
  change (if h : w₀ = w₀ then h ▸ rotWFiber Γ w₀ (cil.firstWhite w₀) else
    cil.firstWhite w₀) = _
  simp

theorem clickWhite_firstWhite_of_ne (cil : Ciliation Γ) {w w₀ : Γ.W} (h : w ≠ w₀) :
    (cil.clickWhite w₀).firstWhite w = cil.firstWhite w := by
  change (if h' : w = w₀ then h' ▸ rotWFiber Γ w₀ (cil.firstWhite w₀) else
    cil.firstWhite w) = _
  simp [h]

@[simp]
theorem clickWhite_firstBlack (cil : Ciliation Γ) (w₀ : Γ.W) :
    (cil.clickWhite w₀).firstBlack = cil.firstBlack := by rfl

end Ciliation

/-- Canonical **positive ciliation** associated to a reference dimer cover `ℛ`, pointing the
cilium at both endpoints of each reference edge `b → w` into the face on the right of `b → w` so
that the reference edge appears last (`d_v - 1`) in both vertex orders. -/
noncomputable def DimerCover.ciliation {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ) :
    Ciliation Γ where
  firstBlack b := rotBInvFiber Γ b (R.blackEdge b)
  firstWhite w := rotWFiber Γ w (R.whiteEdge w)

@[simp]
theorem DimerCover.ciliation_firstBlack {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (b : Γ.B) :
    R.ciliation.firstBlack b = rotBInvFiber Γ b (R.blackEdge b) := by rfl

@[simp]
theorem DimerCover.ciliation_firstWhite {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (w : Γ.W) :
    R.ciliation.firstWhite w = rotWFiber Γ w (R.whiteEdge w) := by rfl

/-- Under `R.ciliation`, the reference edge at `b` sits at the last index `Γ.blackDegree b - 1`. -/
theorem DimerCover.ciliation_blackOrder_last {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (b : Γ.B) :
    R.ciliation.blackOrder b ⟨Γ.blackDegree b - 1, Nat.sub_lt (Γ.blackDegree_pos b) zero_lt_one⟩ =
      R.blackEdge b := by
  ext
  rw [Ciliation.blackOrder_apply, DimerCover.ciliation]
  change (Γ.rotB⁻¹ ^ (Γ.blackDegree b - 1)) (Γ.rotB⁻¹ (R.blackEdge b).1) = (R.blackEdge b).1
  have hpow : (Γ.rotB⁻¹ ^ (Γ.blackDegree b - 1)) (Γ.rotB⁻¹ (R.blackEdge b).1) =
      (Γ.rotB⁻¹ ^ Γ.blackDegree b) (R.blackEdge b).1 := by
    conv_rhs => rw [← Nat.sub_add_cancel (Γ.blackDegree_pos b), pow_succ, Equiv.Perm.mul_apply]
  exact hpow.trans (rotBInv_pow_blackDegree Γ b (R.blackEdge b))

/-- Under `R.ciliation`, the reference edge at `w` sits at the last index `Γ.whiteDegree w - 1`. -/
theorem DimerCover.ciliation_whiteOrder_last {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    (w : Γ.W) :
    R.ciliation.whiteOrder w ⟨Γ.whiteDegree w - 1, Nat.sub_lt (Γ.whiteDegree_pos w) zero_lt_one⟩ =
      R.whiteEdge w := by
  ext
  rw [Ciliation.whiteOrder_apply, DimerCover.ciliation]
  change (Γ.rotW ^ (Γ.whiteDegree w - 1)) (Γ.rotW (R.whiteEdge w).1) = (R.whiteEdge w).1
  have hpow : (Γ.rotW ^ (Γ.whiteDegree w - 1)) (Γ.rotW (R.whiteEdge w).1) =
      (Γ.rotW ^ Γ.whiteDegree w) (R.whiteEdge w).1 := by
    conv_rhs => rw [← Nat.sub_add_cancel (Γ.whiteDegree_pos w), pow_succ, Equiv.Perm.mul_apply]
  exact hpow.trans (rotW_pow_whiteDegree Γ w (R.whiteEdge w))

@[simp]
theorem DimerCover.ciliation_blackPos_ref {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    {e : Γ.E} (he : e ∈ R.edges) :
    (R.ciliation.blackPos e).val = Γ.blackDegree (Γ.blackEnd e) - 1 := by
  have heq : (⟨e, rfl⟩ : IncidentBlack Γ (Γ.blackEnd e)) = R.blackEdge (Γ.blackEnd e) :=
    Subtype.ext (R.eq_blackEdge_of_mem he rfl)
  rw [Ciliation.blackPos, heq, ← R.ciliation_blackOrder_last (Γ.blackEnd e),
    Equiv.symm_apply_apply]

@[simp]
theorem DimerCover.ciliation_whitePos_ref {Γ : BipartiteRibbonGraph.{u}} (R : DimerCover Γ)
    {e : Γ.E} (he : e ∈ R.edges) :
    (R.ciliation.whitePos e).val = Γ.whiteDegree (Γ.whiteEnd e) - 1 := by
  have heq : (⟨e, rfl⟩ : IncidentWhite Γ (Γ.whiteEnd e)) = R.whiteEdge (Γ.whiteEnd e) :=
    Subtype.ext (R.eq_whiteEdge_of_mem he rfl)
  rw [Ciliation.whitePos, heq, ← R.ciliation_whiteOrder_last (Γ.whiteEnd e),
    Equiv.symm_apply_apply]

end DimerAndCiliation

/-! ### 3. Graph Connections and Loop Monodromy -/

section Connections

/-- A rank-`N` matrix-valued **graph connection** on `Γ` assigns an `N × N` matrix `Φ e` over `R`
to each black-to-white edge `e : Γ.E`. -/
abbrev GraphConnection (Γ : BipartiteRibbonGraph.{u}) (N : ℕ) (R : Type v) :=
  Γ.E → Matrix (Fin N) (Fin N) R

/-- A **`GL_N` graph connection** on `Γ` assigns an invertible `N × N` matrix `ϕ_{b,w} ∈ GL_N(R)`
to each edge `e : Γ.E`, with white-to-black transport defined by `(ϕ e)⁻¹`. -/
abbrev GLConnection (Γ : BipartiteRibbonGraph.{u}) (N : ℕ) (R : Type v) [CommRing R] :=
  Γ.E → Matrix.GeneralLinearGroup (Fin N) R

/-- Underlying matrix connection of a `GL_N` connection. -/
def GLConnection.toGraphConnection {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} {R : Type v} [CommRing R]
    (Φ : GLConnection Γ N R) : GraphConnection Γ N R :=
  fun e ↦ (Φ e).1

@[simp]
theorem GLConnection.toGraphConnection_apply {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} {R : Type v}
    [CommRing R] (Φ : GLConnection Γ N R) (e : Γ.E) :
    Φ.toGraphConnection e = (Φ e).1 := by rfl

/-- An alternating **bipartite loop** `b₁ → w₁ → b₂ → w₂ → ⋯ → b_n → w_n → b₁` of `2n` edges in `Γ`,
represented by `n` forward (`b_r → w_r`) edges `forwardEdge r` and `n` backward (`w_r → b_{r+1}`)
edges `backwardEdge r`. -/
structure BipartiteLoop (Γ : BipartiteRibbonGraph.{u}) (n : ℕ) where
  /-- Positive half-length `0 < n`. -/
  pos : 0 < n
  /-- Forward edge `b_r → w_r` at step `r`. -/
  forwardEdge : Fin n → Γ.E
  /-- Backward edge `w_r → b_{r+1}` at step `r`. -/
  backwardEdge : Fin n → Γ.E
  /-- Shared white endpoint `w_r` of `forwardEdge r` and `backwardEdge r`. -/
  whiteEnd_eq : ∀ r : Fin n, Γ.whiteEnd (forwardEdge r) = Γ.whiteEnd (backwardEdge r)
  /-- Shared black endpoint `b_{r+1}` of `backwardEdge r` and `forwardEdge (r + 1 mod n)`. -/
  blackEnd_eq : ∀ r : Fin n,
    Γ.blackEnd (backwardEdge r) = Γ.blackEnd (forwardEdge ⟨(r.val + 1) % n, Nat.mod_lt _ pos⟩)

/-- **Loop monodromy** `mon(loop) = ϕ_{b₁,w₁} ϕ_{w₁,b₂} ⋯ ϕ_{b_n,w_n} ϕ_{w_n,b₁}` (with
`ϕ_{w,b} = ϕ_{b,w}⁻¹`) of a `GL_N` connection along a bipartite loop. -/
def GLConnection.monodromy {Γ : BipartiteRibbonGraph.{u}} {N n : ℕ} {R : Type v} [CommRing R]
    (Φ : GLConnection Γ N R) (L : BipartiteLoop Γ n) : Matrix.GeneralLinearGroup (Fin N) R :=
  (List.ofFn fun r : Fin n ↦ Φ (L.forwardEdge r) * (Φ (L.backwardEdge r))⁻¹).prod

/-- Definitional unfolding of `GLConnection.monodromy`. -/
theorem GLConnection.monodromy_def {Γ : BipartiteRibbonGraph.{u}} {N n : ℕ} {R : Type v}
    [CommRing R] (Φ : GLConnection Γ N R) (L : BipartiteLoop Γ n) :
    Φ.monodromy L =
      (List.ofFn fun r : Fin n ↦ Φ (L.forwardEdge r) * (Φ (L.backwardEdge r))⁻¹).prod :=
  by rfl

/-- Underlying `N × N` matrix of `GLConnection.monodromy`. -/
def GLConnection.monodromyMatrix {Γ : BipartiteRibbonGraph.{u}} {N n : ℕ} {R : Type v} [CommRing R]
    (Φ : GLConnection Γ N R) (L : BipartiteLoop Γ n) : Matrix (Fin N) (Fin N) R :=
  (Φ.monodromy L).1

/-- Definitional unfolding of `GLConnection.monodromyMatrix`. -/
theorem GLConnection.monodromyMatrix_def {Γ : BipartiteRibbonGraph.{u}} {N n : ℕ} {R : Type v}
    [CommRing R] (Φ : GLConnection Γ N R) (L : BipartiteLoop Γ n) :
    Φ.monodromyMatrix L = (Φ.monodromy L).1 := by rfl

end Connections

end Papers.arxiv_2408_12066
end
