module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.TriangleTreeBijection

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spatial Integral Invariance, Triangle-Tree Enumeration, and Small-Order Evaluations

This module proves isomorphism invariance of `graphSpatialIntegral`
(`graphSpatialIntegral_congr_iso`), defines `TriDiagram.spatialIntegral`, enumerates minimal and
maximal triangle trees (`card_minTriTreeDiagrams`, `card_maxTriTreeDiagrams` `(2.27)`), proves the
general super-triangle tree generating polynomial identity `sum_superTriangleTrees_pow` (`(2.28)`
repaired), and evaluates the `k = 1` and `k = 2` super-triangle tree spatial-integral sums under
standard Lean axioms (`arXiv:2407.11667`, Section 2.2, Section 5.2, and Section 7.3).

## Main declarations

- `Papers.«arxiv-2407.11667».graphSpatialIntegral_congr_iso`,
  `Papers.«arxiv-2407.11667».TriDiagram.spatialIntegral`: isomorphism invariance of spatial graph
  integrals and canonical diagram spatial integral `H^{(α)}(D)`.
- `Papers.«arxiv-2407.11667».minTriTreeEquiv`,
  `Papers.«arxiv-2407.11667».card_minTriTreeDiagrams`,
  `Papers.«arxiv-2407.11667».TriDiagram.IsMinTriTree.spatialIntegral_eq`: minimal triangle-tree
  bijection (`6 ^ (k - 1)` diagrams) and spatial integral evaluation.
- `Papers.«arxiv-2407.11667».card_maxTriTreeDiagrams`: `(2.27)` exact maximal triangle-tree count
  `maxTreeDiagramCount k 3 = 2^{k - 1} 3^k (2 k + 1)^{k - 2}`.
- `Papers.«arxiv-2407.11667».sum_superTriangleTrees_pow`: `(2.28)` exact generating polynomial
  `homogTriangleTreePoly k s` over `IsSuperTriangleTree`.
- `Papers.«arxiv-2407.11667».TriDiagram.IsMaxTriTree.spatialIntegral_two_eq`,
  `Papers.«arxiv-2407.11667».sum_superTriangleTrees_one_spatialIntegral`,
  `Papers.«arxiv-2407.11667».sum_superTriangleTrees_two_spatialIntegral`: exact `k = 1` and `k = 2`
  diagram spatial integral evaluations.

## Source correspondence

`LTWT-06-26.tex`:
- `(2.25)–(2.28)`, Section 5.2 `(5.10)–(5.14)`, and Section 7.3 `(7.11)–(7.14)`.

## Formalization notes

- In `(2.28)`, combining `Q_σ = 6^{k - u}` from `(7.13)` with `t_u^{(3)} = 2^{u - 1} 3^u
  (2 u + 1)^{u - 2}` from `(7.14)` yields prefactor `(1 / 2) 6^k` (`homogTriangleTreePoly`), whereas
  `(2.28)` prints `(1 / 3) 6^{u - 1}` (`printedTrianglePrefactor_ne_homogTriangleTreePoly`).
-/

public section

namespace Papers.arxiv_2407_11667

open MeasureTheory Function
open scoped BigOperators

/-! ### 1. Isomorphism Invariance of `graphSpatialIntegral` and `TriDiagram.spatialIntegral` -/

section SpatialIso

private lemma exists_permZero_diff_mp {V : ℕ} (σ : Equiv.Perm (Fin (V + 1))) (h0 : σ 0 = 0) :
    ∃ Φ : (Fin V → ℝ) ≃ᵐ (Fin V → ℝ),
      MeasurePreserving Φ volume volume ∧
      ∀ (y : Fin V → ℝ) (u : Fin (V + 1)),
        Fin.cons (α := fun _ ↦ ℝ) 0 (Φ y) (σ u) = Fin.cons (α := fun _ ↦ ℝ) 0 y u := by
  have h0_symm : σ.symm 0 = 0 := σ.symm_apply_eq.mpr h0.symm
  let τ : Equiv.Perm (Fin V) :=
    { toFun := fun i ↦ (σ i.succ).pred (fun h ↦ i.succ_ne_zero (σ.injective (h.trans h0.symm)))
      invFun := fun i ↦ (σ.symm i.succ).pred
        (fun h ↦ i.succ_ne_zero (σ.symm.injective (h.trans h0_symm.symm)))
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp }
  let Φ : (Fin V → ℝ) ≃ᵐ (Fin V → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin V ↦ ℝ) τ.symm).symm
  have hmp : MeasurePreserving Φ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin V ↦ ℝ) τ.symm).symm
  refine ⟨Φ, hmp, fun y u ↦ ?_⟩
  refine Fin.cases ?_ (fun i ↦ ?_) u
  · rw [h0]; rfl
  · have hs : σ i.succ = (τ i).succ :=
      (Fin.succ_pred (σ i.succ) (fun h ↦ i.succ_ne_zero (σ.injective (h.trans h0.symm)))).symm
    rw [hs, Fin.cons_succ, Fin.cons_succ]
    change y (τ.symm (τ i)) = y i
    exact congrArg y (τ.symm_apply_apply i)

private lemma exists_swapZeroSucc_diff_mp {M : ℕ} (k₀ : Fin (M + 1)) :
    ∃ Φ : (Fin (M + 1) → ℝ) ≃ᵐ (Fin (M + 1) → ℝ),
      MeasurePreserving Φ volume volume ∧
      ∀ (y : Fin (M + 1) → ℝ) (u v : Fin (M + 2)),
        Fin.cons (α := fun _ ↦ ℝ) 0 (Φ y) (Equiv.swap 0 k₀.succ u) -
          Fin.cons (α := fun _ ↦ ℝ) 0 (Φ y) (Equiv.swap 0 k₀.succ v) =
          Fin.cons (α := fun _ ↦ ℝ) 0 y u - Fin.cons (α := fun _ ↦ ℝ) 0 y v := by
  let S₁ : (ℝ × (Fin M → ℝ)) ≃ᵐ (ℝ × (Fin M → ℝ)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl (Fin M → ℝ))
  let S₂ : (ℝ × (Fin M → ℝ)) ≃ᵐ (ℝ × (Fin M → ℝ)) :=
    { toFun := fun p ↦ (p.1, p.2 + fun _ ↦ p.1)
      invFun := fun p ↦ (p.1, p.2 - fun _ ↦ p.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk
        (measurable_snd.add (Measurable.of_eval fun _ : Fin M ↦ measurable_fst))
      measurable_invFun := measurable_fst.prodMk
        (measurable_snd.sub (Measurable.of_eval fun _ : Fin M ↦ measurable_fst)) }
  have hmp₁ : MeasurePreserving S₁ (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hmp₂ : MeasurePreserving S₂ (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.add (Measurable.of_eval fun _ : Fin M ↦ measurable_fst))
      (ae_of_all _ fun s ↦ (measurePreserving_add_right volume (fun _ : Fin M ↦ s)).map_eq)
  let ek : (Fin (M + 1) → ℝ) ≃ᵐ (ℝ × (Fin M → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) k₀
  have hmp_ek : MeasurePreserving ek volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) k₀
  let Φ : (Fin (M + 1) → ℝ) ≃ᵐ (Fin (M + 1) → ℝ) :=
    ((ek.trans S₁).trans S₂).trans ek.symm
  have hmp : MeasurePreserving Φ volume volume := by
    simpa only [Φ, MeasurableEquiv.coe_trans] using
      hmp_ek.symm.comp (hmp₂.comp (hmp₁.comp hmp_ek))
  have hΦ_val : ∀ (y : Fin (M + 1) → ℝ) (i : Fin (M + 1)),
      Φ y i = (if i = k₀ then 0 else y i) - y k₀ := fun y i ↦ by
    change Fin.insertNth (α := fun _ ↦ ℝ) k₀ (-y k₀)
      ((fun j ↦ y (k₀.succAbove j)) + fun _ ↦ -y k₀) i = _
    by_cases hik : i = k₀
    · subst hik; simp [sub_eq_add_neg]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [Fin.insertNth_apply_succAbove]
      simp [Fin.succAbove_ne, sub_eq_add_neg]
  have hcons : ∀ (y : Fin (M + 1) → ℝ) (w : Fin (M + 2)),
      Fin.cons (α := fun _ ↦ ℝ) 0 (Φ y) w =
        Fin.cons (α := fun _ ↦ ℝ) 0 y (Equiv.swap 0 k₀.succ w) - y k₀ := fun y w ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) w
    · rw [Fin.cons_zero, Equiv.swap_apply_left, Fin.cons_succ, sub_self]
    · rw [Fin.cons_succ, hΦ_val]
      by_cases hik : i = k₀
      · subst hik; simp only [↓reduceIte, Equiv.swap_apply_right, Fin.cons_zero]
      · have hne0 : i.succ ≠ 0 := i.succ_ne_zero
        have hnek : i.succ ≠ k₀.succ := fun h ↦ hik (Fin.succ_inj.mp h)
        simp only [hik, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne0 hnek, Fin.cons_succ]
  refine ⟨Φ, hmp, fun y u v ↦ ?_⟩
  rw [hcons y (Equiv.swap 0 k₀.succ u), hcons y (Equiv.swap 0 k₀.succ v),
    Equiv.swap_apply_self, Equiv.swap_apply_self]
  ring

private lemma exists_perm_diff_mp {V : ℕ} (σ : Equiv.Perm (Fin (V + 1))) :
    ∃ Φ : (Fin V → ℝ) ≃ᵐ (Fin V → ℝ),
      MeasurePreserving Φ volume volume ∧
      ∀ (y : Fin V → ℝ) (u v : Fin (V + 1)),
        Fin.cons (α := fun _ ↦ ℝ) 0 (Φ y) (σ u) - Fin.cons (α := fun _ ↦ ℝ) 0 (Φ y) (σ v) =
          Fin.cons (α := fun _ ↦ ℝ) 0 y u - Fin.cons (α := fun _ ↦ ℝ) 0 y v := by
  by_cases h0 : σ 0 = 0
  · obtain ⟨Φ, hmp, hΦ⟩ := exists_permZero_diff_mp σ h0
    exact ⟨Φ, hmp, fun y u v ↦ by rw [hΦ, hΦ]⟩
  · rcases V with _ | M
    · exact absurd (Fin.eq_zero (σ 0)) h0
    · let k₀ : Fin (M + 1) := (σ 0).pred h0
      have hk₀ : k₀.succ = σ 0 := Fin.succ_pred (σ 0) h0
      let τ₁ : Equiv.Perm (Fin (M + 2)) := Equiv.swap 0 k₀.succ
      let τ₀ : Equiv.Perm (Fin (M + 2)) := τ₁ * σ
      have hτ₀_zero : τ₀ 0 = 0 := by
        change Equiv.swap 0 k₀.succ (σ 0) = 0; rw [← hk₀, Equiv.swap_apply_right]
      obtain ⟨Φ₀, hmp₀, hΦ₀⟩ := exists_permZero_diff_mp τ₀ hτ₀_zero
      obtain ⟨Φ₁, hmp₁, hΦ₁⟩ := exists_swapZeroSucc_diff_mp k₀
      refine ⟨Φ₀.trans Φ₁, hmp₁.comp hmp₀, fun y u v ↦ ?_⟩
      have hσ_eq : ∀ w : Fin (M + 2), σ w = Equiv.swap 0 k₀.succ (τ₀ w) := fun w ↦ by
        change σ w = Equiv.swap 0 k₀.succ (Equiv.swap 0 k₀.succ (σ w))
        rw [Equiv.swap_apply_self]
      rw [MeasurableEquiv.trans_apply, hσ_eq u, hσ_eq v, hΦ₁ (Φ₀ y) (τ₀ u) (τ₀ v),
        hΦ₀ y u, hΦ₀ y v]

/-- **Isomorphism Invariance of `graphSpatialIntegral`**: if `iso : G₁ ≃g G₂` is a graph
isomorphism on `Fin (V + 1)` and `mult₂ (e.map iso) = mult₁ e` for every edge `e ∈ G₁.edgeFinset`,
then `graphSpatialIntegral α ψ G₁ mult₁ = graphSpatialIntegral α ψ G₂ mult₂`. -/
theorem graphSpatialIntegral_congr_iso {V : ℕ} (α : ℝ) (ψ : ℝ → ℝ)
    (G₁ G₂ : SimpleGraph (Fin (V + 1))) [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (iso : G₁ ≃g G₂) {mult₁ mult₂ : Sym2 (Fin (V + 1)) → ℕ}
    (hmult : ∀ e ∈ G₁.edgeFinset, mult₂ (e.map iso) = mult₁ e) :
    graphSpatialIntegral α ψ G₁ mult₁ = graphSpatialIntegral α ψ G₂ mult₂ := by
  classical
  obtain ⟨Φ, hmp, hdiff⟩ := exists_perm_diff_mp iso.toEquiv
  rw [graphSpatialIntegral_def, graphSpatialIntegral_def,
    ← hmp.integral_comp' (fun z : Fin V → ℝ ↦
      ∏ e₂ ∈ G₂.edgeFinset, sym2RealEdgeKernel α ψ (mult₂ e₂) (Fin.cons 0 z) e₂)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  refine Finset.prod_bij (fun e₁ _ ↦ e₁.map iso) ?_ ?_ ?_ ?_
  · intro e₁ he₁; induction e₁ using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₁
    rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact iso.map_rel_iff.mpr he₁
  · intro _ _ _ _ h; exact Sym2.map.injective iso.injective h
  · intro e₂ he₂; induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₂
    refine ⟨s(iso.symm u₂, iso.symm v₂), ?_, by simp⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact iso.symm.map_rel_iff.mpr he₂
  · intro e₁ he₁; rw [hmult e₁ he₁]; induction e₁ using Sym2.ind with | _ u v =>
    rw [Sym2.map_mk, sym2RealEdgeKernel_mk, sym2RealEdgeKernel_mk]
    change edgeKernel α ψ _ _ = edgeKernel α ψ _ |Fin.cons (α := fun _ ↦ ℝ) 0 (Φ y) (iso.toEquiv u)
      - Fin.cons (α := fun _ ↦ ℝ) 0 (Φ y) (iso.toEquiv v)|
    rw [hdiff y u v]

/-- Spatial kernel integral `H^{(α)}(D)` of a normalized triangle diagram `D`. -/
noncomputable def TriDiagram.spatialIntegral {k : ℕ} (D : TriDiagram k) (α : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  if hV : 1 ≤ D.V then
    let eFin : Fin ((D.V - 1) + 1) ≃ Fin D.V := finCongr (Nat.sub_add_cancel hV)
    graphSpatialIntegral α ψ (D.graph.comap eFin) (fun e ↦ D.mult (e.map eFin))
  else 0

/-- Definitional unfolding of `TriDiagram.spatialIntegral`. -/
theorem TriDiagram.spatialIntegral_def {k : ℕ} (D : TriDiagram k) (α : ℝ) (ψ : ℝ → ℝ) :
    D.spatialIntegral α ψ =
      if hV : 1 ≤ D.V then
        let eFin : Fin ((D.V - 1) + 1) ≃ Fin D.V := finCongr (Nat.sub_add_cancel hV)
        graphSpatialIntegral α ψ (D.graph.comap eFin) (fun e ↦ D.mult (e.map eFin))
      else 0 := by
  unfold TriDiagram.spatialIntegral; rfl

/-- Isomorphism reduction for `TriDiagram.spatialIntegral`: if `D.graph ≃g G` for
`G : SimpleGraph (Fin (M + 1))` preserving edge multiplicities, then
`D.spatialIntegral α ψ = graphSpatialIntegral α ψ G mult`. -/
theorem TriDiagram.spatialIntegral_eq_of_iso {k M : ℕ} (D : TriDiagram k) (α : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Fin (M + 1))) [Fintype G.edgeSet] (mult : Sym2 (Fin (M + 1)) → ℕ)
    (iso : D.graph ≃g G) (hmult : ∀ e ∈ D.graph.edgeFinset, mult (e.map iso) = D.mult e) :
    D.spatialIntegral α ψ = graphSpatialIntegral α ψ G mult := by
  classical
  have hV_card : D.V = M + 1 := by
    have hc := Fintype.card_congr iso.toEquiv
    rwa [Fintype.card_fin, Fintype.card_fin] at hc
  have hV1 : 1 ≤ D.V := by omega
  rw [D.spatialIntegral_def]; simp only [hV1, ↓reduceDIte]
  have hM : D.V - 1 = M := by omega
  let eFin : Fin ((D.V - 1) + 1) ≃ Fin D.V := finCongr (Nat.sub_add_cancel hV1)
  have hgen : ∀ (N : ℕ) (_ : N = M) (G₀ : SimpleGraph (Fin (N + 1))) [Fintype G₀.edgeSet]
      (m₀ : Sym2 (Fin (N + 1)) → ℕ) (iso₀ : G₀ ≃g G),
      (∀ e ∈ G₀.edgeFinset, mult (e.map iso₀) = m₀ e) →
      graphSpatialIntegral α ψ G₀ m₀ = graphSpatialIntegral α ψ G mult := by
    rintro _ rfl G₀ _ m₀ iso₀ hm₀
    exact graphSpatialIntegral_congr_iso α ψ G₀ G iso₀ hm₀
  let iso_e : (D.graph.comap eFin) ≃g D.graph := { toEquiv := eFin, map_rel_iff' := Iff.rfl }
  exact hgen (D.V - 1) hM (D.graph.comap eFin) (fun e ↦ D.mult (e.map eFin))
    (iso_e.trans iso) fun e he ↦ by
      have heD : e.map eFin ∈ D.graph.edgeFinset := by
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
        exact SimpleGraph.mem_edgeFinset.mp he
      have hmap_eq : e.map (iso_e.trans iso) = (e.map eFin).map iso := by
        induction e using Sym2.ind with | _ u v => rfl
      rw [hmap_eq]; exact hmult (e.map eFin) heD

end SpatialIso

/-! ### 2. Minimal and Maximal Triangle-Tree Enumeration (`6 ^ (k - 1)` and `(2.27)`) -/

section MinAndMaxTriEnum

private lemma first_tri_vmap_val {k : ℕ} (hk : 1 ≤ k) (D : TriDiagram k) (a : Fin 3) :
    (D.vmap ⟨0, hk⟩ a).1 = a.1 := by
  have hV3 : 3 ≤ D.V := D.three_le_V hk
  have h0 : (D.vmap ⟨0, hk⟩ 0).1 = 0 := by
    by_contra hne
    have hlt0 : (⟨0, by omega⟩ : Fin D.V) < D.vmap ⟨0, hk⟩ 0 := Nat.pos_of_ne_zero hne
    obtain ⟨j', a', hlt, _⟩ := D.canonical ⟨0, hk⟩ 0 ⟨0, by omega⟩ hlt0
    change 3 * j'.1 + a'.1 < 3 * 0 + 0 at hlt
    omega
  have h1 : (D.vmap ⟨0, hk⟩ 1).1 = 1 := by
    have hne0 : (D.vmap ⟨0, hk⟩ 1).1 ≠ 0 := fun h ↦
      D.proper ⟨0, hk⟩ 1 0 (by decide) (Fin.ext (h.trans h0.symm))
    by_contra hne1
    have hgt1 : (⟨1, by omega⟩ : Fin D.V) < D.vmap ⟨0, hk⟩ 1 := by
      change 1 < (D.vmap ⟨0, hk⟩ 1).1; omega
    obtain ⟨j', a', hlt, heq⟩ := D.canonical ⟨0, hk⟩ 1 ⟨1, by omega⟩ hgt1
    change 3 * j'.1 + a'.1 < 3 * 0 + 1 at hlt
    have hj'0 : j' = ⟨0, hk⟩ := Fin.ext (show j'.1 = 0 by omega)
    have ha'0 : a' = 0 := Fin.ext (show a'.1 = 0 by omega)
    subst hj'0; subst ha'0
    have hv : (D.vmap ⟨0, hk⟩ 0).1 = 1 := congrArg Fin.val heq
    omega
  have h2 : (D.vmap ⟨0, hk⟩ 2).1 = 2 := by
    have hne0 : (D.vmap ⟨0, hk⟩ 2).1 ≠ 0 := fun h ↦
      D.proper ⟨0, hk⟩ 2 0 (by decide) (Fin.ext (h.trans h0.symm))
    have hne1 : (D.vmap ⟨0, hk⟩ 2).1 ≠ 1 := fun h ↦
      D.proper ⟨0, hk⟩ 2 1 (by decide) (Fin.ext (h.trans h1.symm))
    by_contra hne2
    have hgt2 : (⟨2, by omega⟩ : Fin D.V) < D.vmap ⟨0, hk⟩ 2 := by
      change 2 < (D.vmap ⟨0, hk⟩ 2).1; omega
    obtain ⟨j', a', hlt, heq⟩ := D.canonical ⟨0, hk⟩ 2 ⟨2, by omega⟩ hgt2
    change 3 * j'.1 + a'.1 < 3 * 0 + 2 at hlt
    have hj'0 : j' = ⟨0, hk⟩ := Fin.ext (show j'.1 = 0 by omega)
    subst hj'0
    have ha' : a' = 0 ∨ a' = 1 := by
      rcases a' with ⟨av, hav⟩
      change 3 * 0 + av < 3 * 0 + 2 at hlt
      have hor : av = 0 ∨ av = 1 := by omega
      exact hor.imp (fun h ↦ Fin.ext h) (fun h ↦ Fin.ext h)
    rcases ha' with rfl | rfl
    · have hv : (D.vmap ⟨0, hk⟩ 0).1 = 2 := congrArg Fin.val heq; omega
    · have hv : (D.vmap ⟨0, hk⟩ 1).1 = 2 := congrArg Fin.val heq; omega
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- Explicit bijection between minimal triangle trees `D : TriDiagram k` (`D.V = 3`) and tuples of
`k - 1` permutations of `Fin 3` (`1 ≤ k`). -/
noncomputable def minTriTreeEquiv {k : ℕ} (hk : 1 ≤ k) :
    {D : TriDiagram k // D.IsMinTriTree} ≃ (Fin (k - 1) → Equiv.Perm (Fin 3)) where
  toFun D := fun i ↦
    let hV : D.1.V = 3 := (D.1.isMinTriTree_iff_V_eq_three).mp D.2
    let j : Fin k := ⟨i.1 + 1, by omega⟩
    let f : Fin 3 → Fin 3 := fun a ↦ finCongr hV (D.1.vmap j a)
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b hab ↦ by
        by_contra hne
        exact D.1.proper j a b hne ((finCongr hV).injective hab), rfl⟩)
  invFun perms :=
    ⟨{ V := 3
       vmap := fun j a ↦ if hj : j.1 = 0 then a else perms ⟨j.1 - 1, by omega⟩ a
       surj := fun v ↦ ⟨⟨0, hk⟩, v, by simp⟩
       canonical := fun j a v hv ↦ ⟨⟨0, hk⟩, v, by
         change 3 * 0 + v.1 < 3 * j.1 + a.1
         by_cases hj : j.1 = 0
         · simp only [hj, ↓reduceDIte] at hv
           have hv' : v.1 < a.1 := hv
           omega
         · have hv3 := v.2; omega, by simp⟩
       proper := fun j a b hab ↦ by
         by_cases hj : j.1 = 0
         · simp only [hj, ↓reduceDIte]; exact hab
         · simp only [hj, ↓reduceDIte]; exact (perms _).injective.ne hab },
     (TriDiagram.isMinTriTree_iff_V_eq_three _).mpr rfl⟩
  left_inv D := by
    have hV : D.1.V = 3 := (D.1.isMinTriTree_iff_V_eq_three).mp D.2
    apply Subtype.ext; refine TriDiagram.ext hV.symm fun j a ↦ ?_
    dsimp only
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte]
      have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
      rw [hj0, first_tri_vmap_val hk D.1 a]
    · simp only [hj, ↓reduceDIte]
      have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
      change (finCongr hV (D.1.vmap ⟨j.1 - 1 + 1, _⟩ a)).1 = (D.1.vmap j a).1
      rw [hj_eq]; rfl
  right_inv perms := funext fun i ↦ Equiv.ext fun a ↦ by
    change (if i.1 + 1 = 0 then a else perms ⟨i.1 + 1 - 1, _⟩ a) = perms i a
    have hne : i.1 + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]

/-- Cardinality of minimal triangle trees (`D.V = 3, E = 3`): equals `6 ^ (k - 1)` for `1 ≤ k`. -/
theorem card_minTriTreeDiagrams {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter (TriDiagram.IsMinTriTree (k := k))).card = 6 ^ (k - 1) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (minTriTreeEquiv hk), Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- Spatial integral evaluation on any minimal triangle tree `D`:
`D.spatialIntegral α ψ = triangleSpatialIntegral α ψ k`. -/
theorem TriDiagram.IsMinTriTree.spatialIntegral_eq {k : ℕ} {D : TriDiagram k}
    (hD : D.IsMinTriTree) {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ) :
    D.spatialIntegral α ψ = triangleSpatialIntegral α ψ k := by
  have hV : D.V = 3 := (D.isMinTriTree_iff_V_eq_three).mp hD
  have hverts : ∀ j : Fin k, D.triVerts j = Finset.univ := fun j ↦
    Finset.eq_univ_of_card (D.triVerts j) (by rw [Fintype.card_fin, D.card_triVerts j, hV])
  have hmem_tri : ∀ (j : Fin k) (u v : Fin D.V), s(u, v) ∈ D.triEdges j ↔ u ≠ v := fun j u v ↦ by
    rw [D.mem_triEdges_iff_mem_triVerts, hverts j]
    refine ⟨fun ⟨u', _, v', _, hne, heq⟩ ↦ ?_, fun huv ↦ ⟨u, Finset.mem_univ _, v,
      Finset.mem_univ _, huv, rfl⟩⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  have hk : 1 ≤ k := D.one_le_k_of_isEConnected (D.isMinTriTree_def ▸ hD).1
  have hadj_D : ∀ u v : Fin D.V, D.graph.Adj u v ↔ u ≠ v := fun u v ↦ by
    rw [D.graph_adj_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ (hmem_tri j u v).mp hj,
      fun huv ↦ ⟨⟨0, hk⟩, (hmem_tri ⟨0, hk⟩ u v).mpr huv⟩⟩
  have hadj_c3 : ∀ x y : Fin 3, (SimpleGraph.cycleGraph 3).Adj x y ↔ x ≠ y := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  let iso : D.graph ≃g SimpleGraph.cycleGraph 3 :=
    { toEquiv := finCongr hV
      map_rel_iff' := fun {u v} ↦ by rw [hadj_c3, (finCongr hV).injective.ne_iff, hadj_D] }
  rw [D.spatialIntegral_eq_of_iso α ψ (SimpleGraph.cycleGraph 3) (fun _ ↦ k) iso,
    graphSpatialIntegral_triangle hψ k hmom]
  intro e he
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := (hadj_D u v).mp (SimpleGraph.mem_edgeFinset.mp he)
  rw [D.mult_def, Finset.filter_true_of_mem (fun j _ ↦ (hmem_tri j u v).mpr huv),
    Finset.card_univ, Fintype.card_fin]

/-- **Exact Maximal Triangle-Tree Count (`(2.27)`)**: for `1 ≤ k`, the number of maximal triangle
trees in `TriDiagram k` equals `maxTreeDiagramCount k 3 = 2^{k - 1} 3^k (2 k + 1)^{k - 2}`. -/
theorem card_maxTriTreeDiagrams {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k))).card : ℝ) =
      maxTreeDiagramCount k 3 := by
  classical
  let r3 : Fin k → ℕ := fun _ ↦ 3
  have hr3 : ∀ i : Fin k, 1 ≤ r3 i := fun _ ↦ by decide
  have hsum_r3 : (∑ i : Fin k, r3 i) - k + 1 = 2 * k + 1 := by
    simp only [r3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  set M : ℕ := 2 * k + 1
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [M]; omega)
  apply mul_left_cancel₀ hM_ne
  rw [← heteroMaxTreeDiagramCount_const k 3]
  have hrhs := mul_heteroMaxTreeDiagramCount_eq_card_forest hk hr3
  rw [hsum_r3] at hrhs
  change (M : ℝ) * _ = _
  rw [hrhs]
  have hlhs_nat : M * (Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k))).card =
      Fintype.card (Σ D : {D : TriDiagram k // D.IsMaxTriTree}, D.1.graph.edgeFinset) := by
    rw [Fintype.card_sigma]
    have hconst : ∀ D : {D : TriDiagram k // D.IsMaxTriTree},
        Fintype.card D.1.graph.edgeFinset = M := fun D ↦ by
      rw [Fintype.card_coe]; exact (D.1.isMaxTriTree_def ▸ D.2).2.2
    rw [Finset.sum_congr rfl (fun D _ ↦ hconst D), Finset.sum_const, Finset.card_univ,
      Fintype.card_subtype, smul_eq_mul, mul_comm]
  have hrhs_nat : Fintype.card (Σ H : HeteroDecoratedRootedForest r3,
      (Fin k → Fin 3) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) =
      2 ^ (k - 1) * 3 ^ k * Fintype.card (HeteroDecoratedRootedForest r3) := by
    rw [Fintype.card_sigma]
    have hconst : ∀ H : HeteroDecoratedRootedForest r3,
        Fintype.card ((Fin k → Fin 3) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) =
          3 ^ k * 2 ^ (k - 1) := fun H ↦ by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        card_ne_minRoot_bool hk H]
    rw [Finset.sum_congr rfl (fun H _ ↦ hconst H), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have heq_nat : M * (Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k))).card =
      2 ^ (k - 1) * 3 ^ k * Fintype.card (HeteroDecoratedRootedForest r3) := by
    rw [hlhs_nat, Fintype.card_congr (maxTriTreeRootedEquiv hk), hrhs_nat]
  have heq_real := congrArg (fun n : ℕ ↦ (n : ℝ)) heq_nat
  push_cast at heq_real
  simpa only [r3, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
    heq_real

end MinAndMaxTriEnum

/-! ### 3. General Super-Triangle Tree Cluster Bijection and Polynomial `(2.28)` -/

section SuperTriPoly

private abbrev CanonicalSurj (k u : ℕ) : Type :=
  {f : Fin k → Fin u // Function.Surjective f ∧ IsCanonicalSeq f}

private def canSurjRep {k u : ℕ} (π : CanonicalSurj k u) (c : Fin u) : Fin k :=
  (Finset.univ.filter (fun j : Fin k ↦ π.1 j = c)).min'
    ⟨(π.2.1 c).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (π.2.1 c).choose_spec⟩⟩

private lemma canSurjRep_apply {k u : ℕ} (π : CanonicalSurj k u) (c : Fin u) :
    π.1 (canSurjRep π c) = c := by
  have hm := Finset.min'_mem (Finset.univ.filter (fun j : Fin k ↦ π.1 j = c))
    ⟨(π.2.1 c).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (π.2.1 c).choose_spec⟩⟩
  exact (Finset.mem_filter.mp hm).2

private lemma canSurjRep_injective {k u : ℕ} (π : CanonicalSurj k u) :
    Function.Injective (canSurjRep π) := fun c₁ c₂ h ↦ by
  rw [← canSurjRep_apply π c₁, ← canSurjRep_apply π c₂, h]

private lemma card_ne_canSurjRep {k u : ℕ} (huk : u ≤ k) (π : CanonicalSurj k u) :
    Fintype.card {j : Fin k // j ≠ canSurjRep π (π.1 j)} = k - u := by
  have himg : (Finset.univ.image (canSurjRep π)).card = u := by
    rw [Finset.card_image_of_injective _ (canSurjRep_injective π), Finset.card_univ,
      Fintype.card_fin]
  have hflt : Finset.univ.filter (fun j : Fin k ↦ j = canSurjRep π (π.1 j)) =
      Finset.univ.image (canSurjRep π) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨π.1 j, h.symm⟩, fun ⟨c, hc⟩ ↦ by rw [← hc, canSurjRep_apply]⟩
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (fun j : Fin k ↦ j = canSurjRep π (π.1 j))
  change (Finset.univ.filter (fun j : Fin k ↦ j = canSurjRep π (π.1 j))).card +
    (Finset.univ.filter (fun j : Fin k ↦ j ≠ canSurjRep π (π.1 j))).card = _ at hcompl
  rw [hflt, himg, Finset.card_univ, Fintype.card_fin] at hcompl
  rw [Fintype.card_subtype]; omega

private noncomputable def permProdCanSurjEquivSurj (k u : ℕ) :
    (Equiv.Perm (Fin u) × CanonicalSurj k u) ≃ {w : Fin k → Fin u // Function.Surjective w} where
  toFun p := ⟨p.1 ∘ p.2.1, p.1.surjective.comp p.2.2.1⟩
  invFun w :=
    let dec := canonicalDecomposition w.1
    have hs_surj : Function.Surjective dec.2.2 := fun c ↦ by
      obtain ⟨j, rfl⟩ := w.2 c
      exact ⟨dec.2.1 j, congrFun (canonicalDecomposition_comp w.1) j⟩
    have hbij : Function.Bijective dec.2.2 := ⟨dec.2.2.injective, hs_surj⟩
    have hVu : dec.1 = u := by
      have hc := Fintype.card_of_bijective hbij
      rwa [Fintype.card_fin, Fintype.card_fin] at hc
    let eFin : Fin dec.1 ≃ Fin u := finCongr hVu
    let f : Fin k → Fin u := eFin ∘ dec.2.1
    have hf_surj : Function.Surjective f :=
      eFin.surjective.comp (canonicalDecomposition_surjective w.1)
    have hf_can : IsCanonicalSeq f := isCanonicalSeq_iff.mpr fun i v hv ↦ by
      have hv' : eFin.symm v < dec.2.1 i := by
        change (eFin.symm v).1 < (dec.2.1 i).1
        change v.1 < (dec.2.1 i).1 at hv
        exact hv
      obtain ⟨j, hj, heq⟩ := isCanonicalSeq_iff.mp (canonicalDecomposition_isCanonicalSeq w.1)
        i (eFin.symm v) hv'
      exact ⟨j, hj, by change eFin (dec.2.1 j) = v; rw [heq]; exact eFin.apply_symm_apply v⟩
    (eFin.symm.trans (Equiv.ofBijective dec.2.2 hbij), ⟨f, hf_surj, hf_can⟩)
  left_inv := fun ⟨σ, ⟨f, hf_surj, hf_can⟩⟩ ↦ by
    dsimp only
    have heq : canonicalDecomposition (σ ∘ f) = ⟨u, f, σ.toEmbedding⟩ :=
      canonicalDecomposition_unique (canonicalDecomposition_surjective (σ ∘ f))
        (canonicalDecomposition_isCanonicalSeq (σ ∘ f)) (canonicalDecomposition_comp (σ ∘ f))
        hf_surj hf_can rfl
    have h0 : ∀ (d : Σ V : ℕ, (Fin k → Fin V) × (Fin V ↪ Fin u)) (_ : d = ⟨u, f, σ.toEmbedding⟩)
        (hVu : d.1 = u) (x : Fin u), d.2.2 ((finCongr hVu).symm x) = σ x := by
      rintro _ rfl _ _; rfl
    have h1 : ∀ (d : Σ V : ℕ, (Fin k → Fin V) × (Fin V ↪ Fin u)) (_ : d = ⟨u, f, σ.toEmbedding⟩)
        (hVu : d.1 = u) (j : Fin k), finCongr hVu (d.2.1 j) = f j := by
      rintro _ rfl _ _; rfl
    refine Prod.ext (Equiv.ext fun x ↦ ?_) (Subtype.ext (funext fun j ↦ ?_))
    · exact h0 (canonicalDecomposition (σ ∘ f)) heq _ x
    · exact h1 (canonicalDecomposition (σ ∘ f)) heq _ j
  right_inv w := Subtype.ext (funext fun j ↦ by
    dsimp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact congrFun (canonicalDecomposition_comp w.1) j)

private lemma card_surjective_real (k u : ℕ) :
    (Fintype.card {w : Fin k → Fin u // Function.Surjective w} : ℝ) =
      (u.factorial : ℝ) * ∑ σ ∈ multCountVecs k k u, (k.factorial : ℝ) /
        ∏ i : Fin k, (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ)) := by
  classical
  have hmem_iff : ∀ w : Fin k → Fin u,
      Function.Surjective w ↔ w ∈ (multCountVecs k k u).biUnion (seqsOfMultVec (Fin u)) :=
    fun w ↦ by
      rw [Finset.mem_biUnion]
      have hcard_iff : Function.Surjective w ↔ (Finset.univ.image w).card = u := by
        refine ⟨fun hw ↦ ?_, fun hc ↦ ?_⟩
        · have heq : Finset.univ.image w = Finset.univ := by
            ext c; simp [hw c]
          rw [heq, Finset.card_univ, Fintype.card_fin]
        · have heq : Finset.univ.image w = Finset.univ :=
            Finset.eq_univ_of_card _ (hc.trans (Fintype.card_fin u).symm)
          intro c; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ c)
          exact ⟨j, rfl⟩
      rw [hcard_iff]
      refine ⟨fun hc ↦ ⟨seqMultVec w, ?_, by simp [mem_seqsOfMultVec]⟩,
        fun ⟨σ, hσ, hw⟩ ↦ ?_⟩
      · rw [mem_multCountVecs]
        have his := isMultCountVec_seqMultVec w
        rwa [hc] at his
      · have hseq : seqMultVec w = σ := (Finset.mem_filter.mp hw).2
        have h1 := (isMultCountVec_seqMultVec w).1
        have h2 := (mem_multCountVecs.mp hσ).1
        rw [hseq] at h1
        exact h1.symm.trans h2
  have hdisj : ((multCountVecs k k u : Set (Fin k → ℕ)).PairwiseDisjoint
      (seqsOfMultVec (Fin u))) := fun σ₁ _ σ₂ _ hne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne (((Finset.mem_filter.mp hw₁).2).symm.trans (Finset.mem_filter.mp hw₂).2)
  have hcard_eq : Fintype.card {w : Fin k → Fin u // Function.Surjective w} =
      ∑ σ ∈ multCountVecs k k u, (seqsOfMultVec (Fin u) σ).card := by
    rw [Fintype.card_subtype, Finset.filter_congr (fun w _ ↦ hmem_iff w),
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_biUnion hdisj]
  rw [hcard_eq, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [card_seqsOfMultVec_real (Fin u) (mem_multCountVecs.mp hσ), Fintype.card_fin,
    Nat.descFactorial_self]
  simp only [one_div]
  have hp : (∏ x : Fin k, (((σ x).factorial : ℝ) * (((x.1 + 1).factorial : ℝ) ^ (σ x)))⁻¹) =
      (∏ i : Fin k, (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [inv_inj]; ring
  rw [hp, div_eq_mul_inv]; ring

private lemma card_canonicalSurj_real (k u : ℕ) :
    (Fintype.card (CanonicalSurj k u) : ℝ) =
      ∑ σ ∈ multCountVecs k k u, (k.factorial : ℝ) /
        ∏ i : Fin k, (((i.1 + 1).factorial : ℝ) ^ (σ i) * ((σ i).factorial : ℝ)) := by
  have hu_ne : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  apply mul_left_cancel₀ hu_ne
  have hprod : Fintype.card (Equiv.Perm (Fin u) × CanonicalSurj k u) =
      u.factorial * Fintype.card (CanonicalSurj k u) := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have heq := (Fintype.card_congr (permProdCanSurjEquivSurj k u)).symm.trans hprod
  have heq_r := congrArg (fun n : ℕ ↦ (n : ℝ)) heq
  push_cast at heq_r
  exact heq_r.symm.trans (card_surjective_real k u)

private noncomputable def triVertsEquiv {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    Fin 3 ≃ D.triVerts j :=
  Equiv.ofBijective (fun a ↦ ⟨D.vmap j a, (D.mem_triVerts j _).mpr ⟨a, rfl⟩⟩) (by
    classical
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ by
        by_contra hne; exact D.proper j a b hne (congrArg Subtype.val h),
       by rw [Fintype.card_fin, Fintype.card_coe, D.card_triVerts]⟩)

private noncomputable def extractClusterCode {k u : ℕ}
    (D : {D : TriDiagram k // D.IsSuperTriangleTree ∧ Fintype.card D.Cluster = u}) :
    Σ π : CanonicalSurj k u,
      {T : TriDiagram u // T.IsMaxTriTree} ×
        ({j : Fin k // j ≠ canSurjRep π (π.1 j)} → Equiv.Perm (Fin 3)) := by
  classical
  let dec := canonicalDecomposition D.1.clusterOf
  have hs_surj : Function.Surjective dec.2.2 := fun C ↦ by
    obtain ⟨j, rfl⟩ := D.1.clusterOf_surjective C
    exact ⟨dec.2.1 j, congrFun (canonicalDecomposition_comp D.1.clusterOf) j⟩
  have hbij_s : Function.Bijective dec.2.2 := ⟨dec.2.2.injective, hs_surj⟩
  have hVu : dec.1 = u := by
    have hc := Fintype.card_of_bijective hbij_s
    rwa [Fintype.card_fin, D.2.2] at hc
  let eFin : Fin dec.1 ≃ Fin u := finCongr hVu
  let f : Fin k → Fin u := eFin ∘ dec.2.1
  have hf_surj : Function.Surjective f :=
    eFin.surjective.comp (canonicalDecomposition_surjective D.1.clusterOf)
  have hf_can : IsCanonicalSeq f := isCanonicalSeq_iff.mpr fun i v hv ↦ by
    have hv' : eFin.symm v < dec.2.1 i := by
      change (eFin.symm v).1 < (dec.2.1 i).1
      change v.1 < (dec.2.1 i).1 at hv
      exact hv
    obtain ⟨j, hj, heq⟩ := isCanonicalSeq_iff.mp
      (canonicalDecomposition_isCanonicalSeq D.1.clusterOf) i (eFin.symm v) hv'
    exact ⟨j, hj, by change eFin (dec.2.1 j) = v; rw [heq]; exact eFin.apply_symm_apply v⟩
  let π : CanonicalSurj k u := ⟨f, hf_surj, hf_can⟩
  have hker_π : ∀ j₁ j₂ : Fin k, π.1 j₁ = π.1 j₂ ↔ D.1.clusterOf j₁ = D.1.clusterOf j₂ :=
    fun j₁ j₂ ↦ by
      have h1 := congrFun (canonicalDecomposition_comp D.1.clusterOf) j₁
      have h2 := congrFun (canonicalDecomposition_comp D.1.clusterOf) j₂
      dsimp only [Function.comp_apply] at h1 h2
      rw [← h1, ← h2, dec.2.2.injective.eq_iff, ← eFin.injective.eq_iff]; rfl
  let rawT : Fin u → Fin 3 → Fin D.1.V := fun c a ↦ D.1.vmap (canSurjRep π c) a
  have hpropT : ∀ c a b, a ≠ b → rawT c a ≠ rawT c b :=
    fun c a b hab ↦ D.1.proper (canSurjRep π c) a b hab
  have hsurjT : ∀ v : Fin D.1.V, ∃ c a, rawT c a = v := fun v ↦ by
    obtain ⟨j, a, rfl⟩ := D.1.surj v
    have hcl : D.1.clusterOf (canSurjRep π (π.1 j)) = D.1.clusterOf j :=
      (hker_π _ _).mp (canSurjRep_apply π (π.1 j))
    have hv_mem : D.1.vmap j a ∈ D.1.triVerts (canSurjRep π (π.1 j)) := by
      rw [(D.1.clusterOf_eq_iff _ _).mp hcl]
      exact (D.1.mem_triVerts j _).mpr ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := (D.1.mem_triVerts _ _).mp hv_mem
    exact ⟨π.1 j, a', ha'⟩
  let T := mkCanonicalTriDiagram rawT hpropT
  let sEqvT : Fin T.V ≃ Fin D.1.V := mkCanonicalTriDiagramEquiv rawT hpropT hsurjT
  have hTV : T.V = u + 2 := by
    have hc := Fintype.card_congr sEqvT
    rw [Fintype.card_fin, Fintype.card_fin, (D.1.isSuperTriangleTree_iff.mp D.2.1).2.1, D.2.2] at hc
    exact hc
  have htriE_T : ∀ (c : Fin u) (e : Sym2 (Fin T.V)),
      e ∈ T.triEdges c ↔ e.map sEqvT ∈ D.1.clusterEdges (D.1.clusterOf (canSurjRep π c)) :=
    fun c e ↦ by
      rw [D.1.clusterEdges_clusterOf, T.mem_triEdges, D.1.mem_triEdges]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
      · rw [ha, Sym2.map_mk, mkCanonicalTriDiagramEquiv_vmap, mkCanonicalTriDiagramEquiv_vmap]
      · apply Sym2.map.injective sEqvT.injective
        rw [ha, Sym2.map_mk, mkCanonicalTriDiagramEquiv_vmap, mkCanonicalTriDiagramEquiv_vmap]
  let clMap : Fin u → D.1.Cluster := fun c ↦ D.1.clusterOf (canSurjRep π c)
  have hclMap_inj : Function.Injective clMap := fun c₁ c₂ h ↦ by
    have hπ := (hker_π _ _).mpr h
    rwa [canSurjRep_apply, canSurjRep_apply] at hπ
  have hclMap_surj : Function.Surjective clMap := fun C ↦ by
    obtain ⟨j, rfl⟩ := D.1.clusterOf_surjective C
    exact ⟨π.1 j, (hker_π _ _).mp (canSurjRep_apply π (π.1 j))⟩
  let isoDual : T.stepGraph ≃g D.1.dualGraph :=
    { toEquiv := Equiv.ofBijective clMap ⟨hclMap_inj, hclMap_surj⟩
      map_rel_iff' := fun {c₁ c₂} ↦ by
        change D.1.dualGraph.Adj (clMap c₁) (clMap c₂) ↔ T.stepGraph.Adj c₁ c₂
        rw [D.1.dualGraph_adj_iff, T.stepGraph_adj_iff, hclMap_inj.ne_iff]
        refine and_congr_right fun _ ↦ not_congr ?_
        rw [Finset.disjoint_left, Finset.disjoint_left]
        refine ⟨fun hd e he₁ he₂ ↦ hd ((htriE_T c₁ e).mp he₁) ((htriE_T c₂ e).mp he₂),
          fun hd e' he₁' he₂' ↦ ?_⟩
        have hmap_id : (e'.map sEqvT.symm).map sEqvT = e' := by
          induction e' using Sym2.ind with | _ x y => simp
        have he₁ : e'.map sEqvT.symm ∈ T.triEdges c₁ :=
          (htriE_T c₁ _).mpr (by rw [hmap_id]; exact he₁')
        have he₂ : e'.map sEqvT.symm ∈ T.triEdges c₂ :=
          (htriE_T c₂ _).mpr (by rw [hmap_id]; exact he₂')
        exact hd he₁ he₂ }
  have hT_conn : T.IsEConnected := by
    rw [T.isEConnected_def]
    exact isoDual.symm.connected_iff.mp
      (D.1.isEConnected_iff_dualGraph_connected.mp (D.1.isSuperTriangleTree_def ▸ D.2.1).1)
  have hT_max : T.IsMaxTriTree := T.isMaxTriTree_iff.mpr ⟨hT_conn, hTV⟩
  let perms : {j : Fin k // j ≠ canSurjRep π (π.1 j)} → Equiv.Perm (Fin 3) := fun ⟨j, _⟩ ↦
    have hcl : D.1.triVerts j = D.1.triVerts (canSurjRep π (π.1 j)) :=
      (D.1.clusterOf_eq_iff _ _).mp ((hker_π _ _).mp (canSurjRep_apply π (π.1 j)).symm)
    let g : Fin 3 → Fin 3 := fun a ↦
      (triVertsEquiv D.1 (canSurjRep π (π.1 j))).symm
        ⟨D.1.vmap j a, hcl ▸ (D.1.mem_triVerts j _).mpr ⟨a, rfl⟩⟩
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun a b hab ↦ by
        by_contra hne
        have hv := congrArg (fun x ↦ ((triVertsEquiv D.1 (canSurjRep π (π.1 j))) x).1) hab
        dsimp only [g] at hv
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hv
        exact D.1.proper j a b hne hv, rfl⟩)
  exact ⟨π, ⟨T, hT_max⟩, perms⟩

private noncomputable def mkSuperTriFromClusterCode {k u : ℕ}
    (code : Σ π : CanonicalSurj k u,
      {T : TriDiagram u // T.IsMaxTriTree} ×
        ({j : Fin k // j ≠ canSurjRep π (π.1 j)} → Equiv.Perm (Fin 3))) :
    {D : TriDiagram k // D.IsSuperTriangleTree ∧ Fintype.card D.Cluster = u} := by
  classical
  rcases code with ⟨π, T, perms⟩
  let τ : Fin k → Equiv.Perm (Fin 3) := fun j ↦
    if hj : j = canSurjRep π (π.1 j) then Equiv.refl _ else perms ⟨j, hj⟩
  let raw : Fin k → Fin 3 → Fin T.1.V := fun j a ↦ T.1.vmap (π.1 j) (τ j a)
  have hprop : ∀ j a b, a ≠ b → raw j a ≠ raw j b :=
    fun j a b hab ↦ T.1.proper (π.1 j) _ _ ((τ j).injective.ne hab)
  have hsurj : ∀ v : Fin T.1.V, ∃ j a, raw j a = v := fun v ↦ by
    obtain ⟨c, a, rfl⟩ := T.1.surj v
    have hrep : canSurjRep π c = canSurjRep π (π.1 (canSurjRep π c)) := by
      rw [canSurjRep_apply]
    refine ⟨canSurjRep π c, a, ?_⟩
    dsimp [raw, τ]
    split_ifs
    rw [canSurjRep_apply]; rfl
  let D := mkCanonicalTriDiagram raw hprop
  let sEqv : Fin D.V ≃ Fin T.1.V := mkCanonicalTriDiagramEquiv raw hprop hsurj
  have hDV : D.V = u + 2 := by
    have hc := Fintype.card_congr sEqv
    rwa [Fintype.card_fin, Fintype.card_fin, (T.1.isMaxTriTree_iff.mp T.2).2] at hc
  have htriV : ∀ (j : Fin k) (v : Fin D.V),
      v ∈ D.triVerts j ↔ sEqv v ∈ T.1.triVerts (π.1 j) := fun j v ↦ by
    rw [D.mem_triVerts, T.1.mem_triVerts]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨τ j a, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨(τ j).symm b, ?_⟩⟩
    · rw [← ha, mkCanonicalTriDiagramEquiv_vmap]
    · apply sEqv.injective
      rw [mkCanonicalTriDiagramEquiv_vmap]
      dsimp [raw]; rw [Equiv.apply_symm_apply, hb]
  have htriE : ∀ (j : Fin k) (e : Sym2 (Fin D.V)),
      e ∈ D.triEdges j ↔ e.map sEqv ∈ T.1.triEdges (π.1 j) := fun j e ↦ by
    rw [D.mem_triEdges_iff_mem_triVerts, T.1.mem_triEdges_iff_mem_triVerts]
    refine ⟨fun ⟨x, hx, y, hy, hxy, he⟩ ↦ ⟨sEqv x, (htriV j x).mp hx, sEqv y, (htriV j y).mp hy,
        sEqv.injective.ne hxy, by rw [he, Sym2.map_mk]⟩,
      fun ⟨x', hx', y', hy', hxy', he'⟩ ↦
        ⟨sEqv.symm x', (htriV j _).mpr (by simpa using hx'),
         sEqv.symm y', (htriV j _).mpr (by simpa using hy'),
         sEqv.symm.injective.ne hxy', by
           apply Sym2.map.injective sEqv.injective; simpa [Sym2.map_mk] using he'⟩⟩
  have hker_cl : ∀ j₁ j₂ : Fin k, D.clusterOf j₁ = D.clusterOf j₂ ↔ π.1 j₁ = π.1 j₂ :=
    fun j₁ j₂ ↦ by
      rw [D.clusterOf_eq_iff, ← T.2.clusterOf_bijective.1.eq_iff, T.1.clusterOf_eq_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · ext x; obtain ⟨v, rfl⟩ := sEqv.surjective x
        rw [← htriV, h, htriV]
      · ext v; rw [htriV, h, ← htriV]
  have hC_card : Fintype.card D.Cluster = u := by
    let gCl : Fin u → D.Cluster := fun c ↦ D.clusterOf (canSurjRep π c)
    have hg_inj : Function.Injective gCl := fun c₁ c₂ h ↦ by
      have h1 := (hker_cl _ _).mp h; rwa [canSurjRep_apply, canSurjRep_apply] at h1
    have hg_surj : Function.Surjective gCl := fun C ↦ by
      obtain ⟨j, rfl⟩ := D.clusterOf_surjective C
      exact ⟨π.1 j, (hker_cl _ _).mpr (canSurjRep_apply π (π.1 j))⟩
    simpa using (Fintype.card_of_bijective ⟨hg_inj, hg_surj⟩).symm
  have hDE : D.graph.edgeFinset.card = 2 * u + 1 := by
    have hT_E : T.1.graph.edgeFinset.card = 2 * u + 1 := (T.1.isMaxTriTree_def ▸ T.2).2.2
    rw [← hT_E]
    refine Finset.card_bij (fun e _ ↦ e.map sEqv) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective sEqv.injective h) ?_
    · intro e he; obtain ⟨j, hj⟩ := (D.mem_edgeFinset_iff e).mp he
      exact (T.1.mem_edgeFinset_iff _).mpr ⟨π.1 j, (htriE j e).mp hj⟩
    · intro e' he'; obtain ⟨c, hc⟩ := (T.1.mem_edgeFinset_iff e').mp he'
      refine ⟨e'.map sEqv.symm, (D.mem_edgeFinset_iff _).mpr ⟨canSurjRep π c, ?_⟩,
        by simp [Sym2.map_map]⟩
      rw [htriE, canSurjRep_apply]; simpa [Sym2.map_map] using hc
  have hD_conn : D.IsEConnected := by
    have hT_conn : T.1.stepGraph.Connected :=
      T.1.isEConnected_def ▸ (T.1.isMaxTriTree_def ▸ T.2).1
    obtain ⟨c₀⟩ := hT_conn.nonempty
    rw [D.isEConnected_def]
    refine { preconnected := fun j₁ j₂ ↦ ?_, nonempty := ⟨canSurjRep π c₀⟩ }
    have hsame : ∀ j : Fin k, D.stepGraph.Reachable j (canSurjRep π (π.1 j)) := fun j ↦ by
      rcases eq_or_ne j (canSurjRep π (π.1 j)) with h | h
      · exact h ▸ .rfl
      · refine SimpleGraph.Adj.reachable ((D.stepGraph_adj_iff _ _).mpr ⟨h, ?_⟩)
        have heqE : D.triEdges j = D.triEdges (canSurjRep π (π.1 j)) :=
          (D.triVerts_eq_iff_triEdges_eq _ _).mp
            ((D.clusterOf_eq_iff _ _).mp ((hker_cl _ _).mpr (canSurjRep_apply π (π.1 j)).symm))
        rw [heqE, Finset.disjoint_self_iff_empty]
        exact (Finset.card_pos.mp (by rw [D.card_triEdges]; decide)).ne_empty
    have hwalk : ∀ {c₁ c₂ : Fin u}, T.1.stepGraph.Walk c₁ c₂ →
        D.stepGraph.Reachable (canSurjRep π c₁) (canSurjRep π c₂) := by
      intro c₁ c₂ wk; induction wk with
      | nil => exact .rfl
      | @cons c₁ cm _ hadj _ ih =>
        obtain ⟨hne_c, hnd⟩ := (T.1.stepGraph_adj_iff c₁ cm).mp hadj
        obtain ⟨e', he₁', he₂'⟩ := Finset.not_disjoint_iff.mp hnd
        have he₁ : e'.map sEqv.symm ∈ D.triEdges (canSurjRep π c₁) :=
          (htriE _ _).mpr (by rw [canSurjRep_apply]; simpa [Sym2.map_map] using he₁')
        have he₂ : e'.map sEqv.symm ∈ D.triEdges (canSurjRep π cm) :=
          (htriE _ _).mpr (by rw [canSurjRep_apply]; simpa [Sym2.map_map] using he₂')
        have hadj_D : D.stepGraph.Adj (canSurjRep π c₁) (canSurjRep π cm) :=
          (D.stepGraph_adj_iff _ _).mpr
            ⟨fun h ↦ hne_c (canSurjRep_injective π h),
              Finset.not_disjoint_iff.mpr ⟨e'.map sEqv.symm, he₁, he₂⟩⟩
        exact hadj_D.reachable.trans ih
    obtain ⟨w⟩ := hT_conn.preconnected (π.1 j₁) (π.1 j₂)
    exact (hsame j₁).trans ((hwalk w).trans (hsame j₂).symm)
  exact ⟨D, D.isSuperTriangleTree_def ▸ ⟨hD_conn, by omega⟩, hC_card⟩

private lemma sigma_clusterCode_ext {k u : ℕ}
    {c₁ c₂ : Σ π : CanonicalSurj k u,
      {T : TriDiagram u // T.IsMaxTriTree} ×
        ({j : Fin k // j ≠ canSurjRep π (π.1 j)} → Equiv.Perm (Fin 3))}
    (hπ : c₁.1 = c₂.1) (hT : c₁.2.1 = c₂.2.1)
    (hp : ∀ (j : Fin k) (hj₁ : j ≠ canSurjRep c₁.1 (c₁.1.1 j))
      (hj₂ : j ≠ canSurjRep c₂.1 (c₂.1.1 j)) (a : Fin 3),
      c₁.2.2 ⟨j, hj₁⟩ a = c₂.2.2 ⟨j, hj₂⟩ a) : c₁ = c₂ := by
  rcases c₁ with ⟨π₁, T₁, p₁⟩; rcases c₂ with ⟨π₂, T₂, p₂⟩
  dsimp only at hπ hT hp; subst hπ; subst hT
  congr 1; congr 1; funext ⟨j, hj⟩; exact Equiv.ext fun a ↦ hp j hj hj a

private noncomputable def superTriangleTreeClusterEquiv {k u : ℕ} :
    {D : TriDiagram k // D.IsSuperTriangleTree ∧ Fintype.card D.Cluster = u} ≃
      (Σ π : CanonicalSurj k u,
        {T : TriDiagram u // T.IsMaxTriTree} ×
          ({j : Fin k // j ≠ canSurjRep π (π.1 j)} → Equiv.Perm (Fin 3))) where
  toFun := extractClusterCode
  invFun := mkSuperTriFromClusterCode
  left_inv D := by
    classical
    let π := (extractClusterCode D).1
    let T := (extractClusterCode D).2.1
    let perms := (extractClusterCode D).2.2
    dsimp only [mkSuperTriFromClusterCode]
    apply Subtype.ext
    have hker_π : ∀ j₁ j₂ : Fin k, π.1 j₁ = π.1 j₂ ↔ D.1.clusterOf j₁ = D.1.clusterOf j₂ := by
      intro j₁ j₂
      let dec := canonicalDecomposition D.1.clusterOf
      have hs_surj : Function.Surjective dec.2.2 := fun C ↦ by
        obtain ⟨j, rfl⟩ := D.1.clusterOf_surjective C
        exact ⟨dec.2.1 j, congrFun (canonicalDecomposition_comp D.1.clusterOf) j⟩
      have hVu : dec.1 = u := by
        have hc := Fintype.card_of_bijective ⟨dec.2.2.injective, hs_surj⟩
        rwa [Fintype.card_fin, D.2.2] at hc
      have h1 := congrFun (canonicalDecomposition_comp D.1.clusterOf) j₁
      have h2 := congrFun (canonicalDecomposition_comp D.1.clusterOf) j₂
      dsimp only [Function.comp_apply] at h1 h2
      change finCongr hVu (dec.2.1 j₁) = finCongr hVu (dec.2.1 j₂) ↔ _
      rw [(finCongr hVu).injective.eq_iff, ← dec.2.2.injective.eq_iff, h1, h2]
    let rawT : Fin u → Fin 3 → Fin D.1.V := fun c a ↦ D.1.vmap (canSurjRep π c) a
    have hpropT : ∀ c a b, a ≠ b → rawT c a ≠ rawT c b :=
      fun c a b hab ↦ D.1.proper (canSurjRep π c) a b hab
    have hsurjT : ∀ v : Fin D.1.V, ∃ c a, rawT c a = v := fun v ↦ by
      obtain ⟨j, a, rfl⟩ := D.1.surj v
      have hcl : D.1.clusterOf (canSurjRep π (π.1 j)) = D.1.clusterOf j :=
        (hker_π _ _).mp (canSurjRep_apply π (π.1 j))
      have hv_mem : D.1.vmap j a ∈ D.1.triVerts (canSurjRep π (π.1 j)) := by
        rw [(D.1.clusterOf_eq_iff _ _).mp hcl]
        exact (D.1.mem_triVerts j _).mpr ⟨a, rfl⟩
      obtain ⟨a', ha'⟩ := (D.1.mem_triVerts _ _).mp hv_mem
      exact ⟨π.1 j, a', ha'⟩
    have hT_eq : T.1 = mkCanonicalTriDiagram rawT hpropT := rfl
    let sEqvT : Fin (mkCanonicalTriDiagram rawT hpropT).V ≃ Fin D.1.V :=
      mkCanonicalTriDiagramEquiv rawT hpropT hsurjT
    let φT : Fin T.1.V ≃ Fin D.1.V := (finCongr (congrArg TriDiagram.V hT_eq)).trans sEqvT
    have hφT_vmap : ∀ c b, φT (T.1.vmap c b) = D.1.vmap (canSurjRep π c) b :=
      mkCanonicalTriDiagramEquiv_vmap rawT hpropT hsurjT
    have hperms_spec : ∀ (j : Fin k) (hj : j ≠ canSurjRep π (π.1 j)) (a : Fin 3),
        D.1.vmap (canSurjRep π (π.1 j)) (perms ⟨j, hj⟩ a) = D.1.vmap j a := fun j hj a ↦ by
      dsimp [perms, extractClusterCode]
      exact congrArg Subtype.val ((triVertsEquiv D.1 _).apply_symm_apply _)
    refine triDiagram_eq_of_vmap_ker fun j₁ a₁ j₂ a₂ ↦ ?_
    rw [mkCanonicalTriDiagram_vmap_eq_iff]
    change T.1.vmap (π.1 j₁)
        ((if hj : j₁ = canSurjRep π (π.1 j₁) then Equiv.refl _ else perms ⟨j₁, hj⟩) a₁) =
      T.1.vmap (π.1 j₂)
        ((if hj : j₂ = canSurjRep π (π.1 j₂) then Equiv.refl _ else perms ⟨j₂, hj⟩) a₂) ↔ _
    rw [← φT.injective.eq_iff, hφT_vmap, hφT_vmap]
    have hval : ∀ j a, D.1.vmap (canSurjRep π (π.1 j))
        ((if hj : j = canSurjRep π (π.1 j) then Equiv.refl _ else perms ⟨j, hj⟩) a) =
        D.1.vmap j a := fun j a ↦ by
      split_ifs with hj
      · rw [Equiv.refl_apply]; exact congrArg (fun x ↦ D.1.vmap x a) hj.symm
      · exact hperms_spec j hj a
    rw [hval, hval]
  right_inv := fun ⟨π, T, perms⟩ ↦ by
    classical
    let Dsub := mkSuperTriFromClusterCode ⟨π, T, perms⟩
    let τ : Fin k → Equiv.Perm (Fin 3) := fun j ↦
      if hj : j = canSurjRep π (π.1 j) then Equiv.refl _ else perms ⟨j, hj⟩
    let raw : Fin k → Fin 3 → Fin T.1.V := fun j a ↦ T.1.vmap (π.1 j) (τ j a)
    have hprop : ∀ j a b, a ≠ b → raw j a ≠ raw j b :=
      fun j a b hab ↦ T.1.proper (π.1 j) _ _ ((τ j).injective.ne hab)
    have hsurj : ∀ v : Fin T.1.V, ∃ j a, raw j a = v := fun v ↦ by
      obtain ⟨c, a, rfl⟩ := T.1.surj v
      have hrep : canSurjRep π c = canSurjRep π (π.1 (canSurjRep π c)) := by
        rw [canSurjRep_apply]
      refine ⟨canSurjRep π c, a, ?_⟩
      dsimp [raw, τ]
      split_ifs
      rw [canSurjRep_apply]; rfl
    let sEqv : Fin Dsub.1.V ≃ Fin T.1.V := mkCanonicalTriDiagramEquiv raw hprop hsurj
    have hsEqv_vmap : ∀ j a, sEqv (Dsub.1.vmap j a) = T.1.vmap (π.1 j) (τ j a) :=
      mkCanonicalTriDiagramEquiv_vmap raw hprop hsurj
    have hker_cl : ∀ j₁ j₂ : Fin k, Dsub.1.clusterOf j₁ = Dsub.1.clusterOf j₂ ↔ π.1 j₁ = π.1 j₂ :=
      fun j₁ j₂ ↦ by
        rw [Dsub.1.clusterOf_eq_iff, ← T.2.clusterOf_bijective.1.eq_iff, T.1.clusterOf_eq_iff]
        have htriV : ∀ (j : Fin k) (v : Fin Dsub.1.V),
            v ∈ Dsub.1.triVerts j ↔ sEqv v ∈ T.1.triVerts (π.1 j) := fun j v ↦ by
          rw [Dsub.1.mem_triVerts, T.1.mem_triVerts]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨τ j a, by rw [← ha, hsEqv_vmap]⟩,
            fun ⟨b, hb⟩ ↦ ⟨(τ j).symm b, sEqv.injective (by
              rw [hsEqv_vmap, Equiv.apply_symm_apply, hb])⟩⟩
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · ext x; obtain ⟨v, rfl⟩ := sEqv.surjective x; rw [← htriV, h, htriV]
        · ext v; rw [htriV, h, ← htriV]
    let sCl : Fin u ↪ Dsub.1.Cluster :=
      ⟨fun c ↦ Dsub.1.clusterOf (canSurjRep π c), fun c₁ c₂ h ↦ by
        have h1 := (hker_cl _ _).mp h; rwa [canSurjRep_apply, canSurjRep_apply] at h1⟩
    have hcomp_sCl : sCl ∘ π.1 = Dsub.1.clusterOf := funext fun j ↦
      (hker_cl _ _).mpr (canSurjRep_apply π (π.1 j))
    have hdec_eq : canonicalDecomposition Dsub.1.clusterOf = ⟨u, π.1, sCl⟩ :=
      canonicalDecomposition_unique (canonicalDecomposition_surjective Dsub.1.clusterOf)
        (canonicalDecomposition_isCanonicalSeq Dsub.1.clusterOf)
        (canonicalDecomposition_comp Dsub.1.clusterOf) π.2.1 π.2.2 hcomp_sCl
    let out := extractClusterCode Dsub
    have hπ_eq : out.1 = π := by
      apply Subtype.ext
      have hgen : ∀ (d : Σ V : ℕ, (Fin k → Fin V) × (Fin V ↪ Dsub.1.Cluster))
          (_ : d = ⟨u, π.1, sCl⟩) (hVu : d.1 = u), finCongr hVu ∘ d.2.1 = π.1 := by
        rintro _ rfl _; rfl
      exact hgen (canonicalDecomposition Dsub.1.clusterOf) hdec_eq _
    have hT_eq : out.2.1 = T := by
      apply Subtype.ext
      refine triDiagram_eq_of_vmap_ker fun c₁ a₁ c₂ a₂ ↦ ?_
      dsimp [out, extractClusterCode]
      rw [mkCanonicalTriDiagram_vmap_eq_iff]
      change Dsub.1.vmap (canSurjRep out.1 c₁) a₁ = Dsub.1.vmap (canSurjRep out.1 c₂) a₂ ↔ _
      rw [hπ_eq, ← sEqv.injective.eq_iff, hsEqv_vmap, hsEqv_vmap,
        canSurjRep_apply, canSurjRep_apply]
      have hτ_rep : ∀ c : Fin u, τ (canSurjRep π c) = Equiv.refl _ := fun c ↦ by
        dsimp [τ]
        have hr : canSurjRep π c = canSurjRep π (π.1 (canSurjRep π c)) := by
          rw [canSurjRep_apply]
        split_ifs; rfl
      rw [hτ_rep, hτ_rep]; rfl
    refine sigma_clusterCode_ext hπ_eq hT_eq fun j hj₁ hj₂ a ↦ ?_
    let b : Fin 3 := out.2.2 ⟨j, hj₁⟩ a
    have hspec : Dsub.1.vmap (canSurjRep out.1 (out.1.1 j)) b = Dsub.1.vmap j a :=
      congrArg Subtype.val ((triVertsEquiv Dsub.1 _).apply_symm_apply _)
    rw [hπ_eq] at hspec
    change b = perms ⟨j, hj₂⟩ a
    have hs := congrArg sEqv hspec
    rw [hsEqv_vmap, hsEqv_vmap, canSurjRep_apply] at hs
    have hτ_rep : τ (canSurjRep π (π.1 j)) = Equiv.refl _ := by
      dsimp [τ]
      have hr : canSurjRep π (π.1 j) = canSurjRep π (π.1 (canSurjRep π (π.1 j))) := by
        rw [canSurjRep_apply]
      split_ifs; rfl
    have hτ_j : τ j = perms ⟨j, hj₂⟩ := by dsimp [τ]; simp only [hj₂, ↓reduceDIte]
    rw [hτ_rep, hτ_j, Equiv.refl_apply] at hs
    by_contra hne
    exact T.1.proper (π.1 j) _ _ hne hs

/-- **Exact Super-Triangle Tree Generating Polynomial (`(2.28)` repaired)**: for `1 ≤ k`,
`∑ D ∈ Finset.univ.filter IsSuperTriangleTree, s ^ (Fintype.card D.Cluster)` equals
`homogTriangleTreePoly k s`. -/
theorem sum_superTriangleTrees_pow {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    (∑ D ∈ Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)),
      s ^ (Fintype.card D.Cluster)) = homogTriangleTreePoly k s := by
  classical
  let S := Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k))
  have hmem_Icc : ∀ D ∈ S, Fintype.card D.Cluster ∈ Finset.Icc 1 k := fun D hD ↦ by
    rw [Finset.mem_Icc]
    have hpos : 0 < Fintype.card D.Cluster :=
      Fintype.card_pos_iff.mpr ⟨D.clusterOf ⟨0, hk⟩⟩
    exact ⟨hpos, D.card_cluster_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem_Icc, homogTriangleTreePoly_def]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hu1, huk⟩ := Finset.mem_Icc.mp hu
  have hconst_s : ∀ D ∈ S.filter (fun D ↦ Fintype.card D.Cluster = u),
      s ^ (Fintype.card D.Cluster) = s ^ u := fun D hD ↦ by
    rw [(Finset.mem_filter.mp hD).2]
  rw [Finset.sum_congr rfl hconst_s, Finset.sum_const, nsmul_eq_mul]
  have hcard_fib : (S.filter (fun D ↦ Fintype.card D.Cluster = u)).card =
      Fintype.card {D : TriDiagram k // D.IsSuperTriangleTree ∧ Fintype.card D.Cluster = u} := by
    rw [Fintype.card_subtype]
    congr 1; ext D; simp [S]
  rw [hcard_fib, Fintype.card_congr superTriangleTreeClusterEquiv, Fintype.card_sigma]
  have hfib_u : ∀ π : CanonicalSurj k u,
      Fintype.card ({T : TriDiagram u // T.IsMaxTriTree} ×
        ({j : Fin k // j ≠ canSurjRep π (π.1 j)} → Equiv.Perm (Fin 3))) =
      (Finset.univ.filter (TriDiagram.IsMaxTriTree (k := u))).card * 6 ^ (k - u) := fun π ↦ by
    rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_perm,
      Fintype.card_fin, card_ne_canSurjRep huk π]
    rfl
  rw [Finset.sum_congr rfl (fun π _ ↦ hfib_u π), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  push_cast
  rw [card_canonicalSurj_real k u, card_maxTriTreeDiagrams hu1]
  ring

end SuperTriPoly

/-! ### 4. Small-Order Spatial Integral Evaluations (`k = 1` and `k = 2`) -/

section SmallOrderTri

/-- At `k = 1`, `IsSuperTriangleTree`, `IsMaxTriTree`, and `IsMinTriTree` coincide. -/
theorem isSuperTriangleTree_one_iff (D : TriDiagram 1) :
    D.IsSuperTriangleTree ↔ D.IsMinTriTree := by
  refine ⟨fun h ↦ ?_, TriDiagram.IsMinTriTree.isSuperTriangleTree⟩
  have hle := D.card_cluster_le
  have hpos : 0 < Fintype.card D.Cluster := Fintype.card_pos_iff.mpr ⟨D.clusterOf 0⟩
  exact D.isMinTriTree_iff.mpr ⟨h, by omega⟩

/-- At `k = 1`, `IsMaxTriTree` and `IsMinTriTree` coincide. -/
theorem isMaxTriTree_one_iff (D : TriDiagram 1) :
    D.IsMaxTriTree ↔ D.IsMinTriTree := by
  rw [D.isMaxTriTree_iff, D.isMinTriTree_iff_V_eq_three]
  refine ⟨fun ⟨_, hV⟩ ↦ hV, fun hV ↦ ⟨?_, hV⟩⟩
  exact (D.isMinTriTree_def ▸ D.isMinTriTree_iff_V_eq_three.mpr hV).1

/-- Sum of `D.spatialIntegral α ψ` over `IsMaxTriTree` at `k = 1`. -/
theorem sum_maxTriTreeDiagrams_one_spatialIntegral {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    (∑ D ∈ Finset.univ.filter (TriDiagram.IsMaxTriTree (k := 1)), D.spatialIntegral α ψ) =
      triangleSpatialIntegral α ψ 1 := by
  have hm1 : α = 0 ∨ 1 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (Or.inr ∘ Or.inr)
  have hflt : Finset.univ.filter (TriDiagram.IsMaxTriTree (k := 1)) =
      Finset.univ.filter (TriDiagram.IsMinTriTree (k := 1)) :=
    Finset.filter_congr fun D _ ↦ isMaxTriTree_one_iff D
  rw [hflt, Finset.sum_congr rfl (fun D hD ↦
    (Finset.mem_filter.mp hD).2.spatialIntegral_eq hψ hm1),
    Finset.sum_const, card_minTriTreeDiagrams le_rfl]
  simp

/-- Weighted sum of `s ^ |Cluster| * D.spatialIntegral α ψ` over `IsSuperTriangleTree` at `k = 1`.
-/
theorem sum_superTriangleTrees_one_spatialIntegral {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) (s : ℝ) :
    (∑ D ∈ Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := 1)),
      s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ) =
      s * triangleSpatialIntegral α ψ 1 := by
  have hm1 : α = 0 ∨ 1 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (Or.inr ∘ Or.inr)
  have hflt : Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := 1)) =
      Finset.univ.filter (TriDiagram.IsMinTriTree (k := 1)) :=
    Finset.filter_congr fun D _ ↦ isSuperTriangleTree_one_iff D
  have hterm : ∀ D ∈ Finset.univ.filter (TriDiagram.IsMinTriTree (k := 1)),
      s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ =
        s * triangleSpatialIntegral α ψ 1 := fun D hD ↦ by
    have hmin := (Finset.mem_filter.mp hD).2
    rw [(D.isMinTriTree_iff.mp hmin).2, pow_one, hmin.spatialIntegral_eq hψ hm1]
  rw [hflt, Finset.sum_congr rfl hterm, Finset.sum_const, card_minTriTreeDiagrams le_rfl]
  simp

/-- Every maximal triangle tree at `k = 2` (`18` diagrams) is isomorphic to `doubleTriangleGraph`
with multiplicity `doubleTriangleMult`, hence has spatial integral `doubleTriangleSpatialIntegral`.
-/
theorem TriDiagram.IsMaxTriTree.spatialIntegral_two_eq {D : TriDiagram 2} (hD : D.IsMaxTriTree)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    D.spatialIntegral α ψ = doubleTriangleSpatialIntegral α ψ := by
  obtain ⟨_, hV4, hE5⟩ := D.isMaxTriTree_def ▸ hD
  have hunionE : D.triEdges 0 ∪ D.triEdges 1 = D.graph.edgeFinset := by
    ext e; rw [Finset.mem_union, D.mem_edgeFinset_iff]
    exact ⟨fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩), fun ⟨j, hj⟩ ↦ by
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj⟩
  have hinter_card : (D.triEdges 0 ∩ D.triEdges 1).card = 1 := by
    have hcu := Finset.card_union_add_card_inter (D.triEdges 0) (D.triEdges 1)
    rw [hunionE, hE5, D.card_triEdges 0, D.card_triEdges 1] at hcu; omega
  obtain ⟨esh, hesh⟩ := Finset.card_eq_one.mp hinter_card
  have hesh_mem : esh ∈ D.triEdges 0 ∩ D.triEdges 1 := hesh ▸ Finset.mem_singleton_self esh
  obtain ⟨he0, he1⟩ := Finset.mem_inter.mp hesh_mem
  obtain ⟨x, hx0, y, hy0, hxy, rfl⟩ := (D.mem_triEdges_iff_mem_triVerts 0 esh).mp he0
  obtain ⟨x', hx1, y', hy1, _, heq_xy⟩ := (D.mem_triEdges_iff_mem_triVerts 1 s(x, y)).mp he1
  have hx1' : x ∈ D.triVerts 1 := by
    rcases Sym2.eq_iff.mp heq_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hy1' : y ∈ D.triVerts 1 := by
    rcases Sym2.eq_iff.mp heq_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hsub0 : ({x, y} : Finset (Fin D.V)) ⊆ D.triVerts 0 := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hx0
    · exact Finset.mem_singleton.mp hu' ▸ hy0
  have hsub1 : ({x, y} : Finset (Fin D.V)) ⊆ D.triVerts 1 := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hx1'
    · exact Finset.mem_singleton.mp hu' ▸ hy1'
  have hsdiff0 : (D.triVerts 0 \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub0, D.card_triVerts 0, Finset.card_pair hxy]
  have hsdiff1 : (D.triVerts 1 \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub1, D.card_triVerts 1, Finset.card_pair hxy]
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hsdiff0
  obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hsdiff1
  have hz₀_mem : z₀ ∈ D.triVerts 0 \ {x, y} := hz₀_eq ▸ Finset.mem_singleton_self z₀
  have hz₁_mem : z₁ ∈ D.triVerts 1 \ {x, y} := hz₁_eq ▸ Finset.mem_singleton_self z₁
  have htriV0 : D.triVerts 0 = {z₀, x, y} := by
    ext u; constructor
    · intro hu; by_cases huxy : u ∈ ({x, y} : Finset _)
      · rcases Finset.mem_insert.mp huxy with rfl | hu'
        · simp
        · rw [Finset.mem_singleton.mp hu']; simp
      · have : u = z₀ := Finset.mem_singleton.mp (hz₀_eq ▸ Finset.mem_sdiff.mpr ⟨hu, huxy⟩)
        simp [this]
    · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact (Finset.mem_sdiff.mp hz₀_mem).1
      · exact hsub0 hu'
  have htriV1 : D.triVerts 1 = {z₁, x, y} := by
    ext u; constructor
    · intro hu; by_cases huxy : u ∈ ({x, y} : Finset _)
      · rcases Finset.mem_insert.mp huxy with rfl | hu'
        · simp
        · rw [Finset.mem_singleton.mp hu']; simp
      · have : u = z₁ := Finset.mem_singleton.mp (hz₁_eq ▸ Finset.mem_sdiff.mpr ⟨hu, huxy⟩)
        simp [this]
    · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact (Finset.mem_sdiff.mp hz₁_mem).1
      · exact hsub1 hu'
  have hz₀_ne : z₀ ≠ x ∧ z₀ ≠ y := by simpa using (Finset.mem_sdiff.mp hz₀_mem).2
  have hz₁_ne : z₁ ≠ x ∧ z₁ ≠ y := by simpa using (Finset.mem_sdiff.mp hz₁_mem).2
  have hz01 : z₀ ≠ z₁ := fun hzz ↦ by
    subst hzz; rw [← htriV0] at htriV1
    have hc : D.clusterOf 0 = D.clusterOf 1 := (D.clusterOf_eq_iff 0 1).mpr htriV1.symm
    exact absurd (hD.clusterOf_bijective.1 hc) (by decide)
  let g : Fin 4 → Fin D.V := ![z₀, x, z₁, y]
  have hg_inj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [g] at hab <;>
      first | rfl | exact absurd hab hz₀_ne.1 | exact absurd hab hz01 | exact absurd hab hz₀_ne.2
            | exact absurd hab.symm hz₀_ne.1 | exact absurd hab hxy
            | exact absurd hab.symm hz₁_ne.1 | exact absurd hab.symm hz01
            | exact absurd hab hz₁_ne.1 | exact absurd hab hz₁_ne.2
            | exact absurd hab.symm hz₀_ne.2 | exact absurd hab.symm hxy
            | exact absurd hab.symm hz₁_ne.2
  let eqv : Fin 4 ≃ Fin D.V := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Fintype.card_fin, Fintype.card_fin, hV4]⟩)
  have hmem0 : ∀ a b : Fin 4,
      s(eqv a, eqv b) ∈ D.triEdges 0 ↔ a ≠ b ∧ a ∈ ({0, 1, 3} : Finset (Fin 4)) ∧
        b ∈ ({0, 1, 3} : Finset (Fin 4)) := fun a b ↦ by
    rw [D.mem_triEdges_iff_mem_triVerts, htriV0]
    have hm : ∀ c : Fin 4, eqv c ∈ ({z₀, x, y} : Finset (Fin D.V)) ↔
        c ∈ ({0, 1, 3} : Finset (Fin 4)) := fun c ↦ by
      change g c ∈ ({g 0, g 1, g 3} : Finset _) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hg_inj.eq_iff]
    refine ⟨fun ⟨u, hu, v, hv, huv, he⟩ ↦ ?_, fun ⟨hab, ha, hb⟩ ↦
      ⟨eqv a, (hm a).mpr ha, eqv b, (hm b).mpr hb, eqv.injective.ne hab, rfl⟩⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h ↦ huv (congrArg eqv h), (hm a).mp hu, (hm b).mp hv⟩
    · exact ⟨fun h ↦ huv.symm (congrArg eqv h), (hm a).mp hv, (hm b).mp hu⟩
  have hmem1 : ∀ a b : Fin 4,
      s(eqv a, eqv b) ∈ D.triEdges 1 ↔ a ≠ b ∧ a ∈ ({2, 1, 3} : Finset (Fin 4)) ∧
        b ∈ ({2, 1, 3} : Finset (Fin 4)) := fun a b ↦ by
    rw [D.mem_triEdges_iff_mem_triVerts, htriV1]
    have hm : ∀ c : Fin 4, eqv c ∈ ({z₁, x, y} : Finset (Fin D.V)) ↔
        c ∈ ({2, 1, 3} : Finset (Fin 4)) := fun c ↦ by
      change g c ∈ ({g 2, g 1, g 3} : Finset _) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hg_inj.eq_iff]
    refine ⟨fun ⟨u, hu, v, hv, huv, he⟩ ↦ ?_, fun ⟨hab, ha, hb⟩ ↦
      ⟨eqv a, (hm a).mpr ha, eqv b, (hm b).mpr hb, eqv.injective.ne hab, rfl⟩⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h ↦ huv (congrArg eqv h), (hm a).mp hu, (hm b).mp hv⟩
    · exact ⟨fun h ↦ huv.symm (congrArg eqv h), (hm a).mp hv, (hm b).mp hu⟩
  let iso : D.graph ≃g doubleTriangleGraph :=
    { toEquiv := eqv.symm
      map_rel_iff' := fun {u v} ↦ by
        obtain ⟨a, rfl⟩ := eqv.surjective u
        obtain ⟨b, rfl⟩ := eqv.surjective v
        simp only [Equiv.symm_apply_apply]
        rw [D.graph_adj_iff]
        have hex : (∃ j : Fin 2, s(eqv a, eqv b) ∈ D.triEdges j) ↔
            s(eqv a, eqv b) ∈ D.triEdges 0 ∨ s(eqv a, eqv b) ∈ D.triEdges 1 :=
          ⟨fun ⟨j, hj⟩ ↦ by
             fin_cases j
             · exact Or.inl hj
             · exact Or.inr hj,
           fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
        rw [hex, hmem0, hmem1]
        change (a ≠ b ∧ s(a, b) ≠ s(0, 2)) ↔ _
        fin_cases a <;> fin_cases b <;> decide }
  rw [D.spatialIntegral_eq_of_iso α ψ doubleTriangleGraph doubleTriangleMult iso,
    graphSpatialIntegral_doubleTriangle hψ hmom]
  intro e he
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨a, rfl⟩ := eqv.surjective u
  obtain ⟨b, rfl⟩ := eqv.surjective v
  have hadj_dt : doubleTriangleGraph.Adj a b := by
    have hadj_D : D.graph.Adj (eqv a) (eqv b) := SimpleGraph.mem_edgeFinset.mp he
    have := iso.map_rel_iff.mpr hadj_D
    simpa [iso] using this
  change doubleTriangleMult s(eqv.symm (eqv a), eqv.symm (eqv b)) = D.mult s(eqv a, eqv b)
  simp only [Equiv.symm_apply_apply]
  have hmult_eq : D.mult s(eqv a, eqv b) =
      (if s(eqv a, eqv b) ∈ D.triEdges 0 then 1 else 0) +
        (if s(eqv a, eqv b) ∈ D.triEdges 1 then 1 else 0) := by
    rw [D.mult_def, Finset.card_filter, Fin.sum_univ_two]
  rw [hmult_eq]
  simp only [hmem0, hmem1, doubleTriangleMult_def]
  change a ≠ b ∧ s(a, b) ≠ s(0, 2) at hadj_dt
  revert hadj_dt
  fin_cases a <;> fin_cases b <;> decide

/-- Sum of `D.spatialIntegral α ψ` over `IsMaxTriTree` at `k = 2` (`18 * H''_2`). -/
theorem sum_maxTriTreeDiagrams_two_spatialIntegral {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    (∑ D ∈ Finset.univ.filter (TriDiagram.IsMaxTriTree (k := 2)), D.spatialIntegral α ψ) =
      18 * doubleTriangleSpatialIntegral α ψ := by
  have hconst : ∀ D ∈ Finset.univ.filter (TriDiagram.IsMaxTriTree (k := 2)),
      D.spatialIntegral α ψ = doubleTriangleSpatialIntegral α ψ := fun D hD ↦
    (Finset.mem_filter.mp hD).2.spatialIntegral_two_eq hψ hmom
  have hcard : ((Finset.univ.filter (TriDiagram.IsMaxTriTree (k := 2))).card : ℝ) = 18 := by
    rw [card_maxTriTreeDiagrams (by decide), maxTreeDiagramCount_two_left 3]; norm_num
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Weighted sum of `s ^ |Cluster| * D.spatialIntegral α ψ` over `IsSuperTriangleTree` at `k = 2`:
equals `18 * s ^ 2 * doubleTriangleSpatialIntegral α ψ + 6 * s * triangleSpatialIntegral α ψ 2`. -/
theorem sum_superTriangleTrees_two_spatialIntegral {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) (s : ℝ) :
    (∑ D ∈ Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := 2)),
      s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ) =
      18 * s ^ 2 * doubleTriangleSpatialIntegral α ψ +
        6 * s * triangleSpatialIntegral α ψ 2 := by
  classical
  have hm2 : α = 0 ∨ 2 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (Or.inr ∘ Or.inr)
  let Smax := Finset.univ.filter (TriDiagram.IsMaxTriTree (k := 2))
  let Smin := Finset.univ.filter (TriDiagram.IsMinTriTree (k := 2))
  have hdisj : Disjoint Smax Smin := Finset.disjoint_left.mpr fun D h1 h2 ↦ by
    have hV1 : D.V = 4 := (D.isMaxTriTree_iff.mp (Finset.mem_filter.mp h1).2).2
    have hV2 : D.V = 3 := (D.isMinTriTree_iff_V_eq_three.mp (Finset.mem_filter.mp h2).2)
    omega
  have hunion : Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := 2)) = Smax ∪ Smin := by
    ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Smax, Smin]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (·.isSuperTriangleTree) (·.isSuperTriangleTree)⟩
    have hle := D.card_cluster_le
    have hpos : 0 < Fintype.card D.Cluster := Fintype.card_pos_iff.mpr ⟨D.clusterOf 0⟩
    have h12 : Fintype.card D.Cluster = 1 ∨ Fintype.card D.Cluster = 2 := by omega
    rcases h12 with h1 | h2
    · exact Or.inr (D.isMinTriTree_iff.mpr ⟨h, h1⟩)
    · exact Or.inl (D.isMaxTriTree_iff.mpr ⟨(D.isSuperTriangleTree_iff.mp h).1, by
        rw [(D.isSuperTriangleTree_iff.mp h).2.1, h2]⟩)
  rw [hunion, Finset.sum_union hdisj]
  have hsum_max : (∑ D ∈ Smax, s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ) =
      18 * s ^ 2 * doubleTriangleSpatialIntegral α ψ := by
    have ht : ∀ D ∈ Smax, s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ =
        s ^ 2 * D.spatialIntegral α ψ := fun D hD ↦ by
      rw [(Finset.mem_filter.mp hD).2.card_cluster]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
      sum_maxTriTreeDiagrams_two_spatialIntegral hψ hmom]; ring
  have hsum_min : (∑ D ∈ Smin, s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ) =
      6 * s * triangleSpatialIntegral α ψ 2 := by
    have ht : ∀ D ∈ Smin, s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ =
        s * triangleSpatialIntegral α ψ 2 := fun D hD ↦ by
      have hm := (Finset.mem_filter.mp hD).2
      rw [(D.isMinTriTree_iff.mp hm).2, pow_one, hm.spatialIntegral_eq hψ hm2]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, card_minTriTreeDiagrams (by decide)]
    push_cast; ring
  rw [hsum_max, hsum_min]

end SmallOrderTri

end Papers.arxiv_2407_11667
