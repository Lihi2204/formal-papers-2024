module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, Ojas Parekh, "An improved
   Quantum Max Cut approximation via matching", arXiv:2401.03616,
   https://arxiv.org/abs/2401.03616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph Perfect Matching Polytope Infrastructure

Internal multigraph definitions, compactness/convexity lemmas, 2-regular cycle/odd-cut dichotomy,
odd-cut contraction, and convex-combination gluing used in Schrijver's (1983) proof of Edmonds'
Matching Polytope Theorem (`\cite{Ed65}`, `main.tex:319-327`) for `arXiv:2401.03616`.
-/

public section

namespace Papers.arxiv_2401_03616

open scoped BigOperators
open Finset

/-- A finite loopless multigraph with vertex type `V` and edge index type `E`. -/
structure MGraph (V E : Type*) where
  /-- Unordered pair of endpoints of an edge. -/
  ends : E → Sym2 V
  /-- Every edge has two distinct endpoints. -/
  loopless : ∀ e, ¬(ends e).IsDiag

section MGraphCore

variable {V E : Type*}

/-- Edges incident to vertex `v`. -/
def mInc [Fintype E] [DecidableEq V] (H : MGraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ v ∈ H.ends e

/-- Cut edges crossing `S` (having exactly one endpoint in `S`). -/
def mCut [Fintype E] [DecidableEq V] (H : MGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ xor (decide (u ∈ S)) (decide (v ∈ S)),
      fun _ _ ↦ Bool.xor_comm _ _⟩ (H.ends e) = true

theorem mem_mInc [Fintype E] [DecidableEq V] (H : MGraph V E) (v : V) (e : E) :
    e ∈ mInc H v ↔ v ∈ H.ends e := by
  simp [mInc]

theorem mem_mCut_mk [Fintype E] [DecidableEq V] (H : MGraph V E) (S : Finset V)
    {e : E} {u v : V} (he : H.ends e = s(u, v)) :
    e ∈ mCut H S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  simp only [mCut, Finset.mem_filter, Finset.mem_univ, true_and, he, Sym2.lift_mk]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

theorem mCut_singleton [Fintype E] [DecidableEq V] (H : MGraph V E) (v : V) :
    mCut H {v} = mInc H v := by
  ext e
  rcases h : H.ends e with ⟨a, b⟩
  have h' : H.ends e = s(a, b) := h
  have hab : a ≠ b := by
    intro hEq
    subst hEq
    exact H.loopless e (h' ▸ Sym2.mk_isDiag_iff.mpr rfl)
  rw [mem_mCut_mk H {v} h', mem_mInc, h']
  simp only [Finset.mem_singleton, Sym2.mem_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, Ne.symm hab⟩
    · exact Or.inr ⟨rfl, hab⟩

theorem mCut_compl [Fintype V] [Fintype E] [DecidableEq V] (H : MGraph V E) (S : Finset V) :
    mCut H Sᶜ = mCut H S := by
  ext e
  rcases h : H.ends e with ⟨a, b⟩
  have h' : H.ends e = s(a, b) := h
  rw [mem_mCut_mk H Sᶜ h', mem_mCut_mk H S h']
  simp [and_comm, or_comm]

theorem handshaking_mgraph [Fintype V] [Fintype E] [DecidableEq V] (H : MGraph V E) :
    ∑ v : V, (mInc H v).card = 2 * Fintype.card E := by
  calc
    ∑ v : V, (mInc H v).card
      = ∑ v : V, ∑ e : E, if v ∈ H.ends e then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [mInc, Finset.card_filter]
    _ = ∑ e : E, ∑ v : V, if v ∈ H.ends e then 1 else 0 := Finset.sum_comm
    _ = ∑ _e : E, 2 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rcases h : H.ends e with ⟨a, b⟩
        have h' : H.ends e = s(a, b) := h
        have hab : a ≠ b := by
          intro hEq; subst hEq; exact H.loopless e (h' ▸ Sym2.mk_isDiag_iff.mpr rfl)
        rw [← Finset.card_filter]
        have hEq : (Finset.univ.filter fun v : V ↦ v ∈ Quot.mk (Sym2.Rel V) (a, b)) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [hEq, Finset.card_pair hab]
    _ = 2 * Fintype.card E := by simp [mul_comm]

/-- A perfect matching of a multigraph `H`: every vertex is incident to exactly one edge in `M`. -/
def IsPM [DecidableEq V] (H : MGraph V E) (M : Finset E) : Prop :=
  ∀ v : V, (M.filter fun e ↦ v ∈ H.ends e).card = 1

theorem isPM_iff [DecidableEq V] {H : MGraph V E} {M : Finset E} :
    IsPM H M ↔ ∀ v : V, (M.filter fun e ↦ v ∈ H.ends e).card = 1 := by rfl

/-- Indicator vector `χ_M : E → ℝ` of a set of edges `M`. -/
def pmInd [DecidableEq E] (M : Finset E) : E → ℝ :=
  fun e ↦ if e ∈ M then 1 else 0

theorem pmInd_apply [DecidableEq E] (M : Finset E) (e : E) :
    pmInd M e = if e ∈ M then 1 else 0 := by rfl

/-- The Edmonds perfect matching polytope of `H`. -/
def PMPolytope [Fintype E] [DecidableEq V] (H : MGraph V E) : Set (E → ℝ) :=
  { x | (∀ e, 0 ≤ x e) ∧ (∀ v, ∑ e ∈ mInc H v, x e = 1) ∧
      (∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ mCut H S, x e) }

theorem mem_pmPolytope_iff [Fintype E] [DecidableEq V]
    {H : MGraph V E} {x : E → ℝ} :
    x ∈ PMPolytope H ↔ (∀ e, 0 ≤ x e) ∧ (∀ v, ∑ e ∈ mInc H v, x e = 1) ∧
      (∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ mCut H S, x e) := by rfl

/-- The fractional perfect matching polytope of `H` (without odd-cut constraints). -/
def FracPMPolytope [Fintype E] [DecidableEq V] (H : MGraph V E) : Set (E → ℝ) :=
  { x | (∀ e, 0 ≤ x e) ∧ (∀ v, ∑ e ∈ mInc H v, x e = 1) }

theorem mem_fracPMPolytope_iff [Fintype E] [DecidableEq V]
    {H : MGraph V E} {x : E → ℝ} :
    x ∈ FracPMPolytope H ↔ (∀ e, 0 ≤ x e) ∧ (∀ v, ∑ e ∈ mInc H v, x e = 1) := by rfl

/-- The convex hull of perfect matching indicator vectors of `H`. -/
def PMConvexHull [DecidableEq V] [DecidableEq E] (H : MGraph V E) : Set (E → ℝ) :=
  convexHull ℝ { y : E → ℝ | ∃ M : Finset E, IsPM H M ∧ y = pmInd M }

theorem pmConvexHull_eq [DecidableEq V] [DecidableEq E] (H : MGraph V E) :
    PMConvexHull H = convexHull ℝ { y : E → ℝ | ∃ M : Finset E, IsPM H M ∧ y = pmInd M } := by rfl

theorem convex_pmConvexHull [DecidableEq V] [DecidableEq E] (H : MGraph V E) :
    Convex ℝ (PMConvexHull H) := by
  rw [pmConvexHull_eq]; exact convex_convexHull ℝ _

theorem pmInd_mem_pmConvexHull [DecidableEq V] [DecidableEq E]
    (H : MGraph V E) {M : Finset E} (hM : IsPM H M) :
    pmInd M ∈ PMConvexHull H :=
  subset_convexHull ℝ _ ⟨M, hM, rfl⟩

theorem isClosed_pmConvexHull [Finite E] [DecidableEq V] [DecidableEq E] (H : MGraph V E) :
    IsClosed (PMConvexHull H) := by
  have : Fintype E := Fintype.ofFinite E
  have hfin : { y : E → ℝ | ∃ M : Finset E, IsPM H M ∧ y = pmInd M }.Finite :=
    (Set.finite_univ.image (pmInd (E := E))).subset (by
      rintro y ⟨M, _, rfl⟩; exact ⟨M, Set.mem_univ _, rfl⟩)
  exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin).isClosed

theorem convex_pmPolytope [Fintype E] [DecidableEq V] (H : MGraph V E) :
    Convex ℝ (PMPolytope H) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)), fun v ↦ ?_,
    fun S hS ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.1 v, hy.2.1 v, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      (1 : ℝ) = a * 1 + b * 1 := by linarith
      _ ≤ a * ∑ e ∈ mCut H S, x e + b * ∑ e ∈ mCut H S, y e :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 S hS) ha)
          (mul_le_mul_of_nonneg_left (hy.2.2 S hS) hb)

theorem convex_fracPMPolytope [Fintype E] [DecidableEq V] (H : MGraph V E) :
    Convex ℝ (FracPMPolytope H) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)), fun v ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2 v, hy.2 v, mul_one, hab]

theorem le_one_of_mem_fracPMPolytope [Fintype E] [DecidableEq V]
    {H : MGraph V E} {x : E → ℝ} (hx : x ∈ FracPMPolytope H) (e : E) : x e ≤ 1 := by
  rcases h : H.ends e with ⟨u, v⟩
  have h' : H.ends e = s(u, v) := h
  have hu : e ∈ mInc H u := by rw [mem_mInc, h']; exact Sym2.mem_mk_left u v
  calc
    x e ≤ ∑ f ∈ mInc H u, x f := Finset.single_le_sum (fun f _ ↦ hx.1 f) hu
    _ = 1 := hx.2 u

private theorem continuous_finset_sum_apply {E : Type*} (s : Finset E) :
    Continuous fun x : E → ℝ ↦ ∑ e ∈ s, x e := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hfun : (fun x : E → ℝ ↦ ∑ e ∈ Finset.cons a s ha, x e) =
        (fun x ↦ x a) + (fun x ↦ ∑ e ∈ s, x e) := by
      funext x; exact Finset.sum_cons ha
    rw [hfun]; exact (continuous_apply a).add ih

theorem isCompact_fracPMPolytope [Fintype E] [DecidableEq V] (H : MGraph V E) :
    IsCompact (FracPMPolytope H) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : FracPMPolytope H ⊆ Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1 := fun x hx e _ ↦
    ⟨hx.1 e, le_one_of_mem_fracPMPolytope hx e⟩
  have hcl : IsClosed (FracPMPolytope H) := by
    have hEq : FracPMPolytope H =
        (⋂ e : E, { x : E → ℝ | 0 ≤ x e }) ∩
        (⋂ v : V, { x : E → ℝ | ∑ e ∈ mInc H v, x e = 1 }) := by
      ext x
      simp only [FracPMPolytope, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hEq]
    exact (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
      (isClosed_iInter fun v ↦
        isClosed_eq (continuous_finset_sum_apply (mInc H v)) continuous_const)
  exact hbox.of_isClosed_subset hcl hsub

theorem isCompact_pmPolytope [Fintype E] [DecidableEq V] (H : MGraph V E) :
    IsCompact (PMPolytope H) := by
  have hsub : PMPolytope H ⊆ FracPMPolytope H := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hcl : IsClosed (PMPolytope H) := by
    have hEq : PMPolytope H = FracPMPolytope H ∩
        ⋂ S : Finset V, { x : E → ℝ | Odd S.card → 1 ≤ ∑ e ∈ mCut H S, x e } := by
      ext x
      simp only [PMPolytope, FracPMPolytope, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      tauto
    rw [hEq]
    refine (isCompact_fracPMPolytope H).isClosed.inter (isClosed_iInter fun S ↦ ?_)
    by_cases hS : Odd S.card
    · simp only [hS, true_implies]
      exact isClosed_le continuous_const (continuous_finset_sum_apply (mCut H S))
    · simp [hS]
  exact (isCompact_fracPMPolytope H).of_isClosed_subset hcl hsub

/-- Transport a multigraph across equivalences of vertex and edge types. -/
def equivMGraph {V₁ V₂ E₁ E₂ : Type*}
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) (H : MGraph V₁ E₁) : MGraph V₂ E₂ where
  ends e := (H.ends (eE.symm e)).map eV
  loopless e := by
    rcases h : H.ends (eE.symm e) with ⟨a, b⟩
    have h' : H.ends (eE.symm e) = s(a, b) := h
    have hab : a ≠ b := by
      intro hEq; subst hEq; exact H.loopless _ (h' ▸ Sym2.mk_isDiag_iff.mpr rfl)
    change ¬(Sym2.map eV s(a, b)).IsDiag
    change ¬s(eV a, eV b).IsDiag
    rw [Sym2.mk_isDiag_iff]
    exact fun hEq ↦ hab (eV.injective hEq)

theorem equivMGraph_ends {V₁ V₂ E₁ E₂ : Type*}
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) (H : MGraph V₁ E₁) (e : E₂) :
    (equivMGraph eV eE H).ends e = (H.ends (eE.symm e)).map eV := by rfl

theorem equivMGraph_ends_mk {V₁ V₂ E₁ E₂ : Type*}
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) (H : MGraph V₁ E₁) {e : E₂} {a b : V₁}
    (h : H.ends (eE.symm e) = s(a, b)) :
    (equivMGraph eV eE H).ends e = s(eV a, eV b) := by
  change (H.ends (eE.symm e)).map eV = s(eV a, eV b)
  rw [h]
  rfl

theorem fracPMPolytope_of_equiv {V₁ V₂ E₁ E₂ : Type*}
    [Fintype E₁] [Fintype E₂] [DecidableEq V₁] [DecidableEq V₂]
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) (H : MGraph V₁ E₁) {x : E₁ → ℝ}
    (hx : x ∈ FracPMPolytope H) :
    (fun e₂ ↦ x (eE.symm e₂)) ∈ FracPMPolytope (equivMGraph eV eE H) := by
  refine ⟨fun _ ↦ hx.1 _, fun v ↦ ?_⟩
  have hsum : ∑ e ∈ mInc (equivMGraph eV eE H) v, x (eE.symm e) =
      ∑ e ∈ mInc H (eV.symm v), x e := by
    refine Finset.sum_nbij (fun e ↦ eE.symm e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      rw [mem_mInc] at he ⊢
      simp only [equivMGraph, Sym2.mem_map] at he
      rcases he with ⟨u, hu, huEq⟩
      exact (eV.injective (huEq.trans (Equiv.apply_symm_apply eV v).symm)) ▸ hu
    · intro a _ b _ h; exact eE.symm.injective h
    · intro e he
      refine ⟨eE e, ?_, by simp⟩
      rw [Finset.mem_coe, mem_mInc] at he ⊢
      simp only [equivMGraph, Sym2.mem_map, Equiv.symm_apply_apply]
      exact ⟨eV.symm v, he, Equiv.apply_symm_apply eV v⟩
  rw [hsum, hx.2]

theorem pmPolytope_of_equiv {V₁ V₂ E₁ E₂ : Type*}
    [Fintype E₁] [Fintype E₂] [DecidableEq V₁] [DecidableEq V₂]
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) (H : MGraph V₁ E₁) {x : E₁ → ℝ}
    (hx : x ∈ PMPolytope H) :
    (fun e₂ ↦ x (eE.symm e₂)) ∈ PMPolytope (equivMGraph eV eE H) := by
  have hfrac := fracPMPolytope_of_equiv eV eE H ⟨hx.1, hx.2.1⟩
  refine ⟨hfrac.1, hfrac.2, fun T hT ↦ ?_⟩
  let T' := T.map eV.symm.toEmbedding
  have hT'_odd : Odd T'.card := by rw [Finset.card_map]; exact hT
  have hsum : ∑ e ∈ mCut (equivMGraph eV eE H) T, x (eE.symm e) = ∑ e ∈ mCut H T', x e := by
    refine Finset.sum_nbij (fun e ↦ eE.symm e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      rcases h : H.ends (eE.symm e) with ⟨a, b⟩
      have h0 : H.ends (eE.symm e) = s(a, b) := h
      have h' := equivMGraph_ends_mk eV eE H h0
      rw [mem_mCut_mk _ T h'] at he
      rw [mem_mCut_mk _ T' h0]
      simpa [T'] using he
    · intro a _ b _ h; exact eE.symm.injective h
    · intro e he
      rw [Finset.mem_coe] at he
      refine ⟨eE e, ?_, by simp⟩
      rw [Finset.mem_coe]
      rcases h : H.ends e with ⟨a, b⟩
      have h0 : H.ends e = s(a, b) := h
      have h' : (equivMGraph eV eE H).ends (eE e) = s(eV a, eV b) :=
        equivMGraph_ends_mk eV eE H (by simpa using h0)
      rw [mem_mCut_mk _ T' h0] at he
      rw [mem_mCut_mk _ T h']
      simpa [T'] using he
  rw [hsum]
  exact hx.2.2 T' hT'_odd

theorem mem_pmConvexHull_of_equiv {V₁ V₂ E₁ E₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq E₁] [DecidableEq E₂]
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂) (H : MGraph V₁ E₁)
    {x : E₁ → ℝ} (hx : (fun e₂ ↦ x (eE.symm e₂)) ∈ PMConvexHull (equivMGraph eV eE H)) :
    x ∈ PMConvexHull H := by
  rw [PMConvexHull, mem_convexHull_iff_exists_fintype] at hx ⊢
  rcases hx with ⟨ι, _, w, z, hw, hsum, hz, hcomb⟩
  choose M hM hzEq using hz
  refine ⟨ι, inferInstance, w, fun i ↦ pmInd ((M i).map eE.symm.toEmbedding), hw, hsum, ?_, ?_⟩
  · intro i
    refine ⟨(M i).map eE.symm.toEmbedding, ?_, rfl⟩
    intro v₁
    have hcard := hM i (eV v₁)
    have hEq : (((M i).map eE.symm.toEmbedding).filter fun e ↦ v₁ ∈ H.ends e) =
        (((M i).filter fun e₂ ↦ eV v₁ ∈ (equivMGraph eV eE H).ends e₂).map
          eE.symm.toEmbedding) := by
      ext e₁
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨e₂, he₂, rfl⟩, hv⟩
        refine ⟨e₂, ⟨he₂, ?_⟩, rfl⟩
        simp only [equivMGraph, Sym2.mem_map]
        exact ⟨v₁, hv, rfl⟩
      · rintro ⟨e₂, ⟨he₂, hv⟩, rfl⟩
        refine ⟨⟨e₂, he₂, rfl⟩, ?_⟩
        simp only [equivMGraph, Sym2.mem_map] at hv
        rcases hv with ⟨u, hu, huEq⟩
        exact (eV.injective huEq) ▸ hu
    rw [hEq, Finset.card_map, hcard]
  · funext e₁
    have hval := congrFun hcomb (eE e₁)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply] at hval ⊢
    rw [← hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hzEq i]
    simp [pmInd]

end MGraphCore

section CycleAndContraction

/-- Key Case-B lemma: in a finite 2-regular loopless multigraph, either there is a nonzero
signed-cycle flow in the kernel of vertex incidence, or there is an odd-sized connected component
with empty cut (and in a bipartite graph, the odd-component case cannot occur). -/
theorem two_regular_cycle_or_odd_cut {n m : ℕ} (H : MGraph (Fin n) (Fin m))
    (hm : 0 < m) (hdeg : ∀ v : Fin n, (mInc H v).card = 2)
    (hbip : Option (Fin n → Bool))
    (hcol : ∀ col, hbip = some col → ∀ e : Fin m, ∀ u v : Fin n, H.ends e = s(u, v) →
      col u ≠ col v) :
    (∃ d : Fin m → ℝ, d ≠ 0 ∧ ∀ v : Fin n, ∑ e ∈ mInc H v, d e = 0) ∨
    (hbip = none ∧ ∃ S : Finset (Fin n), Odd S.card ∧ mCut H S = ∅) := by
  let Dart := { p : Fin n × Fin m // p.1 ∈ H.ends p.2 }
  have hother_edge : ∀ (v : Fin n) (e : Fin m), e ∈ mInc H v →
      ∃! e' : Fin m, e' ∈ mInc H v ∧ e' ≠ e := fun v e he ↦ by
    have hcard1 : ((mInc H v).erase e).card = 1 := by
      rw [Finset.card_erase_of_mem he, hdeg v]
    obtain ⟨e', he'⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨e', ?_, fun e'' he'' ↦ ?_⟩
    · have hmem : e' ∈ (mInc H v).erase e := he' ▸ Finset.mem_singleton_self e'
      exact ⟨(Finset.mem_erase.mp hmem).2, (Finset.mem_erase.mp hmem).1⟩
    · have hmem : e'' ∈ (mInc H v).erase e := Finset.mem_erase.mpr ⟨he''.2, he''.1⟩
      rw [he'] at hmem
      exact Finset.mem_singleton.mp hmem
  let otherEdge : ∀ (v : Fin n) (e : Fin m), e ∈ mInc H v → Fin m :=
    fun v e he ↦ (hother_edge v e he).choose
  have hotherEdge_spec : ∀ (v : Fin n) (e : Fin m) (he : e ∈ mInc H v),
      otherEdge v e he ∈ mInc H v ∧ otherEdge v e he ≠ e :=
    fun v e he ↦ (hother_edge v e he).choose_spec.1
  have hotherEdge_uniq : ∀ (v : Fin n) (e e' : Fin m) (he : e ∈ mInc H v),
      e' ∈ mInc H v → e' ≠ e → e' = otherEdge v e he :=
    fun v e e' he h1 h2 ↦ (hother_edge v e he).choose_spec.2 e' ⟨h1, h2⟩
  let step : Dart → Dart := fun p ↦
    let v' := Sym2.Mem.other p.2
    have hv' : v' ∈ H.ends p.1.2 := by
      rw [← Sym2.other_spec p.2]; exact Sym2.mem_mk_right _ _
    have he' : p.1.2 ∈ mInc H v' := (mem_mInc H v' p.1.2).mpr hv'
    ⟨(v', otherEdge v' p.1.2 he'), (mem_mInc H v' _).mp (hotherEdge_spec v' p.1.2 he').1⟩
  have hstep_ne_v : ∀ p : Dart, (step p).1.1 ≠ p.1.1 := fun p ↦ by
    intro hEq
    dsimp only [step] at hEq
    have hspec := Sym2.other_spec p.2
    rw [hEq] at hspec
    exact H.loopless p.1.2 (hspec ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hstep_ne_e : ∀ p : Dart, (step p).1.2 ≠ p.1.2 := fun p ↦ by
    dsimp only [step]
    let v' := Sym2.Mem.other p.2
    have hv' : v' ∈ H.ends p.1.2 := by
      have hspec : s(p.1.1, v') = H.ends p.1.2 := Sym2.other_spec p.2
      rw [← hspec]; exact Sym2.mem_mk_right _ _
    exact (hotherEdge_spec v' p.1.2 ((mem_mInc H _ _).mpr hv')).2
  have hstep_ends : ∀ p : Dart, H.ends p.1.2 = s(p.1.1, (step p).1.1) := fun p ↦
    (Sym2.other_spec p.2).symm
  have hstep_inj : Function.Injective step := by
    intro p₁ p₂ hEq
    have hv : (step p₁).1.1 = (step p₂).1.1 := congrArg (fun q : Dart ↦ q.1.1) hEq
    have he : (step p₁).1.2 = (step p₂).1.2 := congrArg (fun q : Dart ↦ q.1.2) hEq
    have h1_inc : p₁.1.2 ∈ mInc H (step p₁).1.1 := by
      rw [mem_mInc, hstep_ends p₁]; exact Sym2.mem_mk_right _ _
    have h2_inc : p₂.1.2 ∈ mInc H (step p₁).1.1 := by
      rw [mem_mInc, hv, hstep_ends p₂]; exact Sym2.mem_mk_right _ _
    have hs_inc : (step p₁).1.2 ∈ mInc H (step p₁).1.1 := (mem_mInc H _ _).mpr (step p₁).2
    have he_eq : p₁.1.2 = p₂.1.2 := by
      have h1_ne : p₁.1.2 ≠ (step p₁).1.2 := Ne.symm (hstep_ne_e p₁)
      have h2_ne : p₂.1.2 ≠ (step p₁).1.2 := by rw [he]; exact Ne.symm (hstep_ne_e p₂)
      rw [hotherEdge_uniq _ _ _ hs_inc h1_inc h1_ne, hotherEdge_uniq _ _ _ hs_inc h2_inc h2_ne]
    have hv_eq : p₁.1.1 = p₂.1.1 := by
      have h12 : s(p₁.1.1, (step p₁).1.1) = s(p₂.1.1, (step p₁).1.1) := by
        rw [← hstep_ends p₁, he_eq, hstep_ends p₂, hv]
      rw [Sym2.eq_iff] at h12
      rcases h12 with ⟨h, _⟩ | ⟨h1, _⟩
      · exact h
      · exfalso; exact hstep_ne_v p₁ h1.symm
    exact Subtype.ext (Prod.ext hv_eq he_eq)
  let e₀ : Fin m := ⟨0, hm⟩
  rcases he₀ : H.ends e₀ with ⟨u₀, v₀⟩
  have he₀' : H.ends e₀ = s(u₀, v₀) := he₀
  let p₀ : Dart := ⟨(u₀, e₀), he₀' ▸ Sym2.mem_mk_left u₀ v₀⟩
  have hret : ∃ k : ℕ, 0 < k ∧ step^[k] p₀ = p₀ := by
    have hnotinj : ¬Function.Injective (fun t : ℕ ↦ step^[t] p₀) :=
      not_injective_infinite_finite _
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨t₁, t₂, hEq, hne⟩ := hnotinj
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ t₁ hEq.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    refine ⟨t₂ - t₁, Nat.sub_pos_of_lt hlt, ?_⟩
    have hiter : step^[t₁] (step^[t₂ - t₁] p₀) = step^[t₁] p₀ := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt), hEq]
    exact hstep_inj.iterate t₁ hiter
  let k := Nat.find hret
  have hk_spec : 0 < k ∧ step^[k] p₀ = p₀ := Nat.find_spec hret
  have hk_pos : 0 < k := hk_spec.1
  have hk_eq : step^[k] p₀ = p₀ := hk_spec.2
  have hk_min : ∀ j, 0 < j → j < k → step^[j] p₀ ≠ p₀ := fun j hj hjk hEq ↦
    Nat.find_min hret hjk ⟨hj, hEq⟩
  let p : ℕ → Dart := fun t ↦ step^[t] p₀
  have hp_succ : ∀ t, p (t + 1) = step (p t) := fun t ↦ Function.iterate_succ_apply' step t p₀
  have hp_add_k : ∀ t, p (t + k) = p t := fun t ↦ by
    simp only [p, Function.iterate_add_apply, hk_eq]
  have hp_mod : ∀ t, p (t % k) = p t := fun t ↦ by
    have hmul : ∀ q r, p (r + k * q) = p r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih => intro r; rw [Nat.mul_succ, ← add_assoc, hp_add_k, ih]
    calc
      p (t % k) = p (t % k + k * (t / k)) := (hmul (t / k) (t % k)).symm
      _ = p t := by rw [add_comm, Nat.div_add_mod]
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    have h1 := hk_eq
    rw [hk1, Function.iterate_one] at h1
    exact hstep_ne_v p₀ (congrArg (fun q : Dart ↦ q.1.1) h1)
  have hv_distinct : ∀ i j, i < k → j < k → i < j → (p i).1.1 ≠ (p j).1.1 := by
    have haux : ∀ d, 0 < d → d < k → ∀ i, i + d < k → (p i).1.1 ≠ (p (i + d)).1.1 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hdpos hdk i hid hEq
        have hd1 : d ≠ 1 := by
          intro h1; subst h1; rw [hp_succ] at hEq; exact hstep_ne_v (p i) hEq.symm
        let v := (p i).1.1
        have hprev_i : ∃ pi : Dart, step pi = p i := by
          refine ⟨p ((i + k - 1) % k), ?_⟩
          rw [← hp_succ, ← hp_mod ((i + k - 1) % k + 1)]
          have hmod : ((i + k - 1) % k + 1) % k = i := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : i + k - 1 + 1 = i + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
        obtain ⟨pi, hpi⟩ := hprev_i
        have hprev_j : step (p (i + d - 1)) = p (i + d) := by
          rw [← hp_succ]; congr 1; omega
        have he_pi_inc : pi.1.2 ∈ mInc H v := by
          rw [mem_mInc, hstep_ends pi, hpi]; exact Sym2.mem_mk_right _ _
        have he_i_inc : (p i).1.2 ∈ mInc H v := (mem_mInc H v _).mpr (p i).2
        have he_pj_inc : (p (i + d - 1)).1.2 ∈ mInc H v := by
          rw [mem_mInc, hstep_ends (p (i + d - 1)), hprev_j, ← hEq]; exact Sym2.mem_mk_right _ _
        have he_j_inc : (p (i + d)).1.2 ∈ mInc H v := by
          rw [mem_mInc, show v = (p (i + d)).1.1 from hEq]; exact (p (i + d)).2
        have hne_i : (p i).1.2 ≠ pi.1.2 := by rw [← hpi]; exact hstep_ne_e pi
        have hpair_i : mInc H v = {pi.1.2, (p i).1.2} := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · exact fun e he ↦ by
              by_cases h1 : e = pi.1.2
              · simp [h1]
              · have h2 := hotherEdge_uniq v pi.1.2 e he_pi_inc he h1
                have h3 := hotherEdge_uniq v pi.1.2 (p i).1.2 he_pi_inc he_i_inc hne_i
                simp [h2.trans h3.symm]
          · rw [Finset.card_pair (Ne.symm hne_i), hdeg v]
        have hj_mem : (p (i + d)).1.2 ∈ ({pi.1.2, (p i).1.2} : Finset (Fin m)) :=
          hpair_i ▸ he_j_inc
        rw [Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with he_flip | he_same
        · have hne_j : (p (i + d - 1)).1.2 ≠ (p (i + d)).1.2 := by
            rw [← hprev_j]; exact Ne.symm (hstep_ne_e _)
          have hpj_mem : (p (i + d - 1)).1.2 ∈ ({pi.1.2, (p i).1.2} : Finset (Fin m)) :=
            hpair_i ▸ he_pj_inc
          rw [Finset.mem_insert, Finset.mem_singleton] at hpj_mem
          have he_match : (p (i + d - 1)).1.2 = (p i).1.2 := by
            rcases hpj_mem with h | h
            · exact absurd (h.trans he_flip.symm) hne_j
            · exact h
          have hv_inner : (p (i + 1)).1.1 = (p (i + d - 1)).1.1 := by
            have hs1 : H.ends (p i).1.2 = s(v, (p (i + 1)).1.1) := by
              rw [hp_succ]; exact hstep_ends (p i)
            have hs2 : H.ends (p (i + d - 1)).1.2 = s((p (i + d - 1)).1.1, v) := by
              rw [hstep_ends, hprev_j, show v = (p (i + d)).1.1 from hEq]
            rw [he_match, hs1, Sym2.eq_swap] at hs2
            rw [Sym2.eq_iff] at hs2
            rcases hs2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · exfalso; rw [hp_succ] at h1; exact hstep_ne_v (p i) h1
          by_cases hd2 : d = 2
          · subst hd2
            have h1 : i + 2 - 1 = i + 1 := by omega
            rw [h1, hp_succ] at he_match
            exact hstep_ne_e (p i) he_match
          · have hsub := ih (d - 2) (by omega) (by omega) (by omega) (i + 1) (by omega)
            have hidx : i + 1 + (d - 2) = i + d - 1 := by omega
            rw [hidx] at hsub
            exact hsub hv_inner
        · have hpEq : p (i + d) = p i := Subtype.ext (Prod.ext hEq.symm he_same)
          have hiter : step^[i] (step^[d] p₀) = step^[i] p₀ := by
            rw [← Function.iterate_add_apply]
            exact hpEq
          exact hk_min d hdpos hdk (hstep_inj.iterate i hiter)
    intro i j hik hjk hij
    have hd : j = i + (j - i) := by omega
    rw [hd]
    exact haux (j - i) (by omega) (by omega) i (by omega)
  have he_distinct : ∀ i j, i < k → j < k → i < j → (p i).1.2 ≠ (p j).1.2 := by
    intro i j hik hjk hij hEq
    have hs1 : H.ends (p i).1.2 = s((p i).1.1, (p ((i + 1) % k)).1.1) := by
      rw [hp_mod, hp_succ]; exact hstep_ends (p i)
    have hs2 : H.ends (p j).1.2 = s((p j).1.1, (p ((j + 1) % k)).1.1) := by
      rw [hp_mod, hp_succ]; exact hstep_ends (p j)
    rw [hEq, hs2, Sym2.eq_iff] at hs1
    rcases hs1 with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hv_distinct i j hik hjk hij h1.symm
    · have hi1 : (i + 1) % k < k := Nat.mod_lt _ hk_pos
      have hj1 : (j + 1) % k < k := Nat.mod_lt _ hk_pos
      have hne_i : i = (j + 1) % k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hv_distinct i ((j + 1) % k) hik hj1 hlt h2.symm
        · exact hv_distinct ((j + 1) % k) i hj1 hik hgt h2
      have hne_j : (i + 1) % k = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hv_distinct ((i + 1) % k) j hi1 hjk hlt h1.symm
        · exact hv_distinct j ((i + 1) % k) hjk hi1 hgt h1
      have hi0 : i = 0 ∧ j = k - 1 := by
        have h1' : j + 1 = k := by
          by_contra hne
          have hlt : j + 1 < k := by omega
          rw [Nat.mod_eq_of_lt hlt] at hne_i
          omega
        rw [h1', Nat.mod_self] at hne_i
        exact ⟨hne_i, by omega⟩
      rcases hi0 with ⟨rfl, rfl⟩
      have h2' : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
      rw [zero_add, h2'] at hne_j
      rw [show k - 1 = 1 by omega, hp_succ] at hEq
      exact hstep_ne_e (p 0) hEq.symm
  rcases Nat.even_or_odd k with heven | hodd
  · left
    let d : Fin m → ℝ := fun e ↦
      ∑ r : Fin k, if e = (p r.1).1.2 then (-1 : ℝ) ^ r.1 else 0
    refine ⟨d, ?_, ?_⟩
    · intro hd0
      have hval := congrFun hd0 (p 0).1.2
      simp only [d, Pi.zero_apply] at hval
      have hsum1 :
          (∑ r : Fin k, if (p 0).1.2 = (p r.1).1.2 then (-1 : ℝ) ^ r.1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hk_pos⟩]
        · simp
        · intro r _ hr
          have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (fun h ↦ hr (Fin.ext h))
          simp [he_distinct 0 r.1 hk_pos r.2 hrpos]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    · intro v
      by_cases hv : ∃ r : Fin k, (p r.1).1.1 = v
      · obtain ⟨r, rfl⟩ := hv
        let rprev : Fin k := ⟨(r.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩
        have hprev_step : step (p rprev.1) = p r.1 := by
          rw [← hp_succ, ← hp_mod (rprev.1 + 1)]
          have hmod : (rprev.1 + 1) % k = r.1 := by
            simp only [rprev]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : r.1 + k - 1 + 1 = r.1 + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
          rw [hmod]
        have he1_inc : (p rprev.1).1.2 ∈ mInc H (p r.1).1.1 := by
          rw [mem_mInc, hstep_ends, hprev_step]; exact Sym2.mem_mk_right _ _
        have he2_inc : (p r.1).1.2 ∈ mInc H (p r.1).1.1 := (mem_mInc H _ _).mpr (p r.1).2
        have hne_e : (p rprev.1).1.2 ≠ (p r.1).1.2 := by
          rw [← hprev_step]; exact Ne.symm (hstep_ne_e _)
        have hinc_eq : mInc H (p r.1).1.1 = {(p rprev.1).1.2, (p r.1).1.2} := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro e he
            by_cases h1 : e = (p rprev.1).1.2
            · simp [h1]
            · have h2 := hotherEdge_uniq _ _ e he1_inc he h1
              have h3 := hotherEdge_uniq _ _ (p r.1).1.2 he1_inc he2_inc (Ne.symm hne_e)
              simp [h2.trans h3.symm]
          · rw [Finset.card_pair hne_e, hdeg]
        rw [hinc_eq, Finset.sum_pair hne_e]
        have hd_eval : ∀ s : Fin k, d (p s.1).1.2 = (-1 : ℝ) ^ s.1 := fun s ↦ by
          simp only [d]
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ hts
            have hne : (p s.1).1.2 ≠ (p t.1).1.2 := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hts.symm) with hlt | hgt
              · exact he_distinct s.1 t.1 s.2 t.2 hlt
              · exact (he_distinct t.1 s.1 t.2 s.2 hgt).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hd_eval rprev, hd_eval r]
        obtain ⟨half, hhalf⟩ := heven
        by_cases hr0 : r.1 = 0
        · have hrp : rprev.1 = k - 1 := by
            simp only [rprev, hr0, zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hr0, hrp]
          have hodd_k1 : Odd (k - 1) := ⟨half - 1, by omega⟩
          rw [Odd.neg_one_pow hodd_k1, pow_zero]
          ring
        · have hrp : rprev.1 = r.1 - 1 := by
            simp only [rprev]
            have h1 : r.1 + k - 1 = (r.1 - 1) + k := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrp]
          have hpow : (-1 : ℝ) ^ r.1 = (-1 : ℝ) ^ (r.1 - 1) * (-1) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow]
          ring
      · refine Finset.sum_eq_zero fun e he ↦ ?_
        simp only [d]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : e ≠ (p r.1).1.2 := by
          intro hEq
          have hv_mem : v ∈ H.ends (p r.1).1.2 := hEq ▸ (mem_mInc H v e).mp he
          rw [hstep_ends, ← hp_succ, ← hp_mod (r.1 + 1), Sym2.mem_iff] at hv_mem
          rcases hv_mem with rfl | rfl
          · exact hv ⟨r, rfl⟩
          · exact hv ⟨⟨(r.1 + 1) % k, Nat.mod_lt _ hk_pos⟩, rfl⟩
        simp [hne]
  · right
    have hnone : hbip = none := by
      cases h : hbip with
      | none => rfl
      | some col =>
        exfalso
        have hcol_step : ∀ t, col (p t).1.1 = xor (t % 2 == 1) (col (p 0).1.1) := by
          intro t
          induction t with
          | zero => simp [p]
          | succ t ih =>
            have hne := hcol col h (p t).1.2 (p t).1.1 (p (t + 1)).1.1
              (by rw [hp_succ]; exact hstep_ends (p t))
            rw [ih] at hne
            have hcases : col (p (t + 1)).1.1 = !(xor (t % 2 == 1) (col (p 0).1.1)) := by
              cases h1 : col (p (t + 1)).1.1 <;> cases h2 : xor (t % 2 == 1) (col (p 0).1.1) <;>
                simp_all
            rw [hcases]
            have hmod : ((t + 1) % 2 == 1) = !(t % 2 == 1) := by
              have h01 : t % 2 = 0 ∨ t % 2 = 1 := by omega
              rcases h01 with h2 | h2 <;> simp [Nat.add_mod, h2]
            rw [hmod]
            cases (t % 2 == 1) <;> cases col (p 0).1.1 <;> rfl
        have hk_col := hcol_step k
        rw [show p k = p 0 from hk_eq] at hk_col
        have hodd_mod : k % 2 = 1 := Nat.odd_iff.mp hodd
        rw [hodd_mod] at hk_col
        cases h0 : col (p 0).1.1 <;> simp [h0] at hk_col
    refine ⟨hnone, Finset.univ.image (fun r : Fin k ↦ (p r.1).1.1), ?_, ?_⟩
    · have hinj : Set.InjOn (fun r : Fin k ↦ (p r.1).1.1) ↑(Finset.univ : Finset (Fin k)) := by
        intro r₁ _ r₂ _ hEq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hv_distinct r₁.1 r₂.1 r₁.2 r₂.2 hlt hEq
        · exact hv_distinct r₂.1 r₁.1 r₂.2 r₁.2 hgt hEq.symm
      rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
      exact hodd
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases h : H.ends e with ⟨a, b⟩
      have h0 : H.ends e = s(a, b) := h
      rw [mem_mCut_mk H _ h0] at he
      have hboth_in : ∀ r : Fin k, ∀ f ∈ mInc H (p r.1).1.1,
          ∀ u ∈ H.ends f, u ∈ Finset.univ.image (fun s : Fin k ↦ (p s.1).1.1) := by
        intro r f hf u hu
        let rprev : Fin k := ⟨(r.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩
        have hprev_step : step (p rprev.1) = p r.1 := by
          rw [← hp_succ, ← hp_mod (rprev.1 + 1)]
          have hmod : (rprev.1 + 1) % k = r.1 := by
            simp only [rprev]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : r.1 + k - 1 + 1 = r.1 + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
          rw [hmod]
        have he1_inc : (p rprev.1).1.2 ∈ mInc H (p r.1).1.1 := by
          rw [mem_mInc, hstep_ends, hprev_step]; exact Sym2.mem_mk_right _ _
        have he2_inc : (p r.1).1.2 ∈ mInc H (p r.1).1.1 := (mem_mInc H _ _).mpr (p r.1).2
        have hne_e : (p rprev.1).1.2 ≠ (p r.1).1.2 := by
          rw [← hprev_step]; exact Ne.symm (hstep_ne_e _)
        have hfor : f = (p rprev.1).1.2 ∨ f = (p r.1).1.2 := by
          by_cases h1 : f = (p rprev.1).1.2
          · exact Or.inl h1
          · right
            have h2 := hotherEdge_uniq _ _ f he1_inc hf h1
            have h3 := hotherEdge_uniq _ _ (p r.1).1.2 he1_inc he2_inc (Ne.symm hne_e)
            exact h2.trans h3.symm
        rcases hfor with rfl | rfl
        · rw [hstep_ends, hprev_step, Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ rprev)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
        · rw [hstep_ends, ← hp_succ, ← hp_mod (r.1 + 1), Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
          · exact Finset.mem_image_of_mem _
              (Finset.mem_univ (⟨(r.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k))
      rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
        have he_inc : e ∈ mInc H (p r.1).1.1 := by rw [mem_mInc, h0]; exact Sym2.mem_mk_left _ _
        exact hb (hboth_in r e he_inc b (h0 ▸ Sym2.mem_mk_right _ _))
      · rcases Finset.mem_image.mp hb with ⟨r, _, rfl⟩
        have he_inc : e ∈ mInc H (p r.1).1.1 := by rw [mem_mInc, h0]; exact Sym2.mem_mk_right _ _
        exact ha (hboth_in r e he_inc a (h0 ▸ Sym2.mem_mk_left _ _))

/-- Contraction of a vertex subset `S` to a single supervertex `none` in `Option {v // v ∉ S}`. -/
def contractGraph {n m : ℕ} (H : MGraph (Fin n) (Fin m)) (S : Finset (Fin n)) :
    MGraph (Option { v : Fin n // v ∉ S })
      { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ S) } where
  ends e :=
    (H.ends e.1).map fun v ↦ if hv : v ∈ S then none else some ⟨v, hv⟩
  loopless e := by
    rcases h : H.ends e.1 with ⟨a, b⟩
    have h0 : H.ends e.1 = s(a, b) := h
    have hab : a ≠ b := by
      intro hEq; subst hEq; exact H.loopless e.1 (h0 ▸ Sym2.mk_isDiag_iff.mpr rfl)
    let f : Fin n → Option { v : Fin n // v ∉ S } :=
      fun v ↦ if hv : v ∈ S then none else some ⟨v, hv⟩
    have hmap : Sym2.map f (Quot.mk (Sym2.Rel (Fin n)) (a, b)) = s(f a, f b) := rfl
    change ¬(Sym2.map f (Quot.mk (Sym2.Rel (Fin n)) (a, b))).IsDiag
    rw [hmap, Sym2.mk_isDiag_iff]
    intro hEq
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · apply e.2
      intro v hv
      rw [h0, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> assumption
    · simp [f, ha, hb] at hEq
    · simp [f, ha, hb] at hEq
    · simp only [f, ha, hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
      exact hab hEq

theorem contractGraph_ends_mk {n m : ℕ} (H : MGraph (Fin n) (Fin m)) (S : Finset (Fin n))
    {e : { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ S) }} {a b : Fin n} (h : H.ends e.1 = s(a, b)) :
    (contractGraph H S).ends e =
      s(if ha : a ∈ S then none else some ⟨a, ha⟩,
        if hb : b ∈ S then none else some ⟨b, hb⟩) := by
  change (H.ends e.1).map _ = _
  rw [h]
  rfl

/-- Contraction of a tight odd cut `S` preserves membership in `PMPolytope`. -/
theorem contract_mem_pmPolytope {n m : ℕ} {H : MGraph (Fin n) (Fin m)}
    {x : Fin m → ℝ} (hx : x ∈ PMPolytope H)
    {S : Finset (Fin n)} (hS_odd : Odd S.card) (hS_tight : ∑ e ∈ mCut H S, x e = 1) :
    (fun e : { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ S) } ↦ x e.1) ∈
      PMPolytope (contractGraph H S) := by
  let H' := contractGraph H S
  let proj : Fin n → Option { v : Fin n // v ∉ S } :=
    fun v ↦ if hv : v ∈ S then none else some ⟨v, hv⟩
  have hcut_pre : ∀ T : Finset (Option { v : Fin n // v ∉ S }),
      let T' : Finset (Fin n) := Finset.univ.filter fun v ↦ proj v ∈ T
      ∑ e ∈ mCut H' T, x e.1 = ∑ e ∈ mCut H T', x e := fun T ↦ by
    dsimp only
    let T' : Finset (Fin n) := Finset.univ.filter fun v ↦ proj v ∈ T
    refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      rcases h : H.ends e.1 with ⟨a, b⟩
      have h0 : H.ends e.1 = s(a, b) := h
      have h' : H'.ends e = s(proj a, proj b) := contractGraph_ends_mk H S h0
      rw [mem_mCut_mk H' T h'] at he
      rw [mem_mCut_mk H T' h0]
      simpa [T'] using he
    · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
    · intro e he
      rw [Finset.mem_coe] at he
      rcases h : H.ends e with ⟨a, b⟩
      have h0 : H.ends e = s(a, b) := h
      rw [mem_mCut_mk H T' h0] at he
      have hnotS : ¬(∀ v ∈ H.ends e, v ∈ S) := by
        intro hall
        have haS : a ∈ S := hall a (h0 ▸ Sym2.mem_mk_left a b)
        have hbS : b ∈ S := hall b (h0 ▸ Sym2.mem_mk_right a b)
        have hpa : proj a = none := by simp [proj, haS]
        have hpb : proj b = none := by simp [proj, hbS]
        simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, hpa, hpb] at he
        tauto
      refine ⟨⟨e, hnotS⟩, ?_, rfl⟩
      rw [Finset.mem_coe]
      have h' : H'.ends ⟨e, hnotS⟩ = s(proj a, proj b) := contractGraph_ends_mk H S h0
      rw [mem_mCut_mk H' T h']
      simpa [T'] using he
  refine ⟨fun e ↦ hx.1 e.1, fun v' ↦ ?_, fun T hTodd ↦ ?_⟩
  · rw [← mCut_singleton, hcut_pre {v'}]
    cases v' with
    | none =>
      have hEq : (Finset.univ.filter fun v : Fin n ↦ proj v ∈ ({none} : Finset _)) = S := by
        ext v; simp [proj]
      rw [hEq, hS_tight]
    | some u =>
      have hEq :
          (Finset.univ.filter fun v : Fin n ↦ proj v ∈ ({some u} : Finset _)) = {u.1} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, proj]
        by_cases hv : v ∈ S
        · simp [hv, show v ≠ u.1 from fun h ↦ u.2 (h ▸ hv)]
        · simp [hv, Subtype.ext_iff]
      rw [hEq, mCut_singleton, hx.2.1 u.1]
  · rw [hcut_pre T]
    let T' : Finset (Fin n) := Finset.univ.filter fun v ↦ proj v ∈ T
    have hT'_odd : Odd T'.card := by
      by_cases hnone : (none : Option { v : Fin n // v ∉ S }) ∈ T
      · have hdisj : Disjoint S (Finset.univ.filter fun v : Fin n ↦ v ∉ S ∧ proj v ∈ T) := by
          rw [Finset.disjoint_left]; intro v hv h; exact (Finset.mem_filter.mp h).2.1 hv
        have hunion : T' = S ∪ (Finset.univ.filter fun v : Fin n ↦ v ∉ S ∧ proj v ∈ T) := by
          ext v
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hv : v ∈ S
          · simp [proj, hv, hnone]
          · simp [hv]
        have hcard_rest : (Finset.univ.filter fun v : Fin n ↦ v ∉ S ∧ proj v ∈ T).card =
            (T.erase none).card := by
          refine Finset.card_bij (fun v _ ↦ proj v) ?_ ?_ ?_
          · intro v hv
            have hv1 := (Finset.mem_filter.mp hv).2
            refine Finset.mem_erase.mpr ⟨?_, hv1.2⟩
            simp [proj, hv1.1]
          · intro v₁ hv₁ v₂ hv₂ hEq
            have h1 := (Finset.mem_filter.mp hv₁).2.1
            have h2 := (Finset.mem_filter.mp hv₂).2.1
            simp only [proj, h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
            exact hEq
          · intro o ho
            cases o with
            | none => exact absurd rfl (Finset.mem_erase.mp ho).1
            | some u =>
              refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, ?_⟩, ?_⟩
              · simpa [proj, u.2] using (Finset.mem_erase.mp ho).2
              · simp [proj, u.2]
        rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_rest,
          Finset.card_erase_of_mem hnone]
        obtain ⟨a, ha⟩ := hS_odd
        obtain ⟨b, hb⟩ := hTodd
        exact ⟨a + b, by omega⟩
      · have hcard_eq : T'.card = T.card := by
          refine Finset.card_bij (fun v _ ↦ proj v) ?_ ?_ ?_
          · intro v hv; exact (Finset.mem_filter.mp hv).2
          · intro v₁ hv₁ v₂ hv₂ hEq
            have h1 : v₁ ∉ S := fun h ↦ hnone (by
              have hp : proj v₁ = none := by simp [proj, h]
              rw [← hp]; exact (Finset.mem_filter.mp hv₁).2)
            have h2 : v₂ ∉ S := fun h ↦ hnone (by
              have hp : proj v₂ = none := by simp [proj, h]
              rw [← hp]; exact (Finset.mem_filter.mp hv₂).2)
            simp only [proj, h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
            exact hEq
          · intro o ho
            cases o with
            | none => exact absurd ho hnone
            | some u =>
              refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simpa [proj, u.2] using ho
              · simp [proj, u.2]
        rw [hcard_eq]
        exact hTodd
    exact hx.2.2 T' hT'_odd

/-- Gluing two perfect-matching convex combinations on `H / S` and `H / Sᶜ` along a tight odd cut
`S` (where `x e > 0` for all `e`) into a convex combination of perfect matchings of `H`. -/
theorem glue_pmConvexHull {n m : ℕ} {H : MGraph (Fin n) (Fin m)}
    {x : Fin m → ℝ} (hx_pos : ∀ e, 0 < x e) (S : Finset (Fin n))
    (h1 : (fun e : { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ S) } ↦ x e.1) ∈
      PMConvexHull (contractGraph H S))
    (h2 : (fun e : { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ Sᶜ) } ↦ x e.1) ∈
      PMConvexHull (contractGraph H Sᶜ)) :
    x ∈ PMConvexHull H := by
  let H₁ := contractGraph H S
  let H₂ := contractGraph H Sᶜ
  rw [PMConvexHull, mem_convexHull_iff_exists_fintype] at h1 h2
  rcases h1 with ⟨ι₁, _, w₁, z₁, hw₁, hsum₁, hz₁, hcomb₁⟩
  rcases h2 with ⟨ι₂, _, w₂, z₂, hw₂, hsum₂, hz₂, hcomb₂⟩
  choose M₁ hM₁ hz₁Eq using hz₁
  choose M₂ hM₂ hz₂Eq using hz₂
  have hmem_cut1 : ∀ e : { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ S) },
      (none : Option { v : Fin n // v ∉ S }) ∈ H₁.ends e ↔ e.1 ∈ mCut H S := fun e ↦ by
    rcases h : H.ends e.1 with ⟨a, b⟩
    have h0 : H.ends e.1 = s(a, b) := h
    rw [show H₁.ends e = _ from contractGraph_ends_mk H S h0, Sym2.mem_iff, mem_mCut_mk H S h0]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exfalso; apply e.2; intro v hv; rw [h0, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> assumption
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  have hmem_cut2 : ∀ e : { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ Sᶜ) },
      (none : Option { v : Fin n // v ∉ Sᶜ }) ∈ H₂.ends e ↔ e.1 ∈ mCut H S := fun e ↦ by
    rcases h : H.ends e.1 with ⟨a, b⟩
    have h0 : H.ends e.1 = s(a, b) := h
    rw [show H₂.ends e = _ from contractGraph_ends_mk H Sᶜ h0, Sym2.mem_iff, mem_mCut_mk H S h0]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · exfalso; apply e.2; intro v hv; rw [h0, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> simp [ha, hb]
  have huniq1 : ∀ i : ι₁, ∃! e : Fin m, e ∈ mCut H S ∧ ∃ h, ⟨e, h⟩ ∈ M₁ i := fun i ↦ by
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hM₁ i none)
    have hmem : e ∈ (M₁ i).filter fun f ↦ none ∈ H₁.ends f := he ▸ Finset.mem_singleton_self e
    have h1' := Finset.mem_filter.mp hmem
    refine ⟨e.1, ⟨(hmem_cut1 e).mp h1'.2, e.2, h1'.1⟩, fun e' ⟨he'cut, h', he'M⟩ ↦ ?_⟩
    have hmem' : (⟨e', h'⟩ : { f : Fin m // ¬(∀ v ∈ H.ends f, v ∈ S) }) ∈
        (M₁ i).filter fun f ↦ none ∈ H₁.ends f :=
      Finset.mem_filter.mpr ⟨he'M, (hmem_cut1 ⟨e', h'⟩).mpr he'cut⟩
    rw [he] at hmem'
    exact congrArg Subtype.val (Finset.mem_singleton.mp hmem')
  have huniq2 : ∀ j : ι₂, ∃! e : Fin m, e ∈ mCut H S ∧ ∃ h, ⟨e, h⟩ ∈ M₂ j := fun j ↦ by
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hM₂ j none)
    have hmem : e ∈ (M₂ j).filter fun f ↦ none ∈ H₂.ends f := he ▸ Finset.mem_singleton_self e
    have h2' := Finset.mem_filter.mp hmem
    refine ⟨e.1, ⟨(hmem_cut2 e).mp h2'.2, e.2, h2'.1⟩, fun e' ⟨he'cut, h', he'M⟩ ↦ ?_⟩
    have hmem' : (⟨e', h'⟩ : { f : Fin m // ¬(∀ v ∈ H.ends f, v ∈ Sᶜ) }) ∈
        (M₂ j).filter fun f ↦ none ∈ H₂.ends f :=
      Finset.mem_filter.mpr ⟨he'M, (hmem_cut2 ⟨e', h'⟩).mpr he'cut⟩
    rw [he] at hmem'
    exact congrArg Subtype.val (Finset.mem_singleton.mp hmem')
  let c₁ : ι₁ → Fin m := fun i ↦ (huniq1 i).choose
  let c₂ : ι₂ → Fin m := fun j ↦ (huniq2 j).choose
  have hc₁_cut : ∀ i, c₁ i ∈ mCut H S := fun i ↦ (huniq1 i).choose_spec.1.1
  have hc₁_mem : ∀ i, ∃ h, ⟨c₁ i, h⟩ ∈ M₁ i := fun i ↦ (huniq1 i).choose_spec.1.2
  have hc₁_iff : ∀ i e h, e ∈ mCut H S → (⟨e, h⟩ ∈ M₁ i ↔ c₁ i = e) := fun i e h hcut ↦ by
    constructor
    · intro hm; exact ((huniq1 i).choose_spec.2 e ⟨hcut, h, hm⟩).symm
    · rintro rfl; obtain ⟨h', hm'⟩ := hc₁_mem i; exact hm'
  have hc₂_cut : ∀ j, c₂ j ∈ mCut H S := fun j ↦ (huniq2 j).choose_spec.1.1
  have hc₂_mem : ∀ j, ∃ h, ⟨c₂ j, h⟩ ∈ M₂ j := fun j ↦ (huniq2 j).choose_spec.1.2
  have hc₂_iff : ∀ j e h, e ∈ mCut H S → (⟨e, h⟩ ∈ M₂ j ↔ c₂ j = e) := fun j e h hcut ↦ by
    constructor
    · intro hm; exact ((huniq2 j).choose_spec.2 e ⟨hcut, h, hm⟩).symm
    · rintro rfl; obtain ⟨h', hm'⟩ := hc₂_mem j; exact hm'
  have hcut_notS : ∀ e ∈ mCut H S, ¬(∀ v ∈ H.ends e, v ∈ S) := fun e he hall ↦ by
    rcases h : H.ends e with ⟨a, b⟩
    have h0 : H.ends e = s(a, b) := h
    rw [mem_mCut_mk H S h0] at he
    have ha := hall a (h0 ▸ Sym2.mem_mk_left a b)
    have hb := hall b (h0 ▸ Sym2.mem_mk_right a b)
    tauto
  have hcut_notSc : ∀ e ∈ mCut H S, ¬(∀ v ∈ H.ends e, v ∈ Sᶜ) := fun e he hall ↦ by
    rcases h : H.ends e with ⟨a, b⟩
    have h0 : H.ends e = s(a, b) := h
    rw [mem_mCut_mk H S h0] at he
    have ha := hall a (h0 ▸ Sym2.mem_mk_left a b)
    have hb := hall b (h0 ▸ Sym2.mem_mk_right a b)
    simp only [Finset.mem_compl] at ha hb
    tauto
  have hsum_c₁ : ∀ e ∈ mCut H S, ∑ i : ι₁, (if c₁ i = e then w₁ i else 0) = x e := fun e he ↦ by
    have hval := congrFun hcomb₁ ⟨e, hcut_notS e he⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz₁Eq i]
    simp only [pmInd, hc₁_iff i e (hcut_notS e he) he, mul_ite, mul_one, mul_zero]
  have hsum_c₂ : ∀ e ∈ mCut H S, ∑ j : ι₂, (if c₂ j = e then w₂ j else 0) = x e := fun e he ↦ by
    have hval := congrFun hcomb₂ ⟨e, hcut_notSc e he⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hz₂Eq j]
    simp only [pmInd, hc₂_iff j e (hcut_notSc e he) he, mul_ite, mul_one, mul_zero]
  let glueM : ι₁ × ι₂ → Finset (Fin m) := fun p ↦
    (M₁ p.1).image Subtype.val ∪ (M₂ p.2).image Subtype.val
  have hglue_pm : ∀ p : ι₁ × ι₂, c₁ p.1 = c₂ p.2 → IsPM H (glueM p) := fun ⟨i, j⟩ hEq v ↦ by
    by_cases hv : v ∈ S
    · have hfilt : (glueM (i, j)).filter (fun e ↦ v ∈ H.ends e) =
          ((M₂ j).filter fun e ↦ some ⟨v, by simp [hv]⟩ ∈ H₂.ends e).image Subtype.val := by
        ext e
        simp only [glueM, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Subtype.exists]
        constructor
        · rintro ⟨⟨e, h1', he1, rfl⟩ | ⟨e, h2', he2, rfl⟩, hve⟩
          · have hecut : e ∈ mCut H S := by
              rcases h : H.ends e with ⟨a, b⟩
              have h0 : H.ends e = s(a, b) := h
              rw [mem_mCut_mk H S h0]
              rw [h0, Sym2.mem_iff] at hve
              rcases hve with rfl | rfl
              · left
                refine ⟨hv, fun hb ↦ h1' fun u hu ↦ ?_⟩
                rw [h0, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
              · right
                refine ⟨hv, fun ha ↦ h1' fun u hu ↦ ?_⟩
                rw [h0, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
            have he_eq : c₁ i = e := (hc₁_iff i e h1' hecut).mp he1
            rw [hEq] at he_eq
            have he2 : ⟨e, hcut_notSc e hecut⟩ ∈ M₂ j :=
              (hc₂_iff j e (hcut_notSc e hecut) hecut).mpr he_eq
            refine ⟨e, hcut_notSc e hecut, ⟨he2, ?_⟩, rfl⟩
            simp only [H₂, contractGraph, Sym2.mem_map]
            exact ⟨v, hve, by simp [hv]⟩
          · refine ⟨e, h2', ⟨he2, ?_⟩, rfl⟩
            simp only [H₂, contractGraph, Sym2.mem_map]
            exact ⟨v, hve, by simp [hv]⟩
        · rintro ⟨e, h2', ⟨he2, hv2⟩, rfl⟩
          refine ⟨Or.inr ⟨e, h2', he2, rfl⟩, ?_⟩
          simp only [H₂, contractGraph, Sym2.mem_map] at hv2
          rcases hv2 with ⟨u, hu, huEq⟩
          by_cases huS : u ∈ S
          · simp only [Finset.mem_compl, huS, not_true_eq_false, ↓reduceDIte, Option.some.injEq,
              Subtype.mk.injEq] at huEq
            exact huEq ▸ hu
          · simp [huS] at huEq
      rw [hfilt, Finset.card_image_of_injective _ Subtype.val_injective, hM₂ j]
    · have hfilt : (glueM (i, j)).filter (fun e ↦ v ∈ H.ends e) =
          ((M₁ i).filter fun e ↦ some ⟨v, hv⟩ ∈ H₁.ends e).image Subtype.val := by
        ext e
        simp only [glueM, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Subtype.exists]
        constructor
        · rintro ⟨⟨e, h1', he1, rfl⟩ | ⟨e, h2', he2, rfl⟩, hve⟩
          · refine ⟨e, h1', ⟨he1, ?_⟩, rfl⟩
            simp only [H₁, contractGraph, Sym2.mem_map]
            exact ⟨v, hve, by simp [hv]⟩
          · have hecut : e ∈ mCut H S := by
              rcases h : H.ends e with ⟨a, b⟩
              have h0 : H.ends e = s(a, b) := h
              rw [mem_mCut_mk H S h0]
              rw [h0, Sym2.mem_iff] at hve
              rcases hve with rfl | rfl
              · right
                refine ⟨?_, hv⟩
                by_contra hb
                apply h2'; intro u hu; rw [h0, Sym2.mem_iff] at hu
                rcases hu with rfl | rfl <;> simp [hv, hb]
              · left
                refine ⟨?_, hv⟩
                by_contra ha
                apply h2'; intro u hu; rw [h0, Sym2.mem_iff] at hu
                rcases hu with rfl | rfl <;> simp [hv, ha]
            have he_eq : c₂ j = e := (hc₂_iff j e h2' hecut).mp he2
            rw [← hEq] at he_eq
            have he1 : ⟨e, hcut_notS e hecut⟩ ∈ M₁ i :=
              (hc₁_iff i e (hcut_notS e hecut) hecut).mpr he_eq
            refine ⟨e, hcut_notS e hecut, ⟨he1, ?_⟩, rfl⟩
            simp only [H₁, contractGraph, Sym2.mem_map]
            exact ⟨v, hve, by simp [hv]⟩
        · rintro ⟨e, h1', ⟨he1, hv1⟩, rfl⟩
          refine ⟨Or.inl ⟨e, h1', he1, rfl⟩, ?_⟩
          simp only [H₁, contractGraph, Sym2.mem_map] at hv1
          rcases hv1 with ⟨u, hu, huEq⟩
          by_cases huS : u ∈ S
          · simp [huS] at huEq
          · simp only [huS, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at huEq
            exact huEq ▸ hu
      rw [hfilt, Finset.card_image_of_injective _ Subtype.val_injective, hM₁ i]
  let P := { p : ι₁ × ι₂ // c₁ p.1 = c₂ p.2 }
  let W : P → ℝ := fun p ↦ w₁ p.1.1 * w₂ p.1.2 / x (c₁ p.1.1)
  have hsum_P : ∀ f : ι₁ × ι₂ → ℝ,
      ∑ p : P, f p.1 = ∑ i : ι₁, ∑ j : ι₂, if c₁ i = c₂ j then f (i, j) else 0 := fun f ↦ by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
  rw [PMConvexHull, mem_convexHull_iff_exists_fintype]
  refine ⟨P, inferInstance, W, fun p ↦ pmInd (glueM p.1), ?_, ?_, ?_, ?_⟩
  · intro p
    exact div_nonneg (mul_nonneg (hw₁ p.1.1) (hw₂ p.1.2)) (le_of_lt (hx_pos _))
  · calc
      ∑ p : P, W p
        = ∑ i : ι₁, ∑ j : ι₂, if c₁ i = c₂ j then w₁ i * w₂ j / x (c₁ i) else 0 :=
          hsum_P (fun p ↦ w₁ p.1 * w₂ p.2 / x (c₁ p.1))
      _ = ∑ i : ι₁, w₁ i / x (c₁ i) * ∑ j : ι₂, (if c₂ j = c₁ i then w₂ j else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h : c₁ i = c₂ j
          · simp only [h, ↓reduceIte]; ring
          · have h' : c₂ j ≠ c₁ i := Ne.symm h
            simp only [h, h', ↓reduceIte, mul_zero]
      _ = ∑ i : ι₁, w₁ i / x (c₁ i) * x (c₁ i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hsum_c₂ (c₁ i) (hc₁_cut i)]
      _ = ∑ i : ι₁, w₁ i :=
          Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (ne_of_gt (hx_pos _))
      _ = 1 := hsum₁
  · intro p
    exact ⟨glueM p.1, hglue_pm p.1 p.2, rfl⟩
  · funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum_P (fun p ↦ w₁ p.1 * w₂ p.2 / x (c₁ p.1) * pmInd (glueM p) e)]
    by_cases h1e : ¬(∀ v ∈ H.ends e, v ∈ S)
    · have hmem_iff : ∀ i j, c₁ i = c₂ j → (e ∈ glueM (i, j) ↔ ⟨e, h1e⟩ ∈ M₁ i) := by
        intro i j hEq
        simp only [glueM, Finset.mem_union, Finset.mem_image, Subtype.exists]
        constructor
        · rintro (⟨e, _, hm, rfl⟩ | ⟨e, h', hm, rfl⟩)
          · exact hm
          · have hcut : e ∈ mCut H S := by
              rcases h : H.ends e with ⟨a, b⟩
              have h0 : H.ends e = s(a, b) := h
              rw [mem_mCut_mk H S h0]
              by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
              · exfalso; apply h1e; intro v hv; rw [h0, Sym2.mem_iff] at hv
                rcases hv with rfl | rfl <;> assumption
              · exact Or.inl ⟨ha, hb⟩
              · exact Or.inr ⟨hb, ha⟩
              · exfalso; apply h'; intro v hv; rw [h0, Sym2.mem_iff] at hv
                rcases hv with rfl | rfl <;> simp [ha, hb]
            have hce : c₂ j = e := (hc₂_iff j e h' hcut).mp hm
            rw [← hEq] at hce
            exact (hc₁_iff i e h1e hcut).mpr hce
        · intro hm
          exact Or.inl ⟨e, h1e, hm, rfl⟩
      calc
        ∑ i : ι₁, ∑ j : ι₂,
            (if c₁ i = c₂ j then w₁ i * w₂ j / x (c₁ i) * pmInd (glueM (i, j)) e else 0)
          = ∑ i : ι₁, (w₁ i * pmInd (M₁ i) ⟨e, h1e⟩) / x (c₁ i) *
              ∑ j : ι₂, (if c₂ j = c₁ i then w₂ j else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases h : c₁ i = c₂ j
            · simp only [h, ↓reduceIte, pmInd, hmem_iff i j h]
              split_ifs <;> ring
            · have h' : c₂ j ≠ c₁ i := Ne.symm h
              simp only [h, h', ↓reduceIte, mul_zero]
        _ = ∑ i : ι₁, (w₁ i * pmInd (M₁ i) ⟨e, h1e⟩) / x (c₁ i) * x (c₁ i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hsum_c₂ (c₁ i) (hc₁_cut i)]
        _ = ∑ i : ι₁, w₁ i * pmInd (M₁ i) ⟨e, h1e⟩ :=
            Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (ne_of_gt (hx_pos _))
        _ = x e := by
            have hval := congrFun hcomb₁ ⟨e, h1e⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
            rw [← hval]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hz₁Eq i]
    · push Not at h1e
      have h2e : ¬(∀ v ∈ H.ends e, v ∈ Sᶜ) := by
        intro hall
        rcases h : H.ends e with ⟨a, b⟩
        have h0 : H.ends e = s(a, b) := h
        have ha1 := h1e a (h0 ▸ Sym2.mem_mk_left a b)
        have ha2 := hall a (h0 ▸ Sym2.mem_mk_left a b)
        simp [ha1] at ha2
      have hmem_iff : ∀ i j, e ∈ glueM (i, j) ↔ ⟨e, h2e⟩ ∈ M₂ j := by
        intro i j
        simp only [glueM, Finset.mem_union, Finset.mem_image, Subtype.exists]
        constructor
        · rintro (⟨e, h', _, rfl⟩ | ⟨e, _, hm, rfl⟩)
          · exact absurd h1e h'
          · exact hm
        · intro hm
          exact Or.inr ⟨e, h2e, hm, rfl⟩
      rw [Finset.sum_comm]
      calc
        ∑ j : ι₂, ∑ i : ι₁,
            (if c₁ i = c₂ j then w₁ i * w₂ j / x (c₁ i) * pmInd (glueM (i, j)) e else 0)
          = ∑ j : ι₂, (w₂ j * pmInd (M₂ j) ⟨e, h2e⟩) / x (c₂ j) *
              ∑ i : ι₁, (if c₁ i = c₂ j then w₁ i else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h : c₁ i = c₂ j
            · simp only [h, ↓reduceIte, pmInd, hmem_iff i j]
              split_ifs <;> ring
            · simp only [h, ↓reduceIte, mul_zero]
        _ = ∑ j : ι₂, (w₂ j * pmInd (M₂ j) ⟨e, h2e⟩) / x (c₂ j) * x (c₂ j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hsum_c₁ (c₂ j) (hc₂_cut j)]
        _ = ∑ j : ι₂, w₂ j * pmInd (M₂ j) ⟨e, h2e⟩ :=
            Finset.sum_congr rfl fun j _ ↦ div_mul_cancel₀ _ (ne_of_gt (hx_pos _))
        _ = x e := by
            have hval := congrFun hcomb₂ ⟨e, h2e⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
            rw [← hval]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hz₂Eq j]

end CycleAndContraction

end Papers.arxiv_2401_03616
