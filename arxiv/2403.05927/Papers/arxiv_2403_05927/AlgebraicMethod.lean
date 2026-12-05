module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Miralaei, Ali Mohammadian, Behruz
   Tayfeh-Rezaie, "Bootstrap percolation on the Hamming graphs", arXiv:2403.05927,
   https://arxiv.org/abs/2403.05927, DOI: https://doi.org/10.1016/j.disc.2025.114713. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.EdgeBootstrap
public import PaperLib.Combinatorics.SimpleGraph.WeakSaturation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases

/-!
# The Algebraic Method for Edge Bootstrap Percolation

This module formalizes Section 2 ("The algebraic method") of Miralaei--Mohammadian--Tayfeh-Rezaie
(`arXiv:2403.05927`), proving the Hambardzumyan--Hatami--Qian polynomial lower bound on the
$r$-edge bootstrap percolation number via the Balogh--Bollob\'as--Morris--Riordan framework:

- `Papers.arxiv_2403_05927.hhSubmodule`: the polynomial recognition subspace
  $W_c(G, r) \subseteq \mathbb{R}^{E(G)}$ (Definition 2.2), together with its
  membership, zero-degree, monotonicity, and graph-isomorphism invariance API.
- `Papers.arxiv_2403_05927.exists_nonzero_weights_eval_eq_zero`: the Vandermonde / Lagrange
  nodal-weight zero-sum lemma showing that $r + 1$ distinct real nodes admit nonzero weights
  annihilating every polynomial of degree $< r$ (Proposition 2.4).
- `Papers.arxiv_2403_05927.finrank_hhSubmodule_le_edgeBootstrapNumber`: Theorem 2.3
  ($\dim W_c(G, r) \le m_e(G, r)$) deduced from `SimpleGraph.finrank_span_le_weakSaturationNumber`
  (Theorem 2.1).

## Source correspondence

Corresponds to `main.tex` lines 227--328:
- Theorem 2.1: `SimpleGraph.finrank_span_le_weakSaturationNumber` (imported upstream).
- Definition 2.2: `hhSubmodule`, `mem_hhSubmodule_iff`, `mem_hhSubmodule_iff_edge`,
  `hhSubmodule_zero`, `finrank_hhSubmodule_zero`, `hhSubmodule_mono`,
  `linearEquiv_hhSubmodule_of_iso`, `finrank_hhSubmodule_pullback`.
- Theorem 2.3 and Proposition 2.4: `exists_nonzero_weights_eval_eq_zero`,
  `finrank_hhSubmodule_le_edgeBootstrapNumber`.
-/

public section

open Finset Function Polynomial SimpleGraph

namespace Papers.arxiv_2403_05927

section RecognizingSubmodule

variable {V V' : Type*}

/-- The Hambardzumyan--Hatami--Qian polynomial recognition subspace $W_c(G, r)$ over `ℝ`:
functions `φ : G.edgeSet → ℝ` recognized by vertex polynomials `P : V → Polynomial ℝ` of
degree strictly less than `r` (`P v ∈ Polynomial.degreeLT ℝ r`) satisfying
`P u (c(uv)) = P v (c(uv)) = φ(uv)` for every edge `uv` of `G`. -/
noncomputable def hhSubmodule (G : SimpleGraph V) (c : G.EdgeLabeling ℝ) (r : ℕ) :
    Submodule ℝ (G.edgeSet → ℝ) where
  carrier := {φ : G.edgeSet → ℝ | ∃ P : V → Polynomial ℝ,
    (∀ v : V, P v ∈ Polynomial.degreeLT ℝ r) ∧
    ∀ u v : V, ∀ h : G.Adj u v, (P u).eval (c.get u v h) = φ ⟨s(u, v), h⟩}
  zero_mem' := by
    refine ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, fun u v h ↦ ?_⟩
    simp
  add_mem' := by
    rintro φ ψ ⟨P, hP_deg, hP_eval⟩ ⟨Q, hQ_deg, hQ_eval⟩
    refine ⟨fun v ↦ P v + Q v, fun v ↦ Submodule.add_mem _ (hP_deg v) (hQ_deg v),
      fun u v h ↦ ?_⟩
    simp [hP_eval u v h, hQ_eval u v h]
  smul_mem' := by
    rintro a φ ⟨P, hP_deg, hP_eval⟩
    refine ⟨fun v ↦ a • P v, fun v ↦ Submodule.smul_mem _ a (hP_deg v), fun u v h ↦ ?_⟩
    simp [hP_eval u v h]

/-- Definitional expansion of `hhSubmodule`. -/
theorem hhSubmodule_def (G : SimpleGraph V) (c : G.EdgeLabeling ℝ) (r : ℕ) :
    (hhSubmodule G c r : Set (G.edgeSet → ℝ)) =
      {φ : G.edgeSet → ℝ | ∃ P : V → Polynomial ℝ,
        (∀ v : V, P v ∈ Polynomial.degreeLT ℝ r) ∧
        ∀ u v : V, ∀ h : G.Adj u v, (P u).eval (c.get u v h) = φ ⟨s(u, v), h⟩} := by
  rfl

/-- Definitional carrier characterization of `hhSubmodule`. -/
@[simp]
theorem mem_hhSubmodule_iff {G : SimpleGraph V} {c : G.EdgeLabeling ℝ} {r : ℕ}
    {φ : G.edgeSet → ℝ} :
    φ ∈ hhSubmodule G c r ↔ ∃ P : V → Polynomial ℝ,
      (∀ v : V, P v ∈ Polynomial.degreeLT ℝ r) ∧
      ∀ u v : V, ∀ h : G.Adj u v, (P u).eval (c.get u v h) = φ ⟨s(u, v), h⟩ := by
  exact Iff.rfl

/-- Symmetric edge-wise characterization of `hhSubmodule`: `P u (c(uv)) = P v (c(uv)) = φ(uv)`
for every edge `{u, v}` of `G`. -/
theorem mem_hhSubmodule_iff_edge {G : SimpleGraph V} {c : G.EdgeLabeling ℝ} {r : ℕ}
    {φ : G.edgeSet → ℝ} :
    φ ∈ hhSubmodule G c r ↔ ∃ P : V → Polynomial ℝ,
      (∀ v : V, P v ∈ Polynomial.degreeLT ℝ r) ∧
      ∀ u v : V, ∀ h : G.Adj u v,
        (P u).eval (c.get u v h) = φ ⟨s(u, v), h⟩ ∧
        (P v).eval (c.get u v h) = φ ⟨s(u, v), h⟩ := by
  rw [mem_hhSubmodule_iff]
  constructor
  · rintro ⟨P, hdeg, heval⟩
    refine ⟨P, hdeg, fun u v h ↦ ⟨heval u v h, ?_⟩⟩
    have hswap : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    simpa [EdgeLabeling.get_comm u v h.symm, hswap] using heval v u h.symm
  · rintro ⟨P, hdeg, heval⟩
    exact ⟨P, hdeg, fun u v h ↦ (heval u v h).1⟩

/-- For `r = 0`, every polynomial in `degreeLT ℝ 0` is zero, so `W_c(G, 0) = ⊥`. -/
@[simp]
theorem hhSubmodule_zero (G : SimpleGraph V) (c : G.EdgeLabeling ℝ) :
    hhSubmodule G c 0 = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [mem_hhSubmodule_iff] at hφ
  obtain ⟨P, hP_deg, hP_eval⟩ := hφ
  rw [Submodule.mem_bot]
  funext ⟨e, he⟩
  induction e using Sym2.inductionOn with | _ u v =>
  have hPu : P u = 0 := by
    have hlt := (Polynomial.mem_degreeLT).mp (hP_deg u)
    exact Polynomial.degree_eq_bot.mp ((Nat.WithBot.lt_zero_iff).mp hlt)
  have hval := hP_eval u v he
  rw [hPu, Polynomial.eval_zero] at hval
  exact hval.symm

/-- For `r = 0`, `dim W_c(G, 0) = 0`. -/
@[simp]
theorem finrank_hhSubmodule_zero (G : SimpleGraph V) (c : G.EdgeLabeling ℝ) :
    Module.finrank ℝ (hhSubmodule G c 0) = 0 := by
  rw [hhSubmodule_zero, finrank_bot]

/-- Monotonicity of `hhSubmodule` in the degree bound `r`. -/
theorem hhSubmodule_mono (G : SimpleGraph V) (c : G.EdgeLabeling ℝ) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : hhSubmodule G c r₁ ≤ hhSubmodule G c r₂ := by
  intro φ hφ
  rw [mem_hhSubmodule_iff] at hφ ⊢
  obtain ⟨P, hP_deg, hP_eval⟩ := hφ
  exact ⟨P, fun v ↦ Polynomial.degreeLT_mono h (hP_deg v), hP_eval⟩

private def isoEdgeEquiv' {G' : SimpleGraph V'} {G : SimpleGraph V} (ψ : G' ≃g G) :
    G'.edgeSet ≃ G.edgeSet where
  toFun := ψ.toHom.mapEdgeSet
  invFun := ψ.symm.toHom.mapEdgeSet
  left_inv e := by
    obtain ⟨e_raw, he_mem⟩ := e
    induction e_raw using Sym2.inductionOn with | _ x y =>
    apply Subtype.ext
    simp [Hom.mapEdgeSet]
  right_inv e := by
    obtain ⟨e_raw, he_mem⟩ := e
    induction e_raw using Sym2.inductionOn with | _ x y =>
    apply Subtype.ext
    simp [Hom.mapEdgeSet]

/-- Graph isomorphisms induce linear equivalences between `hhSubmodule` spaces via edge
pullback. -/
noncomputable def linearEquiv_hhSubmodule_of_iso {G' : SimpleGraph V'} {G : SimpleGraph V}
    (ψ : G' ≃g G) (c : G.EdgeLabeling ℝ) (r : ℕ) :
    hhSubmodule G' (c.pullback ψ.toHom) r ≃ₗ[ℝ] hhSubmodule G c r where
  toFun φ := ⟨fun e ↦ φ.1 ((isoEdgeEquiv' ψ).symm e), by
    have hmem := φ.2
    rw [mem_hhSubmodule_iff] at hmem ⊢
    obtain ⟨P, hP_deg, hP_eval⟩ := hmem
    refine ⟨fun v ↦ P (ψ.symm v), fun v ↦ hP_deg (ψ.symm v), fun u v huv ↦ ?_⟩
    have hadj' : G'.Adj (ψ.symm u) (ψ.symm v) := ψ.symm.map_rel_iff.mpr huv
    have hget : (c.pullback ψ.toHom).get (ψ.symm u) (ψ.symm v) hadj' = c.get u v huv := by
      simp [EdgeLabeling.get, EdgeLabeling.pullback_apply, Hom.mapEdgeSet]
    have hmap : (isoEdgeEquiv' ψ).symm ⟨s(u, v), huv⟩ = ⟨s(ψ.symm u, ψ.symm v), hadj'⟩ := by
      apply Subtype.ext
      simp [isoEdgeEquiv', Hom.mapEdgeSet]
    rw [← hget, hmap]
    exact hP_eval (ψ.symm u) (ψ.symm v) hadj'⟩
  invFun φ := ⟨fun e' ↦ φ.1 (isoEdgeEquiv' ψ e'), by
    have hmem := φ.2
    rw [mem_hhSubmodule_iff] at hmem ⊢
    obtain ⟨P, hP_deg, hP_eval⟩ := hmem
    refine ⟨fun v' ↦ P (ψ v'), fun v' ↦ hP_deg (ψ v'), fun u' v' huv' ↦ ?_⟩
    have hadj : G.Adj (ψ u') (ψ v') := ψ.map_rel_iff.mpr huv'
    have hget : (c.pullback ψ.toHom).get u' v' huv' = c.get (ψ u') (ψ v') hadj := by
      simp [EdgeLabeling.get, EdgeLabeling.pullback_apply, Hom.mapEdgeSet]
    have hmap : isoEdgeEquiv' ψ ⟨s(u', v'), huv'⟩ = ⟨s(ψ u', ψ v'), hadj⟩ := by
      apply Subtype.ext
      simp [isoEdgeEquiv', Hom.mapEdgeSet]
    rw [hget, hmap]
    exact hP_eval (ψ u') (ψ v') hadj⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv φ := by
    ext e'
    change φ.1 ((isoEdgeEquiv' ψ).symm (isoEdgeEquiv' ψ e')) = φ.1 e'
    rw [(isoEdgeEquiv' ψ).symm_apply_apply]
  right_inv φ := by
    ext e
    change φ.1 (isoEdgeEquiv' ψ ((isoEdgeEquiv' ψ).symm e)) = φ.1 e
    rw [(isoEdgeEquiv' ψ).apply_symm_apply]

/-- Pulling back a coloring along a graph isomorphism preserves `Module.finrank` of
`hhSubmodule`. -/
theorem finrank_hhSubmodule_pullback {G' : SimpleGraph V'} {G : SimpleGraph V}
    (ψ : G' ≃g G) (c : G.EdgeLabeling ℝ) (r : ℕ) :
    Module.finrank ℝ (hhSubmodule G' (c.pullback ψ.toHom) r) =
      Module.finrank ℝ (hhSubmodule G c r) :=
  (linearEquiv_hhSubmodule_of_iso ψ c r).finrank_eq

end RecognizingSubmodule

section LagrangeAnnihilation

/-- Given `r + 1` distinct real nodes `nodes '' s`, there exist nonzero weights `lam` on `s`
annihilating every polynomial `P` of degree `< r` (`∑ i ∈ s, lam i * P.eval (nodes i) = 0`),
constructed explicitly from Lagrange nodal weights. -/
theorem exists_nonzero_weights_eval_eq_zero {ι : Type*} (s : Finset ι)
    {r : ℕ} (hs : #s = r + 1) {nodes : ι → ℝ} (hinj : Set.InjOn nodes s) :
    ∃ lam : ι → ℝ, (∀ i ∈ s, lam i ≠ 0) ∧
      ∀ P ∈ Polynomial.degreeLT ℝ r, ∑ i ∈ s, lam i * P.eval (nodes i) = 0 := by
  classical
  refine ⟨fun i ↦ Lagrange.nodalWeight s nodes i,
    fun i hi ↦ Lagrange.nodalWeight_ne_zero hinj hi, fun P hP ↦ ?_⟩
  have hP_lt_r : P.degree < (r : WithBot ℕ) := (Polynomial.mem_degreeLT).mp hP
  have hP_lt_card : P.degree < (#s : WithBot ℕ) := by
    refine lt_of_lt_of_le hP_lt_r ?_
    rw [Nat.cast_le]
    omega
  have hcoeff := Lagrange.coeff_eq_sum hinj hP_lt_card
  have hcard_sub : #s - 1 = r := by omega
  have hP_coeff : P.coeff (#s - 1) = 0 := by
    rw [hcard_sub]
    exact Polynomial.coeff_eq_zero_of_degree_lt hP_lt_r
  rw [hP_coeff] at hcoeff
  have hsum : (∑ i ∈ s, Lagrange.nodalWeight s nodes i * P.eval (nodes i)) =
      ∑ i ∈ s, P.eval (nodes i) / ∏ j ∈ s.erase i, (nodes i - nodes j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lagrange.nodalWeight, div_eq_mul_inv, mul_comm, ← Finset.prod_inv_distrib]
  rw [hsum, ← hcoeff]

end LagrangeAnnihilation

section HHTheorem

/-- Every linear functional vanishing on `Set.range w` vanishes everywhere when `w` is built from
a basis of a finite-dimensional subspace of functions on `E`. -/
private lemma span_eval_eq_top_of_basis {E : Type*} {k : ℕ} (B : Fin k → (E → ℝ))
    (hB_ind : LinearIndependent ℝ B) :
    Submodule.span ℝ (Set.range (fun e : E ↦ fun j : Fin k ↦ B j e)) = ⊤ := by
  classical
  let w : E → (Fin k → ℝ) := fun e j ↦ B j e
  rw [eq_top_iff]
  by_contra hnot
  have hlt : Submodule.span ℝ (Set.range w) < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ hnot h.ge
  obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top hlt (inferInstance : Module.Projective ℝ _)
  have hφ_on_w : ∀ e : E, φ (w e) = 0 := fun e ↦ by
    have hmem : φ (w e) ∈ (Submodule.span ℝ (Set.range w)).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨e, rfl⟩)
    rw [hφ_ker, Submodule.mem_bot] at hmem
    exact hmem
  let e_basis := Pi.basisFun ℝ (Fin k)
  let c : Fin k → ℝ := fun j ↦ φ (e_basis j)
  have hc_sum : (∑ j : Fin k, c j • B j) = 0 := by
    ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hw_decomp : w e = ∑ j : Fin k, B j e • e_basis j := by
      ext j
      simp [w, e_basis, Pi.basisFun_apply, Pi.single_apply]
    have h0 := hφ_on_w e
    rw [hw_decomp, map_sum] at h0
    simpa [c, map_smul, smul_eq_mul, mul_comm] using h0
  have hc_zero := (Fintype.linearIndependent_iff.mp hB_ind) c hc_sum
  apply hφ_ne
  apply e_basis.ext
  intro j
  simp [c, hc_zero j]

/-- **Hambardzumyan--Hatami--Qian polynomial lower bound**, proved via the
Balogh--Bollob\'as--Morris--Riordan linear-algebra lower bound and Lagrange nodal weights: for
any proper real edge coloring `c` of a finite graph `G` and any `r : ℕ`,
`dim W_c(G, r) ≤ m_e(G, r)`. -/
theorem finrank_hhSubmodule_le_edgeBootstrapNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) (c : G.EdgeLabeling ℝ) (hc : G.IsProperEdgeColoring c) (r : ℕ) :
    Module.finrank ℝ (hhSubmodule G c r) ≤ G.edgeBootstrapNumber r := by
  classical
  have _ : Finite G.edgeSet := inferInstance
  have _ : FiniteDimensional ℝ (G.edgeSet → ℝ) := inferInstance
  have _ : FiniteDimensional ℝ (hhSubmodule G c r) := inferInstance
  let k : ℕ := Module.finrank ℝ (hhSubmodule G c r)
  let B : Module.Basis (Fin k) ℝ (hhSubmodule G c r) := Module.finBasis ℝ (hhSubmodule G c r)
  let Bfn : Fin k → (G.edgeSet → ℝ) := fun j ↦ (B j).1
  have hB_ind : LinearIndependent ℝ Bfn := by
    have hli : LinearIndependent ℝ (fun j : Fin k ↦ (B j : hhSubmodule G c r)) :=
      B.linearIndependent
    exact LinearIndependent.map' hli (hhSubmodule G c r).subtype (Submodule.ker_subtype _)
  let w : G.edgeSet → (Fin k → ℝ) := fun e j ↦ Bfn j e
  have hw_span : Submodule.span ℝ (Set.range w) = ⊤ := span_eval_eq_top_of_basis Bfn hB_ind
  have hw_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = k := by
    rw [hw_span, finrank_top, Module.finrank_fin_fun]
  have hP_exists : ∀ j : Fin k, ∃ P : V → Polynomial ℝ,
      (∀ v : V, P v ∈ Polynomial.degreeLT ℝ r) ∧
      ∀ u v : V, ∀ h : G.Adj u v, (P u).eval (c.get u v h) = Bfn j ⟨s(u, v), h⟩ :=
    fun j ↦ (mem_hhSubmodule_iff).mp (B j).2
  choose P hP_deg hP_eval using hP_exists
  have hw_dep : ∀ (S : G.Subgraph), Nonempty (S.coe ≃g starGraph (0 : Fin (r + 2))) →
      ∃ lam : S.edgeSet → ℝ, (∀ e, lam e ≠ 0) ∧
        ∑ᶠ e : S.edgeSet, lam e • w ⟨e.1, S.edgeSet_subset e.2⟩ = 0 := by
    rintro S ⟨ψ⟩
    let _ : Fintype S.edgeSet := Fintype.ofFinite S.edgeSet
    let v : V := (ψ.symm 0).1
    have hv : v ∈ S.verts := (ψ.symm 0).2
    let edgeOf : {x : Fin (r + 2) // x ≠ 0} → S.edgeSet := fun x ↦
      ⟨s(v, (ψ.symm x.1).1), by
        change S.Adj (ψ.symm 0).1 (ψ.symm x.1).1
        exact ψ.symm.map_rel_iff.mpr (starGraph_adj.mpr ⟨x.2.symm, Or.inl rfl⟩)⟩
    have hedgeOf_bij : Bijective edgeOf := by
      refine ⟨fun x₁ x₂ hx ↦ ?_, fun e ↦ ?_⟩
      · have hsym := congrArg Subtype.val hx
        change s((ψ.symm 0).1, (ψ.symm x₁.1).1) = s((ψ.symm 0).1, (ψ.symm x₂.1).1) at hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨h1, _⟩
        · have h' : ψ.symm x₁.1 = ψ.symm x₂.1 := Subtype.ext h
          exact Subtype.ext (ψ.symm.injective h')
        · have h0 : ψ.symm x₂.1 = ψ.symm 0 := Subtype.ext h1.symm
          exact (x₂.2 (ψ.symm.injective h0)).elim
      · obtain ⟨e_raw, he_mem⟩ := e
        induction e_raw using Sym2.inductionOn with | _ a b =>
        have ha : a ∈ S.verts := S.edge_vert he_mem
        have hb : b ∈ S.verts := S.edge_vert he_mem.symm
        have hadj : (starGraph (0 : Fin (r + 2))).Adj (ψ ⟨a, ha⟩) (ψ ⟨b, hb⟩) :=
          ψ.map_rel_iff.mpr he_mem
        rw [starGraph_adj] at hadj
        rcases hadj.2 with h0 | h0
        · have ha0 : a = v := congrArg Subtype.val ((ψ.symm_apply_eq).mpr h0.symm).symm
          refine ⟨⟨ψ ⟨b, hb⟩, fun h ↦ hadj.1.symm (h.trans h0.symm)⟩, Subtype.ext ?_⟩
          simp [edgeOf, ha0]
        · have hb0 : b = v := congrArg Subtype.val ((ψ.symm_apply_eq).mpr h0.symm).symm
          refine ⟨⟨ψ ⟨a, ha⟩, fun h ↦ hadj.1 (h.trans h0.symm)⟩, Subtype.ext ?_⟩
          simp [edgeOf, hb0, Sym2.eq_swap]
    have hcard_S : #(Finset.univ : Finset S.edgeSet) = r + 1 := by
      have hcard_sub : Fintype.card {x : Fin (r + 2) // x ≠ 0} = r + 1 := by
        have h : Fintype.card {x : Fin (r + 2) // ¬ x = 0} =
            Fintype.card (Fin (r + 2)) - Fintype.card {x : Fin (r + 2) // x = 0} :=
          Fintype.card_subtype_compl (fun x : Fin (r + 2) ↦ x = 0)
        have h1 : Fintype.card {x : Fin (r + 2) // x = 0} = 1 :=
          Fintype.card_unique
        rw [Fintype.card_fin, h1] at h
        exact h.trans (by omega)
      rw [Finset.card_univ, ← Fintype.card_of_bijective hedgeOf_bij, hcard_sub]
    let nodes : S.edgeSet → ℝ := fun e ↦ c ⟨e.1, S.edgeSet_subset e.2⟩
    have hv_mem : ∀ e : S.edgeSet, v ∈ e.1 := fun e ↦ by
      obtain ⟨x, rfl⟩ := hedgeOf_bij.surjective e
      exact Sym2.mem_mk_left _ _
    have hinj_nodes : Set.InjOn nodes (Finset.univ : Finset S.edgeSet) := by
      intro e₁ _ e₂ _ hne
      by_contra hneq
      have he_ne : (⟨e₁.1, S.edgeSet_subset e₁.2⟩ : G.edgeSet) ≠ ⟨e₂.1, S.edgeSet_subset e₂.2⟩ :=
        fun h ↦ hneq (Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h))
      exact hc (lineGraph_adj_iff_exists.2 ⟨he_ne, v, hv_mem e₁, hv_mem e₂⟩) hne
    obtain ⟨lam, hlam_ne, hlam_poly⟩ :=
      exists_nonzero_weights_eval_eq_zero (Finset.univ : Finset S.edgeSet) hcard_S hinj_nodes
    refine ⟨lam, fun e ↦ hlam_ne e (Finset.mem_univ e), ?_⟩
    rw [finsum_eq_sum_of_fintype]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hterm : ∀ e : S.edgeSet,
        lam e * w ⟨e.1, S.edgeSet_subset e.2⟩ j = lam e * (P j v).eval (nodes e) := fun e ↦ by
      obtain ⟨u, hu_eq⟩ := Sym2.mem_iff_exists.mp (hv_mem e)
      have hadj : G.Adj v u := by
        rw [← G.mem_edgeSet, ← hu_eq]
        exact S.edgeSet_subset e.2
      have he_eq : (⟨e.1, S.edgeSet_subset e.2⟩ : G.edgeSet) = ⟨s(v, u), hadj⟩ :=
        Subtype.ext hu_eq
      have hnode : nodes e = c.get v u hadj := by
        simp [nodes, EdgeLabeling.get, he_eq]
      rw [hnode]
      change lam e * Bfn j ⟨e.1, S.edgeSet_subset e.2⟩ = _
      rw [he_eq, hP_eval j v u hadj]
    simp_rw [hterm]
    exact hlam_poly (P j v) (hP_deg j v)
  rw [edgeBootstrapNumber_def]
  change k ≤ G.weakSaturationNumber (starGraph (0 : Fin (r + 2)))
  rw [← hw_dim]
  exact finrank_span_le_weakSaturationNumber w hw_dep

/-- Non-vacuity check for `r = 0`: both `dim W_c(G, 0)` and `m_e(G, 0)` vanish on any finite
graph `G`. -/
theorem finrank_hhSubmodule_zero_eq_edgeBootstrapNumber_zero (V : Type*) [Finite V]
    (G : SimpleGraph V) (c : G.EdgeLabeling ℝ) :
    Module.finrank ℝ (hhSubmodule G c 0) = G.edgeBootstrapNumber 0 := by
  simp

end HHTheorem

end Papers.arxiv_2403_05927
