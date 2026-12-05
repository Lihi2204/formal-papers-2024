module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan Farrell, Chris Parker, "The
   connectivity of the normalising and permuting graph of a finite soluble group",
   arXiv:2411.19837, https://arxiv.org/abs/2411.19837. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2411_19837.Graphs
public import Papers.arxiv_2411_19837.SharpnessExample
public import TauCeti.GroupTheory.TrivialIntersection
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Papers.arxiv_2411_19837.DiameterBound
import Papers.arxiv_2411_19837.Frobenius

/-!
# Main Theorems: Connectivity and Diameter 6 Bound for Normalising and Permuting Graphs

This module combines the Frobenius connectivity classification (`Frobenius.lean`), the non-Frobenius
diameter bound (`DiameterBound.lean`), and the sharpness example (`SharpnessExample.lean`) to
prove Theorem `\label{Diam 6}` and Corollary `\label{cor:permuting graphs}` of Farrell and Parker
(2024), completely under standard Lean axioms.

## Main declarations

* `normalisingGraph_not_preconnected_iff`, `normalisingGraph_not_connected_iff`: exact
  Frobenius-complement prime characterization of disconnected normalising graphs $\Gamma(G)$.
* `normalisingGraph_connectedComponent_diam_le_two_of_not_preconnected`: every connected component
  of a disconnected normalising graph has diameter at most $2$.
* `normalisingGraph_ediam_le_six_of_preconnected`,
  `normalisingGraph_diam_le_six_of_preconnected`,
  `normalisingGraph_diam_le_six_of_connected`: $\mathrm{diam}(\Gamma(G)) \le 6$ whenever
  $\Gamma(G)$ is connected.
* `normalisingGraph_diam_sharpnessGroup`,
  `exists_finite_soluble_normalisingGraph_diam_eq_six`: tightness $\mathrm{diam}(\Gamma(G)) = 6$.
* `theorem_diam_six`, `theorem_diam_six_connected`: bundled Theorem `\label{Diam 6}`.
* `permutingGraph_preconnected_iff`, `permutingGraph_connected_iff`,
  `permutingGraph_diam_le_six_of_preconnected`, `permutingGraph_diam_sharpnessGroup`,
  `exists_finite_soluble_permutingGraph_diam_eq_six`, `corollary_permuting_graphs`,
  `corollary_permuting_graphs_connected`: Corollary `\label{cor:permuting graphs}` and its proof.

## Source correspondence

* `Normalising_and_Permuting_Graphs.tex`, Section 1 (Introduction):
  Theorem `\label{Diam 6}` and Corollary `\label{cor:permuting graphs}`, together with the final
  deduction in Section 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19837

open Subgroup
open scoped Pointwise Papers.arxiv_2411_19837

/-! ### 1. Theorem 1: Normalising Graph Connectivity and Diameter Bound -/

/-- For a finite soluble group $G$, the normalising graph $\Gamma(G)$ fails to be preconnected if
and only if $G = KC$ is a Frobenius group with kernel $K$ and complement $C$ such that $p \nmid
r - 1$ for all primes $p \mid |C|$ and $r \mid |K|$. -/
theorem normalisingGraph_not_preconnected_iff {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] :
    ¬ (normalisingGraph G).Preconnected ↔
      ∃ (C : Subgroup G) (hC : TauCeti.IsFrobeniusComplement C),
        ∀ p r : ℕ, p.Prime → r.Prime → p ∣ Nat.card C →
          r ∣ Nat.card (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) → ¬ (p ∣ r - 1) := by
  constructor
  · intro hdisc
    have hfrob : ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C := by
      by_contra hnot
      exact hdisc (normalisingGraph_preconnected_of_not_frobenius hnot)
    obtain ⟨C, hC⟩ := hfrob
    exact ⟨C, hC, (frobenius_not_preconnected_iff hC).mp hdisc⟩
  · rintro ⟨C, hC, hprimes⟩
    exact (frobenius_not_preconnected_iff hC).mpr hprimes

/-- Connectedness version of `normalisingGraph_not_preconnected_iff` for non-trivial finite
soluble groups. -/
theorem normalisingGraph_not_connected_iff {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ¬ (normalisingGraph G).Connected ↔
      ∃ (C : Subgroup G) (hC : TauCeti.IsFrobeniusComplement C),
        ∀ p r : ℕ, p.Prime → r.Prime → p ∣ Nat.card C →
          r ∣ Nat.card (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) → ¬ (p ∣ r - 1) := by
  rw [← normalisingGraph_not_preconnected_iff]
  exact not_congr ⟨fun h ↦ h.preconnected, fun h ↦ ⟨h⟩⟩

/-- Every connected component of a disconnected normalising graph of a finite soluble group has
diameter at most $2$. -/
theorem normalisingGraph_connectedComponent_diam_le_two_of_not_preconnected
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hdisc : ¬ (normalisingGraph G).Preconnected)
    (c : (normalisingGraph G).ConnectedComponent) :
    ((normalisingGraph G).induce c.supp).diam ≤ 2 := by
  obtain ⟨C, hC, _⟩ := normalisingGraph_not_preconnected_iff.mp hdisc
  exact (frobenius_connectedComponents_of_not_preconnected hC hdisc).2.2.2 c

/-- If the normalising graph $\Gamma(G)$ of a finite soluble group $G$ is preconnected, then its
extended diameter is at most $6$. -/
theorem normalisingGraph_ediam_le_six_of_preconnected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hconn : (normalisingGraph G).Preconnected) :
    (normalisingGraph G).ediam ≤ 6 := by
  by_cases hfrob : ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C
  · obtain ⟨C, hC⟩ := hfrob
    by_cases hsub : Subsingleton G
    · exact SimpleGraph.ediam_le_of_edist_le fun x ↦ (x.2 (Subsingleton.elim x.1 1)).elim
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      have hne : (normalisingGraph G).ediam ≠ ⊤ :=
        SimpleGraph.connected_iff_ediam_ne_top.mp ⟨hconn⟩
      have hdiam4 : (normalisingGraph G).diam ≤ 4 :=
        frobenius_diam_le_four_of_preconnected hC hconn
      calc (normalisingGraph G).ediam = ((normalisingGraph G).diam : ℕ∞) :=
            (ENat.natCast_toNat hne).symm
        _ ≤ 4 := by exact_mod_cast hdiam4
        _ ≤ 6 := by decide
  · exact normalisingGraph_ediam_le_six_of_not_frobenius hfrob

/-- If the normalising graph $\Gamma(G)$ of a finite soluble group $G$ is preconnected, then its
diameter is at most $6$. -/
theorem normalisingGraph_diam_le_six_of_preconnected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hconn : (normalisingGraph G).Preconnected) :
    (normalisingGraph G).diam ≤ 6 :=
  ENat.toNat_le_of_le_natCast (normalisingGraph_ediam_le_six_of_preconnected hconn)

/-- Connectedness version of `normalisingGraph_diam_le_six_of_preconnected`. -/
theorem normalisingGraph_diam_le_six_of_connected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hconn : (normalisingGraph G).Connected) :
    (normalisingGraph G).diam ≤ 6 :=
  normalisingGraph_diam_le_six_of_preconnected hconn.preconnected

/-- The finite soluble group `SharpnessGroup` has connected normalising graph of diameter $6$. -/
theorem normalisingGraph_diam_sharpnessGroup :
    (normalisingGraph SharpnessGroup).Connected ∧ (normalisingGraph SharpnessGroup).diam = 6 := by
  have hconn : (normalisingGraph SharpnessGroup).Connected :=
    normalisingGraph_connected_of_not_frobenius not_exists_isFrobeniusComplement_sharpnessGroup
  have hle : (normalisingGraph SharpnessGroup).diam ≤ 6 :=
    normalisingGraph_diam_le_six_of_not_frobenius not_exists_isFrobeniusComplement_sharpnessGroup
  have hne : (normalisingGraph SharpnessGroup).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hed_ge : (6 : ℕ∞) ≤ (normalisingGraph SharpnessGroup).ediam :=
    six_le_edist_normalisingGraph_sharpnessGroup.trans SimpleGraph.edist_le_ediam
  have hge : 6 ≤ (normalisingGraph SharpnessGroup).diam := by
    rw [← ENat.natCast_le_natCast]
    calc (6 : ℕ∞) ≤ (normalisingGraph SharpnessGroup).ediam := hed_ge
      _ = ((normalisingGraph SharpnessGroup).diam : ℕ∞) := (ENat.natCast_toNat hne).symm
  exact ⟨hconn, le_antisymm hle hge⟩

/-- There exists a finite soluble group whose normalising graph is connected and has
diameter $6$. -/
theorem exists_finite_soluble_normalisingGraph_diam_eq_six :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
      (normalisingGraph G).Connected ∧ (normalisingGraph G).diam = 6 :=
  ⟨SharpnessGroup, inferInstance, inferInstance, inferInstance,
    normalisingGraph_diam_sharpnessGroup⟩

/-- Complete classification of disconnected normalising graphs of finite soluble groups, component
diameter bound $\le 2$, and global diameter bound $\le 6$. -/
theorem theorem_diam_six {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    ((¬ (normalisingGraph G).Preconnected ↔
      ∃ (C : Subgroup G) (hC : TauCeti.IsFrobeniusComplement C),
        ∀ p r : ℕ, p.Prime → r.Prime → p ∣ Nat.card C →
          r ∣ Nat.card (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) → ¬ (p ∣ r - 1)) ∧
    (¬ (normalisingGraph G).Preconnected →
      ∀ c : (normalisingGraph G).ConnectedComponent,
        ((normalisingGraph G).induce c.supp).diam ≤ 2)) ∧
    ((normalisingGraph G).Preconnected → (normalisingGraph G).diam ≤ 6) :=
  ⟨⟨normalisingGraph_not_preconnected_iff,
    fun hdisc c ↦ normalisingGraph_connectedComponent_diam_le_two_of_not_preconnected hdisc c⟩,
    normalisingGraph_diam_le_six_of_preconnected⟩

/-- Connectedness variant of `theorem_diam_six` for non-trivial finite soluble groups. -/
theorem theorem_diam_six_connected {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] :
    ((¬ (normalisingGraph G).Connected ↔
      ∃ (C : Subgroup G) (hC : TauCeti.IsFrobeniusComplement C),
        ∀ p r : ℕ, p.Prime → r.Prime → p ∣ Nat.card C →
          r ∣ Nat.card (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) → ¬ (p ∣ r - 1)) ∧
    (¬ (normalisingGraph G).Connected →
      ∀ c : (normalisingGraph G).ConnectedComponent,
        ((normalisingGraph G).induce c.supp).diam ≤ 2)) ∧
    ((normalisingGraph G).Connected → (normalisingGraph G).diam ≤ 6) :=
  ⟨⟨normalisingGraph_not_connected_iff,
    fun hdisc c ↦ normalisingGraph_connectedComponent_diam_le_two_of_not_preconnected
      (fun h ↦ hdisc ⟨h⟩) c⟩,
    normalisingGraph_diam_le_six_of_connected⟩

/-! ### 2. Corollary: Permuting Graph Connectivity & Diameter -/

private lemma exists_adj_exit_of_walk {V : Type*} {Γ : SimpleGraph V} {S : Set V}
    {u v : V} (w : Γ.Walk u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ a b : V, a ∉ S ∧ b ∈ S ∧ Γ.Adj a b := by
  induction w with
  | nil => exact (hu hv).elim
  | @cons _ b _ hadj _ ih =>
    by_cases hb : b ∈ S
    · exact ⟨_, b, hu, hb, hadj⟩
    · exact ih hb hv

/-- For a finite soluble group $G$, the permuting graph $\Psi(G)$ is preconnected if and only if
the normalising graph $\Gamma(G)$ is preconnected. -/
theorem permutingGraph_preconnected_iff {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    (permutingGraph G).Preconnected ↔ (normalisingGraph G).Preconnected := by
  constructor
  · intro hperm
    by_contra hdisc
    obtain ⟨C, hC, _⟩ := normalisingGraph_not_preconnected_iff.mp hdisc
    let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
    have hK_norm : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
    obtain ⟨k₀, hk₀⟩ := subgroupVerts_nonempty
      (TauCeti.frobeniusKernelSubgroup_ne_bot hC.isTISubgroup hC.ne_top)
    obtain ⟨c₀, hc₀⟩ := subgroupVerts_nonempty hC.ne_bot
    have hc₀_notK : c₀ ∉ subgroupVerts K := fun hc₀K ↦
      c₀.2 (Subgroup.disjoint_def.mp
        (TauCeti.frobeniusKernel_isComplement' hC.isTISubgroup).disjoint hc₀K hc₀)
    obtain ⟨w⟩ := hperm c₀ k₀
    obtain ⟨a, b, ha_notK, hb_K, hadj⟩ := exists_adj_exit_of_walk w hc₀_notK hk₀
    have hcomp := (frobenius_connectedComponents_of_not_preconnected hC hdisc).1
      ((normalisingGraph G).connectedComponentMk a)
    have ha_supp : a ∈ ((normalisingGraph G).connectedComponentMk a).supp := by
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rcases hcomp with hK_eq | ⟨k, hC_eq⟩
    · exact ha_notK (hK_eq ▸ ha_supp)
    · have ha_Ck : a ∈ subgroupVerts (MulAut.conj (k : G) • C) := hC_eq ▸ ha_supp
      have hdisj_Ck : ∀ z : G, z ∈ MulAut.conj (k : G) • C → z ∈ K → z = 1 := fun z hzC hzK ↦ by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
          MulAut.conj_inv_apply] at hzC
        have hzK' : (k : G)⁻¹ * z * (k : G) ∈ K := by
          simpa using hK_norm.conj_mem z hzK (k : G)⁻¹
        have h1 : (k : G)⁻¹ * z * (k : G) = 1 :=
          Subgroup.disjoint_def.mp
            (TauCeti.frobeniusKernel_isComplement' hC.isTISubgroup).disjoint hzK' hzC
        calc z = (k : G) * ((k : G)⁻¹ * z * (k : G)) * (k : G)⁻¹ := by group
          _ = 1 := by rw [h1]; group
      let A : Subgroup G := Subgroup.zpowers a.1
      let B : Subgroup G := Subgroup.zpowers b.1
      have hA_disj : ∀ z ∈ A, z ∈ K → z = 1 :=
        fun z hzA hzK ↦ hdisj_Ck z ((Subgroup.zpowers_le.mpr ha_Ck) hzA) hzK
      have hB_le_K : B ≤ K := Subgroup.zpowers_le.mpr hb_K
      have hAB_inf_K : (A ⊔ B) ⊓ K = B := by
        apply le_antisymm
        · rintro z ⟨hzAB, hzK⟩
          have hz_mul : z ∈ (A : Set G) * (B : Set G) := by
            rw [← ArePermutable.coe_sup_eq_mul hadj.2]; exact hzAB
          rcases Set.mem_mul.mp hz_mul with ⟨u, huA, v, hvB, rfl⟩
          have huK : u ∈ K := by
            simpa using K.mul_mem hzK (K.inv_mem (hB_le_K hvB))
          rw [hA_disj u huA huK, one_mul]
          exact hvB
        · exact le_inf le_sup_right hB_le_K
      have hnorm_AB : A ≤ Subgroup.normalizer (B : Set G) := fun u huA ↦ by
        rw [Subgroup.mem_normalizer_iff]
        intro v
        have hstep : ∀ (w : G), w ∈ A → ∀ z ∈ B, w * z * w⁻¹ ∈ B := fun w hwA z hzB ↦ by
          have hzAB : z ∈ A ⊔ B := Subgroup.mem_sup_right hzB
          have hwAB : w ∈ A ⊔ B := Subgroup.mem_sup_left hwA
          have h1 : w * z * w⁻¹ ∈ A ⊔ B := (A ⊔ B).mul_mem ((A ⊔ B).mul_mem hwAB hzAB)
            ((A ⊔ B).inv_mem hwAB)
          have h2 : w * z * w⁻¹ ∈ K := hK_norm.conj_mem z (hB_le_K hzB) w
          exact hAB_inf_K ▸ ⟨h1, h2⟩
        refine ⟨hstep u huA v, fun hv ↦ ?_⟩
        have h1 := hstep u⁻¹ (A.inv_mem huA) (u * v * u⁻¹) hv
        have heq : u⁻¹ * (u * v * u⁻¹) * (u⁻¹)⁻¹ = v := by group
        rwa [heq] at h1
      have hadj_norm : (normalisingGraph G).Adj a b := ⟨hadj.1, Or.inr hnorm_AB⟩
      have hb_supp : b ∈ ((normalisingGraph G).connectedComponentMk a).supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        exact hadj_norm.symm.reachable
      have hb_Ck : b ∈ subgroupVerts (MulAut.conj (k : G) • C) := hC_eq ▸ hb_supp
      exact b.2 (hdisj_Ck b.1 hb_Ck hb_K)
  · intro hnorm x y
    obtain ⟨w⟩ := hnorm x y
    exact ⟨w.map ⟨id, fun h ↦ normalisingGraph_le_permutingGraph h⟩⟩

/-- Connectedness equivalence between $\Psi(G)$ and $\Gamma(G)$ for non-trivial finite soluble
groups. -/
theorem permutingGraph_connected_iff {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] :
    (permutingGraph G).Connected ↔ (normalisingGraph G).Connected := by
  refine ⟨fun h ↦ ⟨permutingGraph_preconnected_iff.mp h.preconnected⟩,
    fun h ↦ ⟨permutingGraph_preconnected_iff.mpr h.preconnected⟩⟩

/-- If the permuting graph $\Psi(G)$ of a finite soluble group $G$ is preconnected, then its
extended diameter is at most $6$. -/
theorem permutingGraph_ediam_le_six_of_preconnected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hconn : (permutingGraph G).Preconnected) :
    (permutingGraph G).ediam ≤ 6 := by
  have hnorm_ediam : (normalisingGraph G).ediam ≤ 6 :=
    normalisingGraph_ediam_le_six_of_preconnected (permutingGraph_preconnected_iff.mp hconn)
  exact (SimpleGraph.ediam_le_of_edist_le fun x y ↦
    (SimpleGraph.edist_anti (normalisingGraph_le_permutingGraph (G := G))).trans
      SimpleGraph.edist_le_ediam).trans hnorm_ediam

/-- If the permuting graph $\Psi(G)$ of a finite soluble group $G$ is preconnected, then its
diameter is at most $6$. -/
theorem permutingGraph_diam_le_six_of_preconnected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hconn : (permutingGraph G).Preconnected) :
    (permutingGraph G).diam ≤ 6 :=
  ENat.toNat_le_of_le_natCast (permutingGraph_ediam_le_six_of_preconnected hconn)

/-- Connectedness version of `permutingGraph_diam_le_six_of_preconnected`. -/
theorem permutingGraph_diam_le_six_of_connected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hconn : (permutingGraph G).Connected) :
    (permutingGraph G).diam ≤ 6 :=
  permutingGraph_diam_le_six_of_preconnected hconn.preconnected

/-- The finite soluble group `SharpnessGroup` has connected permuting graph of diameter $6$. -/
theorem permutingGraph_diam_sharpnessGroup :
    (permutingGraph SharpnessGroup).Connected ∧ (permutingGraph SharpnessGroup).diam = 6 := by
  have hconn : (permutingGraph SharpnessGroup).Connected :=
    permutingGraph_connected_iff.mpr normalisingGraph_diam_sharpnessGroup.1
  have hle : (permutingGraph SharpnessGroup).diam ≤ 6 :=
    permutingGraph_diam_le_six_of_connected hconn
  have hne : (permutingGraph SharpnessGroup).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hed_ge : (6 : ℕ∞) ≤ (permutingGraph SharpnessGroup).ediam :=
    six_le_edist_permutingGraph_sharpnessGroup.trans SimpleGraph.edist_le_ediam
  have hge : 6 ≤ (permutingGraph SharpnessGroup).diam := by
    rw [← ENat.natCast_le_natCast]
    calc (6 : ℕ∞) ≤ (permutingGraph SharpnessGroup).ediam := hed_ge
      _ = ((permutingGraph SharpnessGroup).diam : ℕ∞) := (ENat.natCast_toNat hne).symm
  exact ⟨hconn, le_antisymm hle hge⟩

/-- There exists a finite soluble group whose permuting graph is connected and has diameter $6$. -/
theorem exists_finite_soluble_permutingGraph_diam_eq_six :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
      (permutingGraph G).Connected ∧ (permutingGraph G).diam = 6 :=
  ⟨SharpnessGroup, inferInstance, inferInstance, inferInstance,
    permutingGraph_diam_sharpnessGroup⟩

/-- For a finite soluble group $G$, $\Psi(G)$ is preconnected iff $\Gamma(G)$ is preconnected,
and in that case $\mathrm{diam}(\Psi(G)) \le 6$. -/
theorem corollary_permuting_graphs {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    ((permutingGraph G).Preconnected ↔ (normalisingGraph G).Preconnected) ∧
      ((permutingGraph G).Preconnected → (permutingGraph G).diam ≤ 6) :=
  ⟨permutingGraph_preconnected_iff, permutingGraph_diam_le_six_of_preconnected⟩

/-- Connectedness variant of `corollary_permuting_graphs` for non-trivial finite soluble
groups. -/
theorem corollary_permuting_graphs_connected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ((permutingGraph G).Connected ↔ (normalisingGraph G).Connected) ∧
      ((permutingGraph G).Connected → (permutingGraph G).diam ≤ 6) :=
  ⟨permutingGraph_connected_iff, permutingGraph_diam_le_six_of_connected⟩

end Papers.arxiv_2411_19837
