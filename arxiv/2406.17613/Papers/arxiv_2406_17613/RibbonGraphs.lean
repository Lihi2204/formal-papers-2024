module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Counting of surfaces and computational complexity in column sums of symmetric group
   character tables", arXiv:2406.17613 (v1), https://arxiv.org/abs/2406.17613v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.Symmetry
public import Papers.arxiv_2406_17613.ColumnSum
public import TauCeti.Combinatorics.RibbonGraph.Classification

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.PermutationTriple.Decidable
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Ribbon Graph Expansion of Column Sums and Surface Genus Restrictions

Formalizes Section 4 (`\label{sect:refined}`, subsections 4.1–4.3) of `arXiv:2406.17613v1` under
standard Lean axioms on `TauCeti.PermutationTriple`, `TauCeti.PermutationTriple.IsoClass`,
`TauCeti.BipartiteRibbonGraph`, `TauCeti.zPart`, `TauCeti.partMultiplicity`, and
`Equiv.Perm.reflectionLength`:

1. `equivOppositeConvention` bridge, connected and $k$-component Euler characteristic
   (`multiComponentGenus`), and the $n = 3$ torus ribbon graph `torusThreeTriple` ($g = 1$).
2. Burnside's count $Z_n = \sum_{p \vdash n} z_p$, `ribbonOrbit`, `ribbonAutOrder`,
   `ribOfStructure`, weighted count $Z'_n = (n!)^2$, coset index
   $z_\mu / \lvert\mathrm{Aut}(r)\rvert$, expansions of `columnSumNat` and `columnSum`, and genus
   stratification `ribOfStructureGenus`.
3. `partitionBranching`, connected Riemann–Hurwitz, multiplicity bound
   $2h \le 1 - k_1 + \sum_{l \ge 3} (l - 2) k_l$, planarity for $[2^*, 1^*]$, and
   $2h = k_3 - k_1 + 1$ for $[3^{k_3}, 2^{k_2}, 1^{k_1}]$ factorizations of $[n]$.

## Main declarations

- `multiComponentGenus`, `torusThreeTriple`, `card_isoClass_eq_sum_zPart`, `ribbonOrbit`,
  `ribbonAutOrder`, `ribOfStructure`, `columnSumNat_eq_sum_ribOfStructure`,
  `columnSum_eq_sum_ribOfStructure`, `columnSum_eq_sum_genus_ribOfStructure`,
  `partitionBranching`, `isPlanar_ribbonGraph_of_isTwoOnePartition`,
  `two_mul_genus_eq_of_le_three_indiscrete`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`):
  - §4.1 (`\eqref{adj}`, l. 882, Figs. 1–2): `oppositeConvention_third_eq_inv_mul`,
    `oppositeConvention_mem_conjClass_iff`, `two_sub_two_mul_genus_eq_orbitCount`,
    `two_sub_two_mul_graph_genus_eq_cells`, `multiComponentGenus`,
    `two_mul_components_sub_two_mul_multiComponentGenus`, `torusThreeTriple`,
    `genus_torusThreeTriple`.
  - §4.2 (`\eqref{CountZn}`, `\eqref{adj2}`, Def. 1, `\eqref{Ribmunulam}`, `\eqref{Zprimn}`,
    `\eqref{cZnlam}`, `\eqref{cZnlam21}`, Thm. 4 `\label{theo:RGexpans}`):
    `card_isoClass_eq_sum_zPart`, `natCard_isoSetoidQuotient_eq_sum_zPart`, `ribbonOrbit`,
    `ribbonAutOrder`, `card_ribbonOrbit_mul_ribbonAutOrder`, `hasRibbonStructure`,
    `ribOfStructure`, `pairwiseDisjoint_ribOfStructure`, `biUnion_ribOfStructure_eq_univ`,
    `card_permutationTriple`, `sum_groupAlgebraDelta_triple_perm`, `sum_card_ribbonOrbit`,
    `factorial_mul_sum_inv_ribbonAutOrder`, `ribbonAutOrder_dvd_zPart`,
    `zPart_div_ribbonAutOrder_eq_relIndex`, `classStructureConstant_eq_sum_ribOfStructure`,
    `columnSumNat_eq_sum_ribOfStructure`, `columnSum_eq_sum_ribOfStructure`,
    `columnSum_eq_sum_graphRibOfStructure`, `ribGenus`, `ribOfStructureGenus`,
    `columnSum_eq_sum_genus_ribOfStructure`, `columnSum_eq_sum_genus_le_succ`.
  - §4.3 (`\label{genrest}`, ll. 1126–1171): `partitionBranching`,
    `reflectionLength_eq_partitionBranching`, `partitionBranching_eq_sum_partMultiplicity`,
    `two_mul_genus_sub_two_of_ribOfStructure`, `two_mul_genus_le_one_sub_partMultiplicity_one_add`,
    `two_mul_genus_le_one_sub_partMultiplicity_one`,
    `partMultiplicity_one_le_one_of_isTwoOnePartition`, `genus_eq_zero_of_isTwoOnePartition`,
    `isPlanar_ribbonGraph_of_isTwoOnePartition`, `partitionBranching_of_le_three`,
    `two_mul_genus_sub_two_of_le_three_indiscrete`,
    `partMultiplicity_one_sub_one_le_partMultiplicity_three`,
    `two_mul_genus_eq_of_le_three_indiscrete`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Equiv TauCeti
open PermutationTriple (IsoClass)
open scoped BigOperators MonoidAlgebra Nat

universe u

/-! ### 1. Permutation-Triple Convention Bridge, Euler Characteristic, and Torus Example -/

/-- Under `equivOppositeConvention`, $\tau_3 = (\tau_1 \tau_2)^{-1}$. -/
theorem oppositeConvention_third_eq_inv_mul {n : ℕ} (t : PermutationTriple n) :
    (PermutationTriple.equivOppositeConvention n t).1.2.2 =
      ((PermutationTriple.equivOppositeConvention n t).1.1 *
        (PermutationTriple.equivOppositeConvention n t).1.2.1)⁻¹ := by
  rw [PermutationTriple.equivOppositeConvention_apply_coe]
  simp only [mul_inv_rev, inv_inv, t.σ1_mul_σ0_eq_σinf_inv]
/-- `equivOppositeConvention` preserves membership in $(\mathcal{C}_\mu,\mathcal{C}_\nu,
\mathcal{C}_\lambda)$. -/
theorem oppositeConvention_mem_conjClass_iff {n : ℕ} (t : PermutationTriple n)
    (μ ν lam : n.Partition) :
    ((PermutationTriple.equivOppositeConvention n t).1.1 ∈ (conjClassOfPartition μ).carrier ∧
      (PermutationTriple.equivOppositeConvention n t).1.2.1 ∈ (conjClassOfPartition ν).carrier ∧
      (PermutationTriple.equivOppositeConvention n t).1.2.2 ∈ (conjClassOfPartition lam).carrier) ↔
      (t.σ0 ∈ (conjClassOfPartition μ).carrier ∧ t.σ1 ∈ (conjClassOfPartition ν).carrier ∧
        t.σinf ∈ (conjClassOfPartition lam).carrier) := by
  rw [PermutationTriple.equivOppositeConvention_apply_coe]
  simp only [inv_mem_carrier_conjClassOfPartition_iff]

/-- Connected Euler characteristic $2 - 2g = C_{\sigma_0}+C_{\sigma_1}+C_{\sigma_\infty}-n$. -/
theorem two_sub_two_mul_genus_eq_orbitCount {n : ℕ} {t : PermutationTriple n}
    (ht : t.IsConnected) : 2 - 2 * (t.genus : ℤ) =
      (orbitCount t.σ0 : ℤ) + orbitCount t.σ1 + orbitCount t.σinf - n :=
  ht.two_sub_two_mul_genus.trans t.eulerChar_def
/-- Connected Euler characteristic $2 - 2g = \lvert B\rvert + \lvert W\rvert + F - \lvert E\rvert$
on a bipartite ribbon graph. -/
theorem two_sub_two_mul_graph_genus_eq_cells {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) :
    2 - 2 * (Γ.genus : ℤ) =
      (Fintype.card Γ.B : ℤ) + Fintype.card Γ.W + Γ.faceCount - Fintype.card Γ.E :=
  (BipartiteRibbonGraph.IsConnected.two_sub_two_mul_genus Γ hΓ).trans Γ.eulerChar_def
/-- For any degree-$n$ permutation triple $t$ with $k$ monodromy orbits, $2k - \chi(t)$ is even. -/
theorem even_two_mul_components_sub_eulerChar {n : ℕ} (t : PermutationTriple n) :
    Even (2 * (Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) : ℤ) -
      t.eulerChar) :=
  let ⟨m, _⟩ := t.even_eulerChar
  ⟨Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) - m, by omega⟩
/-- For any degree-$n$ permutation triple $t$ with $k$ monodromy orbits, $0 \le 2k - \chi(t)$. -/
theorem two_mul_components_sub_eulerChar_nonneg {n : ℕ} (t : PermutationTriple n) :
    0 ≤ 2 * (Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) : ℤ) -
      t.eulerChar := by have := t.eulerChar_le_two_mul_card_monodromyOrbits; omega

/-- Total surface genus $g = (2k - \chi(t)) / 2 \in \mathbb{N}$ of a degree-$n$ triple $t$. -/
noncomputable def multiComponentGenus {n : ℕ} (t : PermutationTriple n) : ℕ :=
  ((2 * (Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) : ℤ) -
    t.eulerChar) / 2).toNat
@[simp] theorem multiComponentGenus_eq_genus_of_isConnected {n : ℕ} {t : PermutationTriple n}
    (ht : t.IsConnected) : multiComponentGenus t = t.genus := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero ht.ne_zero)
  have _ := ht.isPretransitive
  have horb : Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) = 1 :=
    TauCeti.MulAction.card_orbitRelQuotient_eq_one
  rw [multiComponentGenus, horb, Nat.cast_one, mul_one, t.genus_def]
/-- General $k$-component Euler characteristic $2k - 2g = C_{\sigma_0} + C_{\sigma_1} +
C_{\sigma_\infty} - n$. -/
theorem two_mul_components_sub_two_mul_multiComponentGenus {n : ℕ} (t : PermutationTriple n) :
    2 * (Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) : ℤ) -
        2 * (multiComponentGenus t : ℤ) =
      (orbitCount t.σ0 : ℤ) + orbitCount t.σ1 + orbitCount t.σinf - n := by
  obtain ⟨m, hm⟩ := even_two_mul_components_sub_eulerChar t
  have hcast : (multiComponentGenus t : ℤ) = m := by
    rw [multiComponentGenus, Int.toNat_of_nonneg
      (Int.ediv_nonneg (two_mul_components_sub_eulerChar_nonneg t) (by decide))]; omega
  rw [hcast, ← t.eulerChar_def]; omega

private lemma card_monodromyOrbits_le_smul {n : ℕ} (τ : Perm (Fin n)) (t : PermutationTriple n) :
    Nat.card (MulAction.orbitRel.Quotient (τ • t).monodromyGroup (Fin n)) ≤
      Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) := by
  let fwd : MulAction.orbitRel.Quotient t.monodromyGroup (Fin n) →
      MulAction.orbitRel.Quotient (τ • t).monodromyGroup (Fin n) :=
    TauCeti.MulAction.orbitRelQuotientLift
      (fun x ↦ Quotient.mk (MulAction.orbitRel (τ • t).monodromyGroup (Fin n)) (τ x)) fun g x ↦
      Quotient.sound ⟨⟨τ * g.1 * τ⁻¹, by
        rw [t.monodromyGroup_smul]
        exact ⟨g.1, g.2, MulAut.conj_apply τ g.1⟩⟩, by
        change (τ * g.1 * τ⁻¹) (τ x) = τ (g.1 x)
        simp⟩
  refine Nat.card_le_card_of_surjective fwd fun q ↦ ?_
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  refine ⟨Quotient.mk (MulAction.orbitRel t.monodromyGroup (Fin n)) (τ⁻¹ y), ?_⟩
  change TauCeti.MulAction.orbitRelQuotientLift _ _ _ = _
  rw [TauCeti.MulAction.orbitRelQuotientLift_mk]; simp

/-- Surface genus `multiComponentGenus` is invariant under `PermutationTriple.Equivalent`. -/
theorem multiComponentGenus_eq_of_equivalent {n : ℕ} {t t' : PermutationTriple n}
    (h : PermutationTriple.Equivalent t t') : multiComponentGenus t = multiComponentGenus t' := by
  obtain ⟨τ, rfl⟩ := PermutationTriple.equivalent_iff_exists_smul_eq.mp h
  have hrev := card_monodromyOrbits_le_smul τ⁻¹ (τ • t)
  rw [inv_smul_smul] at hrev
  have hcard : Nat.card (MulAction.orbitRel.Quotient (τ • t).monodromyGroup (Fin n)) =
      Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) :=
    le_antisymm (card_monodromyOrbits_le_smul τ t) hrev
  simp only [multiComponentGenus, hcard, PermutationTriple.eulerChar_smul]

private lemma card_monodromyOrbits_le_orbitCount {n : ℕ} {t : PermutationTriple n}
    {σ : Perm (Fin n)} (hσ : σ ∈ t.monodromyGroup) :
    Nat.card (MulAction.orbitRel.Quotient t.monodromyGroup (Fin n)) ≤ orbitCount σ := by
  rw [orbitCount_def]
  let ψ : Quotient (Perm.SameCycle.setoid σ) →
      MulAction.orbitRel.Quotient t.monodromyGroup (Fin n) :=
    Quotient.lift (Quotient.mk (MulAction.orbitRel t.monodromyGroup (Fin n))) fun x y hxy ↦ by
      rcases hxy with ⟨i, hi⟩
      exact Quotient.sound ⟨⟨(σ ^ i)⁻¹, inv_mem (zpow_mem hσ i)⟩, by
        change (σ ^ i)⁻¹ y = x
        simp [← hi]⟩
  exact Nat.card_le_card_of_surjective ψ fun q ↦
    let ⟨x, hx⟩ := Quotient.exists_rep q
    ⟨Quotient.mk _ x, hx⟩

/-- Explicit upper bound `multiComponentGenus t ≤ n` for any degree-$n$ permutation triple. -/
theorem multiComponentGenus_le {n : ℕ} (t : PermutationTriple n) : multiComponentGenus t ≤ n := by
  have h0 := card_monodromyOrbits_le_orbitCount t.σ0_mem_monodromyGroup
  have h1 := card_monodromyOrbits_le_orbitCount t.σ1_mem_monodromyGroup
  have heq := two_mul_components_sub_two_mul_multiComponentGenus t
  omega

/-- The $n$-component sphere triple `(1 : PermutationTriple n)` has `multiComponentGenus` $0$. -/
@[simp] theorem multiComponentGenus_one {n : ℕ} :
    multiComponentGenus (1 : PermutationTriple n) = 0 := by
  rw [multiComponentGenus, PermutationTriple.monodromyGroup_one,
    Nat.card_congr TauCeti.MulAction.orbitRelQuotientBotEquiv, Nat.card_fin,
    PermutationTriple.eulerChar_one]; simp

/-- The degree-$3$ torus permutation triple $(\sigma_0 = (0\,1\,2), \sigma_1 = (0\,1\,2))$. -/
def torusThreeTriple : PermutationTriple 3 := PermutationTriple.ofTwo (finRotate 3) (finRotate 3)
@[simp, grind =] theorem torusThreeTriple_σ0 : torusThreeTriple.σ0 = finRotate 3 := rfl
@[simp, grind =] theorem torusThreeTriple_σ1 : torusThreeTriple.σ1 = finRotate 3 := rfl
@[simp, grind =] theorem torusThreeTriple_σinf : torusThreeTriple.σinf = finRotate 3 := by
  change ((finRotate 3 * finRotate 3)⁻¹ : Perm (Fin 3)) = finRotate 3; decide
/-- The $3$-edge torus permutation triple is connected. -/
theorem isConnected_torusThreeTriple : torusThreeTriple.IsConnected := by decide
/-- The $3$-edge torus ribbon graph has $1$ black vertex. -/
theorem card_B_torusThreeTriple :
    Fintype.card torusThreeTriple.ribbonGraph.B = 1 := by
  rw [PermutationTriple.card_B_ribbonGraph, torusThreeTriple_σ0, orbitCount_finRotate]; decide
/-- The $3$-edge torus ribbon graph has $1$ white vertex. -/
theorem card_W_torusThreeTriple :
    Fintype.card torusThreeTriple.ribbonGraph.W = 1 := by
  rw [PermutationTriple.card_W_ribbonGraph, torusThreeTriple_σ1, orbitCount_finRotate]; decide
/-- The $3$-edge torus ribbon graph has $1$ face. -/
theorem faceCount_torusThreeTriple :
    torusThreeTriple.ribbonGraph.faceCount = 1 := by
  rw [PermutationTriple.faceCount_ribbonGraph, torusThreeTriple_σinf, orbitCount_finRotate]; decide
/-- The $3$-edge torus ribbon graph has Euler characteristic $0$. -/
theorem eulerChar_torusThreeTriple :
    torusThreeTriple.ribbonGraph.eulerChar = 0 := by
  rw [BipartiteRibbonGraph.eulerChar_def, card_B_torusThreeTriple, card_W_torusThreeTriple,
    faceCount_torusThreeTriple, PermutationTriple.card_E_ribbonGraph]; norm_num
/-- The $3$-edge torus ribbon graph has genus $1$. -/
theorem genus_torusThreeTriple : torusThreeTriple.ribbonGraph.genus = 1 := by
  rw [BipartiteRibbonGraph.genus_def, eulerChar_torusThreeTriple]; decide

/-! ### 2. Counting Surfaces, Orbits, Automorphisms, and the Coset-Weighted Expansion -/

/-- Decidable equality on `TauCeti.PermutationTriple.IsoClass n` via `Equivalent`. -/
scoped instance instDecidableEqIsoClass (n : ℕ) : DecidableEq (IsoClass n) :=
  fun c c' ↦ Quotient.recOnSubsingleton₂ c c' fun t t' ↦ decidable_of_iff (t.Equivalent t') <| by
    rw [IsoClass.quotient_mk, IsoClass.quotient_mk, IsoClass.mk_eq_mk_iff]
/-- Finite enumeration of `TauCeti.PermutationTriple.IsoClass n`. -/
noncomputable scoped instance instFintypeIsoClass (n : ℕ) : Fintype (IsoClass n) :=
  Fintype.ofSurjective IsoClass.mk IsoClass.mk_surjective
private lemma card_fixedBy_permutationTriple {n : ℕ} (γ : Perm (Fin n)) :
    Fintype.card (MulAction.fixedBy (PermutationTriple n) γ) =
      zPart γ.partition * zPart γ.partition := by
  have hm : ∀ σ : Perm (Fin n), γ * σ * γ⁻¹ = σ ↔ σ ∈ Subgroup.centralizer {γ} := fun σ ↦ by
    rw [Subgroup.mem_centralizer_iff, Set.forall_mem_singleton, mul_inv_eq_iff_eq_mul]
  let e : MulAction.fixedBy (PermutationTriple n) γ ≃
      Subgroup.centralizer {γ} × Subgroup.centralizer {γ} :=
    { toFun := fun t ↦
        (⟨t.1.σ0, (hm _).mp (by simpa [PermutationTriple.smul_σ0] using congrArg (·.σ0) t.2)⟩,
         ⟨t.1.σ1, (hm _).mp (by simpa [PermutationTriple.smul_σ1] using congrArg (·.σ1) t.2)⟩)
      invFun := fun p ↦ ⟨PermutationTriple.ofTwo p.1.1 p.2.1, by
        change γ • PermutationTriple.ofTwo p.1.1 p.2.1 = _
        rw [PermutationTriple.smul_ofTwo, (hm _).mpr p.1.2, (hm _).mpr p.2.2]⟩
      left_inv := fun _ ↦ Subtype.ext (PermutationTriple.ext_of_two rfl rfl)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod, nat_card_centralizer_eq_zPart]

/-- Burnside's unweighted count $Z_n = \lvert \mathrm{Rib}(n) \rvert = \sum_{p \vdash n} z_p$. -/
theorem card_isoClass_eq_sum_zPart (n : ℕ) :
    Fintype.card (IsoClass n) = ∑ p : n.Partition, zPart p := by
  have hburn : (∑ γ : Perm (Fin n), Fintype.card (MulAction.fixedBy (PermutationTriple n) γ)) =
      Fintype.card (IsoClass n) * Fintype.card (Perm (Fin n)) :=
    @MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm (Fin n))
      (PermutationTriple n) _ _ _ _ (instFintypeIsoClass n)
  rw [Fintype.card_perm, Fintype.card_fin] at hburn
  simp_rw [card_fixedBy_permutationTriple] at hburn
  let partOf : Perm (Fin n) → n.Partition :=
    fun γ ↦ (partitionEquivConjClasses n).symm (ConjClasses.mk γ)
  have hfib : (∑ γ : Perm (Fin n), zPart γ.partition * zPart γ.partition) =
      (∑ p : n.Partition, zPart p) * n ! := by
    classical
    rw [← Finset.sum_fiberwise_of_maps_to (g := partOf) (fun _ _ ↦ Finset.mem_univ _),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hterm : ∀ γ ∈ Finset.univ.filter (fun γ : Perm (Fin n) ↦ partOf γ = p),
        zPart γ.partition * zPart γ.partition = zPart p * zPart p := fun γ hγ ↦ by
      have hz : zPart (partOf γ) = zPart γ.partition :=
        zPart_partitionEquivConjClasses_symm_mk n γ
      rw [← hz, (Finset.mem_filter.mp hγ).2]
    have heq : (fun γ : Perm (Fin n) ↦ partOf γ = p) = (· ∈ (conjClassOfPartition p).carrier) := by
      ext γ
      rw [Equiv.symm_apply_eq, ← conjClassOfPartition_def, ← ConjClasses.mem_carrier_iff_mk_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    simp_rw [heq]; rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← classSize_def,
      ← mul_assoc, classSize_mul_zPart, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) (hburn.symm.trans hfib)

/-- Unweighted count $Z_n = \sum_{p \vdash n} z_p$ on `BipartiteRibbonGraph` isomorphism classes. -/
theorem natCard_isoSetoidQuotient_eq_sum_zPart (n : ℕ) :
    Nat.card (Quotient (BipartiteRibbonGraph.isoSetoid.{u} n)) = ∑ p : n.Partition, zPart p := by
  rw [Nat.card_congr (BipartiteRibbonGraph.isoClassEquiv.{u} n), Nat.card_eq_fintype_card,
    card_isoClass_eq_sum_zPart]

/-- The relabeling orbit $\mathrm{Orb}(r) \subseteq \mathrm{PermutationTriple}\,n$. -/
noncomputable def ribbonOrbit {n : ℕ} (r : IsoClass n) : Finset (PermutationTriple n) :=
  Finset.univ.filter (IsoClass.mk · = r)
@[simp, grind =] theorem mem_ribbonOrbit {n : ℕ} {t : PermutationTriple n} {r : IsoClass n} :
    t ∈ ribbonOrbit r ↔ IsoClass.mk t = r := by simp [ribbonOrbit]
private lemma card_ribbonOrbit_pos {n : ℕ} (r : IsoClass n) : 0 < (ribbonOrbit r).card := by
  obtain ⟨t, rfl⟩ := IsoClass.mk_surjective r
  exact Finset.card_pos.mpr ⟨t, mem_ribbonOrbit.mpr rfl⟩
private lemma card_ribbonOrbit_mk_mul_card_automorphismGroup {n : ℕ} (t : PermutationTriple n) :
    (ribbonOrbit (IsoClass.mk t)).card * Nat.card t.automorphismGroup = n ! := by
  classical
  have hstab : t.automorphismGroup = MulAction.stabilizer (Perm (Fin n)) t := by
    ext τ; rw [PermutationTriple.mem_automorphismGroup_iff, MulAction.mem_stabilizer_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ PermutationTriple.ext_of_two h0 h1,
      fun h ↦ ⟨by rw [← PermutationTriple.smul_σ0, h], by rw [← PermutationTriple.smul_σ1, h]⟩⟩
  have horb : (ribbonOrbit (IsoClass.mk t)).card =
      Fintype.card (MulAction.orbit (Perm (Fin n)) t) :=
    (Fintype.card_of_subtype (ribbonOrbit (IsoClass.mk t)) fun s ↦ by
      rw [mem_ribbonOrbit, IsoClass.mk_eq_mk_iff, PermutationTriple.equivalent_iff_exists_smul_eq,
        MulAction.mem_orbit_iff]
      exact ⟨fun ⟨τ, h⟩ ↦ ⟨τ⁻¹, by rw [← h, inv_smul_smul]⟩,
        fun ⟨τ, h⟩ ↦ ⟨τ⁻¹, by rw [← h, inv_smul_smul]⟩⟩).symm
  rw [horb, hstab, ← Fintype.card_eq_nat_card,
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group, Fintype.card_perm, Fintype.card_fin]

/-- Automorphism group order $\lvert\mathrm{Aut}(r)\rvert := n! / \lvert\mathrm{Orb}(r)\rvert$. -/
noncomputable def ribbonAutOrder {n : ℕ} (r : IsoClass n) : ℕ := n ! / (ribbonOrbit r).card
@[simp, grind =] theorem ribbonAutOrder_mk {n : ℕ} (t : PermutationTriple n) :
    ribbonAutOrder (IsoClass.mk t) = Nat.card t.automorphismGroup :=
  Nat.div_eq_of_eq_mul_right (card_ribbonOrbit_pos _)
    (card_ribbonOrbit_mk_mul_card_automorphismGroup t).symm
/-- On `IsoClass.mk t`, `ribbonAutOrder` equals `Fintype.card t.ribbonGraph.Aut`. -/
theorem ribbonAutOrder_mk_eq_card_aut {n : ℕ} (t : PermutationTriple n) :
    ribbonAutOrder (IsoClass.mk t) = Fintype.card t.ribbonGraph.Aut := by
  rw [ribbonAutOrder_mk, ← Nat.card_eq_fintype_card,
    Nat.card_congr (t.ribbonGraph.autEquivAutomorphismGroup (Equiv.refl (Fin n))).toEquiv,
    PermutationTriple.toPermutationTriple_ribbonGraph]
/-- Positivity $0 < \lvert \mathrm{Aut}(r) \rvert$ for every ribbon-graph class $r$. -/
theorem ribbonAutOrder_pos {n : ℕ} (r : IsoClass n) : 0 < ribbonAutOrder r := by
  obtain ⟨t, rfl⟩ := IsoClass.mk_surjective r; rw [ribbonAutOrder_mk]; exact Nat.card_pos
/-- Orbit-stabilizer identity $\lvert\mathrm{Orb}(r)\rvert\lvert\mathrm{Aut}(r)\rvert = n!$. -/
theorem card_ribbonOrbit_mul_ribbonAutOrder {n : ℕ} (r : IsoClass n) :
    (ribbonOrbit r).card * ribbonAutOrder r = n ! := by
  obtain ⟨t, rfl⟩ := IsoClass.mk_surjective r
  rw [ribbonAutOrder_mk]; exact card_ribbonOrbit_mk_mul_card_automorphismGroup t
/-- Quotient orbit-size formula $\lvert\mathrm{Orb}(r)\rvert = n! / \lvert\mathrm{Aut}(r)\rvert$. -/
theorem card_ribbonOrbit_eq_div_ribbonAutOrder {n : ℕ} (r : IsoClass n) :
    (ribbonOrbit r).card = n ! / ribbonAutOrder r :=
  Nat.eq_div_of_mul_eq_left (ribbonAutOrder_pos r).ne' (card_ribbonOrbit_mul_ribbonAutOrder r)

/-- A class $r \in \mathrm{Rib}(n)$ has structure $(\mu, \nu, \lambda)$ if it has a representative
in $\mathcal{C}_\mu \times \mathcal{C}_\nu \times \mathcal{C}_\lambda$. -/
def hasRibbonStructure {n : ℕ} (μ ν lam : n.Partition) (r : IsoClass n) : Prop :=
  ∃ t : PermutationTriple n, IsoClass.mk t = r ∧ t.σ0 ∈ (conjClassOfPartition μ).carrier ∧
    t.σ1 ∈ (conjClassOfPartition ν).carrier ∧ t.σinf ∈ (conjClassOfPartition lam).carrier
@[simp, grind =] theorem hasRibbonStructure_mk_iff {n : ℕ} (μ ν lam : n.Partition)
    (t : PermutationTriple n) :
    hasRibbonStructure μ ν lam (IsoClass.mk t) ↔ t.σ0 ∈ (conjClassOfPartition μ).carrier ∧
      t.σ1 ∈ (conjClassOfPartition ν).carrier ∧ t.σinf ∈ (conjClassOfPartition lam).carrier := by
  refine ⟨fun ⟨s, hs, h0, h1, hinf⟩ ↦ ?_, fun h ↦ ⟨t, rfl, h⟩⟩
  obtain ⟨τ, rfl⟩ :=
    PermutationTriple.equivalent_iff_exists_smul_eq.mp (IsoClass.mk_eq_mk_iff.mp hs)
  rw [PermutationTriple.smul_σ0, PermutationTriple.smul_σ1, PermutationTriple.smul_σinf]
  have hc : ∀ (σ : Perm (Fin n)) (p : n.Partition),
      σ ∈ (conjClassOfPartition p).carrier → τ * σ * τ⁻¹ ∈ (conjClassOfPartition p).carrier :=
    fun σ p h ↦ ConjClasses.mem_carrier_iff_mk_eq.mpr
      ((ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨τ, rfl⟩)).symm.trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp h))
  exact ⟨hc s.σ0 μ h0, hc s.σ1 ν h1, hc s.σinf lam hinf⟩
/-- Computable decidability of `hasRibbonStructure` on `IsoClass n`. -/
instance instDecidableHasRibbonStructure {n : ℕ} (μ ν lam : n.Partition) (r : IsoClass n) :
    Decidable (hasRibbonStructure μ ν lam r) :=
  Quotient.recOnSubsingleton r fun t ↦ decidable_of_iff
    (t.σ0.partition.parts = μ.parts ∧ t.σ1.partition.parts = ν.parts ∧
      t.σinf.partition.parts = lam.parts) <| by
    rw [IsoClass.quotient_mk, hasRibbonStructure_mk_iff]
    simp only [mem_carrier_conjClassOfPartition_iff]

/-- Subset $\mathrm{Rib}_{\mu,\nu,\lambda}(n) \subseteq \mathrm{Rib}(n)$ of structure
$(\mu,\nu,\lambda)$. -/
noncomputable def ribOfStructure {n : ℕ} (μ ν lam : n.Partition) : Finset (IsoClass n) :=
  Finset.univ.filter (hasRibbonStructure μ ν lam)
@[simp, grind =] theorem mem_ribOfStructure {n : ℕ} {μ ν lam : n.Partition} {r : IsoClass n} :
    r ∈ ribOfStructure μ ν lam ↔ hasRibbonStructure μ ν lam r := by simp [ribOfStructure]
/-- Distinct partition triples give disjoint subsets $\mathrm{Rib}_{\mu, \nu, \lambda}(n)$. -/
theorem pairwiseDisjoint_ribOfStructure (n : ℕ) :
    (Set.univ : Set (n.Partition × n.Partition × n.Partition)).PairwiseDisjoint
      (fun p ↦ ribOfStructure p.1 p.2.1 p.2.2) := by
  intro p _ q _ hpq; refine Finset.disjoint_left.mpr fun r hrp hrq ↦ ?_
  obtain ⟨t, rfl⟩ := IsoClass.mk_surjective r
  rw [mem_ribOfStructure, hasRibbonStructure_mk_iff] at hrp hrq
  simp only [ConjClasses.mem_carrier_iff_mk_eq] at hrp hrq
  exact hpq (Prod.ext (conjClassOfPartition_inj.mp (hrp.1.symm.trans hrq.1))
    (Prod.ext (conjClassOfPartition_inj.mp (hrp.2.1.symm.trans hrq.2.1))
      (conjClassOfPartition_inj.mp (hrp.2.2.symm.trans hrq.2.2))))
/-- Exhaustive decomposition $\mathrm{Rib}(n) = \bigcup_{\mu,\nu,\lambda}
\mathrm{Rib}_{\mu,\nu,\lambda}(n)$. -/
theorem biUnion_ribOfStructure_eq_univ (n : ℕ) :
    Finset.univ.biUnion
      (fun p : n.Partition × n.Partition × n.Partition ↦ ribOfStructure p.1 p.2.1 p.2.2) =
      Finset.univ := by
  ext r; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_ribOfStructure]
  obtain ⟨t, rfl⟩ := IsoClass.mk_surjective r; let f := (partitionEquivConjClasses n).symm
  refine ⟨(f (ConjClasses.mk t.σ0), f (ConjClasses.mk t.σ1), f (ConjClasses.mk t.σinf)), ?_⟩
  rw [hasRibbonStructure_mk_iff]; simp only [ConjClasses.mem_carrier_iff_mk_eq,
    conjClassOfPartition_def, f, Equiv.apply_symm_apply, and_self]

/-- Total count $\lvert \mathrm{PermutationTriple}\,n \rvert = (n!)^2$. -/
theorem card_permutationTriple (n : ℕ) : Fintype.card (PermutationTriple n) = (n !) ^ 2 := by
  rw [Fintype.card_congr (PermutationTriple.equivPair n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, sq]
/-- Kronecker-delta count $Z'_n = \sum_{(\tau_1,\tau_2,\tau_3) \in S_n^3}
\delta(\tau_1 \tau_2 \tau_3) = (n!)^2$. -/
theorem sum_groupAlgebraDelta_triple_perm (n : ℕ) :
    (∑ p : Perm (Fin n) × Perm (Fin n) × Perm (Fin n),
        groupAlgebraDelta (MonoidAlgebra.of ℕ (Perm (Fin n)) (p.1 * p.2.1 * p.2.2))) =
      (n !) ^ 2 := by
  simp_rw [groupAlgebraDelta_of]; rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype,
    ← Fintype.card_congr (PermutationTriple.equivOppositeConvention n), card_permutationTriple]
/-- Summing orbit sizes over all unlabelled ribbon graphs recovers $Z'_n = (n!)^2$. -/
theorem sum_card_ribbonOrbit (n : ℕ) : ∑ r : IsoClass n, (ribbonOrbit r).card = (n !) ^ 2 := by
  have hunion : Finset.univ.biUnion (@ribbonOrbit n) = Finset.univ := by ext t; simp
  rw [← Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun t h₁ h₂ ↦
    hne ((mem_ribbonOrbit.mp h₁).symm.trans (mem_ribbonOrbit.mp h₂)),
    hunion, Finset.card_univ, card_permutationTriple]
/-- Orbit-stabilizer sum $\sum_{r \in \mathrm{Rib}(n)} n!/\lvert\mathrm{Aut}(r)\rvert = (n!)^2$. -/
theorem sum_factorial_div_ribbonAutOrder (n : ℕ) :
    ∑ r : IsoClass n, n ! / ribbonAutOrder r = (n !) ^ 2 := by
  simp_rw [← card_ribbonOrbit_eq_div_ribbonAutOrder]; exact sum_card_ribbonOrbit n
/-- Weighted sum $n! \sum_{r \in \mathrm{Rib}(n)} \lvert\mathrm{Aut}(r)\rvert^{-1} = (n!)^2$. -/
theorem factorial_mul_sum_inv_ribbonAutOrder (n : ℕ) :
    (n ! : ℚ) * ∑ r : IsoClass n, (1 / (ribbonAutOrder r : ℚ)) = ((n ! : ℚ)) ^ 2 := by
  rw [Finset.mul_sum]
  have hterm : ∀ r : IsoClass n,
      (n ! : ℚ) * (1 / (ribbonAutOrder r : ℚ)) = ((ribbonOrbit r).card : ℚ) := fun r ↦ by
    rw [mul_one_div, div_eq_iff (Nat.cast_ne_zero.mpr (ribbonAutOrder_pos r).ne')]
    exact_mod_cast (card_ribbonOrbit_mul_ribbonAutOrder r).symm
  simp_rw [hterm, ← Nat.cast_sum, sum_card_ribbonOrbit, Nat.cast_pow]

private lemma sum_card_ribbonOrbit_ribOfStructure {n : ℕ} (μ ν lam : n.Partition) :
    ∑ r ∈ ribOfStructure μ ν lam, (ribbonOrbit r).card = tripleStructureConstant μ ν lam := by
  rw [← Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun t h₁ h₂ ↦
    hne ((mem_ribbonOrbit.mp h₁).symm.trans (mem_ribbonOrbit.mp h₂)),
    tripleStructureConstant_eq_card_productOneTriples]
  refine Finset.card_bij (fun t _ ↦ (t.σ0, t.σ1, t.σinf)) ?_
    (fun _ _ _ _ h ↦
      PermutationTriple.ext_of_two (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)) ?_
  · intro t ht; obtain ⟨r, hr, htr⟩ := Finset.mem_biUnion.mp ht
    rw [mem_ribbonOrbit] at htr; subst htr; rw [mem_ribOfStructure, hasRibbonStructure_mk_iff] at hr
    simp only [ConjClasses.mem_carrier_iff_mk_eq] at hr
    exact mem_productOneTriples.mpr ⟨hr.1, hr.2.1, hr.2.2, t.product_eq_one⟩
  · intro p hp; obtain ⟨h0, h1, hinf, hprod⟩ := mem_productOneTriples.mp hp
    let t : PermutationTriple n := ⟨p.1, p.2.1, p.2.2, hprod⟩
    refine ⟨t, Finset.mem_biUnion.mpr ⟨IsoClass.mk t, ?_, mem_ribbonOrbit.mpr rfl⟩, rfl⟩
    rw [mem_ribOfStructure, hasRibbonStructure_mk_iff]
    simpa only [ConjClasses.mem_carrier_iff_mk_eq, t] using ⟨h0, h1, hinf⟩

/-- Subgroup inclusion $\mathrm{Aut}(t) \le C_{S_n}(\sigma_0)$. -/
theorem automorphismGroup_le_centralizer_σ0 {n : ℕ} (t : PermutationTriple n) :
    t.automorphismGroup ≤ Subgroup.centralizer {t.σ0} :=
  t.automorphismGroup_eq_centralizer ▸
    Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (Set.mem_insert t.σ0 {t.σ1}))
private lemma relIndex_mul_ribbonAutOrder_mk {n : ℕ} {μ ν lam : n.Partition}
    {t : PermutationTriple n} (ht : IsoClass.mk t ∈ ribOfStructure μ ν lam) :
    t.automorphismGroup.relIndex (Subgroup.centralizer {t.σ0}) *
      ribbonAutOrder (IsoClass.mk t) = zPart μ := by
  have h0 := ((hasRibbonStructure_mk_iff μ ν lam t).mp (mem_ribOfStructure.mp ht)).1
  have hz := (nat_card_centralizer_eq_zPart t.σ0).trans
    (zPart_congr (mem_carrier_conjClassOfPartition_iff.mp h0))
  have hmul := Subgroup.relIndex_mul_card (H := t.automorphismGroup)
    (K := Subgroup.centralizer {t.σ0})
  rwa [inf_eq_left.mpr (automorphismGroup_le_centralizer_σ0 t), hz, ← ribbonAutOrder_mk] at hmul
/-- Divisibility $\lvert\mathrm{Aut}(r)\rvert \mid z_\mu$ on $\mathrm{Rib}_{\mu,\nu,\lambda}(n)$. -/
theorem ribbonAutOrder_dvd_zPart {n : ℕ} {μ ν lam : n.Partition} {r : IsoClass n}
    (hr : r ∈ ribOfStructure μ ν lam) : ribbonAutOrder r ∣ zPart μ := by
  obtain ⟨t, rfl⟩ := IsoClass.mk_surjective r
  exact ⟨_, (relIndex_mul_ribbonAutOrder_mk hr).symm.trans (mul_comm _ _)⟩
/-- Coset index $z_\mu / \lvert\mathrm{Aut}(r)\rvert = [C_{S_n}(\sigma_0) : \mathrm{Aut}(t)]$. -/
theorem zPart_div_ribbonAutOrder_eq_relIndex {n : ℕ} {μ ν lam : n.Partition}
    {t : PermutationTriple n} (ht : IsoClass.mk t ∈ ribOfStructure μ ν lam) :
    zPart μ / ribbonAutOrder (IsoClass.mk t) =
      t.automorphismGroup.relIndex (Subgroup.centralizer {t.σ0}) :=
  Nat.div_eq_of_eq_mul_left (ribbonAutOrder_pos _) (relIndex_mul_ribbonAutOrder_mk ht).symm

/-- Inverse-automorphism ribbon-graph expansion of `columnSum`. -/
theorem columnSum_eq_sum_inv_classSize_mul_factorial_div_aut {n : ℕ} (lam : n.Partition) :
    columnSum lam = ∑ μ : n.Partition, (1 / (classSize μ : ℚ)) *
      ∑ r ∈ ribOfStructure μ μ lam, (n ! : ℚ) / (ribbonAutOrder r : ℚ) := by
  rw [columnSum_eq_sum_classStructureConstant]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hterm : ∀ r ∈ ribOfStructure μ μ lam,
      (n ! : ℚ) / (ribbonAutOrder r : ℚ) = ((ribbonOrbit r).card : ℚ) := fun r _ ↦ by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (ribbonAutOrder_pos r).ne')]
    exact_mod_cast (card_ribbonOrbit_mul_ribbonAutOrder r).symm
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_card_ribbonOrbit_ribOfStructure,
    tripleStructureConstant_def, ← classStructureConstant_mul_classSize]
  have : (classSize μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos μ).ne'; push_cast; field_simp
/-- Diagonal constant $C_{\mu\lambda}^{\;\;\;\mu}$ as sum of $z_\mu/\lvert\mathrm{Aut}(r)\rvert$. -/
theorem classStructureConstant_eq_sum_ribOfStructure {n : ℕ} (μ lam : n.Partition) :
    classStructureConstant μ lam μ = ∑ r ∈ ribOfStructure μ μ lam, zPart μ / ribbonAutOrder r := by
  have hterm : ∀ r ∈ ribOfStructure μ μ lam,
      classSize μ * (zPart μ / ribbonAutOrder r) = (ribbonOrbit r).card := fun r hr ↦ by
    apply Nat.eq_of_mul_eq_mul_right (ribbonAutOrder_pos r)
    rw [mul_assoc, Nat.div_mul_cancel (ribbonAutOrder_dvd_zPart hr), classSize_mul_zPart,
      card_ribbonOrbit_mul_ribbonAutOrder]
  apply Nat.eq_of_mul_eq_mul_left (classSize_pos μ)
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, sum_card_ribbonOrbit_ribOfStructure,
    tripleStructureConstant_def, ← classStructureConstant_mul_classSize, mul_comm]
/-- Natural-number coset-weighted ribbon-graph expansion of `columnSumNat`. -/
theorem columnSumNat_eq_sum_ribOfStructure {n : ℕ} (lam : n.Partition) :
    columnSumNat lam =
      ∑ μ : n.Partition, ∑ r ∈ ribOfStructure μ μ lam, zPart μ / ribbonAutOrder r :=
  columnSumNat_def lam ▸
    Finset.sum_congr rfl fun μ _ ↦ classStructureConstant_eq_sum_ribOfStructure μ lam
/-- Rational coset-weighted ribbon-graph expansion of `columnSum`. -/
theorem columnSum_eq_sum_ribOfStructure {n : ℕ} (lam : n.Partition) :
    columnSum lam =
      ∑ μ : n.Partition, ∑ r ∈ ribOfStructure μ μ lam, (zPart μ : ℚ) / (ribbonAutOrder r : ℚ) := by
  rw [← cast_columnSumNat, columnSumNat_eq_sum_ribOfStructure]; push_cast
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun r hr ↦
    Nat.cast_div (ribbonAutOrder_dvd_zPart hr) (Nat.cast_ne_zero.mpr (ribbonAutOrder_pos r).ne')

/-- Subset of `Quotient (BipartiteRibbonGraph.isoSetoid n)` of structure $(\mu, \nu, \lambda)$. -/
noncomputable def graphRibOfStructure {n : ℕ} (μ ν lam : n.Partition) :
    Finset (Quotient (BipartiteRibbonGraph.isoSetoid.{u} n)) :=
  (ribOfStructure μ ν lam).map (BipartiteRibbonGraph.isoClassEquiv.{u} n).symm.toEmbedding
/-- Automorphism group order on `Quotient (BipartiteRibbonGraph.isoSetoid n)`. -/
noncomputable def graphAutOrder {n : ℕ} (q : Quotient (BipartiteRibbonGraph.isoSetoid.{u} n)) : ℕ :=
  ribbonAutOrder (BipartiteRibbonGraph.isoClassEquiv.{u} n q)
@[simp, grind =] theorem graphAutOrder_mk {n : ℕ}
    (Γ : {Γ : BipartiteRibbonGraph.{u} // Fintype.card Γ.E = n}) :
    graphAutOrder ⟦Γ⟧ = Fintype.card Γ.1.Aut := by
  rw [graphAutOrder, BipartiteRibbonGraph.isoClassEquiv_mk_equivFinOfCardEq, ribbonAutOrder_mk,
    ← Nat.card_eq_fintype_card,
    Nat.card_congr (Γ.1.autEquivAutomorphismGroup (Fintype.equivFinOfCardEq Γ.2)).toEquiv]
/-- Natural-number expansion of `columnSumNat` over `BipartiteRibbonGraph` classes. -/
theorem columnSumNat_eq_sum_graphRibOfStructure {n : ℕ} (lam : n.Partition) :
    columnSumNat lam = ∑ μ : n.Partition,
      ∑ q ∈ graphRibOfStructure.{u} μ μ lam, zPart μ / graphAutOrder q := by
  rw [columnSumNat_eq_sum_ribOfStructure]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [graphRibOfStructure, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [graphAutOrder]
/-- Rational expansion of `columnSum` over `BipartiteRibbonGraph` classes. -/
theorem columnSum_eq_sum_graphRibOfStructure {n : ℕ} (lam : n.Partition) :
    columnSum lam = ∑ μ : n.Partition,
      ∑ q ∈ graphRibOfStructure.{u} μ μ lam, (zPart μ : ℚ) / (graphAutOrder q : ℚ) := by
  rw [columnSum_eq_sum_ribOfStructure]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [graphRibOfStructure, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [graphAutOrder]

/-- Multi-component surface genus descended to `TauCeti.PermutationTriple.IsoClass n`. -/
noncomputable def ribGenus {n : ℕ} (r : IsoClass n) : ℕ :=
  IsoClass.lift multiComponentGenus (fun _ _ h ↦ multiComponentGenus_eq_of_equivalent h) r
@[simp, grind =] theorem ribGenus_mk {n : ℕ} (t : PermutationTriple n) :
    ribGenus (IsoClass.mk t) = multiComponentGenus t := IsoClass.lift_mk _ _ t
/-- On connected permutation triples, `ribGenus` agrees with `TauCeti.PermutationTriple.genus`. -/
theorem ribGenus_mk_of_isConnected {n : ℕ} {t : PermutationTriple n} (ht : t.IsConnected) :
    ribGenus (IsoClass.mk t) = t.genus :=
  (ribGenus_mk t).trans (multiComponentGenus_eq_genus_of_isConnected ht)
/-- The $n$-component sphere triple `(1 : PermutationTriple n)` has surface genus $0$. -/
theorem ribGenus_one {n : ℕ} : ribGenus (IsoClass.mk (1 : PermutationTriple n)) = 0 := by
  simp
/-- Explicit uniform upper bound `ribGenus r ≤ n + 1` on `IsoClass n`. -/
theorem ribGenus_le {n : ℕ} (r : IsoClass n) : ribGenus r ≤ n + 1 := by
  obtain ⟨t, rfl⟩ := IsoClass.mk_surjective r
  exact (ribGenus_mk t).trans_le ((multiComponentGenus_le t).trans (Nat.le_succ n))
/-- Genus-$g$ stratum $\mathrm{Rib}^g_{\mu, \nu, \lambda}(n)$ of ribbon-graph classes. -/
noncomputable def ribOfStructureGenus {n : ℕ} (g : ℕ) (μ ν lam : n.Partition) :
    Finset (IsoClass n) := (ribOfStructure μ ν lam).filter (ribGenus · = g)
/-- Genus-stratified column-sum expansion up to any upper bound $g_{\max}$. -/
theorem columnSum_eq_sum_genus_ribOfStructure {n : ℕ} (lam : n.Partition) {gMax : ℕ}
    (hg : ∀ μ : n.Partition, ∀ r ∈ ribOfStructure μ μ lam, ribGenus r ≤ gMax) :
    columnSum lam = ∑ g ∈ Finset.Iic gMax, ∑ μ : n.Partition,
      ∑ r ∈ ribOfStructureGenus g μ μ lam, (zPart μ : ℚ) / (ribbonAutOrder r : ℚ) := by
  rw [Finset.sum_comm, columnSum_eq_sum_ribOfStructure]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp_rw [ribOfStructureGenus]
  exact (Finset.sum_fiberwise_of_maps_to (fun r hr ↦ Finset.mem_Iic.mpr (hg μ r hr)) _).symm
/-- Unconditional genus-stratified column-sum expansion with $g_{\max} = n + 1$. -/
theorem columnSum_eq_sum_genus_le_succ {n : ℕ} (lam : n.Partition) :
    columnSum lam = ∑ g ∈ Finset.Iic (n + 1), ∑ μ : n.Partition,
      ∑ r ∈ ribOfStructureGenus g μ μ lam, (zPart μ : ℚ) / (ribbonAutOrder r : ℚ) :=
  columnSum_eq_sum_genus_ribOfStructure lam fun _ r _ ↦ ribGenus_le r

/-! ### 3. Partition Branching and Surface Genus Restrictions -/

/-- Branching number $\mathrm{Bch}(\nu) := n - C(\nu)$ of a partition $\nu \vdash n$. -/
def partitionBranching {n : ℕ} (ν : n.Partition) : ℕ := n - ν.parts.card
private lemma sum_pred_parts_add_card {s : Multiset ℕ} (hs : ∀ x ∈ s, 1 ≤ x) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := hs a (by simp); have := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
private lemma partitionBranching_add_card_parts {n : ℕ} (ν : n.Partition) :
    partitionBranching ν + ν.parts.card = n := by
  have := (sum_pred_parts_add_card fun x hx ↦ ν.parts_pos hx).trans ν.parts_sum
  rw [partitionBranching]; omega
private lemma sum_mul_partMultiplicity {n : ℕ} (ν : n.Partition) :
    ∑ l ∈ ν.parts.toFinset, l * partMultiplicity ν l = n := by
  have h := (Finset.sum_multiset_map_count ν.parts id).symm.trans
    ((congrArg Multiset.sum (Multiset.map_id' ν.parts)).trans ν.parts_sum)
  simpa only [partMultiplicity_eq_count, id_eq, smul_eq_mul, mul_comm] using h
private lemma sum_partMultiplicity_of_subset {M : Type*} [AddCommMonoid M] {n : ℕ}
    (μ : n.Partition) {S : Finset ℕ} (hS : μ.parts.toFinset ⊆ S) (f : ℕ → ℕ → M)
    (hf : ∀ l, f l 0 = 0) : (∑ l ∈ μ.parts.toFinset, f l (partMultiplicity μ l)) =
      ∑ l ∈ S, f l (partMultiplicity μ l) := Finset.sum_subset hS fun l _ hl ↦ by
  rw [partMultiplicity_eq_count, Multiset.count_eq_zero.mpr (by simpa using hl), hf]
/-- Every permutation $\sigma \in \mathcal{C}_\nu$ has reflection length `partitionBranching ν`. -/
theorem reflectionLength_eq_partitionBranching {n : ℕ} {ν : n.Partition} {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition ν).carrier) : σ.reflectionLength = partitionBranching ν := by
  rw [Perm.reflectionLength_def, Perm.orbitCount_eq_card_parts_partition,
    mem_carrier_conjClassOfPartition_iff.mp hσ, partitionBranching]
/-- Multiplicity expansion $\mathrm{Bch}(\nu) = \sum_{l \in \nu} (l - 1) k_l$. -/
theorem partitionBranching_eq_sum_partMultiplicity {n : ℕ} (ν : n.Partition) :
    partitionBranching ν = ∑ l ∈ ν.parts.toFinset, (l - 1) * partMultiplicity ν l := by
  have hm := (Finset.sum_multiset_map_count ν.parts (· - 1)).symm
  have := (sum_pred_parts_add_card fun x hx ↦ ν.parts_pos hx).trans ν.parts_sum
  have := partitionBranching_add_card_parts ν
  have : ∑ l ∈ ν.parts.toFinset, (l - 1) * partMultiplicity ν l = (ν.parts.map (· - 1)).sum := by
    simpa only [partMultiplicity_eq_count, smul_eq_mul, mul_comm] using hm
  omega
/-- Connected Riemann–Hurwitz $2h - 2 = -2n + 2\,\mathrm{Bch}(\mu) + \mathrm{Bch}(\lambda)$. -/
theorem two_mul_genus_sub_two_of_ribOfStructure {n : ℕ} {μ lam : n.Partition}
    {t : PermutationTriple n} (ht : t.IsConnected) (hr : IsoClass.mk t ∈ ribOfStructure μ μ lam) :
    2 * (t.genus : ℤ) - 2 =
      -2 * (n : ℤ) + 2 * (partitionBranching μ : ℤ) + (partitionBranching lam : ℤ) := by
  obtain ⟨h0, h1, hinf⟩ := (hasRibbonStructure_mk_iff μ μ lam t).mp (mem_ribOfStructure.mp hr)
  have hrh := ht.totalRamification_add_two
  rw [PermutationTriple.totalRamification_def, reflectionLength_eq_partitionBranching h0,
    reflectionLength_eq_partitionBranching h1, reflectionLength_eq_partitionBranching hinf] at hrh
  omega
/-- Multiplicity bound $2h \le 1 - k_1 + \sum_{l \ge 3} (l - 2) k_l$ for $(\mu,\mu,\lambda)$. -/
theorem two_mul_genus_le_one_sub_partMultiplicity_one_add {n : ℕ} {μ lam : n.Partition}
    {t : PermutationTriple n} (ht : t.IsConnected) (hr : IsoClass.mk t ∈ ribOfStructure μ μ lam) :
    2 * (t.genus : ℤ) ≤ 1 - (partMultiplicity μ 1 : ℤ) +
      ∑ l ∈ μ.parts.toFinset.filter (3 ≤ ·), ((l : ℤ) - 2) * (partMultiplicity μ l : ℤ) := by
  have hrh := two_mul_genus_sub_two_of_ribOfStructure ht hr
  have hlam_pos : 1 ≤ lam.parts.card := by
    by_contra h0; have hemp : lam.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := lam.parts_sum; rw [hemp, Multiset.sum_zero] at hsum; exact ht.ne_zero hsum.symm
  have hlam_le : (partitionBranching lam : ℤ) ≤ (n : ℤ) - 1 := by
    have := partitionBranching_add_card_parts lam; omega
  have hn : (n : ℤ) = ∑ l ∈ μ.parts.toFinset, (l : ℤ) * (partMultiplicity μ l : ℤ) := by
    exact_mod_cast (sum_mul_partMultiplicity μ).symm
  have hb : (partitionBranching μ : ℤ) =
      ∑ l ∈ μ.parts.toFinset, ((l : ℤ) - 1) * (partMultiplicity μ l : ℤ) := by
    rw [partitionBranching_eq_sum_partMultiplicity, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [Nat.cast_mul, Nat.cast_sub (μ.parts_pos (Multiset.mem_toFinset.mp hl)), Nat.cast_one]
  let S : Finset ℕ := insert 1 (insert 2 (μ.parts.toFinset.filter (3 ≤ ·)))
  have hsub : μ.parts.toFinset ⊆ S := fun l hl ↦ by
    have := μ.parts_pos (Multiset.mem_toFinset.mp hl)
    simp only [S, Finset.mem_insert, Finset.mem_filter]
    rcases lt_or_ge l 3 with _ | h3
    · omega
    · exact Or.inr (Or.inr ⟨hl, h3⟩)
  have h1 : (1 : ℕ) ∉ insert 2 (μ.parts.toFinset.filter (3 ≤ ·)) := by simp
  have h2 : (2 : ℕ) ∉ μ.parts.toFinset.filter (3 ≤ ·) := by simp
  have hcomb : -(n : ℤ) + 2 * (partitionBranching μ : ℤ) = -(partMultiplicity μ 1 : ℤ) +
      ∑ l ∈ μ.parts.toFinset.filter (3 ≤ ·), ((l : ℤ) - 2) * (partMultiplicity μ l : ℤ) := by
    calc -(n : ℤ) + 2 * (partitionBranching μ : ℤ)
      _ = ∑ l ∈ μ.parts.toFinset, ((l : ℤ) - 2) * (partMultiplicity μ l : ℤ) := by
            rw [hn, hb, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ l ∈ S, ((l : ℤ) - 2) * (partMultiplicity μ l : ℤ) :=
            sum_partMultiplicity_of_subset μ hsub (fun l m ↦ ((l : ℤ) - 2) * (m : ℤ)) (by simp)
      _ = _ := by rw [Finset.sum_insert h1, Finset.sum_insert h2]; ring
  linarith

/-- For $\mu$ of type $[2^*, 1^*]$, any connected $(\mu,\mu,\lambda)$ obeys $2h \le 1-m_1(\mu)$. -/
theorem two_mul_genus_le_one_sub_partMultiplicity_one {n : ℕ} {μ lam : n.Partition}
    (hμ : isTwoOnePartition μ) {t : PermutationTriple n} (ht : t.IsConnected)
    (hr : IsoClass.mk t ∈ ribOfStructure μ μ lam) :
    2 * (t.genus : ℤ) ≤ 1 - (partMultiplicity μ 1 : ℤ) := by
  have hbound := two_mul_genus_le_one_sub_partMultiplicity_one_add ht hr
  have hemp : μ.parts.toFinset.filter (3 ≤ ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun l hl ↦ by
    have := isTwoOnePartition_iff.mp hμ l (Multiset.mem_toFinset.mp hl); omega
  simpa [hemp] using hbound
/-- For $\mu$ of type $[2^*, 1^*]$, any connected $(\mu, \mu, \lambda)$ forces $m_1(\mu) \le 1$. -/
theorem partMultiplicity_one_le_one_of_isTwoOnePartition {n : ℕ} {μ lam : n.Partition}
    (hμ : isTwoOnePartition μ) {t : PermutationTriple n} (ht : t.IsConnected)
    (hr : IsoClass.mk t ∈ ribOfStructure μ μ lam) : partMultiplicity μ 1 ≤ 1 := by
  have := two_mul_genus_le_one_sub_partMultiplicity_one hμ ht hr; omega
/-- Every connected $(\mu,\mu,\lambda)$ triple with $\mu$ of type $[2^*,1^*]$ has genus $0$. -/
theorem genus_eq_zero_of_isTwoOnePartition {n : ℕ} {μ lam : n.Partition}
    (hμ : isTwoOnePartition μ) {t : PermutationTriple n} (ht : t.IsConnected)
    (hr : IsoClass.mk t ∈ ribOfStructure μ μ lam) : t.genus = 0 := by
  have := two_mul_genus_le_one_sub_partMultiplicity_one hμ ht hr; omega
/-- Planarity: for $\mu$ of type $[2^*,1^*]$, any connected $(\mu,\mu,\lambda)$ graph is planar. -/
theorem isPlanar_ribbonGraph_of_isTwoOnePartition {n : ℕ} {μ lam : n.Partition}
    (hμ : isTwoOnePartition μ) {t : PermutationTriple n} (ht : t.IsConnected)
    (hr : IsoClass.mk t ∈ ribOfStructure μ μ lam) : t.ribbonGraph.IsPlanar :=
  (t.ribbonGraph.isPlanar_iff).mpr ⟨t.isConnected_ribbonGraph.mpr ht,
    t.genus_ribbonGraph.trans (genus_eq_zero_of_isTwoOnePartition hμ ht hr)⟩

private lemma toFinset_subset_one_two_three {n : ℕ} {μ : n.Partition}
    (hμ : ∀ x ∈ μ.parts, x ≤ 3) : μ.parts.toFinset ⊆ ({1, 2, 3} : Finset ℕ) := fun x hx ↦ by
  have := μ.parts_pos (Multiset.mem_toFinset.mp hx); have := hμ x (Multiset.mem_toFinset.mp hx)
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
/-- Branching formula $\mathrm{Bch}(\mu) = 2 k_3 + k_2$ when all parts of $\mu$ are at most $3$. -/
theorem partitionBranching_of_le_three {n : ℕ} {μ : n.Partition} (hμ : ∀ x ∈ μ.parts, x ≤ 3) :
    partitionBranching μ = 2 * partMultiplicity μ 3 + partMultiplicity μ 2 := by
  rw [partitionBranching_eq_sum_partMultiplicity,
    sum_partMultiplicity_of_subset μ (toFinset_subset_one_two_three hμ)
      (fun l m ↦ (l - 1) * m) (by simp)]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; omega
/-- Branching $\mathrm{Bch}([n]) = n - 1$ of `Nat.Partition.indiscrete n` for $n \ge 1$. -/
@[simp, grind =] theorem partitionBranching_indiscrete {n : ℕ} (hn : 1 ≤ n) :
    partitionBranching (Nat.Partition.indiscrete n) = n - 1 := by
  rw [partitionBranching, Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton]
/-- Connected Riemann–Hurwitz $2h - 2 = k_3 - k_1 - 1$ for $(\mu, \mu, [n])$ with parts $\le 3$. -/
theorem two_mul_genus_sub_two_of_le_three_indiscrete {n : ℕ} {μ : n.Partition}
    (hμ : ∀ x ∈ μ.parts, x ≤ 3) {t : PermutationTriple n} (ht : t.IsConnected)
    (hr : IsoClass.mk t ∈ ribOfStructure μ μ (Nat.Partition.indiscrete n)) :
    2 * (t.genus : ℤ) - 2 = (partMultiplicity μ 3 : ℤ) - (partMultiplicity μ 1 : ℤ) - 1 := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero ht.ne_zero
  have hrh := two_mul_genus_sub_two_of_ribOfStructure ht hr
  rw [partitionBranching_of_le_three hμ, partitionBranching_indiscrete hn1] at hrh
  have hs := (sum_partMultiplicity_of_subset μ (toFinset_subset_one_two_three hμ)
    (fun l m ↦ l * m) (by simp)).symm.trans (sum_mul_partMultiplicity μ)
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hs; omega
/-- Multiplicity constraint $k_1 - 1 \le k_3$ for connected $(\mu, \mu, [n])$ with parts $\le 3$. -/
theorem partMultiplicity_one_sub_one_le_partMultiplicity_three {n : ℕ} {μ : n.Partition}
    (hμ : ∀ x ∈ μ.parts, x ≤ 3) {t : PermutationTriple n} (ht : t.IsConnected)
    (hr : IsoClass.mk t ∈ ribOfStructure μ μ (Nat.Partition.indiscrete n)) :
    (partMultiplicity μ 1 : ℤ) - 1 ≤ (partMultiplicity μ 3 : ℤ) := by
  have := two_mul_genus_sub_two_of_le_three_indiscrete hμ ht hr; omega
/-- Handle-count formula $2h = k_3 - k_1 + 1$ for connected $(\mu, \mu, [n])$ with parts $\le 3$. -/
theorem two_mul_genus_eq_of_le_three_indiscrete {n : ℕ} {μ : n.Partition}
    (hμ : ∀ x ∈ μ.parts, x ≤ 3) {t : PermutationTriple n} (ht : t.IsConnected)
    (hr : IsoClass.mk t ∈ ribOfStructure μ μ (Nat.Partition.indiscrete n)) :
    2 * (t.genus : ℤ) = (partMultiplicity μ 3 : ℤ) - (partMultiplicity μ 1 : ℤ) + 1 := by
  have := two_mul_genus_sub_two_of_le_three_indiscrete hμ ht hr; omega
/-- Non-vacuity at $n = 3$: a planar $[2^1, 1^1]$ graph ($g=0$) and `torusThreeTriple` ($g=1$). -/
theorem exists_planar_twoOne_and_higherGenus_three_witnesses :
    (∃ (μ lam : (3 : ℕ).Partition) (t : PermutationTriple 3), isTwoOnePartition μ ∧
      t.IsConnected ∧ IsoClass.mk t ∈ ribOfStructure μ μ lam ∧ t.ribbonGraph.IsPlanar) ∧
    (∃ (μ : (3 : ℕ).Partition) (t : PermutationTriple 3), (∀ x ∈ μ.parts, x ≤ 3) ∧
      t.IsConnected ∧ IsoClass.mk t ∈ ribOfStructure μ μ (Nat.Partition.indiscrete 3) ∧
      t.genus = 1) := by
  refine ⟨?_, Nat.Partition.indiscrete 3, torusThreeTriple, ?_,
    isConnected_torusThreeTriple, ?_, ?_⟩
  · have hμ := isTwoOnePartition_twoOnePartition 3 1 (by decide)
    let t : PermutationTriple 3 := PermutationTriple.ofTwo (Equiv.swap 0 1) (Equiv.swap 1 2)
    have ht : t.IsConnected := by decide
    have hr : IsoClass.mk t ∈ ribOfStructure (twoOnePartition 3 1 (by decide))
        (twoOnePartition 3 1 (by decide)) (Nat.Partition.indiscrete 3) := by
      rw [mem_ribOfStructure, hasRibbonStructure_mk_iff]
      simp only [mem_carrier_conjClassOfPartition_iff, ← PermutationTriple.cycleData_σ0,
        ← PermutationTriple.cycleData_σ1, ← PermutationTriple.cycleData_σinf]
      rw [twoOnePartition_parts, Nat.Partition.indiscrete_parts (by decide : (3 : ℕ) ≠ 0)]; decide
    exact ⟨_, _, t, hμ, ht, hr, isPlanar_ribbonGraph_of_isTwoOnePartition hμ ht hr⟩
  · intro x hx
    rw [Nat.Partition.indiscrete_parts (by decide : (3 : ℕ) ≠ 0), Multiset.mem_singleton] at hx
    omega
  · have hp : (finRotate 3).partition.parts = (Nat.Partition.indiscrete 3).parts := by
      rw [parts_partition_finRotate (by decide), Nat.Partition.indiscrete_parts (by decide)]
    simp [mem_ribOfStructure, hasRibbonStructure_mk_iff, mem_carrier_conjClassOfPartition_iff, hp]
  · rw [← PermutationTriple.genus_ribbonGraph, genus_torusThreeTriple]

end Papers.arxiv_2406_17613
