module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.SemidirectReduction
public import Papers.arxiv_2411_07652.ConnectedCriteria
public import Papers.arxiv_2411_07652.DisconnectedCriteria

import Mathlib.Data.Nat.Prime.Factorial

/-!
# Odd-Order Cyclic Solving Sets and CI-to-ABCI Applications

This module formalizes Section 5 Part B (`main.tex`, L1150 and
L1245–1312) of Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1) under standard Lean
axioms:

1. **Self-inverse CI bridges, Morris Haar stability, and component CI inheritance**:
   `isCIGraph_iff_isCIDigraph_of_inv_eq_self`,
   `odd_symm_connected_twinFree_isCayleySemidirectAut`,
   `subgroup_closure_mul_inv_eq_closure_of_odd_symm`,
   `isCIDigraph_closure_preimage_of_inv_eq_self`, and
   `isCIDigraph_component_of_isCIDigraph_odd_symm`.
2. **Constructive recursive solving-set builder for odd-order cyclic Haar graphs** (Corollary 5.9,
   `\label{cyclic solution}`):
   `canonicalCayleyCIExtension`, `pointedLiftHaarCosetPerm`, `card_subgroup_lt_of_lt_top`,
   `card_quotient_lt_of_bot_lt`, `oddCyclicHaarABCIExtensionFrom`,
   `odd_cyclic_symm_haarGraph_solvingSet_of_cayleyExt`, `oddCyclicHaarABCIExtension`,
   `oddCyclicHaarSolvingSet`, and `odd_cyclic_symm_haarGraph_solvingSet`.
3. **Odd-order CI-to-ABCI criteria** (Corollaries 5.10 and 5.11):
   `odd_sylow_symm_isABCIGraph_of_isCIDigraph`, `odd_sylow_symm_isABCIGraph_of_isCIGraph`, and
   `odd_elementaryAbelianSylow_dci_symm_isABCIGraph`.
4. **Turner–Babai prime-order CI theorem and joint non-vacuity witnesses**:
   `isCIGroupFor_of_prime_card_in`, `isCIGroupFor_of_prime_card`,
   `cor_5_10_zmod5_cycle_witness`, and `cor_5_9_zmod3_sq_wreath_witness`.

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 5 prose (L1150, citing Babai's `D_p` CI theorem to deduce `ℤ_p` is ABCI; `ℤ_2` ABCI
    is proved in `CombinatorialCI.lean`): `isCIGroupFor_of_prime_card_in`,
    `isCIGroupFor_of_prime_card` prove the related Turner–Babai prime-order CI/DCI theorem used
    by `cor_5_10_zmod5_cycle_witness`.
  * Section 5, Theorem 5.7 (`\label{Daves result}`, L1225–1227):
    `odd_symm_connected_twinFree_isCayleySemidirectAut`.
  * Section 5, Corollary 5.9 (`\label{cyclic solution}`, L1247–1249):
    `oddCyclicHaarABCIExtensionFrom`, `odd_cyclic_symm_haarGraph_solvingSet_of_cayleyExt`,
    `oddCyclicHaarABCIExtension`, `oddCyclicHaarSolvingSet`,
    `odd_cyclic_symm_haarGraph_solvingSet`.
  * Section 5, Corollary 5.10 (L1290–1307): `odd_sylow_symm_isABCIGraph_of_isCIDigraph`,
    `odd_sylow_symm_isABCIGraph_of_isCIGraph`, `cor_5_9_zmod3_sq_wreath_witness`.
  * Section 5, Corollary 5.11 (L1309–1311): `odd_elementaryAbelianSylow_dci_symm_isABCIGraph`,
    `cor_5_10_zmod5_cycle_witness`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise Papers.arxiv_2411_07652

universe u

/-! ### 1. Self-Inverse CI Bridges, Morris Haar Stability, and Component CI Inheritance -/

section SelfInverseAndComponentCI

private lemma inv_mem_iff_of_inv_eq_self {G : Type*} [Group G] {S : Set G} (hinv : S⁻¹ = S)
    (x : G) : x⁻¹ ∈ S ↔ x ∈ S := by
  simpa [Set.mem_inv] using Set.ext_iff.mp hinv x

private lemma mulCayleySymmSet_eq_sdiff_one {G : Type*} [Group G] {S : Set G} (hinv : S⁻¹ = S) :
    mulCayleySymmSet G S = S \ {1} := by
  ext x; simp [mem_mulCayleySymmSet_iff, inv_mem_iff_of_inv_eq_self hinv]

private lemma permMapGraph_mulAut_mulCayley {G : Type*} [Group G] (α : MulAut G) (S : Set G) :
    permMapGraph (MulAut.toPerm G α) (SimpleGraph.mulCayley S) =
      SimpleGraph.mulCayley (α '' S) := by
  ext u v
  rw [permMapGraph_adj, mulCayley_adj_iff_mem_mulCayleySymmSet,
    mulCayley_adj_iff_mem_mulCayleySymmSet]
  change (α.symm u)⁻¹ * α.symm v ∈ mulCayleySymmSet G S ↔ u⁻¹ * v ∈ mulCayleySymmSet G (α '' S)
  rw [← map_inv, ← map_mul, mem_mulCayleySymmSet_iff, mem_mulCayleySymmSet_iff, ← map_inv]
  have hmem (z : G) : α.symm z ∈ S ↔ z ∈ α '' S :=
    ⟨fun hz ↦ ⟨α.symm z, hz, α.apply_symm_apply z⟩,
      by rintro ⟨w, hw, rfl⟩; rwa [α.symm_apply_apply]⟩
  have hne (z : G) : α.symm z ≠ 1 ↔ z ≠ 1 :=
    not_congr ⟨fun h ↦ by simpa using congrArg α h, fun h ↦ by rw [h, map_one]⟩
  rw [hmem, hmem, hne]

private lemma mulCayley_eq_iff_symmSet_eq {G : Type*} [Group G] (S T : Set G) :
    SimpleGraph.mulCayley S = SimpleGraph.mulCayley T ↔
      mulCayleySymmSet G S = mulCayleySymmSet G T := by
  refine ⟨fun h ↦ Set.ext fun x ↦ ?_, fun h ↦ ?_⟩
  · have hx := congrFun (congrFun (SimpleGraph.ext_iff.mp h) 1) x
    rwa [eq_iff_iff, mulCayley_adj_iff_mem_mulCayleySymmSet,
      mulCayley_adj_iff_mem_mulCayleySymmSet, inv_one, one_mul] at hx
  · rw [← mulCayley_mulCayleySymmSet G S, ← mulCayley_mulCayleySymmSet G T, h]

private lemma cayleyDigraphIso_symm_and_mulCayley {G : Type*} [Group G] {S T : Set G}
    (hS : S⁻¹ = S) (φ : (Digraph.cayley G S).Iso (Digraph.cayley G T)) :
    (1 ∈ T ↔ 1 ∈ S) ∧ T⁻¹ = T ∧
      Nonempty (SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley T) := by
  have h1 : (1 : G) ∈ T ↔ (1 : G) ∈ S := by
    simpa [Digraph.cayley_adj] using φ.map_rel_iff (a := (1 : G)) (b := 1)
  have hsymmS (u v : G) : (Digraph.cayley G S).Adj u v ↔ (Digraph.cayley G S).Adj v u := by
    rw [Digraph.cayley_adj, Digraph.cayley_adj, ← inv_mem_iff_of_inv_eq_self hS (u⁻¹ * v)]
    simp [mul_inv_rev]
  have hT : T⁻¹ = T := by
    ext t; rw [Set.mem_inv]
    obtain ⟨u, hu⟩ := φ.surjective t; obtain ⟨v, hv⟩ := φ.surjective (1 : G)
    have hrel : (Digraph.cayley G T).Adj t 1 ↔ (Digraph.cayley G T).Adj 1 t := by
      rw [← hu, ← hv, φ.map_rel_iff, φ.map_rel_iff, hsymmS]
    simpa [Digraph.cayley_adj] using hrel
  refine ⟨h1, hT, ⟨{ toEquiv := φ.toEquiv, map_rel_iff' := fun {u v} ↦ ?_ }⟩⟩
  rw [mulCayley_adj_iff_mem_mulCayleySymmSet, mulCayley_adj_iff_mem_mulCayleySymmSet,
    mulCayleySymmSet_eq_sdiff_one hS, mulCayleySymmSet_eq_sdiff_one hT, Set.mem_sdiff,
    Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_singleton_iff]
  have hne : (φ u)⁻¹ * φ v = 1 ↔ u⁻¹ * v = 1 := by
    rw [inv_mul_eq_one, inv_mul_eq_one]; exact φ.injective.eq_iff
  exact and_congr (φ.map_rel_iff (a := u) (b := v)) (not_congr hne)

/-- For any group `G` and self-inverse subset `S⁻¹ = S` (whether `1 ∈ S` or `1 ∉ S`),
`IsCIGraph G S ↔ IsCIDigraph G S`. -/
theorem isCIGraph_iff_isCIDigraph_of_inv_eq_self {G : Type*} [Group G] {S : Set G}
    (hinv : S⁻¹ = S) : IsCIGraph G S ↔ IsCIDigraph G S := by
  constructor
  · intro hCIG T
    refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨α, hα⟩ ↦ ⟨(cayley_eq_cayley_iff _ _).mp hα ▸
      mulAutCayleyDigraphIso α S⟩⟩
    obtain ⟨h1TS, hinvT, hisoG⟩ := cayleyDigraphIso_symm_and_mulCayley hinv φ
    obtain ⟨α, hαG⟩ := (hCIG T).mp hisoG
    have hα_inv : (α '' S)⁻¹ = α '' S := by
      ext z; obtain ⟨x, rfl⟩ := α.surjective z; rw [Set.mem_inv, ← map_inv]
      have hm (w : G) : α w ∈ α '' S ↔ w ∈ S :=
        ⟨fun ⟨_, hy, h⟩ ↦ α.injective h ▸ hy, fun hw ↦ ⟨w, hw, rfl⟩⟩
      rw [hm, hm, inv_mem_iff_of_inv_eq_self hinv]
    rw [permMapGraph_mulAut_mulCayley, mulCayley_eq_iff_symmSet_eq,
      mulCayleySymmSet_eq_sdiff_one hinvT, mulCayleySymmSet_eq_sdiff_one hα_inv] at hαG
    refine ⟨α, (cayley_eq_cayley_iff _ _).mpr ?_⟩
    ext y; by_cases hy1 : y = 1
    · subst hy1
      exact ⟨fun ⟨s, hs, hs1⟩ ↦ h1TS.mpr ((α.injective (hs1.trans (map_one α).symm)) ▸ hs),
        fun h1T ↦ ⟨1, h1TS.mp h1T, map_one α⟩⟩
    · simpa [Set.mem_sdiff, Set.mem_singleton_iff, hy1] using Set.ext_iff.mp hαG y
  · intro hCID T
    refine ⟨fun ⟨ψ⟩ ↦ ?_, fun ⟨α, hα⟩ ↦ hα ▸ ⟨isoPermMapGraph (MulAut.toPerm G α) _⟩⟩
    classical
    let T₀ := mulCayleySymmSet G T
    let T' : Set G := if (1 : G) ∈ S then insert 1 T₀ else T₀
    have h1T' : (1 : G) ∈ T' ↔ (1 : G) ∈ S := by
      dsimp [T']; split_ifs with h1S
      · simp [h1S]
      · simp [h1S, T₀]
    have hdiffT' : T' \ {1} = T₀ := by
      ext x; dsimp [T']; split_ifs <;>
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      · exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne,
          fun hx ↦ ⟨Or.inr hx, fun h1 ↦ one_notMem_mulCayleySymmSet G T (h1 ▸ hx)⟩⟩
      · exact ⟨fun h ↦ h.1,
          fun hx ↦ ⟨hx, fun h1 ↦ one_notMem_mulCayleySymmSet G T (h1 ▸ hx)⟩⟩
    let φ : (Digraph.cayley G S).Iso (Digraph.cayley G T') :=
      { toEquiv := ψ.toEquiv
        map_rel_iff' := fun {u v} ↦ by
          by_cases huv : u = v
          · subst huv; simpa [Digraph.cayley_adj] using h1T'
          · have h1 : (ψ u)⁻¹ * ψ v ≠ 1 := fun h ↦ huv (ψ.injective (inv_mul_eq_one.mp h))
            have h2 : u⁻¹ * v ≠ 1 := fun h ↦ huv (inv_mul_eq_one.mp h)
            have hT'_iff : (ψ u)⁻¹ * ψ v ∈ T' ↔ (ψ u)⁻¹ * ψ v ∈ T₀ := by rw [← hdiffT']; simp [h1]
            have hS_iff : u⁻¹ * v ∈ S ↔ u⁻¹ * v ∈ mulCayleySymmSet G S := by
              rw [mulCayleySymmSet_eq_sdiff_one hinv]; simp [h2]
            change (ψ u)⁻¹ * ψ v ∈ T' ↔ u⁻¹ * v ∈ S
            rw [hT'_iff, hS_iff, ← mulCayley_adj_iff_mem_mulCayleySymmSet,
              ← mulCayley_adj_iff_mem_mulCayleySymmSet]
            exact ψ.map_rel_iff }
    obtain ⟨α, hα⟩ := (hCID T').mp ⟨φ⟩
    have hinvT' : T'⁻¹ = T' := by
      ext x; dsimp [T']; split_ifs
      · simp only [Set.mem_inv, Set.mem_insert_iff, inv_eq_one]
        exact or_congr_right (inv_mem_mulCayleySymmSet_iff T x)
      · exact inv_mem_mulCayleySymmSet_iff T x
    refine ⟨α, ?_⟩
    rw [permMapGraph_mulAut_mulCayley, (cayley_eq_cayley_iff _ _).mp hα,
      mulCayley_eq_iff_symmSet_eq, mulCayleySymmSet_eq_sdiff_one hinvT', hdiffT']

private lemma connected_haarGraph_aut_fst_const {G : Type*} [Group G] {S : Set G}
    (hconn : (haarGraph G S).Connected) (Φ : haarGraph G S ≃g haarGraph G S) :
    ∃ k : ZMod 2, ∀ p : ZMod 2 × G, (Φ p).1 = p.1 + k := by
  have hfst {p q : ZMod 2 × G} (hpq : (haarGraph G S).Adj p q) : p.1 ≠ q.1 := fun heq ↦ by
    rcases (haarGraph_isBipartiteWith G S).mem_of_adj hpq with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact zero_ne_one ((h0.symm.trans heq).trans h1)
    · exact one_ne_zero ((h1.symm.trans heq).trans h0)
  have hwalk : ∀ {p q : ZMod 2 × G},
      (haarGraph G S).Walk p q → (Φ q).1 - q.1 = (Φ p).1 - p.1 := by
    intro p q w; induction w with
    | nil => rfl
    | @cons u v q hvu _ ih =>
      rw [ih, zmodTwo_eq_add_one_of_ne (hfst (Φ.map_rel_iff.mpr hvu)).symm,
        zmodTwo_eq_add_one_of_ne (hfst hvu).symm]; ring
  refine ⟨(Φ (0, 1)).1, fun p ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected (0, 1) p
  have hw := hwalk w; simp only [sub_zero] at hw; exact eq_add_of_sub_eq' hw

/-- **Morris's Connected Twin-Free Haar Automorphism Theorem**: if `A` is a finite abelian group
of odd order, `S⁻¹ = S`, `haarGraph A S` is connected, and `Digraph.cayley A S` is twin-free, then
`graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S` and hence
`IsCayleySemidirectAut A S`. -/
theorem odd_symm_connected_twinFree_isCayleySemidirectAut {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S)
    (hconn : (haarGraph A S).Connected) (htf : (Digraph.cayley A S).IsTwinFree) :
    graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S ∧
      IsCayleySemidirectAut A S := by
  have hfix_lift (Ψ : haarGraph A S ≃g haarGraph A S) (hΨ_fst : ∀ p, (Ψ p).1 = p.1) :
      Ψ.toEquiv ∈ haarLiftCayleyAutSubgroup A S := by
    have hsymm_fst (p : ZMod 2 × A) : (Ψ.symm p).1 = p.1 := by
      have h := hΨ_fst (Ψ.symm p); rw [Ψ.apply_symm_apply] at h; exact h.symm
    let mkPerm (i : ZMod 2) : Equiv.Perm A :=
      { toFun := fun x ↦ (Ψ (i, x)).2, invFun := fun y ↦ (Ψ.symm (i, y)).2
        left_inv := fun x ↦ by
          have h : (i, (Ψ (i, x)).2) = Ψ (i, x) := Prod.ext (hΨ_fst (i, x)).symm rfl
          change (Ψ.symm (i, (Ψ (i, x)).2)).2 = x; rw [h, Ψ.symm_apply_apply]
        right_inv := fun y ↦ by
          have h : (i, (Ψ.symm (i, y)).2) = Ψ.symm (i, y) := Prod.ext (hsymm_fst (i, y)).symm rfl
          change (Ψ (i, (Ψ.symm (i, y)).2)).2 = y; rw [h, Ψ.apply_symm_apply] }
    let g₀ := mkPerm 0; let g₁ := mkPerm 1
    have hΨi (i : ZMod 2) (x : A) : Ψ (i, x) = (i, mkPerm i x) := Prod.ext (hΨ_fst (i, x)) rfl
    have hpair (u v : A) : (g₀ u)⁻¹ * g₁ v ∈ S ↔ u⁻¹ * v ∈ S := by
      have hadj := Ψ.map_rel_iff (a := (0, u)) (b := (1, v))
      rwa [hΨi 0, hΨi 1, haarGraph_adj_zero_one, haarGraph_adj_zero_one] at hadj
    have heq : g₀ = g₁ := eq_of_symmCayleyPairAut_of_odd_card hodd hinv htf hpair
    have hlift : Ψ.toEquiv = haarLiftPerm g₀ := by
      ext ⟨i, x⟩
      · exact hΨ_fst (i, x)
      · rcases zmodTwo_cases i with rfl | rfl
        · rfl
        · change g₁ x = g₀ x; rw [heq]
    have hmem_aut : haarLiftPerm g₀ ∈ graphAutPermSubgroup (haarGraph A S) :=
      (mem_graphAutPermSubgroup_iff).mpr ⟨Ψ, hlift⟩
    exact ⟨g₀, (haarLiftPerm_mem_graphAutPermSubgroup_iff S g₀).mp hmem_aut, hlift⟩
  have hAut : graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S := by
    apply le_antisymm _ (haarCayleySemidirectSubgroup_le_graphAutPermSubgroup A S)
    intro φ hφ
    obtain ⟨Φ, rfl⟩ := (mem_graphAutPermSubgroup_iff).mp hφ
    obtain ⟨k, hk⟩ := connected_haarGraph_aut_fst_const hconn Φ
    rcases zmodTwo_cases k with rfl | rfl
    · exact Subgroup.mem_sup_right (hfix_lift Φ fun p ↦ by rw [hk p, add_zero])
    · let Ψ : haarGraph A S ≃g haarGraph A S := Φ.trans (haarInvSwapAut A S)
      obtain ⟨σ, hσ, hΨ_eq⟩ := hfix_lift Ψ fun p ↦ by
        change (haarInvSwapAut A S (Φ p)).1 = p.1
        rw [haarInvSwapAut_apply, hk p]; exact zmodTwo_add_one_add_one p.1
      refine (mem_haarCayleySemidirectSubgroup_iff S Φ.toEquiv).mpr ⟨1, σ, hσ, ?_⟩
      simp only [one_ne_zero, ↓reduceIte]
      have hcomp : haarInvSwap A * Φ.toEquiv = haarLiftPerm σ := hΨ_eq
      have hself : haarInvSwap A * haarInvSwap A = 1 := by
        ext ⟨i, x⟩; exacts [zmodTwo_add_one_add_one i, inv_inv x]
      calc Φ.toEquiv = (haarInvSwap A * haarInvSwap A) * Φ.toEquiv := by rw [hself, one_mul]
        _ = haarInvSwap A * (haarInvSwap A * Φ.toEquiv) := by group
        _ = haarInvSwap A * haarLiftPerm σ := by rw [hcomp]
  exact ⟨hAut, (isCayleySemidirectAut_iff_eq_haarCayleySemidirectSubgroup A S).mpr hAut⟩

/-- In any group `G` of odd finite cardinality, every self-inverse subset `S⁻¹ = S` satisfies
`Subgroup.closure (S * S⁻¹) = Subgroup.closure S`. -/
theorem subgroup_closure_mul_inv_eq_closure_of_odd_symm {G : Type*} [Group G]
    (hodd : Odd (Nat.card G)) {S : Set G} (hinv : S⁻¹ = S) :
    Subgroup.closure (S * S⁻¹) = Subgroup.closure S := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact mul_mem (Subgroup.subset_closure hu) (Subgroup.subset_closure (hinv ▸ hv))
  · rw [Subgroup.closure_le]
    intro s hs
    have hsq : s * s ∈ Subgroup.closure (S * S⁻¹) :=
      Subgroup.subset_closure ⟨s, hs, s, hinv.symm ▸ hs, rfl⟩
    obtain ⟨m, hm⟩ := Odd.of_dvd_nat hodd (orderOf_dvd_natCard s)
    have hmul1 : s * (s * s) ^ m = 1 := by
      rw [← sq, ← pow_mul, ← pow_succ', ← hm, pow_orderOf_eq_one]
    exact eq_inv_of_mul_eq_one_left hmul1 ▸ inv_mem (pow_mem hsq m)

private lemma mulCayley_connected_iff_closure_eq_top {G : Type*} [Group G] {W : Set G}
    (hW : W⁻¹ = W) : (SimpleGraph.mulCayley W).Connected ↔ Subgroup.closure W = ⊤ := by
  have hinv_mem (z : G) : z⁻¹ ∈ W ↔ z ∈ W := inv_mem_iff_of_inv_eq_self hW z
  constructor
  · intro hconn
    have hwalk : ∀ {x y : G},
        (SimpleGraph.mulCayley W).Walk x y → x⁻¹ * y ∈ Subgroup.closure W := by
      intro x y w; induction w with
      | nil => rw [inv_mul_cancel]; exact one_mem _
      | @cons u v y huv _ ih =>
        rw [SimpleGraph.mulCayley_adj] at huv
        have huvW : u⁻¹ * v ∈ W := huv.2.elim id fun hvu ↦
          (hinv_mem _).mp ((by simp [mul_inv_rev] : (u⁻¹ * v)⁻¹ = v⁻¹ * u) ▸ hvu)
        exact (by group : u⁻¹ * y = (u⁻¹ * v) * (v⁻¹ * y)) ▸
          mul_mem (Subgroup.subset_closure huvW) ih
    rw [Subgroup.eq_top_iff']; intro x
    obtain ⟨w⟩ := hconn.preconnected 1 x; simpa using hwalk w
  · intro htop
    have hgen : ∀ {z : G}, z ∈ Subgroup.closure W →
        ∀ x : G, (SimpleGraph.mulCayley W).Reachable x (x * z) := by
      intro z hz; refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
      · intro s hs x
        by_cases hs1 : s = 1
        · subst hs1; rw [mul_one]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.mulCayley_adj]
          exact ⟨fun h ↦ hs1 (mul_left_cancel (h.symm.trans (mul_one x).symm)),
            Or.inl ((inv_mul_cancel_left x s).symm ▸ hs)⟩
      · intro x; rw [mul_one]
      · intro a b _ _ iha ihb x; rw [← mul_assoc]; exact (iha x).trans (ihb (x * a))
      · intro a _ iha x; have h := iha (x * a⁻¹); rw [inv_mul_cancel_right] at h; exact h.symm
    exact ⟨fun x y ↦ by
      have h := hgen (htop ▸ Subgroup.mem_top (x⁻¹ * y)) x; rwa [mul_inv_cancel_left] at h⟩

private noncomputable def liftCosetCayleyDigraphIso {G : Type*} [Group G] (H : Subgroup G)
    {S : Set G} (hSH : S ⊆ (H : Set G)) {V : Set H}
    (φ₀ : (Digraph.cayley H (Subtype.val ⁻¹' S)).Iso (Digraph.cayley H V)) :
    (Digraph.cayley G S).Iso (Digraph.cayley G (Subtype.val '' V)) := by
  let e := cosetProdEquiv H
  let Φ : G ≃ G := (e.trans ((Equiv.refl (G ⧸ H)).prodCongr φ₀.toEquiv)).trans e.symm
  have hsnd_diff {x y : G} (hcos : QuotientGroup.mk (s := H) x = QuotientGroup.mk (s := H) y) :
      ((e x).2 : G)⁻¹ * (e y).2 = x⁻¹ * y := by
    let rep : G := Quotient.out (QuotientGroup.mk (s := H) x)
    have hrep : Quotient.out (QuotientGroup.mk (s := H) y) = rep :=
      congrArg Quotient.out hcos.symm
    change (rep⁻¹ * x)⁻¹ * ((Quotient.out (QuotientGroup.mk (s := H) y))⁻¹ * y) = x⁻¹ * y
    rw [hrep, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc rep, mul_inv_cancel, one_mul]
  have hadj_sub {W : Set G} (hWH : W ⊆ (H : Set G)) (x y : G) :
      (Digraph.cayley G W).Adj x y ↔
        (e x).1 = (e y).1 ∧ (Digraph.cayley H (Subtype.val ⁻¹' W)).Adj (e x).2 (e y).2 := by
    change x⁻¹ * y ∈ W ↔ QuotientGroup.mk (s := H) x = QuotientGroup.mk (s := H) y ∧
      ((e x).2 : G)⁻¹ * (e y).2 ∈ W
    refine ⟨fun hxy ↦ ?_, fun ⟨hcos, hmem⟩ ↦ hsnd_diff hcos ▸ hmem⟩
    have hcos : QuotientGroup.mk (s := H) x = QuotientGroup.mk (s := H) y :=
      QuotientGroup.eq.mpr (hWH hxy)
    exact ⟨hcos, (hsnd_diff hcos).symm ▸ hxy⟩
  have hVH : (Subtype.val '' V : Set G) ⊆ (H : Set G) := by rintro _ ⟨v, _, rfl⟩; exact v.2
  have heΦ (z : G) : e (Φ z) = ((e z).1, φ₀ (e z).2) := e.apply_symm_apply ((e z).1, φ₀ (e z).2)
  refine { toEquiv := Φ, map_rel_iff' := fun {x y} ↦ ?_ }
  rw [hadj_sub hVH (Φ x) (Φ y), hadj_sub hSH x y, Set.preimage_image_eq V Subtype.val_injective,
    heΦ x, heΦ y]
  exact and_congr_right fun _ ↦ φ₀.map_rel_iff

/-- For any group `G` and self-inverse CI-digraph connection set `S⁻¹ = S`, the restriction
`Subtype.val ⁻¹' S` to `H := Subgroup.closure S` is a CI-digraph of `H`. -/
theorem isCIDigraph_closure_preimage_of_inv_eq_self {G : Type*} [Group G] {S : Set G}
    (hinv : S⁻¹ = S) (hCI : IsCIDigraph G S) :
    IsCIDigraph (Subgroup.closure S) (Subtype.val ⁻¹' S) := by
  let H := Subgroup.closure S; let S_H : Set H := Subtype.val ⁻¹' S
  have hS_H_inv : S_H⁻¹ = S_H := Set.ext fun h ↦ inv_mem_iff_of_inv_eq_self hinv h.1
  have hcl_S_H : Subgroup.closure S_H = ⊤ := by
    rw [Subgroup.eq_top_iff']; rintro ⟨g, hg⟩
    exact Subgroup.closure_induction
      (fun s hs ↦ Subgroup.subset_closure
        (show (⟨s, Subgroup.subset_closure hs⟩ : H) ∈ S_H from hs))
      (one_mem _) (fun _ _ _ _ ↦ mul_mem) (fun _ _ ↦ inv_mem) hg
  have hconn_S_H := (mulCayley_connected_iff_closure_eq_top hS_H_inv).mpr hcl_S_H
  intro V
  refine ⟨fun ⟨φ₀⟩ ↦ ?_, fun ⟨β, hβ⟩ ↦ ⟨(cayley_eq_cayley_iff _ _).mp hβ ▸
    mulAutCayleyDigraphIso β S_H⟩⟩
  obtain ⟨_, hV_inv, ⟨ψ₀⟩⟩ := cayleyDigraphIso_symm_and_mulCayley hS_H_inv φ₀
  have hconn_V : (SimpleGraph.mulCayley V).Connected := ⟨fun x y ↦ by
    obtain ⟨w⟩ := hconn_S_H.preconnected (ψ₀.symm x) (ψ₀.symm y)
    have hw := w.map ψ₀.toHom
    change (SimpleGraph.mulCayley V).Walk (ψ₀ (ψ₀.symm x)) (ψ₀ (ψ₀.symm y)) at hw
    rw [ψ₀.apply_symm_apply, ψ₀.apply_symm_apply] at hw; exact ⟨hw⟩⟩
  have hcl_V := (mulCayley_connected_iff_closure_eq_top hV_inv).mp hconn_V
  obtain ⟨α, hα_dig⟩ := (hCI (Subtype.val '' V)).mp
    ⟨liftCosetCayleyDigraphIso H Subgroup.subset_closure φ₀⟩
  have hα_set : α '' S = Subtype.val '' V := (cayley_eq_cayley_iff _ _).mp hα_dig
  have hH_le : H.map α.toMonoidHom = H := by
    apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap]; dsimp [H]; rw [Subgroup.closure_le]
      intro s hs; change α s ∈ H
      have : α s ∈ Subtype.val '' V := hα_set ▸ ⟨s, hs, rfl⟩
      rcases this with ⟨v, _, hv⟩; exact hv ▸ v.2
    · have hV_le : (Subgroup.closure V).map H.subtype ≤ H.map α.toMonoidHom := by
        rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        intro v hv
        have : (v : G) ∈ α '' S := hα_set.symm ▸ ⟨v, hv, rfl⟩
        rcases this with ⟨s, hs, hsv⟩
        exact ⟨s, Subgroup.subset_closure hs, hsv⟩
      rw [hcl_V] at hV_le
      intro g hg; exact hV_le ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩
  have hα_mem (h : H) : α h.1 ∈ H :=
    (SetLike.ext_iff.mp hH_le (α h.1)).mp ⟨h.1, h.2, rfl⟩
  have hα_symm_mem (h : H) : α.symm h.1 ∈ H := by
    have hmem : h.1 ∈ H.map α.toMonoidHom := (SetLike.ext_iff.mp hH_le h.1).mpr h.2
    rcases hmem with ⟨x, hx, hxh⟩
    change α x = h.1 at hxh
    have : α.symm h.1 = x := by rw [← hxh, α.symm_apply_apply]
    exact this ▸ hx
  let β : MulAut H :=
    { toFun := fun h ↦ ⟨α h.1, hα_mem h⟩, invFun := fun h ↦ ⟨α.symm h.1, hα_symm_mem h⟩
      left_inv := fun h ↦ Subtype.ext (α.symm_apply_apply h.1)
      right_inv := fun h ↦ Subtype.ext (α.apply_symm_apply h.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul α x.1 y.1) }
  refine ⟨β, (cayley_eq_cayley_iff _ _).mpr ?_⟩
  ext v; simp only [Set.mem_image]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    rcases (hα_set ▸ ⟨u.1, hu, rfl⟩ : α u.1 ∈ Subtype.val '' V) with ⟨w, hw, hw_eq⟩
    exact (Subtype.ext hw_eq : w = β u) ▸ hw
  · rcases (hα_set.symm ▸ ⟨v, hv, rfl⟩ : (v : G) ∈ α '' S) with ⟨s, hs, hsv⟩
    exact ⟨⟨s, Subgroup.subset_closure hs⟩, hs, Subtype.ext hsv⟩

/-- Disconnected component CI inheritance for self-inverse connection sets (`IsCIDigraph A S`). -/
theorem isCIDigraph_component_of_isCIDigraph_odd_symm {A : Type*} [CommGroup A]
    {S : Set A} (hinv : S⁻¹ = S) (hCI : IsCIDigraph A S) :
    IsCIDigraph (Subgroup.closure S) (Subtype.val ⁻¹' S) :=
  isCIDigraph_closure_preimage_of_inv_eq_self hinv hCI

end SelfInverseAndComponentCI

/-! ### 2. Constructive Recursive Solving-Set Builder for Odd-Order Cyclic Haar Graphs -/

section OddCyclicSolvingSet

local instance instIsCyclicQuotientGroup {G : Type*} [Group G] [IsCyclic G] (N : Subgroup G)
    [N.Normal] : IsCyclic (G ⧸ N) :=
  isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Canonical `1`-fixing CI-extension for `Digraph.cayley G S` inside `cayleyDigraphClass G`,
equal to `{1}` whenever `IsCIDigraph G S` holds and otherwise choosing one `1`-fixing permutation
per regular `G`-subgroup inside `objAutSubgroup (Digraph.cayley G S)`. -/
noncomputable def canonicalCayleyCIExtension (G : Type u) [Group G] (S : Set G) :
    Set (Equiv.Perm G) := by
  classical
  exact if IsCIDigraph G S then {1} else
    {1} ∪ {t | ∃ (P : Subgroup (Equiv.Perm G))
      (hP : ∃ δ : Equiv.Perm G,
        P = (leftRegSubgroup G).map (MulAut.conj δ⁻¹).toMonoidHom ∧
          P ≤ objAutSubgroup (Digraph.cayley G S)),
      t = (leftTrans (Classical.choose hP 1))⁻¹ * Classical.choose hP}

/-- Definitional unfolding of `canonicalCayleyCIExtension` when `IsCIDigraph G S` holds. -/
theorem canonicalCayleyCIExtension_eq_singleton_one_of_isCIDigraph {G : Type u} [Group G]
    {S : Set G} (hCI : IsCIDigraph G S) :
    canonicalCayleyCIExtension G S = {1} := by
  classical simp [canonicalCayleyCIExtension, hCI]

/-- `canonicalCayleyCIExtension G S` is a valid `IsCIExtensionObj` for `Digraph.cayley G S` inside
`cayleyDigraphClass G`. -/
theorem isCIExtensionObj_canonicalCayleyCIExtension (G : Type u) [Group G] (S : Set G) :
    IsCIExtensionObj G (cayleyDigraphClass G) (Digraph.cayley G S)
      (canonicalCayleyCIExtension G S) := by
  classical
  by_cases hCI : IsCIDigraph G S
  · rw [canonicalCayleyCIExtension_eq_singleton_one_of_isCIDigraph hCI,
      ← isCayleySolvingSetObj_mulAut_mul_iff_isCIExtensionObj _ _ (Set.mem_singleton 1)
        (by rintro _ rfl; rfl)]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨U, rfl⟩ _ hiso
      obtain ⟨α, hα⟩ := (hCI U).mp ((arePermIso_digraph_iff _ _).mp hiso)
      refine ⟨MulAut.toPerm G α, ⟨α, 1, Set.mem_singleton 1, (mul_one _).symm⟩, ?_⟩
      rw [perm_smul_digraph, permMapDigraph_mulAut_cayley, hα]
    · rintro _ ⟨α, _, rfl, rfl⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq]
      exact map_one α
    · intro α; exact ⟨α, 1, Set.mem_singleton 1, (mul_one _).symm⟩
  · have hdef : canonicalCayleyCIExtension G S =
        {1} ∪ {t | ∃ (P : Subgroup (Equiv.Perm G))
          (hP : ∃ δ : Equiv.Perm G,
            P = (leftRegSubgroup G).map (MulAut.conj δ⁻¹).toMonoidHom ∧
              P ≤ objAutSubgroup (Digraph.cayley G S)),
          t = (leftTrans (Classical.choose hP 1))⁻¹ * Classical.choose hP} := by
      dsimp [canonicalCayleyCIExtension]; exact ite_eq_right_iff.mpr fun h ↦ (hCI h).elim
    rw [hdef]
    refine ⟨Or.inl rfl, ?_, fun δ _ hsub ↦ ?_⟩
    · rintro t (rfl | ⟨P, hP, rfl⟩)
      · rfl
      · change (leftTrans (Classical.choose hP 1))⁻¹ (Classical.choose hP 1) = 1
        rw [leftTrans_inv_apply, inv_mul_cancel]
    · let P := (leftRegSubgroup G).map (MulAut.conj δ⁻¹).toMonoidHom
      have hP : ∃ δ' : Equiv.Perm G,
          P = (leftRegSubgroup G).map (MulAut.conj δ'⁻¹).toMonoidHom ∧
            P ≤ objAutSubgroup (Digraph.cayley G S) := ⟨δ, rfl, hsub⟩
      let δ₀ := Classical.choose hP
      have hδ₀ : P = (leftRegSubgroup G).map (MulAut.conj δ₀⁻¹).toMonoidHom :=
        (Classical.choose_spec hP).1
      let t : Equiv.Perm G := (leftTrans (δ₀ 1))⁻¹ * δ₀
      refine ⟨1, one_mem _, 1, t, Or.inr ⟨P, hP, rfl⟩, ?_⟩
      have h1mul : MulAut.toPerm G (1 : MulAut G) * t = t := one_mul t
      rw [mul_one, h1mul]
      change P = (leftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom
      rw [hδ₀]; ext σ
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, t,
        mul_inv_rev, inv_inv]
      exact ⟨by rintro ⟨τ, hτ, rfl⟩
                exact ⟨(leftTrans (δ₀ 1))⁻¹ * τ * leftTrans (δ₀ 1),
                  mul_mem (mul_mem (inv_mem ⟨δ₀ 1, rfl⟩) hτ) ⟨δ₀ 1, rfl⟩, by group⟩,
        by rintro ⟨τ, hτ, rfl⟩
           exact ⟨leftTrans (δ₀ 1) * τ * (leftTrans (δ₀ 1))⁻¹,
             mul_mem (mul_mem ⟨δ₀ 1, rfl⟩ hτ) (inv_mem ⟨δ₀ 1, rfl⟩), by group⟩⟩

/-- Pointed Haar coset-extension lift of `t : Equiv.Perm (ZMod 2 × (A ⧸ C))` via
`pointedCosetProdEquiv C`, preserving `B_0` and `B_1` and fixing both `(0, 1)` and `(1, 1)`
whenever `t` does. -/
noncomputable def pointedLiftHaarCosetPerm {A : Type*} [CommGroup A] (C : Subgroup A)
    (t : Equiv.Perm (ZMod 2 × (A ⧸ C))) : Equiv.Perm (ZMod 2 × A) :=
  let e : ZMod 2 × A ≃ (ZMod 2 × (A ⧸ C)) × C :=
    { toFun := fun p ↦
        ((p.1, (pointedCosetProdEquiv C p.2).1), (pointedCosetProdEquiv C p.2).2)
      invFun := fun q ↦ (q.1.1, (pointedCosetProdEquiv C).symm (q.1.2, q.2))
      left_inv := fun ⟨_, a⟩ ↦ Prod.ext rfl ((pointedCosetProdEquiv C).symm_apply_apply a)
      right_inv := fun ⟨⟨_, q⟩, c⟩ ↦ by
        dsimp only; rw [(pointedCosetProdEquiv C).apply_symm_apply (q, c)] }
  (e.trans (t.prodCongr (Equiv.refl C))).trans e.symm

/-- `pointedLiftHaarCosetPerm C t` is a Haar coset extension of `t`. -/
theorem isHaarCosetExtension_pointedLiftHaarCosetPerm {A : Type*} [CommGroup A] (C : Subgroup A)
    (t : Equiv.Perm (ZMod 2 × (A ⧸ C))) :
    IsHaarCosetExtension C t (pointedLiftHaarCosetPerm C t) := by
  intro i a; set q := t (i, QuotientGroup.mk' C a)
  change (q.1, QuotientGroup.mk' C
    ((pointedCosetProdEquiv C).symm (q.2, (pointedCosetProdEquiv C a).2))) = q
  exact Prod.ext rfl (congrArg Prod.fst ((pointedCosetProdEquiv C).apply_symm_apply
    (q.2, (pointedCosetProdEquiv C a).2)))

/-- `pointedLiftHaarCosetPerm C 1 = 1`. -/
@[simp]
theorem pointedLiftHaarCosetPerm_one {A : Type*} [CommGroup A] (C : Subgroup A) :
    pointedLiftHaarCosetPerm C (1 : Equiv.Perm (ZMod 2 × (A ⧸ C))) = 1 := by
  ext ⟨i, a⟩; exacts [rfl, (pointedCosetProdEquiv C).symm_apply_apply a]

/-- First-coordinate preservation of `pointedLiftHaarCosetPerm C t`. -/
theorem pointedLiftHaarCosetPerm_fst {A : Type*} [CommGroup A] (C : Subgroup A)
    {t : Equiv.Perm (ZMod 2 × (A ⧸ C))} (ht : ∀ q, (t q).1 = q.1) (p : ZMod 2 × A) :
    (pointedLiftHaarCosetPerm C t p).1 = p.1 :=
  ht (p.1, (pointedCosetProdEquiv C p.2).1)

/-- If `t (i, 1) = (i, 1)`, then `pointedLiftHaarCosetPerm C t (i, 1) = (i, 1)`. -/
theorem pointedLiftHaarCosetPerm_apply_one {A : Type*} [CommGroup A] (C : Subgroup A)
    {t : Equiv.Perm (ZMod 2 × (A ⧸ C))} (i : ZMod 2) (ht : t (i, 1) = (i, 1)) :
    pointedLiftHaarCosetPerm C t (i, 1) = (i, 1) := by
  change ((t (i, (pointedCosetProdEquiv C 1).1)).1,
    (pointedCosetProdEquiv C).symm
      ((t (i, (pointedCosetProdEquiv C 1).1)).2, (pointedCosetProdEquiv C 1).2)) = (i, 1)
  rw [pointedCosetProdEquiv_one]
  change ((t (i, 1)).1, (pointedCosetProdEquiv C).symm ((t (i, 1)).2, 1)) = (i, 1)
  rw [ht]; exact Prod.ext rfl (pointedCosetProdEquiv_symm_one C 1)

private lemma permMapGraph_eq_of_isHaarCosetExtension {A : Type*} [CommGroup A] (S : Set A)
    {t : Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S))}
    {tA₁ tA₂ : Equiv.Perm (ZMod 2 × A)}
    (h₁ : IsHaarCosetExtension (cayleyTwinSubgroup A S) t tA₁)
    (h₂ : IsHaarCosetExtension (cayleyTwinSubgroup A S) t tA₂) :
    permMapGraph tA₁ (haarGraph A S) = permMapGraph tA₂ (haarGraph A S) := by
  let C := cayleyTwinSubgroup A S
  have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S C).mp (le_refl C)
  have hadj_quot (p q : ZMod 2 × A) :
      (haarGraph A S).Adj p q ↔ (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).Adj
        (p.1, QuotientGroup.mk' C p.2) (q.1, QuotientGroup.mk' C q.2) := by
    rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
    · rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one, ← map_inv, ← map_mul]
      exact (Set.ext_iff.mp hsat (x⁻¹ * y)).symm
    · rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero, ← map_inv, ← map_mul]
      exact (Set.ext_iff.mp hsat (y⁻¹ * x)).symm
    · exact iff_of_false (haarGraph_not_adj_same _ 1 _ _) (haarGraph_not_adj_same _ 1 _ _)
  have hproj {tA : Equiv.Perm (ZMod 2 × A)} (h : IsHaarCosetExtension C t tA) (u : ZMod 2 × A) :
      ((tA.symm u).1, QuotientGroup.mk' C (tA.symm u).2) =
        t.symm (u.1, QuotientGroup.mk' C u.2) :=
    t.injective (by
      rw [t.apply_symm_apply, ← h (tA.symm u).1 (tA.symm u).2, Prod.mk.eta, tA.apply_symm_apply])
  ext u v; rw [permMapGraph_adj, permMapGraph_adj, hadj_quot, hadj_quot]
  change (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).Adj
      ((tA₁.symm u).1, QuotientGroup.mk' C (tA₁.symm u).2)
      ((tA₁.symm v).1, QuotientGroup.mk' C (tA₁.symm v).2) ↔
    (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).Adj
      ((tA₂.symm u).1, QuotientGroup.mk' C (tA₂.symm u).2)
      ((tA₂.symm v).1, QuotientGroup.mk' C (tA₂.symm v).2)
  rw [hproj h₁ u, hproj h₁ v, hproj h₂ u, hproj h₂ v]

private theorem case2_sylow_isABCIExtensionHaarGraph_pointed {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {S : Set A} (hS : S.Nonempty)
    {T_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)))}
    (hExt : IsABCIExtensionHaarGraph (A ⧸ cayleyTwinSubgroup A S)
      (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S) T_D)
    (hTfix0 : ∀ t ∈ T_D, t (0, 1) = (0, 1)) :
    let C := cayleyTwinSubgroup A S
    IsABCIExtensionHaarGraph A S (pointedLiftHaarCosetPerm C '' T_D) ∧
      IsHaarGraphSolvingSet A S (haarIsoSet A * (pointedLiftHaarCosetPerm C '' T_D)) := by
  intro C
  obtain ⟨hExtL, _⟩ := case2_sylow_isABCIExtensionHaarGraph hA hS hExt
  have hfixL : ∀ σ ∈ liftHaarCosetPerm C '' T_D, σ (0, 1) = (0, 1) := by
    rintro _ ⟨t, ht, rfl⟩; exact liftHaarCosetPerm_apply_zero_one C (hTfix0 t ht)
  have h1L : (1 : Equiv.Perm (ZMod 2 × A)) ∈ liftHaarCosetPerm C '' T_D :=
    ⟨1, hExt.1, liftHaarCosetPerm_one C⟩
  have hSolL :=
    (isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph A S h1L hfixL).mpr hExtL
  have h1P : (1 : Equiv.Perm (ZMod 2 × A)) ∈ pointedLiftHaarCosetPerm C '' T_D :=
    ⟨1, hExt.1, pointedLiftHaarCosetPerm_one C⟩
  have hfixP : ∀ σ ∈ pointedLiftHaarCosetPerm C '' T_D, σ (0, 1) = (0, 1) := by
    rintro _ ⟨t, ht, rfl⟩; exact pointedLiftHaarCosetPerm_apply_one C 0 (hTfix0 t ht)
  have hSolP :
      IsHaarGraphSolvingSet A S (haarIsoSet A * (pointedLiftHaarCosetPerm C '' T_D)) := by
    rw [isHaarGraphSolvingSet_iff] at hSolL ⊢
    refine ⟨fun S' hiso ↦ ?_, ?_, fun ψ hψ ↦ ⟨ψ, hψ, 1, h1P, mul_one ψ⟩⟩
    · obtain ⟨_, ⟨ψ, hψ, _, ⟨t, ht, rfl⟩, rfl⟩, hmap⟩ := hSolL.1 S' hiso
      refine ⟨ψ * pointedLiftHaarCosetPerm C t,
        ⟨ψ, hψ, pointedLiftHaarCosetPerm C t, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
      rw [permMapGraph_mul, permMapGraph_eq_of_isHaarCosetExtension S
        (isHaarCosetExtension_pointedLiftHaarCosetPerm C t)
        (isHaarCosetExtension_liftHaarCosetPerm C t), ← permMapGraph_mul, hmap]
    · rintro _ ⟨ψ, hψ, σ, hσ, rfl⟩ h0
      have hmul0 : (ψ * σ) (0, 1) = ψ (0, 1) := by
        change ψ (σ (0, 1)) = ψ (0, 1); rw [hfixP σ hσ]
      rw [hmul0] at h0 ⊢; exact haarIsoSet_apply_zero_one_mem_haarPart_zero hψ h0
  exact
    ⟨(isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph A S h1P hfixP).mp hSolP, hSolP⟩

/-- Every proper subgroup `H < ⊤` of a finite group `G` has strictly smaller `Nat.card`. -/
theorem card_subgroup_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hlt : H < ⊤) : Nat.card H < Nat.card G := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hgt1 : 1 < Nat.card (G ⧸ H) := by
    by_contra hle
    have hsub : Subsingleton (G ⧸ H) := Finite.card_le_one_iff_subsingleton.mp (not_lt.mp hle)
    refine hlt.ne ((Subgroup.eq_top_iff' H).mpr fun g ↦ ?_)
    simpa [QuotientGroup.eq] using (hsub.elim (g : G ⧸ H) ((1 : G) : G ⧸ H)).symm
  calc Nat.card H = 1 * Nat.card H := (one_mul _).symm
    _ < Nat.card (G ⧸ H) * Nat.card H := Nat.mul_lt_mul_of_pos_right hgt1 Nat.card_pos
    _ = Nat.card G := hmul.symm

/-- Quotienting a finite abelian group `A` by a nontrivial subgroup `⊥ < C` strictly decreases
`Nat.card`. -/
theorem card_quotient_lt_of_bot_lt {A : Type*} [CommGroup A] [Finite A] {C : Subgroup A}
    (hlt : ⊥ < C) : Nat.card (A ⧸ C) < Nat.card A := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup C
  have hgt1 : 1 < Nat.card C := by
    obtain ⟨c, hcC, hc1⟩ : ∃ c ∈ C, c ≠ 1 := by
      by_contra hall; push Not at hall
      exact hlt.ne (eq_bot_iff.mpr fun x hx ↦ hall x hx).symm
    let _ : Nontrivial C := ⟨⟨1, ⟨c, hcC⟩, fun h ↦ hc1 (congrArg Subtype.val h).symm⟩⟩
    exact Finite.one_lt_card
  calc Nat.card (A ⧸ C) = Nat.card (A ⧸ C) * 1 := (mul_one _).symm
    _ < Nat.card (A ⧸ C) * Nat.card C := Nat.mul_lt_mul_of_pos_left hgt1 Nat.card_pos
    _ = Nat.card A := hmul.symm

/-- Fuel-bounded auxiliary recursion underlying `oddCyclicHaarABCIExtensionFrom`. -/
noncomputable def oddCyclicHaarABCIExtensionFuel
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B)) :
    ∀ (n : ℕ) (A : Type u) [CommGroup A] [Finite A] [IsCyclic A],
      Odd (Nat.card A) → ∀ (S : Set A), S⁻¹ = S → Nat.card A ≤ n →
        Set (Equiv.Perm (ZMod 2 × A))
  | 0, _, _, _, _, hodd, _, _, hcard =>
      False.elim (Nat.not_odd_zero (Nat.le_zero.mp hcard ▸ hodd))
  | n + 1, A, _, _, _, hodd, S, hinv, hcard => by
      classical
      exact
        if hS : S.Nonempty then
          if hconn : (haarGraph A S).Connected then
            if htwin : ⊥ < cayleyTwinSubgroup A S then
              let C := cayleyTwinSubgroup A S
              pointedLiftHaarCosetPerm C ''
                oddCyclicHaarABCIExtensionFuel cayleyExt n (A ⧸ C)
                  ((Nat.odd_mul.mp (Subgroup.card_eq_card_quotient_mul_card_subgroup C ▸ hodd)).1)
                  (QuotientGroup.mk' C '' S) (inv_image_quotientGroup_of_inv_eq_self C hinv)
                  (Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_quotient_lt_of_bot_lt htwin) hcard))
            else
              {1} ∪ (haarLiftPerm '' cayleyExt A hodd S hinv)
          else
            let H := Subgroup.closure S
            liftComponentPermToHaar H ''
              oddCyclicHaarABCIExtensionFuel cayleyExt n H
                (Odd.of_dvd_nat hodd H.card_subgroup_dvd_card) (Subtype.val ⁻¹' S)
                (Set.ext fun h ↦ by simpa [Set.mem_inv] using Set.ext_iff.mp hinv h.1)
                (Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_subgroup_lt_of_lt_top
                  (disconnected_odd_symm_haarGraph_subset_proper_subgroup hodd hS hinv hconn).1)
                  hcard))
        else
          {1}

private lemma oddCyclicHaarABCIExtensionFuel_irrel
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B)) :
    ∀ (n₁ n₂ : ℕ) (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
      (hodd : Odd (Nat.card A)) (S : Set A) (hinv : S⁻¹ = S)
      (h₁ : Nat.card A ≤ n₁) (h₂ : Nat.card A ≤ n₂),
      oddCyclicHaarABCIExtensionFuel cayleyExt n₁ A hodd S hinv h₁ =
        oddCyclicHaarABCIExtensionFuel cayleyExt n₂ A hodd S hinv h₂ := by
  classical
  intro n₁; induction n₁ with
  | zero =>
    intro _ _ _ _ _ hodd _ _ h₁ _
    exact False.elim (Nat.not_odd_zero (Nat.le_zero.mp h₁ ▸ hodd))
  | succ m₁ ih =>
    intro n₂ A _ _ _ hodd S hinv h₁ h₂
    cases n₂ with
    | zero => exact False.elim (Nat.not_odd_zero (Nat.le_zero.mp h₂ ▸ hodd))
    | succ m₂ =>
      simp only [oddCyclicHaarABCIExtensionFuel]
      split_ifs
      · exact congrArg _ (ih m₂ _ _ _ _ _ _)
      · rfl
      · exact congrArg _ (ih m₂ _ _ _ _ _ _)
      · rfl

/-- Parametric recursive ABCI-extension builder for Haar graphs of finite odd-order cyclic groups
with self-inverse connection sets `S⁻¹ = S`. -/
noncomputable def oddCyclicHaarABCIExtensionFrom
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B))
    (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) (S : Set A) (hinv : S⁻¹ = S) :
    Set (Equiv.Perm (ZMod 2 × A)) :=
  oddCyclicHaarABCIExtensionFuel cayleyExt (Nat.card A) A hodd S hinv (le_refl _)

/-- Definitional unfolding of `oddCyclicHaarABCIExtensionFrom`. -/
lemma oddCyclicHaarABCIExtensionFrom_def
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B))
    (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) (S : Set A) (hinv : S⁻¹ = S) :
    oddCyclicHaarABCIExtensionFrom cayleyExt A hodd S hinv =
      oddCyclicHaarABCIExtensionFuel cayleyExt (Nat.card A) A hodd S hinv (le_refl _) := rfl

private lemma haarGraph_nonempty_of_connected {G : Type*} [Group G] {S : Set G}
    (hconn : (haarGraph G S).Connected) : S.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
  obtain ⟨w⟩ := hconn.preconnected (0, 1) (1, 1)
  cases w with
  | cons hadj _ => rw [haarGraph_empty] at hadj; exact hadj

private lemma oddCyclicHaarABCIExtensionFrom_succ_eq
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B))
    (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) (S : Set A) (hinv : S⁻¹ = S) :
    oddCyclicHaarABCIExtensionFrom cayleyExt A hodd S hinv =
      @dite (Set (Equiv.Perm (ZMod 2 × A))) S.Nonempty (Classical.propDecidable _)
        (fun _ ↦ @dite (Set (Equiv.Perm (ZMod 2 × A))) (haarGraph A S).Connected
          (Classical.propDecidable _)
          (fun _ ↦ @dite (Set (Equiv.Perm (ZMod 2 × A))) (⊥ < cayleyTwinSubgroup A S)
            (Classical.propDecidable _)
            (fun _ ↦ pointedLiftHaarCosetPerm (cayleyTwinSubgroup A S) ''
              oddCyclicHaarABCIExtensionFrom cayleyExt (A ⧸ cayleyTwinSubgroup A S)
                ((Nat.odd_mul.mp (Subgroup.card_eq_card_quotient_mul_card_subgroup
                  (cayleyTwinSubgroup A S) ▸ hodd)).1)
                (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)
                (inv_image_quotientGroup_of_inv_eq_self (cayleyTwinSubgroup A S) hinv))
            (fun _ ↦ {1} ∪ (haarLiftPerm '' cayleyExt A hodd S hinv)))
          (fun _ ↦ liftComponentPermToHaar (Subgroup.closure S) ''
            oddCyclicHaarABCIExtensionFrom cayleyExt (Subgroup.closure S)
              (Odd.of_dvd_nat hodd (Subgroup.closure S).card_subgroup_dvd_card)
              (Subtype.val ⁻¹' S)
              (Set.ext fun h ↦ inv_mem_iff_of_inv_eq_self hinv h.1)))
        (fun _ ↦ {1}) := by
  rw [oddCyclicHaarABCIExtensionFrom_def,
    oddCyclicHaarABCIExtensionFuel_irrel cayleyExt (Nat.card A) (Nat.card A + 1) A hodd S hinv
      (le_refl _) (Nat.le_succ _)]
  dsimp only [oddCyclicHaarABCIExtensionFuel]
  split_ifs
  · exact congrArg _ (oddCyclicHaarABCIExtensionFuel_irrel cayleyExt _ _ _ _ _ _ _ (le_refl _))
  · rfl
  · exact congrArg _ (oddCyclicHaarABCIExtensionFuel_irrel cayleyExt _ _ _ _ _ _ _ (le_refl _))
  · rfl

/-- Empty-set base case of `oddCyclicHaarABCIExtensionFrom`. -/
@[simp]
theorem oddCyclicHaarABCIExtensionFrom_empty
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B))
    (A : Type u) [CommGroup A] [Finite A] [IsCyclic A] (hodd : Odd (Nat.card A)) :
    oddCyclicHaarABCIExtensionFrom cayleyExt A hodd (∅ : Set A) Set.inv_empty = {1} :=
  (oddCyclicHaarABCIExtensionFrom_succ_eq cayleyExt A hodd ∅ Set.inv_empty).trans
    (dite_eq_right_of_eq_false (eq_false Set.not_nonempty_empty))

/-- Disconnected recursive step of `oddCyclicHaarABCIExtensionFrom`. -/
theorem oddCyclicHaarABCIExtensionFrom_disconnected
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B))
    (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S)
    (hS : S.Nonempty) (hdisc : ¬ (haarGraph A S).Connected) :
    oddCyclicHaarABCIExtensionFrom cayleyExt A hodd S hinv =
      liftComponentPermToHaar (Subgroup.closure S) ''
        oddCyclicHaarABCIExtensionFrom cayleyExt (Subgroup.closure S)
          (Odd.of_dvd_nat hodd (Subgroup.closure S).card_subgroup_dvd_card) (Subtype.val ⁻¹' S)
          (Set.ext fun h ↦ by simpa [Set.mem_inv] using Set.ext_iff.mp hinv h.1) := by
  rw [oddCyclicHaarABCIExtensionFrom_succ_eq,
    dite_eq_left_of_eq_true (eq_true hS), dite_eq_right_of_eq_false (eq_false hdisc)]

/-- Connected nontrivial-twin recursive step of `oddCyclicHaarABCIExtensionFrom`. -/
theorem oddCyclicHaarABCIExtensionFrom_twin
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B))
    (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S)
    (hconn : (haarGraph A S).Connected) (htwin : ⊥ < cayleyTwinSubgroup A S) :
    let C := cayleyTwinSubgroup A S
    oddCyclicHaarABCIExtensionFrom cayleyExt A hodd S hinv =
      pointedLiftHaarCosetPerm C ''
        oddCyclicHaarABCIExtensionFrom cayleyExt (A ⧸ C)
          ((Nat.odd_mul.mp (Subgroup.card_eq_card_quotient_mul_card_subgroup C ▸ hodd)).1)
          (QuotientGroup.mk' C '' S) (inv_image_quotientGroup_of_inv_eq_self C hinv) := by
  have hS := haarGraph_nonempty_of_connected hconn
  rw [oddCyclicHaarABCIExtensionFrom_succ_eq, dite_eq_left_of_eq_true (eq_true hS),
    dite_eq_left_of_eq_true (eq_true hconn), dite_eq_left_of_eq_true (eq_true htwin)]

/-- Connected twin-free leaf case of `oddCyclicHaarABCIExtensionFrom`. -/
theorem oddCyclicHaarABCIExtensionFrom_twinFree
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B))
    (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S)
    (hconn : (haarGraph A S).Connected) (htf : cayleyTwinSubgroup A S = ⊥) :
    oddCyclicHaarABCIExtensionFrom cayleyExt A hodd S hinv =
      {1} ∪ (haarLiftPerm '' cayleyExt A hodd S hinv) := by
  have hS := haarGraph_nonempty_of_connected hconn
  have hnot_lt : ¬ ⊥ < cayleyTwinSubgroup A S := by rw [htf]; exact lt_irrefl ⊥
  rw [oddCyclicHaarABCIExtensionFrom_succ_eq, dite_eq_left_of_eq_true (eq_true hS),
    dite_eq_left_of_eq_true (eq_true hconn), dite_eq_right_of_eq_false (eq_false hnot_lt)]


private lemma connected_haarGraph_quotient_of_connected {A : Type*} [CommGroup A] (C : Subgroup A)
    {S : Set A} (hconn : (haarGraph A S).Connected) :
    (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).Connected := by
  let π := QuotientGroup.mk' C
  have hwalk : ∀ {p q : ZMod 2 × A}, (haarGraph A S).Walk p q →
      (haarGraph (A ⧸ C) (π '' S)).Reachable (p.1, π p.2) (q.1, π q.2) := by
    intro p q w; induction w with
    | nil => rfl
    | @cons u v q hadj _ ih =>
      refine (SimpleGraph.Adj.reachable ?_).trans ih
      rcases hadj with ⟨hu, hv, huv⟩ | ⟨hu, hv, hvu⟩
      · exact Or.inl ⟨hu, hv, by rw [← map_inv, ← map_mul]; exact ⟨_, huv, rfl⟩⟩
      · exact Or.inr ⟨hu, hv, by rw [← map_inv, ← map_mul]; exact ⟨_, hvu, rfl⟩⟩
  refine ⟨fun ⟨i, q₁⟩ ⟨j, q₂⟩ ↦ ?_⟩
  obtain ⟨a₁, rfl⟩ := QuotientGroup.mk'_surjective C q₁
  obtain ⟨a₂, rfl⟩ := QuotientGroup.mk'_surjective C q₂
  obtain ⟨w⟩ := hconn.preconnected (i, a₁) (j, a₂); exact hwalk w

private lemma mul_singleton_one_eq_self {G : Type*} [Group G] (S : Set G) :
    S * ({1} : Set G) = S := by ext x; simp

/-- **Functorial Correctness of `oddCyclicHaarABCIExtensionFrom`**: if `cayleyExt` supplies a
valid `IsCIExtensionObj` on every connected twin-free symmetric Cayley digraph of a finite
odd-order cyclic group, then `T := oddCyclicHaarABCIExtensionFrom cayleyExt A hodd S hinv`
satisfies `IsABCIExtensionHaarGraph A S T` and `IsHaarGraphSolvingSet A S (haarIsoSet A * T)`, and
every `σ ∈ T` preserves `B_0` and `B_1` (`∀ p, (σ p).1 = p.1`) and fixes both `(0, 1)` and
`(1, 1)`. -/
theorem odd_cyclic_symm_haarGraph_solvingSet_of_cayleyExt
    (cayleyExt : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B],
      Odd (Nat.card B) → ∀ U : Set B, U⁻¹ = U → Set (Equiv.Perm B))
    (hcay : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B]
      (hB : Odd (Nat.card B)) (U : Set B) (hU : U⁻¹ = U),
      (haarGraph B U).Connected → (Digraph.cayley B U).IsTwinFree →
        IsCIExtensionObj B (cayleyDigraphClass B) (Digraph.cayley B U) (cayleyExt B hB U hU))
    (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S) :
    let T := oddCyclicHaarABCIExtensionFrom cayleyExt A hodd S hinv
    IsABCIExtensionHaarGraph A S T ∧
      IsHaarGraphSolvingSet A S (haarIsoSet A * T) ∧
      (∀ σ ∈ T, (∀ p : ZMod 2 × A, (σ p).1 = p.1) ∧ σ (0, 1) = (0, 1) ∧ σ (1, 1) = (1, 1)) := by
  suffices hfuel : ∀ (n : ℕ) (B : Type u) [CommGroup B] [Finite B] [IsCyclic B]
      (hB : Odd (Nat.card B)) (U : Set B) (hU : U⁻¹ = U), Nat.card B ≤ n →
      let T := oddCyclicHaarABCIExtensionFrom cayleyExt B hB U hU
      IsABCIExtensionHaarGraph B U T ∧
        IsHaarGraphSolvingSet B U (haarIsoSet B * T) ∧
        (∀ σ ∈ T, (∀ p : ZMod 2 × B, (σ p).1 = p.1) ∧ σ (0, 1) = (0, 1) ∧ σ (1, 1) = (1, 1)) from
    hfuel (Nat.card A) A hodd S hinv (le_refl _)
  intro n; induction n with
  | zero =>
    intro B _ _ _ hB _ _ hle
    exact False.elim (Nat.not_odd_zero (Nat.le_zero.mp hle ▸ hB))
  | succ m ih =>
    intro B _ _ _ hB U hU hle
    by_cases hUne : U.Nonempty
    · by_cases hconn : (haarGraph B U).Connected
      · by_cases htwin : ⊥ < cayleyTwinSubgroup B U
        · let C := cayleyTwinSubgroup B U
          have hBQ : Odd (Nat.card (B ⧸ C)) :=
            (Nat.odd_mul.mp (Subgroup.card_eq_card_quotient_mul_card_subgroup C ▸ hB)).1
          have hUQ := inv_image_quotientGroup_of_inv_eq_self C hU
          have hltQ := Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_quotient_lt_of_bot_lt htwin) hle)
          obtain ⟨hExtQ, _, hnormQ⟩ := ih (B ⧸ C) hBQ (QuotientGroup.mk' C '' U) hUQ hltQ
          obtain ⟨hExtB, hSolB⟩ := case2_sylow_isABCIExtensionHaarGraph_pointed
            isElementaryAbelianOrCyclicSylow_of_isCyclic hUne hExtQ fun t ht ↦ (hnormQ t ht).2.1
          dsimp only; rw [oddCyclicHaarABCIExtensionFrom_twin cayleyExt B hB hU hconn htwin]
          refine ⟨hExtB, hSolB, ?_⟩
          rintro _ ⟨t, ht, rfl⟩; obtain ⟨hfst_t, h01_t, h11_t⟩ := hnormQ t ht
          exact ⟨pointedLiftHaarCosetPerm_fst C hfst_t,
            pointedLiftHaarCosetPerm_apply_one C 0 h01_t,
            pointedLiftHaarCosetPerm_apply_one C 1 h11_t⟩
        · have hbot : cayleyTwinSubgroup B U = ⊥ := by
            by_contra hne; exact htwin (bot_lt_iff_ne_bot.mpr hne)
          have htf := (isTwinFree_cayley_iff_cayleyTwinSubgroup_eq_bot U).mpr hbot
          have hCIExt := hcay B hB U hU hconn htf
          have hsemi : IsCayleySemidirectAut B (U * {1}) := by
            rw [mul_singleton_one_eq_self]
            exact (odd_symm_connected_twinFree_isCayleySemidirectAut hB hU hconn htf).2
          have hCIExt1 : IsCIExtensionObj B (cayleyDigraphClass B)
              (Digraph.cayley B (U * {1})) (cayleyExt B hB U hU) := by
            rwa [mul_singleton_one_eq_self]
          obtain ⟨hExt3, _, hSol3⟩ := case3_isABCIExtensionHaarGraph U 1 hsemi hCIExt1
          have hcase3_eq : case3ABCIExtension B 1 (cayleyExt B hB U hU) =
              {1} ∪ (haarLiftPerm '' cayleyExt B hB U hU) := by
            ext σ; simp [case3ABCIExtension_def, eq_comm]
          rw [hcase3_eq] at hExt3 hSol3
          dsimp only; rw [oddCyclicHaarABCIExtensionFrom_twinFree cayleyExt B hB hU hconn hbot]
          refine ⟨hExt3, hSol3, ?_⟩
          rintro σ (rfl | ⟨t, ht, rfl⟩)
          · exact ⟨fun _ ↦ rfl, rfl, rfl⟩
          · have ht1 : t 1 = 1 := hCIExt.2.1 t ht
            exact ⟨fun ⟨_, _⟩ ↦ rfl, by rw [haarLiftPerm_apply, ht1],
              by rw [haarLiftPerm_apply, ht1]⟩
      · let H := Subgroup.closure U
        have hBH : Odd (Nat.card H) := Odd.of_dvd_nat hB H.card_subgroup_dvd_card
        have hUH : (Subtype.val ⁻¹' U : Set H)⁻¹ = Subtype.val ⁻¹' U :=
          Set.ext fun h ↦ inv_mem_iff_of_inv_eq_self hU h.1
        obtain ⟨hlt_top, _, hreach1⟩ :=
          disconnected_odd_symm_haarGraph_subset_proper_subgroup hB hUne hU hconn
        have hltH := Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_subgroup_lt_of_lt_top hlt_top) hle)
        obtain ⟨hExtH, _, hnormH⟩ := ih H hBH (Subtype.val ⁻¹' U) hUH hltH
        have ha1 : (haarGraph B U).Reachable (0, 1) (1, (1 : B)⁻¹) := by simpa using hreach1
        have hH_eq : H = Subgroup.closure ((U * {1}) * (U * {1})⁻¹) := by
          rw [mul_singleton_one_eq_self, subgroup_closure_mul_inv_eq_closure_of_odd_symm hB hU]
        have hExtH' : IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' (U * {1}))
            (oddCyclicHaarABCIExtensionFrom cayleyExt H hBH (Subtype.val ⁻¹' U) hUH) := by
          rwa [mul_singleton_one_eq_self]
        obtain ⟨hExt1, _⟩ := disconnected_sylow_isABCIExtensionHaarGraph
          isElementaryAbelianOrCyclicSylow_of_isCyclic hUne hconn ha1 hH_eq hExtH'
        have h1_lift : (1 : Equiv.Perm (ZMod 2 × B)) ∈ case1SylowABCIExtension B H 1
            (oddCyclicHaarABCIExtensionFrom cayleyExt H hBH (Subtype.val ⁻¹' U) hUH) :=
          Or.inl rfl
        have hfix_lift : ∀ σ ∈ case1SylowABCIExtension B H 1
            (oddCyclicHaarABCIExtensionFrom cayleyExt H hBH (Subtype.val ⁻¹' U) hUH),
            σ (0, 1) = (0, 1) := by
          rintro σ (rfl | ⟨t, ht, rfl⟩)
          · rfl
          · rw [haarRightUpper_one, inv_one, mul_one]
            exact liftComponentPermToHaar_fix_zero_one H (hnormH t ht).2.1
        have hSol1 := (isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph B U h1_lift
          hfix_lift).mpr hExt1
        have hcase1_eq : case1SylowABCIExtension B H 1
            (oddCyclicHaarABCIExtensionFrom cayleyExt H hBH (Subtype.val ⁻¹' U) hUH) =
            liftComponentPermToHaar H ''
              oddCyclicHaarABCIExtensionFrom cayleyExt H hBH (Subtype.val ⁻¹' U) hUH := by
          ext σ
          simp only [case1SylowABCIExtension_def, haarRightUpper_one, inv_one, mul_one,
            Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_image]
          refine ⟨?_, fun ⟨t, ht, hσ⟩ ↦ Or.inr ⟨t, ht, hσ.symm⟩⟩
          rintro (rfl | ⟨t, ht, rfl⟩)
          · exact ⟨1, hExtH.1, liftComponentPermToHaar_one H⟩
          · exact ⟨t, ht, rfl⟩
        rw [hcase1_eq] at hExt1 hSol1
        dsimp only; rw [oddCyclicHaarABCIExtensionFrom_disconnected cayleyExt B hB hU hUne hconn]
        refine ⟨hExt1, hSol1, ?_⟩
        rintro _ ⟨s, hs, rfl⟩; obtain ⟨hfst_s, h01_s, h11_s⟩ := hnormH s hs
        refine ⟨fun p ↦ hfst_s (p.1, (pointedCosetProdEquiv H p.2).2),
          liftComponentPermToHaar_fix_zero_one H h01_s, ?_⟩
        have h11 := liftComponentPermToHaar_apply_coe H s 1 1; rwa [h11_s] at h11
    · have hU_emp : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
      subst hU_emp
      have hSol0 : IsHaarGraphSolvingSet B ∅ (haarIsoSet B * ({1} : Set _)) := by
        rw [mul_singleton_one_eq_self]
        exact (isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet B ∅).mp (isABCIGraph_empty B)
      have hExt0 : IsABCIExtensionHaarGraph B ∅ {1} :=
        (isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph B ∅ (Set.mem_singleton 1)
          (by rintro _ rfl; rfl)).mp hSol0
      dsimp only
      have hU_eq : hU = Set.inv_empty := Subsingleton.elim _ _
      rw [hU_eq, oddCyclicHaarABCIExtensionFrom_empty]
      refine ⟨hExt0, hSol0, ?_⟩
      rintro _ rfl; exact ⟨fun _ ↦ rfl, rfl, rfl⟩

/-- Canonical recursive ABCI-extension for `haarGraph A S` when `A` is a finite odd-order cyclic
group and `S⁻¹ = S`. -/
noncomputable def oddCyclicHaarABCIExtension (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) (S : Set A) (hinv : S⁻¹ = S) : Set (Equiv.Perm (ZMod 2 × A)) :=
  oddCyclicHaarABCIExtensionFrom (fun B _ _ _ _ U _ ↦ canonicalCayleyCIExtension B U)
    A hodd S hinv

/-- Definitional unfolding of `oddCyclicHaarABCIExtension`. -/
lemma oddCyclicHaarABCIExtension_def (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) (S : Set A) (hinv : S⁻¹ = S) :
    oddCyclicHaarABCIExtension A hodd S hinv =
      oddCyclicHaarABCIExtensionFrom (fun B _ _ _ _ U _ ↦ canonicalCayleyCIExtension B U)
        A hodd S hinv := rfl

/-- Canonical solving set `haarIsoSet A * oddCyclicHaarABCIExtension A hodd S hinv` for
`haarGraph A S` when `A` is a finite odd-order cyclic group and `S⁻¹ = S`. -/
noncomputable def oddCyclicHaarSolvingSet (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) (S : Set A) (hinv : S⁻¹ = S) : Set (Equiv.Perm (ZMod 2 × A)) :=
  haarIsoSet A * oddCyclicHaarABCIExtension A hodd S hinv

/-- Definitional unfolding of `oddCyclicHaarSolvingSet`. -/
lemma oddCyclicHaarSolvingSet_def (A : Type u) [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) (S : Set A) (hinv : S⁻¹ = S) :
    oddCyclicHaarSolvingSet A hodd S hinv =
      haarIsoSet A * oddCyclicHaarABCIExtension A hodd S hinv := rfl

/-- For every finite cyclic group `A` of odd order and self-inverse subset `S⁻¹ = S`,
`oddCyclicHaarABCIExtension A hodd S hinv` is a normalized part-preserving ABCI-extension fixing
`(0, 1)` and `(1, 1)`, and `oddCyclicHaarSolvingSet A hodd S hinv` is a solving set for
`haarGraph A S`. -/
theorem odd_cyclic_symm_haarGraph_solvingSet {A : Type u} [CommGroup A] [Finite A] [IsCyclic A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S) :
    IsABCIExtensionHaarGraph A S (oddCyclicHaarABCIExtension A hodd S hinv) ∧
      IsHaarGraphSolvingSet A S (oddCyclicHaarSolvingSet A hodd S hinv) ∧
      (∀ σ ∈ oddCyclicHaarABCIExtension A hodd S hinv,
        (∀ p : ZMod 2 × A, (σ p).1 = p.1) ∧ σ (0, 1) = (0, 1) ∧ σ (1, 1) = (1, 1)) :=
  odd_cyclic_symm_haarGraph_solvingSet_of_cayleyExt
    (fun B _ _ _ _ U _ ↦ canonicalCayleyCIExtension B U)
    (fun B _ _ _ _ U _ _ _ ↦ isCIExtensionObj_canonicalCayleyCIExtension B U) A hodd hinv

end OddCyclicSolvingSet

/-! ### 3. Odd-Order CI-to-ABCI Criteria (Corollaries 5.10 and 5.11) -/

section OddOrderCIApplications

private lemma connected_odd_sylow_symm_isABCIGraph_of_isCIDigraph {B : Type*} [CommGroup B]
    [Finite B] (hB : Odd (Nat.card B)) (hSylow : IsElementaryAbelianOrCyclicSylow B)
    {U : Set B} (hU : U⁻¹ = U) (hconn : (haarGraph B U).Connected) (hCI : IsCIDigraph B U) :
    IsABCIGraph B U := by
  by_cases htf : (Digraph.cayley B U).IsTwinFree
  · have hsemi : IsCayleySemidirectAut B (U * {1}) := by
      rw [mul_singleton_one_eq_self]
      exact (odd_symm_connected_twinFree_isCayleySemidirectAut hB hU hconn htf).2
    have hCI1 : IsCIDigraph B (U * {1}) := by rwa [mul_singleton_one_eq_self]
    exact case3_isABCIGraph_of_isCIDigraph U 1 hsemi hCI1
  · let C := cayleyTwinSubgroup B U
    let U_Q := QuotientGroup.mk' C '' U
    have hUne : U.Nonempty := haarGraph_nonempty_of_connected hconn
    have hB_Q : Odd (Nat.card (B ⧸ C)) :=
      (Nat.odd_mul.mp (Subgroup.card_eq_card_quotient_mul_card_subgroup C ▸ hB)).1
    have hU_Q : U_Q⁻¹ = U_Q := inv_image_quotientGroup_of_inv_eq_self C hU
    have hconn_Q : (haarGraph (B ⧸ C) U_Q).Connected :=
      connected_haarGraph_quotient_of_connected C hconn
    have htf_Q : (Digraph.cayley (B ⧸ C) U_Q).IsTwinFree :=
      isTwinFree_cayley_quotient_cayleyTwinSubgroup B U
    have hCI_Q : IsCIDigraph (B ⧸ C) U_Q := by
      have hQ := ciDigraph_twinQuotient_of_ciDigraph (S := U) fun T hiso ↦ by
        obtain ⟨α, hα⟩ := (hCI T).mp hiso
        exact ⟨α, (cayley_eq_cayley_iff _ _).mp hα⟩
      intro V
      refine ⟨fun hiso ↦ ?_, fun ⟨β, hβ⟩ ↦ (hQ V).mpr ⟨β, (cayley_eq_cayley_iff _ _).mp hβ⟩⟩
      obtain ⟨β, hβ⟩ := (hQ V).mp hiso
      exact ⟨β, (cayley_eq_cayley_iff _ _).mpr hβ⟩
    have hsemi_Q : IsCayleySemidirectAut (B ⧸ C) (U_Q * {1}) := by
      rw [mul_singleton_one_eq_self]
      exact (odd_symm_connected_twinFree_isCayleySemidirectAut hB_Q hU_Q hconn_Q htf_Q).2
    have hCI_Q1 : IsCIDigraph (B ⧸ C) (U_Q * {1}) := by rwa [mul_singleton_one_eq_self]
    exact case2_sylow_isABCIGraph_of_quotient hSylow hUne
      (case3_isABCIGraph_of_isCIDigraph U_Q 1 hsemi_Q hCI_Q1)

/-- Odd-order Sylow CI-to-ABCI criterion (`IsCIDigraph` form): if `A` is a finite abelian group of
odd order whose Sylow subgroups are elementary abelian or cyclic, and `S⁻¹ = S` is a CI-digraph
connection set of `A`, then `haarGraph A S` is an ABCI-graph of `A`. -/
theorem odd_sylow_symm_isABCIGraph_of_isCIDigraph {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) (hA : IsElementaryAbelianOrCyclicSylow A)
    {S : Set A} (hinv : S⁻¹ = S) (hCI : IsCIDigraph A S) :
    IsABCIGraph A S := by
  by_cases hS : S.Nonempty
  · by_cases hconn : (haarGraph A S).Connected
    · exact connected_odd_sylow_symm_isABCIGraph_of_isCIDigraph hodd hA hinv hconn hCI
    · let H := Subgroup.closure S
      obtain ⟨_, _, hreach1⟩ :=
        disconnected_odd_symm_haarGraph_subset_proper_subgroup hodd hS hinv hconn
      have ha1 : (haarGraph A S).Reachable (0, 1) (1, (1 : A)⁻¹) := by simpa using hreach1
      have hreach_iff : ∀ p q : ZMod 2 × A,
          (haarGraph A S).Reachable p q ↔ p.2⁻¹ * q.2 ∈ H := by
        have h := (haarGraph_disconnected_wreath_components hS hconn ha1).2.1
        rwa [mul_singleton_one_eq_self,
          subgroup_closure_mul_inv_eq_closure_of_odd_symm hodd hinv] at h
      have hcomp_eq : {p : ZMod 2 × A | (haarGraph A S).Reachable (0, 1) p} =
          Set.univ ×ˢ (H : Set A) := by
        ext ⟨i, x⟩; simp [hreach_iff (0, 1) (i, x)]
      have hconn_H : (haarGraph H (Subtype.val ⁻¹' S)).Connected :=
        ((haarGraph_reachable_zero_one_eq_subgroup_iff H S).mp hcomp_eq).2
      have hodd_H : Odd (Nat.card H) := Odd.of_dvd_nat hodd H.card_subgroup_dvd_card
      have hCI_H : IsCIDigraph H (Subtype.val ⁻¹' S) :=
        isCIDigraph_component_of_isCIDigraph_odd_symm hinv hCI
      have hABCI_H : IsABCIGraph H (Subtype.val ⁻¹' (S * {1})) := by
        rw [mul_singleton_one_eq_self]
        exact connected_odd_sylow_symm_isABCIGraph_of_isCIDigraph hodd_H (hA.subgroup H)
          (Set.ext fun h ↦ inv_mem_iff_of_inv_eq_self hinv h.1) hconn_H hCI_H
      have hH_eq : H = Subgroup.closure ((S * {1}) * (S * {1})⁻¹) := by
        rw [mul_singleton_one_eq_self, subgroup_closure_mul_inv_eq_closure_of_odd_symm hodd hinv]
      exact disconnected_sylow_isABCIGraph_of_shifted_component hA hS hconn ha1 hH_eq hABCI_H
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact isABCIGraph_empty A

/-- Odd-order Sylow CI-to-ABCI criterion (`IsCIGraph` form): if `A` is a finite abelian group of odd
order whose Sylow subgroups are elementary abelian or cyclic, and `S⁻¹ = S` is a CI-graph
connection set of `A`, then `haarGraph A S` is an ABCI-graph of `A`. -/
theorem odd_sylow_symm_isABCIGraph_of_isCIGraph {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) (hA : IsElementaryAbelianOrCyclicSylow A)
    {S : Set A} (hinv : S⁻¹ = S) (hCI : IsCIGraph A S) :
    IsABCIGraph A S :=
  odd_sylow_symm_isABCIGraph_of_isCIDigraph hodd hA hinv
    ((isCIGraph_iff_isCIDigraph_of_inv_eq_self hinv).mp hCI)

/-- Odd-order elementary-abelian Sylow DCI-to-ABCI criterion: if `A` is a finite abelian group of
odd order whose Sylow subgroups are elementary abelian, `A` is a CI-group with respect to digraphs,
and `S⁻¹ = S`, then `haarGraph A S` is an ABCI-graph of `A`. -/
theorem odd_elementaryAbelianSylow_dci_symm_isABCIGraph {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) (hA : IsElementaryAbelianSylow A)
    (hDCI : IsCIGroupFor A (Set.univ : Set (Digraph A))) {S : Set A} (hinv : S⁻¹ = S) :
    IsABCIGraph A S :=
  odd_sylow_symm_isABCIGraph_of_isCIDigraph hodd hA.to_or_cyclic hinv
    ((isCIDigraph_iff_isCIObjectIn A S).mpr
      (hDCI (Digraph.cayley A S) (Set.mem_univ _) (isCayleyObject_cayleyDigraph A S)))

end OddOrderCIApplications

/-! ### 4. Turner–Babai Prime-Order CI Theorem and Joint Non-Vacuity Witnesses -/

section PrimeOrderCIAndWitnesses

/-- **Babai–Turner Prime-Order CI Theorem** (general permutation-invariant class): any finite
group `G` of prime order `p` is a CI-group with respect to every permutation-invariant class `K` of
combinatorial objects. -/
theorem isCIGroupFor_of_prime_card_in {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hcard : Nat.card G = p) {Obj : Type*} [MulAction (Equiv.Perm G) Obj] {K : Set Obj}
    (hK : ∀ (φ : Equiv.Perm G) {Y : Obj}, Y ∈ K → φ • Y ∈ K) :
    IsCIGroupFor G K := by
  classical
  intro X hXK hXCay
  rw [isCIObjectIn_iff_conj_in_aut hK hXK hXCay]
  intro φ hsub
  let H : Subgroup (Equiv.Perm G) := objAutSubgroup X
  let L₁ : Subgroup (Equiv.Perm G) := leftRegSubgroup G
  let L₂ : Subgroup (Equiv.Perm G) := L₁.map (MulAut.conj φ⁻¹).toMonoidHom
  have hL₁_card : Nat.card L₁ = p :=
    (Nat.card_congr (mulEquivLeftRegSubgroup G).symm.toEquiv).trans hcard
  have hL₂_card : Nat.card L₂ = p :=
    (Subgroup.card_map_of_injective (MulAut.conj φ⁻¹).injective).trans hL₁_card
  let P₁ : Subgroup H := L₁.subgroupOf H
  let P₂ : Subgroup H := L₂.subgroupOf H
  have hP₁_card : Nat.card P₁ = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXCay).toEquiv).trans hL₁_card
  have hP₂_card : Nat.card P₂ = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub).toEquiv).trans hL₂_card
  have hperm_card : Nat.card (Equiv.Perm G) = Nat.factorial p := by
    let eG : G ≃ Fin p := (Finite.equivFin G).trans (finCongr hcard)
    rw [Nat.card_congr (Equiv.permCongr eG), Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  have mkSylow (P : Subgroup H) (hP : Nat.card P = p) : ¬ p ∣ P.index := fun hdvd ↦ by
    have hmul_dvd : p * p ∣ Nat.factorial p := by
      have h1 : p * p ∣ Nat.card P * P.index := by
        calc p * p = Nat.card P * p := by rw [hP]
          _ ∣ Nat.card P * P.index := mul_dvd_mul_left (Nat.card P) hdvd
      rw [P.card_mul_index] at h1
      exact h1.trans (hperm_card ▸ H.card_subgroup_dvd_card)
    rw [← Nat.mul_factorial_pred hp.out.ne_zero] at hmul_dvd
    have hp_le := (hp.out.dvd_factorial).mp ((mul_dvd_mul_iff_left hp.out.ne_zero).mp hmul_dvd)
    have hp_two := hp.out.two_le
    omega
  let S₁ : Sylow p H :=
    (IsPGroup.of_card (p := p) (n := 1) (hP₁_card.trans (pow_one p).symm)).toSylow
      (mkSylow P₁ hP₁_card)
  let S₂ : Sylow p H :=
    (IsPGroup.of_card (p := p) (n := 1) (hP₂_card.trans (pow_one p).symm)).toSylow
      (mkSylow P₂ hP₂_card)
  let _ : Finite (Sylow p H) := Sylow.finite_of_finiteIndex S₁
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq H S₂ S₁
  refine ⟨u.1⁻¹, H.inv_mem u.2, ?_⟩
  have hle : L₁.map (MulAut.conj (φ * u.1⁻¹)⁻¹).toMonoidHom ≤ L₁ := by
    rintro _ ⟨τ, hτ, rfl⟩
    let x : H := ⟨φ⁻¹ * τ * φ, hsub ⟨τ, hτ, rfl⟩⟩
    have hxP₂ : x ∈ P₂ := ⟨τ, hτ, rfl⟩
    have hu_mem : MulAut.conj u x ∈ ((u • S₂ : Sylow p H) : Subgroup H) := by
      change MulAut.conj u x ∈ ((u • S₂ : Sylow p H) : Set H)
      rw [Sylow.coe_smul, Set.mem_smul_set]
      exact ⟨x, hxP₂, rfl⟩
    rw [hu] at hu_mem
    have hconj_eq : (MulAut.conj (φ * u.1⁻¹)⁻¹) τ = (MulAut.conj u x).1 := by
      change (φ * u.1⁻¹)⁻¹ * τ * ((φ * u.1⁻¹)⁻¹)⁻¹ = u.1 * (φ⁻¹ * τ * φ) * u.1⁻¹
      group
    exact hconj_eq ▸ hu_mem
  exact Subgroup.eq_of_le_of_card_ge hle
    (Subgroup.card_map_of_injective (MulAut.conj (φ * u.1⁻¹)⁻¹).injective).ge

/-- **Turner's Prime-Order DCI Theorem**: every finite group `G` of prime order `p` is a CI-group
with respect to all digraphs (`Set.univ`). -/
theorem isCIGroupFor_of_prime_card {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hcard : Nat.card G = p) :
    IsCIGroupFor G (Set.univ : Set (Digraph G)) :=
  isCIGroupFor_of_prime_card_in hcard fun _ _ _ ↦ Set.mem_univ _

private lemma zmod5_neg_mem_one_four (z : ZMod 5) :
    (-z = 1 ∨ -z = 4) ↔ (z = 1 ∨ z = 4) := by
  revert z; decide

private lemma zmod5_twin_check (z : ZMod 5)
    (h1 : 1 + z = 1 ∨ 1 + z = 4) (h4 : 4 + z = 1 ∨ 4 + z = 4) : z = 0 :=
  (by decide : ∀ w : ZMod 5, (1 + w = 1 ∨ 1 + w = 4) → (4 + w = 1 ∨ 4 + w = 4) → w = 0) z h1 h4

/-- Joint intended-domain witness on `Multiplicative (ZMod 5)` with the `5`-cycle connection set
`{1, 4}`: verifies odd order, cyclic and elementary-abelian Sylow structure, prime-order DCI
property, self-inverseness, connectedness, twin-freeness, non-completeness, and `IsABCIGraph`. -/
theorem cor_5_10_zmod5_cycle_witness :
    let A := Multiplicative (ZMod 5)
    let S : Set A := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 4}
    Odd (Nat.card A) ∧ IsCyclic A ∧ IsElementaryAbelianSylow A ∧
      IsCIGroupFor A (Set.univ : Set (Digraph A)) ∧ S⁻¹ = S ∧
      (haarGraph A S).Connected ∧ (haarGraph A S).IsTwinFree ∧
      SimpleGraph.mulCayley S ≠ ⊤ ∧ IsABCIGraph A S := by
  let A := Multiplicative (ZMod 5)
  let S : Set A := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 4}
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcardA : Nat.card A = 5 := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 5)
  have hoddA : Odd (Nat.card A) := hcardA ▸ ⟨2, rfl⟩
  have hgen (x : A) : (Multiplicative.ofAdd (1 : ZMod 5)) ^ x.toAdd.val = x := by
    apply Multiplicative.toAdd.injective
    change x.toAdd.val • (1 : ZMod 5) = x.toAdd
    rw [nsmul_one, ZMod.natCast_zmod_val]
  have hcycA : IsCyclic A := ⟨Multiplicative.ofAdd 1, fun x ↦ ⟨x.toAdd.val, hgen x⟩⟩
  have helemA : IsElementaryAbelianSylow A := by
    rw [isElementaryAbelianSylow_comm_iff]
    intro q hqFact P x
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hdvd5 : q ^ k ∣ 5 := by
      have hcardP_dvd : Nat.card P ∣ Nat.card A := (P : Subgroup A).card_subgroup_dvd_card
      rwa [hk, hcardA] at hcardP_dvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd5 with hk1 | hk5
    · have hx1 : x ^ 1 = 1 := by
        have hpc : x ^ (Nat.card P) = 1 := pow_card_eq_one'
        rwa [hk, hk1] at hpc
      rw [pow_one] at hx1; rw [hx1, one_pow]
    · have hkne0 : k ≠ 0 := by rintro rfl; norm_num at hk5
      have hq5 : q = 5 := ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 5) hqFact.out.ne_one).mp
        (hk5 ▸ dvd_pow_self q hkne0)).symm
      have hpc : x ^ (Nat.card P) = 1 := pow_card_eq_one'
      have hx5 : x ^ 5 = 1 := by rwa [hk, hk5] at hpc
      exact (congrArg (HPow.hPow x) hq5).trans hx5
  have hDCIA : IsCIGroupFor A (Set.univ : Set (Digraph A)) := isCIGroupFor_of_prime_card hcardA
  have hmemS (x : A) : x ∈ S ↔ x.toAdd = 1 ∨ x.toAdd = 4 := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl) <;> simp,
      by rintro (h | h) <;> [left; right] <;> exact Multiplicative.toAdd.injective h⟩
  have hinvS : S⁻¹ = S := by
    ext x; rw [Set.mem_inv, hmemS, hmemS]; exact zmod5_neg_mem_one_four x.toAdd
  have hSne : S.Nonempty := ⟨Multiplicative.ofAdd 1, Or.inl rfl⟩
  have hclS : Subgroup.closure S = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro x; rw [← hgen x]
    exact pow_mem (Subgroup.subset_closure (Or.inl rfl)) _
  have hconnS : (haarGraph A S).Connected := by
    by_contra hdisc
    exact
      (disconnected_odd_symm_haarGraph_subset_proper_subgroup hoddA hSne hinvS hdisc).1.ne hclS
  have hbotS : cayleyTwinSubgroup A S = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]; intro h hh
    rw [mem_cayleyTwinSubgroup_iff] at hh
    have h1 := hh (Multiplicative.ofAdd 1)
    have h4 := hh (Multiplicative.ofAdd 4)
    rw [hmemS, hmemS] at h1 h4
    have h1' : 1 + h.toAdd = 1 ∨ 1 + h.toAdd = 4 := h1.mpr (Or.inl rfl)
    have h4' : 4 + h.toAdd = 1 ∨ 4 + h.toAdd = 4 := h4.mpr (Or.inr rfl)
    exact Multiplicative.toAdd.injective (zmod5_twin_check h.toAdd h1' h4')
  have htfS : (haarGraph A S).IsTwinFree :=
    (isTwinFree_zmodTwoBipartite_iff hSne (haarGraph A S) (haarGraph_adj_zero_one S)
      (haarGraph_not_adj_same S)).mpr hbotS
  have hne_top : SimpleGraph.mulCayley S ≠ ⊤ := fun htop ↦ by
    have hadj : (SimpleGraph.mulCayley S).Adj 1 (Multiplicative.ofAdd 2) := by
      rw [htop, SimpleGraph.top_adj]
      intro heq; have h02 : (0 : ZMod 5) = 2 := congrArg Multiplicative.toAdd heq
      revert h02; decide
    rw [SimpleGraph.mulCayley_adj] at hadj
    rcases hadj.2 with hmem | hmem
    · rw [inv_one, one_mul, hmemS] at hmem
      change (2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 4 at hmem
      revert hmem; decide
    · rw [mul_one, hmemS] at hmem
      change -(2 : ZMod 5) = 1 ∨ -(2 : ZMod 5) = 4 at hmem
      revert hmem; decide
  exact ⟨hoddA, hcycA, helemA, hDCIA, hinvS, hconnS, htfS, hne_top,
    odd_elementaryAbelianSylow_dci_symm_isABCIGraph hoddA helemA hDCIA hinvS⟩

private lemma zmod3_three_nsmul (z : ZMod 3) : 3 • z = 0 := by
  fin_cases z <;> decide

/-- Joint intended-domain witness on the non-cyclic rank-`2` odd-order elementary abelian group
`A = Multiplicative (ZMod 3 × ZMod 3)` with `S = {x : A | x.toAdd.2 ≠ 0}`: verifies `¬ IsCyclic A`,
`Odd (Nat.card A)`, `IsElementaryAbelianOrCyclicSylow A`, `S⁻¹ = S`, connectedness, nontrivial
twins (`¬ (haarGraph A S).IsTwinFree`), `IsCIGraph A S`, and `IsABCIGraph A S`. -/
theorem cor_5_9_zmod3_sq_wreath_witness :
    let A := Multiplicative (ZMod 3 × ZMod 3)
    let S : Set A := {x : A | x.toAdd.2 ≠ 0}
    ¬ IsCyclic A ∧ Odd (Nat.card A) ∧ IsElementaryAbelianOrCyclicSylow A ∧
      S⁻¹ = S ∧ (haarGraph A S).Connected ∧ ¬ (haarGraph A S).IsTwinFree ∧
      IsCIGraph A S ∧ IsABCIGraph A S := by
  let A := Multiplicative (ZMod 3 × ZMod 3)
  let S : Set A := {x : A | x.toAdd.2 ≠ 0}
  have hcardA : Nat.card A = 9 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod 3]
  have hoddA : Odd (Nat.card A) := hcardA ▸ ⟨4, rfl⟩
  have hpow3 (x : A) : x ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    change 3 • x.toAdd = (0, 0)
    exact Prod.ext (zmod3_three_nsmul x.toAdd.1) (zmod3_three_nsmul x.toAdd.2)
  have hnot_cyc : ¬ IsCyclic A := fun ⟨g, hg⟩ ↦ by
    have htop : Subgroup.zpowers g = ⊤ :=
      (Subgroup.eq_top_iff' _).mpr fun x ↦ Subgroup.mem_zpowers_iff.mpr (hg x)
    have hcard_zp : Nat.card (Subgroup.zpowers g) = 9 := by
      rw [htop, Subgroup.card_top, hcardA]
    have hle3 : orderOf g ≤ 3 :=
      Nat.le_of_dvd (by omega) (orderOf_dvd_iff_pow_eq_one.mpr (hpow3 g))
    rw [Nat.card_zpowers] at hcard_zp; omega
  have helemA : IsElementaryAbelianSylow A := by
    rw [isElementaryAbelianSylow_comm_iff]
    intro q hqFact P x
    have hx3 : x ^ 3 = 1 := Subtype.ext (hpow3 x.1)
    by_cases hq3 : q = 3
    · exact (congrArg (HPow.hPow x) hq3).trans hx3
    · obtain ⟨k, hk⟩ := P.isPGroup x
      have hcop : Nat.Coprime 3 (q ^ k) :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun hdvd ↦
          hq3 ((hqFact.out.dvd_iff_eq (by decide)).mp hdvd)).pow_right k
      have hx1 : x = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
        (orderOf_dvd_iff_pow_eq_one.mpr hx3) (orderOf_dvd_iff_pow_eq_one.mpr hk))
      rw [hx1, one_pow]
  have hSylowA : IsElementaryAbelianOrCyclicSylow A := helemA.to_or_cyclic
  have hinvS : S⁻¹ = S := by
    ext x; change (-x.toAdd).2 ≠ 0 ↔ x.toAdd.2 ≠ 0; simp
  let u₁ : A := Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3))
  let u₂ : A := Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3))
  have hu₁S : u₁ ∈ S := by change (1 : ZMod 3) ≠ 0; decide
  have hu₂S : u₂ ∈ S := by change (1 : ZMod 3) ≠ 0; decide
  have hSne : S.Nonempty := ⟨u₁, hu₁S⟩
  have hclS : Subgroup.closure S = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro x
    have hv₁ : u₂ * u₁⁻¹ ∈ Subgroup.closure S :=
      mul_mem (Subgroup.subset_closure hu₂S) (inv_mem (Subgroup.subset_closure hu₁S))
    have hgen_x : (u₂ * u₁⁻¹) ^ x.toAdd.1.val * u₁ ^ x.toAdd.2.val = x := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
      ext <;> simp
    rw [← hgen_x]
    exact mul_mem (pow_mem hv₁ _) (pow_mem (Subgroup.subset_closure hu₁S) _)
  have hconnS : (haarGraph A S).Connected := by
    by_contra hdisc
    exact
      (disconnected_odd_symm_haarGraph_subset_proper_subgroup hoddA hSne hinvS hdisc).1.ne hclS
  let C₀ : Subgroup A :=
    { carrier := {x : A | x.toAdd.2 = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb ↦ by
        change (a.toAdd + b.toAdd).2 = 0
        have ha0 : a.toAdd.2 = 0 := ha
        have hb0 : b.toAdd.2 = 0 := hb
        simp [ha0, hb0]
      inv_mem' := fun {a} ha ↦ by
        change (-a.toAdd).2 = 0
        have ha0 : a.toAdd.2 = 0 := ha
        simp [ha0] }
  have htwin_eq : cayleyTwinSubgroup A S = C₀ := by
    ext h; rw [mem_cayleyTwinSubgroup_iff]
    refine ⟨fun hh ↦ ?_, fun hh x ↦ ?_⟩
    · by_contra hne
      have h1S : h⁻¹ * h ∈ S :=
        (hh h⁻¹).mpr (by change (-h.toAdd).2 ≠ 0; exact neg_ne_zero.mpr hne)
      rw [inv_mul_cancel] at h1S; exact h1S rfl
    · change (x.toAdd + h.toAdd).2 ≠ 0 ↔ x.toAdd.2 ≠ 0
      have hh0 : h.toAdd.2 = 0 := hh
      rw [Prod.snd_add, hh0, add_zero]
  have hnot_tf : ¬ (haarGraph A S).IsTwinFree := by
    rw [isTwinFree_zmodTwoBipartite_iff hSne (haarGraph A S) (haarGraph_adj_zero_one S)
      (haarGraph_not_adj_same S), htwin_eq]
    intro hbot
    have hmem : Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)) ∈ (⊥ : Subgroup A) :=
      hbot ▸ (rfl : ((1 : ZMod 3), (0 : ZMod 3)).2 = 0)
    rw [Subgroup.mem_bot] at hmem
    have h10 : (1 : ZMod 3) = 0 := congrArg (fun z : A ↦ z.toAdd.1) hmem
    revert h10; decide
  have hadj_not_same_S (u v : A) :
      (Digraph.cayley A S).Adj u v ↔ ¬ (Digraph.cayley A S).SameNeighbor u v := by
    rw [sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup, htwin_eq]; rfl
  have hCID : IsCIDigraph A S := by
    intro T
    refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨α, hα⟩ ↦ ⟨(cayley_eq_cayley_iff _ _).mp hα ▸
      mulAutCayleyDigraphIso α S⟩⟩
    have hφ_same (u v : A) :
        (Digraph.cayley A T).SameNeighbor (φ u) (φ v) ↔
          (Digraph.cayley A S).SameNeighbor u v := by
      rw [Digraph.sameNeighbor_iff, Digraph.sameNeighbor_iff, Digraph.sameOutNeighbor_iff,
        Digraph.sameOutNeighbor_iff, Digraph.sameInNeighbor_iff, Digraph.sameInNeighbor_iff]
      refine and_congr ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩ ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
      · have hw := h (φ w); rwa [φ.map_rel_iff, φ.map_rel_iff] at hw
      · obtain ⟨z, rfl⟩ := φ.surjective w; have hz := h z
        rwa [← φ.map_rel_iff, ← φ.map_rel_iff] at hz
      · have hw := h (φ w); rwa [φ.map_rel_iff, φ.map_rel_iff] at hw
      · obtain ⟨z, rfl⟩ := φ.surjective w; have hz := h z
        rwa [← φ.map_rel_iff, ← φ.map_rel_iff] at hz
    let K := cayleyTwinSubgroup A T
    have hT_compl (t : A) : t ∈ T ↔ t ∉ K := by
      obtain ⟨u, hu⟩ := φ.surjective (1 : A); obtain ⟨v, hv⟩ := φ.surjective t
      have hadjT : (Digraph.cayley A T).Adj 1 t ↔ ¬ (Digraph.cayley A T).SameNeighbor 1 t := by
        rw [← hu, ← hv, φ.map_rel_iff, hφ_same, hadj_not_same_S]
      simpa [Digraph.cayley_adj, sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup, K] using hadjT
    have hc_mem_K (c : C₀) : (φ 1)⁻¹ * φ c.1 ∈ K := by
      rw [← sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup, hφ_same,
        sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup, htwin_eq, inv_one, one_mul]
      exact c.2
    have hk_mem_C (k : K) : φ.symm (φ 1 * k.1) ∈ C₀ := by
      have hsame : (Digraph.cayley A T).SameNeighbor (φ 1) (φ (φ.symm (φ 1 * k.1))) := by
        rw [φ.apply_symm_apply, sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup,
          inv_mul_cancel_left]
        exact k.2
      rw [hφ_same, sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup, htwin_eq, inv_one,
        one_mul] at hsame
      exact hsame
    let eCK : C₀ ≃ K :=
      { toFun := fun c ↦ ⟨(φ 1)⁻¹ * φ c.1, hc_mem_K c⟩
        invFun := fun k ↦ ⟨φ.symm (φ 1 * k.1), hk_mem_C k⟩
        left_inv := fun c ↦ Subtype.ext (by simp [mul_inv_cancel_left])
        right_inv := fun k ↦ Subtype.ext (by simp [φ.apply_symm_apply, inv_mul_cancel_left]) }
    obtain ⟨α, hαK⟩ := exists_mulAut_map_eq_of_card_eq hSylowA (Nat.card_congr eCK).symm
    refine ⟨α, (cayley_eq_cayley_iff _ _).mpr ?_⟩
    ext y; rw [hT_compl, ← hαK]
    obtain ⟨x, rfl⟩ := α.surjective y
    have hmem_map {U : Set A} : α x ∈ α '' U ↔ x ∈ U :=
      ⟨fun ⟨w, hw, hwx⟩ ↦ α.injective hwx ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hC_map : α x ∈ (C₀.map α.toMonoidHom : Subgroup A) ↔ x ∈ C₀ :=
      ⟨fun ⟨w, hw, hwx⟩ ↦ α.injective hwx ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [hmem_map, hC_map]; rfl
  have hCIG : IsCIGraph A S := (isCIGraph_iff_isCIDigraph_of_inv_eq_self hinvS).mpr hCID
  exact ⟨hnot_cyc, hoddA, hSylowA, hinvS, hconnS, hnot_tf, hCIG,
    odd_sylow_symm_isABCIGraph_of_isCIGraph hoddA hSylowA hinvS hCIG⟩

end PrimeOrderCIAndWitnesses

end Papers.arxiv_2411_07652
