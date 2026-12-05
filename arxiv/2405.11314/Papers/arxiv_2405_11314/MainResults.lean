module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11314.Counterexamples
public import Papers.arxiv_2405_11314.OdeEcCoproduct
public import Papers.arxiv_2405_11314.OdeLotCoproduct
public import Papers.arxiv_2405_11314.SpdeEcCoproduct
public import Papers.arxiv_2405_11314.SpdeLotExample

/-!
# Main Results, Remaining Examples, and Span Uniqueness for `arXiv:2405.11314`

Synthesis of all main theorems, adjoint characterizations, duality identities, and concrete examples
for Y. Bruned and Y. Hou, *Multi-indices coproducts from ODEs to singular SPDEs*
(`arXiv:2405.11314`, DOI `10.1090/tran/9411`), under standard Lean axioms:

1. **ODE extraction-contraction span uniqueness, witnesses, and adjoint remark**:
   `Ode.ecSpanSet`, `Ode.ecCoprod_mem_span`, `Ode.ecCoprodAlt_mem_span`,
   `Ode.ecTensorPair_eq_zero_of_forall`, `Ode.ecCoprod_eq_of_tensorPair_eq`,
   `Ode.ecCoprodAlt_eq_of_tensorPair_eq`, `Ode.ecCoprodAlt_exEC`, `Ode.ecCoprod_witness`, and
   `Ode.odeDerivAdj_coeff_depends_on_target` (Remark, lines 2864–2866).
2. **SPDE word-algebra correspondence witness (`\label{ex_multi_index}`, lines 3205–3232)**:
   `Spde.exMultiIndex_canonElem_witness`.
3. **Top-level synthesis (`\label{main_theorem}`, lines 2453–2475)**:
   `main_theorem` and `main_theorem_witnesses`.
-/

public section

namespace Papers.arxiv_2405_11314

open scoped TensorProduct

/-! ### 1. ODE Extraction-Contraction Span Uniqueness, Witnesses, and Adjoint Remark -/

namespace Ode

section EcSpanAndWitness

/-- Generating set spanning the range of `ecCoprod` and `ecCoprodAlt` in
`MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜`. -/
def ecSpanSet (𝕜 : Type*) [CommSemiring 𝕜] :
    Set (MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜) :=
  {t | ∃ (f : Populated →₀ ℕ) (α : Populated),
    f ≠ 0 ∧ odeNorm α.1 = forestLength f ∧
      t = forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 (1 : 𝕜)}

/-- Definitional expansion of `ecSpanSet`. -/
theorem ecSpanSet_def (𝕜 : Type*) [CommSemiring 𝕜] :
    ecSpanSet 𝕜 =
      {t | ∃ (f : Populated →₀ ℕ) (α : Populated),
        f ≠ 0 ∧ odeNorm α.1 = forestLength f ∧
          t = forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 (1 : 𝕜)} := by rfl

/-- `ecCoprod (𝕜 := 𝕜) β` lies in `Submodule.span 𝕜 (ecSpanSet 𝕜)`. -/
theorem ecCoprod_mem_span (𝕜 : Type*) [Field 𝕜] (β : Populated) :
    ecCoprod (𝕜 := 𝕜) β ∈ Submodule.span 𝕜 (ecSpanSet 𝕜) := by
  rw [ecCoprod_def]
  refine Submodule.sum_mem _ fun f hf ↦ Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨f, ⟨tupleMultiIndex k, (mem_popTuplesOfNorm_iff k).mp hk⟩,
    ((mem_forestsOfNorm_iff (odeNorm β.1) f).mp hf).1, odeNorm_tupleMultiIndex k, rfl⟩

/-- `ecCoprodAlt (𝕜 := 𝕜) β` lies in `Submodule.span 𝕜 (ecSpanSet 𝕜)`. -/
theorem ecCoprodAlt_mem_span (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (β : Populated) :
    ecCoprodAlt (𝕜 := 𝕜) β ∈ Submodule.span 𝕜 (ecSpanSet 𝕜) := by
  rw [← ecCoprod_eq_ecCoprodAlt]; exact ecCoprod_mem_span 𝕜 β

/-- Nondegeneracy of `tensorPair` restricted to `Submodule.span 𝕜 (ecSpanSet 𝕜)`. -/
theorem ecTensorPair_eq_zero_of_forall {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {X : MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜}
    (hX : X ∈ Submodule.span 𝕜 (ecSpanSet 𝕜))
    (hzero : ∀ (f : Populated →₀ ℕ) (α : Populated),
      f ≠ 0 → odeNorm α.1 = forestLength f →
      tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 (1 : 𝕜)) X = 0) :
    X = 0 := by
  classical
  obtain ⟨c, hc_supp, rfl⟩ := Submodule.mem_span_set.mp hX
  suffices h0 : ∀ t ∈ c.support, c t = 0 by
    rw [Finsupp.sum, Finset.sum_eq_zero fun t ht ↦ by rw [h0 t ht, zero_smul]]
  intro t₀ ht₀
  obtain ⟨f₀, α₀, hf₀, hn₀, rfl⟩ := hc_supp ht₀
  have heval := hzero f₀ α₀ hf₀ hn₀
  rw [Finsupp.sum, map_sum] at heval
  have hdiag : ∀ t ∈ c.support,
      tensorPair (forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial α₀.1 (1 : 𝕜)) (c t • t) =
        if t = forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial α₀.1 (1 : 𝕜) then
          c t * ((forestSym f₀ : 𝕜) * (symFactor α₀.1 : 𝕜))
        else 0 := by
    intro t ht
    obtain ⟨f, α, _, _, rfl⟩ := hc_supp ht
    rw [map_smul, smul_eq_mul, tensorPair_tmul, forestPair_forestBasis, pair_monomial, mul_one,
      mul_one]
    by_cases heq : f₀ = f ∧ α₀.1 = α.1
    · rcases heq with ⟨rfl, hαeq⟩
      have hαeq' : α₀ = α := Subtype.ext hαeq
      subst hαeq'
      simp
    · have hne_t : forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 (1 : 𝕜) ≠
          forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial α₀.1 (1 : 𝕜) := fun h ↦ by
        have hp := congrArg
          (tensorPair (forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial α₀.1 (1 : 𝕜))) h
        rw [tensorPair_tmul, tensorPair_tmul, forestPair_forestBasis, pair_monomial,
          forestPair_forestBasis, pair_monomial, mul_one, mul_one, ite_eq_left rfl,
          ite_eq_left rfl] at hp
        by_cases hf' : f₀ = f
        · have hα' : α₀.1 ≠ α.1 := fun ha ↦ heq ⟨hf', ha⟩
          rw [ite_eq_right hα', mul_zero] at hp
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (forestSym_ne_zero _))
            (Nat.cast_ne_zero.mpr (symFactor_ne_zero _)) hp.symm
        · rw [ite_eq_right hf', zero_mul] at hp
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (forestSym_ne_zero _))
            (Nat.cast_ne_zero.mpr (symFactor_ne_zero _)) hp.symm
      rw [ite_eq_right hne_t]
      rcases not_and_or.mp heq with hf' | hα'
      · rw [ite_eq_right hf', zero_mul, mul_zero]
      · rw [ite_eq_right hα', mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq', ite_eq_left ht₀] at heval
  exact (mul_eq_zero.mp heval).resolve_right (mul_ne_zero
    (Nat.cast_ne_zero.mpr (forestSym_ne_zero f₀))
    (Nat.cast_ne_zero.mpr (symFactor_ne_zero α₀.1)))

/-- Uniqueness of `ecCoprod (𝕜 := 𝕜) β` in `Submodule.span 𝕜 (ecSpanSet 𝕜)` characterized by
exact duality against `starOne`. -/
theorem ecCoprod_eq_of_tensorPair_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (β : Populated)
    {X : MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜}
    (hX : X ∈ Submodule.span 𝕜 (ecSpanSet 𝕜))
    (hpair : ∀ (f : Populated →₀ ℕ) (α : Populated),
      f ≠ 0 → odeNorm α.1 = forestLength f →
      tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 (1 : 𝕜)) X =
        pair (starOne f (MvPolynomial.monomial α.1 1)) (MvPolynomial.monomial β.1 1)) :
    X = ecCoprod (𝕜 := 𝕜) β := by
  refine sub_eq_zero.mp (ecTensorPair_eq_zero_of_forall
    (Submodule.sub_mem (Submodule.span 𝕜 (ecSpanSet 𝕜)) hX (ecCoprod_mem_span 𝕜 β))
    fun f α hf hn ↦ ?_)
  rw [map_sub, hpair f α hf hn, tensorPair_ecCoprod hf hn β, sub_self]

/-- Uniqueness of `ecCoprodAlt (𝕜 := 𝕜) β` in `Submodule.span 𝕜 (ecSpanSet 𝕜)`. -/
theorem ecCoprodAlt_eq_of_tensorPair_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (β : Populated)
    {X : MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜}
    (hX : X ∈ Submodule.span 𝕜 (ecSpanSet 𝕜))
    (hpair : ∀ (f : Populated →₀ ℕ) (α : Populated),
      f ≠ 0 → odeNorm α.1 = forestLength f →
      tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 (1 : 𝕜)) X =
        pair (starOne f (MvPolynomial.monomial α.1 1)) (MvPolynomial.monomial β.1 1)) :
    X = ecCoprodAlt (𝕜 := 𝕜) β :=
  (ecCoprod_eq_of_tensorPair_eq β hX hpair).trans (ecCoprod_eq_ecCoprodAlt β)

/-- Explicit evaluation of `ecCoprodAlt` in Example `\label{example_EC}` (line 3133, using `\bar{D}`
for `z_0^2 z_2`). -/
theorem ecCoprodAlt_exEC (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    let z0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
    let z0z1 : Populated := ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by simp [isPopulated_iff]⟩
    let z0sq_z2 : Populated := ⟨2 • Finsupp.single 0 1 + Finsupp.single 2 1, isPopulated_exEC⟩
    ecCoprodAlt (𝕜 := 𝕜) z0sq_z2 =
      forestBasis (Finsupp.single z0sq_z2 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1 +
        (2 : 𝕜) • (forestBasis (Finsupp.single z0 1 + Finsupp.single z0z1 1) ⊗ₜ[𝕜]
          MvPolynomial.monomial z0z1.1 1) +
        forestBasis (3 • Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0sq_z2.1 1 := by
  intro z0 z0z1 z0sq_z2
  rw [← ecCoprod_eq_ecCoprodAlt]
  exact ecCoprod_exEC

/-- Concrete non-trivial witness for `ecCoprod`, `ecCoprodAlt`, and `tensorPair_ecCoprod`. -/
theorem ecCoprod_witness (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    let z0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
    let f₀ : Populated →₀ ℕ := Finsupp.single z0 1
    ecCoprod (𝕜 := 𝕜) z0 = forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1 ∧
      ecCoprod (𝕜 := 𝕜) z0 = ecCoprodAlt (𝕜 := 𝕜) z0 ∧
      tensorPair (forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1)
          (ecCoprod (𝕜 := 𝕜) z0) = 1 ∧
      tensorPair (forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1)
          (ecCoprod (𝕜 := 𝕜) z0) ≠ 0 := by
  classical
  intro z0 f₀
  have hf₀ : f₀ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hn₀ : odeNorm z0.1 = forestLength f₀ := by simp [z0, f₀]
  have hof : ofTuple ![z0] = f₀ := by rw [ofTuple_succ, ofTuple_zero, add_zero]; rfl
  have hstar0 :
      pair (starOne f₀ (MvPolynomial.monomial z0.1 (1 : 𝕜))) (MvPolynomial.monomial z0.1 1) =
        1 := by
    have hvars : (MvPolynomial.monomial z0.1 (1 : 𝕜)).vars ⊆ {0} := fun k hk ↦ by
      obtain ⟨_, hδ, hkδ⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hk
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hδ)] at hkδ
      have hk_eq : k = 0 := by
        by_contra hne
        simp [z0, hne] at hkδ
      exact Finset.mem_singleton.mpr hk_eq
    have hpi : Fintype.piFinset (fun _ : Fin 1 ↦ ({0} : Finset ℕ)) = {fun _ ↦ 0} := by
      ext k; simp [funext_iff]
    rw [← hof, starOne_ofTuple, starOneTuple_eq_sum_of_vars_subset _ _ hvars, hpi,
      Finset.sum_singleton, Fin.prod_univ_one, Matrix.cons_val_zero,
      Function.iterate_zero_apply, List.ofFn_succ, List.ofFn_zero, MvPolynomial.foldlPderiv_cons,
      MvPolynomial.foldlPderiv_nil, show z0.1 = Finsupp.single 0 1 from rfl,
      MvPolynomial.pderiv_monomial, tsub_self, Finsupp.single_eq_same, Nat.cast_one, mul_one,
      MvPolynomial.monomial_zero', MvPolynomial.C_1, mul_one, pair_monomial, ite_eq_left rfl,
      show symFactor (Finsupp.single 0 1) = 1 by simp, Nat.cast_one, mul_one, mul_one]
  have hpair :
      tensorPair (forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 (1 : 𝕜))
          (ecCoprod (𝕜 := 𝕜) z0) = 1 :=
    (tensorPair_ecCoprod hf₀ hn₀ z0).trans hstar0
  refine ⟨?_, ecCoprod_eq_ecCoprodAlt z0, hpair, by rw [hpair]; exact one_ne_zero⟩
  symm; refine ecCoprod_eq_of_tensorPair_eq z0 (Submodule.subset_span
    ⟨f₀, z0, hf₀, hn₀, rfl⟩) fun f α hf hn ↦ ?_
  by_cases heq : f = f₀ ∧ α.1 = z0.1
  · rcases heq with ⟨rfl, ha⟩
    have hαeq : α = z0 := Subtype.ext ha
    subst hαeq
    rw [tensorPair_tmul, forestPair_forestBasis, pair_monomial, mul_one, mul_one,
      ite_eq_left rfl, ite_eq_left rfl, show forestSym f₀ = 1 by simp [f₀, z0],
      show symFactor z0.1 = 1 by simp [z0], hstar0]
    norm_num
  · have hlhs : tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 (1 : 𝕜))
        (forestBasis f₀ ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1) = 0 := by
      rw [tensorPair_tmul, forestPair_forestBasis, pair_monomial, mul_one, mul_one]
      rcases not_and_or.mp heq with hne | hne
      · rw [ite_eq_right hne, zero_mul]
      · rw [ite_eq_right hne, mul_zero]
    rw [hlhs, pair_starOne_monomial f α z0 hn]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero
      fun hatβ hhatβ ↦ ?_)
    by_contra hprod
    have hktup : tupleMultiIndex k = α.1 := (Finset.mem_filter.mp hk).2
    have hhat_sum : ∑ i : Fin (forestLength f), hatβ i = z0.1 :=
      Finsupp.mem_orderedDecompositions.mp hhatβ
    have hhat_norm : ∀ i : Fin (forestLength f), odeNorm (hatβ i) = odeNorm (repTuple f i).1 := by
      intro i
      have hi := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
      rw [pair_monomial_right, mul_one] at hi
      have hmem : hatβ i ∈
          ((odeDeriv 𝕜)^[k i] (MvPolynomial.monomial (repTuple f i).1 (1 : 𝕜))).support :=
        MvPolynomial.mem_support_iff.mpr (mul_ne_zero_iff.mp hi).2
      exact odeNorm_of_mem_support_iterate_odeDeriv (k i) hmem
    have hsum_norm : ∑ i : Fin (forestLength f), odeNorm (hatβ i) = 1 := by
      rw [← odeNorm_sum, hhat_sum]; simp [z0]
    have hlen_le : forestLength f ≤ 1 := by
      have hge :
          ∑ _ : Fin (forestLength f), 1 ≤ ∑ i : Fin (forestLength f), odeNorm (hatβ i) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [hhat_norm i]
          exact Nat.succ_le_of_lt (repTuple f i).2.odeNorm_pos
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hge
      omega
    have hlen_pos : 0 < forestLength f := by
      by_contra h0
      have hz : forestLength f = 0 := by omega
      exact hf ((Finsupp.degree_eq_zero_iff f).mp (forestLength_def f ▸ hz))
    have hlen1 : forestLength f = 1 := by omega
    let i₀ : Fin (forestLength f) := ⟨0, hlen1 ▸ Nat.zero_lt_one⟩
    have huniq : ∀ i : Fin (forestLength f), i = i₀ := fun i ↦ Fin.ext (by omega)
    have hhat0 : hatβ i₀ = z0.1 := by
      rw [← hhat_sum, Finset.sum_eq_single i₀ (fun i _ hne ↦ absurd (huniq i) hne)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    have hnorm_rep0 : odeNorm (repTuple f i₀).1 = 1 := by
      rw [← hhat_norm i₀, hhat0]; simp [z0]
    have hrep0 : (repTuple f i₀).1 = z0.1 := by
      have hle : (repTuple f i₀).1 0 ≤ 1 := by
        have hle' := Finsupp.le_degree 0 (repTuple f i₀).1
        rw [← odeNorm_def, hnorm_rep0] at hle'; exact hle'
      have h0eq : (repTuple f i₀).1 0 = 1 := by
        have h0p := (repTuple f i₀).2.pos_zero
        omega
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp [z0, h0eq]
      · have hm0 : (repTuple f i₀).1 m = 0 := by
          by_contra hm_ne
          have hlt := lt_odeNorm_of_mem_support_of_isPopulated (repTuple f i₀).2
            (Finsupp.mem_support_iff.mpr hm_ne)
          rw [hnorm_rep0] at hlt
          exact hm (by omega)
        simp [z0, hm, hm0]
    have hf_eq : f = f₀ := by
      have hlist : List.ofFn (repTuple f) = [z0] := by
        apply List.ext_getElem (by simp [hlen1])
        intro idx hidx _
        have hidx0 : idx = 0 := by simp at hidx; omega
        subst hidx0
        rw [List.getElem_ofFn, List.getElem_cons_zero]
        exact Subtype.ext hrep0
      rw [← ofTuple_repTuple f, ofTuple_def, hlist]
      change ({z0} : Multiset Populated).toFinsupp = f₀
      exact Multiset.toFinsupp_singleton z0
    have hk0 : k i₀ = 0 := by
      have hmem : k i₀ ∈ α.1.support := by
        rw [← hktup, tupleMultiIndex_def, Finset.sum_eq_single i₀ (fun i _ hne ↦ absurd (huniq i)
          hne) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        exact Finsupp.mem_support_iff.mpr (by simp)
      have hlt := lt_odeNorm_of_mem_support_of_isPopulated α.2 hmem
      rw [hn, hlen1] at hlt
      omega
    have hα_eq : α.1 = z0.1 := by
      rw [← hktup, tupleMultiIndex_def, Finset.sum_eq_single i₀ (fun i _ hne ↦ absurd (huniq i)
        hne) (fun h ↦ absurd (Finset.mem_univ i₀) h), hk0]
    exact heq ⟨hf_eq, hα_eq⟩

/-- Target-dependence witness for `\bar{D}` vs target-independence of `D` (Remark, lines 2864–2866):
for every `β`, `odeDeriv 𝕜 (monomial β 1)` acts uniformly by `z_{k+1} \partial_{z_k} z^\beta`,
whereas in `odeDerivAdj 𝕜 (monomial β 1)` the `k = 1` summand `z_0 \partial_{z_1}` acquires
coefficient `((β 0 + 1) : 𝕜) / (β 1 : 𝕜)`, taking distinct values `1` on `z_1` and `2` on
`z_0 z_1`. -/
theorem odeDerivAdj_coeff_depends_on_target (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    let z0 : ℕ →₀ ℕ := Finsupp.single 0 1
    let z1 : ℕ →₀ ℕ := Finsupp.single 1 1
    let z0z1 : ℕ →₀ ℕ := z0 + z1
    let z0sq : ℕ →₀ ℕ := 2 • z0
    (∀ β : ℕ →₀ ℕ, odeDeriv 𝕜 (MvPolynomial.monomial β 1) =
        ∑ k ∈ β.support,
          MvPolynomial.X (k + 1) * MvPolynomial.pderiv k (MvPolynomial.monomial β 1)) ∧
      odeDerivAdj 𝕜 (MvPolynomial.monomial z1 1) = MvPolynomial.monomial z0 1 ∧
      odeDerivAdj 𝕜 (MvPolynomial.monomial z0z1 1) = MvPolynomial.monomial z0sq 2 ∧
      (odeDerivAdj 𝕜 (MvPolynomial.monomial z1 1)).coeff z0 ≠
        (odeDerivAdj 𝕜 (MvPolynomial.monomial z0z1 1)).coeff z0sq := by
  classical
  intro z0 z1 z0z1 z0sq
  refine ⟨fun β ↦ ?_, ?_, ?_, ?_⟩
  · rw [odeDeriv_monomial_eq_sum_elementaryShift]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkpos : 0 < β k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    rw [MvPolynomial.elementaryShift_monomial, ite_eq_left hkpos, MvPolynomial.pderiv_monomial,
      mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, one_mul, add_comm]
  · have hsupp : z1.support.filter (0 < ·) = {1} := by
      ext k; simp [z1, Finset.mem_filter]; aesop
    rw [odeDerivAdj_monomial_eq_sum_pderiv, hsupp, Finset.sum_singleton]
    have hz1_0 : z1 0 = 0 := by simp [z1]
    have hz1_1 : z1 1 = 1 := by simp [z1]
    rw [show (1 : ℕ) - 1 = 0 from rfl, hz1_0, hz1_1, Nat.cast_one, div_one, mul_one,
      one_smul, MvPolynomial.pderiv_monomial, hz1_1, Nat.cast_one, one_mul, tsub_self,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_zero]
  · have hne01 : (0 : ℕ) ≠ 1 := by decide
    have hsupp : z0z1.support.filter (0 < ·) = {1} := by
      have hs : z0z1.support = {0, 1} := by
        rw [show z0z1 = Finsupp.single 0 1 + Finsupp.single 1 1 from rfl,
          Finsupp.support_add_eq (by simp [hne01]), Finsupp.support_single _ one_ne_zero,
          Finsupp.support_single _ one_ne_zero]; rfl
      ext k; simp [hs, Finset.mem_filter]; omega
    rw [odeDerivAdj_monomial_eq_sum_pderiv, hsupp, Finset.sum_singleton]
    have hz_0 : z0z1 0 = 1 := by simp [z0z1, z0, z1]
    have hz_1 : z0z1 1 = 1 := by simp [z0z1, z0, z1]
    have hsub : z0z1 - Finsupp.single 1 1 = z0 := by
      rw [show z0z1 = z0 + z1 from rfl]; exact add_tsub_cancel_right _ _
    rw [show (1 : ℕ) - 1 = 0 from rfl, hz_0, hz_1, Nat.cast_one, div_one, one_mul,
      MvPolynomial.pderiv_monomial, one_mul, hz_1, Nat.cast_one, hsub, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one, ← two_nsmul]
    norm_num [z0sq, z0]
  · have h1 : (odeDerivAdj 𝕜 (MvPolynomial.monomial z1 1)).coeff z0 = 1 := by
      have hsupp : z1.support.filter (0 < ·) = {1} := by
        ext k; simp [z1, Finset.mem_filter]; aesop
      rw [odeDerivAdj_monomial, hsupp, Finset.sum_singleton,
        MvPolynomial.elementaryShiftAdjoint_monomial, ite_eq_left (by simp [z1]), tsub_self]
      simp [z0]
    have h2 : (odeDerivAdj 𝕜 (MvPolynomial.monomial z0z1 1)).coeff z0sq = 2 := by
      have hne01 : (0 : ℕ) ≠ 1 := by decide
      have hsupp : z0z1.support.filter (0 < ·) = {1} := by
        have hs : z0z1.support = {0, 1} := by
          rw [show z0z1 = Finsupp.single 0 1 + Finsupp.single 1 1 from rfl,
            Finsupp.support_add_eq (by simp [hne01]), Finsupp.support_single _ one_ne_zero,
            Finsupp.support_single _ one_ne_zero]; rfl
        ext k; simp [hs, Finset.mem_filter]; omega
      rw [odeDerivAdj_monomial, hsupp, Finset.sum_singleton,
        MvPolynomial.elementaryShiftAdjoint_monomial, ite_eq_left (by simp [z0z1, z0, z1])]
      have hsub : z0z1 - Finsupp.single 1 1 + Finsupp.single 0 1 = z0sq := by
        rw [show z0z1 = z0 + z1 from rfl, add_tsub_cancel_right, ← two_nsmul]
      rw [show (1 : ℕ) - 1 = 0 from rfl, hsub]
      simp [z0sq, z0]
    rw [h1, h2]
    intro h
    norm_num at h

end EcSpanAndWitness

end Ode

/-! ### 2. SPDE Word-Algebra Example Witness -/

namespace Spde

/-- Exact word-algebra and population witness for Example `\label{ex_multi_index}` (lines
3205–3232): `b_2 b_5 \mathbf{n}_1^2 \mathbf{n}_2^3 \mathbf{n}_3 = \mathrm{canonElem}\, u_1\, v_1`
(`|w_1| = 6`), `\mathbf{n}_1 \mathbf{n}_4^2 = \mathrm{canonElem}\, 0\, v_2` (`|w_2| = 3`),
`\emptyset` (`|w_3| = 0`), their images under `spdeVar`, and the populated multi-index
`z_{(\mathfrak{l}, w_1)}^2 z_{(\mathfrak{l}, w_2)}^3 z_{(\mathfrak{l}, w_3)}^{17}`. -/
theorem exMultiIndex_canonElem_witness (L R : Type*) [CommRing R] (l : L) :
    let u₁ : Fin 6 → ℕ := Pi.single 2 1 + Pi.single 5 1
    let n₁ : Fin 6 → ℕ := Pi.single 0 1
    let n₂ : Fin 6 → ℕ := Pi.single 1 1
    let n₃ : Fin 6 → ℕ := Pi.single 2 1
    let n₄ : Fin 6 → ℕ := Pi.single 3 1
    let v₁ : (Fin 6 → ℕ) →₀ ℕ :=
      2 • Finsupp.single n₁ 1 + 3 • Finsupp.single n₂ 1 + Finsupp.single n₃ 1
    let v₂ : (Fin 6 → ℕ) →₀ ℕ := Finsupp.single n₁ 1 + 2 • Finsupp.single n₄ 1
    let w₁ : CanonWord 5 := (u₁, v₁)
    let w₂ : CanonWord 5 := (0, v₂)
    let w₃ : CanonWord 5 := (0, 0)
    let alg₁ : SpdeAlg R 5 :=
      genB 2 * genB 5 * genN n₁ * genN n₁ * genN n₂ * genN n₂ * genN n₂ * genN n₃
    let alg₂ : SpdeAlg R 5 := genN n₁ * genN n₄ * genN n₄
    alg₁ = canonElem u₁ v₁ ∧
      alg₂ = canonElem 0 v₂ ∧
      spdeVar (L := L) l alg₁ = MvPolynomial.X (l, w₁) ∧
      spdeVar (L := L) l alg₂ = MvPolynomial.X (l, w₂) ∧
      spdeVar (L := L) l (1 : SpdeAlg R 5) = MvPolynomial.X (l, w₃) ∧
      canonLength w₁ = 6 ∧ canonLength w₂ = 3 ∧ canonLength w₃ = 0 ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      IsSpdePopulated (2 • Finsupp.single (l, w₁) 1 + 3 • Finsupp.single (l, w₂) 1 +
        17 • Finsupp.single (l, w₃) 1) := by
  intro u₁ n₁ n₂ n₃ n₄ v₁ v₂ w₁ w₂ w₃ alg₁ alg₂
  have halg1 : alg₁ = canonElem u₁ v₁ := by
    have hassoc :
        alg₁ = genB 2 * (genB 5 *
          (genN n₁ * genN n₁ * genN n₂ * genN n₂ * genN n₂ * genN n₃)) := by
      dsimp only [alg₁]; simp only [mul_assoc]
    have hN : (genN n₁ : SpdeAlg R 5) * genN n₁ * genN n₂ * genN n₂ * genN n₂ * genN n₃ =
        canonElem 0 v₁ := by
      nth_rw 1 [← canonElem_single_n n₁]
      rw [canonElem_mul_genN, canonElem_mul_genN, canonElem_mul_genN, canonElem_mul_genN,
        canonElem_mul_genN]
      congr 1; ext x
      simp only [v₁, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      omega
    rw [hassoc, hN, genB_mul_canonElem, genB_mul_canonElem]
    congr 1; ext i; simp [u₁, add_comm]
  have halg2 : alg₂ = canonElem 0 v₂ := by
    dsimp only [alg₂]
    nth_rw 1 [← canonElem_single_n n₁]
    rw [canonElem_mul_genN, canonElem_mul_genN]
    congr 1
    simp only [v₂, two_smul]; abel
  have hw0 : ∀ u : Fin 6 → ℕ, canonLength (u, (0 : (Fin 6 → ℕ) →₀ ℕ)) = 0 := fun u ↦ by
    rw [← zero_add u, canonLength_add_b]; exact canonLength_zero
  have hlen1 : canonLength w₁ = 6 := by
    dsimp only [w₁, v₁]
    rw [show (2 • Finsupp.single n₁ 1 + 3 • Finsupp.single n₂ 1 + Finsupp.single n₃ 1 :
        (Fin 6 → ℕ) →₀ ℕ) =
      0 + Finsupp.single n₁ 1 + Finsupp.single n₁ 1 + Finsupp.single n₂ 1 +
        Finsupp.single n₂ 1 + Finsupp.single n₂ 1 + Finsupp.single n₃ 1 by
      ext x
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
      omega]
    simp only [canonLength_add_single_n, hw0]
  have hlen2 : canonLength w₂ = 3 := by
    dsimp only [w₂, v₂]
    rw [show (Finsupp.single n₁ 1 + 2 • Finsupp.single n₄ 1 : (Fin 6 → ℕ) →₀ ℕ) =
      0 + Finsupp.single n₁ 1 + Finsupp.single n₄ 1 + Finsupp.single n₄ 1 by
      ext x
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
      omega]
    simp only [canonLength_add_single_n, hw0]
  have hlen3 : canonLength w₃ = 0 := canonLength_zero
  have hne12 : w₁ ≠ w₂ := fun h ↦ by
    have := congrArg canonLength h; omega
  have hne13 : w₁ ≠ w₃ := fun h ↦ by
    have := congrArg canonLength h; omega
  have hne23 : w₂ ≠ w₃ := fun h ↦ by
    have := congrArg canonLength h; omega
  refine ⟨halg1, halg2, ?_, ?_, ?_, hlen1, hlen2, hlen3, hne12, hne13, hne23, ?_⟩
  · rw [halg1, spdeVar_canonElem]
  · rw [halg2, spdeVar_canonElem]
  · rw [spdeVar_one]; rfl
  · exact isSpdePopulated_exMultiIndex l

end Spde

/-! ### 3. Top-Level Synthesis -/

section MainTheorem

/-- Top-level synthesis of Theorem `\label{main_theorem}` (lines 2453–2475) of Y. Bruned and
Y. Hou, *Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`):

1. **Derivations and exact adjoints** (`\eqref{derivation_ODE}`, `\eqref{derivations_reg}`):
`Ode.odeDeriv`/`Ode.odeDerivAdj`,
   `Spde.spdePartial`/`Spde.spdePartialAdj`, `Spde.spdeDeriv`/`Spde.spdeDerivAdj`,
   `Spde.spdeForestDerivOp`/`Spde.spdeForestAdjOp`, and `Spde.spdeWordOp`/`Spde.spdeWordOpAdj`.
2. **ODE LOT coproduct**: equality of direct
   and adjoint explicit formulas (`Ode.lotCoprod`, `Ode.lotCoprodAlt`), `starTwoPair` duality,
   and uniqueness.
3. **ODE extraction-contraction coproduct**:
   equality of direct and adjoint explicit formulas (`Ode.ecCoprod`, `Ode.ecCoprodAlt`),
   `starOne` duality, and span uniqueness.
4. **SPDE LOT coproduct**: equality of truncated direct
   and adjoint explicit formulas (`Spde.spdeLotBox`, `Spde.spdeLotBoxAlt`), `spdeStarTwoPair`
   duality, stabilization under enlarging the decoration box `S_N`, and span uniqueness.
5. **SPDE extraction-contraction coproduct**: equality of truncated direct and adjoint explicit
formulas
   (`Spde.spdeEcBox`, `Spde.spdeEcBoxAlt`), `spdeStarOne` duality, stabilization under enlarging
   the word box `S_W`, and span uniqueness. -/
theorem main_theorem (L 𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] [Zero L] (d : ℕ) :
    ((∀ p q : MvPolynomial ℕ 𝕜, Ode.pair (Ode.odeDeriv 𝕜 p) q = Ode.pair p (Ode.odeDerivAdj 𝕜 q)) ∧
      (∀ β : ℕ →₀ ℕ, Ode.odeDerivAdj 𝕜 (MvPolynomial.monomial β 1) =
        ∑ k ∈ β.support.filter (0 < ·),
          ((k : 𝕜) * (((β (k - 1) + 1 : ℕ) : 𝕜) / (β k : 𝕜))) •
            (MvPolynomial.X (k - 1) * MvPolynomial.pderiv k (MvPolynomial.monomial β 1))) ∧
      (∀ (i : Fin (d + 1)) (p q : MvPolynomial (L × Spde.CanonWord d) 𝕜),
        Spde.spdePair (Spde.spdePartial L 𝕜 i p) q =
          Spde.spdePair p (Spde.spdePartialAdj L 𝕜 i q)) ∧
      (∀ (n : Fin (d + 1) → ℕ) (p q : MvPolynomial (L × Spde.CanonWord d) 𝕜),
        Spde.spdePair (Spde.spdeDeriv L 𝕜 n p) q = Spde.spdePair p (Spde.spdeDerivAdj L 𝕜 n q)) ∧
      (∀ (f : Spde.SpdeForestVar L d →₀ ℕ) (p q : MvPolynomial (L × Spde.CanonWord d) 𝕜),
        Spde.spdePair (Spde.spdeForestDerivOp L 𝕜 f p) q =
          Spde.spdePair p (Spde.spdeForestAdjOp L 𝕜 f q)) ∧
      (∀ (w : Spde.CanonWord d) (p q : MvPolynomial (L × Spde.CanonWord d) 𝕜),
        Spde.spdePair (Spde.spdeWordOp L 𝕜 w p) q =
          Spde.spdePair p (Spde.spdeWordOpAdj L 𝕜 w q))) ∧
    ((∀ β : Ode.Populated, Ode.lotCoprod (𝕜 := 𝕜) β = Ode.lotCoprodAlt (𝕜 := 𝕜) β) ∧
      (∀ (f : Ode.Populated →₀ ℕ) (q : MvPolynomial ℕ 𝕜) (β : Ode.Populated),
        Ode.tensorPair (Ode.forestBasis f ⊗ₜ[𝕜] q) (Ode.lotCoprod (𝕜 := 𝕜) β) =
          Ode.starTwoPair f q β) ∧
      (∀ (β : Ode.Populated) (x : MvPolynomial Ode.Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜),
        (∀ f q, Ode.tensorPair (Ode.forestBasis f ⊗ₜ[𝕜] q) x = Ode.starTwoPair f q β) →
        x = Ode.lotCoprod (𝕜 := 𝕜) β)) ∧
    ((∀ β : Ode.Populated, Ode.ecCoprod (𝕜 := 𝕜) β = Ode.ecCoprodAlt (𝕜 := 𝕜) β) ∧
      (∀ (f : Ode.Populated →₀ ℕ), f ≠ 0 → ∀ (α β : Ode.Populated),
        Ode.odeNorm α.1 = Ode.forestLength f →
        Ode.tensorPair (Ode.forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 1)
            (Ode.ecCoprod (𝕜 := 𝕜) β) =
          Ode.pair (Ode.starOne f (MvPolynomial.monomial α.1 1))
            (MvPolynomial.monomial β.1 1)) ∧
      (∀ (β : Ode.Populated) (X : MvPolynomial Ode.Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜),
        X ∈ Submodule.span 𝕜 (Ode.ecSpanSet 𝕜) →
        (∀ (f : Ode.Populated →₀ ℕ) (α : Ode.Populated),
          f ≠ 0 → Ode.odeNorm α.1 = Ode.forestLength f →
          Ode.tensorPair (Ode.forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 (1 : 𝕜)) X =
            Ode.pair (Ode.starOne f (MvPolynomial.monomial α.1 1))
              (MvPolynomial.monomial β.1 1)) →
        X = Ode.ecCoprod (𝕜 := 𝕜) β)) ∧
    ((∀ (β : Spde.SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)),
        Spde.spdeLotBox (𝕜 := 𝕜) β S_N = Spde.spdeLotBoxAlt (𝕜 := 𝕜) β S_N) ∧
      (∀ (f : Spde.SpdeForestVar L d →₀ ℕ) (S_N : Finset (Fin (d + 1) → ℕ)),
        (∀ p ∈ (Spde.spdeForestTrees f).support, p.2 ∈ S_N) →
        ∀ (q : MvPolynomial (L × Spde.CanonWord d) 𝕜) (β : Spde.SpdePopulated L d),
        Spde.spdeTensorPair (Spde.spdeForestBasis f ⊗ₜ[𝕜] q) (Spde.spdeLotBox (𝕜 := 𝕜) β S_N) =
          Spde.spdeStarTwoPair f q β) ∧
      (∀ (f : Spde.SpdeForestVar L d →₀ ℕ) {S_N S_N' : Finset (Fin (d + 1) → ℕ)}, S_N ⊆ S_N' →
        (∀ p ∈ (Spde.spdeForestTrees f).support, p.2 ∈ S_N) →
        ∀ (q : MvPolynomial (L × Spde.CanonWord d) 𝕜) (β : Spde.SpdePopulated L d),
        Spde.spdeTensorPair (Spde.spdeForestBasis f ⊗ₜ[𝕜] q) (Spde.spdeLotBox (𝕜 := 𝕜) β S_N') =
          Spde.spdeTensorPair (Spde.spdeForestBasis f ⊗ₜ[𝕜] q)
            (Spde.spdeLotBox (𝕜 := 𝕜) β S_N)) ∧
      (∀ (β : Spde.SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ))
          (x : MvPolynomial (Spde.SpdeForestVar L d) 𝕜 ⊗[𝕜]
            MvPolynomial (L × Spde.CanonWord d) 𝕜),
        x ∈ Submodule.span 𝕜 (Spde.spdeLotSpanSet L 𝕜) →
        (∀ βbar : Spde.SpdePopulated L d,
          Spde.spdeTensorPair
            ((1 : MvPolynomial (Spde.SpdeForestVar L d) 𝕜) ⊗ₜ[𝕜]
              MvPolynomial.monomial βbar.1 1) x =
            Spde.spdeStarTwoPair 0 (MvPolynomial.monomial βbar.1 1) β) →
        (∀ f : Spde.SpdeForestVar L d →₀ ℕ, f ≠ 0 →
          Spde.spdeTensorPair
            (Spde.spdeForestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial (L × Spde.CanonWord d) 𝕜)) x =
            Spde.spdeStarTwoPair f 1 β) →
        (∀ (f : Spde.SpdeForestVar L d →₀ ℕ) (βbar : Spde.SpdePopulated L d),
          f ≠ 0 →
          (∀ p ∈ (Spde.spdeForestTrees f).support, p.2 ∈ S_N) →
          Spde.spdeTensorPair
            (Spde.spdeForestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 1) x =
            Spde.spdeStarTwoPair f (MvPolynomial.monomial βbar.1 1) β) →
        (∀ (f : Spde.SpdeForestVar L d →₀ ℕ) (βbar : Spde.SpdePopulated L d),
          f ≠ 0 →
          (∃ p ∈ (Spde.spdeForestTrees f).support, p.2 ∉ S_N) →
          Spde.spdeTensorPair
            (Spde.spdeForestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 1) x = 0) →
        x = Spde.spdeLotBox (𝕜 := 𝕜) β S_N)) ∧
    ((∀ (β : Spde.SpdePopulated L d) (S_W : Finset (Spde.CanonWord d)),
        Spde.spdeEcBox L 𝕜 β S_W = Spde.spdeEcBoxAlt L 𝕜 β S_W) ∧
      (∀ (f : Spde.SpdePopulated L d →₀ ℕ), f ≠ 0 → ∀ (α : Spde.SpdeBaseZero L d),
        Spde.spdeNorm α.1 = Spde.spdeTreeLength f → ∀ (S_W : Finset (Spde.CanonWord d)),
        (∀ x ∈ α.1.support, x.2 ∈ S_W) → ∀ (β : Spde.SpdePopulated L d),
        Spde.spdeEcTensorPair (Spde.spdeTreeBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 1)
            (Spde.spdeEcBox L 𝕜 β S_W) =
          Spde.spdePair (Spde.spdeStarOne f (MvPolynomial.monomial α.1 1))
            (MvPolynomial.monomial β.1 1)) ∧
      (∀ (f : Spde.SpdePopulated L d →₀ ℕ), f ≠ 0 → ∀ (α : Spde.SpdeBaseZero L d),
        Spde.spdeNorm α.1 = Spde.spdeTreeLength f → ∀ {S_W S_W' : Finset (Spde.CanonWord d)},
        S_W ⊆ S_W' → (∀ x ∈ α.1.support, x.2 ∈ S_W) → ∀ (β : Spde.SpdePopulated L d),
        Spde.spdeEcTensorPair (Spde.spdeTreeBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 1)
            (Spde.spdeEcBox L 𝕜 β S_W) =
          Spde.spdeEcTensorPair (Spde.spdeTreeBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 1)
            (Spde.spdeEcBox L 𝕜 β S_W')) ∧
      (∀ (β : Spde.SpdePopulated L d) (S_W : Finset (Spde.CanonWord d))
          (X : MvPolynomial (Spde.SpdePopulated L d) 𝕜 ⊗[𝕜]
            MvPolynomial (L × Spde.CanonWord d) 𝕜),
        X ∈ Submodule.span 𝕜 (Spde.spdeEcSpanSet L 𝕜 S_W) →
        (∀ (f : Spde.SpdePopulated L d →₀ ℕ) (α : Spde.SpdeBaseZero L d),
          f ≠ 0 → Spde.spdeNorm α.1 = Spde.spdeTreeLength f →
          (∀ x ∈ α.1.support, x.2 ∈ S_W) →
          Spde.spdeEcTensorPair (Spde.spdeTreeBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 1) X =
            Spde.spdePair (Spde.spdeStarOne f (MvPolynomial.monomial α.1 1))
              (MvPolynomial.monomial β.1 1)) →
        X = Spde.spdeEcBox L 𝕜 β S_W)) :=
  ⟨⟨Ode.pair_odeDeriv_eq_pair_odeDerivAdj, Ode.odeDerivAdj_monomial_eq_sum_pderiv,
      Spde.spdePair_spdePartial_eq, Spde.spdePair_spdeDeriv_eq, Spde.spdePair_spdeForestDerivOp_eq,
      Spde.spdePair_spdeWordOp_eq⟩,
    ⟨Ode.lotCoprod_eq_lotCoprodAlt, Ode.tensorPair_lotCoprod_starTwoPair,
      fun _ _ h ↦ Ode.lotCoprod_eq_of_forall_tensorPair_eq h⟩,
    ⟨Ode.ecCoprod_eq_ecCoprodAlt, fun _ hf _ _ hn ↦ Ode.tensorPair_ecCoprod hf hn _,
      fun β _ hX hpair ↦ Ode.ecCoprod_eq_of_tensorPair_eq β hX hpair⟩,
    ⟨Spde.spdeLotBox_eq_spdeLotBoxAlt, fun _ _ hSN q β ↦
        Spde.spdeTensorPair_spdeLotBox_starTwoPair hSN q β,
      fun _ _ _ hsub hSN q β ↦ Spde.spdeTensorPair_spdeLotBox_stabilize hsub hSN q β,
      fun _ _ _ hx h1 h2 h3 h4 ↦ Spde.spdeLotBox_eq_of_tensorPair_eq hx h1 h2 h3 h4⟩,
    ⟨Spde.spdeEcBox_eq_spdeEcBoxAlt, fun _ hf _ hn _ hα β ↦
        Spde.tensorPair_spdeEcBox hf hn hα β,
      fun _ hf _ hn _ _ hsub hα β ↦ Spde.spdeEcTensorPair_spdeEcBox_stabilize hf hn hsub hα β,
      fun β _ _ hX hpair ↦ Spde.spdeEcBox_eq_of_tensorPair_eq β hX hpair⟩⟩

/-- Bundled witness verification across ODE and SPDE examples, non-trivial pairings, and the five
formalized formalization-note discrepancies over any characteristic-zero field `𝕜`. -/
theorem main_theorem_witnesses (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (Ode.tensorPair
        (Ode.forestBasis (Finsupp.single ⟨Finsupp.single 0 1, Ode.isPopulated_single_zero⟩ 1) ⊗ₜ[𝕜]
          MvPolynomial.monomial (Finsupp.single 0 1) 1)
        (Ode.ecCoprod (𝕜 := 𝕜) ⟨Finsupp.single 0 1, Ode.isPopulated_single_zero⟩) ≠ 0) ∧
      (Spde.spdeEcTensorPair
        (Spde.spdeTreeBasis (Finsupp.single ⟨Finsupp.single ((), ((0, 0) : Spde.CanonWord 0)) 1,
          Spde.isSpdePopulated_single_b () 0⟩ 1) ⊗ₜ[𝕜]
            MvPolynomial.monomial (Finsupp.single ((), ((0, 0) : Spde.CanonWord 0)) 1) 1)
        (Spde.spdeEcBox Unit 𝕜
          ⟨Finsupp.single ((), ((0, 0) : Spde.CanonWord 0)) 1,
            Spde.isSpdePopulated_single_b () 0⟩
          {((0, 0) : Spde.CanonWord 0)}) ≠ 0) ∧
      (¬ Ode.IsPopulated (2 • Finsupp.single 0 1 + Finsupp.single 1 1)) ∧
      ((Ode.odeDerivAdj 𝕜 (MvPolynomial.monomial (Finsupp.single 1 1) 1)).coeff
          (Finsupp.single 0 1) ≠
        (Ode.odeDerivAdj 𝕜
          (MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1)).coeff
          (2 • Finsupp.single 0 1)) ∧
      (∀ x : Unit × Spde.CanonWord 1,
        spdePartialSumPow Unit 𝕜 ![0, 0] (MvPolynomial.X x) ≠
          Spde.spdePartialPow Unit 𝕜 ![0, 0] (MvPolynomial.X x)) :=
  ⟨(Ode.ecCoprod_witness 𝕜).2.2.2,
    (Spde.spdeEcBox_witness (𝕜 := 𝕜)).2.2.2,
    example_EC_printed_unpopulated,
    (Ode.odeDerivAdj_coeff_depends_on_target 𝕜).2.2.2,
    fun x ↦ (spdePartialSumPow_zero_ne x).2.2⟩

end MainTheorem

end Papers.arxiv_2405_11314
