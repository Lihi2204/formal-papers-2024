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

public import Papers.arxiv_2405_11314.OdeCoproducts

/-!
# Extraction-Contraction Coproduct `Δ⁻`, Insertion `▸`, and Simultaneous Insertion `⋆_1`

Section 3.4 of Y. Bruned and Y. Hou, *Multi-indices coproducts from ODEs to singular SPDEs*
(`arXiv:2405.11314`, `Explicit_formulae_coproduct_Main.tex`,
lines 2879–3133): single insertion `▸` (`\eqref{insertion_product}`), simultaneous insertion
`⋆_1` (`\eqref{multiple_insertion}`, `\eqref{convention2}`), extraction-contraction coproduct
`Δ⁻`, Example `\label{example_EC}`, and the
adjoint remark (lines 3121–3132).

## Formalization Notes

- Example `\label{example_EC}` (`arXiv:2405.11314`, line 3030) prints `z_0^2 z_1 ⊗ z_0` and
  `z_0 ⊙ z_0 ⊙ z_0 ⊗ z_0^2 z_1`, whereas lines 3013–3021 for `z^β = z_0^2 z_2` give
  `z_0^2 z_2 ⊗ z_0` and `z_0 ⊙ z_0 ⊙ z_0 ⊗ z_0^2 z_2` (`not_isPopulated_z0sq_z1`).
  `ecCoprod_exEC` formalizes the corrected identity with `z_0^2 z_2`.
-/

@[expose] public section

namespace Papers.arxiv_2405_11314.Ode

open scoped TensorProduct

/-! ### 1. Single Insertion `▸` -/

section SingleInsertion

private lemma odeDeriv_single_zero {R : Type*} [CommSemiring R] :
    odeDeriv R (MvPolynomial.monomial (Finsupp.single 0 1) (1 : R)) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
  rw [odeDeriv_monomial_eq_sum_elementaryShift, Finsupp.support_single 0 one_ne_zero,
    Finset.sum_singleton, MvPolynomial.elementaryShift_monomial, ite_eq_left (by simp)]; simp

/-- Single-variable insertion `p ▸ q = \sum_k (D^k p)(\partial_{z_k} q)`
(`\eqref{insertion_product}`). -/
noncomputable def insertProd {R : Type*} [CommSemiring R] (p q : MvPolynomial ℕ R) :
    MvPolynomial ℕ R := ∑ k ∈ q.vars, (odeDeriv R)^[k] p * MvPolynomial.pderiv k q

/-- Definitional expansion of `insertProd`. -/
theorem insertProd_def {R : Type*} [CommSemiring R] (p q : MvPolynomial ℕ R) :
    insertProd p q = ∑ k ∈ q.vars, (odeDeriv R)^[k] p * MvPolynomial.pderiv k q := rfl

/-- `insertProd p q` can be summed over any finite set `s ⊇ q.vars`. -/
theorem insertProd_eq_sum_of_vars_subset {R : Type*} [CommSemiring R] (p q : MvPolynomial ℕ R)
    {s : Finset ℕ} (hs : q.vars ⊆ s) :
    insertProd p q = ∑ k ∈ s, (odeDeriv R)^[k] p * MvPolynomial.pderiv k q :=
  Finset.sum_subset hs fun _ _ hk ↦ by
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hk, mul_zero]

/-- Explicit monomial expansion of `insertProd` on `monomial β a` and `monomial α b`. -/
theorem insertProd_monomial {R : Type*} [CommSemiring R] (β α : ℕ →₀ ℕ) (a b : R) :
    insertProd (MvPolynomial.monomial β a) (MvPolynomial.monomial α b) =
      ∑ k ∈ α.support, (odeDeriv R)^[k] (MvPolynomial.monomial β a) *
        MvPolynomial.monomial (α - Finsupp.single k 1) ((α k : R) * b) := by
  have hvars : (MvPolynomial.monomial α b).vars ⊆ α.support := fun k hk ↦ by
    obtain ⟨_, hδ, hkδ⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hk
    rwa [← Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hδ)]
  rw [insertProd_eq_sum_of_vars_subset _ _ hvars]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [MvPolynomial.pderiv_monomial, mul_comm b]

/-- Monomials in `insertProd (monomial β a) (monomial α b)` are populated when `β, α` are. -/
theorem fertility_of_mem_support_insertProd {R : Type*} [CommSemiring R] {β α γ : ℕ →₀ ℕ}
    {a b : R} (hβ : IsPopulated β) (hα : IsPopulated α)
    (hγ : γ ∈ (insertProd (MvPolynomial.monomial β a) (MvPolynomial.monomial α b)).support) :
    IsPopulated γ := by
  classical
  rw [insertProd_monomial] at hγ
  obtain ⟨k, hk, hγk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hsum⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hγk)
  have hle : Finsupp.single k 1 ≤ α :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
  have hαs : fertility α = fertility (α - Finsupp.single k 1) + (1 - (k : ℤ)) := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle, fertility_add, fertility_single]; simp
  rw [isPopulated_iff] at hα hβ; rw [isPopulated_iff, ← hsum, fertility_add,
    fertility_of_mem_support_iterate_odeDeriv k hδ₁, hβ,
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hδ₂)]; linarith

/-- Witness: `z_0 ▸ (z_0 z_1) = 2 z_0 z_1`, while `1 ▸ z_0 = 1` is unpopulated. -/
theorem insertProd_witness {R : Type*} [CommSemiring R] :
    let z0 : ℕ →₀ ℕ := Finsupp.single 0 1
    let z0z1 : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    insertProd (MvPolynomial.monomial z0 (1 : R)) (MvPolynomial.monomial z0z1 1) =
        MvPolynomial.monomial z0z1 2 ∧
      insertProd (1 : MvPolynomial ℕ R) (MvPolynomial.monomial z0 1) = 1 ∧
      ¬ IsPopulated (0 : ℕ →₀ ℕ) := by
  intro z0 z0z1; refine ⟨?_, ?_, not_isPopulated_zero⟩
  · have hsupp : z0z1.support = {0, 1} := by ext k; rcases k with _ | _ | k <;> simp [z0z1]
    rw [insertProd_monomial, hsupp, Finset.sum_pair (by decide), Function.iterate_zero_apply,
      Function.iterate_one, odeDeriv_single_zero, add_tsub_cancel_left, add_tsub_cancel_right,
      show z0z1 0 = 1 by simp [z0z1], show z0z1 1 = 1 by simp [z0z1], Nat.cast_one, one_mul,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      add_comm (Finsupp.single 1 1) z0, ← map_add (MvPolynomial.monomial z0z1)]; norm_num
  · rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', insertProd_monomial,
      Finsupp.support_single 0 one_ne_zero, Finset.sum_singleton, Function.iterate_zero_apply,
      MvPolynomial.monomial_zero', map_one, one_mul, tsub_self, Finsupp.single_eq_same,
      Nat.cast_one, mul_one, MvPolynomial.monomial_zero', map_one]

end SingleInsertion

/-! ### 2. Simultaneous Insertion `⋆_1` -/

section SimultaneousInsertion

private lemma foldlPderiv_perm {R : Type*} [CommSemiring R] {l₁ l₂ : List ℕ}
    (h : List.Perm l₁ l₂) (q : MvPolynomial ℕ R) :
    MvPolynomial.foldlPderiv l₁ q = MvPolynomial.foldlPderiv l₂ q := by
  rw [MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv,
    MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv, (h.map _).sum_eq]

private lemma exists_perm_of_ofFn_perm {γ : Type*} :
    ∀ {n : ℕ} (g f : Fin n → γ), List.Perm (List.ofFn g) (List.ofFn f) →
      ∃ π : Equiv.Perm (Fin n), g ∘ π = f
  | 0, _, _, _ => ⟨1, funext fun i ↦ Fin.elim0 i⟩
  | n + 1, g, f, h => by
    classical
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (h.symm.subset (List.mem_ofFn.mpr ⟨0, rfl⟩))
    let τ := Equiv.swap (0 : Fin (n + 1)) j
    have hg0 : (g ∘ τ) 0 = f 0 := by simp [τ, hj]
    have hτ := (Equiv.Perm.ofFn_comp_perm τ g).trans h
    rw [List.ofFn_succ, List.ofFn_succ, hg0] at hτ
    obtain ⟨π', hπ'⟩ := exists_perm_of_ofFn_perm _ _ ((List.perm_cons (f 0)).mp hτ)
    let π₁ : Equiv.Perm (Fin (n + 1)) := ⟨Fin.cases 0 (fun i ↦ (π' i).succ),
      Fin.cases 0 (fun i ↦ (π'.symm i).succ), fun k ↦ Fin.cases rfl (fun _ ↦ by simp) k,
      fun k ↦ Fin.cases rfl (fun _ ↦ by simp) k⟩
    exact ⟨τ * π₁, funext fun k ↦ Fin.cases (by simpa [π₁] using hg0)
      (fun i ↦ by simpa [π₁] using congrFun hπ' i) k⟩

/-- Two `n`-tuples represent the same forest iff they differ by a permutation of `Fin n`. -/
theorem ofTuple_eq_ofTuple_iff_exists_perm {n : ℕ} (g₁ g₂ : Fin n → Populated) :
    ofTuple g₁ = ofTuple g₂ ↔ ∃ σ : Equiv.Perm (Fin n), g₁ ∘ σ = g₂ :=
  ⟨fun h ↦ exists_perm_of_ofFn_perm g₁ g₂ (Multiset.coe_eq_coe.mp (by
      simpa only [ofTuple_def, Multiset.toFinsupp_toMultiset] using
        congrArg Finsupp.toMultiset h)),
    fun ⟨σ, hσ⟩ ↦ by
      subst hσ; rw [ofTuple_def, ofTuple_def]
      exact congrArg Multiset.toFinsupp
        (Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ g₁).symm)⟩

/-- Simultaneous insertion `⋆_1` of `g : Fin n → Populated` into `q`
(`\eqref{multiple_insertion}`). -/
noncomputable def starOneTuple {R : Type*} [CommSemiring R] {n : ℕ} (g : Fin n → Populated)
    (q : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ q.vars),
    (∏ i : Fin n, (odeDeriv R)^[k i] (MvPolynomial.monomial (g i).1 (1 : R))) *
      MvPolynomial.foldlPderiv (List.ofFn k) q

/-- Definitional expansion of `starOneTuple`. -/
theorem starOneTuple_def {R : Type*} [CommSemiring R] {n : ℕ} (g : Fin n → Populated)
    (q : MvPolynomial ℕ R) :
    starOneTuple g q = ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ q.vars),
      (∏ i : Fin n, (odeDeriv R)^[k i] (MvPolynomial.monomial (g i).1 (1 : R))) *
        MvPolynomial.foldlPderiv (List.ofFn k) q := rfl

/-- `starOneTuple g q` can be summed over `Fintype.piFinset (fun _ ↦ s)` for `s ⊇ q.vars`. -/
theorem starOneTuple_eq_sum_of_vars_subset {R : Type*} [CommSemiring R] {n : ℕ}
    (g : Fin n → Populated) (q : MvPolynomial ℕ R) {s : Finset ℕ} (hs : q.vars ⊆ s) :
    starOneTuple g q = ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ s),
      (∏ i : Fin n, (odeDeriv R)^[k i] (MvPolynomial.monomial (g i).1 (1 : R))) *
        MvPolynomial.foldlPderiv (List.ofFn k) q := by
  refine Finset.sum_subset (fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦
    hs (Fintype.mem_piFinset.mp hk i)) fun k _ hk ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin n, k i ∉ q.vars := by
    by_contra hall; push Not at hall; exact hk (Fintype.mem_piFinset.mpr hall)
  rw [foldlPderiv_perm (List.perm_cons_erase (List.mem_ofFn.mpr ⟨i, rfl⟩)),
    MvPolynomial.foldlPderiv_cons, MvPolynomial.pderiv_eq_zero_of_notMem_vars hi,
    MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv, map_zero, smul_zero,
    mul_zero]

/-- Reindexing `starOneTuple` along `Fin.cast`. -/
theorem starOneTuple_cast {R : Type*} [CommSemiring R] {m n : ℕ} (h : m = n)
    (g : Fin m → Populated) (q : MvPolynomial ℕ R) :
    starOneTuple (g ∘ Fin.cast h.symm) q = starOneTuple g q := by subst h; rfl

/-- Permutation invariance of `starOneTuple` under permuting `g`. -/
theorem starOneTuple_comp_equiv {R : Type*} [CommSemiring R] {n : ℕ} (g : Fin n → Populated)
    (σ : Equiv.Perm (Fin n)) (q : MvPolynomial ℕ R) :
    starOneTuple (g ∘ σ) q = starOneTuple g q := by
  rw [starOneTuple_def, starOneTuple_def]
  refine Finset.sum_nbij (fun k ↦ k ∘ σ.symm)
    (fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hk (σ.symm i))
    (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq (σ i))
    (fun k hk ↦ ⟨k ∘ σ, Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hk (σ i),
      funext fun i ↦ by simp⟩) fun k _ ↦ ?_
  rw [(Equiv.prod_comp σ fun i ↦ (odeDeriv R)^[(k ∘ σ.symm) i]
      (MvPolynomial.monomial (g i).1 (1 : R))).symm,
    foldlPderiv_perm (Equiv.Perm.ofFn_comp_perm σ.symm k) q]
  simp

/-- Canonical ordered tuple representative of a forest `f : Populated →₀ ℕ`. -/
noncomputable def repTuple (f : Populated →₀ ℕ) : Fin (forestLength f) → Populated :=
  have hl : f.toMultiset.toList.length = forestLength f := by
    rw [forestLength_def, Finsupp.degree_apply, Multiset.length_toList, Finsupp.card_toMultiset]
    rfl
  fun i ↦ f.toMultiset.toList[i.1]'(by omega)

/-- Reconstructing the forest from `repTuple f` recovers `f`. -/
@[simp, grind =]
theorem ofTuple_repTuple (f : Populated →₀ ℕ) : ofTuple (repTuple f) = f := by
  rw [ofTuple_def]
  have hlist : List.ofFn (repTuple f) = f.toMultiset.toList :=
    List.ext_getElem (by
      rw [List.length_ofFn, forestLength_def, Finsupp.degree_apply, Multiset.length_toList,
        Finsupp.card_toMultiset]; rfl) fun _ _ _ ↦ by simp [repTuple]
  rw [hlist, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]

private lemma ofTuple_comp_cast {m n : ℕ} (h : m = n) (g : Fin m → Populated) :
    ofTuple (g ∘ Fin.cast h.symm) = ofTuple g := by subst h; rfl

/-- Simultaneous insertion `⋆_1` of an unordered forest `f` into `q`
(`\eqref{multiple_insertion}`). -/
noncomputable def starOne {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ)
    (q : MvPolynomial ℕ R) : MvPolynomial ℕ R := starOneTuple (repTuple f) q

/-- Definitional expansion of `starOne`. -/
theorem starOne_def {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ) (q : MvPolynomial ℕ R) :
    starOne f q = starOneTuple (repTuple f) q := rfl

/-- `starOne (ofTuple g) q = starOneTuple g q` for any ordered representative `g`. -/
theorem starOne_ofTuple {R : Type*} [CommSemiring R] {n : ℕ} (g : Fin n → Populated)
    (q : MvPolynomial ℕ R) : starOne (ofTuple g) q = starOneTuple g q := by
  have hn : forestLength (ofTuple g) = n := forestLength_ofTuple g
  let g' : Fin n → Populated := repTuple (ofTuple g) ∘ Fin.cast hn.symm
  obtain ⟨σ, hσ⟩ := (ofTuple_eq_ofTuple_iff_exists_perm g' g).mp
    (by dsimp only [g']; rw [ofTuple_comp_cast hn, ofTuple_repTuple])
  have hcast : starOneTuple (repTuple (ofTuple g)) q = starOneTuple g' q :=
    (starOneTuple_cast hn (repTuple (ofTuple g)) q).symm
  rw [starOne_def, hcast, ← hσ, starOneTuple_comp_equiv]

/-- Empty-forest simultaneous insertion acts as the identity: `starOne 0 q = q`. -/
@[simp, grind =]
theorem starOne_zero {R : Type*} [CommSemiring R] (q : MvPolynomial ℕ R) :
    starOne (0 : Populated →₀ ℕ) q = q := by
  rw [(ofTuple_zero Fin.elim0).symm, starOne_ofTuple, starOneTuple_def]
  have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ q.vars) = {Fin.elim0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  rw [hpi, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    List.ofFn_zero, MvPolynomial.foldlPderiv_nil]

/-- Multi-index `z^\alpha = \prod_{i=1}^n z_{k_i}` associated to `k : Fin n → ℕ`. -/
noncomputable def tupleMultiIndex {n : ℕ} (k : Fin n → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (k i) 1

/-- Definitional expansion of `tupleMultiIndex`. -/
theorem tupleMultiIndex_def {n : ℕ} (k : Fin n → ℕ) :
    tupleMultiIndex k = ∑ i : Fin n, Finsupp.single (k i) 1 := rfl

/-- `tupleMultiIndex` on an empty tuple vanishes. -/
@[simp, grind =]
theorem tupleMultiIndex_zero (k : Fin 0 → ℕ) : tupleMultiIndex k = 0 := by
  simp [tupleMultiIndex_def]

/-- Norm of `tupleMultiIndex k` equals the tuple length `n`. -/
@[simp, grind =]
theorem odeNorm_tupleMultiIndex {n : ℕ} (k : Fin n → ℕ) : odeNorm (tupleMultiIndex k) = n := by
  rw [tupleMultiIndex_def, odeNorm_sum]; simp

/-- Permutation invariance of `tupleMultiIndex`. -/
theorem tupleMultiIndex_comp_equiv {n : ℕ} (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    tupleMultiIndex (k ∘ σ) = tupleMultiIndex k :=
  Equiv.sum_comp σ (fun i ↦ Finsupp.single (k i) 1)

/-- Under `odeNorm α = n`, `foldlPderiv (List.ofFn k) (monomial α 1)` equals
`C (degreeFactorialProd α : R)` when `tupleMultiIndex k = α` and `0` otherwise. -/
theorem foldlPderiv_ofFn_monomial_of_odeNorm {R : Type*} [CommSemiring R] {n : ℕ}
    (k : Fin n → ℕ) {α : ℕ →₀ ℕ} (hn : odeNorm α = n) :
    MvPolynomial.foldlPderiv (List.ofFn k) (MvPolynomial.monomial α (1 : R)) =
      if tupleMultiIndex k = α then MvPolynomial.C (MvPolynomial.degreeFactorialProd α : R)
      else 0 := by
  by_cases h : tupleMultiIndex k = α
  · rw [ite_eq_left h]
    simpa only [mul_one] using MvPolynomial.foldlPderiv_ofFn_monomial_eq_C (R := R) k h 1
  · rw [ite_eq_right h, MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv,
      show ((List.ofFn k).map fun i ↦ Finsupp.single i 1).sum = tupleMultiIndex k by
        rw [List.map_ofFn, List.sum_ofFn]; rfl, MvPolynomial.hasseDeriv_monomial]
    obtain ⟨j, hj, hlt⟩ : ∃ j ∈ (tupleMultiIndex k).support, α j < tupleMultiIndex k j := by
      by_contra hall; push Not at hall
      have hle : tupleMultiIndex k ≤ α := fun j ↦
        if hj : j ∈ (tupleMultiIndex k).support then hall j hj
        else by rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
      have hnorm : odeNorm α = odeNorm (tupleMultiIndex k) + odeNorm (α - tupleMultiIndex k) := by
        conv_lhs => rw [← tsub_add_cancel_of_le hle, add_comm, odeNorm_add]
      rw [odeNorm_tupleMultiIndex, hn] at hnorm
      exact h (by rw [← add_tsub_cancel_of_le hle,
        (odeNorm_eq_zero_iff _).mp (by omega : odeNorm (α - tupleMultiIndex k) = 0), add_zero])
    rw [Finsupp.prod, Finset.prod_eq_zero (f := fun a ↦ (α a).choose ((tupleMultiIndex k) a))
      hj (Nat.choose_eq_zero_of_lt hlt), Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero,
      smul_zero]

/-- Multiplicative splitting of `pair (u * v) (monomial β 1)` over `Finset.antidiagonal β`. -/
theorem pair_mul_monomial_one {R : Type*} [CommSemiring R] (u v : MvPolynomial ℕ R)
    (β : ℕ →₀ ℕ) :
    pair (u * v) (MvPolynomial.monomial β 1) = ∑ q ∈ Finset.antidiagonal β,
      pair u (MvPolynomial.monomial q.1 1) * pair v (MvPolynomial.monomial q.2 1) := by
  rw [pair_monomial_right, mul_one, MvPolynomial.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [pair_monomial_right, pair_monomial_right, mul_one, mul_one,
    ← Finset.mem_antidiagonal.mp hq, symFactor_add, Nat.cast_mul]; ring

/-- Multiplicative splitting of `pair (∏ i, p i) (monomial β 1)` over ordered
decompositions of `β`. -/
theorem pair_prod_monomial_one {R : Type*} [CommSemiring R] :
    ∀ (n : ℕ) (p : Fin n → MvPolynomial ℕ R) (β : ℕ →₀ ℕ),
      pair (∏ i : Fin n, p i) (MvPolynomial.monomial β 1) =
        ∑ hatβ ∈ Finsupp.orderedDecompositions n β,
          ∏ i : Fin n, pair (p i) (MvPolynomial.monomial (hatβ i) 1)
  | 0, _, β => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, pair_one_left,
      MvPolynomial.constantCoeff_monomial]; by_cases hβ : β = 0 <;> simp [hβ]
  | n + 1, p, β => by
    rw [Fin.prod_univ_succ, pair_mul_monomial_one]
    have hcons : Finsupp.orderedDecompositions (n + 1) β = (Finset.antidiagonal β).biUnion
        fun q ↦ (Finsupp.orderedDecompositions n q.2).image fun γ ↦ Fin.cons q.1 γ := rfl
    rw [hcons, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [pair_prod_monomial_one n (fun i : Fin n ↦ p i.succ) q.2, Finset.mul_sum,
        Finset.sum_image (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.succ)]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [Fin.prod_univ_succ]; simp
    · intro q₁ hq₁ q₂ hq₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro δ h1 h2; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      have h0 : q₁.1 = q₂.1 := (by simpa using congrFun h2' 0 : q₂.1 = q₁.1).symm
      exact hne (Prod.ext h0 (add_left_cancel ((Finset.mem_antidiagonal.mp hq₁).trans
        ((Finset.mem_antidiagonal.mp hq₂).symm.trans (by rw [h0])))))

/-- Every variable index `k` in a populated multi-index `α` satisfies `k < odeNorm α`. -/
theorem lt_odeNorm_of_mem_support_of_isPopulated {α : ℕ →₀ ℕ} (hα : IsPopulated α)
    {k : ℕ} (hk : k ∈ α.support) : k < odeNorm α := by
  by_cases hk0 : k = 0
  · subst hk0; exact hα.odeNorm_pos
  · have h0s : 0 ∈ α.support := Finsupp.mem_support_iff.mpr hα.pos_zero.ne'
    have hks : k ∈ α.support.erase 0 := Finset.mem_erase.mpr ⟨hk0, hk⟩
    have hkpos : 1 ≤ α k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
    have h1 := (isPopulated_iff α).mp hα
    rw [fertility_def, Finsupp.sum, ← Finset.add_sum_erase _ _ h0s,
      ← Finset.add_sum_erase _ _ hks, Nat.cast_zero, sub_zero, one_mul] at h1
    have hrest : ∑ m ∈ (α.support.erase 0).erase k, (1 - (m : ℤ)) * (α m : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun m hm ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (Int.ofNat_le.mpr (Nat.one_le_iff_ne_zero.mpr
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm))))) (Int.natCast_nonneg _)
    have hmul : (1 - (k : ℤ)) * (α k : ℤ) ≤ 1 - (k : ℤ) := by
      simpa using mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hkpos) (by omega)
    have hnorm_le : α 0 + α k ≤ odeNorm α := by
      rw [odeNorm_def, Finsupp.degree_apply, ← Finset.add_sum_erase _ _ h0s,
        ← Finset.add_sum_erase _ _ hks]; omega
    omega

/-- Pairing `starOneTuple g (monomial α.1 1)` against `monomial β 1` under
`odeNorm α.1 = n` (`\eqref{convention2}`). -/
theorem pair_starOneTuple_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (g : Fin n → Populated) (α : Populated) (β : ℕ →₀ ℕ) (hn : odeNorm α.1 = n) :
    pair (starOneTuple g (MvPolynomial.monomial α.1 (1 : R))) (MvPolynomial.monomial β 1) =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (odeNorm α.1 + 1)).filter
          (fun k ↦ tupleMultiIndex k = α.1), (MvPolynomial.degreeFactorialProd α.1 : R) *
          ∑ hatβ ∈ Finsupp.orderedDecompositions n β, ∏ i : Fin n,
            pair ((odeDeriv R)^[k i] (MvPolynomial.monomial (g i).1 (1 : R)))
              (MvPolynomial.monomial (hatβ i) 1) := by
  have hvars : (MvPolynomial.monomial α.1 (1 : R)).vars ⊆ Finset.range (odeNorm α.1 + 1) :=
    fun k hk ↦ by
      obtain ⟨_, hδ, hkδ⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hk
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hδ)] at hkδ
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (lt_odeNorm_of_mem_support_of_isPopulated α.2 hkδ))
  rw [starOneTuple_eq_sum_of_vars_subset g _ hvars, map_sum, LinearMap.sum_apply,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [foldlPderiv_ofFn_monomial_of_odeNorm k hn]
  by_cases hk : tupleMultiIndex k = α.1
  · rw [ite_eq_left hk, ite_eq_left hk, mul_comm, MvPolynomial.C_mul', map_smul,
      LinearMap.smul_apply, smul_eq_mul, pair_prod_monomial_one]
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, map_zero, LinearMap.zero_apply]

/-- Pairing `starOne f (monomial α.1 1)` against `monomial β.1 1` under
`odeNorm α.1 = forestLength f`. -/
theorem pair_starOne_monomial {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ)
    (α β : Populated) (hn : odeNorm α.1 = forestLength f) :
    pair (starOne f (MvPolynomial.monomial α.1 (1 : R))) (MvPolynomial.monomial β.1 1) =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin (forestLength f) ↦
          Finset.range (odeNorm α.1 + 1)).filter (fun k ↦ tupleMultiIndex k = α.1),
        (MvPolynomial.degreeFactorialProd α.1 : R) *
          ∑ hatβ ∈ Finsupp.orderedDecompositions (forestLength f) β.1,
            ∏ i : Fin (forestLength f),
              pair ((odeDeriv R)^[k i] (MvPolynomial.monomial (repTuple f i).1 (1 : R)))
                (MvPolynomial.monomial (hatβ i) 1) :=
  pair_starOneTuple_monomial (repTuple f) α β.1 hn

end SimultaneousInsertion

/-! ### 3. Finite Forests, Populated Tuples, and Extraction-Contraction Coproduct `Δ⁻` -/

section ExtractionContraction

private lemma sum_attach_single_apply {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ)
    (a : α) : (∑ x : s, Finsupp.single x.1 (g x.1)) a = if a ∈ s then g a else 0 := by
  classical
  change (∑ x ∈ s.attach, Finsupp.single x.1 (g x.1)) a = _
  rw [Finset.sum_attach s fun x ↦ Finsupp.single x (g x)]; simp [Finsupp.single_apply]

private lemma mul_odeNorm_le_forestNorm (f : Populated →₀ ℕ) (γ : Populated) :
    f γ * odeNorm γ.1 ≤ forestNorm f := by
  by_cases hmem : γ ∈ f.support
  · rw [forestNorm_def, odeNorm_def, Finsupp.sum]
    exact Finset.single_le_sum (f := fun a ↦ f a * a.1.degree) (fun _ _ ↦ Nat.zero_le _) hmem
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]; exact Nat.zero_le _

/-- Finite set of all populated multi-indices `γ : Populated` with `odeNorm γ.1 ≤ m`. -/
noncomputable def populatedOfNormLe (m : ℕ) : Finset Populated :=
  let s := (((Fintype.piFinset fun _ : Finset.range (m + 1) ↦ Finset.range (m + 1)).image
    fun c ↦ ∑ k : Finset.range (m + 1), Finsupp.single k.1 (c k)).filter
      fun β ↦ odeNorm β ≤ m ∧ fertility β = 1)
  s.attach.map ⟨(fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2.2⟩ : {x // x ∈ s} → Populated),
    fun _ _ h ↦ Subtype.ext (congrArg (fun p : Populated ↦ p.1) h)⟩

/-- Membership characterization for `populatedOfNormLe m`. -/
@[simp, grind =]
theorem mem_populatedOfNormLe_iff (m : ℕ) (γ : Populated) :
    γ ∈ populatedOfNormLe m ↔ odeNorm γ.1 ≤ m := by
  rw [populatedOfNormLe, Finset.mem_map]
  refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ (Finset.mem_filter.mp x.2).2.1, fun hnorm ↦ ?_⟩
  refine ⟨⟨γ.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨fun k : Finset.range (m + 1) ↦ γ.1 k.1, Fintype.mem_piFinset.mpr fun k ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (le_trans ?_ hnorm) (Nat.lt_succ_self m)), ?_⟩,
    hnorm, (isPopulated_iff γ.1).mp γ.2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  · exact if hk : k.1 ∈ γ.1.support then by
      rw [odeNorm_def, Finsupp.degree_apply]
      exact Finset.single_le_sum (f := fun j ↦ γ.1 j) (fun _ _ ↦ Nat.zero_le _) hk
    else by rw [Finsupp.notMem_support_iff.mp hk]; exact Nat.zero_le _
  · ext j; rw [sum_attach_single_apply]; split_ifs with hj
    · rfl
    · by_cases h0 : γ.1 j = 0
      · exact h0.symm
      · exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le
          (lt_odeNorm_of_mem_support_of_isPopulated γ.2 (Finsupp.mem_support_iff.mpr h0))
          (le_trans hnorm (Nat.le_succ m)))) hj

/-- Finite set of all nonempty forests `f : Populated →₀ ℕ` with `forestNorm f ≤ m`. -/
noncomputable def forestsOfNorm (m : ℕ) : Finset (Populated →₀ ℕ) :=
  ((Fintype.piFinset fun _ : populatedOfNormLe m ↦ Finset.range (m + 1)).image
    fun c ↦ ∑ β : populatedOfNormLe m, Finsupp.single β.1 (c β)).filter
    fun f ↦ f ≠ 0 ∧ forestNorm f ≤ m

/-- Membership characterization for `forestsOfNorm m`. -/
@[simp, grind =]
theorem mem_forestsOfNorm_iff (m : ℕ) (f : Populated →₀ ℕ) :
    f ∈ forestsOfNorm m ↔ f ≠ 0 ∧ forestNorm f ≤ m := by
  refine ⟨fun hf ↦ (Finset.mem_filter.mp hf).2, fun ⟨hf0, hfnorm⟩ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨fun β : populatedOfNormLe m ↦ f β.1, Fintype.mem_piFinset.mpr fun β ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (le_trans (le_trans (Nat.le_mul_of_pos_right _
        β.1.2.odeNorm_pos) (mul_odeNorm_le_forestNorm f β.1)) hfnorm) (Nat.lt_succ_self m)), ?_⟩,
      hf0, hfnorm⟩⟩
  ext γ; rw [sum_attach_single_apply]; split_ifs with hγ
  · rfl
  · by_cases h0 : f γ = 0
    · exact h0.symm
    · exact absurd ((mem_populatedOfNormLe_iff m γ).mpr (le_trans (le_trans
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0))
        (mul_odeNorm_le_forestNorm f γ)) hfnorm)) hγ

/-- Finite set of tuples `k : Fin n → ℕ` whose product `tupleMultiIndex k` is populated. -/
noncomputable def popTuplesOfNorm (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
    fun k ↦ fertility (tupleMultiIndex k) = 1

private lemma lt_of_isPopulated_tupleMultiIndex {n : ℕ} {k : Fin n → ℕ}
    (hk : IsPopulated (tupleMultiIndex k)) (i : Fin n) : k i < n := by
  have hle : 1 ≤ (tupleMultiIndex k) (k i) := by
    rw [show (tupleMultiIndex k) (k i) = ∑ j : Fin n, (Finsupp.single (k j) 1) (k i) by
      simp [tupleMultiIndex_def]]
    exact le_trans (by simp) (Finset.single_le_sum
      (f := fun j ↦ (Finsupp.single (k j) 1) (k i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  simpa [odeNorm_tupleMultiIndex] using
    lt_odeNorm_of_mem_support_of_isPopulated hk (Finsupp.mem_support_iff.mpr (by omega))

/-- Membership characterization for `popTuplesOfNorm n`. -/
@[simp, grind =]
theorem mem_popTuplesOfNorm_iff {n : ℕ} (k : Fin n → ℕ) :
    k ∈ popTuplesOfNorm n ↔ IsPopulated (tupleMultiIndex k) :=
  ⟨fun hk ↦ (Finset.mem_filter.mp hk).2, fun hpop ↦ Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (lt_of_isPopulated_tupleMultiIndex hpop i)), (isPopulated_iff _).mp hpop⟩⟩

/-- Extraction-contraction coefficient `E(z̃^f, z^α, z^β)` from Proposition
`\label{LOT_coproduct2}` (`\eqref{explicit_formula_extraction_1}`). -/
noncomputable def ecCoeffTuple {𝕜 : Type*} [Field 𝕜] {n : ℕ} (g : Fin n → Populated)
    (k : Fin n → ℕ) (β : Populated) : 𝕜 :=
  ∑ hatβ ∈ Finsupp.orderedDecompositions n β.1,
    ((MvPolynomial.degreeFactorialProd (tupleMultiIndex k) : 𝕜) * (symFactor β.1 : 𝕜) /
      ((forestSym (ofTuple g) : 𝕜) * (symFactor (tupleMultiIndex k) : 𝕜))) *
      ∏ i : Fin n, pair ((odeDeriv 𝕜)^[k i] (MvPolynomial.monomial (g i).1 (1 : 𝕜)))
        (MvPolynomial.monomial (hatβ i) (1 : 𝕜)) / (symFactor (hatβ i) : 𝕜)

/-- Definitional expansion of `ecCoeffTuple`. -/
theorem ecCoeffTuple_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (g : Fin n → Populated)
    (k : Fin n → ℕ) (β : Populated) :
    ecCoeffTuple (𝕜 := 𝕜) g k β = ∑ hatβ ∈ Finsupp.orderedDecompositions n β.1,
      ((MvPolynomial.degreeFactorialProd (tupleMultiIndex k) : 𝕜) * (symFactor β.1 : 𝕜) /
        ((forestSym (ofTuple g) : 𝕜) * (symFactor (tupleMultiIndex k) : 𝕜))) *
        ∏ i : Fin n, pair ((odeDeriv 𝕜)^[k i] (MvPolynomial.monomial (g i).1 (1 : 𝕜)))
          (MvPolynomial.monomial (hatβ i) (1 : 𝕜)) / (symFactor (hatβ i) : 𝕜) := rfl

/-- Adjoint coefficient `E(z̃^f, z^α, z^β)` from Theorem `\label{LOT_coproduct_3}`
(`\eqref{explicit_formula_extraction_2}`). -/
noncomputable def ecCoeffTupleAlt {𝕜 : Type*} [Field 𝕜] {n : ℕ} (g : Fin n → Populated)
    (k : Fin n → ℕ) (β : Populated) : 𝕜 :=
  ∑ hatβ ∈ Finsupp.orderedDecompositions n β.1,
    ((MvPolynomial.degreeFactorialProd (tupleMultiIndex k) : 𝕜) /
      ((symFactor (tupleMultiIndex k) : 𝕜) * (forestExtSym (ofTuple g) : 𝕜))) *
      ∏ i : Fin n, pair (MvPolynomial.monomial (g i).1 (1 : 𝕜))
        ((odeDerivAdj 𝕜)^[k i] (MvPolynomial.monomial (hatβ i) (1 : 𝕜))) /
        (symFactor (g i).1 : 𝕜)

/-- Definitional expansion of `ecCoeffTupleAlt`. -/
theorem ecCoeffTupleAlt_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (g : Fin n → Populated)
    (k : Fin n → ℕ) (β : Populated) :
    ecCoeffTupleAlt (𝕜 := 𝕜) g k β = ∑ hatβ ∈ Finsupp.orderedDecompositions n β.1,
      ((MvPolynomial.degreeFactorialProd (tupleMultiIndex k) : 𝕜) /
        ((symFactor (tupleMultiIndex k) : 𝕜) * (forestExtSym (ofTuple g) : 𝕜))) *
        ∏ i : Fin n, pair (MvPolynomial.monomial (g i).1 (1 : 𝕜))
          ((odeDerivAdj 𝕜)^[k i] (MvPolynomial.monomial (hatβ i) (1 : 𝕜))) /
          (symFactor (g i).1 : 𝕜) := rfl

/-- Equality of `ecCoeffTuple` and `ecCoeffTupleAlt` (Theorem `\label{LOT_coproduct_3}`). -/
theorem ecCoeffTuple_eq_ecCoeffTupleAlt {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n : ℕ}
    (g : Fin n → Populated) (k : Fin n → ℕ) (β : Populated) :
    ecCoeffTuple (𝕜 := 𝕜) g k β = ecCoeffTupleAlt (𝕜 := 𝕜) g k β := by
  rw [ecCoeffTuple_def, ecCoeffTupleAlt_def]; refine Finset.sum_congr rfl fun hatβ hhatβ ↦ ?_
  have hsym_f : (forestSym (ofTuple g) : 𝕜) =
      (forestExtSym (ofTuple g) : 𝕜) * ∏ i : Fin n, (symFactor (g i).1 : 𝕜) := by
    rw [forestSym_eq_forestExtSym_mul_symFactor_forestSum, forestSum_ofTuple, symFactor_sum,
      Nat.cast_mul, Nat.cast_prod]
  have hne_hat : (∏ i : Fin n, (symFactor (hatβ i) : 𝕜)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (symFactor_ne_zero _)
  have hne_g : (∏ i : Fin n, (symFactor (g i).1 : 𝕜)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (symFactor_ne_zero _)
  have hne_ext : (forestExtSym (ofTuple g) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (forestExtSym_ne_zero _)
  have hne_a : (symFactor (tupleMultiIndex k) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (symFactor_ne_zero _)
  simp_rw [Finset.prod_div_distrib, pair_iterate_odeDeriv]
  rw [← Finsupp.mem_orderedDecompositions.mp hhatβ, symFactor_sum, Nat.cast_prod, hsym_f]
  field_simp

/-- Inner-product evaluation of `ecCoeffTuple` over any characteristic-zero field `𝕜`. -/
theorem ecCoeffTuple_eq_pair_prod {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n : ℕ}
    (g : Fin n → Populated) (k : Fin n → ℕ) (β : Populated) :
    ecCoeffTuple (𝕜 := 𝕜) g k β =
      ((MvPolynomial.degreeFactorialProd (tupleMultiIndex k) : 𝕜) /
        ((forestSym (ofTuple g) : 𝕜) * (symFactor (tupleMultiIndex k) : 𝕜))) *
        pair (∏ i : Fin n, (odeDeriv 𝕜)^[k i] (MvPolynomial.monomial (g i).1 (1 : 𝕜)))
          (MvPolynomial.monomial β.1 1) := by
  rw [ecCoeffTuple_def, pair_prod_monomial_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hatβ hhatβ ↦ ?_
  have hne_hat : (∏ i : Fin n, (symFactor (hatβ i) : 𝕜)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (symFactor_ne_zero _)
  have hne_f : (forestSym (ofTuple g) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (forestSym_ne_zero _)
  have hne_a : (symFactor (tupleMultiIndex k) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (symFactor_ne_zero _)
  rw [Finset.prod_div_distrib, ← Finsupp.mem_orderedDecompositions.mp hhatβ, symFactor_sum,
    Nat.cast_prod]; field_simp

private lemma odeNorm_mem_support_prod {R : Type*} [CommSemiring R] :
    ∀ (m : ℕ) (p : Fin m → MvPolynomial ℕ R) (w : Fin m → ℕ) {δ : ℕ →₀ ℕ},
      (∀ i, ∀ γ ∈ (p i).support, odeNorm γ = w i) →
      δ ∈ (∏ i : Fin m, p i).support → odeNorm δ = ∑ i : Fin m, w i
  | 0, _, _, δ, _, hδ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty] at hδ ⊢
    rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero'] at hδ
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hδ), odeNorm_zero]
  | m + 1, p, w, δ, hp, hδ => by
    rw [Fin.prod_univ_succ] at hδ; classical
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hδ)
    rw [← hadd, odeNorm_add, hp 0 γ₁ hγ₁,
      odeNorm_mem_support_prod m (fun i ↦ p i.succ) (fun i ↦ w i.succ) (fun i ↦ hp i.succ) hγ₂,
      Fin.sum_univ_succ]

private lemma coeff_prod_odeDeriv_eq_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (g : Fin n → Populated) (k : Fin n → ℕ) {β : ℕ →₀ ℕ}
    (hne : forestNorm (ofTuple g) ≠ odeNorm β) :
    (∏ i : Fin n, (odeDeriv R)^[k i] (MvPolynomial.monomial (g i).1 (1 : R))).coeff β = 0 := by
  by_contra hnz
  have heq := odeNorm_mem_support_prod n
    (fun i ↦ (odeDeriv R)^[k i] (MvPolynomial.monomial (g i).1 (1 : R)))
    (fun i ↦ odeNorm (g i).1) (fun i _ hγ ↦ odeNorm_of_mem_support_iterate_odeDeriv (k i) hγ)
    (MvPolynomial.mem_support_iff.mpr hnz)
  rw [← forestNorm_ofTuple g] at heq; exact hne heq.symm

/-- Vanishing of `ecCoeffTuple` whenever `forestNorm (ofTuple g) ≠ odeNorm β.1`. -/
theorem ecCoeffTuple_eq_zero_of_forestNorm_ne {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n : ℕ}
    (g : Fin n → Populated) (k : Fin n → ℕ) (β : Populated)
    (hne : forestNorm (ofTuple g) ≠ odeNorm β.1) : ecCoeffTuple (𝕜 := 𝕜) g k β = 0 := by
  rw [ecCoeffTuple_eq_pair_prod, pair_monomial_right, mul_one,
    coeff_prod_odeDeriv_eq_zero g k hne, mul_zero, mul_zero]

/-- Permutation invariance of `ecCoeffTuple` under permuting both `g` and `k`. -/
theorem ecCoeffTuple_comp_equiv {𝕜 : Type*} [Field 𝕜] {n : ℕ} (g : Fin n → Populated)
    (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (β : Populated) :
    ecCoeffTuple (𝕜 := 𝕜) (g ∘ σ) (k ∘ σ) β = ecCoeffTuple (𝕜 := 𝕜) g k β := by
  rw [ecCoeffTuple_def, ecCoeffTuple_def]
  refine Finset.sum_nbij (fun hatβ ↦ hatβ ∘ σ.symm)
    (fun hatβ hhatβ ↦ Finsupp.mem_orderedDecompositions.mpr
      (by rw [← Finsupp.mem_orderedDecompositions.mp hhatβ]; exact Equiv.sum_comp σ.symm hatβ))
    (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq (σ i))
    (fun hatβ hhatβ ↦ ⟨hatβ ∘ σ, Finsupp.mem_orderedDecompositions.mpr
      (by rw [← Finsupp.mem_orderedDecompositions.mp hhatβ]; exact Equiv.sum_comp σ hatβ),
      funext fun i ↦ by simp⟩) fun hatβ _ ↦ ?_
  rw [tupleMultiIndex_comp_equiv,
    ((ofTuple_eq_ofTuple_iff_exists_perm g (g ∘ σ)).mpr ⟨σ, rfl⟩).symm,
    (Equiv.prod_comp σ fun i ↦ pair ((odeDeriv 𝕜)^[k i] (MvPolynomial.monomial (g i).1 (1 : 𝕜)))
      (MvPolynomial.monomial ((hatβ ∘ σ.symm) i) (1 : 𝕜)) /
      (symFactor ((hatβ ∘ σ.symm) i) : 𝕜)).symm]
  simp

/-- Extraction-contraction coproduct `Δ⁻ z^\beta` (Proposition `\label{LOT_coproduct2}`,
`\eqref{explicit_formula_extraction_1}`). -/
noncomputable def ecCoprod {𝕜 : Type*} [Field 𝕜] (β : Populated) :
    MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜 :=
  ∑ f ∈ forestsOfNorm (odeNorm β.1), ∑ k ∈ popTuplesOfNorm (forestLength f),
    ecCoeffTuple (𝕜 := 𝕜) (repTuple f) k β •
      (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial (tupleMultiIndex k) 1)

/-- Definitional expansion of `ecCoprod`. -/
theorem ecCoprod_def {𝕜 : Type*} [Field 𝕜] (β : Populated) :
    ecCoprod (𝕜 := 𝕜) β =
      ∑ f ∈ forestsOfNorm (odeNorm β.1), ∑ k ∈ popTuplesOfNorm (forestLength f),
        ecCoeffTuple (𝕜 := 𝕜) (repTuple f) k β •
          (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial (tupleMultiIndex k) 1) := rfl

/-- Adjoint extraction-contraction coproduct `Δ⁻ z^\beta` (Theorem `\label{LOT_coproduct_3}`,
`\eqref{explicit_formula_extraction_2}`). -/
noncomputable def ecCoprodAlt {𝕜 : Type*} [Field 𝕜] (β : Populated) :
    MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜 :=
  ∑ f ∈ forestsOfNorm (odeNorm β.1), ∑ k ∈ popTuplesOfNorm (forestLength f),
    ecCoeffTupleAlt (𝕜 := 𝕜) (repTuple f) k β •
      (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial (tupleMultiIndex k) 1)

/-- Definitional expansion of `ecCoprodAlt`. -/
theorem ecCoprodAlt_def {𝕜 : Type*} [Field 𝕜] (β : Populated) :
    ecCoprodAlt (𝕜 := 𝕜) β =
      ∑ f ∈ forestsOfNorm (odeNorm β.1), ∑ k ∈ popTuplesOfNorm (forestLength f),
        ecCoeffTupleAlt (𝕜 := 𝕜) (repTuple f) k β •
          (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial (tupleMultiIndex k) 1) := rfl

/-- Equality of `ecCoprod` and `ecCoprodAlt` (Theorem `\label{LOT_coproduct_3}`). -/
theorem ecCoprod_eq_ecCoprodAlt {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (β : Populated) :
    ecCoprod (𝕜 := 𝕜) β = ecCoprodAlt (𝕜 := 𝕜) β := by
  rw [ecCoprod_def, ecCoprodAlt_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [ecCoeffTuple_eq_ecCoeffTupleAlt]

/-- Independence of the `ecCoprod` forest summand from the tuple representative `g`. -/
theorem ecCoprod_term_ofTuple {𝕜 : Type*} [Field 𝕜] {n : ℕ} {f : Populated →₀ ℕ}
    (g : Fin n → Populated) (hg : ofTuple g = f) (β : Populated) :
    (∑ k ∈ popTuplesOfNorm (forestLength f), ecCoeffTuple (𝕜 := 𝕜) (repTuple f) k β •
      ((forestBasis f : MvPolynomial Populated 𝕜) ⊗ₜ[𝕜]
        MvPolynomial.monomial (tupleMultiIndex k) (1 : 𝕜))) =
    ∑ k ∈ popTuplesOfNorm n, ecCoeffTuple (𝕜 := 𝕜) g k β •
      ((forestBasis f : MvPolynomial Populated 𝕜) ⊗ₜ[𝕜]
        MvPolynomial.monomial (tupleMultiIndex k) (1 : 𝕜)) := by
  have hn : forestLength f = n := by rw [← hg, forestLength_ofTuple]
  let g' : Fin n → Populated := repTuple f ∘ Fin.cast hn.symm
  let F : ∀ m, (Fin m → Populated) → MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜 :=
    fun m g₀ ↦ ∑ k ∈ popTuplesOfNorm m, ecCoeffTuple (𝕜 := 𝕜) g₀ k β •
      ((forestBasis f : MvPolynomial Populated 𝕜) ⊗ₜ[𝕜]
        MvPolynomial.monomial (tupleMultiIndex k) (1 : 𝕜))
  have hcast : ∀ m (h : m = n) (g₀ : Fin m → Populated), F m g₀ = F n (g₀ ∘ Fin.cast h.symm) := by
    rintro m rfl _; rfl
  obtain ⟨σ, hσ⟩ := (ofTuple_eq_ofTuple_iff_exists_perm g' g).mp
    (by dsimp only [g']; rw [ofTuple_comp_cast hn, ofTuple_repTuple, hg])
  change F (forestLength f) (repTuple f) = F n g
  rw [hcast (forestLength f) hn (repTuple f), ← hσ]
  exact Finset.sum_nbij (fun k ↦ k ∘ σ)
    (fun k hk ↦ (mem_popTuplesOfNorm_iff _).mpr
      (by rw [tupleMultiIndex_comp_equiv]; exact (mem_popTuplesOfNorm_iff k).mp hk))
    (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq (σ.symm i))
    (fun k hk ↦ ⟨k ∘ σ.symm, (mem_popTuplesOfNorm_iff _).mpr
      (by rw [tupleMultiIndex_comp_equiv]; exact (mem_popTuplesOfNorm_iff k).mp hk),
      funext fun i ↦ by simp⟩) fun k _ ↦ by
    rw [ecCoeffTuple_comp_equiv, tupleMultiIndex_comp_equiv]

/-- Exact duality between `⋆_1` and `Δ⁻` (Proposition `\label{LOT_coproduct2}`): for `f ≠ 0`
and `odeNorm α.1 = forestLength f`,
`tensorPair (z̃^f ⊗ z^α) (Δ⁻ z^β) = pair (z̃^f ⋆_1 z^α) z^β`. -/
theorem tensorPair_ecCoprod {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {f : Populated →₀ ℕ}
    (hf : f ≠ 0) {α : Populated} (hn : odeNorm α.1 = forestLength f) (β : Populated) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 1) (ecCoprod (𝕜 := 𝕜) β) =
      pair (starOne f (MvPolynomial.monomial α.1 1)) (MvPolynomial.monomial β.1 1) := by
  rw [ecCoprod_def, map_sum]; simp only [map_sum, map_smul, smul_eq_mul, tensorPair_tmul,
    forestPair_forestBasis, pair_monomial, mul_one]
  by_cases hnorm : forestNorm f ≤ odeNorm β.1
  · rw [Finset.sum_eq_single f (fun f' _ hf' ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right hf'.symm, zero_mul, mul_zero])
      (fun hnot ↦ absurd ((mem_forestsOfNorm_iff (odeNorm β.1) f).mpr ⟨hf, hnorm⟩) hnot),
      ite_eq_left rfl, pair_starOne_monomial f α β hn]
    have hfilt_eq : (popTuplesOfNorm (forestLength f)).filter (fun k ↦ tupleMultiIndex k = α.1) =
        (Fintype.piFinset fun _ : Fin (forestLength f) ↦
          Finset.range (odeNorm α.1 + 1)).filter (fun k ↦ tupleMultiIndex k = α.1) := by
      ext k; simp only [Finset.mem_filter, mem_popTuplesOfNorm_iff, Fintype.mem_piFinset,
        Finset.mem_range]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨fun i ↦ hn ▸ Nat.lt_succ_of_lt
        (lt_of_isPopulated_tupleMultiIndex (h.symm ▸ α.2) i), h⟩, fun ⟨_, h⟩ ↦ ⟨h.symm ▸ α.2, h⟩⟩
    rw [← hfilt_eq, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : tupleMultiIndex k = α.1
    · rw [ite_eq_left hk.symm, ite_eq_left hk, ecCoeffTuple_eq_pair_prod,
        pair_prod_monomial_one, ofTuple_repTuple, hk]
      field_simp [Nat.cast_ne_zero.mpr (forestSym_ne_zero f),
        Nat.cast_ne_zero.mpr (symFactor_ne_zero α.1)]
    · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, mul_zero, mul_zero]
  · rw [Finset.sum_eq_zero fun f' hf' ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right (fun heq : f = f' ↦ hnorm (heq ▸ ((mem_forestsOfNorm_iff _ _).mp hf').2)),
        zero_mul, mul_zero], pair_starOne_monomial f α β hn]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← pair_prod_monomial_one, pair_monomial_right, mul_one,
      coeff_prod_odeDeriv_eq_zero (repTuple f) k
        (by rw [ofTuple_repTuple]; exact fun h ↦ hnorm (h ▸ le_rfl)), mul_zero, mul_zero]

/-- Exact duality between `⋆_1` and `ecCoprodAlt` (Theorem `\label{LOT_coproduct_3}`). -/
theorem tensorPair_ecCoprodAlt {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {f : Populated →₀ ℕ}
    (hf : f ≠ 0) {α : Populated} (hn : odeNorm α.1 = forestLength f) (β : Populated) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial α.1 1) (ecCoprodAlt (𝕜 := 𝕜) β) =
      pair (starOne f (MvPolynomial.monomial α.1 1)) (MvPolynomial.monomial β.1 1) := by
  rw [← ecCoprod_eq_ecCoprodAlt]; exact tensorPair_ecCoprod hf hn β

end ExtractionContraction

/-! ### 4. Example EC and Adjoint Simplification Remark -/

section ExampleAndRemark

private lemma exEC_populated_norm_le_three (γ : Populated) (hnorm : odeNorm γ.1 ≤ 3) :
    γ.1 = Finsupp.single 0 1 ∨ γ.1 = Finsupp.single 0 1 + Finsupp.single 1 1 ∨
      γ.1 = Finsupp.single 0 1 + 2 • Finsupp.single 1 1 ∨
      γ.1 = 2 • Finsupp.single 0 1 + Finsupp.single 2 1 := by
  have hsplit : γ.1 =
      Finsupp.single 0 (γ.1 0) + Finsupp.single 1 (γ.1 1) + Finsupp.single 2 (γ.1 2) := by
    ext k; rcases k with _ | _ | _ | k <;> try (simp; done)
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero, add_zero]
    exact Finsupp.notMem_support_iff.mp fun h ↦ by
      have := lt_of_lt_of_le (lt_odeNorm_of_mem_support_of_isPopulated γ.2 h) hnorm; omega
  have hode : γ.1 0 + γ.1 1 + γ.1 2 ≤ 3 := by
    have h := hnorm; rw [hsplit] at h; simpa [odeNorm_add, odeNorm_single] using h
  have hfert : (γ.1 0 : ℤ) - (γ.1 2 : ℤ) = 1 := by
    have h := (isPopulated_iff γ.1).mp γ.2; rw [hsplit] at h
    simpa [fertility_add, fertility_single, sub_eq_add_neg] using h
  rcases (by omega : (γ.1 0 = 1 ∧ γ.1 1 = 0 ∧ γ.1 2 = 0) ∨
      (γ.1 0 = 1 ∧ γ.1 1 = 1 ∧ γ.1 2 = 0) ∨ (γ.1 0 = 1 ∧ γ.1 1 = 2 ∧ γ.1 2 = 0) ∨
      (γ.1 0 = 2 ∧ γ.1 1 = 0 ∧ γ.1 2 = 1)) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    [left; (right; left); (right; right; left); (right; right; right)] <;>
    (rw [hsplit, a, b, c]; simp [Finsupp.smul_single])

private lemma exEC_popTuples_one : popTuplesOfNorm 1 = {![0]} := by
  ext k; rw [mem_popTuplesOfNorm_iff, Finset.mem_singleton]
  refine ⟨fun hk ↦ funext fun i ↦ ?_,
    fun h ↦ by subst h; simp [isPopulated_iff, tupleMultiIndex_def]⟩
  have hlt := lt_of_isPopulated_tupleMultiIndex hk 0
  rw [Subsingleton.elim i 0]; simp only [Matrix.cons_val_fin_one]; omega

private lemma odeDeriv_two_single_zero {R : Type*} [CommSemiring R] :
    odeDeriv R (odeDeriv R (MvPolynomial.monomial (Finsupp.single 0 1) (1 : R))) =
      MvPolynomial.monomial (Finsupp.single 2 1) 1 := by
  rw [odeDeriv_single_zero, odeDeriv_monomial_eq_sum_elementaryShift,
    Finsupp.support_single 1 one_ne_zero, Finset.sum_singleton,
    MvPolynomial.elementaryShift_monomial, ite_eq_left (by simp)]; simp

private lemma odeDeriv_z0z1 {R : Type*} [CommSemiring R] :
    odeDeriv R (MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : R)) =
      MvPolynomial.monomial (2 • Finsupp.single 1 1) 1 +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
  let α : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hsupp : α.support = {0, 1} := by ext k; rcases k with _ | _ | k <;> simp [α]
  rw [odeDeriv_monomial_eq_sum_elementaryShift, hsupp, Finset.sum_pair (by decide),
    MvPolynomial.elementaryShift_monomial, MvPolynomial.elementaryShift_monomial,
    ite_eq_left (by simp), ite_eq_left (by simp),
    show α - Finsupp.single 0 1 + Finsupp.single 1 1 = 2 • Finsupp.single 1 1 by
      ext k; rcases k with _ | _ | k <;> simp [α, Finsupp.smul_single],
    show α - Finsupp.single 1 1 + Finsupp.single 2 1 = Finsupp.single 0 1 + Finsupp.single 2 1 by
      ext k; rcases k with _ | _ | _ | k <;> simp [α],
    show α 0 = 1 by simp [α], show α 1 = 1 by simp [α], Nat.cast_one, one_mul]

private lemma ofTuple_const3 (z0 : Populated) :
    ofTuple (fun _ : Fin 3 ↦ z0) = 3 • Finsupp.single z0 1 := by
  rw [ofTuple_succ, ofTuple_succ, ofTuple_succ, ofTuple_zero, add_zero, ← three_nsmul]

private lemma exEC_z0_cube_coeff {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let z0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
    let z0sq_z2 : Populated := ⟨2 • Finsupp.single 0 1 + Finsupp.single 2 1, isPopulated_exEC⟩
    ecCoeffTuple (𝕜 := 𝕜) (fun _ : Fin 3 ↦ z0) ![0, 0, 2] z0sq_z2 = (3 : 𝕜)⁻¹ := by
  intro z0 z0sq_z2; rw [ecCoeffTuple_eq_pair_prod, Fin.prod_univ_three]; dsimp
  rw [show z0.1 = Finsupp.single 0 1 from rfl, odeDeriv_two_single_zero,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
    show Finsupp.single 0 1 + Finsupp.single 0 1 + Finsupp.single 2 1 = z0sq_z2.1 by
      simp [z0sq_z2, ← Finsupp.single_add], pair_monomial, ite_eq_left rfl, mul_one, mul_one,
    show tupleMultiIndex ![0, 0, 2] = z0sq_z2.1 by
      rw [tupleMultiIndex_def, Fin.sum_univ_three]; dsimp; rw [← two_nsmul],
    show MvPolynomial.degreeFactorialProd z0sq_z2.1 = 2 by simp [z0sq_z2],
    show symFactor z0sq_z2.1 = 2 by simp [z0sq_z2, symFactor_add, Finsupp.smul_single],
    ofTuple_const3 z0, show forestSym (3 • Finsupp.single z0 1) = 6 by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, forestSym_single,
        show symFactor z0.1 = 1 by simp [z0], show Nat.factorial 3 = 6 by decide]; norm_num]
  norm_num

/-- Explicit computation of `Δ⁻(z_0^2 z_2)` from Example `\label{example_EC}` over any
characteristic-zero field `𝕜` (corrected target `z_0^2 z_2` matching lines 3013–3021). -/
theorem ecCoprod_exEC {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let z0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
    let z0z1 : Populated := ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by simp [isPopulated_iff]⟩
    let z0sq_z2 : Populated := ⟨2 • Finsupp.single 0 1 + Finsupp.single 2 1, isPopulated_exEC⟩
    ecCoprod (𝕜 := 𝕜) z0sq_z2 =
      forestBasis (Finsupp.single z0sq_z2 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1 +
        (2 : 𝕜) • (forestBasis (Finsupp.single z0 1 + Finsupp.single z0z1 1) ⊗ₜ[𝕜]
          MvPolynomial.monomial z0z1.1 1) +
        forestBasis (3 • Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0sq_z2.1 1 := by
  intro z0 z0z1 z0sq_z2
  let z0z1sq : Populated := ⟨Finsupp.single 0 1 + 2 • Finsupp.single 1 1, by
    simp [isPopulated_iff, Finsupp.smul_single]⟩
  have hnorm_beta : odeNorm z0sq_z2.1 = 3 := by simp [z0sq_z2, Finsupp.smul_single]
  let f₁ : Populated →₀ ℕ := Finsupp.single z0sq_z2 1
  let f₂ : Populated →₀ ℕ := Finsupp.single z0z1sq 1
  let f₃ : Populated →₀ ℕ := Finsupp.single z0 1 + Finsupp.single z0z1 1
  let f₄ : Populated →₀ ℕ := 3 • Finsupp.single z0 1
  have hd : ∀ (a b : Populated) k, a.1 k ≠ b.1 k → a ≠ b :=
    fun _ _ k hk h ↦ hk (congrArg (fun x : Populated ↦ x.1 k) h)
  have h01 := hd z0 z0z1 1 (by simp [z0, z0z1])
  have h02 := hd z0 z0z1sq 1 (by simp [z0, z0z1sq, Finsupp.smul_single])
  have h03 := hd z0 z0sq_z2 2 (by simp [z0, z0sq_z2, Finsupp.smul_single])
  have h12 := hd z0z1 z0z1sq 1 (by simp [z0z1, z0z1sq, Finsupp.smul_single])
  have h13 := hd z0z1 z0sq_z2 2 (by simp [z0z1, z0sq_z2, Finsupp.smul_single])
  have h23 := hd z0z1sq z0sq_z2 2 (by simp [z0z1sq, z0sq_z2, Finsupp.smul_single])
  have hl : ∀ (a b : Populated →₀ ℕ), forestLength a ≠ forestLength b → a ≠ b :=
    fun _ _ hne h ↦ hne (congrArg forestLength h)
  have hg1 : ofTuple ![z0sq_z2] = f₁ := by rw [ofTuple_succ, ofTuple_zero, add_zero]; rfl
  have hg2 : ofTuple ![z0z1sq] = f₂ := by rw [ofTuple_succ, ofTuple_zero, add_zero]; rfl
  have hg3 : ofTuple ![z0, z0z1] = f₃ := by
    rw [ofTuple_succ, ofTuple_succ, ofTuple_zero, add_zero]; rfl
  have hsub : ({f₁, f₃, f₄} : Finset (Populated →₀ ℕ)) ⊆ forestsOfNorm 3 := by
    intro f hf; rw [mem_forestsOfNorm_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨by simp [f₁], by simp [f₁, hnorm_beta]⟩
    · exact ⟨fun h ↦ by simpa [f₃, h01] using Finsupp.ext_iff.mp h z0, by simp [f₃, z0, z0z1]⟩
    · exact ⟨by simp [f₄, Finsupp.smul_single], by simp [f₄, z0, Finsupp.smul_single]⟩
  have hzero2 : ∀ α : ℕ →₀ ℕ, α 2 = 0 →
      pair (MvPolynomial.monomial α (1 : 𝕜)) (MvPolynomial.monomial z0sq_z2.1 1) = 0 :=
    fun α hα ↦ by rw [pair_monomial, ite_eq_right]; rintro rfl; simp [z0sq_z2] at hα
  rw [ecCoprod_def, hnorm_beta, ← Finset.sum_subset hsub,
    Finset.sum_insert (by simp [hl f₁ f₃ (by simp [f₁, f₃]),
      hl f₁ f₄ (by simp [f₁, f₄, Finsupp.smul_single])]),
    Finset.sum_pair (hl f₃ f₄ (by simp [f₃, f₄, Finsupp.smul_single])),
    ecCoprod_term_ofTuple ![z0sq_z2] hg1 z0sq_z2, ecCoprod_term_ofTuple ![z0, z0z1] hg3 z0sq_z2,
    ecCoprod_term_ofTuple (fun _ : Fin 3 ↦ z0) (ofTuple_const3 z0) z0sq_z2,
    exEC_popTuples_one, add_assoc]
  · refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · rw [Finset.sum_singleton, ecCoeffTuple_eq_pair_prod, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Function.iterate_zero_apply, pair_monomial, ite_true,
        mul_one, hg1]
      rw [show tupleMultiIndex ![0] = z0.1 by simp [tupleMultiIndex_def, z0],
        forestSym_single_one, show symFactor z0.1 = 1 by simp [z0],
        show MvPolynomial.degreeFactorialProd z0.1 = 1 by simp [z0], Nat.cast_one, mul_one,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (symFactor_ne_zero z0sq_z2.1)), one_smul]
    · have hc01 : ecCoeffTuple (𝕜 := 𝕜) ![z0, z0z1] ![0, 1] z0sq_z2 = 2 := by
        have heq01 : z0.1 + (Finsupp.single 0 1 + Finsupp.single 2 1) = z0sq_z2.1 := by
          ext k; rcases k with _ | _ | _ | k <;> simp [z0, z0sq_z2, Finsupp.smul_single]
        have hne01 : z0.1 + 2 • Finsupp.single 1 1 ≠ z0sq_z2.1 := fun h ↦ by
          simpa [z0, z0sq_z2, Finsupp.smul_single] using congrArg (fun α : ℕ →₀ ℕ ↦ α 2) h
        have hfs3 : forestSym f₃ = 1 := by
          rw [forestSym_eq_forestExtSym_mul_symFactor_forestSum]
          simp [f₃, h01.symm, z0, z0z1, symFactor_add]
        rw [ecCoeffTuple_eq_pair_prod, Fin.prod_univ_two]; dsimp
        rw [show z0z1.1 = Finsupp.single 0 1 + Finsupp.single 1 1 by rfl, odeDeriv_z0z1, mul_add,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
          map_add, LinearMap.add_apply, pair_monomial, pair_monomial, ite_eq_right hne01,
          ite_eq_left heq01, heq01, zero_add, mul_one, mul_one, hg3, hfs3,
          show tupleMultiIndex ![0, 1] = z0z1.1 by
            rw [tupleMultiIndex_def, Fin.sum_univ_two]; rfl,
          show symFactor z0sq_z2.1 = 2 by simp [z0sq_z2, symFactor_add, Finsupp.smul_single],
          show symFactor z0z1.1 = 1 by simp [z0z1, symFactor_add],
          show MvPolynomial.degreeFactorialProd z0z1.1 = 1 by simp [z0z1]]; norm_num
      rw [Finset.sum_eq_single ![0, 1] (fun k hk hne ↦ ?_) (fun hnot ↦ absurd
          ((mem_popTuplesOfNorm_iff _).mpr
            (by simp [isPopulated_iff, tupleMultiIndex_def, Fin.sum_univ_two])) hnot),
        hc01, show tupleMultiIndex ![0, 1] = z0z1.1 by
          rw [tupleMultiIndex_def, Fin.sum_univ_two]; rfl]
      have hk' := (mem_popTuplesOfNorm_iff k).mp hk
      have h0 := lt_of_isPopulated_tupleMultiIndex hk' 0
      have h1 := lt_of_isPopulated_tupleMultiIndex hk' 1
      have hfert : (1 - (k 0 : ℤ)) + (1 - (k 1 : ℤ)) = 1 := by
        simpa [isPopulated_iff, tupleMultiIndex_def, Fin.sum_univ_two] using hk'
      have hne01 : k 0 ≠ 0 ∨ k 1 ≠ 1 := by
        by_contra h; push Not at h; exact hne (by ext i; fin_cases i <;> simp [h.1, h.2])
      have hk10 : k = ![1, 0] := by ext i; fin_cases i <;> simp <;> omega
      rw [hk10, ecCoeffTuple_eq_pair_prod, Fin.prod_univ_two]; dsimp
      rw [show z0.1 = Finsupp.single 0 1 from rfl, odeDeriv_single_zero,
        MvPolynomial.monomial_mul_monomial, one_mul, hzero2 _ (by simp [z0z1]), mul_zero,
        zero_smul]
    · have hk_sub :
          ({![0, 0, 2], ![0, 2, 0], ![2, 0, 0]} : Finset (Fin 3 → ℕ)) ⊆ popTuplesOfNorm 3 := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;>
          simp [mem_popTuplesOfNorm_iff, isPopulated_iff, tupleMultiIndex_def, Fin.sum_univ_three]
      rw [← Finset.sum_subset hk_sub fun k hk hnot ↦ ?_]
      · have hswap (σ : Equiv.Perm (Fin 3)) :
            ecCoeffTuple (𝕜 := 𝕜) (fun _ : Fin 3 ↦ z0) ((![0, 0, 2] : Fin 3 → ℕ) ∘ σ) z0sq_z2 =
              (3 : 𝕜)⁻¹ ∧ tupleMultiIndex ((![0, 0, 2] : Fin 3 → ℕ) ∘ σ) = z0sq_z2.1 :=
          ⟨by change ecCoeffTuple (𝕜 := 𝕜) ((fun _ : Fin 3 ↦ z0) ∘ σ) _ z0sq_z2 = _
              rw [ecCoeffTuple_comp_equiv]; exact exEC_z0_cube_coeff,
           by rw [tupleMultiIndex_comp_equiv, tupleMultiIndex_def, Fin.sum_univ_three]
              dsimp; rw [← two_nsmul]⟩
        have hperm : (![0, 2, 0] : Fin 3 → ℕ) = ![0, 0, 2] ∘ Equiv.swap 1 2 ∧
            (![2, 0, 0] : Fin 3 → ℕ) = ![0, 0, 2] ∘ Equiv.swap 0 2 := by
          refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> decide
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          show (![0, 0, 2] : Fin 3 → ℕ) = ![0, 0, 2] ∘ (1 : Equiv.Perm (Fin 3)) from rfl,
          hperm.1, hperm.2, (hswap 1).1, (hswap 1).2, (hswap (Equiv.swap 1 2)).1,
          (hswap (Equiv.swap 1 2)).2, (hswap (Equiv.swap 0 2)).1, (hswap (Equiv.swap 0 2)).2,
          ← add_smul, ← add_smul, show (3 : 𝕜)⁻¹ + ((3 : 𝕜)⁻¹ + (3 : 𝕜)⁻¹) = 1 by norm_num,
          one_smul]
      · have hk' := (mem_popTuplesOfNorm_iff k).mp hk
        have h0 := lt_of_isPopulated_tupleMultiIndex hk' 0
        have h1 := lt_of_isPopulated_tupleMultiIndex hk' 1
        have h2 := lt_of_isPopulated_tupleMultiIndex hk' 2
        have hfert : (1 - (k 0 : ℤ)) + (1 - (k 1 : ℤ)) + (1 - (k 2 : ℤ)) = 1 := by
          simpa [isPopulated_iff, tupleMultiIndex_def, Fin.sum_univ_three, add_assoc] using hk'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hne20 : k 0 ≠ 2 := fun h ↦ hnot.2.2 (by ext i; fin_cases i <;> simp <;> omega)
        have hne21 : k 1 ≠ 2 := fun h ↦ hnot.2.1 (by ext i; fin_cases i <;> simp <;> omega)
        have hne22 : k 2 ≠ 2 := fun h ↦ hnot.1 (by ext i; fin_cases i <;> simp <;> omega)
        have hstep : ∀ m ≤ 1, (odeDeriv 𝕜)^[m] (MvPolynomial.monomial z0.1 (1 : 𝕜)) =
            MvPolynomial.monomial (Finsupp.single m 1) 1 := by
          intro m hm; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
          · simp [z0]
          · simpa [z0] using odeDeriv_single_zero
        have hk2 : (tupleMultiIndex k) 2 = 0 := by
          simp [tupleMultiIndex_def, Fin.sum_univ_three, Finsupp.add_apply,
            Finsupp.single_apply, ite_eq_right hne20, ite_eq_right hne21, ite_eq_right hne22]
        rw [ecCoeffTuple_eq_pair_prod, Fin.prod_univ_three, hstep (k 0) (by omega),
          hstep (k 1) (by omega), hstep (k 2) (by omega), MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
          show Finsupp.single (k 0) 1 + Finsupp.single (k 1) 1 + Finsupp.single (k 2) 1 =
            tupleMultiIndex k by simp [tupleMultiIndex_def, Fin.sum_univ_three, add_assoc],
          hzero2 _ hk2, mul_zero, zero_smul]
  · intro f _ hnot
    by_cases hfn : forestNorm f = 3
    · have hsupp : f.support ⊆ ({z0, z0z1, z0z1sq, z0sq_z2} : Finset Populated) := fun γ hγ ↦ by
        have hle := le_trans (Nat.le_mul_of_pos_left _
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hγ))) (mul_odeNorm_le_forestNorm f γ)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases exEC_populated_norm_le_three γ (hfn ▸ hle) with h | h | h | h <;> [left;
          (right; left); (right; right; left); (right; right; right)] <;> exact Subtype.ext h
      have hf_split : f = Finsupp.single z0 (f z0) + (Finsupp.single z0z1 (f z0z1) +
          (Finsupp.single z0z1sq (f z0z1sq) + Finsupp.single z0sq_z2 (f z0sq_z2))) := by
        conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum, Finset.sum_subset hsupp
          fun γ _ hnm ↦ by rw [Finsupp.notMem_support_iff.mp hnm, Finsupp.single_zero],
          Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
      have hfn' : f z0 * 1 + f z0z1 * 2 + f z0z1sq * 3 + f z0sq_z2 * 3 = 3 := by
        have h := hfn; conv_lhs at h => rw [hf_split]
        simpa [forestNorm_add, z0, z0z1, z0z1sq, z0sq_z2, odeNorm_add, odeNorm_single,
          Finsupp.smul_single, add_assoc] using h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hf_eq : f = f₂ := by
        have h1 : f z0sq_z2 = 0 := by
          by_contra h; exact hnot.1 (by rw [hf_split]; simp [f₁, show f z0 = 0 by omega,
            show f z0z1 = 0 by omega, show f z0z1sq = 0 by omega, show f z0sq_z2 = 1 by omega])
        have h3 : f z0z1 = 0 := by
          by_contra h; exact hnot.2.1 (by rw [hf_split]; simp [f₃, add_comm,
            show f z0 = 1 by omega, show f z0z1 = 1 by omega, show f z0z1sq = 0 by omega, h1])
        have h4 : f z0z1sq = 1 := by
          by_contra h; exact hnot.2.2 (by rw [hf_split]; simp [f₄, Finsupp.smul_single,
            show f z0 = 3 by omega, h3, show f z0z1sq = 0 by omega, h1])
        rw [hf_split]; simp [f₂, show f z0 = 0 by omega, h3, h4, h1]
      subst hf_eq; rw [ecCoprod_term_ofTuple ![z0z1sq] hg2 z0sq_z2, exEC_popTuples_one,
        Finset.sum_singleton, ecCoeffTuple_eq_pair_prod, Fin.prod_univ_one]
      simp [Function.iterate_zero_apply, Subtype.val_injective.ne h23]
    · exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ecCoeffTuple_eq_zero_of_forestNorm_ne (repTuple f) k z0sq_z2
          (by rw [ofTuple_repTuple, hnorm_beta]; exact hfn), zero_smul]

/-- Orthogonal expansion of `(odeDerivAdj 𝕜)^[m] (monomial hatβ 1)` over populated multi-indices
`populatedOfNormLe (odeNorm hatβ)` when `fertility hatβ = 1 - m` (Remark, lines 3121–3132). -/
theorem iterate_odeDerivAdj_eq_sum_populated {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (m : ℕ)
    {hatβ : ℕ →₀ ℕ} (hfert : fertility hatβ = 1 - (m : ℤ)) :
    (odeDerivAdj 𝕜)^[m] (MvPolynomial.monomial hatβ 1) =
      ∑ γ ∈ populatedOfNormLe (odeNorm hatβ),
        (pair (MvPolynomial.monomial γ.1 1)
            ((odeDerivAdj 𝕜)^[m] (MvPolynomial.monomial hatβ 1)) /
          (symFactor γ.1 : 𝕜)) • MvPolynomial.monomial γ.1 1 := by
  let p := (odeDerivAdj 𝕜)^[m] (MvPolynomial.monomial hatβ (1 : 𝕜))
  have hsub : p.support ⊆ (populatedOfNormLe (odeNorm hatβ)).image Subtype.val :=
    fun δ hδ ↦ Finset.mem_image.mpr ⟨⟨δ, by
      rw [isPopulated_iff, fertility_of_mem_support_iterate_odeDerivAdj m hδ, hfert]; ring⟩,
      (mem_populatedOfNormLe_iff (odeNorm hatβ) _).mpr
        (le_of_eq (odeNorm_of_mem_support_iterate_odeDerivAdj m hδ)), rfl⟩
  change p = _
  calc p = ∑ δ ∈ p.support, (pair (MvPolynomial.monomial δ 1) p / (symFactor δ : 𝕜)) •
          MvPolynomial.monomial δ (1 : 𝕜) := by
        conv_lhs => rw [eq_sum_pair_div_monomial p]
        exact Finset.sum_congr rfl fun δ _ ↦ by rw [pair_comm]
    _ = ∑ δ ∈ (populatedOfNormLe (odeNorm hatβ)).image Subtype.val,
          (pair (MvPolynomial.monomial δ 1) p / (symFactor δ : 𝕜)) •
            MvPolynomial.monomial δ (1 : 𝕜) :=
        Finset.sum_subset hsub fun δ _ hnot ↦ by
          rw [pair_monomial_left, MvPolynomial.notMem_support_iff.mp hnot, mul_zero,
            zero_div, zero_smul]
    _ = _ := Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)

/-- Sharpness witness for Remark (lines 3121–3132): at `β = z_0^2 z_2`, `f = z_0 ⊙ z_0 ⊙ z_0`,
`k = ![0, 0, 2]`, `forestExtSym f = 6 ≠ 1`, so omitting `1 / forestExtSym f` changes `1 / 3`
to `2`. -/
theorem ecCoeffTupleAlt_ne_without_forestExtSym {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let z0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
    let z0sq_z2 : Populated := ⟨2 • Finsupp.single 0 1 + Finsupp.single 2 1, isPopulated_exEC⟩
    let g : Fin 3 → Populated := fun _ ↦ z0
    let k : Fin 3 → ℕ := ![0, 0, 2]
    ecCoeffTupleAlt (𝕜 := 𝕜) g k z0sq_z2 = (3 : 𝕜)⁻¹ ∧
      (forestExtSym (ofTuple g) : 𝕜) * ecCoeffTupleAlt (𝕜 := 𝕜) g k z0sq_z2 = 2 ∧
      ecCoeffTupleAlt (𝕜 := 𝕜) g k z0sq_z2 ≠
        (forestExtSym (ofTuple g) : 𝕜) * ecCoeffTupleAlt (𝕜 := 𝕜) g k z0sq_z2 := by
  intro z0 z0sq_z2 g k
  have h1 : ecCoeffTupleAlt (𝕜 := 𝕜) g k z0sq_z2 = (3 : 𝕜)⁻¹ := by
    rw [← ecCoeffTuple_eq_ecCoeffTupleAlt]; exact exEC_z0_cube_coeff
  have h2 : (forestExtSym (ofTuple g) : 𝕜) * ecCoeffTupleAlt (𝕜 := 𝕜) g k z0sq_z2 = 2 := by
    rw [ofTuple_const3 z0, Finsupp.smul_single, smul_eq_mul, mul_one, forestExtSym_single,
      show Nat.factorial 3 = 6 by decide, h1]; norm_num
  exact ⟨h1, h2, fun heq ↦ by
    have hmul : (3 : 𝕜) * (3 : 𝕜)⁻¹ = (3 : 𝕜) * 2 :=
      congrArg (3 * ·) (h1.symm.trans (heq.trans h2))
    rw [mul_inv_cancel₀ (by norm_num : (3 : 𝕜) ≠ 0)] at hmul; norm_num at hmul⟩

end ExampleAndRemark

end Papers.arxiv_2405_11314.Ode
