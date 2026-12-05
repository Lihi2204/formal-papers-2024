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

public import Papers.arxiv_2405_11314.SpdeBaseForests

/-!
# SPDE Single Insertion `▸` and Simultaneous Insertion `⋆_1`

Formalization of the insertion products (`\eqref{insertion_SPDE}` and
`\eqref{insertion_multiple_SPDE}`) in Section 5.3 of Y. Bruned and Y. Hou, *Multi-indices
coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`), under standard Lean axioms:

1. **Single insertion `▸`**:
   `spdeInsertProd`, `spdeInsertProd_eq_sum_of_subset`, `spdeInsertProd_monomial`,
   `spdeFertility_of_mem_support_spdeInsertProd`, and `spdeInsertProd_witness`.
2. **Simultaneous insertion `⋆_1` and pairing identities**:
   `spdeStarOneTuple`, `spdeStarOne`, `spdeStarOne_ofTuple`, `spdePair_mul_monomial_one`,
   `spdePair_prod_monomial_one`, `foldlPderiv_ofFn_monomial_of_spdeNorm`,
   `spdePair_spdeStarOneTuple_monomial`, and `spdePair_spdeStarOne_monomial`.
-/

public section

namespace Papers.arxiv_2405_11314.Spde

open MvPolynomial

/-! ### 1. Single Insertion `▸` and Simultaneous Insertion `⋆_1` -/

section InsertionProducts

private lemma foldlPderiv_perm {σ R : Type*} [CommSemiring R] {l₁ l₂ : List σ}
    (h : List.Perm l₁ l₂) (q : MvPolynomial σ R) :
    MvPolynomial.foldlPderiv l₁ q = MvPolynomial.foldlPderiv l₂ q := by
  classical
  rw [MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv,
    MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv, (h.map _).sum_eq]

/-- Single insertion `p ▸ q = \sum_{w} (D^w p)(\partial_{z_{(0, w)}} q)`
(`\eqref{insertion_SPDE}`). -/
noncomputable def spdeInsertProd {L R : Type*} [CommSemiring R] [Zero L] {d : ℕ}
    (p q : MvPolynomial (L × CanonWord d) R) : MvPolynomial (L × CanonWord d) R := (by
  classical
  exact ∑ x ∈ q.vars.filter (·.1 = 0), spdeWordOp L R x.2 p * MvPolynomial.pderiv x q)

/-- Definitional expansion of `spdeInsertProd`. -/
theorem spdeInsertProd_def {L R : Type*} [CommSemiring R] [Zero L] {d : ℕ}
    (p q : MvPolynomial (L × CanonWord d) R) :
    spdeInsertProd p q = (by
      classical
      exact ∑ x ∈ q.vars.filter (·.1 = 0), spdeWordOp L R x.2 p * MvPolynomial.pderiv x q) := by
  rfl

/-- `spdeInsertProd p q` can be summed over any finite set `s` containing all canonical words
at label `0` occurring in `q.vars`. -/
theorem spdeInsertProd_eq_sum_of_subset {L R : Type*} [CommSemiring R] [Zero L] {d : ℕ}
    (p q : MvPolynomial (L × CanonWord d) R) {s : Finset (CanonWord d)}
    (hs : ∀ x ∈ q.vars, x.1 = 0 → x.2 ∈ s) :
    spdeInsertProd p q =
      ∑ w ∈ s, spdeWordOp L R w p * MvPolynomial.pderiv ((0 : L), w) q := by
  classical
  rw [spdeInsertProd_def]
  have himg : (∑ x ∈ q.vars.filter (·.1 = 0), spdeWordOp L R x.2 p * pderiv x q) =
      ∑ w ∈ (q.vars.filter (·.1 = 0)).image Prod.snd,
        spdeWordOp L R w p * pderiv ((0 : L), w) q := by
    have heq : (∑ x ∈ q.vars.filter (·.1 = 0), spdeWordOp L R x.2 p * pderiv x q) =
        ∑ x ∈ q.vars.filter (·.1 = 0), spdeWordOp L R x.2 p * pderiv ((0 : L), x.2) q :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [show ((0 : L), x.2) = x from Prod.ext (Finset.mem_filter.mp hx).2.symm rfl]
    rw [heq, Finset.sum_image]
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  rw [himg]
  refine Finset.sum_subset (fun w hw ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact hs x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2) fun w _ hwn ↦ ?_
  have hnot : ((0 : L), w) ∉ q.vars := fun hm ↦
    hwn (Finset.mem_image.mpr ⟨((0 : L), w), Finset.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩)
  rw [pderiv_eq_zero_of_notMem_vars hnot, mul_zero]

/-- Explicit monomial expansion of `spdeInsertProd`. -/
theorem spdeInsertProd_monomial {L R : Type*} [CommSemiring R] [Zero L] {d : ℕ}
    (β α : (L × CanonWord d) →₀ ℕ) (a b : R) :
    spdeInsertProd (monomial β a) (monomial α b) = (by
      classical
      exact ∑ x ∈ α.support.filter (·.1 = 0),
        spdeWordOp L R x.2 (monomial β a) *
          monomial (α - Finsupp.single x 1) ((α x : R) * b)) := by
  classical
  have hvars : ∀ x ∈ (monomial α b).vars, x.1 = 0 →
      x.2 ∈ (α.support.filter (·.1 = 0)).image Prod.snd := by
    intro x hx hx0
    obtain ⟨_, hδ, hkδ⟩ := (mem_vars_iff_mem_support x).mp hx
    rw [Finset.mem_singleton.mp (support_monomial_subset hδ)] at hkδ
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hkδ, hx0⟩, rfl⟩
  rw [spdeInsertProd_eq_sum_of_subset _ _ hvars]
  have himg : (∑ x ∈ α.support.filter (·.1 = 0),
        spdeWordOp L R x.2 (monomial β a) *
          monomial (α - Finsupp.single x 1) ((α x : R) * b)) =
      ∑ w ∈ (α.support.filter (·.1 = 0)).image Prod.snd,
        spdeWordOp L R w (monomial β a) *
          monomial (α - Finsupp.single ((0 : L), w) 1) ((α ((0 : L), w) : R) * b) := by
    have heq : (∑ x ∈ α.support.filter (·.1 = 0),
          spdeWordOp L R x.2 (monomial β a) *
            monomial (α - Finsupp.single x 1) ((α x : R) * b)) =
        ∑ x ∈ α.support.filter (·.1 = 0),
          spdeWordOp L R x.2 (monomial β a) *
            monomial (α - Finsupp.single ((0 : L), x.2) 1)
              ((α ((0 : L), x.2) : R) * b) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [show ((0 : L), x.2) = x from Prod.ext (Finset.mem_filter.mp hx).2.symm rfl]
    rw [heq, Finset.sum_image]
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  rw [himg]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [pderiv_monomial, mul_comm b]

/-- `spdeInsertProd` preserves SPDE population on monomials. -/
theorem spdeFertility_of_mem_support_spdeInsertProd {L R : Type*} [CommSemiring R] [Zero L]
    {d : ℕ} {β α γ : (L × CanonWord d) →₀ ℕ} {a b : R}
    (hβ : IsSpdePopulated β) (hα : IsSpdePopulated α)
    (hγ : γ ∈ (spdeInsertProd (monomial β a) (monomial α b)).support) :
    IsSpdePopulated γ := by
  classical
  rw [spdeInsertProd_monomial] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hsum⟩ := Finset.mem_add.mp (support_mul _ _ hγx)
  have hle : Finsupp.single x 1 ≤ α := Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hx).1))
  have hαs : spdeFertility α = spdeFertility (α - Finsupp.single x 1) +
      (1 - (canonLength x.2 : ℤ)) := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle, spdeFertility_add, spdeFertility_single]
    simp
  rw [isSpdePopulated_iff] at hα hβ
  rw [isSpdePopulated_iff, ← hsum, spdeFertility_add,
    spdeFertility_of_mem_support_spdeWordOp x.2 hδ₁, hβ,
    Finset.mem_singleton.mp (support_monomial_subset hδ₂)]
  linarith

/-- Concrete non-trivial witness for `spdeInsertProd` (`\eqref{insertion_SPDE}`). -/
theorem spdeInsertProd_witness {L R : Type*} [CommSemiring R] [Nontrivial R] [Zero L] :
    let w₀ : CanonWord 0 := (0, 0)
    let w₂ : CanonWord 0 := (0, Finsupp.single (Pi.single 0 1) 1)
    let z0 : (L × CanonWord 0) →₀ ℕ := Finsupp.single ((0 : L), w₀) 1
    let z0z2 : (L × CanonWord 0) →₀ ℕ := z0 + Finsupp.single ((0 : L), w₂) 1
    spdeInsertProd (monomial z0 (1 : R)) (monomial z0z2 1) = monomial z0z2 2 ∧
      spdeInsertProd (monomial z0 (1 : R)) (monomial z0 1) = monomial z0 1 ∧
      monomial z0 (1 : R) ≠ 0 ∧
      IsSpdeBaseZero z0z2 ∧
      spdeInsertProd (1 : MvPolynomial (L × CanonWord 0) R) (monomial z0 1) = 1 ∧
      ¬ IsSpdeBaseZero (0 : (L × CanonWord 0) →₀ ℕ) := by
  classical
  intro w₀ w₂ z0 z0z2
  have hne : w₀ ≠ w₂ := fun h ↦ by
    have hdeg := congrArg (fun w : CanonWord 0 ↦ canonLength w) h
    have hw0 : canonLength w₀ = 0 := by rw [show w₀ = 0 from rfl, canonLength_zero]
    have hw2 : canonLength w₂ = 1 := by
      rw [show canonLength w₂ = w₂.2.degree from rfl]; simp [w₂]
    omega
  have hne_pair : ((0 : L), w₀) ≠ ((0 : L), w₂) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have hD0 : spdeWordOp L R w₀ (monomial z0 (1 : R)) = monomial z0 1 := by
    rw [show w₀ = 0 from rfl, spdeWordOp_zero]
  have hD2 : spdeWordOp L R w₂ (monomial z0 (1 : R)) = monomial (Finsupp.single (0, w₂) 1) 1 := by
    rw [show w₂ = (0, Finsupp.single (Pi.single 0 1) 1) from rfl, spdeWordOp_single_n,
      spdeDeriv_monomial_eq_sum_elementaryShift,
      show z0.support = {((0 : L), w₀)} from Finsupp.support_single _ one_ne_zero,
      Finset.sum_singleton, show w₀.1 = 0 from rfl, shiftSet_zero_left, Finset.sum_singleton,
      multiBinom_zero_right, Nat.cast_one, one_smul, elementaryShift_monomial,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [z0]) h),
      show z0 - Finsupp.single ((0 : L), w₀) 1 = 0 from tsub_self z0, zero_add,
      show z0 ((0 : L), w₀) = 1 from Finsupp.single_eq_same,
      show ((0 : L), ((0 : Fin 1 → ℕ) - 0,
        w₀.2 + Finsupp.single ((Pi.single 0 1 : Fin 1 → ℕ) - 0) 1)) = ((0 : L), w₂) by
        refine Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl) (Finsupp.ext fun u ↦ ?_))
        change (0 : (Fin 1 → ℕ) →₀ ℕ) u + Finsupp.single (fun i ↦ Pi.single 0 1 i - 0) 1 u =
          Finsupp.single (Pi.single 0 1) 1 u
        simp,
      Nat.cast_one, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, not_isSpdeBaseZero_zero⟩
  · have hsupp : z0z2.support.filter (·.1 = 0) = {((0 : L), w₀), ((0 : L), w₂)} := by
      have hs : z0z2.support = {((0 : L), w₀), ((0 : L), w₂)} := by
        rw [show z0z2 = Finsupp.single ((0 : L), w₀) 1 + Finsupp.single ((0 : L), w₂) 1 from rfl,
          Finsupp.support_add_eq (by simp [hne_pair]), Finsupp.support_single _ one_ne_zero,
          Finsupp.support_single _ one_ne_zero]; rfl
      rw [hs]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> rfl⟩⟩
    rw [spdeInsertProd_monomial, hsupp, Finset.sum_pair hne_pair, hD0, hD2,
      show z0z2 ((0 : L), w₀) = 1 by simp [z0z2, z0, hne_pair.symm],
      show z0z2 ((0 : L), w₂) = 1 by simp [z0z2, z0, hne_pair],
      show z0z2 - Finsupp.single ((0 : L), w₀) 1 = Finsupp.single ((0 : L), w₂) 1 from
        add_tsub_cancel_left _ _,
      show z0z2 - Finsupp.single ((0 : L), w₂) 1 = z0 from add_tsub_cancel_right _ _,
      Nat.cast_one, one_mul, monomial_mul_monomial, monomial_mul_monomial, one_mul,
      add_comm (Finsupp.single ((0 : L), w₂) 1) z0, ← map_add (monomial z0z2)]
    norm_num
  · rw [spdeInsertProd_monomial,
      show z0.support.filter (·.1 = 0) = {((0 : L), w₀)} by
        rw [show z0.support = {((0 : L), w₀)} from Finsupp.support_single _ one_ne_zero]
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩,
      Finset.sum_singleton, hD0, show z0 ((0 : L), w₀) = 1 from Finsupp.single_eq_same,
      show z0 - Finsupp.single ((0 : L), w₀) 1 = 0 from tsub_self z0, Nat.cast_one, mul_one,
      monomial_zero', C_1, mul_one]
  · exact monomial_eq_zero.not.mpr one_ne_zero
  · rw [isSpdeBaseZero_iff]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have hw0 : canonLength w₀ = 0 := by rw [show w₀ = 0 from rfl, canonLength_zero]
      have hw2 : canonLength w₂ = 1 := by
        rw [show canonLength w₂ = w₂.2.degree from rfl]; simp [w₂]
      simp [z0z2, z0, hw0, hw2]
    · simp only [z0z2, z0, Finsupp.add_apply, Finsupp.single_apply, ne_eq] at hx
      split_ifs at hx with h1 h2 h3
      · rw [← h1]
      · rw [← h1]
      · rw [← h3]
      · simp at hx
  · rw [← C_1, ← monomial_zero', spdeInsertProd_monomial,
      show z0.support.filter (·.1 = 0) = {((0 : L), w₀)} by
        rw [show z0.support = {((0 : L), w₀)} from Finsupp.support_single _ one_ne_zero]
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩,
      Finset.sum_singleton, monomial_zero', C_1,
      show w₀ = 0 from rfl, spdeWordOp_zero,
      show z0 ((0 : L), (0 : CanonWord 0)) = 1 from Finsupp.single_eq_same,
      show z0 - Finsupp.single ((0 : L), (0 : CanonWord 0)) 1 = 0 from tsub_self z0,
      Nat.cast_one, mul_one, monomial_zero', C_1, one_mul]

private lemma foldlPderiv_zero {σ R : Type*} [CommSemiring R] (l : List σ) :
    MvPolynomial.foldlPderiv l (0 : MvPolynomial σ R) = 0 := by
  rw [MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv, map_zero, smul_zero]

/-- Tuple-indexed simultaneous insertion `g ⋆_1 q` (`\eqref{insertion_multiple_SPDE}`). -/
noncomputable def spdeStarOneTuple {L R : Type*} [CommSemiring R] [Zero L] {n d : ℕ}
    (g : Fin n → SpdePopulated L d) (q : MvPolynomial (L × CanonWord d) R) :
    MvPolynomial (L × CanonWord d) R := (by
  classical
  exact ∑ w ∈ Fintype.piFinset fun _ : Fin n ↦ (q.vars.filter (·.1 = 0)).image Prod.snd,
    (∏ i : Fin n, spdeWordOp L R (w i) (monomial (g i).1 1)) *
      MvPolynomial.foldlPderiv (List.ofFn fun i ↦ ((0 : L), w i)) q)

/-- Definitional expansion of `spdeStarOneTuple`. -/
theorem spdeStarOneTuple_def {L R : Type*} [CommSemiring R] [Zero L] {n d : ℕ}
    (g : Fin n → SpdePopulated L d) (q : MvPolynomial (L × CanonWord d) R) :
    spdeStarOneTuple g q = (by
      classical
      exact ∑ w ∈ Fintype.piFinset fun _ : Fin n ↦ (q.vars.filter (·.1 = 0)).image Prod.snd,
        (∏ i : Fin n, spdeWordOp L R (w i) (monomial (g i).1 1)) *
          MvPolynomial.foldlPderiv (List.ofFn fun i ↦ ((0 : L), w i)) q) := by rfl

/-- `spdeStarOneTuple g q` can be summed over any finite set `s` containing all canonical words
at label `0` occurring in `q.vars`. -/
theorem spdeStarOneTuple_eq_sum_of_subset {L R : Type*} [CommSemiring R] [Zero L] {n d : ℕ}
    (g : Fin n → SpdePopulated L d) (q : MvPolynomial (L × CanonWord d) R)
    {s : Finset (CanonWord d)} (hs : ∀ x ∈ q.vars, x.1 = 0 → x.2 ∈ s) :
    spdeStarOneTuple g q =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin n ↦ s),
        (∏ i : Fin n, spdeWordOp L R (w i) (monomial (g i).1 1)) *
          MvPolynomial.foldlPderiv (List.ofFn fun i ↦ ((0 : L), w i)) q := by
  classical
  rw [spdeStarOneTuple_def]
  have hsub : (Fintype.piFinset fun _ : Fin n ↦ (q.vars.filter (·.1 = 0)).image Prod.snd) ⊆
      (Fintype.piFinset fun _ : Fin n ↦ s) := fun w hw ↦
    Fintype.mem_piFinset.mpr fun i ↦ by
      obtain ⟨x, hx, hxw⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hw i)
      rw [← hxw]
      exact hs x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  refine Finset.sum_subset hsub fun w _ hwn ↦ ?_
  rw [Fintype.mem_piFinset] at hwn; push Not at hwn; obtain ⟨i, hi⟩ := hwn
  have hnot : ((0 : L), w i) ∉ q.vars := fun hm ↦
    hi (Finset.mem_image.mpr ⟨((0 : L), w i), Finset.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩)
  rcases n with _ | m
  · exact Fin.elim0 i
  · have hswap : ((0 : L), w i) ::
        List.ofFn (fun j : Fin m ↦ ((0 : L), w (Equiv.swap 0 i j.succ))) =
        List.ofFn fun j : Fin (m + 1) ↦ ((0 : L), w (Equiv.swap 0 i j)) := by
      rw [List.ofFn_succ]; simp
    have hperm : List.Perm (List.ofFn fun j : Fin (m + 1) ↦ ((0 : L), w j))
        (((0 : L), w i) :: List.ofFn fun j : Fin m ↦ ((0 : L), w (Equiv.swap 0 i j.succ))) := by
      rw [hswap]
      exact (Equiv.Perm.ofFn_comp_perm (Equiv.swap 0 i) (fun j ↦ ((0 : L), w j))).symm
    rw [foldlPderiv_perm hperm, MvPolynomial.foldlPderiv_cons,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, foldlPderiv_zero, mul_zero]

/-- Cast invariance of `spdeStarOneTuple`. -/
theorem spdeStarOneTuple_cast {L R : Type*} [CommSemiring R] [Zero L] {m n d : ℕ}
    (h : m = n) (g : Fin m → SpdePopulated L d) (q : MvPolynomial (L × CanonWord d) R) :
    spdeStarOneTuple (g ∘ Fin.cast h.symm) q = spdeStarOneTuple g q := by
  subst h; rfl

/-- Permutation invariance of `spdeStarOneTuple`. -/
theorem spdeStarOneTuple_comp_equiv {L R : Type*} [CommSemiring R] [Zero L] {n d : ℕ}
    (g : Fin n → SpdePopulated L d) (σ : Equiv.Perm (Fin n))
    (q : MvPolynomial (L × CanonWord d) R) :
    spdeStarOneTuple (g ∘ σ) q = spdeStarOneTuple g q := by
  classical
  rw [spdeStarOneTuple_def, spdeStarOneTuple_def]
  refine Finset.sum_nbij (fun w ↦ w ∘ σ.symm)
    (fun w hw ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hw (σ.symm i))
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h (σ i))
    (fun w hw ↦ ⟨w ∘ σ, Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hw (σ i),
      funext fun i ↦ by simp⟩) fun w _ ↦ ?_
  have hprod : (∏ i : Fin n, spdeWordOp L R (w i) (monomial ((g ∘ σ) i).1 (1 : R))) =
      ∏ i : Fin n, spdeWordOp L R ((w ∘ σ.symm) i) (monomial (g i).1 1) := by
    rw [← Equiv.prod_comp σ fun i ↦ spdeWordOp L R ((w ∘ σ.symm) i) (monomial (g i).1 1)]
    simp
  have hperm : List.Perm (List.ofFn fun i ↦ ((0 : L), w i))
      (List.ofFn fun i ↦ ((0 : L), (w ∘ σ.symm) i)) := by
    have h := Equiv.Perm.ofFn_comp_perm σ (fun i ↦ ((0 : L), (w ∘ σ.symm) i))
    dsimp only [Function.comp_def] at h ⊢
    simpa only [Equiv.symm_apply_apply] using h
  rw [hprod, foldlPderiv_perm hperm]

/-- Simultaneous insertion `f ⋆_1 q` of an undecorated SPDE forest `f` into `q`
(`\eqref{insertion_multiple_SPDE}`). -/
noncomputable def spdeStarOne {L R : Type*} [CommSemiring R] [Zero L] {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) (q : MvPolynomial (L × CanonWord d) R) :
    MvPolynomial (L × CanonWord d) R :=
  spdeStarOneTuple (spdeTreeRepTuple f) q

/-- Definitional expansion of `spdeStarOne`. -/
theorem spdeStarOne_def {L R : Type*} [CommSemiring R] [Zero L] {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) (q : MvPolynomial (L × CanonWord d) R) :
    spdeStarOne f q = spdeStarOneTuple (spdeTreeRepTuple f) q := by rfl

/-- Evaluation of `spdeStarOne` on any tuple representative `g` with `spdeTreeOfTuple g = f`. -/
theorem spdeStarOne_ofTuple {L R : Type*} [CommSemiring R] [Zero L] {n d : ℕ}
    (g : Fin n → SpdePopulated L d) {f : SpdePopulated L d →₀ ℕ}
    (hg : spdeTreeOfTuple g = f) (q : MvPolynomial (L × CanonWord d) R) :
    spdeStarOne f q = spdeStarOneTuple g q := by
  have hn : spdeTreeLength f = n := by rw [← hg, spdeTreeLength_ofTuple]
  let g' : Fin n → SpdePopulated L d := spdeTreeRepTuple f ∘ Fin.cast hn.symm
  obtain ⟨σ, hσ⟩ := (spdeTreeOfTuple_eq_ofTuple_iff_exists_perm g' g).mp
    (by dsimp only [g']; rw [spdeTreeOfTuple_comp_cast hn, spdeTreeOfTuple_repTuple, hg])
  rw [spdeStarOne_def, ← spdeStarOneTuple_cast hn (spdeTreeRepTuple f) q, ← hσ,
    spdeStarOneTuple_comp_equiv]

/-- Empty forest insertion acts as identity: `0 ⋆_1 q = q`. -/
@[simp, grind =] theorem spdeStarOne_zero {L R : Type*} [CommSemiring R] [Zero L] {d : ℕ}
    (q : MvPolynomial (L × CanonWord d) R) :
    spdeStarOne (0 : SpdePopulated L d →₀ ℕ) q = q := by
  rw [spdeStarOne_ofTuple (Fin.elim0 : Fin 0 → SpdePopulated L d) (spdeTreeOfTuple_zero _)]
  classical
  rw [spdeStarOneTuple_def]
  have hpi : (Fintype.piFinset fun _ : Fin 0 ↦ (q.vars.filter (·.1 = 0)).image Prod.snd) =
      {Fin.elim0} := by
    ext w; simp [funext_iff]
  rw [hpi, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    List.ofFn_zero, MvPolynomial.foldlPderiv_nil]

/-- Multiplicative splitting of `spdePair (u * v) (monomial β 1)` over `Finset.antidiagonal β`. -/
theorem spdePair_mul_monomial_one {L R : Type*} [CommSemiring R] {d : ℕ}
    (u v : MvPolynomial (L × CanonWord d) R) (β : (L × CanonWord d) →₀ ℕ) :
    spdePair (u * v) (monomial β 1) = (by
      classical
      exact ∑ q ∈ Finset.antidiagonal β,
        spdePair u (monomial q.1 1) * spdePair v (monomial q.2 1)) := by
  classical
  rw [spdePair_monomial_right, mul_one, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [spdePair_monomial_right, spdePair_monomial_right, mul_one, mul_one,
    ← Finset.mem_antidiagonal.mp hq, spdeSym_add, Nat.cast_mul]; ring

private lemma sum_orderedDecompositions_succ {σ R : Type*} [AddCommMonoid R]
    {d₀ d₁ d₂ : DecidableEq σ} (n : ℕ) (β : σ →₀ ℕ)
    (f : (Fin (n + 1) → (σ →₀ ℕ)) → R) :
    ∑ δ ∈ @Finsupp.orderedDecompositions σ d₀ (n + 1) β, f δ =
      @Finset.sum ((σ →₀ ℕ) × (σ →₀ ℕ)) R _
        (@Finset.antidiagonal (σ →₀ ℕ) _ (@Finsupp.instHasAntidiagonal σ d₂) β)
        (fun q ↦ ∑ γ ∈ @Finsupp.orderedDecompositions σ d₁ n q.2, f (Fin.cons q.1 γ)) := by
  let _ : DecidableEq σ := d₂
  let s : Finset (Fin (n + 1) → (σ →₀ ℕ)) :=
    (Finset.antidiagonal β).biUnion
      fun q ↦ (@Finsupp.orderedDecompositions σ d₁ n q.2).image fun γ ↦ Fin.cons q.1 γ
  have h1 : @Finsupp.orderedDecompositions σ d₀ (n + 1) β = s := by
    ext δ
    simp only [s, Finsupp.mem_orderedDecompositions, Finset.mem_biUnion, Finset.mem_antidiagonal,
      Finset.mem_image, Prod.exists]
    constructor
    · intro hsum
      refine ⟨δ 0, ∑ i : Fin n, δ i.succ, ?_, fun i ↦ δ i.succ, rfl, ?_⟩
      · simpa [Fin.sum_univ_succ] using hsum
      · ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    · rintro ⟨a, b, rfl, γ, rfl, rfl⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
  rw [h1, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact Finset.sum_image fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.succ
  · intro q₁ hq₁ q₂ hq₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro δ h1' h2'; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨_, _, h2''⟩ := Finset.mem_image.mp h2'
    have h0 : q₁.1 = q₂.1 := (by simpa using congrFun h2'' 0 : q₂.1 = q₁.1).symm
    exact hne (Prod.ext h0 (add_left_cancel ((Finset.mem_antidiagonal.mp hq₁).trans
      ((Finset.mem_antidiagonal.mp hq₂).symm.trans (by rw [h0])))))

/-- Multiplicative splitting of `spdePair (∏ i, p i) (monomial β 1)` over ordered
decompositions of `β`. -/
theorem spdePair_prod_monomial_one {L R : Type*} [CommSemiring R] {d : ℕ} :
    ∀ (n : ℕ) (p : Fin n → MvPolynomial (L × CanonWord d) R) (β : (L × CanonWord d) →₀ ℕ),
      spdePair (∏ i : Fin n, p i) (monomial β 1) = (by
        classical
        exact ∑ hatβ ∈ Finsupp.orderedDecompositions n β,
          ∏ i : Fin n, spdePair (p i) (monomial (hatβ i) 1))
  | 0, _, β => by
    classical
    rw [Finset.univ_eq_empty, Finset.prod_empty, ← C_1, ← monomial_zero',
      spdePair_monomial_left, spdeSym_zero, Nat.cast_one, one_mul, coeff_monomial]
    by_cases hβ : β = 0 <;> simp [hβ]
  | n + 1, p, β => by
    classical
    rw [Fin.prod_univ_succ, spdePair_mul_monomial_one]
    trans ∑ q ∈ Finset.antidiagonal β,
        ∑ γ ∈ Finsupp.orderedDecompositions n q.2,
          ∏ i : Fin (n + 1),
            spdePair (p i)
              (monomial ((Fin.cons q.1 γ : Fin (n + 1) → (L × CanonWord d) →₀ ℕ) i) 1)
    · refine Finset.sum_congr (by ext; simp only [Finset.mem_antidiagonal]) fun q _ ↦ ?_
      rw [spdePair_prod_monomial_one n (fun i : Fin n ↦ p i.succ) q.2, Finset.mul_sum]
      refine Finset.sum_congr (by ext; simp only [Finsupp.mem_orderedDecompositions]) fun γ _ ↦ ?_
      rw [Fin.prod_univ_succ]; simp
    · exact (sum_orderedDecompositions_succ (R := R) n β
        (fun δ ↦ ∏ i : Fin (n + 1), spdePair (p i) (monomial (δ i) 1))).symm

/-- Under `spdeNorm α = n` and base-zero support, `foldlPderiv` on `monomial α 1` yields
`C (degreeFactorialProd α)` when `spdeBaseTupleMultiIndex w = α` and `0` otherwise. -/
theorem foldlPderiv_ofFn_monomial_of_spdeNorm {L R : Type*} [CommSemiring R] [Zero L]
    {n d : ℕ} (w : Fin n → CanonWord d) {α : (L × CanonWord d) →₀ ℕ} (hn : spdeNorm α = n)
    [Decidable (spdeBaseTupleMultiIndex (L := L) w = α)] :
    MvPolynomial.foldlPderiv (List.ofFn fun i ↦ ((0 : L), w i)) (monomial α (1 : R)) =
      if spdeBaseTupleMultiIndex (L := L) w = α then
        C (MvPolynomial.degreeFactorialProd α : R)
      else 0 := by
  classical
  by_cases h : spdeBaseTupleMultiIndex (L := L) w = α
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
    have hw : (∑ i : Fin n, Finsupp.single ((0 : L), w i) 1) = α := by
      rwa [← spdeBaseTupleMultiIndex_def]
    simpa only [mul_one] using
      MvPolynomial.foldlPderiv_ofFn_monomial_eq_C (R := R) (fun i ↦ ((0 : L), w i)) hw 1
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
      MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv,
      show ((List.ofFn fun i ↦ ((0 : L), w i)).map fun x ↦ Finsupp.single x 1).sum =
        spdeBaseTupleMultiIndex (L := L) w by
          rw [List.map_ofFn, List.sum_ofFn, spdeBaseTupleMultiIndex_def]; rfl, hasseDeriv_monomial]
    obtain ⟨j, hj, hlt⟩ : ∃ j ∈ (spdeBaseTupleMultiIndex (L := L) w).support,
        α j < spdeBaseTupleMultiIndex (L := L) w j := by
      by_contra hall; push Not at hall
      have hle : spdeBaseTupleMultiIndex (L := L) w ≤ α := fun j ↦
        if hj : j ∈ (spdeBaseTupleMultiIndex (L := L) w).support then hall j hj
        else by rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
      have hnorm : spdeNorm α = spdeNorm (spdeBaseTupleMultiIndex (L := L) w) +
          spdeNorm (α - spdeBaseTupleMultiIndex (L := L) w) := by
        conv_lhs => rw [← tsub_add_cancel_of_le hle, add_comm, spdeNorm_add]
      rw [spdeNorm_spdeBaseTupleMultiIndex, hn] at hnorm
      exact h (by rw [← add_tsub_cancel_of_le hle,
        (spdeNorm_eq_zero_iff _).mp (by omega : spdeNorm (α - spdeBaseTupleMultiIndex w) = 0),
        add_zero])
    rw [Finsupp.prod, Finset.prod_eq_zero (f := fun a ↦ (α a).choose
        ((spdeBaseTupleMultiIndex (L := L) w) a)) hj (Nat.choose_eq_zero_of_lt hlt),
      Nat.cast_zero, zero_mul, monomial_zero, smul_zero]

/-- Pairing `spdeStarOneTuple g (monomial α.1 1)` against `monomial β 1` under
`spdeNorm α.1 = n` (`\eqref{insertion_multiple_SPDE}`). -/
theorem spdePair_spdeStarOneTuple_monomial {L R : Type*} [CommSemiring R] [Zero L] {n d : ℕ}
    (g : Fin n → SpdePopulated L d) (α : SpdeBaseZero L d) (β : (L × CanonWord d) →₀ ℕ)
    (hn : spdeNorm α.1 = n) {s : Finset (CanonWord d)} (hα : ∀ x ∈ α.1.support, x.2 ∈ s) :
    spdePair (spdeStarOneTuple g (monomial α.1 (1 : R))) (monomial β 1) = (by
      classical
      exact ∑ w ∈ (Fintype.piFinset fun _ : Fin n ↦ s).filter
          (fun w ↦ spdeBaseTupleMultiIndex (L := L) w = α.1),
        (MvPolynomial.degreeFactorialProd α.1 : R) *
          ∑ hatβ ∈ Finsupp.orderedDecompositions n β, ∏ i : Fin n,
            spdePair (spdeWordOp L R (w i) (monomial (g i).1 (1 : R)))
              (monomial (hatβ i) 1)) := by
  classical
  have hvars : ∀ x ∈ (monomial α.1 (1 : R)).vars, x.1 = 0 → x.2 ∈ s := fun x hx _ ↦ by
    obtain ⟨_, hδ, hkδ⟩ := (mem_vars_iff_mem_support x).mp hx
    rw [Finset.mem_singleton.mp (support_monomial_subset hδ)] at hkδ
    exact hα x hkδ
  rw [spdeStarOneTuple_eq_sum_of_subset g _ hvars, map_sum, LinearMap.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [foldlPderiv_ofFn_monomial_of_spdeNorm w hn]
  by_cases hw : spdeBaseTupleMultiIndex (L := L) w = α.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h), ite_eq_left_iff.mpr (fun h ↦ absurd hw h),
      mul_comm, C_mul', map_smul, LinearMap.smul_apply, smul_eq_mul, spdePair_prod_monomial_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hw), mul_zero, map_zero, LinearMap.zero_apply]

/-- Pairing `spdeStarOne f (monomial α.1 1)` against `monomial β 1` under
`spdeNorm α.1 = spdeTreeLength f`. -/
theorem spdePair_spdeStarOne_monomial {L R : Type*} [CommSemiring R] [Zero L] {d : ℕ}
    (f : SpdePopulated L d →₀ ℕ) (α : SpdeBaseZero L d) (β : (L × CanonWord d) →₀ ℕ)
    (hn : spdeNorm α.1 = spdeTreeLength f) {s : Finset (CanonWord d)}
    (hα : ∀ x ∈ α.1.support, x.2 ∈ s) :
    spdePair (spdeStarOne f (monomial α.1 (1 : R))) (monomial β 1) = (by
      classical
      exact ∑ w ∈ (Fintype.piFinset fun _ : Fin (spdeTreeLength f) ↦ s).filter
          (fun w ↦ spdeBaseTupleMultiIndex (L := L) w = α.1),
        (MvPolynomial.degreeFactorialProd α.1 : R) *
          ∑ hatβ ∈ Finsupp.orderedDecompositions (spdeTreeLength f) β,
            ∏ i : Fin (spdeTreeLength f),
              spdePair (spdeWordOp L R (w i) (monomial (spdeTreeRepTuple f i).1 (1 : R)))
                (monomial (hatβ i) 1)) :=
  spdePair_spdeStarOneTuple_monomial (spdeTreeRepTuple f) α β hn hα

end InsertionProducts

end Papers.arxiv_2405_11314.Spde
