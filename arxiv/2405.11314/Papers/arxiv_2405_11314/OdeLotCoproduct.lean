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
# Explicit Formulae for the Linares–Otto–Tempelmayr ODE Coproduct `Δ`

Formalization of Section 3.3 (`\label{LOT_coproduct}`, and
`\label{alternative_LOT}`) of Y. Bruned and Y. Hou, *Multi-indices coproducts from ODEs to
singular SPDEs* (`arXiv:2405.11314`), under standard Lean axioms: `populatedLeNorm` and
`admissibleForests`, `lotCoprod` and `lotCoeff` with `starTwoPair` duality and span/global
uniqueness, `lotCoprodAlt` and `lotCoprod_eq_lotCoprodAlt`, and Example 1 (`lotCoprod_exOne`).

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_11314.Ode

open scoped TensorProduct

/-! ### 1. Finite Admissible Index Sets -/

section AdmissibleSets

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) : (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, Finset.sum_insert hi, ih]

private lemma odeNorm_mono {α β : ℕ →₀ ℕ} (h : α ≤ β) : odeNorm α ≤ odeNorm β := by
  rw [odeNorm_def, odeNorm_def, Finsupp.degree_apply, Finsupp.degree_apply]
  exact (Finset.sum_le_sum fun k _ ↦ h k).trans
    (Finset.sum_le_sum_of_subset (Finsupp.support_mono h))

private lemma support_subset_range_of_isPopulated_of_odeNorm_le {m : ℕ} {β : ℕ →₀ ℕ}
    (hpop : IsPopulated β) (hnorm : odeNorm β ≤ m) : β.support ⊆ Finset.range (m + 1) := by
  intro k hk; rw [Finset.mem_range]; by_contra hklt
  have hkpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  have h0m := Finsupp.mem_support_iff.mpr hpop.pos_zero.ne'
  have hke : k ∈ β.support.erase 0 := Finset.mem_erase.mpr ⟨by omega, hk⟩
  have hle_sum : β 0 + β k ≤ odeNorm β := by
    rw [odeNorm_def, Finsupp.degree_apply, ← Finset.add_sum_erase _ _ h0m,
      ← Finset.add_sum_erase _ _ hke]; omega
  have hrest : ∑ j ∈ (β.support.erase 0).erase k, (1 - (j : ℤ)) * (β j : ℤ) ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (Int.ofNat_le.mpr (Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase
        (Finset.mem_of_mem_erase hj))))) (Int.natCast_nonneg _)
  have hfert : fertility β = (β 0 : ℤ) + (1 - (k : ℤ)) * (β k : ℤ) +
      ∑ j ∈ (β.support.erase 0).erase k, (1 - (j : ℤ)) * (β j : ℤ) := by
    rw [fertility_def, Finsupp.sum, ← Finset.add_sum_erase _ _ h0m,
      ← Finset.add_sum_erase _ _ hke]; simp only [Nat.cast_zero, sub_zero, one_mul, add_assoc]
  have hpop1 := (isPopulated_iff β).mp hpop
  have hmul : (1 - (k : ℤ)) * (β k : ℤ) ≤ -(m : ℤ) := by nlinarith
  omega

private lemma sum_single_inj_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (emb : ι → α) (hemb : Function.Injective emb) (g : ι → ℕ) (a : α) :
    (∑ i : ι, Finsupp.single (emb i) (g i)) a =
      if h : ∃ i, emb i = a then g h.choose else 0 := by
  classical rw [finsupp_finset_sum_apply]; split_ifs with ha
  · rw [Finset.sum_eq_single ha.choose (fun j _ hj ↦ Finsupp.single_eq_of_ne fun h ↦
      hj (hemb (h.symm.trans ha.choose_spec.symm))) (fun h ↦ absurd (Finset.mem_univ _) h),
      ha.choose_spec, Finsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne fun h ↦ ha ⟨j, h.symm⟩

/-- Populated ODE multi-indices `\beta \in \mathcal{M}` with `odeNorm \beta \le m`. -/
noncomputable def populatedLeNorm (m : ℕ) : Finset Populated := (by
  classical exact (((Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (m + 1)).image fun g ↦
    ∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (g i)).filter (odeNorm · ≤ m)).subtype IsPopulated)

/-- Definitional expansion of `populatedLeNorm`. -/
theorem populatedLeNorm_def (m : ℕ) : populatedLeNorm m = (by classical
  exact (((Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (m + 1)).image fun g ↦
    ∑ i : Fin (m + 1), Finsupp.single (i : ℕ) (g i)).filter (odeNorm · ≤ m)).subtype IsPopulated)
    := rfl

/-- Membership characterization for `populatedLeNorm`. -/
@[simp, grind =]
theorem mem_populatedLeNorm_iff (m : ℕ) (β : Populated) :
    β ∈ populatedLeNorm m ↔ odeNorm β.1 ≤ m := by
  classical rw [populatedLeNorm_def, Finset.mem_subtype, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun hnorm ↦ ⟨⟨fun i : Fin (m + 1) ↦ β.1 i, Fintype.mem_piFinset.mpr
    fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans hnorm)),
      ?_⟩, hnorm⟩⟩
  ext k; rw [sum_single_inj_apply _ Fin.val_injective]; split_ifs with hk
  · exact congrArg β.1 hk.choose_spec
  · exact (Finsupp.notMem_support_iff.mp fun hm ↦ hk ⟨⟨k, Finset.mem_range.mp
      (support_subset_range_of_isPopulated_of_odeNorm_le β.2 hnorm hm)⟩, rfl⟩).symm

/-- `populatedLeNorm 0` is empty. -/
@[simp, grind =]
theorem populatedLeNorm_zero : populatedLeNorm 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro β hβ
  rw [mem_populatedLeNorm_iff] at hβ; have := β.2.odeNorm_pos; omega

/-- Nonempty admissible forests `f : Populated →₀ ℕ` with `forestSum f \le \beta`. -/
noncomputable def admissibleForests (β : ℕ →₀ ℕ) : Finset (Populated →₀ ℕ) := (by
  classical exact (((Fintype.piFinset fun _ : populatedLeNorm (odeNorm β) ↦
    Finset.range (odeNorm β + 1)).image fun g ↦ ∑ γ : populatedLeNorm (odeNorm β),
      Finsupp.single (γ : Populated) (g γ)).filter fun f ↦ f ≠ 0 ∧ forestSum f ≤ β))

/-- Definitional expansion of `admissibleForests`. -/
theorem admissibleForests_def (β : ℕ →₀ ℕ) : admissibleForests β = (by
  classical exact (((Fintype.piFinset fun _ : populatedLeNorm (odeNorm β) ↦
    Finset.range (odeNorm β + 1)).image fun g ↦ ∑ γ : populatedLeNorm (odeNorm β),
      Finsupp.single (γ : Populated) (g γ)).filter fun f ↦ f ≠ 0 ∧ forestSum f ≤ β)) := rfl

/-- Membership characterization for `admissibleForests`. -/
@[simp, grind =]
theorem mem_admissibleForests_iff (β : ℕ →₀ ℕ) (f : Populated →₀ ℕ) :
    f ∈ admissibleForests β ↔ f ≠ 0 ∧ forestSum f ≤ β := by
  classical rw [admissibleForests_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨_, hf⟩ ↦ hf, fun ⟨hfne, hle⟩ ↦ ?_⟩
  have hnorm : forestNorm f ≤ odeNorm β := odeNorm_forestSum f ▸ odeNorm_mono hle
  have hbound : ∀ γ ∈ f.support, f γ * odeNorm γ.1 ≤ odeNorm β := fun γ hγ ↦ by
    rw [forestNorm_def, Finsupp.sum, odeNorm_def] at hnorm; exact (Finset.single_le_sum
      (f := fun a ↦ f a * a.1.degree) (fun _ _ ↦ Nat.zero_le _) hγ).trans hnorm
  refine ⟨⟨fun γ ↦ f γ.1, Fintype.mem_piFinset.mpr fun γ ↦ Finset.mem_range.mpr (by
    by_cases hm : γ.1 ∈ f.support
    · exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ γ.1.2.odeNorm_pos).trans (hbound _ hm))
    · simp [Finsupp.notMem_support_iff.mp hm]), ?_⟩, hfne, hle⟩
  ext γ; rw [sum_single_inj_apply _ Subtype.val_injective]; split_ifs with hγ
  · exact congrArg f hγ.choose_spec
  · exact (Finsupp.notMem_support_iff.mp fun hm ↦ hγ ⟨⟨γ, (mem_populatedLeNorm_iff _ _).mpr
      ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))).trans
        (hbound γ hm))⟩, rfl⟩).symm

/-- `admissibleForests 0` is empty. -/
@[simp, grind =]
theorem admissibleForests_zero : admissibleForests 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro f hf; rw [mem_admissibleForests_iff] at hf
  have h0 : forestSum f = 0 := le_antisymm hf.2 (fun _ ↦ Nat.zero_le _)
  exact hf.1 ((forestNorm_eq_zero_iff f).mp (by rw [← odeNorm_forestSum, h0, odeNorm_zero]))

/-- Remainder `\beta.1 - forestSum f` has fertility `1 - forestLength f`. -/
theorem fertility_sub_forestSum {β : Populated} {f : Populated →₀ ℕ} (hf : forestSum f ≤ β.1) :
    fertility (β.1 - forestSum f) = 1 - (forestLength f : ℤ) := by
  have hfert := congrArg fertility (add_tsub_cancel_of_le hf)
  rw [fertility_add, fertility_forestSum, (isPopulated_iff β.1).mp β.2] at hfert; linarith

end AdmissibleSets

/-! ### 2. First Explicit Formula and Duality -/

section LotCoproduct

/-- Coefficient in `\eqref{explicit_coproduct_BCK_1}` for `(f, βbar, β)`. -/
noncomputable def lotCoeff {𝕜 : Type*} [Field 𝕜] (f : Populated →₀ ℕ) (βbar β : Populated) : 𝕜 :=
  ((symFactor β.1 : 𝕜) / ((forestSym f : 𝕜) * (symFactor βbar.1 : 𝕜))) *
    (pair ((odeDeriv 𝕜)^[forestLength f] (MvPolynomial.monomial βbar.1 (1 : 𝕜)))
      (MvPolynomial.monomial (β.1 - forestSum f) (1 : 𝕜)) / (symFactor (β.1 - forestSum f) : 𝕜))

/-- Definitional expansion of `lotCoeff`. -/
theorem lotCoeff_def {𝕜 : Type*} [Field 𝕜] (f : Populated →₀ ℕ) (βbar β : Populated) :
    lotCoeff (𝕜 := 𝕜) f βbar β = ((symFactor β.1 : 𝕜) / ((forestSym f : 𝕜) *
      (symFactor βbar.1 : 𝕜))) * (pair ((odeDeriv 𝕜)^[forestLength f]
        (MvPolynomial.monomial βbar.1 (1 : 𝕜))) (MvPolynomial.monomial (β.1 - forestSum f)
        (1 : 𝕜)) / (symFactor (β.1 - forestSum f) : 𝕜)) := rfl

/-- Explicit Linares–Otto–Tempelmayr coproduct `\Delta z^\beta`. -/
noncomputable def lotCoprod {𝕜 : Type*} [Field 𝕜] (β : Populated) :
    MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜 :=
  1 ⊗ₜ[𝕜] MvPolynomial.monomial β.1 (1 : 𝕜) + forestBasis (Finsupp.single β 1) ⊗ₜ[𝕜] 1 +
    ∑ f ∈ admissibleForests β.1, ∑ βbar ∈ populatedLeNorm (odeNorm (β.1 - forestSum f)),
      lotCoeff (𝕜 := 𝕜) f βbar β • (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜))

/-- Definitional expansion of `lotCoprod`. -/
theorem lotCoprod_def {𝕜 : Type*} [Field 𝕜] (β : Populated) : lotCoprod (𝕜 := 𝕜) β =
    1 ⊗ₜ[𝕜] MvPolynomial.monomial β.1 (1 : 𝕜) + forestBasis (Finsupp.single β 1) ⊗ₜ[𝕜] 1 +
      ∑ f ∈ admissibleForests β.1, ∑ βbar ∈ populatedLeNorm (odeNorm (β.1 - forestSum f)),
        lotCoeff (𝕜 := 𝕜) f βbar β •
          (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜)) := rfl

private lemma pair_iterate_odeDeriv_monomial_eq_zero_of_ne_norm {𝕜 : Type*} [Field 𝕜]
    (n : ℕ) {α γ : ℕ →₀ ℕ} (hne : odeNorm γ ≠ odeNorm α) :
    pair ((odeDeriv 𝕜)^[n] (MvPolynomial.monomial α (1 : 𝕜)))
      (MvPolynomial.monomial γ (1 : 𝕜)) = 0 := by
  rw [pair_monomial_right, mul_one, MvPolynomial.notMem_support_iff.mp
    fun hm ↦ hne (odeNorm_of_mem_support_iterate_odeDeriv n hm), mul_zero]

private lemma tensorPair_lotCoprod_sum_eq_zero {𝕜 : Type*} [Field 𝕜]
    {f : Populated →₀ ℕ} {γ : ℕ →₀ ℕ} {β : Populated}
    (h : f ∉ admissibleForests β.1 ∨ ¬ IsPopulated γ) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial γ (1 : 𝕜))
      (∑ g ∈ admissibleForests β.1, ∑ δ ∈ populatedLeNorm (odeNorm (β.1 - forestSum g)),
        lotCoeff (𝕜 := 𝕜) g δ β • (forestBasis g ⊗ₜ[𝕜] MvPolynomial.monomial δ.1 (1 : 𝕜))) =
      0 := by
  simp only [map_sum]; refine Finset.sum_eq_zero fun g hg ↦ Finset.sum_eq_zero fun δ _ ↦ ?_
  rw [map_smul, smul_eq_mul, tensorPair_tmul, forestPair_forestBasis, pair_monomial]
  split_ifs with hfg hgd <;>
    [exact h.elim (fun hf ↦ absurd (hfg ▸ hg) hf) (fun hγ ↦ absurd (hgd ▸ δ.2) hγ);
      simp; simp; simp]

private lemma tensorPair_lotCoprod_sum_populated {𝕜 : Type*} [Field 𝕜]
    {f : Populated →₀ ℕ} {β : Populated} (hf : f ∈ admissibleForests β.1) (βbar : Populated) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜))
      (∑ g ∈ admissibleForests β.1, ∑ δ ∈ populatedLeNorm (odeNorm (β.1 - forestSum g)),
        lotCoeff (𝕜 := 𝕜) g δ β • (forestBasis g ⊗ₜ[𝕜] MvPolynomial.monomial δ.1 (1 : 𝕜))) =
      if odeNorm βbar.1 ≤ odeNorm (β.1 - forestSum f) then
        lotCoeff (𝕜 := 𝕜) f βbar β * ((forestSym f : 𝕜) * (symFactor βbar.1 : 𝕜)) else 0 := by
  rw [map_sum, Finset.sum_eq_single f (fun g _ hne ↦ by
      simp only [map_sum]; exact Finset.sum_eq_zero fun δ _ ↦ by
        rw [map_smul, smul_eq_mul, tensorPair_tmul, forestPair_forestBasis,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_mul, mul_zero])
    (fun h ↦ absurd hf h), map_sum]
  split_ifs with hnorm
  · rw [Finset.sum_eq_single βbar (fun δ _ hne ↦ by
        rw [map_smul, smul_eq_mul, tensorPair_tmul, pair_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h.symm) hne), mul_zero, mul_zero])
      (fun h ↦ absurd ((mem_populatedLeNorm_iff _ _).mpr hnorm) h), map_smul, smul_eq_mul,
      tensorPair_tmul, forestPair_forestBasis, pair_monomial,
      ite_eq_left_iff.mpr (absurd rfl), ite_eq_left_iff.mpr (absurd rfl), mul_one, mul_one]
  · exact Finset.sum_eq_zero fun δ hδ ↦ by
      rw [map_smul, smul_eq_mul, tensorPair_tmul, pair_monomial]
      split_ifs with h <;> [exact absurd (h ▸ (mem_populatedLeNorm_iff _ _).mp hδ) hnorm; simp]

/-- Non-primitive duality identity for `lotCoprod` (`\eqref{dual_Delta}`). -/
theorem tensorPair_lotCoprod_nonprimitive {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {f : Populated →₀ ℕ} (hf : f ≠ 0) (βbar β : Populated) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜)) (lotCoprod β) =
      pair (starTwo f (MvPolynomial.monomial βbar.1 (1 : 𝕜)))
        (MvPolynomial.monomial β.1 (1 : 𝕜)) := by
  rw [lotCoprod_def, map_add, map_add, tensorPair_tmul, ← forestBasis_zero (R := 𝕜),
    forestPair_forestBasis, ite_eq_right_iff.mpr (fun h ↦ absurd h hf), zero_mul, zero_add,
    tensorPair_tmul, pair_one_right, MvPolynomial.constantCoeff_monomial,
    ite_eq_right_iff.mpr (fun h ↦ absurd h βbar.2.ne_zero), mul_zero, zero_add,
    pair_starTwo_monomial]
  by_cases hmem : f ∈ admissibleForests β.1
  · have hle : forestSum f ≤ β.1 := ((mem_admissibleForests_iff β.1 f).mp hmem).2
    rw [tensorPair_lotCoprod_sum_populated hmem, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    split_ifs with hnorm
    · have hsym : symFactor β.1 = symFactor (forestSum f) * symFactor (β.1 - forestSum f) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle, symFactor_add]
      have ⟨h1, h2, h3⟩ : (forestSym f : 𝕜) ≠ 0 ∧ (symFactor βbar.1 : 𝕜) ≠ 0 ∧
          (symFactor (β.1 - forestSum f) : 𝕜) ≠ 0 := ⟨Nat.cast_ne_zero.mpr (forestSym_ne_zero f),
        Nat.cast_ne_zero.mpr (symFactor_ne_zero _), Nat.cast_ne_zero.mpr (symFactor_ne_zero _)⟩
      rw [lotCoeff_def, hsym, Nat.cast_mul]; field_simp
    · rw [pair_iterate_odeDeriv_monomial_eq_zero_of_ne_norm _ (by omega), mul_zero]
  · rw [tensorPair_lotCoprod_sum_eq_zero (Or.inl hmem), ite_eq_right_iff.mpr
      fun hle ↦ absurd ((mem_admissibleForests_iff β.1 f).mpr ⟨hf, hle⟩) hmem]

/-- Empty-forest duality identity for `lotCoprod` (`\eqref{dual_Delta}`). -/
theorem tensorPair_lotCoprod_emptyForest {𝕜 : Type*} [Field 𝕜] (βbar β : Populated) :
    tensorPair ((1 : MvPolynomial Populated 𝕜) ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜))
        (lotCoprod β) =
      pair (starTwo 0 (MvPolynomial.monomial βbar.1 (1 : 𝕜)))
        (MvPolynomial.monomial β.1 (1 : 𝕜)) := by
  have h0 : (0 : Populated →₀ ℕ) ∉ admissibleForests β.1 :=
    fun h ↦ ((mem_admissibleForests_iff β.1 0).mp h).1 rfl
  rw [lotCoprod_def, map_add, map_add, ← forestBasis_zero (R := 𝕜),
    tensorPair_lotCoprod_sum_eq_zero (Or.inl h0), add_zero, tensorPair_tmul, forestBasis_zero,
    forestPair_one_left, map_one, one_mul, starTwo_zero, tensorPair_tmul, pair_one_right,
    MvPolynomial.constantCoeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h βbar.2.ne_zero),
    mul_zero, add_zero]

/-- Right-unit duality identity for `lotCoprod` (`\eqref{dual_Delta}` + `\eqref{convention}`). -/
theorem tensorPair_lotCoprod_unitRight {𝕜 : Type*} [Field 𝕜] (f : Populated →₀ ℕ)
    (β : Populated) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial ℕ 𝕜)) (lotCoprod β) =
      forestPair (forestBasis f : MvPolynomial Populated 𝕜)
        (forestBasis (Finsupp.single β 1)) := by
  rw [lotCoprod_def, map_add, map_add]
  conv_lhs => arg 2; rw [← MvPolynomial.C_1 (R := 𝕜), ← MvPolynomial.monomial_zero',
    tensorPair_lotCoprod_sum_eq_zero (Or.inr not_isPopulated_zero)]
  rw [add_zero, tensorPair_tmul, pair_one_left, MvPolynomial.constantCoeff_monomial,
    ite_eq_right_iff.mpr (fun h ↦ absurd h β.2.ne_zero), mul_zero, zero_add, tensorPair_tmul,
    pair_one_left, map_one, mul_one]

private lemma iterate_odeDeriv_add {R : Type*} [CommSemiring R] (n : ℕ)
    (p q : MvPolynomial ℕ R) :
    (odeDeriv R)^[n] (p + q) = (odeDeriv R)^[n] p + (odeDeriv R)^[n] q := by
  induction n <;> simp [Function.iterate_succ_apply', *]

private lemma iterate_odeDeriv_smul {R : Type*} [CommSemiring R] (n : ℕ) (a : R)
    (p : MvPolynomial ℕ R) : (odeDeriv R)^[n] (a • p) = a • (odeDeriv R)^[n] p := by
  induction n <;> simp [Function.iterate_succ_apply', *]

private lemma pair_starTwo_monomial_eq_zero_of_not_isPopulated {𝕜 : Type*} [Field 𝕜]
    (f : Populated →₀ ℕ) {γ : ℕ →₀ ℕ} (hnot : ¬ IsPopulated γ) (β : Populated) :
    pair (starTwo f (MvPolynomial.monomial γ (1 : 𝕜)))
      (MvPolynomial.monomial β.1 (1 : 𝕜)) = 0 := by
  rw [pair_starTwo_monomial]; split_ifs with hle
  · rw [pair_monomial_right, mul_one, MvPolynomial.notMem_support_iff.mp fun hm ↦ hnot
      ((isPopulated_iff γ).mpr (by
        have := fertility_of_mem_support_iterate_odeDeriv (forestLength f) hm
        rw [fertility_sub_forestSum hle] at this; linarith)), mul_zero, mul_zero]
  · rfl

/-- Unified duality identity for `lotCoprod` against `starTwoPair`. -/
theorem tensorPair_lotCoprod_starTwoPair {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (f : Populated →₀ ℕ) (q : MvPolynomial ℕ 𝕜) (β : Populated) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] q) (lotCoprod β) = starTwoPair f q β := by
  induction q using MvPolynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ih₁, ih₂, starTwoPair_def,
      starTwo_def, iterate_odeDeriv_add, mul_add, add_mul]; ring
  | monomial γ a =>
    rw [← mul_one a, ← smul_eq_mul, ← MvPolynomial.smul_monomial, TensorProduct.tmul_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul, starTwoPair_def, starTwo_def,
      iterate_odeDeriv_smul, mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul,
      MvPolynomial.constantCoeff_smul, smul_eq_mul, mul_assoc, ← mul_add]
    refine congrArg (a * ·) ?_
    by_cases hγ0 : γ = 0
    · subst hγ0; rw [MvPolynomial.monomial_zero', map_one, tensorPair_lotCoprod_unitRight,
        ← starTwo_def, ← starTwoPair_def, starTwoPair_one]
    · by_cases hpop : IsPopulated γ
      · rw [← starTwo_def, ← starTwoPair_def, show γ = (⟨γ, hpop⟩ : Populated).1 from rfl,
          starTwoPair_populated]
        by_cases hf : f = 0
        · subst hf; rw [forestBasis_zero, tensorPair_lotCoprod_emptyForest]
        · exact tensorPair_lotCoprod_nonprimitive hf ⟨γ, hpop⟩ β
      · rw [MvPolynomial.constantCoeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hγ0),
          zero_mul, add_zero, ← starTwo_def,
          pair_starTwo_monomial_eq_zero_of_not_isPopulated f hpop β, lotCoprod_def, map_add,
          map_add, tensorPair_lotCoprod_sum_eq_zero (Or.inr hpop), add_zero, tensorPair_tmul,
          pair_monomial, ite_eq_right_iff.mpr (by intro h; exact absurd (h ▸ β.2) hpop), mul_zero,
          tensorPair_tmul, pair_one_right, MvPolynomial.constantCoeff_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hγ0), mul_zero, zero_add]

end LotCoproduct

/-! ### 3. Span Membership and Duality Uniqueness -/

section Uniqueness

/-- Generating set spanning the range of `lotCoprod`. -/
def lotSpanSet (𝕜 : Type*) [CommSemiring 𝕜] :
    Set (MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜) :=
  { t | (∃ βbar : Populated, t = 1 ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜)) ∨
        (∃ f : Populated →₀ ℕ, f ≠ 0 ∧ t = forestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial ℕ 𝕜)) ∨
        (∃ (f : Populated →₀ ℕ) (βbar : Populated),
          f ≠ 0 ∧ t = forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜)) }

/-- Definitional expansion of `lotSpanSet`. -/
theorem lotSpanSet_def (𝕜 : Type*) [CommSemiring 𝕜] : lotSpanSet 𝕜 =
    { t | (∃ βbar : Populated, t = 1 ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜)) ∨
          (∃ f : Populated →₀ ℕ, f ≠ 0 ∧ t = forestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial ℕ 𝕜)) ∨
          (∃ (f : Populated →₀ ℕ) (βbar : Populated),
            f ≠ 0 ∧ t = forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜)) } := rfl

/-- `lotCoprod \beta` lies in the `𝕜`-span of `lotSpanSet 𝕜`. -/
theorem lotCoprod_mem_span {𝕜 : Type*} [Field 𝕜] (β : Populated) :
    lotCoprod (𝕜 := 𝕜) β ∈ Submodule.span 𝕜 (lotSpanSet 𝕜) := by
  rw [lotCoprod_def]; exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.subset_span (Or.inl ⟨β, rfl⟩)) (Submodule.subset_span (Or.inr (Or.inl
      ⟨Finsupp.single β 1, by simp, rfl⟩)))) (Submodule.sum_mem _ fun f hf ↦ Submodule.sum_mem _
    fun βbar _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr
      ⟨f, βbar, ((mem_admissibleForests_iff β.1 f).mp hf).1, rfl⟩))))

private lemma exists_finset_forestBasis_tmul {𝕜 : Type*} [Field 𝕜]
    (x : MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜) :
    ∃ (s : Finset (Populated →₀ ℕ)) (q : (Populated →₀ ℕ) → MvPolynomial ℕ 𝕜),
      x = ∑ f ∈ s, forestBasis f ⊗ₜ[𝕜] q f := by
  classical induction x using TensorProduct.inductionOn with
  | tmul P r =>
    refine ⟨P.support, fun f ↦ P.coeff f • r, ?_⟩
    conv_lhs => rw [P.as_sum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [← TensorProduct.smul_tmul, forestBasis_def,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  | add x₁ x₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, q₁, rfl⟩; rcases ih₂ with ⟨s₂, q₂, rfl⟩
    refine ⟨s₁ ∪ s₂, fun f ↦ (if f ∈ s₁ then q₁ f else 0) + (if f ∈ s₂ then q₂ f else 0), ?_⟩
    have hs (a : Finset _) (hab : a ⊆ s₁ ∪ s₂) (r : _ → MvPolynomial ℕ 𝕜) :
        ∑ f ∈ s₁ ∪ s₂, (forestBasis f : MvPolynomial Populated 𝕜) ⊗ₜ[𝕜]
          (if f ∈ a then r f else 0) = ∑ f ∈ a, forestBasis f ⊗ₜ[𝕜] r f :=
      (Finset.sum_subset hab fun _ _ h ↦ by simp [h]).symm.trans
        (Finset.sum_congr rfl fun _ h ↦ by simp [h])
    simp_rw [TensorProduct.tmul_add, Finset.sum_add_distrib,
      hs s₁ Finset.subset_union_left q₁, hs s₂ Finset.subset_union_right q₂]

/-- Global nondegeneracy of `tensorPair` over any characteristic-zero field `𝕜`. -/
theorem tensorPair_eq_zero_of_forall {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {x : MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜}
    (hx : ∀ (f : Populated →₀ ℕ) (γ : ℕ →₀ ℕ),
      tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial γ (1 : 𝕜)) x = 0) : x = 0 := by
  obtain ⟨s, q, rfl⟩ := exists_finset_forestBasis_tmul x
  refine Finset.sum_eq_zero fun f₀ hf₀ ↦ ?_
  have hq0 : q f₀ = 0 := by
    ext γ₀; have hpair := hx f₀ γ₀
    rw [map_sum, Finset.sum_eq_single f₀ (fun f _ hne ↦ by simp [tensorPair_tmul,
        forestPair_forestBasis, hne.symm]) (fun h ↦ absurd hf₀ h), tensorPair_tmul,
      forestPair_forestBasis, pair_monomial_left, mul_one,
      ite_eq_left_iff.mpr (absurd rfl)] at hpair
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hpair).resolve_left
      (Nat.cast_ne_zero.mpr (forestSym_ne_zero f₀)))).resolve_left
      (Nat.cast_ne_zero.mpr (symFactor_ne_zero γ₀))
  rw [hq0, TensorProduct.tmul_zero]

private lemma tensorPair_basis_mem_lotSpanSet_eq_zero {𝕜 : Type*} [Field 𝕜]
    {f : Populated →₀ ℕ} {γ : ℕ →₀ ℕ}
    (hnot : ¬ ((f = 0 ∧ IsPopulated γ) ∨ (f ≠ 0 ∧ (γ = 0 ∨ IsPopulated γ))))
    {t : MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜} (ht : t ∈ lotSpanSet 𝕜) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial γ (1 : 𝕜)) t = 0 := by
  rcases ht with ⟨βbar, rfl⟩ | ⟨g, hg0, rfl⟩ | ⟨g, βbar, hg0, rfl⟩
  · rw [tensorPair_tmul, ← forestBasis_zero (R := 𝕜), forestPair_forestBasis, pair_monomial]
    split_ifs with h1 h2 <;> [exact absurd (Or.inl ⟨h1, h2 ▸ βbar.2⟩) hnot; simp; simp; simp]
  · rw [tensorPair_tmul, forestPair_forestBasis, pair_one_right,
      MvPolynomial.constantCoeff_monomial]
    split_ifs with h1 h2 <;> [exact absurd (Or.inr ⟨h1 ▸ hg0, Or.inl h2⟩) hnot; simp; simp; simp]
  · rw [tensorPair_tmul, forestPair_forestBasis, pair_monomial]; split_ifs with h1 h2 <;>
      [exact absurd (Or.inr ⟨h1 ▸ hg0, Or.inr (h2 ▸ βbar.2)⟩) hnot; simp; simp; simp]

/-- Uniqueness of `lotCoprod \beta` on `Submodule.span 𝕜 (lotSpanSet 𝕜)`. -/
theorem lotCoprod_eq_of_tensorPair_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {β : Populated}
    {x : MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜}
    (hx_span : x ∈ Submodule.span 𝕜 (lotSpanSet 𝕜))
    (h_empty : ∀ βbar : Populated,
      tensorPair ((1 : MvPolynomial Populated 𝕜) ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜)) x =
        pair (starTwo 0 (MvPolynomial.monomial βbar.1 (1 : 𝕜)))
          (MvPolynomial.monomial β.1 (1 : 𝕜)))
    (h_unit : ∀ f : Populated →₀ ℕ, f ≠ 0 →
      tensorPair (forestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial ℕ 𝕜)) x =
        forestPair (forestBasis f : MvPolynomial Populated 𝕜) (forestBasis (Finsupp.single β 1)))
    (h_nonprim : ∀ (f : Populated →₀ ℕ) (βbar : Populated), f ≠ 0 →
      tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial βbar.1 (1 : 𝕜)) x =
        pair (starTwo f (MvPolynomial.monomial βbar.1 (1 : 𝕜)))
          (MvPolynomial.monomial β.1 (1 : 𝕜))) : x = lotCoprod β := by
  rw [← sub_eq_zero]; refine tensorPair_eq_zero_of_forall fun f γ ↦ ?_; rw [map_sub, sub_eq_zero]
  by_cases hcase : (f = 0 ∧ IsPopulated γ) ∨ (f ≠ 0 ∧ (γ = 0 ∨ IsPopulated γ))
  · rcases hcase with ⟨rfl, hγ⟩ | ⟨hf0, rfl | hγ⟩
    · rw [forestBasis_zero]
      exact (h_empty ⟨γ, hγ⟩).trans (tensorPair_lotCoprod_emptyForest ⟨γ, hγ⟩ β).symm
    · rw [MvPolynomial.monomial_zero', map_one]
      exact (h_unit f hf0).trans (tensorPair_lotCoprod_unitRight f β).symm
    · exact (h_nonprim f ⟨γ, hγ⟩ hf0).trans
        (tensorPair_lotCoprod_nonprimitive hf0 ⟨γ, hγ⟩ β).symm
  · have hzero : tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial γ (1 : 𝕜))
        (x - lotCoprod β) = 0 := Submodule.span_induction (p := fun t _ ↦
          tensorPair (forestBasis f ⊗ₜ[𝕜] MvPolynomial.monomial γ (1 : 𝕜)) t = 0)
        (fun _ ht ↦ tensorPair_basis_mem_lotSpanSet_eq_zero hcase ht) (map_zero _)
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
        (Submodule.sub_mem _ hx_span (lotCoprod_mem_span β))
    rwa [map_sub, sub_eq_zero] at hzero

/-- Global uniqueness of `lotCoprod \beta` from `starTwoPair` duality. -/
theorem lotCoprod_eq_of_forall_tensorPair_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {β : Populated}
    {x : MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜}
    (hx : ∀ (f : Populated →₀ ℕ) (q : MvPolynomial ℕ 𝕜),
      tensorPair (forestBasis f ⊗ₜ[𝕜] q) x = starTwoPair f q β) : x = lotCoprod β := by
  rw [← sub_eq_zero]; exact tensorPair_eq_zero_of_forall fun f γ ↦ by
    rw [map_sub, hx, tensorPair_lotCoprod_starTwoPair, sub_self]

end Uniqueness

/-! ### 4. Alternative Adjoint Formula -/

section AlternativeFormula

/-- Alternative explicit Linares–Otto–Tempelmayr coproduct `\Delta z^\beta`
(`\label{alternative_LOT}`, `\eqref{explicit_coproduct_BCK_2}`). -/
noncomputable def lotCoprodAlt {𝕜 : Type*} [Field 𝕜] (β : Populated) :
    MvPolynomial Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜 :=
  1 ⊗ₜ[𝕜] MvPolynomial.monomial β.1 (1 : 𝕜) + forestBasis (Finsupp.single β 1) ⊗ₜ[𝕜] 1 +
    ∑ f ∈ admissibleForests β.1, (1 / (forestExtSym f : 𝕜)) • (forestBasis f ⊗ₜ[𝕜]
      (odeDerivAdj 𝕜)^[forestLength f] (MvPolynomial.monomial (β.1 - forestSum f) (1 : 𝕜)))

/-- Definitional expansion of `lotCoprodAlt`. -/
theorem lotCoprodAlt_def {𝕜 : Type*} [Field 𝕜] (β : Populated) : lotCoprodAlt (𝕜 := 𝕜) β =
    1 ⊗ₜ[𝕜] MvPolynomial.monomial β.1 (1 : 𝕜) + forestBasis (Finsupp.single β 1) ⊗ₜ[𝕜] 1 +
      ∑ f ∈ admissibleForests β.1, (1 / (forestExtSym f : 𝕜)) • (forestBasis f ⊗ₜ[𝕜]
        (odeDerivAdj 𝕜)^[forestLength f]
          (MvPolynomial.monomial (β.1 - forestSum f) (1 : 𝕜))) := rfl

/-- Equivalence of the two explicit formulas for `\Delta z^\beta`. -/
theorem lotCoprod_eq_lotCoprodAlt {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (β : Populated) :
    lotCoprod (𝕜 := 𝕜) β = lotCoprodAlt β := by
  rw [lotCoprod_def, lotCoprodAlt_def]
  refine congrArg ((1 ⊗ₜ[𝕜] MvPolynomial.monomial β.1 (1 : 𝕜) +
      forestBasis (Finsupp.single β 1) ⊗ₜ[𝕜] 1) + ·) (Finset.sum_congr rfl fun f hf ↦ ?_)
  have hle : forestSum f ≤ β.1 := ((mem_admissibleForests_iff β.1 f).mp hf).2
  set βhat : ℕ →₀ ℕ := β.1 - forestSum f
  set q := (odeDerivAdj 𝕜)^[forestLength f] (MvPolynomial.monomial βhat (1 : 𝕜))
  have hq_pop : q = ∑ βbar ∈ populatedLeNorm (odeNorm βhat),
      (pair q (MvPolynomial.monomial βbar.1 (1 : 𝕜)) / (symFactor βbar.1 : 𝕜)) •
        MvPolynomial.monomial βbar.1 (1 : 𝕜) := by
    classical conv_lhs => rw [eq_sum_pair_div_monomial q]
    rw [← Finset.sum_image (f := fun γ ↦ (pair q (MvPolynomial.monomial γ (1 : 𝕜)) /
        (symFactor γ : 𝕜)) • MvPolynomial.monomial γ (1 : 𝕜))
      (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_subset (fun γ hγ ↦ Finset.mem_image.mpr ⟨⟨γ, (isPopulated_iff γ).mpr (by
        rw [fertility_of_mem_support_iterate_odeDerivAdj (forestLength f) hγ,
          fertility_sub_forestSum hle]; ring)⟩, (mem_populatedLeNorm_iff _ _).mpr
        (odeNorm_of_mem_support_iterate_odeDerivAdj (forestLength f) hγ).le, rfl⟩)
      fun γ _ hγ ↦ by simp [pair_monomial_right, MvPolynomial.notMem_support_iff.mp hγ]
  conv_rhs => rw [hq_pop]
  simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun βbar _ ↦ congrArg (· • _) ?_
  have hsym_add : symFactor β.1 = symFactor (forestSum f) * symFactor βhat := by
    conv_lhs => rw [← add_tsub_cancel_of_le hle, symFactor_add]
  have ⟨h1, h2, h3, h4⟩ : (forestExtSym f : 𝕜) ≠ 0 ∧ (symFactor (forestSum f) : 𝕜) ≠ 0 ∧
      (symFactor βbar.1 : 𝕜) ≠ 0 ∧ (symFactor (β.1 - forestSum f) : 𝕜) ≠ 0 :=
    ⟨Nat.cast_ne_zero.mpr (forestExtSym_ne_zero f),
      Nat.cast_ne_zero.mpr (symFactor_ne_zero _),
      Nat.cast_ne_zero.mpr (symFactor_ne_zero _), Nat.cast_ne_zero.mpr (symFactor_ne_zero _)⟩
  rw [lotCoeff_def, pair_iterate_odeDeriv, pair_comm, hsym_add,
    forestSym_eq_forestExtSym_mul_symFactor_forestSum, Nat.cast_mul, Nat.cast_mul]
  dsimp only [q, βhat]; field_simp

/-- `lotCoprodAlt \beta` lies in the `𝕜`-span of `lotSpanSet 𝕜`. -/
theorem lotCoprodAlt_mem_span {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (β : Populated) :
    lotCoprodAlt (𝕜 := 𝕜) β ∈ Submodule.span 𝕜 (lotSpanSet 𝕜) :=
  lotCoprod_eq_lotCoprodAlt (𝕜 := 𝕜) β ▸ lotCoprod_mem_span β

/-- Unified duality identity for `lotCoprodAlt` over any characteristic-zero field `𝕜`. -/
theorem tensorPair_lotCoprodAlt_starTwoPair {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (f : Populated →₀ ℕ) (q : MvPolynomial ℕ 𝕜) (β : Populated) :
    tensorPair (forestBasis f ⊗ₜ[𝕜] q) (lotCoprodAlt β) = starTwoPair f q β :=
  lotCoprod_eq_lotCoprodAlt (𝕜 := 𝕜) β ▸ tensorPair_lotCoprod_starTwoPair f q β

end AlternativeFormula

/-! ### 5. Example 1 -/

section ExampleOne

/-- Population witness for `z_0 z_1`. -/
theorem isPopulated_z0z1 : IsPopulated (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  simp [isPopulated_iff]

/-- Population witness for `z_0 z_1^2`. -/
theorem isPopulated_z0z1sq : IsPopulated (Finsupp.single 0 1 + 2 • Finsupp.single 1 1) := by
  simp [isPopulated_iff, Finsupp.smul_single]

private noncomputable def exLt3 (c0 c1 c2 : ℕ) : ℕ →₀ ℕ :=
  c0 • Finsupp.single 0 1 + c1 • Finsupp.single 1 1 + c2 • Finsupp.single 2 1

private lemma exLt3_apply (c0 c1 c2 : ℕ) : exLt3 c0 c1 c2 0 = c0 ∧ exLt3 c0 c1 c2 1 = c1 ∧
    exLt3 c0 c1 c2 2 = c2 ∧ ∀ k, 3 ≤ k → exLt3 c0 c1 c2 k = 0 :=
  ⟨by simp [exLt3, Finsupp.smul_single], by simp [exLt3, Finsupp.smul_single],
    by simp [exLt3, Finsupp.smul_single],
    fun k hk ↦ by rcases k with _ | _ | _ | k <;> [omega; omega; omega; simp [exLt3]]⟩

private lemma eq_exLt3_of_le3 {α : ℕ →₀ ℕ} (h3 : ∀ k, 3 ≤ k → α k = 0) :
    α = exLt3 (α 0) (α 1) (α 2) := by
  have ha := exLt3_apply (α 0) (α 1) (α 2)
  ext k; rcases k with _ | _ | _ | k <;> [exact ha.1.symm; exact ha.2.1.symm;
    exact ha.2.2.1.symm; exact (h3 (k + 3) (by omega)).trans (ha.2.2.2 (k + 3) (by omega)).symm]

private lemma fertility_exLt3 (c0 c1 c2 : ℕ) :
    fertility (exLt3 c0 c1 c2) = (c0 : ℤ) - (c2 : ℤ) := by
  simp only [exLt3, fertility_add, fertility_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  push_cast; ring

private noncomputable def exZ0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
private noncomputable def exZ0Z1 : Populated :=
  ⟨Finsupp.single 0 1 + Finsupp.single 1 1, isPopulated_z0z1⟩
private noncomputable def exZ0SqZ2 : Populated :=
  ⟨2 • Finsupp.single 0 1 + Finsupp.single 2 1, isPopulated_exEC⟩
private noncomputable def exZ0Z1Sq : Populated :=
  ⟨Finsupp.single 0 1 + 2 • Finsupp.single 1 1, isPopulated_z0z1sq⟩
private noncomputable def exBeta : Populated :=
  ⟨2 • Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1, isPopulated_exOne⟩

private lemma ex_lt3 : exZ0.1 = exLt3 1 0 0 ∧ exZ0Z1.1 = exLt3 1 1 0 ∧
    exZ0SqZ2.1 = exLt3 2 0 1 ∧ exZ0Z1Sq.1 = exLt3 1 2 0 ∧ exBeta.1 = exLt3 2 1 1 :=
  ⟨by simp [exZ0, exLt3], by simp [exZ0Z1, exLt3], by simp [exZ0SqZ2, exLt3],
    by simp [exZ0Z1Sq, exLt3], by simp [exBeta, exLt3]⟩

private lemma ex_norm :
    odeNorm exZ0.1 = 1 ∧ odeNorm exZ0Z1.1 = 2 ∧ odeNorm exZ0SqZ2.1 = 3 ∧ odeNorm exBeta.1 = 4 :=
  ⟨by simp [exZ0], by simp [exZ0Z1], by simp [exZ0SqZ2, Finsupp.smul_single],
    by simp [exBeta, Finsupp.smul_single]⟩

private lemma ex_subs : exBeta.1 - exZ0.1 = exLt3 1 1 1 ∧ exBeta.1 - exZ0Z1.1 = exLt3 1 0 1 ∧
    exBeta.1 - exZ0SqZ2.1 = exLt3 0 1 0 ∧
    exBeta.1 - forestSum (2 • Finsupp.single exZ0 1) = exLt3 0 1 1 ∧
    exBeta.1 - forestSum (Finsupp.single exZ0 1 + Finsupp.single exZ0Z1 1) = exLt3 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> rcases k with _ | _ | _ | k <;>
    simp [exBeta, exZ0, exZ0Z1, exZ0SqZ2, exLt3, Finsupp.smul_single]

private lemma admissibleForests_exOne :
    admissibleForests exBeta.1 =
      {Finsupp.single exZ0 1, Finsupp.single exZ0Z1 1, Finsupp.single exZ0SqZ2 1,
        2 • Finsupp.single exZ0 1, Finsupp.single exZ0 1 + Finsupp.single exZ0Z1 1,
        Finsupp.single exBeta 1} := by
  have ⟨hz0, hz1, hz2, _, hβ⟩ := ex_lt3; have ho := ex_norm
  have hpop_ne : ∀ {a b : Populated}, odeNorm a.1 ≠ odeNorm b.1 → a ≠ b := fun h e ↦ h (by rw [e])
  ext f; rw [mem_admissibleForests_iff]; constructor
  · rintro ⟨hf0, hle⟩
    have hγ_mem : ∀ γ ∈ f.support, γ ∈ ({exZ0, exZ0Z1, exZ0SqZ2, exBeta} : Finset Populated) := by
      intro γ hγ
      have hγ_le : γ.1 ≤ exBeta.1 := by
        rw [forestSum_def, Finsupp.sum] at hle
        exact ((Finset.single_le_sum (f := fun δ ↦ f δ • δ.1) (fun _ _ _ ↦ Nat.zero_le _)
          hγ).trans hle).trans' fun k ↦ by
            simpa [Finsupp.smul_apply] using Nat.le_mul_of_pos_left (γ.1 k)
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hγ))
      have hlt := eq_exLt3_of_le3 fun k hk ↦
        Nat.eq_zero_of_le_zero (((exLt3_apply 2 1 1).2.2.2 k hk) ▸ hβ ▸ hγ_le k)
      have hfert := (isPopulated_iff γ.1).mp γ.2; rw [hlt, fertility_exLt3] at hfert
      have h12 : (γ.1 1 = 0 ∨ γ.1 1 = 1) ∧ (γ.1 2 = 0 ∨ γ.1 2 = 1) := by
        have h1 := hγ_le 1; have h2 := hγ_le 2
        rw [hβ] at h1 h2; simp only [exLt3_apply] at h1 h2; omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h12 with ⟨h1 | h1, h2 | h2⟩
      · left; exact Subtype.ext (by rw [hlt, hz0, show γ.1 0 = 1 by omega, h1, h2])
      · right; right; left; exact Subtype.ext (by rw [hlt, hz2, show γ.1 0 = 2 by omega, h1, h2])
      · right; left; exact Subtype.ext (by rw [hlt, hz1, show γ.1 0 = 1 by omega, h1, h2])
      · right; right; right; exact Subtype.ext (by rw [hlt, hβ, show γ.1 0 = 2 by omega, h1, h2])
    set a := f exZ0; set b := f exZ0Z1; set c := f exZ0SqZ2; set d := f exBeta
    have hf_eq : f = Finsupp.single exZ0 a + Finsupp.single exZ0Z1 b +
        Finsupp.single exZ0SqZ2 c + Finsupp.single exBeta d := by
      conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum]
      rw [Finset.sum_subset hγ_mem (fun γ _ hγ ↦ by simp [Finsupp.notMem_support_iff.mp hγ]),
        Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
        ← add_assoc, ← add_assoc] <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          repeat' (first | constructor | exact hpop_ne (by omega))
    have hsum_le (k : ℕ) : a * exZ0.1 k + b * exZ0Z1.1 k + c * exZ0SqZ2.1 k + d * exBeta.1 k ≤
        exBeta.1 k := by
      have hk := hle k; conv_lhs at hk => rw [hf_eq, forestSum_add, forestSum_add, forestSum_add,
        forestSum_single, forestSum_single, forestSum_single, forestSum_single]
      simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using hk
    have h0' := hsum_le 0; have h1' := hsum_le 1; have h2' := hsum_le 2
    rw [hz0, hz1, hz2, hβ] at h0' h1' h2'; simp only [exLt3_apply] at h0' h1' h2'
    have hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) :=
      fun ⟨h0, h1, h2, h3⟩ ↦ hf0 (by simp [hf_eq, h0, h1, h2, h3])
    rcases (by omega : (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
        (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1)) with
      h | h | h | h | h | h <;>
      · obtain ⟨h0, h1, h2, h3⟩ := h; rw [hf_eq, h0, h1, h2, h3]; simp [Finsupp.smul_single]
  · intro hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact
      ⟨fun h ↦ by have := congrArg forestLength h; simp [Finsupp.smul_single] at this, fun k ↦ by
        rcases k with _ | _ | _ | k <;>
          simp [exZ0, exZ0Z1, exZ0SqZ2, exBeta, Finsupp.smul_single]⟩

private lemma odeDerivAdj_exLt3 {𝕜 : Type*} [Field 𝕜] (c0 c1 c2 : ℕ) :
    odeDerivAdj 𝕜 (MvPolynomial.monomial (exLt3 c0 c1 c2) (1 : 𝕜)) = (if 0 < c1 then
        ((c0 + 1 : ℕ) : 𝕜) • MvPolynomial.monomial (exLt3 (c0 + 1) (c1 - 1) c2) 1 else 0) +
      (if 0 < c2 then ((2 * (c1 + 1) : ℕ) : 𝕜) •
        MvPolynomial.monomial (exLt3 c0 (c1 + 1) (c2 - 1)) 1 else 0) := by
  have ha := exLt3_apply c0 c1 c2
  have hsub : (exLt3 c0 c1 c2).support.filter (0 < ·) ⊆ {1, 2} := fun k hk ↦ by
    have : k < 3 := Nat.lt_of_not_le fun h ↦
      Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hk).1 (ha.2.2.2 k h)
    have := (Finset.mem_filter.mp hk).2; simp; omega
  rw [odeDerivAdj_monomial, Finset.sum_subset hsub, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    MvPolynomial.elementaryShiftAdjoint_monomial, MvPolynomial.elementaryShiftAdjoint_monomial,
    Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl, ha.2.1, ha.2.2.1]
  · congr 1
    · split_ifs <;> [skip; rfl]
      rw [show exLt3 c0 c1 c2 - Finsupp.single 1 1 + Finsupp.single 0 1 =
          exLt3 (c0 + 1) (c1 - 1) c2 by ext k; rcases k with _ | _ | _ | k <;>
            simp [exLt3, Finsupp.smul_single], (exLt3_apply (c0 + 1) (c1 - 1) c2).1]
      simp [MvPolynomial.smul_monomial]
    · split_ifs <;> [skip; rfl]
      rw [show exLt3 c0 c1 c2 - Finsupp.single 2 1 + Finsupp.single 1 1 =
          exLt3 c0 (c1 + 1) (c2 - 1) by ext k; rcases k with _ | _ | _ | k <;>
            simp [exLt3, Finsupp.smul_single], (exLt3_apply c0 (c1 + 1) (c2 - 1)).2.1,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one, Nat.cast_ofNat]
      congr 1; push_cast; ring
  · intro k hk hnot
    have hk0 : ¬ 0 < exLt3 c0 c1 c2 k := fun hp ↦ hnot (Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hp.ne', by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;>
          simp⟩)
    rw [MvPolynomial.elementaryShiftAdjoint_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]

/-- Explicit evaluation of `lotCoprodAlt` in Example 1 (`\label{example_1}`, `z_0^2 z_1 z_2`). -/
theorem lotCoprodAlt_exOne {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let β : Populated :=
      ⟨2 • Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1, isPopulated_exOne⟩
    let z0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
    let z0z1 : Populated := ⟨Finsupp.single 0 1 + Finsupp.single 1 1, isPopulated_z0z1⟩
    let z0sqz2 : Populated := ⟨2 • Finsupp.single 0 1 + Finsupp.single 2 1, isPopulated_exEC⟩
    let z0z1sq : Populated := ⟨Finsupp.single 0 1 + 2 • Finsupp.single 1 1, isPopulated_z0z1sq⟩
    lotCoprodAlt (𝕜 := 𝕜) β =
      1 ⊗ₜ[𝕜] MvPolynomial.monomial β.1 1 + forestBasis (Finsupp.single β 1) ⊗ₜ[𝕜] 1 +
        (2 : 𝕜) • (forestBasis (Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0sqz2.1 1) +
        (4 : 𝕜) • (forestBasis (Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0z1sq.1 1) +
        (2 : 𝕜) • (forestBasis (Finsupp.single z0z1 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0z1.1 1) +
        forestBasis (Finsupp.single z0sqz2 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1 +
        (3 : 𝕜) • (forestBasis (2 • Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0z1.1 1) +
        (2 : 𝕜) • (forestBasis (Finsupp.single z0 1 + Finsupp.single z0z1 1) ⊗ₜ[𝕜]
          MvPolynomial.monomial z0.1 1) := by
  intro β z0 z0z1 z0sqz2 z0z1sq
  rw [show β = exBeta from rfl, show z0 = exZ0 from rfl, show z0z1 = exZ0Z1 from rfl,
    show z0sqz2 = exZ0SqZ2 from rfl, show z0z1sq = exZ0Z1Sq from rfl]
  have ho := ex_norm; have ⟨hz0, hz1, hz2, hz1sq, _⟩ := ex_lt3
  have ⟨hs0, hs1, hs2, hs3, hs4⟩ := ex_subs
  have hne01 : exZ0 ≠ exZ0Z1 := fun h ↦ by rw [h] at ho; omega
  have hinv : ∀ g₁ g₂ : Populated →₀ ℕ,
      (forestLength g₁, forestNorm g₁) ≠ (forestLength g₂, forestNorm g₂) → g₁ ≠ g₂ :=
    fun _ _ h e ↦ h (by rw [e])
  have hlen1 : ∀ γ : Populated, forestLength (Finsupp.single γ 1) = 1 := fun _ ↦ by simp
  have hsub1 : ∀ γ : Populated, forestSum (Finsupp.single γ 1) = γ.1 := fun _ ↦ by simp
  rw [lotCoprodAlt_def, admissibleForests_exOne, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [show forestExtSym (2 • Finsupp.single exZ0 1) = 2 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, forestExtSym_single]; decide,
      show forestLength (2 • Finsupp.single exZ0 1) = 2 by simp [Finsupp.smul_single],
      show forestExtSym (Finsupp.single exZ0 1 + Finsupp.single exZ0Z1 1) = 1 by
        rw [add_comm, forestExtSym_add_single, forestExtSym_single_one,
          Finsupp.single_eq_of_ne hne01]; norm_num,
      show forestLength (Finsupp.single exZ0 1 + Finsupp.single exZ0Z1 1) = 2 by simp]
    simp only [hlen1, forestExtSym_single_one, hsub1, hs0, hs1, hs2, hs3, hs4, tsub_self,
      Function.iterate_succ_apply, Function.iterate_zero, id_eq, MvPolynomial.monomial_zero',
      odeDerivAdj_C, odeDerivAdj_exLt3, Nat.lt_one_iff, Nat.zero_lt_succ, lt_self_iff_false,
      ↓reduceIte, zero_add, Nat.reduceAdd, add_zero, Nat.cast_one, Nat.cast_ofNat, div_one,
      one_smul, map_add, map_smul, ← hz0, ← hz1, ← hz2, ← hz1sq, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_zero, smul_zero, ← add_smul, smul_smul,
      add_assoc]
    norm_num
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' (first | constructor | exact hinv _ _ (by simp [Finsupp.smul_single, ho]))

/-- Explicit evaluation of `lotCoprod` in Example 1 (`\label{example_1}`, `z_0^2 z_1 z_2`). -/
theorem lotCoprod_exOne {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let β : Populated :=
      ⟨2 • Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1, isPopulated_exOne⟩
    let z0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
    let z0z1 : Populated := ⟨Finsupp.single 0 1 + Finsupp.single 1 1, isPopulated_z0z1⟩
    let z0sqz2 : Populated := ⟨2 • Finsupp.single 0 1 + Finsupp.single 2 1, isPopulated_exEC⟩
    let z0z1sq : Populated := ⟨Finsupp.single 0 1 + 2 • Finsupp.single 1 1, isPopulated_z0z1sq⟩
    lotCoprod (𝕜 := 𝕜) β =
      1 ⊗ₜ[𝕜] MvPolynomial.monomial β.1 1 + forestBasis (Finsupp.single β 1) ⊗ₜ[𝕜] 1 +
        (2 : 𝕜) • (forestBasis (Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0sqz2.1 1) +
        (4 : 𝕜) • (forestBasis (Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0z1sq.1 1) +
        (2 : 𝕜) • (forestBasis (Finsupp.single z0z1 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0z1.1 1) +
        forestBasis (Finsupp.single z0sqz2 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1 +
        (3 : 𝕜) • (forestBasis (2 • Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0z1.1 1) +
        (2 : 𝕜) • (forestBasis (Finsupp.single z0 1 + Finsupp.single z0z1 1) ⊗ₜ[𝕜]
          MvPolynomial.monomial z0.1 1) := by
  intro β z0 z0z1 z0sqz2 z0z1sq; rw [lotCoprod_eq_lotCoprodAlt]; exact lotCoprodAlt_exOne

end ExampleOne

end Papers.arxiv_2405_11314.Ode
