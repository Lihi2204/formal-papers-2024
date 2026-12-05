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

public import Papers.arxiv_2405_11314.SpdeLotCoproduct

/-!
# Explicit Evaluation of Example `SPDE_1` (`z_{b_0}^2 z_{[1,0]} z_{b_1 [0,1]^2}`)

Formalization of Example `\label{SPDE_1}` (Section 5.2,
`Explicit_formulae_coproduct_Main.tex`, lines 3536–3625) under
standard Lean axioms:

1. **Classification of the five partitions (Table 1) and spatial exponents `k` (Table 3)**:
   `spdeAdmissibleForests_exSpde1_partitions` proves that every admissible forest whose target
   box is nonempty has underlying undecorated forest either `F = 0` (the `r = 0, k ≠ 0` pure
   spatial-derivative sector) or one of Partitions 1–5, and `spdeCoordB_exSpde1_remainders`
   computes the exact sharp bounds `[1, 1]`, `[1, 1]`, `[0, 0]`, `[0, 1]`, `[0, 1]` on spatial
   derivatives `k`.
2. **Partition 4 unorderedness**:
   `exSpde1_partition4_comm` confirms that permuting `\mathbf{n}_1, \mathbf{n}_2` yields the same
   forest in `SpdeForestVar Unit 1 →₀ ℕ`.
3. **Positive coproduct terms and corrected `z_{b^\ell}` series expansion**:
   `spdeLotBox_exSpde1_coeff_and_pairing` and `spdeLotBoxAlt_summand_exSpde1_two_zero_and_one_one`
   evaluate the `k = [0, 1]` terms of `spdeLotBox` and `spdeLotBoxAlt`.
4. **Pure spatial-derivative (`r = 0, k ≠ 0`) witnesses**:
   `spdeLotBox_purePartial_witness` and `spdeLotBox_exSpde1_purePartial_witness` verify nonzero
   pure-`\partial^k` terms in `spdeLotBox` and `spdeLotBoxAlt`.
-/

public section

namespace Papers.arxiv_2405_11314.Spde

open MvPolynomial
open scoped TensorProduct

/-! ### 1. Target Multi-Index and Partitions of Example `SPDE_1` -/

section SpdeOneExample

private lemma canonLength_eq_degree {d : ℕ} (c : CanonWord d) : canonLength c = c.2.degree := rfl

private lemma spdeCoordB_def {L : Type*} {d : ℕ} (i : Fin (d + 1)) (γ : (L × CanonWord d) →₀ ℕ) :
    spdeCoordB i γ = γ.sum fun x r ↦ r * x.2.1 i := rfl

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) : (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, Finset.sum_insert hi, ih]

private def ex1W1 : CanonWord 1 := (![1, 0], 0)
private noncomputable def ex1W2 : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
private noncomputable def ex1W3 : CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
private noncomputable def ex1WMm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)

private noncomputable def ex1BetaVec : (Unit × CanonWord 1) →₀ ℕ :=
  2 • Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 + Finsupp.single ((), ex1W3) 1

private lemma ex1BetaVec_isPop : IsSpdePopulated ex1BetaVec := by
  have hn : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
  have hm : (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 := by ext i; fin_cases i <;> rfl
  simpa only [ex1BetaVec, ex1W1, ex1W2, ex1W3, hn, hm] using isSpdePopulated_exSpde1 ()

private noncomputable def ex1Beta : SpdePopulated Unit 1 := ⟨ex1BetaVec, ex1BetaVec_isPop⟩

private lemma ex1_canonLengths :
    canonLength ex1W1 = 0 ∧ canonLength ex1W2 = 1 ∧ canonLength ex1W3 = 2 ∧
      canonLength ex1WMm = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ex1W1, canonLength_eq_degree]
  · simp [ex1W2, canonLength_eq_degree]
  · simp [ex1W3, canonLength_eq_degree, Finsupp.smul_single]
  · simp [ex1WMm, canonLength_eq_degree, Finsupp.smul_single]

private lemma ex1W_ne : ex1W1 ≠ ex1W2 ∧ ex1W1 ≠ ex1W3 ∧ ex1W2 ≠ ex1W3 := by
  have ⟨hl1, hl2, hl3, _⟩ := ex1_canonLengths
  refine ⟨fun h ↦ by simp [h] at hl1 hl2; omega,
    fun h ↦ by simp [h] at hl1 hl3; omega,
    fun h ↦ by simp [h] at hl2 hl3; omega⟩

private lemma ex1Pop12_isPop :
    IsSpdePopulated (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1) := by
  have ⟨hl1, hl2, _, _⟩ := ex1_canonLengths
  simp [isSpdePopulated_iff, hl1, hl2]

private lemma ex1Pop113_isPop :
    IsSpdePopulated (2 • Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W3) 1) := by
  have ⟨hl1, _, hl3, _⟩ := ex1_canonLengths
  simp [isSpdePopulated_iff, Finsupp.smul_single, hl1, hl3]

private noncomputable def ex1Pop1 : SpdePopulated Unit 1 :=
  ⟨Finsupp.single ((), ex1W1) 1, isSpdePopulated_single_b () ![1, 0]⟩

private noncomputable def ex1Pop12 : SpdePopulated Unit 1 :=
  ⟨Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1, ex1Pop12_isPop⟩

private noncomputable def ex1Pop113 : SpdePopulated Unit 1 :=
  ⟨2 • Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W3) 1, ex1Pop113_isPop⟩

private lemma ex1_baseForest_of_le {γ : SpdePopulated Unit 1} (hle : γ.1 ≤ ex1Beta.1) :
    γ = ex1Pop1 ∨ γ = ex1Pop12 ∨ γ = ex1Pop113 ∨ γ = ex1Beta := by
  obtain ⟨h12, h13, h23⟩ := ex1W_ne
  have hx12 : ((), ex1W1) ≠ ((), ex1W2) := (Prod.mk_right_injective ()).ne h12
  have hx13 : ((), ex1W1) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h13
  have hx23 : ((), ex1W2) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h23
  have hsupp : γ.1.support ⊆ {((), ex1W1), ((), ex1W2), ((), ex1W3)} := fun x hx ↦ by
    have hxβ := Finsupp.mem_support_iff.mpr
      (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)) (hle x)).ne'
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact (Finsupp.mem_support_iff.mp hxβ)
      (by simp [ex1Beta, ex1BetaVec, Finsupp.smul_single, hnot.1, hnot.2.1, hnot.2.2])
  set c1 := γ.1 ((), ex1W1)
  set c2 := γ.1 ((), ex1W2)
  set c3 := γ.1 ((), ex1W3)
  have hsplit : γ.1 = c1 • Finsupp.single ((), ex1W1) 1 +
      c2 • Finsupp.single ((), ex1W2) 1 + c3 • Finsupp.single ((), ex1W3) 1 := by
    ext x
    by_cases hx : x ∈ ({((), ex1W1), ((), ex1W2), ((), ex1W3)} : Finset (Unit × CanonWord 1))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [c1, c2, c3, hx12, hx13, hx23, hx12.symm,
        hx13.symm, hx23.symm, Finsupp.smul_single]
    · have h0 : γ.1 x = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hx (hsupp hm)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [h0, hx.1, hx.2.1, hx.2.2, Finsupp.smul_single]
  have h1 : c1 ≤ 2 := by
    have h := hle ((), ex1W1)
    simpa only [ex1Beta, ex1BetaVec, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, hx12, hx13, hx12.symm, hx13.symm, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] using h
  have h2 : c2 ≤ 1 := by
    have h := hle ((), ex1W2)
    simpa only [ex1Beta, ex1BetaVec, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, hx12, hx23, hx12.symm, hx23.symm, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] using h
  have h3 : c3 ≤ 1 := by
    have h := hle ((), ex1W3)
    simpa only [ex1Beta, ex1BetaVec, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, hx13, hx23, hx13.symm, hx23.symm, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] using h
  have hfert := (isSpdePopulated_iff γ.1).mp γ.2
  have ⟨hl1, hl2, hl3, _⟩ := ex1_canonLengths
  rw [hsplit, spdeFertility_add, spdeFertility_add, Finsupp.smul_single, Finsupp.smul_single,
    Finsupp.smul_single, spdeFertility_single, spdeFertility_single, spdeFertility_single,
    hl1, hl2, hl3] at hfert
  simp only [smul_eq_mul, mul_one] at hfert
  rcases (by omega :
      (c1 = 1 ∧ c2 = 0 ∧ c3 = 0) ∨ (c1 = 1 ∧ c2 = 1 ∧ c3 = 0) ∨
        (c1 = 2 ∧ c2 = 0 ∧ c3 = 1) ∨ (c1 = 2 ∧ c2 = 1 ∧ c3 = 1)) with
    ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
  · left; exact Subtype.ext (by simp [hsplit, hc1, hc2, hc3, ex1Pop1])
  · right; left; exact Subtype.ext (by simp [hsplit, hc1, hc2, hc3, ex1Pop12])
  · right; right; left; exact Subtype.ext (by simp [hsplit, hc1, hc2, hc3, ex1Pop113])
  · right; right; right; exact Subtype.ext (by simp [hsplit, hc1, hc2, hc3, ex1Beta, ex1BetaVec])

/-- Table 1 of Example `\label{SPDE_1}`: every admissible forest `f` in
`spdeAdmissibleForests β.1 S_N` whose remainder `β.1 - spdeForestSum f` is nonzero has
underlying undecorated forest either `F = 0` (the `r = 0, k ≠ 0` pure spatial-derivative sector
omitted from Table 1) or one of the five nonzero tree-forest cases matching Table 1 Partitions
1–5 (`z_{w_1}`, `z_{w_1} z_{w_2}`, `z_{w_1}^2 z_{w_3}`, `z_{w_1} ⊙ z_{w_1}`,
`z_{w_1} ⊙ z_{w_1} z_{w_2}`). -/
theorem spdeAdmissibleForests_exSpde1_partitions
    {S_N : Finset (Fin 2 → ℕ)} {f : SpdeForestVar Unit 1 →₀ ℕ}
    (hf : f ∈ spdeAdmissibleForests
      (2 • Finsupp.single ((), (![1, 0], (0 : (Fin 2 → ℕ) →₀ ℕ))) 1 +
        Finsupp.single ((), ((0 : Fin 2 → ℕ), Finsupp.single ![1, 0] 1)) 1 +
        Finsupp.single ((), (![0, 1], 2 • Finsupp.single ![0, 1] 1)) 1) S_N)
    (hrem : (2 • Finsupp.single ((), (![1, 0], (0 : (Fin 2 → ℕ) →₀ ℕ))) 1 +
        Finsupp.single ((), ((0 : Fin 2 → ℕ), Finsupp.single ![1, 0] 1)) 1 +
        Finsupp.single ((), (![0, 1], 2 • Finsupp.single ![0, 1] 1)) 1) -
        spdeForestSum f ≠ 0) :
    let w₁ : CanonWord 1 := (![1, 0], 0)
    let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w₃ : CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
    let p₁ : SpdePopulated Unit 1 :=
      ⟨Finsupp.single ((), w₁) 1, isSpdePopulated_single_b () ![1, 0]⟩
    let p₁₂ : SpdePopulated Unit 1 :=
      ⟨Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1, by
        have h1 : canonLength w₁ = 0 := by simp [w₁, canonLength_eq_degree]
        have h2 : canonLength w₂ = 1 := by simp [w₂, canonLength_eq_degree]
        simp [isSpdePopulated_iff, h1, h2]⟩
    let p₁₁₃ : SpdePopulated Unit 1 :=
      ⟨2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₃) 1, by
        have h1 : canonLength w₁ = 0 := by simp [w₁, canonLength_eq_degree]
        have h3 : canonLength w₃ = 2 := by
          simp [w₃, canonLength_eq_degree, Finsupp.smul_single]
        simp [isSpdePopulated_iff, Finsupp.smul_single, h1, h3]⟩
    let F := (spdeForestTrees f).sum fun p r ↦ Finsupp.single p.1 r
    F = 0 ∨
      F = Finsupp.single p₁ 1 ∨
      F = Finsupp.single p₁₂ 1 ∨
      F = Finsupp.single p₁₁₃ 1 ∨
      F = 2 • Finsupp.single p₁ 1 ∨
      F = Finsupp.single p₁ 1 + Finsupp.single p₁₂ 1 := by
  classical
  intro w₁ w₂ w₃ p₁ p₁₂ p₁₁₃ F
  change f ∈ spdeAdmissibleForests ex1Beta.1 S_N at hf
  change ex1Beta.1 - spdeForestSum f ≠ 0 at hrem
  have hp1_eq : p₁ = ex1Pop1 := rfl
  have hp12_eq : p₁₂ = ex1Pop12 := rfl
  have hp113_eq : p₁₁₃ = ex1Pop113 := rfl
  rw [hp1_eq, hp12_eq, hp113_eq]
  obtain ⟨_, hsum, _, _⟩ := (mem_spdeAdmissibleForests_iff ex1Beta.1 S_N f).mp hf
  have hle_pop : ∀ p ∈ (spdeForestTrees f).support, p.1.1 ≤ ex1Beta.1 := by
    intro p hp x
    have hpos : 1 ≤ spdeForestTrees f p :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
    calc p.1.1 x ≤ spdeForestTrees f p * p.1.1 x := Nat.le_mul_of_pos_left _ hpos
      _ = (spdeForestTrees f p • p.1.1) x := rfl
      _ ≤ spdeForestSum f x := by
        rw [spdeForestSum_def, Finsupp.sum, finsupp_finset_sum_apply]
        exact Finset.single_le_sum (f := fun q ↦ (spdeForestTrees f q • q.1.1) x)
          (fun _ _ ↦ Nat.zero_le _) hp
      _ ≤ ex1Beta.1 x := hsum x
  have hF_sum : F.sum (fun γ r ↦ r • γ.1) = spdeForestSum f := by
    have hgen : ∀ s : Finset (SpdePopulated Unit 1 × (Fin 2 → ℕ)),
        (∑ p ∈ s, Finsupp.single p.1 (spdeForestTrees f p)).sum (fun γ r ↦ r • γ.1) =
          ∑ p ∈ s, spdeForestTrees f p • p.1.1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.sum_insert hp, Finset.sum_insert hp,
          Finsupp.sum_add_index' (fun γ ↦ zero_smul ℕ γ.1) (fun γ r₁ r₂ ↦ add_smul r₁ r₂ γ.1),
          Finsupp.sum_single_index (zero_smul ℕ p.1.1), ih]
    exact hgen (spdeForestTrees f).support
  have hF_apply (γ : SpdePopulated Unit 1) :
      F γ = ∑ p ∈ (spdeForestTrees f).support.filter (·.1 = γ), spdeForestTrees f p := by
    simp only [F, Finsupp.sum, Finset.sum_filter]
    rw [finsupp_finset_sum_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Finsupp.single_apply, eq_comm]
  have hF_supp : F.support ⊆ {ex1Pop1, ex1Pop12, ex1Pop113, ex1Beta} := by
    intro γ hγ
    have hpos : 0 < F γ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hγ)
    rw [hF_apply] at hpos
    obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨hps, rfl⟩ := Finset.mem_filter.mp hp
    rcases ex1_baseForest_of_le (hle_pop p hps) with h | h | h | h <;> simp [h]
  obtain ⟨h12, h13, h23⟩ := ex1W_ne
  have hx12 : ((), ex1W1) ≠ ((), ex1W2) := (Prod.mk_right_injective ()).ne h12
  have hx13 : ((), ex1W1) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h13
  have hx23 : ((), ex1W2) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h23
  have h_p1_p2 : ex1Pop1 ≠ ex1Pop12 := fun h ↦ by
    have hc := congrArg (fun q : SpdePopulated Unit 1 ↦ q.1 ((), ex1W2)) h
    simp [ex1Pop1, ex1Pop12, hx12] at hc
  have h_p1_p3 : ex1Pop1 ≠ ex1Pop113 := fun h ↦ by
    have hc := congrArg (fun q : SpdePopulated Unit 1 ↦ q.1 ((), ex1W3)) h
    simp [ex1Pop1, ex1Pop113, hx13] at hc
  have h_p1_p4 : ex1Pop1 ≠ ex1Beta := fun h ↦ by
    have hc := congrArg (fun q : SpdePopulated Unit 1 ↦ q.1 ((), ex1W2)) h
    simp [ex1Pop1, ex1Beta, ex1BetaVec, hx12, hx23] at hc
  have h_p2_p3 : ex1Pop12 ≠ ex1Pop113 := fun h ↦ by
    have hc := congrArg (fun q : SpdePopulated Unit 1 ↦ q.1 ((), ex1W3)) h
    simp [ex1Pop12, ex1Pop113, hx13, hx23] at hc
  have h_p2_p4 : ex1Pop12 ≠ ex1Beta := fun h ↦ by
    have hc := congrArg (fun q : SpdePopulated Unit 1 ↦ q.1 ((), ex1W3)) h
    simp [ex1Pop12, ex1Beta, ex1BetaVec, hx13, hx23] at hc
  have h_p3_p4 : ex1Pop113 ≠ ex1Beta := fun h ↦ by
    have hc := congrArg (fun q : SpdePopulated Unit 1 ↦ q.1 ((), ex1W2)) h
    simp [ex1Pop113, ex1Beta, ex1BetaVec, hx12, hx23] at hc
  set a := F ex1Pop1
  set b := F ex1Pop12
  set c := F ex1Pop113
  set e := F ex1Beta
  have hF_split : F = Finsupp.single ex1Pop1 a + Finsupp.single ex1Pop12 b +
      Finsupp.single ex1Pop113 c + Finsupp.single ex1Beta e := by
    conv_lhs => rw [← Finsupp.sum_single F, Finsupp.sum]
    rw [Finset.sum_subset hF_supp (fun γ _ hγ ↦ by simp [Finsupp.notMem_support_iff.mp hγ]),
      Finset.sum_insert (by simp [h_p1_p2, h_p1_p3, h_p1_p4]),
      Finset.sum_insert (by simp [h_p2_p3, h_p2_p4]),
      Finset.sum_insert (by simp [h_p3_p4]), Finset.sum_singleton]
    abel
  have hcoord : ∀ x, (F.sum fun γ r ↦ r • γ.1) x ≤ ex1Beta.1 x := fun x ↦ hF_sum ▸ hsum x
  have hc1 := hcoord ((), ex1W1)
  have hc2 := hcoord ((), ex1W2)
  have hc3 := hcoord ((), ex1W3)
  have hsum_F_eq : (F.sum fun γ r ↦ r • γ.1) =
      a • ex1Pop1.1 + b • ex1Pop12.1 + c • ex1Pop113.1 + e • ex1Beta.1 := by
    rw [hF_split,
      Finsupp.sum_add_index' (fun γ ↦ zero_smul ℕ γ.1) (fun γ r₁ r₂ ↦ add_smul r₁ r₂ γ.1),
      Finsupp.sum_add_index' (fun γ ↦ zero_smul ℕ γ.1) (fun γ r₁ r₂ ↦ add_smul r₁ r₂ γ.1),
      Finsupp.sum_add_index' (fun γ ↦ zero_smul ℕ γ.1) (fun γ r₁ r₂ ↦ add_smul r₁ r₂ γ.1),
      Finsupp.sum_single_index (zero_smul ℕ ex1Pop1.1),
      Finsupp.sum_single_index (zero_smul ℕ ex1Pop12.1),
      Finsupp.sum_single_index (zero_smul ℕ ex1Pop113.1),
      Finsupp.sum_single_index (zero_smul ℕ ex1Beta.1)]
  rw [hsum_F_eq] at hc1 hc2 hc3
  simp only [ex1Pop1, ex1Pop12, ex1Pop113, ex1Beta, ex1BetaVec, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, hx12, hx13, hx23, hx12.symm, hx13.symm, hx23.symm,
    ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hc1 hc2 hc3
  have he0 : e = 0 := by
    by_contra hepos
    have he1 : e = 1 := by omega
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    apply hrem
    rw [← hF_sum, hsum_F_eq, ha0, hb0, hc0, he1, zero_smul, zero_smul, zero_smul, one_smul,
      zero_add, zero_add, zero_add, tsub_self]
  rcases (by omega :
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
        (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 0 ∧ c = 0) ∨
        (a = 1 ∧ b = 1 ∧ c = 0)) with
    ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · left; simp [hF_split, ha, hb, hc, he0]
  · right; left; simp [hF_split, ha, hb, hc, he0]
  · right; right; left; simp [hF_split, ha, hb, hc, he0]
  · right; right; right; left; simp [hF_split, ha, hb, hc, he0]
  · right; right; right; right; left
    simp [hF_split, ha, hb, hc, he0, two_smul, ← Finsupp.single_add]
  · right; right; right; right; right; simp [hF_split, ha, hb, hc, he0]

/-- Table 3 of Example `\label{SPDE_1}`: the exact `b_i`-letter counts of the five partition
remainders `z^{\hat{\beta}_1}, \dots, z^{\hat{\beta}_5}` are `[1, 1]`, `[1, 1]`, `[0, 0]`,
`[0, 1]`, and `[0, 1]`, yielding `4, 4, 1, 2, 2` possible spatial exponent tuples `k`. -/
theorem spdeCoordB_exSpde1_remainders :
    let w₁ : CanonWord 1 := (![1, 0], 0)
    let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w₃ : CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
    let β : (Unit × CanonWord 1) →₀ ℕ :=
      2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₃) 1
    let rem1 := β - Finsupp.single ((), w₁) 1
    let rem2 := β - (Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1)
    let rem3 := β - (2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₃) 1)
    let rem4 := β - 2 • Finsupp.single ((), w₁) 1
    let rem5 := β - (2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1)
    let countB : ((Unit × CanonWord 1) →₀ ℕ) → Fin 2 → ℕ :=
      fun γ i ↦ γ.sum fun x r ↦ r * x.2.1 i
    countB rem1 = ![1, 1] ∧ countB rem2 = ![1, 1] ∧ countB rem3 = ![0, 0] ∧
      countB rem4 = ![0, 1] ∧ countB rem5 = ![0, 1] := by
  classical
  intro w₁ w₂ w₃ β rem1 rem2 rem3 rem4 rem5 countB
  obtain ⟨h12, h13, h23⟩ := ex1W_ne
  have hx12 : ((), w₁) ≠ ((), w₂) := (Prod.mk_right_injective ()).ne h12
  have hx13 : ((), w₁) ≠ ((), w₃) := (Prod.mk_right_injective ()).ne h13
  have hx23 : ((), w₂) ≠ ((), w₃) := (Prod.mk_right_injective ()).ne h23
  have hc (γ : (Unit × CanonWord 1) →₀ ℕ)
      (hsub : γ.support ⊆ {((), w₁), ((), w₂), ((), w₃)}) :
      countB γ = ![γ ((), w₁), γ ((), w₃)] := by
    ext i
    rw [show countB γ i = ∑ x ∈ γ.support, γ x * x.2.1 i from rfl,
      Finset.sum_subset hsub (fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]),
      Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_pair hx23]
    fin_cases i <;> simp [w₁, w₂, w₃]
  have hs : ∀ δ : (Unit × CanonWord 1) →₀ ℕ,
      (β - δ).support ⊆ {((), w₁), ((), w₂), ((), w₃)} := by
    intro δ x hx
    have hxβ : x ∈ β.support := by
      have : 0 < β x := lt_of_lt_of_le
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)) tsub_le_self
      exact Finsupp.mem_support_iff.mpr this.ne'
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact (Finsupp.mem_support_iff.mp hxβ)
      (by simp [β, Finsupp.smul_single, hnot.1, hnot.2.1, hnot.2.2])
  rw [hc rem1 (hs _), hc rem2 (hs _), hc rem3 (hs _), hc rem4 (hs _), hc rem5 (hs _)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [rem1, rem2, rem3, rem4, rem5, β, hx12, hx13, hx13.symm, hx23.symm, Finsupp.smul_single]

/-- Partition 4 unorderedness remark (`arXiv:2405.11314`, line 3583): permuting the two
`\mathbf{n}`-decorations `\mathbf{n} + \ell_1` and `\mathbf{m} + \ell_2` on `z_{w_1}` gives the
identical forest element in `SpdeForestVar Unit 1 →₀ ℕ`. -/
theorem exSpde1_partition4_comm (k n₁ n₂ : Fin 2 → ℕ) :
    let w₁ : SpdePopulated Unit 1 :=
      ⟨Finsupp.single ((), (![1, 0], 0)) 1, isSpdePopulated_single_b () ![1, 0]⟩
    mkSpdeForest k (Finsupp.single (w₁, n₁) 1 + Finsupp.single (w₁, n₂) 1) =
      mkSpdeForest k (Finsupp.single (w₁, n₂) 1 + Finsupp.single (w₁, n₁) 1) := by
  intro w₁
  rw [add_comm (Finsupp.single (w₁, n₁) 1)]

/-- Positive coefficient and `spdeLotBox`/`spdeLotBoxAlt` evaluation for Example `\label{SPDE_1}`
at forest `f(l) = ∂^{[0,1]} (z_{b_0} D^{([1,0] + l)})` and corrected populated multi-index
`z_{b^l} z_{b_0} z_{[0,1]^2}` (lines 3606–3623): coefficient equals `2` for `l = [1, 0]` and
`1 / l!` for `l ≠ [1, 0]`. -/
theorem spdeLotBox_exSpde1_coeff_and_pairing {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (l : Fin 2 → ℕ) (S_N : Finset (Fin 2 → ℕ)) (hl : ![1, 0] + l ∈ S_N) :
    let w₁ : CanonWord 1 := (![1, 0], 0)
    let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w₃ : CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
    let w_mm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    let β_pop : SpdePopulated Unit 1 :=
      ⟨2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₃) 1,
        by
          have hn : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
          have hm : (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 := by ext i; fin_cases i <;> rfl
          simpa only [w₁, w₂, w₃, hn, hm] using isSpdePopulated_exSpde1 ()⟩
    let p₁ : SpdePopulated Unit 1 :=
      ⟨Finsupp.single ((), w₁) 1, isSpdePopulated_single_b () ![1, 0]⟩
    let f_l : SpdeForestVar Unit 1 →₀ ℕ :=
      mkSpdeForest ![0, 1] (Finsupp.single (p₁, ![1, 0] + l) 1)
    let γ_bl_vec : (Unit × CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), (l, 0)) 1 + Finsupp.single ((), w₁) 1 + Finsupp.single ((), w_mm) 1
    let hpop : IsSpdePopulated γ_bl_vec := by
      have h0 : canonLength (l, (0 : (Fin 2 → ℕ) →₀ ℕ)) = 0 := by simp [canonLength_eq_degree]
      have h1 : canonLength w₁ = 0 := by simp [w₁, canonLength_eq_degree]
      have hm : canonLength w_mm = 2 := by
        simp [w_mm, canonLength_eq_degree, Finsupp.smul_single]
      simp [γ_bl_vec, isSpdePopulated_iff, h0, h1, hm]
    let γ_bl : SpdePopulated Unit 1 := ⟨γ_bl_vec, hpop⟩
    let expectedCoeff : 𝕜 := if l = ![1, 0] then 2 else 1 / (multiFactorial l : 𝕜)
    f_l ∈ spdeAdmissibleForests β_pop.1 S_N ∧
      spdeForestExtSym f_l = 1 ∧
      spdeLotCoeff (L := Unit) (𝕜 := 𝕜) f_l γ_bl β_pop = expectedCoeff ∧
      spdeLotCoeffAlt (L := Unit) (𝕜 := 𝕜) f_l γ_bl β_pop = expectedCoeff ∧
      spdeTensorPair (spdeForestBasis f_l ⊗ₜ[𝕜] monomial γ_bl.1 1)
          (spdeLotBox (𝕜 := 𝕜) β_pop S_N) =
        expectedCoeff * ((spdeForestSym f_l : 𝕜) * (spdeSym γ_bl.1 : 𝕜)) ∧
      spdeTensorPair (spdeForestBasis f_l ⊗ₜ[𝕜] monomial γ_bl.1 1)
          (spdeLotBoxAlt (𝕜 := 𝕜) β_pop S_N) =
        expectedCoeff * ((spdeForestSym f_l : 𝕜) * (spdeSym γ_bl.1 : 𝕜)) := by
  classical
  intro w₁ w₂ w₃ w_mm β_pop p₁ f_l γ_bl_vec hpop γ_bl expectedCoeff
  change f_l ∈ spdeAdmissibleForests ex1Beta.1 S_N ∧ _
  obtain ⟨h12, h13, h23⟩ := ex1W_ne
  have hx12 : ((), ex1W1) ≠ ((), ex1W2) := (Prod.mk_right_injective ()).ne h12
  have hx13 : ((), ex1W1) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h13
  have hx23 : ((), ex1W2) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h23
  have hsum_f : spdeForestSum f_l = ex1Pop1.1 := by
    simp [f_l, p₁, spdeForestSum_def, spdeForestTrees_mkSpdeForest]; rfl
  have hle_sum : spdeForestSum f_l ≤ ex1Beta.1 := by
    rw [hsum_f]
    intro x
    rcases eq_or_ne x ((), ex1W1) with rfl | hne
    · simp [ex1Pop1, ex1Beta, ex1BetaVec, hx12, hx13, Finsupp.smul_single]
    · simp [ex1Pop1, hne]
  have hrem_eq : ex1Beta.1 - spdeForestSum f_l =
      Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
        Finsupp.single ((), ex1W3) 1 := by
    rw [hsum_f]
    ext x
    rcases eq_or_ne x ((), ex1W1) with rfl | hne
    · simp [ex1Pop1, ex1Beta, ex1BetaVec, hx12, hx13, Finsupp.smul_single]
    · simp [ex1Pop1, ex1Beta, ex1BetaVec, hne, Finsupp.smul_single]
  have hmem_adm : f_l ∈ spdeAdmissibleForests ex1Beta.1 S_N := by
    rw [mem_spdeAdmissibleForests_iff]
    refine ⟨fun h ↦ by have := congrArg spdeForestTrees h; simp [f_l] at this,
      hle_sum, fun i ↦ ?_, fun p hp ↦ ?_⟩
    · have hle0 : Finsupp.single ((), ex1W3) 1 ≤ ex1Beta.1 - spdeForestSum f_l := by
        rw [hrem_eq]
        intro y
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      have hcb3 : (1 : ℕ) ≤ spdeCoordB 1 (Finsupp.single ((), ex1W3) 1) := by
        rw [spdeCoordB_def]
        simp [ex1W3]
      have hle_k1 : (![0, 1] : Fin 2 → ℕ) 1 ≤ spdeCoordB 1 (ex1Beta.1 - spdeForestSum f_l) := by
        have hmon : spdeCoordB 1 (Finsupp.single ((), ex1W3) 1) ≤
            spdeCoordB 1 (ex1Beta.1 - spdeForestSum f_l) := by
          rw [← add_tsub_cancel_of_le hle0]
          simp only [spdeCoordB_def]
          rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
          exact Nat.le_add_right _ _
        exact hcb3.trans hmon
      fin_cases i
      · simp [f_l]
      · simpa [f_l] using hle_k1
    · rw [spdeForestTrees_mkSpdeForest, Finsupp.support_single _ one_ne_zero,
        Finset.mem_singleton] at hp
      rw [hp]
      exact hl
  have hext : spdeForestExtSym f_l = 1 := by
    rw [spdeForestExtSym_mkSpdeForest]
    simp [multiFactorial_def, Fin.prod_univ_two]
  have hforestAdj_eq :
      spdeForestAdjOp Unit 𝕜 f_l (monomial (ex1Beta.1 - spdeForestSum f_l) 1) =
        spdeDerivAdj Unit 𝕜 (![1, 0] + l)
          (monomial (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
            Finsupp.single ((), ex1WMm) 1) 1) := by
    rw [spdeForestAdjOp_def, LinearMap.comp_apply, spdeForestK_mkSpdeForest,
      spdeForestTrees_mkSpdeForest, hrem_eq]
    have hp := spdePartialAdjPow_exSpde1 (R := 𝕜)
    dsimp only at hp
    change spdePartialAdjPow Unit 𝕜 ![0, 1]
        (monomial (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
          Finsupp.single ((), ex1W3) 1) (1 : 𝕜)) =
      monomial (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
        Finsupp.single ((), ex1WMm) 1) 1 at hp
    change spdeDerivAdjOfTrees Unit 𝕜 (Finsupp.single (p₁, ![1, 0] + l) 1)
        (spdePartialAdjPow Unit 𝕜 ![0, 1] (monomial _ 1)) = _
    rw [hp, spdeDerivAdjOfTrees_def, Finsupp.support_single _ one_ne_zero,
      Finset.noncommProd_singleton, Finsupp.single_eq_same, pow_one]
  have hcoeff_alt : spdeLotCoeffAlt (L := Unit) (𝕜 := 𝕜) f_l γ_bl β_pop = expectedCoeff := by
    change spdeLotCoeffAlt (L := Unit) (𝕜 := 𝕜) f_l γ_bl ex1Beta = expectedCoeff
    rw [spdeLotCoeffAlt_def, hext, Nat.cast_one, div_one, one_mul, hforestAdj_eq]
    have hs_eq : spdeDerivAdj Unit 𝕜 (![1, 0] + l)
        (monomial (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
          Finsupp.single ((), ex1WMm) 1) (1 : 𝕜)) =
        (if ![1, 0] ≤ ![1, 0] + l then
          monomial γ_bl.1 ((γ_bl.1 ((), (l, 0)) : 𝕜) / (multiFactorial l : 𝕜)) else 0) +
        (if ![0, 1] ≤ ![1, 0] + l then
          let w' := (![1, 0] + l - ![0, 1], Finsupp.single ![0, 1] 1)
          let γ₂ := Finsupp.single ((), w') 1 + Finsupp.single ((), ex1W1) 1 +
            Finsupp.single ((), ex1W2) 1
          monomial γ₂ ((γ₂ ((), w') : 𝕜) * (2 / (multiFactorial (![1, 0] + l - ![0, 1]) : 𝕜)))
        else 0) := by
      have hterm := spdeDerivAdj_monomial Unit 𝕜 (![1, 0] + l)
        (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
          Finsupp.single ((), ex1WMm) 1) (1 : 𝕜)
      have hsub1 : (![1, 0] + l) - ![1, 0] = l := by
        ext i; fin_cases i <;> [change 1 + l 0 - 1 = l 0; change 0 + l 1 - 0 = l 1] <;> omega
      have h1m : ((), ex1W1) ≠ ((), ex1WMm) := by
        have ⟨hl1, _, _, hlmm⟩ := ex1_canonLengths
        intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
        rw [hl1, hlmm] at this; omega
      have h2m : ((), ex1W2) ≠ ((), ex1WMm) := by
        have ⟨_, hl2, _, hlmm⟩ := ex1_canonLengths
        intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
        rw [hl2, hlmm] at this; omega
      have hsupp : (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
          Finsupp.single ((), ex1WMm) 1 : (Unit × CanonWord 1) →₀ ℕ).support =
            {((), ex1W1), ((), ex1W2), ((), ex1WMm)} := by
        ext x
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finset.mem_insert, Finset.mem_singleton, ne_eq]
        constructor
        · intro hx
          by_contra hnot
          simp only [not_or] at hnot
          exact hx (by simp [Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2])
        · rintro (rfl | rfl | rfl) <;> simp only [↓reduceIte] <;> omega
      rw [hterm, hsupp, Finset.sum_insert (by simp [hx12, h1m]), Finset.sum_pair h2m]
      have hw1f : ex1W1.2.support.filter (· ≤ ![1, 0] + l) = ∅ := by simp [ex1W1]
      have hw2f : ex1W2.2.support.filter (· ≤ ![1, 0] + l) =
          if ![1, 0] ≤ ![1, 0] + l then {![1, 0]} else ∅ := by
        ext m
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, ex1W2, ne_eq]
        split_ifs with hle
        · rw [Finset.mem_singleton]
          exact ⟨fun ⟨hm, _⟩ ↦ by by_contra hm'; simp [hm'] at hm,
            by rintro rfl; exact ⟨by simp, hle⟩⟩
        · simp only [Finset.notMem_empty, iff_false, not_and]
          intro hm hml
          have : m = ![1, 0] := by by_contra hm'; simp [hm'] at hm
          exact hle (this ▸ hml)
      have hwmf : ex1WMm.2.support.filter (· ≤ ![1, 0] + l) =
          if ![0, 1] ≤ ![1, 0] + l then {![0, 1]} else ∅ := by
        ext m
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, ex1WMm, Finsupp.smul_single,
          smul_eq_mul, mul_one, ne_eq]
        split_ifs with hle
        · rw [Finset.mem_singleton]
          exact ⟨fun ⟨hm, _⟩ ↦ by by_contra hm'; simp [hm'] at hm,
            by rintro rfl; exact ⟨by simp, hle⟩⟩
        · simp only [Finset.notMem_empty, iff_false, not_and]
          intro hm hml
          have : m = ![0, 1] := by by_contra hm'; simp [hm'] at hm
          exact hle (this ▸ hml)
      rw [hw1f, Finset.sum_empty, zero_add, hw2f, hwmf]
      congr 1
      · split_ifs with hle
        · rw [Finset.sum_singleton, MvPolynomial.elementaryShiftAdjoint_monomial,
            ite_eq_left (by simp [hx12, h2m]), hsub1]
          have hsub_γ : Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
              Finsupp.single ((), ex1WMm) 1 - Finsupp.single ((), ex1W2) 1 +
              Finsupp.single ((), (l, (0 : (Fin 2 → ℕ) →₀ ℕ))) 1 =
              γ_bl.1 := by
            rw [add_right_comm _ (Finsupp.single ((), ex1W2) 1), add_tsub_cancel_right]
            change Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1WMm) 1 +
                Finsupp.single ((), (l, 0)) 1 =
              Finsupp.single ((), (l, 0)) 1 + Finsupp.single ((), ex1W1) 1 +
                Finsupp.single ((), ex1WMm) 1
            abel
          simp only [ex1W2, Finsupp.single_eq_same, Nat.cast_one, one_div, zero_add] at hsub_γ ⊢
          rw [show (Finsupp.single (![1, 0] : Fin 2 → ℕ) 1 - Finsupp.single ![1, 0] 1) = 0 by
              simp, hsub_γ, mul_one, div_eq_mul_inv]
        · exact Finset.sum_empty
      · split_ifs with hle
        · rw [Finset.sum_singleton, MvPolynomial.elementaryShiftAdjoint_monomial,
            ite_eq_left (by simp [h1m.symm, h2m.symm])]
          have hsub_m : ex1WMm.2 - Finsupp.single (![0, 1] : Fin 2 → ℕ) 1 =
              Finsupp.single ![0, 1] 1 := by
            ext u; by_cases hu : u = ![0, 1] <;> simp [ex1WMm, hu, Finsupp.smul_single]
          have hsub_γ : Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
              Finsupp.single ((), ex1WMm) 1 - Finsupp.single ((), ex1WMm) 1 +
              Finsupp.single ((), (ex1WMm.1 + (![1, 0] + l - ![0, 1]),
                ex1WMm.2 - Finsupp.single ![0, 1] 1)) 1 =
              Finsupp.single ((), (![1, 0] + l - ![0, 1], Finsupp.single ![0, 1] 1)) 1 +
                Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 := by
            rw [add_tsub_cancel_right, show ex1WMm.1 = 0 from rfl, zero_add, hsub_m]
            abel
          rw [hsub_γ, show ex1WMm.2 ![0, 1] = 2 by simp [ex1WMm, Finsupp.smul_single],
            Nat.cast_ofNat, mul_one, show ex1WMm.1 = 0 from rfl, zero_add, hsub_m]
        · exact Finset.sum_empty
    rw [hs_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hle1 : ![1, 0] ≤ ![1, 0] + l := fun _ ↦ Nat.le_add_right _ _
    have hc2_zero : (if ![0, 1] ≤ ![1, 0] + l then
        let w' := (![1, 0] + l - ![0, 1], Finsupp.single ![0, 1] 1)
        let γ₂ := Finsupp.single ((), w') 1 + Finsupp.single ((), ex1W1) 1 +
          Finsupp.single ((), ex1W2) 1
        monomial γ₂ ((γ₂ ((), w') : 𝕜) * (2 / (multiFactorial (![1, 0] + l - ![0, 1]) : 𝕜)))
      else 0).coeff γ_bl.1 = 0 := by
      split_ifs with hle2
      · dsimp only
        rw [coeff_monomial]
        refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
        generalize hw' : ((![1, 0] + l - ![0, 1], Finsupp.single ![0, 1] 1) : CanonWord 1) = w'
          at heq
        have ⟨hw1, _, _, hwmm⟩ := ex1_canonLengths
        have hlm : ((), (l, (0 : (Fin 2 → ℕ) →₀ ℕ))) ≠ ((), ex1WMm) := by
          intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
          rw [hwmm] at this; simp [canonLength_eq_degree] at this
        have hw'm : ((), w') ≠ ((), ex1WMm) := by
          intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
          rw [← hw', hwmm] at this; simp [canonLength_eq_degree] at this
        have h1m : ((), ex1W1) ≠ ((), ex1WMm) := by
          intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
          rw [hw1, hwmm] at this; omega
        have h2m : ((), ex1W2) ≠ ((), ex1WMm) := by
          intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
          rw [ex1_canonLengths.2.1, hwmm] at this; omega
        change Finsupp.single ((), w') 1 +
            Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 =
          Finsupp.single ((), (l, (0 : (Fin 2 → ℕ) →₀ ℕ))) 1 +
            Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1WMm) 1 at heq
        have hc := congrArg (fun δ : (Unit × CanonWord 1) →₀ ℕ ↦ δ ((), ex1WMm)) heq
        simp [hlm, h1m, h2m, hw'm] at hc
      · simp
    rw [hc2_zero, add_zero, ite_eq_left hle1, coeff_monomial, ite_eq_left rfl]
    by_cases hl10 : l = ![1, 0]
    · subst hl10
      simp only [expectedCoeff, ↓reduceIte]
      have h1m : ((), ex1W1) ≠ ((), ex1WMm) := by
        have ⟨hw1, _, _, hwmm⟩ := ex1_canonLengths
        intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
        rw [hw1, hwmm] at this; omega
      have hc_w1 : γ_bl.1 ((), (![1, 0], 0)) = 2 := by
        change (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W1) 1 +
          Finsupp.single ((), ex1WMm) 1 : (Unit × CanonWord 1) →₀ ℕ) ((), ex1W1) = 2
        simp [h1m]
      have hmf : multiFactorial (![1, 0] : Fin 2 → ℕ) = 1 := by
        simp [multiFactorial_def, Fin.prod_univ_two]
      rw [hc_w1, hmf]; norm_num
    · simp only [expectedCoeff, hl10, ↓reduceIte]
      have hl1 : ((), (l, (0 : (Fin 2 → ℕ) →₀ ℕ))) ≠ ((), ex1W1) := fun e ↦
        hl10 (Prod.ext_iff.mp (Prod.ext_iff.mp e).2).1
      have hlm : ((), (l, (0 : (Fin 2 → ℕ) →₀ ℕ))) ≠ ((), ex1WMm) := by
        intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
        rw [ex1_canonLengths.2.2.2] at this; simp [canonLength_eq_degree] at this
      have hc_l : γ_bl.1 ((), (l, 0)) = 1 := by
        change (Finsupp.single ((), (l, (0 : (Fin 2 → ℕ) →₀ ℕ))) 1 +
          Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1WMm) 1 :
            (Unit × CanonWord 1) →₀ ℕ) ((), (l, 0)) = 1
        simp [hl1, hlm]
      rw [hc_l, Nat.cast_one, one_div]
  have hcoeff : spdeLotCoeff (L := Unit) (𝕜 := 𝕜) f_l γ_bl β_pop = expectedCoeff :=
    (spdeLotCoeff_eq_spdeLotCoeffAlt γ_bl ex1Beta hle_sum).trans hcoeff_alt
  have hpair_box :
      spdeTensorPair (spdeForestBasis f_l ⊗ₜ[𝕜] monomial γ_bl.1 1)
          (spdeLotBox (𝕜 := 𝕜) β_pop S_N) =
        expectedCoeff * ((spdeForestSym f_l : 𝕜) * (spdeSym γ_bl.1 : 𝕜)) := by
    change spdeTensorPair (spdeForestBasis f_l ⊗ₜ[𝕜] monomial γ_bl.1 1)
        (spdeLotBox (𝕜 := 𝕜) ex1Beta S_N) = _
    have hSN : ∀ p ∈ (spdeForestTrees f_l).support, p.2 ∈ S_N :=
      ((mem_spdeAdmissibleForests_iff ex1Beta.1 S_N f_l).mp hmem_adm).2.2.2
    rw [spdeTensorPair_spdeLotBox_starTwoPair hSN, spdeStarTwoPair_populated,
      spdePair_spdeStarTwo_monomial, ite_eq_left hle_sum]
    have h3 : (spdeSym (ex1Beta.1 - spdeForestSum f_l) : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
    have hsym_add : spdeSym ex1Beta.1 =
        spdeSym (spdeForestSum f_l) * spdeSym (ex1Beta.1 - spdeForestSum f_l) := by
      conv_lhs => rw [← add_tsub_cancel_of_le hle_sum, spdeSym_add]
    have hf_sym : (spdeForestSym f_l : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeForestSym_ne_zero _)
    have hγ_sym : (spdeSym γ_bl.1 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
    rw [← hcoeff, spdeLotCoeff_def]
    change (spdeSym (spdeForestSum f_l) : 𝕜) *
          spdePair (spdeForestDerivOp Unit 𝕜 f_l (monomial γ_bl.1 1))
            (monomial (ex1Beta.1 - spdeForestSum f_l) 1) =
        ((spdeSym ex1Beta.1 : 𝕜) / ((spdeForestSym f_l : 𝕜) * (spdeSym γ_bl.1 : 𝕜)) *
            (spdePair (spdeForestDerivOp Unit 𝕜 f_l (monomial γ_bl.1 1))
              (monomial (ex1Beta.1 - spdeForestSum f_l) 1) /
              (spdeSym (ex1Beta.1 - spdeForestSum f_l) : 𝕜))) *
            ((spdeForestSym f_l : 𝕜) * (spdeSym γ_bl.1 : 𝕜))
    rw [hsym_add, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv]
    calc (spdeSym (spdeForestSum f_l) : 𝕜) *
          spdePair (spdeForestDerivOp Unit 𝕜 f_l (monomial γ_bl.1 1))
            (monomial (ex1Beta.1 - spdeForestSum f_l) 1)
      _ = ((spdeSym (spdeForestSum f_l) : 𝕜) *
            spdePair (spdeForestDerivOp Unit 𝕜 f_l (monomial γ_bl.1 1))
              (monomial (ex1Beta.1 - spdeForestSum f_l) 1)) *
            ((spdeSym (ex1Beta.1 - spdeForestSum f_l) : 𝕜) *
              (spdeSym (ex1Beta.1 - spdeForestSum f_l) : 𝕜)⁻¹) *
            ((spdeForestSym f_l : 𝕜) * (spdeForestSym f_l : 𝕜)⁻¹) *
            ((spdeSym γ_bl.1 : 𝕜) * (spdeSym γ_bl.1 : 𝕜)⁻¹) := by
          rw [mul_inv_cancel₀ h3, mul_inv_cancel₀ hf_sym, mul_inv_cancel₀ hγ_sym]; ring
      _ = _ := by ring
  refine ⟨hmem_adm, hext, hcoeff, hcoeff_alt, hpair_box, ?_⟩
  rw [← spdeLotBox_eq_spdeLotBoxAlt]; exact hpair_box

/-- Exact `spdeLotBoxAlt` summand evaluation for Example `\label{SPDE_1}` at `k = [0, 1]`:
- For `l = [1, 0]` (`\mathbf{n}_1 = [2, 0]`), the summand equals
  `2 • (∂^{[0,1]} z_{b_0} D^{([2,0])} ⊗ z_{b_0}^2 z_{[0,1]^2})`.
- For `l = [0, 1]` (`\mathbf{n}_1 = [1, 1]`), the summand equals the two-term tensor
  `∂^{[0,1]} z_{b_0} D^{([1,1])} ⊗ (z_{b_1} z_{b_0} z_{[0,1]^2} + 2 z_{b_0 [0,1]} z_{b_0}
  z_{[1,0]})`, surfacing the `[0, 1]` term omitted in the source. -/
theorem spdeLotBoxAlt_summand_exSpde1_two_zero_and_one_one {𝕜 : Type*} [Field 𝕜] :
    let w₁ : CanonWord 1 := (![1, 0], 0)
    let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w₃ : CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
    let w_mm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    let β : (Unit × CanonWord 1) →₀ ℕ :=
      2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₃) 1
    let p₁ : SpdePopulated Unit 1 :=
      ⟨Finsupp.single ((), w₁) 1, isSpdePopulated_single_b () ![1, 0]⟩
    let f20 : SpdeForestVar Unit 1 →₀ ℕ :=
      mkSpdeForest ![0, 1] (Finsupp.single (p₁, ![2, 0]) 1)
    let f11 : SpdeForestVar Unit 1 →₀ ℕ :=
      mkSpdeForest ![0, 1] (Finsupp.single (p₁, ![1, 1]) 1)
    let γ20 : (Unit × CanonWord 1) →₀ ℕ :=
      2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w_mm) 1
    let γ11_b1 : (Unit × CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), (![0, 1], 0)) 1 + Finsupp.single ((), w₁) 1 +
        Finsupp.single ((), w_mm) 1
    let γ11_b0m : (Unit × CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), (![1, 0], Finsupp.single ![0, 1] 1)) 1 +
        Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1
    (1 / (spdeForestExtSym f20 : 𝕜)) •
        (spdeForestBasis (R := 𝕜) f20 ⊗ₜ[𝕜]
          spdeForestAdjOp Unit 𝕜 f20 (monomial (β - spdeForestSum f20) 1)) =
      (2 : 𝕜) • (spdeForestBasis (R := 𝕜) f20 ⊗ₜ[𝕜] monomial γ20 1) ∧
    (1 / (spdeForestExtSym f11 : 𝕜)) •
        (spdeForestBasis (R := 𝕜) f11 ⊗ₜ[𝕜]
          spdeForestAdjOp Unit 𝕜 f11 (monomial (β - spdeForestSum f11) 1)) =
      spdeForestBasis (R := 𝕜) f11 ⊗ₜ[𝕜] monomial γ11_b1 1 +
        (2 : 𝕜) • (spdeForestBasis (R := 𝕜) f11 ⊗ₜ[𝕜] monomial γ11_b0m 1) := by
  intro w₁ w₂ w₃ w_mm β p₁ f20 f11 γ20 γ11_b1 γ11_b0m
  obtain ⟨h12, h13, _⟩ := ex1W_ne
  have hx12 : ((), ex1W1) ≠ ((), ex1W2) := (Prod.mk_right_injective ()).ne h12
  have hx13 : ((), ex1W1) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h13
  have hrem (n : Fin 2 → ℕ) :
      ex1Beta.1 - spdeForestSum (mkSpdeForest ![0, 1] (Finsupp.single (ex1Pop1, n) 1)) =
        Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
          Finsupp.single ((), ex1W3) 1 := by
    rw [spdeForestSum_def, spdeForestTrees_mkSpdeForest, Finsupp.sum_single_index (by simp),
      one_smul]
    ext x
    rcases eq_or_ne x ((), ex1W1) with rfl | hne
    · simp [ex1Pop1, ex1Beta, ex1BetaVec, hx12, hx13, Finsupp.smul_single]
    · simp [ex1Pop1, ex1Beta, ex1BetaVec, hne, Finsupp.smul_single]
  have hext (n : Fin 2 → ℕ) :
      spdeForestExtSym (mkSpdeForest ![0, 1] (Finsupp.single (ex1Pop1, n) 1)) = 1 := by
    rw [spdeForestExtSym_mkSpdeForest]
    simp [multiFactorial_def, Fin.prod_univ_two]
  have hpart := spdePartialAdjPow_exSpde1 (R := 𝕜)
  dsimp only at hpart
  change spdePartialAdjPow Unit 𝕜 ![0, 1]
      (monomial (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
        Finsupp.single ((), ex1W3) 1) (1 : 𝕜)) =
    monomial (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
      Finsupp.single ((), ex1WMm) 1) 1 at hpart
  refine ⟨?_, ?_⟩
  · change (1 / (spdeForestExtSym (mkSpdeForest ![0, 1]
        (Finsupp.single (ex1Pop1, ![2, 0]) 1)) : 𝕜)) •
        (spdeForestBasis (R := 𝕜) f20 ⊗ₜ[𝕜]
          spdeForestAdjOp Unit 𝕜 f20 (monomial (ex1Beta.1 - spdeForestSum
            (mkSpdeForest ![0, 1] (Finsupp.single (ex1Pop1, ![2, 0]) 1))) 1)) = _
    rw [hext ![2, 0], Nat.cast_one, div_one, one_smul, spdeForestAdjOp_def, LinearMap.comp_apply,
      spdeForestK_mkSpdeForest, spdeForestTrees_mkSpdeForest, hrem ![2, 0]]
    change spdeForestBasis (R := 𝕜) f20 ⊗ₜ[𝕜]
        spdeDerivAdjOfTrees Unit 𝕜 (Finsupp.single (p₁, ![2, 0]) 1)
          (spdePartialAdjPow Unit 𝕜 ![0, 1] (monomial _ 1)) = _
    rw [hpart, spdeDerivAdjOfTrees_def, Finsupp.support_single _ one_ne_zero,
      Finset.noncommProd_singleton, Finsupp.single_eq_same, pow_one]
    have h20 := spdeDerivAdj_exSpde1_two_zero (𝕜 := 𝕜)
    dsimp only at h20
    change spdeDerivAdj Unit 𝕜 ![2, 0]
        (monomial (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
          Finsupp.single ((), ex1WMm) 1) 1) =
      monomial γ20 2 at h20
    change spdeForestBasis (R := 𝕜) f20 ⊗ₜ[𝕜]
        spdeDerivAdj Unit 𝕜 ![2, 0] (monomial _ 1) = _
    rw [h20, show monomial γ20 (2 : 𝕜) = (2 : 𝕜) • monomial γ20 1 by
        rw [smul_monomial, smul_eq_mul, mul_one], TensorProduct.tmul_smul]
  · change (1 / (spdeForestExtSym (mkSpdeForest ![0, 1]
        (Finsupp.single (ex1Pop1, ![1, 1]) 1)) : 𝕜)) •
        (spdeForestBasis (R := 𝕜) f11 ⊗ₜ[𝕜]
          spdeForestAdjOp Unit 𝕜 f11 (monomial (ex1Beta.1 - spdeForestSum
            (mkSpdeForest ![0, 1] (Finsupp.single (ex1Pop1, ![1, 1]) 1))) 1)) = _
    rw [hext ![1, 1], Nat.cast_one, div_one, one_smul, spdeForestAdjOp_def, LinearMap.comp_apply,
      spdeForestK_mkSpdeForest, spdeForestTrees_mkSpdeForest, hrem ![1, 1]]
    change spdeForestBasis (R := 𝕜) f11 ⊗ₜ[𝕜]
        spdeDerivAdjOfTrees Unit 𝕜 (Finsupp.single (p₁, ![1, 1]) 1)
          (spdePartialAdjPow Unit 𝕜 ![0, 1] (monomial _ 1)) = _
    rw [hpart, spdeDerivAdjOfTrees_def, Finsupp.support_single _ one_ne_zero,
      Finset.noncommProd_singleton, Finsupp.single_eq_same, pow_one]
    have h11 := spdeDerivAdj_exSpde1_one_one (𝕜 := 𝕜)
    dsimp only at h11
    change spdeDerivAdj Unit 𝕜 ![1, 1]
        (monomial (Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
          Finsupp.single ((), ex1WMm) 1) 1) =
      monomial γ11_b1 1 + monomial γ11_b0m 2 at h11
    change spdeForestBasis (R := 𝕜) f11 ⊗ₜ[𝕜]
        spdeDerivAdj Unit 𝕜 ![1, 1] (monomial _ 1) = _
    rw [h11, TensorProduct.tmul_add,
      show monomial γ11_b0m (2 : 𝕜) = (2 : 𝕜) • monomial γ11_b0m 1 by
        rw [smul_monomial, smul_eq_mul, mul_one], TensorProduct.tmul_smul]

/-- Positive witness for the pure spatial-derivative (`r = 0, k ≠ 0`) sector in dimension `d = 0`:
for `β = z_{b_0}`, `q = z_0`, and `f = ∂_0`, the forest `f` is admissible with zero tree part and
pairs to `1` against `spdeStarTwoPair`, `spdeLotBox`, and `spdeLotBoxAlt`. -/
theorem spdeLotBox_purePartial_witness {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let β : SpdePopulated Unit 0 :=
      ⟨Finsupp.single ((), (Pi.single 0 1, 0)) 1, isSpdePopulated_single_b () (Pi.single 0 1)⟩
    let q : SpdePopulated Unit 0 :=
      ⟨Finsupp.single ((), (0, 0)) 1, isSpdePopulated_single_b () 0⟩
    let f : SpdeForestVar Unit 0 →₀ ℕ := mkSpdeForest (Pi.single 0 1) 0
    f ≠ 0 ∧
      spdeForestTrees f = 0 ∧
      f ∈ spdeAdmissibleForests β.1 ∅ ∧
      spdeStarTwoPair (R := 𝕜) f (monomial q.1 1) β = 1 ∧
      spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial q.1 1) (spdeLotBox (𝕜 := 𝕜) β ∅) = 1 ∧
      spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial q.1 1) (spdeLotBoxAlt (𝕜 := 𝕜) β ∅) =
        1 := by
  classical
  intro β q f
  have hf0 : f ≠ 0 := fun h ↦ by
    have := congrArg (fun g ↦ spdeForestK g 0) h
    simp [f] at this
  have ht0 : spdeForestTrees f = 0 := spdeForestTrees_mkSpdeForest _ _
  have hsum0 : spdeForestSum f = 0 := by simp [spdeForestSum_def, ht0]
  have hadm : f ∈ spdeAdmissibleForests β.1 ∅ := by
    rw [mem_spdeAdmissibleForests_iff]
    refine ⟨hf0, by rw [hsum0]; exact fun _ ↦ Nat.zero_le _, fun i ↦ ?_,
      fun p hp ↦ by simp [ht0] at hp⟩
    fin_cases i
    rw [hsum0, tsub_zero, spdeCoordB_def]
    simp [f, β]
  have hadj : spdeForestAdjOp Unit 𝕜 f (monomial β.1 1) = monomial q.1 1 := by
    rw [spdeForestAdjOp_def, LinearMap.comp_apply, spdeForestK_mkSpdeForest, ht0,
      spdeDerivAdjOfTrees_zero, spdePartialAdjPow_single, Function.iterate_one,
      spdePartialAdj_monomial]
    have hfilt : β.1.support.filter (fun y ↦ 0 < y.2.1 0) = {((), (Pi.single 0 1, 0))} := by
      ext y
      simp only [β, Finsupp.support_single _ one_ne_zero, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; simp⟩⟩
    rw [hfilt, Finset.sum_singleton, elementaryShiftAdjoint_monomial,
      ite_eq_left_iff.mpr fun h ↦ (h (by simp [β])).elim]
    have hsub_u : (Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) - Pi.single 0 1 = 0 := by
      ext i; fin_cases i; simp
    have hsub_β : β.1 - Finsupp.single ((), (Pi.single 0 1, (0 : (Fin 1 → ℕ) →₀ ℕ))) 1 +
        Finsupp.single ((), ((0 : Fin 1 → ℕ), (0 : (Fin 1 → ℕ) →₀ ℕ))) 1 = q.1 := by
      simp [β, q]
    rw [hsub_u, hsub_β]
    simp [q]
  have hsym_q : spdeSym q.1 = 1 := by
    simp [q, spdeSym_single, wordSym_def, multiFactorial_def]
  have hstar : spdeStarTwoPair (R := 𝕜) f (monomial q.1 1) β = 1 := by
    rw [spdeStarTwoPair_populated, spdePair_spdeStarTwo_monomial,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hsum0]; exact fun _ ↦ Nat.zero_le _) h),
      hsum0, tsub_zero, spdeSym_zero, Nat.cast_one, one_mul, spdePair_spdeForestDerivOp_eq,
      hadj, spdePair_monomial, ite_eq_left_iff.mpr (absurd rfl), hsym_q, Nat.cast_one, mul_one,
      mul_one]
  have hSN : ∀ p ∈ (spdeForestTrees f).support, p.2 ∈ (∅ : Finset (Fin 1 → ℕ)) :=
    fun p hp ↦ by simp [ht0] at hp
  have hbox : spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial q.1 1)
      (spdeLotBox (𝕜 := 𝕜) β ∅) = 1 := by
    rw [spdeTensorPair_spdeLotBox_starTwoPair hSN, hstar]
  have hboxAlt : spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial q.1 1)
      (spdeLotBoxAlt (𝕜 := 𝕜) β ∅) = 1 := by
    rw [← spdeLotBox_eq_spdeLotBoxAlt, hbox]
  exact ⟨hf0, ht0, hadm, hstar, hbox, hboxAlt⟩

/-- Positive witness for the pure spatial-derivative (`r = 0, k = [0, 1]`) sector of Example
`\label{SPDE_1}`: with `f = ∂^{[0,1]}` and `γ = z_{b_0}^2 z_{[1,0]} z_{[0,1]^2}`, both
`spdeLotCoeff` and `spdeLotCoeffAlt` equal `1`, and the tensor pairing against `spdeLotBox`
equals `(spdeForestSym f : 𝕜) * (spdeSym γ.1 : 𝕜) ≠ 0`. -/
theorem spdeLotBox_exSpde1_purePartial_witness {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let w₁ : CanonWord 1 := (![1, 0], 0)
    let w₂ : CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w₃ : CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
    let w_mm : CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    let β_pop : SpdePopulated Unit 1 :=
      ⟨2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₃) 1,
        by
          have hn : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
          have hm : (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 := by ext i; fin_cases i <;> rfl
          simpa only [w₁, w₂, w₃, hn, hm] using isSpdePopulated_exSpde1 ()⟩
    let f : SpdeForestVar Unit 1 →₀ ℕ := mkSpdeForest ![0, 1] 0
    let γ_vec : (Unit × CanonWord 1) →₀ ℕ :=
      2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w_mm) 1
    let hγ_pop : IsSpdePopulated γ_vec := by
      have h1 : canonLength w₁ = 0 := by simp [w₁, canonLength_eq_degree]
      have h2 : canonLength w₂ = 1 := by simp [w₂, canonLength_eq_degree]
      have hm : canonLength w_mm = 2 := by
        simp [w_mm, canonLength_eq_degree, Finsupp.smul_single]
      simp [γ_vec, isSpdePopulated_iff, Finsupp.smul_single, h1, h2, hm]
    let γ : SpdePopulated Unit 1 := ⟨γ_vec, hγ_pop⟩
    f ≠ 0 ∧
      spdeForestTrees f = 0 ∧
      f ∈ spdeAdmissibleForests β_pop.1 ∅ ∧
      spdeLotCoeff (L := Unit) (𝕜 := 𝕜) f γ β_pop = 1 ∧
      spdeLotCoeffAlt (L := Unit) (𝕜 := 𝕜) f γ β_pop = 1 ∧
      spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ.1 1) (spdeLotBox (𝕜 := 𝕜) β_pop ∅) =
        (spdeForestSym f : 𝕜) * (spdeSym γ.1 : 𝕜) ∧
      spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ.1 1) (spdeLotBox (𝕜 := 𝕜) β_pop ∅) ≠
        0 := by
  classical
  intro w₁ w₂ w₃ w_mm β_pop f γ_vec hγ_pop γ
  have hf0 : f ≠ 0 := fun h ↦ by
    have := congrArg (fun g ↦ spdeForestK g 1) h
    simp [f] at this
  have ht0 : spdeForestTrees f = 0 := spdeForestTrees_mkSpdeForest _ _
  have hsum0 : spdeForestSum f = 0 := by simp [spdeForestSum_def, ht0]
  have hle0 : spdeForestSum f ≤ β_pop.1 := by rw [hsum0]; exact fun _ ↦ Nat.zero_le _
  obtain ⟨_, h13, h23⟩ := ex1W_ne
  have hx13 : ((), ex1W1) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h13
  have hx23 : ((), ex1W2) ≠ ((), ex1W3) := (Prod.mk_right_injective ()).ne h23
  have h1m : ((), ex1W1) ≠ ((), ex1WMm) := by
    have ⟨hl1, _, _, hlmm⟩ := ex1_canonLengths
    intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
    rw [hl1, hlmm] at this; omega
  have h2m : ((), ex1W2) ≠ ((), ex1WMm) := by
    have ⟨_, hl2, _, hlmm⟩ := ex1_canonLengths
    intro h; have := congrArg (fun x : Unit × CanonWord 1 ↦ canonLength x.2) h
    rw [hl2, hlmm] at this; omega
  have hadm : f ∈ spdeAdmissibleForests β_pop.1 ∅ := by
    rw [mem_spdeAdmissibleForests_iff]
    refine ⟨hf0, hle0, fun i ↦ ?_, fun p hp ↦ by simp [ht0] at hp⟩
    rw [hsum0, tsub_zero]
    fin_cases i
    · simp [f]
    · have hle3 : Finsupp.single ((), ex1W3) 1 ≤ β_pop.1 := fun y ↦ by
        change (Finsupp.single ((), ex1W3) 1) y ≤ ex1BetaVec y
        simp only [ex1BetaVec, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
        split_ifs <;> omega
      have hcb3 : (1 : ℕ) ≤ spdeCoordB 1 (Finsupp.single ((), ex1W3) 1) := by
        rw [spdeCoordB_def]; simp [ex1W3]
      have hmon : spdeCoordB 1 (Finsupp.single ((), ex1W3) 1) ≤ spdeCoordB 1 β_pop.1 := by
        rw [← add_tsub_cancel_of_le hle3]
        simp only [spdeCoordB_def]
        rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
        exact Nat.le_add_right _ _
      simpa [f] using hcb3.trans hmon
  have hext : spdeForestExtSym f = 1 := by
    rw [spdeForestExtSym_mkSpdeForest]; simp [multiFactorial_def, Fin.prod_univ_two]
  have hfsym : spdeForestSym f = 1 := by
    rw [spdeForestSym_def, hext, hsum0, spdeSym_zero, mul_one]
  have hadj : spdeForestAdjOp Unit 𝕜 f (monomial (β_pop.1 - spdeForestSum f) 1) =
      monomial γ.1 1 := by
    rw [hsum0, tsub_zero, spdeForestAdjOp_def, LinearMap.comp_apply, spdeForestK_mkSpdeForest,
      ht0, spdeDerivAdjOfTrees_zero]
    change spdePartialAdjPow Unit 𝕜 ![0, 1] (monomial ex1BetaVec 1) = monomial γ.1 1
    rw [show (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 by ext i; fin_cases i <;> rfl,
      spdePartialAdjPow_single, Function.iterate_one, spdePartialAdj_monomial]
    have hsupp : ex1BetaVec.support = {((), ex1W1), ((), ex1W2), ((), ex1W3)} := by
      ext x
      simp only [ex1BetaVec, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton, ne_eq]
      constructor
      · intro hx; by_contra hnot; simp only [not_or] at hnot
        exact hx (by simp [Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2])
      · rintro (rfl | rfl | rfl) <;> simp only [↓reduceIte, smul_eq_mul] <;> omega
    have hfilt : ex1BetaVec.support.filter (fun y ↦ 0 < y.2.1 1) = {((), ex1W3)} := by
      rw [hsupp]; ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hy, hp⟩ ↦ by
          rcases hy with rfl | rfl | rfl <;> first | rfl | simp [ex1W1, ex1W2] at hp,
        by rintro rfl; exact ⟨Or.inr (Or.inr rfl), by decide⟩⟩
    rw [hfilt, Finset.sum_singleton, elementaryShiftAdjoint_monomial,
      ite_eq_left_iff.mpr fun h ↦ (h (by simp [ex1BetaVec, hx13.symm, hx23.symm])).elim,
      show (ex1W3.1 - Pi.single 1 1, ex1W3.2) = ex1WMm from
        Prod.ext (by ext i; fin_cases i <;> rfl) rfl,
      show ex1BetaVec - Finsupp.single ((), ex1W3) 1 + Finsupp.single ((), ex1WMm) 1 = γ.1 by
        change ex1BetaVec - Finsupp.single ((), ex1W3) 1 + Finsupp.single ((), ex1WMm) 1 =
          2 • Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
            Finsupp.single ((), ex1WMm) 1
        simp only [ex1BetaVec, add_tsub_cancel_right],
      show γ.1 ((), ex1WMm) = 1 by
        change (2 • Finsupp.single ((), ex1W1) 1 + Finsupp.single ((), ex1W2) 1 +
          Finsupp.single ((), ex1WMm) 1 : (Unit × CanonWord 1) →₀ ℕ) ((), ex1WMm) = 1
        simp [h1m.symm, h2m.symm],
      show ex1W3.1 1 = 1 from rfl]
    norm_num
  have hcoeff_alt : spdeLotCoeffAlt (L := Unit) (𝕜 := 𝕜) f γ β_pop = 1 := by
    rw [spdeLotCoeffAlt_def, hext, Nat.cast_one, div_one, one_mul, hadj, coeff_monomial,
      ite_eq_left_iff.mpr (absurd rfl)]
  have hcoeff : spdeLotCoeff (L := Unit) (𝕜 := 𝕜) f γ β_pop = 1 :=
    (spdeLotCoeff_eq_spdeLotCoeffAlt γ β_pop hle0).trans hcoeff_alt
  have hSN : ∀ p ∈ (spdeForestTrees f).support, p.2 ∈ (∅ : Finset (Fin 2 → ℕ)) :=
    fun p hp ↦ by simp [ht0] at hp
  have hpair : spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ.1 1)
      (spdeLotBox (𝕜 := 𝕜) β_pop ∅) = (spdeForestSym f : 𝕜) * (spdeSym γ.1 : 𝕜) := by
    rw [spdeTensorPair_spdeLotBox_starTwoPair hSN, spdeStarTwoPair_populated,
      spdePair_spdeStarTwo_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hle0 h),
      spdePair_spdeForestDerivOp_eq, hadj, hsum0, spdeSym_zero, Nat.cast_one, one_mul,
      spdePair_monomial, ite_eq_left_iff.mpr (absurd rfl), mul_one, mul_one,
      hfsym, Nat.cast_one, one_mul]
  have hpair_ne : spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ.1 1)
      (spdeLotBox (𝕜 := 𝕜) β_pop ∅) ≠ 0 := by
    rw [hpair]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (spdeForestSym_ne_zero f))
      (Nat.cast_ne_zero.mpr (spdeSym_ne_zero γ.1))
  exact ⟨hf0, ht0, hadm, hcoeff, hcoeff_alt, hpair, hpair_ne⟩

end SpdeOneExample

end Papers.arxiv_2405_11314.Spde
