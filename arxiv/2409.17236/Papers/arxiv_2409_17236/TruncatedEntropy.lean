module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Azodi, Benjamin Lienhard, Herschel
   A. Rabitz, "Measuring Entanglement by Exploiting its Anti-symmetric Nature", arXiv:2409.17236
   (v1), https://arxiv.org/abs/2409.17236v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17236.SymmetricMeasures

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Factorial Decay and Truncated Entanglement Entropy `S_r`

This module formalizes the factorial decay bounds `e_i ≤ 1 / i!` (strict for `i ≥ 2`) for
elementary symmetric polynomials and collective higher-order squared volumes `|v_i|^2`, the
`r`-th-order truncated entanglement entropy series `S_r` (`Eq.`), exact equality
`S_n = S_vN` (and `S_r = S_vN` whenever `|v_l|^2 = 0` for `l > r`), `S_1 = 0`, closed-form
evaluation for real-root `e_2 = a * (1 - a)`, and unconditional convergence (`Summable`) of `S_2`.

## Main declarations

- `esymm_le_inv_factorial`, `esymm_lt_inv_factorial`,
  `higherOrderVolumeSq_le_inv_factorial`, `higherOrderVolumeSq_lt_inv_factorial`:
  factorial decay bounds on elementary symmetric polynomials and higher-order volumes.
- `waringTailTuples`, `truncatedEntropyTerm`, `truncatedEntropy`: `r`-th-order truncated
  entanglement entropy series `S_r`.
- `truncatedEntropy_one_eq_zero`, `truncatedEntropyTerm_eq_vonNeumannWaringTerm`,
  `hasSum_truncatedEntropy_card`, `truncatedEntropy_card_eq_vonNeumannEntropy`,
  `truncatedEntropy_eq_vonNeumannEntropy_of_vanish_above`: exact identities `S_1 = 0`,
  `S_n = S_vN`, and effective-rank truncation `S_r = S_vN`.
- `hasSum_truncatedEntropy_two_of_eq_mul_one_sub`,
  `truncatedEntropy_two_eq_of_eq_mul_one_sub`,
  `summable_truncatedEntropyTerm_two_of_lt_one`, `summable_truncatedEntropyTerm_two`:
  closed-form evaluation for `e 2 = a * (1 - a)` and convergence of `S_2`.

## Source correspondence

- `MainV3.tex` (`arXiv:2409.17236v1`, lines 383–393):
  - Eq. (, lines 387–392): `waringTailTuples`, `truncatedEntropyTerm`,
    `truncatedEntropy`, `truncatedEntropy_one_eq_zero`,
    `truncatedEntropyTerm_eq_vonNeumannWaringTerm`, `hasSum_truncatedEntropy_card`,
    `truncatedEntropy_card_eq_vonNeumannEntropy`,
    `truncatedEntropy_eq_vonNeumannEntropy_of_vanish_above`,
    `hasSum_truncatedEntropy_two_of_eq_mul_one_sub`,
    `truncatedEntropy_two_eq_of_eq_mul_one_sub`,
    `summable_truncatedEntropyTerm_two_of_lt_one`, `summable_truncatedEntropyTerm_two`.
  - Line 392 (factorial decay of `e_i`): `esymm_le_inv_factorial`,
    `esymm_lt_inv_factorial`, `higherOrderVolumeSq_le_inv_factorial`,
    `higherOrderVolumeSq_lt_inv_factorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17236

open scoped InnerProductSpace ComplexOrder TensorProduct Matrix

/-! ### Factorial Decay Bounds on ESPs and Higher-Order Volumes -/

section FactorialDecay

open scoped Nat

private lemma factorial_mul_esymm_eq_sum_embedding {MIdx : Type*} [Fintype MIdx]
    (lam : MIdx → ℝ) (i : ℕ) :
    (i.factorial : ℝ) * (Finset.univ.val.map lam).esymm i =
      ∑ a : Fin i ↪ MIdx, ∏ k : Fin i, lam (a k) := by
  classical
  rw [Finset.esymm_map_val]
  symm
  have hmap : ∀ a ∈ (Finset.univ : Finset (Fin i ↪ MIdx)),
      Finset.univ.image (a : Fin i → MIdx) ∈ Finset.univ.powersetCard i := fun a _ ↦
    Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ a.injective, Finset.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (f := fun a : Fin i ↪ MIdx ↦ ∏ k : Fin i, lam (a k))
    (g := fun a : Fin i ↪ MIdx ↦ Finset.univ.image (a : Fin i → MIdx)) hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hconst : ∀ a ∈ (Finset.univ : Finset (Fin i ↪ MIdx)).filter
      (fun a : Fin i ↪ MIdx ↦ Finset.univ.image (a : Fin i → MIdx) = s),
      ∏ k : Fin i, lam (a k) = ∏ x ∈ s, lam x := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [← ha.2, Finset.prod_image fun k₁ _ k₂ _ h ↦ a.injective h]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_s : s.card = i := (Finset.mem_powersetCard.mp hs).2
  let e₀ : {a : Fin i ↪ MIdx // Finset.univ.image (a : Fin i → MIdx) = s} ≃ (Fin i ≃ s) :=
    { toFun := fun a ↦ Equiv.ofBijective
        (fun k ↦ ⟨a.1 k, Eq.mp (congrArg (a.1 k ∈ ·) a.2)
          (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩)
        ⟨fun k₁ k₂ h ↦ a.1.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
          rw [← a.2, Finset.mem_image] at hx
          rcases hx with ⟨k, _, rfl⟩
          exact ⟨k, rfl⟩⟩
      invFun := fun e ↦ ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, true_and]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩
      left_inv := fun a ↦ Subtype.ext (Function.Embedding.ext fun k ↦ rfl)
      right_inv := fun e ↦ Equiv.ext fun k ↦ Subtype.ext rfl }
  have hcard_eq :
      ((Finset.univ : Finset (Fin i ↪ MIdx)).filter
          (fun a : Fin i ↪ MIdx ↦ Finset.univ.image (a : Fin i → MIdx) = s)).card =
        Fintype.card {a : Fin i ↪ MIdx // Finset.univ.image (a : Fin i → MIdx) = s} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hs_equiv : Fin i ≃ s := Fintype.equivOfCardEq (by simp [hcard_s])
  have hperm : Fintype.card (Fin i ≃ s) = i.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin i)) hs_equiv.symm),
      Fintype.card_perm, Fintype.card_fin]
  rw [hcard_eq, Fintype.card_congr e₀, hperm]

private lemma sum_embedding_le_one {MIdx : Type*} [Fintype MIdx] {lam : MIdx → ℝ}
    (h0 : ∀ j, 0 ≤ lam j) (h1 : ∑ j, lam j = 1) (i : ℕ) :
    ∑ a : Fin i ↪ MIdx, ∏ k : Fin i, lam (a k) ≤ 1 := by
  classical
  have hpow : (∑ j : MIdx, lam j) ^ i = ∑ f : Fin i → MIdx, ∏ k : Fin i, lam (f k) := by
    rw [Finset.sum_pow']
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
  rw [h1, one_pow] at hpow
  rw [hpow]
  have hinj : Function.Injective (fun a : Fin i ↪ MIdx ↦ (a : Fin i → MIdx)) :=
    DFunLike.coe_injective
  rw [← Finset.sum_image (f := fun f : Fin i → MIdx ↦ ∏ k : Fin i, lam (f k))
    (fun a₁ _ a₂ _ h ↦ hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun f _ _ ↦ Finset.prod_nonneg fun k _ ↦ h0 (f k)

/-- For any probability vector `lam : MIdx → ℝ` (`lam j ≥ 0`, `∑ j, lam j = 1`), the `i`-th
elementary symmetric polynomial satisfies `e_i(lam) ≤ 1 / i!`. -/
theorem esymm_le_inv_factorial {MIdx : Type*} [Fintype MIdx] {lam : MIdx → ℝ}
    (h0 : ∀ j, 0 ≤ lam j) (h1 : ∑ j, lam j = 1) (i : ℕ) :
    (Finset.univ.val.map lam).esymm i ≤ (i.factorial : ℝ)⁻¹ := by
  have hfac : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hle : (i.factorial : ℝ) * (Finset.univ.val.map lam).esymm i ≤ 1 := by
    rw [factorial_mul_esymm_eq_sum_embedding lam i]
    exact sum_embedding_le_one h0 h1 i
  rw [← one_div, le_div_iff₀ hfac]
  simpa [mul_comm] using hle

/-- For any probability vector `lam : MIdx → ℝ` and any `2 ≤ i`, the `i`-th elementary symmetric
polynomial satisfies the strict bound `e_i(lam) < 1 / i!`. -/
theorem esymm_lt_inv_factorial {MIdx : Type*} [Fintype MIdx] {lam : MIdx → ℝ}
    (h0 : ∀ j, 0 ≤ lam j) (h1 : ∑ j, lam j = 1) {i : ℕ} (hi : 2 ≤ i) :
    (Finset.univ.val.map lam).esymm i < (i.factorial : ℝ)⁻¹ := by
  classical
  have hex : ∃ j₀ : MIdx, 0 < lam j₀ := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ j : MIdx, lam j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (h0 j)
    linarith
  rcases hex with ⟨j₀, hj₀⟩
  let f₀ : Fin i → MIdx := fun _ ↦ j₀
  let img : Finset (Fin i → MIdx) :=
    (Finset.univ : Finset (Fin i ↪ MIdx)).image (fun a : Fin i ↪ MIdx ↦ (a : Fin i → MIdx))
  have hf₀_not : f₀ ∉ img := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    have h01 : (⟨0, by omega⟩ : Fin i) ≠ ⟨1, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
    apply h01
    apply a.injective
    have e0 := congrFun ha ⟨0, by omega⟩
    have e1 := congrFun ha ⟨1, by omega⟩
    dsimp [f₀] at e0 e1
    exact e0.trans e1.symm
  have hsub : img ⊆ Finset.univ.erase f₀ := fun f hf ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hf₀_not (heq ▸ hf), Finset.mem_univ f⟩
  have hpow : (∑ j : MIdx, lam j) ^ i = ∑ f : Fin i → MIdx, ∏ k : Fin i, lam (f k) := by
    rw [Finset.sum_pow']
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
  rw [h1, one_pow] at hpow
  have hterm_pos : 0 < ∏ k : Fin i, lam (f₀ k) :=
    Finset.prod_pos fun k _ ↦ hj₀
  have hlt : (i.factorial : ℝ) * (Finset.univ.val.map lam).esymm i < 1 := by
    rw [factorial_mul_esymm_eq_sum_embedding lam i, hpow,
      ← Finset.sum_image (f := fun f : Fin i → MIdx ↦ ∏ k : Fin i, lam (f k))
        (fun a₁ _ a₂ _ h ↦ DFunLike.coe_injective h),
      ← Finset.add_sum_erase Finset.univ (fun f : Fin i → MIdx ↦ ∏ k : Fin i, lam (f k))
        (Finset.mem_univ f₀)]
    have hle : ∑ f ∈ img, ∏ k : Fin i, lam (f k) ≤
        ∑ f ∈ Finset.univ.erase f₀, ∏ k : Fin i, lam (f k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun f _ _ ↦ Finset.prod_nonneg fun k _ ↦ h0 (f k)
    linarith
  have hfac : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  rw [← one_div, lt_div_iff₀ hfac]
  simpa [mul_comm] using hlt

/-- For any normalized bipartite pure state `ψ`, the `i`-th higher-order squared volume satisfies
`|v_i|^2 ≤ 1 / i!`. -/
theorem higherOrderVolumeSq_le_inv_factorial
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) (i : ℕ) :
    higherOrderVolumeSq bM ψ i ≤ (i.factorial : ℝ)⁻¹ := by
  have hdm := isDensityMatrix_reducedDensityMatrix bM bR hψ
  rw [higherOrderVolumeSq_eq_esymm bM bR ψ i]
  have htr : ∑ j : MIdx, hdm.isHermitian.eigenvalues j = 1 := by
    have h := congrArg RCLike.re hdm.isHermitian.trace_eq_sum_eigenvalues
    rw [hdm.re_trace, map_sum] at h
    simpa only [RCLike.ofReal_re] using h.symm
  exact esymm_le_inv_factorial (fun j ↦ hdm.posSemidef.eigenvalues_nonneg j) htr i

/-- For any normalized bipartite pure state `ψ` and any order `2 ≤ i`, the `i`-th higher-order
squared volume satisfies the strict decay bound `|v_i|^2 < 1 / i!`. -/
theorem higherOrderVolumeSq_lt_inv_factorial
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) {i : ℕ} (hi : 2 ≤ i) :
    higherOrderVolumeSq bM ψ i < (i.factorial : ℝ)⁻¹ := by
  have hdm := isDensityMatrix_reducedDensityMatrix bM bR hψ
  rw [higherOrderVolumeSq_eq_esymm bM bR ψ i]
  have htr : ∑ j : MIdx, hdm.isHermitian.eigenvalues j = 1 := by
    have h := congrArg RCLike.re hdm.isHermitian.trace_eq_sum_eigenvalues
    rw [hdm.re_trace, map_sum] at h
    simpa only [RCLike.ofReal_re] using h.symm
  exact esymm_lt_inv_factorial (fun j ↦ hdm.posSemidef.eigenvalues_nonneg j) htr hi

end FactorialDecay

/-! ### Truncated Entanglement Entropy `S_r`, `S_n = S_vN`, and Convergence at `r = 2` -/

section TruncatedEntropy

open scoped Nat

/-- The finite set of tail partition multiplicity tuples `p : ℕ →₀ ℕ` supported in `Icc 2 r`
satisfying `0 < ∑ l ∈ Icc 2 r, l * p l ≤ B`. -/
noncomputable def waringTailTuples (r B : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin (r - 1) ↦ Finset.range (B + 1)).image
    (fun f ↦ ∑ i : Fin (r - 1), Finsupp.single (i.1 + 2) (f i))).filter
    (fun p ↦ 0 < ∑ l ∈ Finset.Icc 2 r, l * p l ∧ ∑ l ∈ Finset.Icc 2 r, l * p l ≤ B)

/-- Definitional unfolding of `waringTailTuples`. -/
theorem waringTailTuples_def (r B : ℕ) :
    waringTailTuples r B =
      ((Fintype.piFinset fun _ : Fin (r - 1) ↦ Finset.range (B + 1)).image
        (fun f ↦ ∑ i : Fin (r - 1), Finsupp.single (i.1 + 2) (f i))).filter
        (fun p ↦ 0 < ∑ l ∈ Finset.Icc 2 r, l * p l ∧ ∑ l ∈ Finset.Icc 2 r, l * p l ≤ B) := by
  rfl

private lemma sum_finsupp_single_shift2_apply {r : ℕ} (f : Fin (r - 1) → ℕ) (l : ℕ) :
    (∑ i : Fin (r - 1), Finsupp.single (i.1 + 2) (f i)) l =
      if h : 2 ≤ l ∧ l ≤ r then f ⟨l - 2, by omega⟩ else 0 := by
  classical
  have haux : ∀ (s : Finset (Fin (r - 1))) (g : Fin (r - 1) → ℕ),
      (∑ i ∈ s, Finsupp.single (i.1 + 2) (g i)) l =
        ∑ i ∈ s, (Finsupp.single (i.1 + 2) (g i)) l := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [haux]
  split_ifs with hl
  · have hi : ∀ i : Fin (r - 1),
        (Finsupp.single (i.1 + 2) (f i)) l =
          if i = ⟨l - 2, by omega⟩ then f ⟨l - 2, by omega⟩ else 0 := by
      intro i
      rw [Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exfalso; apply h2; ext; dsimp; omega
      · exfalso; apply h1; have := congrArg Fin.val h2; dsimp at this; omega
      · rfl
    simp [hi]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right_iff]
    intro heq
    exfalso
    apply hl
    have hi := i.isLt
    omega

/-- Membership characterization for `waringTailTuples`. -/
@[simp, grind =]
theorem mem_waringTailTuples {r B : ℕ} {p : ℕ →₀ ℕ} :
    p ∈ waringTailTuples r B ↔
      p.support ⊆ Finset.Icc 2 r ∧
        0 < ∑ l ∈ Finset.Icc 2 r, l * p l ∧
        ∑ l ∈ Finset.Icc 2 r, l * p l ≤ B := by
  rw [waringTailTuples_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hpos, hle⟩
    refine ⟨?_, hpos, hle⟩
    intro l hl
    rw [Finsupp.mem_support_iff, sum_finsupp_single_shift2_apply] at hl
    split_ifs at hl with h
    · exact Finset.mem_Icc.mpr h
    · exact (hl rfl).elim
  · rintro ⟨hsupp, hpos, hle⟩
    refine ⟨⟨fun i ↦ p (i.1 + 2), ?_, ?_⟩, hpos, hle⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hi : i.1 + 2 ∈ Finset.Icc 2 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hterm : (i.1 + 2) * p (i.1 + 2) ≤ ∑ l ∈ Finset.Icc 2 r, l * p l :=
        Finset.single_le_sum (f := fun l ↦ l * p l) (fun _ _ ↦ Nat.zero_le _) hi
      nlinarith [show 2 ≤ i.1 + 2 by omega]
    · ext l
      rw [sum_finsupp_single_shift2_apply]
      split_ifs with hl
      · exact congrArg p (by dsimp; omega)
      · by_contra hne
        exact hl (Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr (Ne.symm hne))))

/-- The `m`-th summand of the `r`-th-order truncated entanglement entropy series `S_r`. -/
noncomputable def truncatedEntropyTerm (e : ℕ → ℝ) (r m : ℕ) : ℝ :=
  if m = 0 then 0
  else
    -(m : ℝ)⁻¹ * ∑ p ∈ waringTailTuples r (m + 1),
      (-1 : ℝ) ^ (∑ l ∈ Finset.Icc 2 r, (l - 1) * p l) *
        (∏ l ∈ Finset.Icc 2 r, e l ^ p l / ((p l)! : ℝ)) *
        ∑ k ∈ Finset.Icc (∑ l ∈ Finset.Icc 2 r, l * p l) (m + 1),
          (k : ℝ) * (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) *
            (((k - 1 - ∑ l ∈ Finset.Icc 2 r, (l - 1) * p l)! : ℝ) /
              ((k - ∑ l ∈ Finset.Icc 2 r, l * p l)! : ℝ))

/-- Definitional unfolding of `truncatedEntropyTerm`. -/
theorem truncatedEntropyTerm_def (e : ℕ → ℝ) (r m : ℕ) :
    truncatedEntropyTerm e r m =
      if m = 0 then 0
      else
        -(m : ℝ)⁻¹ * ∑ p ∈ waringTailTuples r (m + 1),
          (-1 : ℝ) ^ (∑ l ∈ Finset.Icc 2 r, (l - 1) * p l) *
            (∏ l ∈ Finset.Icc 2 r, e l ^ p l / ((p l)! : ℝ)) *
            ∑ k ∈ Finset.Icc (∑ l ∈ Finset.Icc 2 r, l * p l) (m + 1),
              (k : ℝ) * (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) *
                (((k - 1 - ∑ l ∈ Finset.Icc 2 r, (l - 1) * p l)! : ℝ) /
                  ((k - ∑ l ∈ Finset.Icc 2 r, l * p l)! : ℝ)) := by
  rfl

/-- At `m = 0`, `truncatedEntropyTerm` vanishes. -/
@[simp]
theorem truncatedEntropyTerm_zero (e : ℕ → ℝ) (r : ℕ) :
    truncatedEntropyTerm e r 0 = 0 := by
  rw [truncatedEntropyTerm_def, ite_eq_left rfl]

/-- Formula for `truncatedEntropyTerm` at positive indices `1 ≤ m`. -/
theorem truncatedEntropyTerm_of_pos (e : ℕ → ℝ) (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    truncatedEntropyTerm e r m =
      -(m : ℝ)⁻¹ * ∑ p ∈ waringTailTuples r (m + 1),
        (-1 : ℝ) ^ (∑ l ∈ Finset.Icc 2 r, (l - 1) * p l) *
          (∏ l ∈ Finset.Icc 2 r, e l ^ p l / ((p l)! : ℝ)) *
          ∑ k ∈ Finset.Icc (∑ l ∈ Finset.Icc 2 r, l * p l) (m + 1),
            (k : ℝ) * (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) *
              (((k - 1 - ∑ l ∈ Finset.Icc 2 r, (l - 1) * p l)! : ℝ) /
                ((k - ∑ l ∈ Finset.Icc 2 r, l * p l)! : ℝ)) := by
  rw [truncatedEntropyTerm_def, ite_eq_right (by omega)]

/-- The `r`-th-order truncated entanglement entropy `S_r = ∑' m, truncatedEntropyTerm e r m`. -/
noncomputable def truncatedEntropy (e : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑' m : ℕ, truncatedEntropyTerm e r m

/-- Definitional unfolding of `truncatedEntropy`. -/
theorem truncatedEntropy_def (e : ℕ → ℝ) (r : ℕ) :
    truncatedEntropy e r = ∑' m : ℕ, truncatedEntropyTerm e r m := by
  rfl

/-- At order `r ≤ 1`, `waringTailTuples r B` is empty and `truncatedEntropyTerm e r m = 0`. -/
theorem truncatedEntropyTerm_of_le_one (e : ℕ → ℝ) {r : ℕ} (hr : r ≤ 1) (m : ℕ) :
    truncatedEntropyTerm e r m = 0 := by
  by_cases hm : m = 0
  · subst hm; exact truncatedEntropyTerm_zero e r
  rw [truncatedEntropyTerm_of_pos e r (Nat.pos_of_ne_zero hm)]
  have hempty : waringTailTuples r (m + 1) = ∅ := by
    ext p
    simp only [mem_waringTailTuples, Finset.notMem_empty, iff_false]
    rintro ⟨_, hpos, _⟩
    have hIcc : Finset.Icc 2 r = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [hIcc] at hpos
  rw [hempty, Finset.sum_empty, mul_zero]

/-- At truncation order `r = 1`, `S_1 = 0`. -/
theorem truncatedEntropy_one_eq_zero (e : ℕ → ℝ) :
    truncatedEntropy e 1 = 0 := by
  rw [truncatedEntropy_def]
  simp [truncatedEntropyTerm_of_le_one e le_rfl]

private lemma sum_neg_one_pow_choose_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) = 0 := by
  have hshift :
      ∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) =
        -∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Nat.sub_add_cancel hk.1
    · intro j _; exact Nat.add_sub_cancel j 1
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
        ring
      rw [hpow]
      ring
  have hbin : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) =
      ((-1 : ℝ) + 1) ^ m := by
    rw [add_pow]
    simp only [one_pow, mul_one]
  rw [hshift, hbin]
  norm_num [Nat.pos_iff_ne_zero.mp hm]

private lemma waring_icc_eq_insert_one {r : ℕ} (hr : 1 ≤ r) :
    Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
  ext l
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Term-by-term identity: whenever `e 1 = 1`, `n ≤ r`, and `e l = 0` for `n < l`, the `m`-th
summand of `S_r` agrees with the `m`-th summand of the full Waring series of `S_vN`. -/
theorem truncatedEntropyTerm_eq_vonNeumannWaringTerm (e : ℕ → ℝ) {n r : ℕ} (hnr : n ≤ r)
    (he1 : e 1 = 1) (he0 : ∀ l, n < l → e l = 0) (m : ℕ) :
    truncatedEntropyTerm e r m = vonNeumannWaringTerm e n m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  rw [truncatedEntropyTerm_of_pos e r hm1, vonNeumannWaringTerm_of_pos e n hm1]
  congr 1
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hn0 : n = 0 := by omega
    subst hn0
    have htail : waringTailTuples 0 (m + 1) = ∅ := by
      ext p
      simp only [mem_waringTailTuples, Finset.notMem_empty, iff_false]
      rintro ⟨_, hpos, _⟩
      simp at hpos
    have hup : ∀ k ∈ Finset.Icc 1 (m + 1), Finset.waringTuplesUpTo 0 k = ∅ := by
      intro k hk
      ext p
      simp only [Finset.mem_waringTuplesUpTo, Finset.notMem_empty, iff_false]
      rintro ⟨_, hsum⟩
      simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty] at hsum
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      omega
    rw [htail, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hup k hk, Finset.sum_empty, mul_zero]
  have hrhs_r :
      ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) * (m.choose (k - 1) : ℝ) *
        ∑ p ∈ Finset.waringTuplesUpTo n k,
          ((∑ l ∈ Finset.Icc 1 n, p l - 1)! : ℝ) *
            ∏ l ∈ Finset.Icc 1 n, (-e l) ^ p l / ((p l)! : ℝ) =
      ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) * (m.choose (k - 1) : ℝ) *
        ∑ p ∈ Finset.waringTuplesUpTo r k,
          ((∑ l ∈ Finset.Icc 1 r, p l - 1)! : ℝ) *
            ∏ l ∈ Finset.Icc 1 r, (-e l) ^ p l / ((p l)! : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [← sum_waringTuples_eq_sum_waringTuplesUpTo e n k he0,
      ← sum_waringTuples_eq_sum_waringTuplesUpTo e r k (fun l hl ↦ he0 l (lt_of_le_of_lt hnr hl))]
  rw [hrhs_r]
  simp_rw [Finset.mul_sum]
  let S1 := (Finset.Icc 1 (m + 1)).sigma (fun k ↦ Finset.waringTuplesUpTo r k)
  let T : Finset (ℕ →₀ ℕ) := insert 0 (waringTailTuples r (m + 1))
  let S2 := T.sigma (fun p' ↦ Finset.Icc (max 1 (∑ l ∈ Finset.Icc 2 r, l * p' l)) (m + 1))
  have h0_not : (0 : ℕ →₀ ℕ) ∉ waringTailTuples r (m + 1) := by
    simp [mem_waringTailTuples]
  have hS1_eq :
      ∑ k ∈ Finset.Icc 1 (m + 1), ∑ p ∈ Finset.waringTuplesUpTo r k,
          (k : ℝ) * (m.choose (k - 1) : ℝ) *
            (((∑ l ∈ Finset.Icc 1 r, p l - 1)! : ℝ) *
              ∏ l ∈ Finset.Icc 1 r, (-e l) ^ p l / ((p l)! : ℝ)) =
        ∑ y ∈ S2,
          (-1 : ℝ) ^ (∑ l ∈ Finset.Icc 2 r, (l - 1) * y.1 l) *
            (∏ l ∈ Finset.Icc 2 r, e l ^ y.1 l / ((y.1 l)! : ℝ)) *
            ((y.2 : ℝ) * (-1 : ℝ) ^ y.2 * (m.choose (y.2 - 1) : ℝ) *
              (((y.2 - 1 - ∑ l ∈ Finset.Icc 2 r, (l - 1) * y.1 l)! : ℝ) /
                ((y.2 - ∑ l ∈ Finset.Icc 2 r, l * y.1 l)! : ℝ))) := by
    rw [Finset.sum_sigma' (s := Finset.Icc 1 (m + 1))
      (t := fun k ↦ Finset.waringTuplesUpTo r k)]
    symm
    refine Finset.sum_bij'
      (fun y _ ↦ ⟨y.2, y.1 + Finsupp.single 1 (y.2 - ∑ l ∈ Finset.Icc 2 r, l * y.1 l)⟩)
      (fun x _ ↦ ⟨x.2 - Finsupp.single 1 (x.2 1), x.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨p', k⟩ hy
      simp only [S2, T, Finset.mem_sigma, Finset.mem_insert, mem_waringTailTuples,
        Finset.mem_Icc, sup_le_iff] at hy
      rcases hy with ⟨hp', hk_lo, hk_hi⟩
      have hp'_supp : p'.support ⊆ Finset.Icc 2 r := by
        rcases hp' with rfl | htail
        · simp
        · exact htail.1
      have hW_le : ∑ l ∈ Finset.Icc 2 r, l * p' l ≤ k := hk_lo.2
      have h1_not : (1 : ℕ) ∉ Finset.Icc 2 r := by simp
      have hp'_1 : p' 1 = 0 := by
        by_contra hne
        exact h1_not (hp'_supp (Finsupp.mem_support_iff.mpr hne))
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk_lo.1, hk_hi⟩, ?_⟩
      rw [Finset.mem_waringTuplesUpTo]
      constructor
      · intro l hl
        rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hl
        by_cases hl1 : l = 1
        · subst hl1; exact Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hl1 h.symm).elim), add_zero] at hl
          exact Finset.Icc_subset_Icc_left (by omega)
            (hp'_supp (Finsupp.mem_support_iff.mpr hl))
      · dsimp
        rw [waring_icc_eq_insert_one hr1,
          Finset.sum_insert (Finset.mem_Icc.not.mpr (by omega) : 1 ∉ Finset.Icc 2 r),
          one_mul, Finsupp.single_eq_same, hp'_1, zero_add]
        have hsum_eq :
            ∑ l ∈ Finset.Icc 2 r,
                l * (p' l + (Finsupp.single (1 : ℕ) (k - ∑ j ∈ Finset.Icc 2 r, j * p' j)) l) =
              ∑ l ∈ Finset.Icc 2 r, l * p' l := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hl1 : l ≠ 1 := by rw [Finset.mem_Icc] at hl; omega
          rw [Finsupp.single_eq_of_ne hl1, add_zero]
        rw [hsum_eq]
        exact Nat.sub_add_cancel hW_le
    · rintro ⟨k, p⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_waringTuplesUpTo] at hx
      rcases hx with ⟨⟨hk1, hk_hi⟩, hp_supp, hp_sum⟩
      let p' : ℕ →₀ ℕ := p - Finsupp.single 1 (p 1)
      have hp'_supp : p'.support ⊆ Finset.Icc 2 r := by
        intro l hl
        rw [Finsupp.mem_support_iff] at hl
        have hl1 : l ≠ 1 := by
          intro h1; subst h1; simp [p'] at hl
        have hpl : p l ≠ 0 := by
          intro h0; simp [p', h0] at hl
        have hm := Finset.mem_Icc.mp (hp_supp (Finsupp.mem_support_iff.mpr hpl))
        exact Finset.mem_Icc.mpr ⟨by omega, hm.2⟩
      have hp_decomp : ∑ l ∈ Finset.Icc 2 r, l * p' l + p 1 = k := by
        have hp'_eq : ∑ l ∈ Finset.Icc 2 r, l * p' l = ∑ l ∈ Finset.Icc 2 r, l * p l := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hl1 : 1 ≠ l := by rw [Finset.mem_Icc] at hl; omega
          simp [p', hl1]
        rw [hp'_eq, ← hp_sum, waring_icc_eq_insert_one hr1,
          Finset.sum_insert (Finset.mem_Icc.not.mpr (by omega) : 1 ∉ Finset.Icc 2 r), one_mul]
        omega
      have hp'_mem : p' ∈ T := by
        rcases Nat.eq_zero_or_pos (∑ l ∈ Finset.Icc 2 r, l * p' l) with h0 | hpos
        · have hp'0 : p' = 0 := by
            ext l
            by_cases hl : l ∈ Finset.Icc 2 r
            · have hle : l * p' l ≤ 0 :=
                h0 ▸ Finset.single_le_sum (f := fun j ↦ j * p' j) (fun _ _ ↦ Nat.zero_le _) hl
              have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
              have hp'l : p' l = 0 :=
                (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_left (by omega)
              exact hp'l
            · by_contra hne
              exact hl (hp'_supp (Finsupp.mem_support_iff.mpr hne))
          exact Finset.mem_insert.mpr (Or.inl hp'0)
        · exact Finset.mem_insert_of_mem (mem_waringTailTuples.mpr ⟨hp'_supp, hpos, by omega⟩)
      refine Finset.mem_sigma.mpr ⟨hp'_mem, Finset.mem_Icc.mpr ⟨max_le hk1 ?_, hk_hi⟩⟩
      change ∑ l ∈ Finset.Icc 2 r, l * p' l ≤ k
      omega
    · rintro ⟨p', k⟩ hy
      simp only [S2, T, Finset.mem_sigma, Finset.mem_insert, mem_waringTailTuples,
        Finset.mem_Icc, sup_le_iff] at hy
      rcases hy with ⟨hp', _, _⟩
      have hp'_supp : p'.support ⊆ Finset.Icc 2 r := by
        rcases hp' with rfl | htail
        · simp
        · exact htail.1
      have hp'_1 : p' 1 = 0 := by
        by_contra hne
        exact (Finset.mem_Icc.not.mpr (by omega) : 1 ∉ Finset.Icc 2 r)
          (hp'_supp (Finsupp.mem_support_iff.mpr hne))
      refine Sigma.ext ?_ HEq.rfl
      dsimp
      ext l
      by_cases hl1 : l = 1
      · subst hl1; simp [hp'_1]
      · simp [hl1]
    · rintro ⟨k, p⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_waringTuplesUpTo] at hx
      rcases hx with ⟨⟨_, _⟩, _, hp_sum⟩
      have hW_eq : ∑ l ∈ Finset.Icc 2 r,
          l * ((p - Finsupp.single (1 : ℕ) (p 1) : ℕ →₀ ℕ) l) =
          ∑ l ∈ Finset.Icc 2 r, l * p l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl1 : l ≠ 1 := by rw [Finset.mem_Icc] at hl; omega
        rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hl1, Nat.sub_zero]
      have hp1_eq : k - ∑ l ∈ Finset.Icc 2 r,
          l * (p l - (Finsupp.single (1 : ℕ) (p 1) : ℕ →₀ ℕ) l) = p 1 := by
        have hW' : ∑ l ∈ Finset.Icc 2 r,
            l * (p l - (Finsupp.single (1 : ℕ) (p 1) : ℕ →₀ ℕ) l) =
            ∑ l ∈ Finset.Icc 2 r, l * p l := by
          simpa only [Finsupp.coe_tsub, Pi.sub_apply] using hW_eq
        rw [hW', ← hp_sum, waring_icc_eq_insert_one hr1,
          Finset.sum_insert (Finset.mem_Icc.not.mpr (by omega) : 1 ∉ Finset.Icc 2 r), one_mul]
        omega
      refine Sigma.ext rfl (heq_of_eq ?_)
      dsimp
      rw [hp1_eq]
      ext l
      by_cases hl1 : l = 1
      · subst hl1
        rw [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · rw [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_of_ne hl1, Nat.sub_zero, add_zero]
    · rintro ⟨p', k⟩ hy
      simp only [S2, T, Finset.mem_sigma, Finset.mem_insert, mem_waringTailTuples,
        Finset.mem_Icc, sup_le_iff] at hy
      rcases hy with ⟨hp', ⟨hk1, hW_le⟩, _⟩
      have hp'_supp : p'.support ⊆ Finset.Icc 2 r := by
        rcases hp' with rfl | htail
        · simp
        · exact htail.1
      have hp'_1 : p' 1 = 0 := by
        by_contra hne
        exact (Finset.mem_Icc.not.mpr (by omega) : 1 ∉ Finset.Icc 2 r)
          (hp'_supp (Finsupp.mem_support_iff.mpr hne))
      set W := ∑ l ∈ Finset.Icc 2 r, l * p' l
      set D := ∑ l ∈ Finset.Icc 2 r, (l - 1) * p' l
      set S' := ∑ l ∈ Finset.Icc 2 r, p' l
      have hW_split : W = D + S' := by
        dsimp [W, D, S']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
        conv_lhs => arg 1; rw [← Nat.sub_add_cancel (by omega : 1 ≤ l)]
        rw [Nat.add_mul, one_mul]
      have hD_le_k : D ≤ k := by omega
      let p : ℕ →₀ ℕ := p' + Finsupp.single 1 (k - W)
      have hp1 : p 1 = k - W := by simp [p, hp'_1]
      have hpl : ∀ l ∈ Finset.Icc 2 r, p l = p' l := fun l hl ↦ by
        have hl1 : 1 ≠ l := by rw [Finset.mem_Icc] at hl; omega
        simp [p, hl1]
      have hp_sum : ∑ l ∈ Finset.Icc 1 r, p l = k - D := by
        rw [waring_icc_eq_insert_one hr1,
          Finset.sum_insert (Finset.mem_Icc.not.mpr (by omega) : 1 ∉ Finset.Icc 2 r),
          hp1, Finset.sum_congr rfl hpl]
        change k - W + S' = k - D
        omega
      have hprod_eq :
          ∏ l ∈ Finset.Icc 1 r, (-e l) ^ p l / ((p l)! : ℝ) =
            (-1 : ℝ) ^ (k - D) * ((k - W)! : ℝ)⁻¹ *
              ∏ l ∈ Finset.Icc 2 r, e l ^ p' l / ((p' l)! : ℝ) := by
        rw [waring_icc_eq_insert_one hr1,
          Finset.prod_insert (Finset.mem_Icc.not.mpr (by omega) : 1 ∉ Finset.Icc 2 r),
          hp1, he1]
        have hprod_tail :
            ∏ l ∈ Finset.Icc 2 r, (-e l) ^ p l / ((p l)! : ℝ) =
              (-1 : ℝ) ^ S' * ∏ l ∈ Finset.Icc 2 r, e l ^ p' l / ((p' l)! : ℝ) := by
          have h1 : ∏ l ∈ Finset.Icc 2 r, (-e l) ^ p l / ((p l)! : ℝ) =
              ∏ l ∈ Finset.Icc 2 r, (-1 : ℝ) ^ p' l * (e l ^ p' l / ((p' l)! : ℝ)) := by
            refine Finset.prod_congr rfl fun l hl ↦ ?_
            rw [hpl l hl, neg_eq_neg_one_mul, mul_pow, mul_div_assoc]
          rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hprod_tail]
        have hpow_neg : (-1 : ℝ) ^ (k - W) * (-1 : ℝ) ^ S' = (-1 : ℝ) ^ (k - D) := by
          rw [← pow_add, show k - W + S' = k - D by omega]
        calc ((-1 : ℝ) ^ (k - W) / ((k - W)! : ℝ)) *
              ((-1 : ℝ) ^ S' * ∏ l ∈ Finset.Icc 2 r, e l ^ p' l / ((p' l)! : ℝ))
            = ((-1 : ℝ) ^ (k - W) * (-1 : ℝ) ^ S') * ((k - W)! : ℝ)⁻¹ *
                ∏ l ∈ Finset.Icc 2 r, e l ^ p' l / ((p' l)! : ℝ) := by
              rw [div_eq_mul_inv]; ring
          _ = (-1 : ℝ) ^ (k - D) * ((k - W)! : ℝ)⁻¹ *
                ∏ l ∈ Finset.Icc 2 r, e l ^ p' l / ((p' l)! : ℝ) := by rw [hpow_neg]
      have hsign_split : (-1 : ℝ) ^ (k - D) = (-1 : ℝ) ^ D * (-1 : ℝ) ^ k := by
        have hmul : (-1 : ℝ) ^ D * (-1 : ℝ) ^ (k - D) = (-1 : ℝ) ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hD_le_k]
        calc (-1 : ℝ) ^ (k - D) = ((-1 : ℝ) ^ D * (-1 : ℝ) ^ D) * (-1 : ℝ) ^ (k - D) := by
              rw [← mul_pow]; norm_num
          _ = (-1 : ℝ) ^ D * ((-1 : ℝ) ^ D * (-1 : ℝ) ^ (k - D)) := by ring
          _ = (-1 : ℝ) ^ D * (-1 : ℝ) ^ k := by rw [hmul]
      change (-1 : ℝ) ^ D * (∏ l ∈ Finset.Icc 2 r, e l ^ p' l / ((p' l)! : ℝ)) *
            ((k : ℝ) * (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) *
              (((k - 1 - D)! : ℝ) / ((k - W)! : ℝ))) =
          (k : ℝ) * (m.choose (k - 1) : ℝ) *
            (((∑ l ∈ Finset.Icc 1 r, p l - 1)! : ℝ) *
              ∏ l ∈ Finset.Icc 1 r, (-e l) ^ p l / ((p l)! : ℝ))
      rw [hp_sum, hprod_eq, hsign_split, show k - D - 1 = k - 1 - D by omega, div_eq_mul_inv]
      ring
  have hzero_term :
      ∑ k ∈ Finset.Icc (max 1 (∑ l ∈ Finset.Icc 2 r, l * (0 : ℕ →₀ ℕ) l)) (m + 1),
          (-1 : ℝ) ^ (∑ l ∈ Finset.Icc 2 r, (l - 1) * (0 : ℕ →₀ ℕ) l) *
            (∏ l ∈ Finset.Icc 2 r, e l ^ (0 : ℕ →₀ ℕ) l / (((0 : ℕ →₀ ℕ) l)! : ℝ)) *
            ((k : ℝ) * (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) *
              (((k - 1 - ∑ l ∈ Finset.Icc 2 r, (l - 1) * (0 : ℕ →₀ ℕ) l)! : ℝ) /
                ((k - ∑ l ∈ Finset.Icc 2 r, l * (0 : ℕ →₀ ℕ) l)! : ℝ))) = 0 := by
    simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Finset.prod_const_one, mul_one,
      one_mul, Nat.sub_zero]
    rw [show max (1 : ℕ) 0 = 1 by decide]
    have hsimp :
        ∑ k ∈ Finset.Icc 1 (m + 1),
            (k : ℝ) * (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) *
              (((k - 1)! : ℝ) / (k ! : ℝ)) =
          ∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℝ) ^ k * (m.choose (k - 1) : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : ((k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      rw [hfac]
      field_simp [hk_ne, hfac_ne]
    rw [hsimp, sum_neg_one_pow_choose_eq_zero hm1]
  conv_rhs =>
    rw [hS1_eq]
    dsimp only [S2, T]
    rw [Finset.sum_sigma]
    dsimp only
    rw [Finset.sum_insert h0_not, hzero_term, zero_add]
  refine Finset.sum_congr rfl fun p' hp' ↦ ?_
  have hpos : 0 < ∑ l ∈ Finset.Icc 2 r, l * p' l := (mem_waringTailTuples.mp hp').2.1
  rw [max_eq_right (Nat.succ_le_of_lt hpos)]

/-- For a normalized bipartite pure state `ψ`, the `r = card MIdx` truncated entropy series
`truncatedEntropyTerm` sums to `(reducedDensityMatrix bM bR ψ).vonNeumannEntropy`. -/
theorem hasSum_truncatedEntropy_card
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    HasSum
      (fun m : ℕ ↦
        truncatedEntropyTerm (fun l ↦ higherOrderVolumeSq bM ψ l) (Fintype.card MIdx) m)
      (reducedDensityMatrix bM bR ψ).vonNeumannEntropy := by
  refine (hasSum_vonNeumannEntropy_reducedDensityMatrix_volumes bM bR hψ).congr_fun fun m ↦ ?_
  exact truncatedEntropyTerm_eq_vonNeumannWaringTerm (fun l ↦ higherOrderVolumeSq bM ψ l)
    le_rfl (higherOrderVolumeSq_one_of_isNormalizedState bM bR hψ)
    (fun l hl ↦ higherOrderVolumeSq_eq_zero_of_card_lt bM ψ hl) m

/-- Exact identity `S_n = S_vN` when the truncation order `r` equals `n = card MIdx`. -/
theorem truncatedEntropy_card_eq_vonNeumannEntropy
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    truncatedEntropy (fun l ↦ higherOrderVolumeSq bM ψ l) (Fintype.card MIdx) =
      (reducedDensityMatrix bM bR ψ).vonNeumannEntropy :=
  (hasSum_truncatedEntropy_card bM bR hψ).tsum_eq

/-- Exact identity `S_r = S_vN` whenever all higher-order squared volumes `|v_l|²` vanish for
`l > r` (e.g., when the effective Schmidt rank of `ψ` is at most `r`). -/
theorem truncatedEntropy_eq_vonNeumannEntropy_of_vanish_above
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) {r : ℕ}
    (hvan : ∀ l, r < l → higherOrderVolumeSq bM ψ l = 0) :
    truncatedEntropy (fun l ↦ higherOrderVolumeSq bM ψ l) r =
      (reducedDensityMatrix bM bR ψ).vonNeumannEntropy := by
  let n₀ := min r (Fintype.card MIdx)
  have hvan₀ : ∀ l, n₀ < l → higherOrderVolumeSq bM ψ l = 0 := fun l hl ↦ by
    rcases lt_or_ge r (Fintype.card MIdx) with hrc | hcr
    · exact hvan l (by omega)
    · exact higherOrderVolumeSq_eq_zero_of_card_lt bM ψ (by omega)
  have heq_m : ∀ m : ℕ,
      truncatedEntropyTerm (fun l ↦ higherOrderVolumeSq bM ψ l) r m =
        truncatedEntropyTerm (fun l ↦ higherOrderVolumeSq bM ψ l) (Fintype.card MIdx) m := by
    intro m
    rw [truncatedEntropyTerm_eq_vonNeumannWaringTerm _ (min_le_left _ _)
        (higherOrderVolumeSq_one_of_isNormalizedState bM bR hψ) hvan₀ m,
      truncatedEntropyTerm_eq_vonNeumannWaringTerm _ (min_le_right _ _)
        (higherOrderVolumeSq_one_of_isNormalizedState bM bR hψ) hvan₀ m]
  rw [truncatedEntropy_def, tsum_congr heq_m]
  exact truncatedEntropy_card_eq_vonNeumannEntropy bM bR hψ

private lemma truncatedEntropyTerm_two_congr (e e' : ℕ → ℝ) (he2 : e 2 = e' 2) (m : ℕ) :
    truncatedEntropyTerm e 2 m = truncatedEntropyTerm e' 2 m := by
  by_cases hm : m = 0
  · simp [hm]
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  rw [truncatedEntropyTerm_of_pos e 2 hm1, truncatedEntropyTerm_of_pos e' 2 hm1]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2
  simp [Finset.Icc_self, he2]

/-- Closed-form `HasSum` for `S_2` when `e 2 = a * (1 - a)` with `0 ≤ a ≤ 1`:
`S_2 = -a ln a - (1 - a) ln (1 - a)`. -/
theorem hasSum_truncatedEntropy_two_of_eq_mul_one_sub (e : ℕ → ℝ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (he2 : e 2 = a * (1 - a)) :
    HasSum (fun m : ℕ ↦ truncatedEntropyTerm e 2 m)
      (Real.negMulLog a + Real.negMulLog (1 - a)) := by
  have hs := (hasSum_negMulLog_of_mem_Icc ha0 ha1).add
    (hasSum_negMulLog_of_mem_Icc (sub_nonneg.mpr ha1) (by linarith))
  let x : Fin 2 → ℝ := ![a, 1 - a]
  have huniv2 : (Finset.univ : Finset (Fin 2)).val = (0 ::ₘ {1} : Multiset (Fin 2)) := by decide
  have hes1 : (Finset.univ.val.map x).esymm 1 = 1 := by
    rw [huniv2, Multiset.map_cons, Multiset.map_singleton]
    simp [x]
  have hes2 : (Finset.univ.val.map x).esymm 2 = e 2 := by
    rw [huniv2, Multiset.map_cons, Multiset.map_singleton]
    simp [x, he2]
  let e' : ℕ → ℝ := fun l ↦ if l = 1 then 1 else if l = 2 then e 2 else 0
  refine hs.congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  rw [truncatedEntropyTerm_two_congr e e' rfl m,
    truncatedEntropyTerm_eq_vonNeumannWaringTerm e' le_rfl (by simp [e'])
      (fun l hl ↦ by simp [e', show l ≠ 1 by omega, show l ≠ 2 by omega]) m,
    vonNeumannWaringTerm_of_pos e' 2 hm1, ite_eq_right hm, ite_eq_right hm]
  have hsum2 :
      ∑ j : Fin 2, x j * (1 - x j) ^ m = a * (1 - a) ^ m + (1 - a) * (1 - (1 - a)) ^ m := by
    rw [Fin.sum_univ_two]
    simp [x]
  have hW : (m : ℝ)⁻¹ * a * (1 - a) ^ m + (m : ℝ)⁻¹ * (1 - a) * (1 - (1 - a)) ^ m =
      (m : ℝ)⁻¹ * ∑ j : Fin 2, x j * (1 - x j) ^ m := by
    rw [hsum2]; ring
  rw [hW, inv_mul_sum_mul_one_sub_pow_eq_waring x m]
  simp only [Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl12 : l = 1 ∨ l = 2 := by rw [Finset.mem_Icc] at hl; omega
  rcases hl12 with rfl | rfl
  · rw [hes1, show e' 1 = 1 by simp [e']]
  · rw [hes2, show e' 2 = e 2 by simp [e']]

/-- Closed-form value of `S_2` when `e 2 = a * (1 - a)` with `0 ≤ a ≤ 1`. -/
theorem truncatedEntropy_two_eq_of_eq_mul_one_sub (e : ℕ → ℝ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (he2 : e 2 = a * (1 - a)) :
    truncatedEntropy e 2 = Real.negMulLog a + Real.negMulLog (1 - a) :=
  (hasSum_truncatedEntropy_two_of_eq_mul_one_sub e ha0 ha1 he2).tsum_eq

/-- Whenever `0 ≤ e 2 < 1` (in particular for `0 ≤ e 2 ≤ 1/2`), the order-`2` truncated entropy
series `truncatedEntropyTerm e 2` is summable. -/
theorem summable_truncatedEntropyTerm_two_of_lt_one (e : ℕ → ℝ) (h0 : 0 ≤ e 2) (h1 : e 2 < 1) :
    Summable (fun m : ℕ ↦ truncatedEntropyTerm e 2 m) := by
  rcases h0.eq_or_lt with he0 | he_pos
  · exact (hasSum_truncatedEntropy_two_of_eq_mul_one_sub e le_rfl zero_le_one
      (by linarith)).summable
  let μ : Fin 2 → ℂ :=
    if h4 : 4 * e 2 ≤ 1 then
      ![((1 + Real.sqrt (1 - 4 * e 2)) / 2 : ℂ), ((1 - Real.sqrt (1 - 4 * e 2)) / 2 : ℂ)]
    else
      ![(1 + Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2,
        (1 - Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2]
  have hμ_sum : μ 0 + μ 1 = 1 := by
    by_cases h4 : 4 * e 2 ≤ 1
    · simp only [μ, dite_eq_left h4, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [μ, dite_eq_right h4, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hμ_prod : μ 0 * μ 1 = (e 2 : ℂ) := by
    by_cases h4 : 4 * e 2 ≤ 1
    · simp only [μ, dite_eq_left h4, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : Real.sqrt (1 - 4 * e 2) ^ 2 = 1 - 4 * e 2 := Real.sq_sqrt (by linarith)
      have hreal : ((1 + Real.sqrt (1 - 4 * e 2)) / 2) * ((1 - Real.sqrt (1 - 4 * e 2)) / 2) =
          e 2 := by nlinarith
      exact_mod_cast hreal
    · simp only [μ, dite_eq_right h4, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hlt : 1 < 4 * e 2 := lt_of_not_ge h4
      have hsq : (Real.sqrt (4 * e 2 - 1) : ℂ) ^ 2 = ((4 * e 2 - 1 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by linarith)
      calc ((1 + Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2) *
            ((1 - Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2)
          = (1 - Complex.I ^ 2 * (Real.sqrt (4 * e 2 - 1) : ℂ) ^ 2) / 4 := by ring
        _ = (1 + ((4 * e 2 - 1 : ℝ) : ℂ)) / 4 := by rw [Complex.I_sq, hsq]; ring
        _ = (e 2 : ℂ) := by push_cast; ring
  have hnorm0 : ‖1 - μ 0‖ < 1 := by
    rw [show 1 - μ 0 = μ 1 by rw [← hμ_sum]; ring]
    by_cases h4 : 4 * e 2 ≤ 1
    · simp only [μ, dite_eq_left h4, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hd0 : 0 ≤ Real.sqrt (1 - 4 * e 2) := Real.sqrt_nonneg _
      have hd1 : Real.sqrt (1 - 4 * e 2) < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
      have hcast : (1 - (Real.sqrt (1 - 4 * e 2) : ℂ)) / 2 =
          (((1 - Real.sqrt (1 - 4 * e 2)) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp only [μ, dite_eq_right h4, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hlt : 1 < 4 * e 2 := lt_of_not_ge h4
      have hnsq : Complex.normSq ((1 - Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2) = e 2 := by
        have hz : (1 - Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2 =
            ⟨1 / 2, -(Real.sqrt (4 * e 2 - 1) / 2)⟩ := by
          apply Complex.ext <;> simp [div_eq_mul_inv]
        rw [hz, Complex.normSq_mk]
        have hsq : Real.sqrt (4 * e 2 - 1) ^ 2 = 4 * e 2 - 1 := Real.sq_sqrt (by linarith)
        nlinarith
      have hsq : ‖(1 - Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2‖ ^ 2 < 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        linarith
      nlinarith [norm_nonneg ((1 - Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2)]
  have hnorm1 : ‖1 - μ 1‖ < 1 := by
    rw [show 1 - μ 1 = μ 0 by rw [← hμ_sum]; ring]
    by_cases h4 : 4 * e 2 ≤ 1
    · simp only [μ, dite_eq_left h4, Matrix.cons_val_zero]
      have hd0 : 0 ≤ Real.sqrt (1 - 4 * e 2) := Real.sqrt_nonneg _
      have hd1 : Real.sqrt (1 - 4 * e 2) < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
      have hcast : (1 + (Real.sqrt (1 - 4 * e 2) : ℂ)) / 2 =
          (((1 + Real.sqrt (1 - 4 * e 2)) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp only [μ, dite_eq_right h4, Matrix.cons_val_zero]
      have hlt : 1 < 4 * e 2 := lt_of_not_ge h4
      have hnsq : Complex.normSq ((1 + Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2) = e 2 := by
        have hz : (1 + Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2 =
            ⟨1 / 2, Real.sqrt (4 * e 2 - 1) / 2⟩ := by
          apply Complex.ext <;> simp [div_eq_mul_inv]
        rw [hz, Complex.normSq_mk]
        have hsq : Real.sqrt (4 * e 2 - 1) ^ 2 = 4 * e 2 - 1 := Real.sq_sqrt (by linarith)
        nlinarith
      have hsq : ‖(1 + Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2‖ ^ 2 < 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        linarith
      nlinarith [norm_nonneg ((1 + Complex.I * (Real.sqrt (4 * e 2 - 1) : ℂ)) / 2)]
  have hs0 := (Complex.hasSum_taylorSeries_neg_log' hnorm0).mul_left (μ 0)
  have hs1 := (Complex.hasSum_taylorSeries_neg_log' hnorm1).mul_left (μ 1)
  have hs_shift :
      HasSum
        (fun m : ℕ ↦
          if m = 0 then (0 : ℂ) else (m : ℂ)⁻¹ * (μ 0 * (1 - μ 0) ^ m + μ 1 * (1 - μ 1) ^ m))
        (μ 0 * (-Complex.log (1 - (1 - μ 0))) + μ 1 * (-Complex.log (1 - (1 - μ 1)))) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ite_true, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false]
    have hadd := hs0.add hs1
    refine hadd.congr_fun fun m ↦ ?_
    push_cast
    ring
  have huniv2 : (Finset.univ : Finset (Fin 2)).val = (0 ::ₘ {1} : Multiset (Fin 2)) := by
    decide
  have hes1 : (Finset.univ.val.map μ).esymm 1 = 1 := by
    rw [huniv2, Multiset.map_cons, Multiset.map_singleton]
    simp [hμ_sum]
  have hes2 : (Finset.univ.val.map μ).esymm 2 = (e 2 : ℂ) := by
    rw [huniv2, Multiset.map_cons, Multiset.map_singleton]
    simp [hμ_prod]
  let e' : ℕ → ℝ := fun l ↦ if l = 1 then 1 else if l = 2 then e 2 else 0
  have hterm_eq : ∀ m : ℕ,
      ((truncatedEntropyTerm e 2 m : ℝ) : ℂ) =
        if m = 0 then (0 : ℂ)
        else (m : ℂ)⁻¹ * (μ 0 * (1 - μ 0) ^ m + μ 1 * (1 - μ 1) ^ m) := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [ite_eq_right hm, truncatedEntropyTerm_two_congr e e' rfl m,
      truncatedEntropyTerm_eq_vonNeumannWaringTerm e' le_rfl (by simp [e'])
        (fun l hl ↦ by simp [e', show l ≠ 1 by omega, show l ≠ 2 by omega]) m,
      vonNeumannWaringTerm_of_pos e' 2 hm1]
    have hsum_fin2 : ∑ j : Fin 2, μ j * (1 - μ j) ^ m =
        μ 0 * (1 - μ 0) ^ m + μ 1 * (1 - μ 1) ^ m := by
      rw [Fin.sum_univ_two]
    rw [← hsum_fin2, inv_mul_sum_mul_one_sub_pow_eq_waring μ m]
    simp only [Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_div,
      Complex.ofReal_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hl12 : l = 1 ∨ l = 2 := by rw [Finset.mem_Icc] at hl; omega
    rcases hl12 with rfl | rfl
    · rw [show e' 1 = 1 by simp [e'], Complex.ofReal_one, hes1]
    · rw [show e' 2 = e 2 by simp [e'], hes2]
  have hs_c :
      HasSum (fun m : ℕ ↦ (truncatedEntropyTerm e 2 m : ℂ))
        (μ 0 * (-Complex.log (1 - (1 - μ 0))) + μ 1 * (-Complex.log (1 - (1 - μ 1)))) :=
    hs_shift.congr_fun fun m ↦ hterm_eq m
  have hs_real := Complex.hasSum_re hs_c
  simp only [Complex.ofReal_re] at hs_real
  exact hs_real.summable

/-- For every normalized bipartite pure state `ψ`, the order-`2` truncated entropy series `S_2`
converges unconditionally (`Summable`). -/
theorem summable_truncatedEntropyTerm_two
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    Summable (fun m : ℕ ↦ truncatedEntropyTerm (fun l ↦ higherOrderVolumeSq bM ψ l) 2 m) := by
  have h0 : 0 ≤ higherOrderVolumeSq bM ψ 2 := higherOrderVolumeSq_nonneg bM ψ 2
  have hlt : higherOrderVolumeSq bM ψ 2 < (2! : ℝ)⁻¹ :=
    higherOrderVolumeSq_lt_inv_factorial bM bR hψ le_rfl
  exact summable_truncatedEntropyTerm_two_of_lt_one _ h0 (lt_trans hlt (by norm_num))

end TruncatedEntropy

end Papers.arxiv_2409_17236
