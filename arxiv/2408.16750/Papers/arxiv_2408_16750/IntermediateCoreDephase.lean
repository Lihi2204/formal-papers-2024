module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v1), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16750.IntermediateWireGrid

/-!
# Soliton-Dephased Core Two-Interval State

This module proves the soliton-block dephasing identity for the central intermediate-time core
density matrix `coreTwoIntervalState U l x t` of a charged dual-unitary circuit
(`arXiv:2408.16750v1`, Appendix B, Eq. (46)) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.bipartiteMap_dephase_coreTwoIntervalState`: exact soliton-block
  dephasing of `coreTwoIntervalState U l x t` into `2 * l - 2 * k` maximally mixed qudits and
  `k = l - |2 * t - (x + l)|` charge-dephased Bell pairs `dephasedPairState PL PR`.

## Source correspondence

* Soliton-dephased core state: Appendix B (`\label{sec:proof2}`, Eq. (46)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

private lemma blockDephase_kronecker {ι₁ ι₂ α β : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype α] [Fintype β]
    (P₁ : ι₁ → Matrix α α ℂ) (P₂ : ι₂ → Matrix β β ℂ)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix.blockDephase (fun ab : ι₁ × ι₂ ↦ P₁ ab.1 ⊗ₖ P₂ ab.2) (A ⊗ₖ B) =
      Matrix.blockDephase P₁ A ⊗ₖ Matrix.blockDephase P₂ B := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.blockDephase_def, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type (α₁ := ι₁), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Matrix.trace_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  by_cases h1 : (P₁ i₁).trace = 0
  · simp [h1]
  · by_cases h2 : (P₂ i₂).trace = 0
    · simp [h2]
    · simp only [mul_eq_zero, h1, h2, or_self, ↓reduceIte, mul_inv]; ring

private lemma blockDephase_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (P : ∀ i, γ i → Matrix (α i) (α i) ℂ) (A : ∀ i, Matrix (α i) (α i) ℂ) :
    Matrix.blockDephase (fun f : ∀ i, γ i ↦ Matrix.piKronecker fun i ↦ P i (f i))
        (Matrix.piKronecker A) =
      Matrix.piKronecker fun i ↦ Matrix.blockDephase (P i) (A i) := by
  ext σ τ
  simp only [Matrix.blockDephase_def, Matrix.piKronecker_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Matrix.trace_piKronecker, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  by_cases h0 : (∏ i : ι, (P i (f i)).trace) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, zero_mul]
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp h0
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  · have hall : ∀ i : ι, (P i (f i)).trace ≠ 0 := fun i hi ↦
      h0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    simp only [h0, hall, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

private lemma blockDephase_inv_smul_one {d m : ℕ}
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P) :
    Matrix.blockDephase P (((d : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((d : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [Matrix.blockDephase_def]
  have hterm : ∀ a : Fin m,
      (if (P a).trace = 0 then (0 : ℂ) else (P a).trace⁻¹ * (P a * ((d : ℝ)⁻¹ • 1)).trace) • P a =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) • P a := fun a ↦ by
    by_cases h0 : (P a).trace = 0
    · have hPa0 : P a = 0 := by
        have htr : (P a * (P a)ᴴ).trace = 0 := by
          rw [(hP.isHermitian a).eq, hP.mul_self a, h0]
        have hre : (∑ i : Fin d, ∑ j : Fin d,
            ((P a i j).re * (P a i j).re + (P a i j).im * (P a i j).im)) = 0 := by
          have h1 := congrArg Complex.re htr
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum, Complex.zero_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
            Complex.conj_im, mul_neg, sub_neg_eq_add] at h1
          exact h1
        ext i j
        have hnn : ∀ x y : Fin d, 0 ≤ (P a x y).re * (P a x y).re + (P a x y).im * (P a x y).im :=
          fun x y ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        have hi : (∑ k : Fin d, ((P a i k).re * (P a i k).re + (P a i k).im * (P a i k).im)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
            Finset.sum_nonneg fun y _ ↦ hnn x y).mp hre i (Finset.mem_univ i)
        have hij : (P a i j).re * (P a i j).re + (P a i j).im * (P a i j).im = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn i y).mp hi j (Finset.mem_univ j)
        have hre0 : (P a i j).re = 0 :=
          mul_self_eq_zero.mp (le_antisymm (by linarith [mul_self_nonneg (P a i j).im])
            (mul_self_nonneg _))
        have him0 : (P a i j).im = 0 :=
          mul_self_eq_zero.mp (le_antisymm (by linarith [mul_self_nonneg (P a i j).re])
            (mul_self_nonneg _))
        exact Complex.ext hre0 him0
      simp [hPa0]
    · simp only [h0, ↓reduceIte, Matrix.mul_smul, Matrix.trace_smul,
        RCLike.real_smul_eq_coe_mul, mul_left_comm ((P a).trace⁻¹), inv_mul_cancel₀ h0, mul_one]
      ext i j; simp
  simp_rw [hterm, ← Finset.smul_sum, hP.sum_eq_one]
  ext i j; simp [RCLike.real_smul_eq_coe_mul]

private lemma sum_bellPairState_left (d : ℕ) (a b : Fin d) :
    (∑ z : Fin d, bellPairState d (z, a) (z, b)) = if a = b then (d : ℂ)⁻¹ else 0 := by
  simp_rw [bellPairState_eq_ite]
  rw [Finset.sum_eq_single a (fun z _ hz ↦ by simp [hz]) (by simp)]
  simp

private lemma sum_bellPairState_right (d : ℕ) (a b : Fin d) :
    (∑ z : Fin d, bellPairState d (a, z) (b, z)) = if a = b then (d : ℂ)⁻¹ else 0 := by
  simp_rw [bellPairState_eq_ite]
  rw [Finset.sum_eq_single a (fun z _ hz ↦ by simp [Ne.symm hz]) (by simp)]
  simp [eq_comm]

private lemma blockDephase_coreTwoIntervalState_eq {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR)
    {l x t : ℕ} (ht2 : 2 * t < x + 2 * l) :
    let F : ((Fin l → Fin mL) × (Fin l → Fin mR)) →
        Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ :=
      fun ab ↦ Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ Matrix.piKronecker (fun j ↦ PR (ab.2 j))
    bipartiteMap
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
      (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR)
      (coreTwoIntervalState U l x t) =
    Matrix.blockDephase F
      (Matrix.partialTraceRight
        ((wireCoreState d (l + x + l) (2 * t) (by omega)).submatrix
          (activeWireEquiv l x d).symm (activeWireEquiv l x d).symm)) := by
  intro F
  set n := l + x + l
  set r := 2 * t
  have hrn : r ≤ n := by omega
  -- Step A: Identify bipartiteMap of foldedDephase with Matrix.blockDephase F
  have hbipartite_eq : ∀ X : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ,
      bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
        (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) X =
        Matrix.blockDephase F X := fun X ↦ by
    have hprod : ∀ A B : Matrix (Fin l → Fin d) (Fin l → Fin d) ℂ,
        bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
          (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) (A ⊗ₖ B) =
          Matrix.blockDephase F (A ⊗ₖ B) := fun A B ↦ by
      rw [bipartiteMap_kronecker, ← opToFolded_piBlockDephase hC.projLeft l A,
        ← opToFolded_piBlockDephase hC.projRight l B, foldedToOp_opToFolded,
        foldedToOp_opToFolded, piBlockDephase_def, piBlockDephase_def,
        ← blockDephase_kronecker]
    have hlinL : ∀ f : (Fin l → Fin d) → Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ,
        bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
          (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) (∑ i, f i) =
        ∑ i, bipartiteMap (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
          (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR) (f i) := fun f ↦ by
      ext a b
      simp only [bipartiteMap_def, foldedToOpBip_apply, Matrix.sum_apply, Matrix.mulVec,
        dotProduct, opToFoldedBip_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hlinR : ∀ f : (Fin l → Fin d) → Matrix ((Fin l → Fin d) × (Fin l → Fin d)) _ ℂ,
        Matrix.blockDephase F (∑ i, f i) = ∑ i, Matrix.blockDephase F (f i) := fun f ↦ by
      ext a b
      simp only [Matrix.blockDephase_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      by_cases h0 : (F ab).trace = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [matrix_eq_sum_kronecker X]
    conv_rhs => rw [matrix_eq_sum_kronecker X]
    rw [hlinL, hlinR]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [hlinL, hlinR]; refine Finset.sum_congr rfl fun q₁ _ ↦ hprod _ _
  -- Step B: Soliton conservation drops V_core inside blockDephase
  set V := wireProd U n (coreGateList l x t)
  set e := activeWireEquiv l x d
  set ρ₀ := Matrix.partialTraceRight ((wireCoreState d n r hrn).submatrix e.symm e.symm)
  have hdeph_eq : Matrix.blockDephase F (coreTwoIntervalState U l x t) =
      Matrix.blockDephase F ρ₀ := by
    have hcore_min : wireCoreState d n (min r n) (Nat.min_le_right _ _) =
        wireCoreState d n r hrn := by
      have hm : min r n = r := Nat.min_eq_left hrn
      ext p q; simp [wireCoreState_apply, hm]
    have htr_eq : ∀ ab, (F ab * coreTwoIntervalState U l x t).trace = (F ab * ρ₀).trace := by
      intro ⟨α, β⟩
      have htr_pt : ∀ B : Matrix (((Fin l → Fin d) × (Fin l → Fin d)) ×
            ((Fin (x + l) → Fin d) × (Fin (l + x) → Fin d))) _ ℂ,
          (F (α, β) * Matrix.partialTraceRight B).trace = ((F (α, β) ⊗ₖ 1) * B).trace :=
        fun B ↦ by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.partialTraceRight_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [Fintype.sum_prod_type (α₁ := (Fin l → Fin d) × (Fin l → Fin d))]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun env _ ↦ ?_
          rw [Fintype.sum_prod_type (α₁ := (Fin l → Fin d) × (Fin l → Fin d))]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single env (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
          simp
      have hcomm :
          ((F (α, β) ⊗ₖ
            (1 : Matrix ((Fin (x + l) → Fin d) × (Fin (l + x) → Fin d)) _ ℂ)).submatrix e e) * V =
          V * ((F (α, β) ⊗ₖ 1).submatrix e e) := by
        let extL : (Fin (x + l) → Fin mL) → Fin n → Fin mL := fun γ u ↦
          if h : u.1 < l then α (Fin.rev ⟨u.1, h⟩) else γ ⟨u.1 - l, by omega⟩
        let extR : (Fin (l + x) → Fin mR) → Fin n → Fin mR := fun δ v ↦
          if h : v.1 < l + x then δ ⟨v.1, h⟩ else β ⟨v.1 - (l + x), by omega⟩
        have hdecomp :
            (F (α, β) ⊗ₖ
              (1 : Matrix ((Fin (x + l) → Fin d) × (Fin (l + x) → Fin d)) _ ℂ)).submatrix e e =
            ∑ γ : Fin (x + l) → Fin mL, ∑ δ : Fin (l + x) → Fin mR,
              (Matrix.piKronecker (fun u ↦ PL (extL γ u)) ⊗ₖ
                Matrix.piKronecker (fun v ↦ PR (extR δ v))) := by
          ext ⟨pL, pR⟩ ⟨qL, qR⟩
          simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.sum_apply, Matrix.piKronecker_apply, Prod.mk.injEq, F, e, activeWireEquiv_apply]
          have hL_sum : (∑ γ : Fin (x + l) → Fin mL, ∏ u : Fin n, PL (extL γ u) (pL u) (qL u)) =
              (∏ i : Fin l, PL (α i) (pL ⟨i.rev.1, by omega⟩) (qL ⟨i.rev.1, by omega⟩)) *
              if (fun a : Fin (x + l) ↦ pL ⟨l + a.1, by omega⟩) =
                (fun a : Fin (x + l) ↦ qL ⟨l + a.1, by omega⟩) then 1 else 0 := by
            let eL : Fin l ⊕ Fin (x + l) ≃ Fin n :=
              { toFun := Sum.elim (fun i ↦ ⟨i.rev.1, by omega⟩) (fun a ↦ ⟨l + a.1, by omega⟩)
                invFun := fun u ↦ if h : u.1 < l then Sum.inl (Fin.rev ⟨u.1, h⟩)
                  else Sum.inr ⟨u.1 - l, by omega⟩
                left_inv := fun s ↦ by
                  rcases s with i | a
                  · simp only [Sum.elim_inl, i.rev.2, ↓reduceDIte]
                    exact congrArg Sum.inl (Fin.ext (by dsimp [Fin.rev]; omega))
                  · simp only [Sum.elim_inr, show ¬ (l + a.1 < l) by omega, ↓reduceDIte]
                    exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
                right_inv := fun u ↦ by
                  by_cases h : u.1 < l
                  · simp only [h, ↓reduceDIte, Sum.elim_inl]
                    exact Fin.ext (by dsimp [Fin.rev]; omega)
                  · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
            have hsplit : ∀ γ : Fin (x + l) → Fin mL,
                (∏ u : Fin n, PL (extL γ u) (pL u) (qL u)) =
                (∏ i : Fin l, PL (α i) (pL ⟨i.rev.1, by omega⟩) (qL ⟨i.rev.1, by omega⟩)) *
                (∏ a : Fin (x + l), PL (γ a) (pL ⟨l + a.1, by omega⟩) (qL ⟨l + a.1, by omega⟩)) :=
              fun γ ↦ by
                rw [← eL.prod_comp, Fintype.prod_sum_type]; congr 1
                · refine Finset.prod_congr rfl fun i _ ↦ ?_
                  simp only [eL, extL, Equiv.coe_fn_mk, Sum.elim_inl, i.rev.2, ↓reduceDIte]
                  have hi : Fin.rev ⟨i.rev.1, i.rev.2⟩ = i :=
                    Fin.ext (by dsimp [Fin.rev]; omega)
                  rw [hi]
                · refine Finset.prod_congr rfl fun a _ ↦ ?_
                  simp only [eL, extL, Equiv.coe_fn_mk, Sum.elim_inr,
                    show ¬ (l + a.1 < l) by omega, ↓reduceDIte]
                  have ha : (⟨l + a.1 - l, by omega⟩ : Fin (x + l)) = a :=
                    Fin.ext (by simp)
                  rw [ha]
            simp_rw [hsplit, ← Finset.mul_sum]; congr 1
            rw [← Fintype.prod_sum (fun (a : Fin (x + l)) (c : Fin mL) ↦
              PL c (pL ⟨l + a.1, by omega⟩) (qL ⟨l + a.1, by omega⟩))]
            have h1 : ∀ a : Fin (x + l),
                (∑ c : Fin mL, PL c (pL ⟨l + a.1, by omega⟩) (qL ⟨l + a.1, by omega⟩)) =
                if pL ⟨l + a.1, by omega⟩ = qL ⟨l + a.1, by omega⟩ then 1 else 0 := fun a ↦ by
              have h0 := congrArg (fun M ↦ M (pL ⟨l + a.1, by omega⟩) (qL ⟨l + a.1, by omega⟩))
                hC.projLeft.sum_eq_one
              simpa [Matrix.sum_apply, Matrix.one_apply] using h0
            simp_rw [h1]
            by_cases heq : (fun a : Fin (x + l) ↦ pL ⟨l + a.1, by omega⟩) =
                (fun a : Fin (x + l) ↦ qL ⟨l + a.1, by omega⟩)
            · simp only [heq, ↓reduceIte]
              exact Finset.prod_eq_one fun a _ ↦ by simp [congr_fun heq a]
            · simp only [heq, ↓reduceIte]
              obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp heq
              exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
          have hR_sum : (∑ δ : Fin (l + x) → Fin mR, ∏ v : Fin n, PR (extR δ v) (pR v) (qR v)) =
              (∏ j : Fin l, PR (β j) (pR ⟨l + x + j.1, by omega⟩) (qR ⟨l + x + j.1, by omega⟩)) *
              if (fun b : Fin (l + x) ↦ pR ⟨b.1, by omega⟩) =
                (fun b : Fin (l + x) ↦ qR ⟨b.1, by omega⟩) then 1 else 0 := by
            let eR : Fin (l + x) ⊕ Fin l ≃ Fin n :=
              { toFun := Sum.elim (fun b ↦ ⟨b.1, by omega⟩) (fun j ↦ ⟨l + x + j.1, by omega⟩)
                invFun := fun v ↦ if h : v.1 < l + x then Sum.inl ⟨v.1, h⟩
                  else Sum.inr ⟨v.1 - (l + x), by omega⟩
                left_inv := fun s ↦ by
                  rcases s with b | j
                  · simp only [Sum.elim_inl, b.2, ↓reduceDIte]
                  · simp only [Sum.elim_inr, show ¬ (l + x + j.1 < l + x) by omega, ↓reduceDIte]
                    exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
                right_inv := fun v ↦ by
                  by_cases h : v.1 < l + x
                  · simp only [h, ↓reduceDIte, Sum.elim_inl]
                  · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
            have hsplit : ∀ δ : Fin (l + x) → Fin mR,
                (∏ v : Fin n, PR (extR δ v) (pR v) (qR v)) =
                (∏ j : Fin l, PR (β j) (pR ⟨l + x + j.1, by omega⟩) (qR ⟨l + x + j.1, by omega⟩)) *
                (∏ b : Fin (l + x), PR (δ b) (pR ⟨b.1, by omega⟩) (qR ⟨b.1, by omega⟩)) :=
              fun δ ↦ by
                rw [← eR.prod_comp, Fintype.prod_sum_type, mul_comm]; congr 1
                · refine Finset.prod_congr rfl fun j _ ↦ ?_
                  simp only [eR, extR, Equiv.coe_fn_mk, Sum.elim_inr,
                    show ¬ (l + x + j.1 < l + x) by omega, ↓reduceDIte]
                  have hj : (⟨l + x + j.1 - (l + x), by omega⟩ : Fin l) = j :=
                    Fin.ext (by simp)
                  rw [hj]
                · refine Finset.prod_congr rfl fun b _ ↦ ?_
                  simp only [eR, extR, Equiv.coe_fn_mk, Sum.elim_inl, b.2, ↓reduceDIte]
            simp_rw [hsplit, ← Finset.mul_sum]; congr 1
            rw [← Fintype.prod_sum (fun (b : Fin (l + x)) (c : Fin mR) ↦
              PR c (pR ⟨b.1, by omega⟩) (qR ⟨b.1, by omega⟩))]
            have h1 : ∀ b : Fin (l + x),
                (∑ c : Fin mR, PR c (pR ⟨b.1, by omega⟩) (qR ⟨b.1, by omega⟩)) =
                if pR ⟨b.1, by omega⟩ = qR ⟨b.1, by omega⟩ then 1 else 0 := fun b ↦ by
              have h0 := congrArg (fun M ↦ M (pR ⟨b.1, by omega⟩) (qR ⟨b.1, by omega⟩))
                hC.projRight.sum_eq_one
              simpa [Matrix.sum_apply, Matrix.one_apply] using h0
            simp_rw [h1]
            by_cases heq : (fun b : Fin (l + x) ↦ pR ⟨b.1, by omega⟩) =
                (fun b : Fin (l + x) ↦ qR ⟨b.1, by omega⟩)
            · simp only [heq, ↓reduceIte]
              exact Finset.prod_eq_one fun b _ ↦ by simp [congr_fun heq b]
            · simp only [heq, ↓reduceIte]
              obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp heq
              exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hL_sum, hR_sum]
          split_ifs <;> simp_all
        rw [hdecomp, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ ↦ (wireProd_soliton_comm hC n _ _ _).symm
      have hVu : Vᴴ * V = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp
            (wireProd_mem_unitaryGroup hC.isDualUnitary.mem_unitaryGroup _ _)
      have htr_sub : ∀ A B : Matrix (WireConfig n d) (WireConfig n d) ℂ,
          (A.submatrix e.symm e.symm * B.submatrix e.symm e.symm).trace = (A * B).trace :=
        fun A B ↦ by
          rw [Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm]
          simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
          exact e.symm.sum_comp fun w ↦ (A * B) w w
      rw [coreTwoIntervalState_def]; dsimp only
      rw [hcore_min, htr_pt, htr_pt]
      set S := (F (α, β) ⊗ₖ
        (1 : Matrix ((Fin (x + l) → Fin d) × (Fin (l + x) → Fin d)) _ ℂ)).submatrix e e
      have hS_sub : F (α, β) ⊗ₖ (1 : Matrix ((Fin (x + l) → Fin d) × (Fin (l + x) → Fin d)) _ ℂ) =
          S.submatrix e.symm e.symm := by
        simp [S, Matrix.submatrix_submatrix]
      rw [hS_sub, htr_sub, htr_sub]
      change (S * (V * wireCoreState d n r hrn * Vᴴ)).trace = (S * wireCoreState d n r hrn).trace
      calc (S * (V * wireCoreState d n r hrn * Vᴴ)).trace
          = ((S * V) * (wireCoreState d n r hrn * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((V * S) * (wireCoreState d n r hrn * Vᴴ)).trace := by rw [hcomm]
        _ = (Vᴴ * V * (S * wireCoreState d n r hrn)).trace := by
            rw [← Matrix.mul_assoc (V * S), Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (S * wireCoreState d n r hrn).trace := by rw [hVu, Matrix.one_mul]
    rw [Matrix.blockDephase_def, Matrix.blockDephase_def]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [htr_eq ab]
  rw [hbipartite_eq]; exact hdeph_eq

private def splitPairConfigEquiv {d l k : ℕ}
    (idxL : Fin (l - k) ⊕ Fin k ≃ Fin l)
    (idxR : Fin (l - k) ⊕ Fin k ≃ Fin l)
    (eUnpIdx : Fin (l - k) ⊕ Fin (l - k) ≃ Fin (2 * l - 2 * k)) :
    ((Fin l → Fin d) × (Fin l → Fin d)) ≃
      (Fin (2 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d) where
  toFun := fun ⟨L_A, R_A⟩ ↦
    (fun s ↦ Sum.elim (fun m ↦ L_A (idxL (Sum.inl m))) (fun m ↦ R_A (idxR (Sum.inl m)))
        (eUnpIdx.symm s),
     fun j ↦ (L_A (idxL (Sum.inr j)), R_A (idxR (Sum.inr j))))
  invFun := fun ⟨u, p⟩ ↦
    (fun i ↦ Sum.elim (fun m ↦ u (eUnpIdx (Sum.inl m))) (fun j ↦ (p j).1) (idxL.symm i),
     fun i ↦ Sum.elim (fun m ↦ u (eUnpIdx (Sum.inr m))) (fun j ↦ (p j).2) (idxR.symm i))
  left_inv := fun ⟨L_A, R_A⟩ ↦ Prod.ext
    (funext fun i ↦ by
      dsimp only; rcases h : idxL.symm i with m | j
      · have h' : idxL (Sum.inl m) = i := by rw [← h, Equiv.apply_symm_apply]
        simp only [Sum.elim_inl, Equiv.symm_apply_apply, h']
      · have h' : idxL (Sum.inr j) = i := by rw [← h, Equiv.apply_symm_apply]
        rw [Sum.elim_inr, h'])
    (funext fun i ↦ by
      dsimp only; rcases h : idxR.symm i with m | j
      · have h' : idxR (Sum.inl m) = i := by rw [← h, Equiv.apply_symm_apply]
        rw [Sum.elim_inl, Equiv.symm_apply_apply, Sum.elim_inr, h']
      · have h' : idxR (Sum.inr j) = i := by rw [← h, Equiv.apply_symm_apply]
        rw [Sum.elim_inr, h'])
  right_inv := fun ⟨u, p⟩ ↦ Prod.ext
    (funext fun s ↦ by
      dsimp only; rcases h : eUnpIdx.symm s with m | m
      · have h' : eUnpIdx (Sum.inl m) = s := by rw [← h, Equiv.apply_symm_apply]
        simp only [Sum.elim_inl, Equiv.symm_apply_apply, h']
      · have h' : eUnpIdx (Sum.inr m) = s := by rw [← h, Equiv.apply_symm_apply]
        rw [Sum.elim_inr, Equiv.symm_apply_apply, Sum.elim_inl, h'])
    (funext fun j ↦ by simp)

@[simp] private lemma splitPairConfigEquiv_symm_apply {d l k : ℕ}
    (idxL : Fin (l - k) ⊕ Fin k ≃ Fin l)
    (idxR : Fin (l - k) ⊕ Fin k ≃ Fin l)
    (eUnpIdx : Fin (l - k) ⊕ Fin (l - k) ≃ Fin (2 * l - 2 * k))
    (u : Fin (2 * l - 2 * k) → Fin d) (p : Fin k → Fin d × Fin d) :
    (splitPairConfigEquiv idxL idxR eUnpIdx).symm (u, p) =
      (fun i ↦ Sum.elim (fun m ↦ u (eUnpIdx (Sum.inl m))) (fun j ↦ (p j).1) (idxL.symm i),
       fun i ↦ Sum.elim (fun m ↦ u (eUnpIdx (Sum.inr m))) (fun j ↦ (p j).2) (idxR.symm i)) := rfl

private lemma blockDephase_submatrix_splitPairConfigEquiv {d mL mR l k : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hPL : IsCompleteProjSet PL) (hPR : IsCompleteProjSet PR)
    (idxL : Fin (l - k) ⊕ Fin k ≃ Fin l)
    (idxR : Fin (l - k) ⊕ Fin k ≃ Fin l)
    (eUnpIdx : Fin (l - k) ⊕ Fin (l - k) ≃ Fin (2 * l - 2 * k))
    (ρ₀ : Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ)
    (hρ₀ : ρ₀.submatrix (splitPairConfigEquiv idxL idxR eUnpIdx).symm
        (splitPairConfigEquiv idxL idxR eUnpIdx).symm =
      (Matrix.piKronecker fun _ : Fin (2 * l - 2 * k) ↦
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin k ↦ bellPairState d)) :
    (Matrix.blockDephase
      (fun ab : (Fin l → Fin mL) × (Fin l → Fin mR) ↦
        Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ Matrix.piKronecker (fun j ↦ PR (ab.2 j)))
      ρ₀).submatrix (splitPairConfigEquiv idxL idxR eUnpIdx).symm
        (splitPairConfigEquiv idxL idxR eUnpIdx).symm =
    (Matrix.piKronecker fun _ : Fin (2 * l - 2 * k) ↦
      ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
    (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR) := by
  let e_k := splitPairConfigEquiv (d := d) idxL idxR eUnpIdx
  let F : ((Fin l → Fin mL) × (Fin l → Fin mR)) →
      Matrix ((Fin l → Fin d) × (Fin l → Fin d)) ((Fin l → Fin d) × (Fin l → Fin d)) ℂ :=
    fun ab ↦ Matrix.piKronecker (fun i ↦ PL (ab.1 i)) ⊗ₖ Matrix.piKronecker (fun j ↦ PR (ab.2 j))
  let eUnpCfg : ((Fin (l - k) → Fin d) × (Fin (l - k) → Fin d)) ≃ (Fin (2 * l - 2 * k) → Fin d) :=
    { toFun := fun ⟨f, g⟩ s ↦ Sum.elim f g (eUnpIdx.symm s)
      invFun := fun u ↦ (fun m ↦ u (eUnpIdx (Sum.inl m)), fun m ↦ u (eUnpIdx (Sum.inr m)))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      right_inv := fun u ↦ funext fun s ↦ by
        dsimp only; rcases h : eUnpIdx.symm s with m | m
        · rw [Sum.elim_inl]; exact congrArg u (by rw [← h, Equiv.apply_symm_apply])
        · rw [Sum.elim_inr]; exact congrArg u (by rw [← h, Equiv.apply_symm_apply]) }
  let eSplitCfg : (((Fin (l - k) → Fin d) × (Fin (l - k) → Fin d)) × (Fin k → Fin d × Fin d)) ≃
      ((Fin l → Fin d) × (Fin l → Fin d)) :=
    (Equiv.prodCongr eUnpCfg (Equiv.refl (Fin k → Fin d × Fin d))).trans e_k.symm
  let eCharge : ((Fin l → Fin mL) × (Fin l → Fin mR)) ≃
      (((Fin (l - k) → Fin mL) × (Fin (l - k) → Fin mR)) × (Fin k → Fin mL × Fin mR)) :=
    { toFun := fun ⟨α, β⟩ ↦
        ((fun m ↦ α (idxL (Sum.inl m)), fun m ↦ β (idxR (Sum.inl m))),
         fun j ↦ (α (idxL (Sum.inr j)), β (idxR (Sum.inr j))))
      invFun := fun ⟨⟨γL, γR⟩, δ⟩ ↦
        (fun i ↦ Sum.elim γL (fun j ↦ (δ j).1) (idxL.symm i),
         fun i ↦ Sum.elim γR (fun j ↦ (δ j).2) (idxR.symm i))
      left_inv := fun ⟨α, β⟩ ↦ Prod.ext
        (funext fun i ↦ by
          dsimp only; rcases h : idxL.symm i with m | j
          · rw [Sum.elim_inl]; exact congrArg α (by rw [← h, Equiv.apply_symm_apply])
          · rw [Sum.elim_inr]; exact congrArg α (by rw [← h, Equiv.apply_symm_apply]))
        (funext fun i ↦ by
          dsimp only; rcases h : idxR.symm i with m | j
          · rw [Sum.elim_inl]; exact congrArg β (by rw [← h, Equiv.apply_symm_apply])
          · rw [Sum.elim_inr]; exact congrArg β (by rw [← h, Equiv.apply_symm_apply]))
      right_inv := fun ⟨⟨γL, γR⟩, δ⟩ ↦ Prod.ext
        (Prod.ext (funext fun m ↦ by simp) (funext fun m ↦ by simp))
        (funext fun j ↦ by simp) }
  have hF_split : ∀ ab, (F ab).submatrix eSplitCfg eSplitCfg =
      ((Matrix.piKronecker fun m : Fin (l - k) ↦ PL ((eCharge ab).1.1 m)) ⊗ₖ
       (Matrix.piKronecker fun m : Fin (l - k) ↦ PR ((eCharge ab).1.2 m))) ⊗ₖ
      (Matrix.piKronecker fun j : Fin k ↦ PL ((eCharge ab).2 j).1 ⊗ₖ PR ((eCharge ab).2 j).2) :=
    fun ⟨α, β⟩ ↦ by
      ext ⟨⟨uL1, uR1⟩, p1⟩ ⟨⟨uL2, uR2⟩, p2⟩
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.piKronecker_apply, F]
      rw [← idxL.prod_comp, ← idxR.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
      have h1 : (∏ m : Fin (l - k), PL (α (idxL (Sum.inl m)))
            ((eSplitCfg ((uL1, uR1), p1)).1 (idxL (Sum.inl m)))
            ((eSplitCfg ((uL2, uR2), p2)).1 (idxL (Sum.inl m)))) =
          ∏ m : Fin (l - k), PL ((eCharge (α, β)).1.1 m) (uL1 m) (uL2 m) :=
        Finset.prod_congr rfl fun m _ ↦ by
          simp [eSplitCfg, eUnpCfg, e_k, splitPairConfigEquiv, eCharge]
      have h2 : (∏ m : Fin (l - k), PR (β (idxR (Sum.inl m)))
            ((eSplitCfg ((uL1, uR1), p1)).2 (idxR (Sum.inl m)))
            ((eSplitCfg ((uL2, uR2), p2)).2 (idxR (Sum.inl m)))) =
          ∏ m : Fin (l - k), PR ((eCharge (α, β)).1.2 m) (uR1 m) (uR2 m) :=
        Finset.prod_congr rfl fun m _ ↦ by
          simp [eSplitCfg, eUnpCfg, e_k, splitPairConfigEquiv, eCharge]
      have h3 : (∏ j : Fin k, PL (α (idxL (Sum.inr j)))
            ((eSplitCfg ((uL1, uR1), p1)).1 (idxL (Sum.inr j)))
            ((eSplitCfg ((uL2, uR2), p2)).1 (idxL (Sum.inr j)))) *
          (∏ j : Fin k, PR (β (idxR (Sum.inr j)))
            ((eSplitCfg ((uL1, uR1), p1)).2 (idxR (Sum.inr j)))
            ((eSplitCfg ((uL2, uR2), p2)).2 (idxR (Sum.inr j)))) =
          ∏ j : Fin k, PL ((eCharge (α, β)).2 j).1 (p1 j).1 (p2 j).1 *
            PR ((eCharge (α, β)).2 j).2 (p1 j).2 (p2 j).2 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by
          simp [eSplitCfg, e_k, splitPairConfigEquiv, eCharge]
      have hring : ∀ x1 x2 y1 y2 : ℂ, (x1 * y1) * (x2 * y2) = x1 * x2 * (y1 * y2) :=
        fun _ _ _ _ ↦ by ring
      rw [hring, h1, h2, h3]
  have hρ₀_split : ρ₀.submatrix eSplitCfg eSplitCfg =
      ((Matrix.piKronecker fun _ : Fin (l - k) ↦ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
       (Matrix.piKronecker fun _ : Fin (l - k) ↦ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)))) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin k ↦ bellPairState d) := by
    have h1 : ρ₀.submatrix eSplitCfg eSplitCfg =
        (ρ₀.submatrix e_k.symm e_k.symm).submatrix
          (Equiv.prodCongr eUnpCfg (Equiv.refl (Fin k → Fin d × Fin d)))
          (Equiv.prodCongr eUnpCfg (Equiv.refl (Fin k → Fin d × Fin d))) := rfl
    rw [h1, hρ₀]
    ext ⟨⟨uL1, uR1⟩, p1⟩ ⟨⟨uL2, uR2⟩, p2⟩
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Matrix.kroneckerMap_apply, Matrix.piKronecker_apply]
    congr 1; rw [← eUnpIdx.prod_comp, Fintype.prod_sum_type]; congr 1 <;>
      exact Finset.prod_congr rfl fun m _ ↦ by simp [eUnpCfg]
  have hsplit_eq : (Matrix.blockDephase F ρ₀).submatrix eSplitCfg eSplitCfg =
      ((Matrix.piKronecker fun _ : Fin (l - k) ↦ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
       (Matrix.piKronecker fun _ : Fin (l - k) ↦ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)))) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR) := by
    have hsub_deph : (Matrix.blockDephase F ρ₀).submatrix eSplitCfg eSplitCfg =
        Matrix.blockDephase (fun ab ↦ (F ab).submatrix eSplitCfg eSplitCfg)
          (ρ₀.submatrix eSplitCfg eSplitCfg) := by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.blockDephase_def, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      have htr1 : ((F ab).submatrix eSplitCfg eSplitCfg).trace = (F ab).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
        exact eSplitCfg.sum_comp fun w ↦ F ab w w
      have htr2 : ((F ab).submatrix eSplitCfg eSplitCfg *
          ρ₀.submatrix eSplitCfg eSplitCfg).trace = (F ab * ρ₀).trace := by
        rw [Matrix.submatrix_mul_equiv (F ab) ρ₀ eSplitCfg eSplitCfg eSplitCfg]
        simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
        exact eSplitCfg.sum_comp fun w ↦ (F ab * ρ₀) w w
      rw [htr1, htr2]
    rw [hsub_deph, hρ₀_split]
    let Q := ((Matrix.piKronecker fun _ : Fin (l - k) ↦
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin (l - k) ↦
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)))) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin k ↦ bellPairState d)
    let G1 : ((Fin (l - k) → Fin mL) × (Fin (l - k) → Fin mR)) →
        Matrix ((Fin (l - k) → Fin d) × (Fin (l - k) → Fin d)) _ ℂ :=
      fun ab ↦ (Matrix.piKronecker fun m : Fin (l - k) ↦ PL (ab.1 m)) ⊗ₖ
        (Matrix.piKronecker fun m : Fin (l - k) ↦ PR (ab.2 m))
    let G2 : (Fin k → Fin mL × Fin mR) → Matrix (Fin k → Fin d × Fin d) _ ℂ :=
      fun d0 ↦ Matrix.piKronecker fun j : Fin k ↦ PL (d0 j).1 ⊗ₖ PR (d0 j).2
    let G : (((Fin (l - k) → Fin mL) × (Fin (l - k) → Fin mR)) × (Fin k → Fin mL × Fin mR)) →
        Matrix (((Fin (l - k) → Fin d) × (Fin (l - k) → Fin d)) × (Fin k → Fin d × Fin d)) _ ℂ :=
      fun c ↦ G1 c.1 ⊗ₖ G2 c.2
    have hre : Matrix.blockDephase (fun ab ↦ (F ab).submatrix eSplitCfg eSplitCfg) Q =
        Matrix.blockDephase G Q := by
      rw [Matrix.blockDephase_def, Matrix.blockDephase_def]
      simp_rw [hF_split]
      exact eCharge.sum_comp fun c ↦
        (if (G c).trace = 0 then (0 : ℂ) else (G c).trace⁻¹ * (G c * Q).trace) • G c
    change Matrix.blockDephase (fun ab ↦ (F ab).submatrix eSplitCfg eSplitCfg) Q = _
    rw [hre]; dsimp only [G, Q]
    rw [blockDephase_kronecker G1 G2]
    congr 1
    · dsimp only [G1]
      rw [blockDephase_kronecker
        (fun a : Fin (l - k) → Fin mL ↦ Matrix.piKronecker fun m ↦ PL (a m))
        (fun b : Fin (l - k) → Fin mR ↦ Matrix.piKronecker fun m ↦ PR (b m)),
        blockDephase_piKronecker, blockDephase_piKronecker]
      congr 1
      · congr 1; funext _; exact blockDephase_inv_smul_one hPL
      · congr 1; funext _; exact blockDephase_inv_smul_one hPR
    · dsimp only [G2]
      rw [blockDephase_piKronecker (fun (_ : Fin k) (ab : Fin mL × Fin mR) ↦ PL ab.1 ⊗ₖ PR ab.2)]
      congr 1; funext _; exact dephasedPairState_eq_blockDephase hPL hPR
  have hback := congrArg
    (fun M ↦ M.submatrix (Equiv.prodCongr eUnpCfg.symm (Equiv.refl (Fin k → Fin d × Fin d)))
      (Equiv.prodCongr eUnpCfg.symm (Equiv.refl (Fin k → Fin d × Fin d)))) hsplit_eq
  have hlhs : ((Matrix.blockDephase F ρ₀).submatrix eSplitCfg eSplitCfg).submatrix
        (Equiv.prodCongr eUnpCfg.symm (Equiv.refl (Fin k → Fin d × Fin d)))
        (Equiv.prodCongr eUnpCfg.symm (Equiv.refl (Fin k → Fin d × Fin d))) =
      (Matrix.blockDephase F ρ₀).submatrix e_k.symm e_k.symm := by
    ext ⟨u1, p1⟩ ⟨u2, p2⟩; simp [eSplitCfg]
  rw [hlhs] at hback
  rw [hback]
  ext ⟨u1, p1⟩ ⟨u2, p2⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    Matrix.kroneckerMap_apply, Matrix.piKronecker_apply]
  congr 1; rw [← eUnpIdx.prod_comp, Fintype.prod_sum_type]; rfl

/-- **Soliton-Dephased Core Theorem (Appendix B, Eq. (46))**: for a charged dual-unitary gate `U`
with complete left/right projector sets `PL, PR` and intermediate time `x < 2 * t < x + 2 * l`,
applying the bipartite folded soliton-dephasing channel to `coreTwoIntervalState U l x t` yields
(up to wire permutation) `2 * l - 2 * k` maximally mixed qudits tensored with `k` copies of
`dephasedPairState PL PR`, where `k = l - |2 * t - (x + l)|`. -/
theorem bipartiteMap_dephase_coreTwoIntervalState {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ}
    {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hd : 1 ≤ d) (hC : IsChargedDualUnitary U PL PR)
    {l x t : ℕ} (hlx : l ≤ x) (ht1 : x < 2 * t) (ht2 : 2 * t < x + 2 * l) :
    let k := l - Int.natAbs ((2 * t : ℤ) - (x + l : ℤ))
    ∃ e_k : ((Fin l → Fin d) × (Fin l → Fin d)) ≃
        (Fin (2 * l - 2 * k) → Fin d) × (Fin k → Fin d × Fin d),
      (bipartiteMap
        (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PL)
        (Matrix.piKronecker fun _ : Fin l ↦ foldedDephase PR)
        (coreTwoIntervalState U l x t)).submatrix e_k.symm e_k.symm =
        (Matrix.piKronecker fun _ : Fin (2 * l - 2 * k) ↦
          ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
          (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR) := by
  intro k
  set n := l + x + l
  set r := 2 * t
  have hrn : r ≤ n := by omega
  have hk_eq : k = if r ≤ l + x then r - x else n - r := by
    dsimp only [k]
    by_cases h : r ≤ l + x
    · have h1 : Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) = l + x - r := by omega
      simp only [h, ↓reduceIte, h1]; omega
    · have h1 : Int.natAbs ((2 * t : ℤ) - (x + l : ℤ)) = r - (l + x) := by omega
      simp only [h, ↓reduceIte, h1]; omega
  have hk_le : k ≤ l := by omega
  set a0 := l + x - r
  set b0 := r - (l + x)
  have ha0 : a0 + k ≤ l := by omega
  have hb0 : b0 + k ≤ l := by omega
  have hab_shift : ∀ j : Fin k, a0 + j.1 + r = l + x + (b0 + j.1) := fun j ↦ by omega
  have ha0_or_b0 : (r ≤ l + x ∧ a0 = l - k ∧ b0 = 0) ∨ (l + x < r ∧ a0 = 0 ∧ b0 = l - k) := by
    by_cases h : r ≤ l + x
    · exact Or.inl ⟨h, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  set e := activeWireEquiv l x d
  set ρ₀ := Matrix.partialTraceRight ((wireCoreState d n r hrn).submatrix e.symm e.symm)
  -- Step C: Construct the wire permutation e_k and evaluate ρ₀ in e_k coordinates
  let idxL : Fin (l - k) ⊕ Fin k ≃ Fin l :=
    { toFun := Sum.elim
        (fun m ↦ if h : r ≤ l + x then Fin.rev ⟨m.1, by omega⟩ else Fin.rev ⟨k + m.1, by omega⟩)
        (fun j ↦ Fin.rev ⟨a0 + j.1, by omega⟩)
      invFun := fun i ↦
        if h : r ≤ l + x then
          if h1 : i.rev.1 < l - k then Sum.inl ⟨i.rev.1, h1⟩
          else Sum.inr ⟨i.rev.1 - (l - k), by omega⟩
        else
          if h1 : i.rev.1 < k then Sum.inr ⟨i.rev.1, h1⟩
          else Sum.inl ⟨i.rev.1 - k, by omega⟩
      left_inv := fun s ↦ by
        rcases s with m | j <;> by_cases h : r ≤ l + x
        · simp only [Sum.elim_inl, h, ↓reduceDIte, Fin.rev_rev, m.2]
        · simp only [Sum.elim_inl, h, ↓reduceDIte, Fin.rev_rev, show ¬ (k + m.1 < k) by omega]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · simp only [Sum.elim_inr, h, ↓reduceDIte, Fin.rev_rev,
            show ¬ (a0 + j.1 < l - k) by omega]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        · simp only [Sum.elim_inr, h, ↓reduceDIte, Fin.rev_rev, show a0 + j.1 < k by omega]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun i ↦ by
        have hrev : i.rev.1 = l - (i.1 + 1) := rfl
        have hi := i.2
        by_cases h : r ≤ l + x
        · by_cases h1 : i.rev.1 < l - k
          · simp only [h, h1, ↓reduceDIte, Sum.elim_inl]
            exact Fin.ext (by dsimp [Fin.rev]; omega)
          · simp only [h, h1, ↓reduceDIte, Sum.elim_inr]
            exact Fin.ext (by dsimp [Fin.rev]; omega)
        · by_cases h1 : i.rev.1 < k
          · simp only [h, h1, ↓reduceDIte, Sum.elim_inr]
            exact Fin.ext (by dsimp [Fin.rev]; omega)
          · simp only [h, h1, ↓reduceDIte, Sum.elim_inl]
            exact Fin.ext (by dsimp [Fin.rev]; omega) }
  let idxR : Fin (l - k) ⊕ Fin k ≃ Fin l :=
    { toFun := Sum.elim
        (fun m ↦ if h : r ≤ l + x then ⟨k + m.1, by omega⟩ else ⟨m.1, by omega⟩)
        (fun j ↦ ⟨b0 + j.1, by omega⟩)
      invFun := fun i ↦
        if h : r ≤ l + x then
          if h1 : i.1 < k then Sum.inr ⟨i.1, h1⟩
          else Sum.inl ⟨i.1 - k, by omega⟩
        else
          if h1 : i.1 < l - k then Sum.inl ⟨i.1, h1⟩
          else Sum.inr ⟨i.1 - (l - k), by omega⟩
      left_inv := fun s ↦ by
        rcases s with m | j <;> by_cases h : r ≤ l + x
        · simp only [Sum.elim_inl, h, ↓reduceDIte, show ¬ (k + m.1 < k) by omega]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · simp only [Sum.elim_inl, h, ↓reduceDIte, m.2]
        · simp only [Sum.elim_inr, h, ↓reduceDIte, show b0 + j.1 < k by omega]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        · simp only [Sum.elim_inr, h, ↓reduceDIte, show ¬ (b0 + j.1 < l - k) by omega]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun i ↦ by
        by_cases h : r ≤ l + x
        · by_cases h1 : i.1 < k
          · simp only [h, h1, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega)
          · simp only [h, h1, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext (by dsimp; omega)
        · by_cases h1 : i.1 < l - k
          · simp only [h, h1, ↓reduceDIte, Sum.elim_inl]
          · simp only [h, h1, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  let eUnpIdx : Fin (l - k) ⊕ Fin (l - k) ≃ Fin (2 * l - 2 * k) :=
    { toFun := Sum.elim (fun m ↦ ⟨m.1, by omega⟩) (fun m ↦ ⟨(l - k) + m.1, by omega⟩)
      invFun := fun s ↦ if h : s.1 < l - k then Sum.inl ⟨s.1, h⟩
        else Sum.inr ⟨s.1 - (l - k), by omega⟩
      left_inv := fun s ↦ by
        rcases s with m | m
        · simp [m.2]
        · simp only [Sum.elim_inr, show ¬ ((l - k) + m.1 < l - k) by omega, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun s ↦ by
        by_cases h : s.1 < l - k
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  let e_k := splitPairConfigEquiv (d := d) idxL idxR eUnpIdx
  refine ⟨e_k, ?_⟩
  rw [blockDephase_coreTwoIntervalState_eq hC ht2]
  have hρ₀ : ρ₀.submatrix e_k.symm e_k.symm =
      (Matrix.piKronecker fun _ : Fin (2 * l - 2 * k) ↦
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin k ↦ bellPairState d) := by
    ext ⟨u1, p1⟩ ⟨u2, p2⟩
    simp only [Matrix.submatrix_apply, ρ₀, Matrix.partialTraceRight_apply, wireCoreState_apply,
      Matrix.kroneckerMap_apply, Matrix.piKronecker_apply, Matrix.smul_apply, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
    have hd_inv : (d : ℂ) * (d : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    let L1 := (e_k.symm (u1, p1)).1; let R1 := (e_k.symm (u1, p1)).2
    let L2 := (e_k.symm (u2, p2)).1; let R2 := (e_k.symm (u2, p2)).2
    have hsplit_term : ∀ (lE : Fin (x + l) → Fin d) (rE : Fin (l + x) → Fin d),
        let p := e.symm ((L1, R1), (lE, rE))
        let q := e.symm ((L2, R2), (lE, rE))
        (∏ v : Fin n, if v.1 < r then if p.2 v = q.2 v then (d : ℂ)⁻¹ else 0 else 1) *
        (∏ u : Fin n, if n - r ≤ u.1 then if p.1 u = q.1 u then (d : ℂ)⁻¹ else 0 else 1) *
        (∏ u : Fin (n - r), bellPairState d (p.1 ⟨u.1, by omega⟩, p.2 ⟨u.1 + r, by omega⟩)
          (q.1 ⟨u.1, by omega⟩, q.2 ⟨u.1 + r, by omega⟩)) =
        ((∏ m : Fin (l - k), if r ≤ l + x then (1 : ℂ)
            else if u1 (eUnpIdx (Sum.inl m)) = u2 (eUnpIdx (Sum.inl m)) then (d : ℂ)⁻¹ else 0) *
         (∏ m : Fin (l - k), if r ≤ l + x then (1 : ℂ)
            else if u1 (eUnpIdx (Sum.inr m)) = u2 (eUnpIdx (Sum.inr m)) then (d : ℂ)⁻¹ else 0) *
         (∏ j : Fin k, bellPairState d (p1 j) (p2 j))) *
        (∏ a : Fin (x + l),
          if h : l + a.1 < n - r then
            bellPairState d (lE a, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
              (lE a, R2 ⟨l + a.1 + r - (l + x), by omega⟩)
          else (d : ℂ)⁻¹) *
        (∏ b : Fin (l + x),
          if h : b.1 < r then (d : ℂ)⁻¹
          else bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)
            (L2 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)) := fun lE rE ↦ by
      dsimp only
      let eR_sp : Fin (l + x) ⊕ Fin l ≃ Fin n :=
        { toFun := Sum.elim (fun b ↦ ⟨b.1, by omega⟩) (fun j ↦ ⟨l + x + j.1, by omega⟩)
          invFun := fun v ↦ if h : v.1 < l + x then Sum.inl ⟨v.1, h⟩
            else Sum.inr ⟨v.1 - (l + x), by omega⟩
          left_inv := fun s ↦ by
            rcases s with b | j
            · simp [b.2]
            · simp only [Sum.elim_inr, show ¬ (l + x + j.1 < l + x) by omega, ↓reduceDIte]
              exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
          right_inv := fun v ↦ by
            by_cases h : v.1 < l + x
            · simp [h]
            · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
      let eL_sp : Fin l ⊕ Fin (x + l) ≃ Fin n :=
        { toFun := Sum.elim (fun i ↦ ⟨i.rev.1, by omega⟩) (fun a ↦ ⟨l + a.1, by omega⟩)
          invFun := fun u ↦ if h : u.1 < l then Sum.inl (Fin.rev ⟨u.1, h⟩)
            else Sum.inr ⟨u.1 - l, by omega⟩
          left_inv := fun s ↦ by
            rcases s with i | a
            · simp only [Sum.elim_inl, i.rev.2, ↓reduceDIte]
              exact congrArg Sum.inl (Fin.ext (by dsimp [Fin.rev]; omega))
            · simp only [Sum.elim_inr, show ¬ (l + a.1 < l) by omega, ↓reduceDIte]
              exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
          right_inv := fun u ↦ by
            by_cases h : u.1 < l
            · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext (by dsimp [Fin.rev]; omega)
            · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
      have hR_prod : (∏ v : Fin n, if v.1 < r then
            if (e.symm ((L1, R1), (lE, rE))).2 v = (e.symm ((L2, R2), (lE, rE))).2 v then (d : ℂ)⁻¹
            else 0 else 1) =
          (∏ b : Fin (l + x), if b.1 < r then (d : ℂ)⁻¹ else 1) *
          (∏ m : Fin (l - k), if r ≤ l + x then (1 : ℂ)
            else if u1 (eUnpIdx (Sum.inr m)) = u2 (eUnpIdx (Sum.inr m)) then (d : ℂ)⁻¹ else 0) := by
        rw [← eR_sp.prod_comp, Fintype.prod_sum_type]; congr 1
        · refine Finset.prod_congr rfl fun b _ ↦ ?_
          simp only [eR_sp, e, activeWireEquiv_symm_apply, Equiv.coe_fn_mk, Sum.elim_inl, b.2,
            ↓reduceDIte, ↓reduceIte]
        · rw [← idxR.prod_comp, Fintype.prod_sum_type]
          have h1 : (∏ j : Fin k, if (eR_sp (Sum.inr (idxR (Sum.inr j)))).1 < r then
              if (e.symm ((L1, R1), (lE, rE))).2 (eR_sp (Sum.inr (idxR (Sum.inr j)))) =
                 (e.symm ((L2, R2), (lE, rE))).2 (eR_sp (Sum.inr (idxR (Sum.inr j))))
              then (d : ℂ)⁻¹ else 0 else 1) = 1 :=
            Finset.prod_eq_one fun j _ ↦ by
              have hge : ¬ (eR_sp (Sum.inr (idxR (Sum.inr j)))).1 < r := by
                simp only [eR_sp, idxR, Equiv.coe_fn_mk, Sum.elim_inr]; omega
              simp [hge]
          rw [h1, mul_one]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          by_cases h : r ≤ l + x
          · have hge : ¬ (eR_sp (Sum.inr (idxR (Sum.inl m)))).1 < r := by
              simp only [eR_sp, idxR, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, h, ↓reduceDIte]
              omega
            simp [h, hge]
          · have hlt : (eR_sp (Sum.inr (idxR (Sum.inl m)))).1 < r := by
              simp only [eR_sp, idxR, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, h, ↓reduceDIte]
              omega
            rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc,
              ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
            simp only [eR_sp, e, activeWireEquiv_symm_apply, Equiv.coe_fn_mk, Sum.elim_inr,
              show ¬ (l + x + (idxR (Sum.inl m)).1 < l + x) by omega, ↓reduceDIte]
            have hidx : (⟨l + x + (idxR (Sum.inl m)).1 - (l + x), by omega⟩ : Fin l) =
                idxR (Sum.inl m) := Fin.ext (by dsimp; omega)
            rw [hidx]; simp [R1, R2, e_k]
      have hL_prod : (∏ u : Fin n, if n - r ≤ u.1 then
            if (e.symm ((L1, R1), (lE, rE))).1 u = (e.symm ((L2, R2), (lE, rE))).1 u then (d : ℂ)⁻¹
            else 0 else 1) =
          (∏ m : Fin (l - k), if r ≤ l + x then (1 : ℂ)
            else if u1 (eUnpIdx (Sum.inl m)) = u2 (eUnpIdx (Sum.inl m)) then (d : ℂ)⁻¹ else 0) *
          (∏ a : Fin (x + l), if n - r ≤ l + a.1 then (d : ℂ)⁻¹ else 1) := by
        rw [← eL_sp.prod_comp, Fintype.prod_sum_type]; congr 1
        · rw [← idxL.prod_comp, Fintype.prod_sum_type]
          have h1 : (∏ j : Fin k, if n - r ≤ (eL_sp (Sum.inl (idxL (Sum.inr j)))).1 then
              if (e.symm ((L1, R1), (lE, rE))).1 (eL_sp (Sum.inl (idxL (Sum.inr j)))) =
                 (e.symm ((L2, R2), (lE, rE))).1 (eL_sp (Sum.inl (idxL (Sum.inr j))))
              then (d : ℂ)⁻¹ else 0 else 1) = 1 :=
            Finset.prod_eq_one fun j _ ↦ by
              have hlt : ¬ (n - r ≤ (eL_sp (Sum.inl (idxL (Sum.inr j)))).1) := by
                simp only [eL_sp, idxL, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.rev_rev]
                omega
              simp [hlt]
          rw [h1, mul_one]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          by_cases h : r ≤ l + x
          · have hlt : ¬ (n - r ≤ (eL_sp (Sum.inl (idxL (Sum.inl m)))).1) := by
              simp only [eL_sp, idxL, Equiv.coe_fn_mk, Sum.elim_inl, h, ↓reduceDIte, Fin.rev_rev]
              omega
            simp [h, hlt]
          · have hge : n - r ≤ (eL_sp (Sum.inl (idxL (Sum.inl m)))).1 := by
              simp only [eL_sp, idxL, Equiv.coe_fn_mk, Sum.elim_inl, h, ↓reduceDIte, Fin.rev_rev]
              omega
            rw [ite_eq_left_iff.mpr fun hc ↦ absurd hge hc,
              ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
            simp only [eL_sp, e, activeWireEquiv_symm_apply, Equiv.coe_fn_mk, Sum.elim_inl,
              (idxL (Sum.inl m)).rev.2, ↓reduceDIte]
            have hidx : Fin.rev ⟨(idxL (Sum.inl m)).rev.1, (idxL (Sum.inl m)).rev.2⟩ =
                idxL (Sum.inl m) := Fin.ext (by dsimp [Fin.rev]; omega)
            rw [hidx]; simp [L1, L2, e_k]
        · refine Finset.prod_congr rfl fun a _ ↦ ?_
          simp only [eL_sp, e, activeWireEquiv_symm_apply, Equiv.coe_fn_mk, Sum.elim_inr,
            show ¬ (l + a.1 < l) by omega, ↓reduceDIte, ↓reduceIte]
      have hB_prod : (∏ u : Fin (n - r), bellPairState d
            ((e.symm ((L1, R1), (lE, rE))).1 ⟨u.1, by omega⟩,
             (e.symm ((L1, R1), (lE, rE))).2 ⟨u.1 + r, by omega⟩)
            ((e.symm ((L2, R2), (lE, rE))).1 ⟨u.1, by omega⟩,
             (e.symm ((L2, R2), (lE, rE))).2 ⟨u.1 + r, by omega⟩)) =
          (∏ j : Fin k, bellPairState d (p1 j) (p2 j)) *
          (∏ a : Fin (x + l), if h : l + a.1 < n - r then
            bellPairState d (lE a, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
              (lE a, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else 1) *
          (∏ b : Fin (l + x), if h : b.1 < r then 1 else
            bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)
              (L2 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)) := by
        by_cases h : r ≤ l + x
        · let eBell : (Fin k ⊕ Fin (l - k)) ⊕ Fin (l - k) ≃ Fin (n - r) :=
            { toFun := Sum.elim (Sum.elim (fun j ↦ ⟨a0 + j.1, by omega⟩)
                (fun m ↦ ⟨l + m.1, by omega⟩)) (fun m ↦ ⟨m.1, by omega⟩)
              invFun := fun u ↦ if h1 : u.1 < a0 then Sum.inr ⟨u.1, by omega⟩
                else if h2 : u.1 < l then Sum.inl (Sum.inl ⟨u.1 - a0, by omega⟩)
                else Sum.inl (Sum.inr ⟨u.1 - l, by omega⟩)
              left_inv := fun s ↦ by
                rcases s with (j | m) | m
                · simp only [Sum.elim_inl, show ¬ (a0 + j.1 < a0) by omega,
                    show a0 + j.1 < l by omega, ↓reduceDIte]
                  exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
                · simp only [Sum.elim_inl, Sum.elim_inr, show ¬ (l + m.1 < a0) by omega,
                    show ¬ (l + m.1 < l) by omega, ↓reduceDIte]
                  exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
                · simp only [Sum.elim_inr, show m.1 < a0 by omega, ↓reduceDIte]
              right_inv := fun u ↦ by
                by_cases h1 : u.1 < a0
                · simp [h1]
                · by_cases h2 : u.1 < l
                  · simp only [h1, h2, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext (by dsimp; omega)
                  · simp only [h1, h2, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
                    exact Fin.ext (by dsimp; omega) }
          rw [← eBell.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
          have hB1 : (∏ j : Fin k, bellPairState d
                ((e.symm ((L1, R1), (lE, rE))).1 ⟨(eBell (Sum.inl (Sum.inl j))).1, by omega⟩,
                 (e.symm ((L1, R1), (lE, rE))).2 ⟨(eBell (Sum.inl (Sum.inl j))).1 + r, by omega⟩)
                ((e.symm ((L2, R2), (lE, rE))).1 ⟨(eBell (Sum.inl (Sum.inl j))).1, by omega⟩,
                 (e.symm ((L2, R2), (lE, rE))).2 ⟨(eBell (Sum.inl (Sum.inl j))).1 + r, by omega⟩)) =
              ∏ j : Fin k, bellPairState d (p1 j) (p2 j) :=
            Finset.prod_congr rfl fun j _ ↦ by
              simp only [eBell, Equiv.coe_fn_mk, Sum.elim_inl, e, activeWireEquiv_symm_apply,
                show a0 + j.1 < l by omega, show ¬ (a0 + j.1 + r < l + x) by omega, ↓reduceDIte]
              have hL1 : L1 (Fin.rev ⟨a0 + j.1, by omega⟩) = (p1 j).1 := by
                have : (Fin.rev ⟨a0 + j.1, by omega⟩ : Fin l) = idxL (Sum.inr j) := rfl
                rw [this]; simp [L1, e_k]
              have hL2 : L2 (Fin.rev ⟨a0 + j.1, by omega⟩) = (p2 j).1 := by
                have : (Fin.rev ⟨a0 + j.1, by omega⟩ : Fin l) = idxL (Sum.inr j) := rfl
                rw [this]; simp [L2, e_k]
              have hR1 : R1 ⟨a0 + j.1 + r - (l + x), by omega⟩ = (p1 j).2 := by
                have : (⟨a0 + j.1 + r - (l + x), by omega⟩ : Fin l) = idxR (Sum.inr j) :=
                  Fin.ext (by dsimp [idxR]; omega)
                rw [this]; simp [R1, e_k]
              have hR2 : R2 ⟨a0 + j.1 + r - (l + x), by omega⟩ = (p2 j).2 := by
                have : (⟨a0 + j.1 + r - (l + x), by omega⟩ : Fin l) = idxR (Sum.inr j) :=
                  Fin.ext (by dsimp [idxR]; omega)
                rw [this]; simp [R2, e_k]
              rw [hL1, hL2, hR1, hR2]
          have hB2 : (∏ m : Fin (l - k), bellPairState d
                ((e.symm ((L1, R1), (lE, rE))).1 ⟨(eBell (Sum.inl (Sum.inr m))).1, by omega⟩,
                 (e.symm ((L1, R1), (lE, rE))).2 ⟨(eBell (Sum.inl (Sum.inr m))).1 + r, by omega⟩)
                ((e.symm ((L2, R2), (lE, rE))).1 ⟨(eBell (Sum.inl (Sum.inr m))).1, by omega⟩,
                 (e.symm ((L2, R2), (lE, rE))).2 ⟨(eBell (Sum.inl (Sum.inr m))).1 + r, by omega⟩)) =
              ∏ a : Fin (x + l), if h1 : l + a.1 < n - r then
                bellPairState d (lE a, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
                  (lE a, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else 1 := by
            let eA : Fin (l - k) ⊕ Fin (x + l - (l - k)) ≃ Fin (x + l) :=
              { toFun := Sum.elim (fun m ↦ ⟨m.1, by omega⟩) (fun c ↦ ⟨(l - k) + c.1, by omega⟩)
                invFun := fun a ↦ if h1 : a.1 < l - k then Sum.inl ⟨a.1, h1⟩
                  else Sum.inr ⟨a.1 - (l - k), by omega⟩
                left_inv := fun s ↦ by
                  rcases s with m | c
                  · simp [m.2]
                  · simp only [Sum.elim_inr, show ¬ ((l - k) + c.1 < l - k) by omega, ↓reduceDIte]
                    exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
                right_inv := fun a ↦ by
                  by_cases h1 : a.1 < l - k
                  · simp [h1]
                  · simp only [h1, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
            rw [← eA.prod_comp, Fintype.prod_sum_type]
            have hhi : (∏ c : Fin (x + l - (l - k)), if h1 : l + (eA (Sum.inr c)).1 < n - r then
                bellPairState d (lE (eA (Sum.inr c)),
                  R1 ⟨l + (eA (Sum.inr c)).1 + r - (l + x), by omega⟩)
                  (lE (eA (Sum.inr c)), R2 ⟨l + (eA (Sum.inr c)).1 + r - (l + x), by omega⟩)
                else 1) = 1 := Finset.prod_eq_one fun c _ ↦ by
              have hge : ¬ (l + (eA (Sum.inr c)).1 < n - r) := by
                simp only [eA, Equiv.coe_fn_mk, Sum.elim_inr]; omega
              simp [hge]
            rw [hhi, mul_one]
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            simp only [eBell, eA, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, e,
              activeWireEquiv_symm_apply, show ¬ (l + m.1 < l) by omega,
              show ¬ (l + m.1 + r < l + x) by omega, show l + m.1 < n - r by omega, ↓reduceDIte]
            have hm1 : (⟨l + m.1 - l, by omega⟩ : Fin (x + l)) = ⟨m.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hm1]
          have hB3 : (∏ m : Fin (l - k), bellPairState d
                ((e.symm ((L1, R1), (lE, rE))).1 ⟨(eBell (Sum.inr m)).1, by omega⟩,
                 (e.symm ((L1, R1), (lE, rE))).2 ⟨(eBell (Sum.inr m)).1 + r, by omega⟩)
                ((e.symm ((L2, R2), (lE, rE))).1 ⟨(eBell (Sum.inr m)).1, by omega⟩,
                 (e.symm ((L2, R2), (lE, rE))).2 ⟨(eBell (Sum.inr m)).1 + r, by omega⟩)) =
              ∏ b : Fin (l + x), if h1 : b.1 < r then 1 else
                bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)
                  (L2 (Fin.rev ⟨b.1 - r, by omega⟩), rE b) := by
            let eB : Fin r ⊕ Fin (l - k) ≃ Fin (l + x) :=
              { toFun := Sum.elim (fun c ↦ ⟨c.1, by omega⟩) (fun m ↦ ⟨r + m.1, by omega⟩)
                invFun := fun b ↦ if h1 : b.1 < r then Sum.inl ⟨b.1, h1⟩
                  else Sum.inr ⟨b.1 - r, by omega⟩
                left_inv := fun s ↦ by
                  rcases s with c | m
                  · simp [c.2]
                  · simp only [Sum.elim_inr, show ¬ (r + m.1 < r) by omega, ↓reduceDIte]
                    exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
                right_inv := fun b ↦ by
                  by_cases h1 : b.1 < r
                  · simp [h1]
                  · simp only [h1, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
            rw [← eB.prod_comp, Fintype.prod_sum_type]
            have hlo : (∏ c : Fin r, if h1 : (eB (Sum.inl c)).1 < r then 1 else
                bellPairState d (L1 (Fin.rev ⟨(eB (Sum.inl c)).1 - r, by omega⟩),
                  rE (eB (Sum.inl c)))
                  (L2 (Fin.rev ⟨(eB (Sum.inl c)).1 - r, by omega⟩), rE (eB (Sum.inl c)))) = 1 :=
              Finset.prod_eq_one fun c _ ↦ by simp [eB, c.2]
            rw [hlo, one_mul]
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            simp only [eBell, eB, Equiv.coe_fn_mk, Sum.elim_inr, e, activeWireEquiv_symm_apply,
              show m.1 < l by omega, show m.1 + r < l + x by omega, show ¬ (r + m.1 < r) by omega,
              ↓reduceDIte]
            have hm1 : (⟨m.1 + r, by omega⟩ : Fin (l + x)) = ⟨r + m.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hm2 : (⟨r + m.1 - r, by omega⟩ : Fin l) = ⟨m.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hm1, hm2]
          rw [hB1, hB2, hB3]
        · have hA1 : (∏ a : Fin (x + l), if h1 : l + a.1 < n - r then
              bellPairState d (lE a, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
                (lE a, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else 1) = 1 :=
            Finset.prod_eq_one fun a _ ↦ by
              have hge : ¬ (l + a.1 < n - r) := by omega
              simp [hge]
          have hB1 : (∏ b : Fin (l + x), if h1 : b.1 < r then 1 else
              bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)
                (L2 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)) = 1 :=
            Finset.prod_eq_one fun b _ ↦ by
              have hlt : b.1 < r := by omega
              simp [hlt]
          rw [hA1, hB1, mul_one, mul_one]
          let eK : Fin k ≃ Fin (n - r) := finCongr (by omega)
          rw [← eK.prod_comp]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [eK, finCongr_apply, Fin.val_cast, e, activeWireEquiv_symm_apply,
            show j.1 < l by omega, show ¬ (j.1 + r < l + x) by omega, ↓reduceDIte]
          have hL1 : L1 (Fin.rev ⟨j.1, by omega⟩) = (p1 j).1 := by
            have : (Fin.rev ⟨j.1, by omega⟩ : Fin l) = idxL (Sum.inr j) :=
              Fin.ext (by dsimp [idxL, Fin.rev]; omega)
            rw [this]; simp [L1, e_k]
          have hL2 : L2 (Fin.rev ⟨j.1, by omega⟩) = (p2 j).1 := by
            have : (Fin.rev ⟨j.1, by omega⟩ : Fin l) = idxL (Sum.inr j) :=
              Fin.ext (by dsimp [idxL, Fin.rev]; omega)
            rw [this]; simp [L2, e_k]
          have hR1 : R1 ⟨j.1 + r - (l + x), by omega⟩ = (p1 j).2 := by
            have : (⟨j.1 + r - (l + x), by omega⟩ : Fin l) = idxR (Sum.inr j) :=
              Fin.ext (by dsimp [idxR]; omega)
            rw [this]; simp [R1, e_k]
          have hR2 : R2 ⟨j.1 + r - (l + x), by omega⟩ = (p2 j).2 := by
            have : (⟨j.1 + r - (l + x), by omega⟩ : Fin l) = idxR (Sum.inr j) :=
              Fin.ext (by dsimp [idxR]; omega)
            rw [this]; simp [R2, e_k]
          rw [hL1, hL2, hR1, hR2]
      rw [hR_prod, hL_prod, hB_prod]
      have hmergeA : (∏ a : Fin (x + l), if n - r ≤ l + a.1 then (d : ℂ)⁻¹ else 1) *
          (∏ a : Fin (x + l), if h1 : l + a.1 < n - r then
            bellPairState d (lE a, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
              (lE a, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else 1) =
          ∏ a : Fin (x + l), if h1 : l + a.1 < n - r then
            bellPairState d (lE a, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
              (lE a, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else (d : ℂ)⁻¹ := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        by_cases h1 : l + a.1 < n - r
        · simp [h1, show ¬ (n - r ≤ l + a.1) by omega]
        · simp [h1, show n - r ≤ l + a.1 by omega]
      have hmergeB : (∏ b : Fin (l + x), if b.1 < r then (d : ℂ)⁻¹ else 1) *
          (∏ b : Fin (l + x), if h1 : b.1 < r then 1 else
            bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)
              (L2 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)) =
          ∏ b : Fin (l + x), if h1 : b.1 < r then (d : ℂ)⁻¹ else
            bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)
              (L2 (Fin.rev ⟨b.1 - r, by omega⟩), rE b) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        by_cases h1 : b.1 < r <;> simp [h1]
      rw [← hmergeA, ← hmergeB]; ring
    have hsum_split : (∑ lE : Fin (x + l) → Fin d, ∑ rE : Fin (l + x) → Fin d,
        (∏ v : Fin n, if v.1 < r then
          if (e.symm ((L1, R1), (lE, rE))).2 v = (e.symm ((L2, R2), (lE, rE))).2 v then (d : ℂ)⁻¹
          else 0 else 1) *
        (∏ u : Fin n, if n - r ≤ u.1 then
          if (e.symm ((L1, R1), (lE, rE))).1 u = (e.symm ((L2, R2), (lE, rE))).1 u then (d : ℂ)⁻¹
          else 0 else 1) *
        (∏ u : Fin (n - r), bellPairState d
          ((e.symm ((L1, R1), (lE, rE))).1 ⟨u.1, by omega⟩,
           (e.symm ((L1, R1), (lE, rE))).2 ⟨u.1 + r, by omega⟩)
          ((e.symm ((L2, R2), (lE, rE))).1 ⟨u.1, by omega⟩,
           (e.symm ((L2, R2), (lE, rE))).2 ⟨u.1 + r, by omega⟩))) =
        ((∏ m : Fin (l - k), if r ≤ l + x then (1 : ℂ)
            else if u1 (eUnpIdx (Sum.inl m)) = u2 (eUnpIdx (Sum.inl m)) then (d : ℂ)⁻¹ else 0) *
         (∏ m : Fin (l - k), if r ≤ l + x then (1 : ℂ)
            else if u1 (eUnpIdx (Sum.inr m)) = u2 (eUnpIdx (Sum.inr m)) then (d : ℂ)⁻¹ else 0) *
         (∏ j : Fin k, bellPairState d (p1 j) (p2 j))) *
        (∑ lE : Fin (x + l) → Fin d, ∏ a : Fin (x + l),
          if h : l + a.1 < n - r then
            bellPairState d (lE a, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
              (lE a, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else (d : ℂ)⁻¹) *
        (∑ rE : Fin (l + x) → Fin d, ∏ b : Fin (l + x),
          if h : b.1 < r then (d : ℂ)⁻¹ else
            bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)
              (L2 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)) := by
      trans (∑ lE : Fin (x + l) → Fin d, ∑ rE : Fin (l + x) → Fin d,
        ((∏ m : Fin (l - k), if r ≤ l + x then (1 : ℂ)
            else if u1 (eUnpIdx (Sum.inl m)) = u2 (eUnpIdx (Sum.inl m)) then (d : ℂ)⁻¹ else 0) *
         (∏ m : Fin (l - k), if r ≤ l + x then (1 : ℂ)
            else if u1 (eUnpIdx (Sum.inr m)) = u2 (eUnpIdx (Sum.inr m)) then (d : ℂ)⁻¹ else 0) *
         (∏ j : Fin k, bellPairState d (p1 j) (p2 j))) *
        (∏ a : Fin (x + l),
          if h : l + a.1 < n - r then
            bellPairState d (lE a, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
              (lE a, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else (d : ℂ)⁻¹) *
        (∏ b : Fin (l + x),
          if h : b.1 < r then (d : ℂ)⁻¹ else
            bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)
              (L2 (Fin.rev ⟨b.1 - r, by omega⟩), rE b)))
      · exact Finset.sum_congr rfl fun lE _ ↦ Finset.sum_congr rfl fun rE _ ↦ hsplit_term lE rE
      · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum_split]
    rw [← Fintype.prod_sum (fun (a : Fin (x + l)) (z : Fin d) ↦
          if h : l + a.1 < n - r then
            bellPairState d (z, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
              (z, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else (d : ℂ)⁻¹),
        ← Fintype.prod_sum (fun (b : Fin (l + x)) (z : Fin d) ↦
          if h : b.1 < r then (d : ℂ)⁻¹ else
            bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), z)
              (L2 (Fin.rev ⟨b.1 - r, by omega⟩), z))]
    have hsumA : (∏ a : Fin (x + l), ∑ z : Fin d, if h : l + a.1 < n - r then
          bellPairState d (z, R1 ⟨l + a.1 + r - (l + x), by omega⟩)
            (z, R2 ⟨l + a.1 + r - (l + x), by omega⟩) else (d : ℂ)⁻¹) =
        ∏ m : Fin (l - k), if r ≤ l + x then
          if u1 (eUnpIdx (Sum.inr m)) = u2 (eUnpIdx (Sum.inr m)) then (d : ℂ)⁻¹ else 0 else 1 := by
      by_cases h : r ≤ l + x
      · let eA : Fin (l - k) ⊕ Fin (x + l - (l - k)) ≃ Fin (x + l) :=
          { toFun := Sum.elim (fun m ↦ ⟨m.1, by omega⟩) (fun c ↦ ⟨(l - k) + c.1, by omega⟩)
            invFun := fun a ↦ if h1 : a.1 < l - k then Sum.inl ⟨a.1, h1⟩
              else Sum.inr ⟨a.1 - (l - k), by omega⟩
            left_inv := fun s ↦ by
              rcases s with m | c
              · simp [m.2]
              · simp only [Sum.elim_inr, show ¬ ((l - k) + c.1 < l - k) by omega, ↓reduceDIte]
                exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
            right_inv := fun a ↦ by
              by_cases h1 : a.1 < l - k
              · simp [h1]
              · simp only [h1, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
        rw [← eA.prod_comp, Fintype.prod_sum_type]
        have hhi : (∏ c : Fin (x + l - (l - k)), ∑ z : Fin d,
            if h1 : l + (eA (Sum.inr c)).1 < n - r then
              bellPairState d (z, R1 ⟨l + (eA (Sum.inr c)).1 + r - (l + x), by omega⟩)
                (z, R2 ⟨l + (eA (Sum.inr c)).1 + r - (l + x), by omega⟩) else (d : ℂ)⁻¹) = 1 :=
          Finset.prod_eq_one fun c _ ↦ by
            have hge : ¬ (l + (eA (Sum.inr c)).1 < n - r) := by
              simp only [eA, Equiv.coe_fn_mk, Sum.elim_inr]; omega
            simp [hge, hd_inv]
        rw [hhi, mul_one]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        simp only [eA, Equiv.coe_fn_mk, Sum.elim_inl, show l + m.1 < n - r by omega, ↓reduceDIte,
          h, ↓reduceIte, sum_bellPairState_left]
        have hidx : (⟨l + m.1 + r - (l + x), by omega⟩ : Fin l) = idxR (Sum.inl m) :=
          Fin.ext (by dsimp [idxR]; simp [h]; omega)
        rw [hidx]; simp [R1, R2, e_k]
      · simp only [h, ↓reduceIte, Finset.prod_const_one]
        exact Finset.prod_eq_one fun a _ ↦ by
          have hge : ¬ (l + a.1 < n - r) := by omega
          simp [hge, hd_inv]
    have hsumB : (∏ b : Fin (l + x), ∑ z : Fin d, if h : b.1 < r then (d : ℂ)⁻¹ else
          bellPairState d (L1 (Fin.rev ⟨b.1 - r, by omega⟩), z)
            (L2 (Fin.rev ⟨b.1 - r, by omega⟩), z)) =
        ∏ m : Fin (l - k), if r ≤ l + x then
          if u1 (eUnpIdx (Sum.inl m)) = u2 (eUnpIdx (Sum.inl m)) then (d : ℂ)⁻¹ else 0 else 1 := by
      by_cases h : r ≤ l + x
      · let eB : Fin r ⊕ Fin (l - k) ≃ Fin (l + x) :=
          { toFun := Sum.elim (fun c ↦ ⟨c.1, by omega⟩) (fun m ↦ ⟨r + m.1, by omega⟩)
            invFun := fun b ↦ if h1 : b.1 < r then Sum.inl ⟨b.1, h1⟩
              else Sum.inr ⟨b.1 - r, by omega⟩
            left_inv := fun s ↦ by
              rcases s with c | m
              · simp [c.2]
              · simp only [Sum.elim_inr, show ¬ (r + m.1 < r) by omega, ↓reduceDIte]
                exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
            right_inv := fun b ↦ by
              by_cases h1 : b.1 < r
              · simp [h1]
              · simp only [h1, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
        rw [← eB.prod_comp, Fintype.prod_sum_type]
        have hlo : (∏ c : Fin r, ∑ z : Fin d, if h1 : (eB (Sum.inl c)).1 < r then (d : ℂ)⁻¹ else
            bellPairState d (L1 (Fin.rev ⟨(eB (Sum.inl c)).1 - r, by omega⟩), z)
              (L2 (Fin.rev ⟨(eB (Sum.inl c)).1 - r, by omega⟩), z)) = 1 :=
          Finset.prod_eq_one fun c _ ↦ by simp [eB, c.2, hd_inv]
        rw [hlo, one_mul]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        simp only [eB, Equiv.coe_fn_mk, Sum.elim_inr, show ¬ (r + m.1 < r) by omega, ↓reduceDIte,
          h, ↓reduceIte, sum_bellPairState_right]
        have hidx : (Fin.rev ⟨r + m.1 - r, by omega⟩ : Fin l) = idxL (Sum.inl m) :=
          Fin.ext (by dsimp [idxL, Fin.rev]; simp [h])
        rw [hidx]; simp [L1, L2, e_k]
      · simp only [h, ↓reduceIte, Finset.prod_const_one]
        exact Finset.prod_eq_one fun b _ ↦ by
          have hlt : b.1 < r := by omega
          simp [hlt, hd_inv]
    rw [hsumA, hsumB]
    have hprod_unp :
        (∏ i : Fin (2 * l - 2 * k), if u1 i = u2 i then ((((d : ℝ)⁻¹ : ℝ) : ℂ)) else 0) =
        (∏ m : Fin (l - k), if u1 (eUnpIdx (Sum.inl m)) = u2 (eUnpIdx (Sum.inl m))
          then (d : ℂ)⁻¹ else 0) *
        (∏ m : Fin (l - k), if u1 (eUnpIdx (Sum.inr m)) = u2 (eUnpIdx (Sum.inr m))
          then (d : ℂ)⁻¹ else 0) := by
      rw [← eUnpIdx.prod_comp, Fintype.prod_sum_type]; push_cast; rfl
    trans (((∏ m : Fin (l - k), if u1 (eUnpIdx (Sum.inl m)) = u2 (eUnpIdx (Sum.inl m))
          then (d : ℂ)⁻¹ else 0) *
        (∏ m : Fin (l - k), if u1 (eUnpIdx (Sum.inr m)) = u2 (eUnpIdx (Sum.inr m))
          then (d : ℂ)⁻¹ else 0)) * ∏ j : Fin k, bellPairState d (p1 j) (p2 j))
    · by_cases h : r ≤ l + x
      · simp only [h, ↓reduceIte, Finset.prod_const_one, one_mul]; ring
      · simp only [h, ↓reduceIte, Finset.prod_const_one, mul_one]
    · exact congrArg (· * ∏ j : Fin k, bellPairState d (p1 j) (p2 j)) hprod_unp.symm
  exact blockDephase_submatrix_splitPairConfigEquiv hC.projLeft hC.projRight idxL idxR eUnpIdx ρ₀
    hρ₀

end Papers.arxiv_2408_16750
