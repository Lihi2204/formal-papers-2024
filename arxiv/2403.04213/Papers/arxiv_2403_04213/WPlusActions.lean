module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v2), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04213.VirPrelims

/-!
# $\mathcal{W}(1)$-Actions on Free Rank-One $\mathcal{U}(\mathfrak{h})$-Modules

Formalization of the $\mathcal{W}(1)$-action formulas on monomials $t^k$ and on $1$ from
Section 3 of Chunguang Xia, Tianyu Ma, Xiao Dong, and Mingjing Zhang, *Representations of
non-finitely graded Lie algebras related to Virasoro algebra* (`arXiv:2403.04213v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».lemma_w1_action_on_tk`: inductive expansion of
  $L_{i,m} \cdot t^k$ in terms of $(t - i)^{k-s} (L_{i,m-s} \cdot 1)$
  (`\label{w1-action-on-tk}`, `\eqref{claim-relation}`).
- `Papers.«arxiv-2403.04213».lemma_w1_action_on_1`: explicit formula
  $L_{i,m} \cdot 1 = \lambda^i \beta^{m-1}(m\alpha - i\alpha\beta + \beta t)$ for $m \ge 1$
  and $L_{i,0} \cdot 1 = \lambda^i (t - i\alpha)$ (`\label{w1-action-on-1}`).

## Source correspondence

- `main.tex`: Section 3 (`L376–L487`), `\label{w1-action-on-tk}`,
  `\eqref{claim-relation}`, `\label{w1-action-on-1}`, `\eqref{w+4.3}`, `\eqref{w+4.4}`,
  `\eqref{w+4.22}`.
-/

public section

namespace Papers.arxiv_2403_04213

/-! ### Action helpers on polynomial models -/

private abbrev VirAction (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WPlus M] (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) : Prop :=
  ∀ (i : ℤ) (k : ℕ),
    φ ⁅WAlg.gen .plus i 0, φ.symm (Polynomial.X ^ k)⁆ =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ k

private noncomputable abbrev W1ActionOnOne (lam α β : ℂ) (i : ℤ) (m : ℕ) : Polynomial ℂ :=
  Polynomial.C (lam ^ i) *
    if m = 0 then (Polynomial.X - Polynomial.C ((i : ℂ) * α))
    else Polynomial.C (β ^ (m - 1)) *
      (Polynomial.C ((m : ℂ) * α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X)

private lemma W1ActionOnOne_eq (lam α β : ℂ) (i : ℤ) (k : ℕ) :
    W1ActionOnOne lam α β i (k + 1) =
      Polynomial.C (lam ^ i * (((k + 1 : ℕ) : ℂ) * α * β ^ k - (i : ℂ) * α * β ^ (k + 1))) +
        Polynomial.C (lam ^ i * β ^ (k + 1)) * Polynomial.X := by
  simp only [W1ActionOnOne, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [pow_succ β k]
  simp only [map_mul, map_sub]
  ring

section Helpers

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule WPlus M] [LieModule ℂ WPlus M]

private lemma action_gen_zero (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ)
    (hVir : VirAction M φ lam α) (i : ℤ) (f : Polynomial ℂ) :
    φ ⁅WAlg.gen .plus i 0, φ.symm f⁆ =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        f.comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, lie_add, map_add, hp, hq, Polynomial.add_comp, mul_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, lie_smul,
      map_smul, hVir i k, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
    ring

private lemma action_gen_zero_zero (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ)
    (hVir : VirAction M φ lam α) (f : Polynomial ℂ) :
    φ ⁅WAlg.gen .plus 0 0, φ.symm f⁆ = Polynomial.X * f := by
  rw [action_gen_zero φ lam α hVir 0 f]
  simp

private lemma action_mul_X (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ)
    (hVir : VirAction M φ lam α) (i : ℤ) (m : ℕ) (f : Polynomial ℂ) :
    φ ⁅WAlg.gen .plus i m, φ.symm (Polynomial.X * f)⁆ =
      (Polynomial.X - Polynomial.C (i : ℂ)) * φ ⁅WAlg.gen .plus i m, φ.symm f⁆ +
        (m : ℂ) • φ ⁅WAlg.gen .plus i (m - 1), φ.symm f⁆ := by
  have hX : φ.symm (Polynomial.X * f) = ⁅WAlg.gen .plus 0 0, φ.symm f⁆ := by
    apply φ.injective
    rw [φ.apply_symm_apply, action_gen_zero_zero φ lam α hVir f]
  rw [hX, leibniz_lie (WAlg.gen .plus i m) (WAlg.gen .plus 0 0) (φ.symm f)]
  have hbr : ⁅WAlg.gen .plus i m, WAlg.gen .plus 0 0⁆ =
      (-(i : ℂ)) • WAlg.gen .plus i m + (m : ℂ) • WAlg.gen .plus i (m - 1) := by
    rw [WAlg.bracket_wPlus_gen]; simp
  have h00 : φ ⁅WAlg.gen .plus 0 0, ⁅WAlg.gen .plus i m, φ.symm f⁆⁆ =
      Polynomial.X * φ ⁅WAlg.gen .plus i m, φ.symm f⁆ := by
    conv_lhs => rw [← φ.symm_apply_apply ⁅WAlg.gen .plus i m, φ.symm f⁆]
    exact action_gen_zero_zero φ lam α hVir _
  rw [hbr, map_add, add_lie, smul_lie, smul_lie, map_add, map_smul, map_smul, h00,
    Polynomial.smul_eq_C_mul, Polynomial.C_neg]
  ring_nf

private lemma action_linear (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ)
    (hVir : VirAction M φ lam α) (i : ℤ) (m : ℕ) (c₀ c₁ : ℂ) :
    φ ⁅WAlg.gen .plus i m, φ.symm (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X)⁆ =
      Polynomial.C c₀ * φ ⁅WAlg.gen .plus i m, φ.symm 1⁆ +
        Polynomial.C c₁ *
          ((Polynomial.X - Polynomial.C (i : ℂ)) * φ ⁅WAlg.gen .plus i m, φ.symm 1⁆ +
            (m : ℂ) • φ ⁅WAlg.gen .plus i (m - 1), φ.symm 1⁆) := by
  have h0 : Polynomial.C c₀ = c₀ • (1 : Polynomial ℂ) := by simp [Polynomial.smul_eq_C_mul]
  have h1 : Polynomial.C c₁ * Polynomial.X = c₁ • Polynomial.X := by
    simp [Polynomial.smul_eq_C_mul]
  conv_lhs => rw [h0, h1]
  rw [map_add, map_smul, map_smul, lie_add, lie_smul, lie_smul, map_add, map_smul, map_smul]
  have hX : φ ⁅WAlg.gen .plus i m, φ.symm Polynomial.X⁆ =
      (Polynomial.X - Polynomial.C (i : ℂ)) * φ ⁅WAlg.gen .plus i m, φ.symm 1⁆ +
        (m : ℂ) • φ ⁅WAlg.gen .plus i (m - 1), φ.symm 1⁆ := by
    simpa only [mul_one] using action_mul_X φ lam α hVir i m 1
  rw [hX, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]

omit [LieModule ℂ WPlus M] in
private lemma action_bracket_eq (φ : M ≃ₗ[ℂ] Polynomial ℂ) (x y : WPlus) (f : Polynomial ℂ) :
    φ ⁅⁅x, y⁆, φ.symm f⁆ =
      φ ⁅x, φ.symm (φ ⁅y, φ.symm f⁆)⁆ - φ ⁅y, φ.symm (φ ⁅x, φ.symm f⁆)⁆ := by
  rw [φ.symm_apply_apply, φ.symm_apply_apply]
  have hsub : ⁅⁅x, y⁆, φ.symm f⁆ = ⁅x, ⁅y, φ.symm f⁆⁆ - ⁅y, ⁅x, φ.symm f⁆⁆ :=
    eq_sub_of_add_eq (leibniz_lie x y (φ.symm f)).symm
  rw [hsub, map_sub]

end Helpers

/-! ### Action of `L_{i,m}` on monomials `t^k` -/

private noncomputable def tkCoeff (m k s : ℕ) : ℂ :=
  (s.factorial : ℂ) * (m.choose s : ℂ) * (k.choose s : ℂ)

private lemma tkCoeff_zero (m k : ℕ) : tkCoeff m k 0 = 1 := by simp [tkCoeff]

private lemma tkCoeff_succ_add (m k s : ℕ) (hm : 1 ≤ m) :
    (m : ℂ) * tkCoeff (m - 1) k s + tkCoeff m k (s + 1) = tkCoeff m (k + 1) (s + 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [tkCoeff, Nat.add_sub_cancel]
  have hm_ch : ((m' + 1 : ℕ) : ℂ) * (m'.choose s : ℂ) =
      ((m' + 1).choose (s + 1) : ℂ) * ((s + 1 : ℕ) : ℂ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m' s
  have hk_ch : (k.choose s : ℂ) + (k.choose (s + 1) : ℂ) = ((k + 1).choose (s + 1) : ℂ) := by
    exact_mod_cast (Nat.choose_succ_succ' k s).symm
  have hfac : (((s + 1).factorial : ℕ) : ℂ) = ((s + 1 : ℕ) : ℂ) * (s.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ s
  rw [← hk_ch, hfac]
  calc
    ((m' + 1 : ℕ) : ℂ) * ((s.factorial : ℂ) * (m'.choose s : ℂ) * (k.choose s : ℂ)) +
        ((s + 1 : ℕ) : ℂ) * (s.factorial : ℂ) * ((m' + 1).choose (s + 1) : ℂ) *
          (k.choose (s + 1) : ℂ)
        = (s.factorial : ℂ) * (((m' + 1 : ℕ) : ℂ) * (m'.choose s : ℂ)) * (k.choose s : ℂ) +
            ((s + 1 : ℕ) : ℂ) * (s.factorial : ℂ) * ((m' + 1).choose (s + 1) : ℂ) *
              (k.choose (s + 1) : ℂ) := by ring
    _ = _ := by rw [hm_ch]; ring

private lemma tkCoeff_top (m k : ℕ) (hm : k + 1 ≤ m) :
    (m : ℂ) * tkCoeff (m - 1) k k = tkCoeff m (k + 1) (k + 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  simp only [tkCoeff, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, mul_one]
  have hm_ch : ((m' + 1 : ℕ) : ℂ) * (m'.choose k : ℂ) =
      ((m' + 1).choose (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m' k
  have hfac : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ k
  rw [mul_left_comm ((m' + 1 : ℕ) : ℂ), hm_ch, hfac]
  ring

private lemma tk_sum_shift {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WPlus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (i : ℤ) (m k N : ℕ) (hNk : N ≤ k) :
    (∑ s ∈ Finset.range (N + 1),
      (Polynomial.X - Polynomial.C (i : ℂ)) *
        (tkCoeff m k s •
          ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) *
            φ ⁅WAlg.gen .plus i (m - s), φ.symm 1⁆))) =
      (∑ s ∈ Finset.range N,
        tkCoeff m k (s + 1) •
          ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) *
            φ ⁅WAlg.gen .plus i (m - (s + 1)), φ.symm 1⁆)) +
        tkCoeff m (k + 1) 0 •
          ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - 0) *
            φ ⁅WAlg.gen .plus i (m - 0), φ.symm 1⁆) := by
  rw [Finset.sum_range_succ']
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rw [Algebra.mul_smul_comm, ← mul_assoc, ← pow_succ', show k - (s + 1) + 1 = k - s by omega]
  · rw [Algebra.mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.sub_zero, Nat.sub_zero,
      Nat.sub_zero, tkCoeff_zero, tkCoeff_zero]

private lemma tk_sum_combine {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WPlus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (i : ℤ) (m k N : ℕ) (hm : 1 ≤ m) :
    (∑ s ∈ Finset.range N,
      tkCoeff m k (s + 1) •
        ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) *
          φ ⁅WAlg.gen .plus i (m - (s + 1)), φ.symm 1⁆)) +
    (∑ s ∈ Finset.range N,
      ((m : ℂ) * tkCoeff (m - 1) k s) •
        ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) *
          φ ⁅WAlg.gen .plus i (m - (s + 1)), φ.symm 1⁆)) =
    ∑ s ∈ Finset.range N,
      tkCoeff m (k + 1) (s + 1) •
        ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - (s + 1)) *
          φ ⁅WAlg.gen .plus i (m - (s + 1)), φ.symm 1⁆) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← add_smul, add_comm (tkCoeff m k (s + 1)), tkCoeff_succ_add m k s hm,
    Nat.succ_sub_succ_eq_sub]

/-- Explicit expansion of the $\mathcal{W}(1)$-action of $L_{i,m}$ on monomials $t^k$ in terms
of $L_{i,m-s} \cdot 1$. -/
theorem lemma_w1_action_on_tk
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WPlus M] [LieModule ℂ WPlus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .plus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) (m k : ℕ) :
    φ ⁅WAlg.gen .plus i m, φ.symm (Polynomial.X ^ k)⁆ =
      ∑ s ∈ Finset.range (min m k + 1),
        (s.factorial : ℂ) •
          (((m.choose s : ℂ) * (k.choose s : ℂ)) •
            ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) *
              φ ⁅WAlg.gen .plus i (m - s), φ.symm 1⁆)) := by
  have hrw : ∀ m' k',
      (∑ s ∈ Finset.range (min m' k' + 1),
        (s.factorial : ℂ) •
          (((m'.choose s : ℂ) * (k'.choose s : ℂ)) •
            ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k' - s) *
              φ ⁅WAlg.gen .plus i (m' - s), φ.symm 1⁆))) =
      ∑ s ∈ Finset.range (min m' k' + 1),
        tkCoeff m' k' s •
          ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k' - s) *
            φ ⁅WAlg.gen .plus i (m' - s), φ.symm 1⁆) := by
    intro m' k'; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [smul_smul, tkCoeff]; ring_nf
  rw [hrw m k]
  induction k generalizing m with
  | zero => simp [tkCoeff_zero]
  | succ k ih =>
    rw [pow_succ', action_mul_X φ lam α hVir i m (Polynomial.X ^ k), ih m, ih (m - 1)]
    by_cases hm0 : m = 0
    · subst hm0; simp [tkCoeff_zero, pow_succ', mul_assoc]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm_sub : ∀ s, m - 1 - s = m - (s + 1) := fun s ↦ by omega
      by_cases hmk : m < k + 1
      · rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega),
          Nat.sub_add_cancel hm1, Finset.mul_sum, Finset.smul_sum,
          tk_sum_shift φ i m k m (by omega)]
        simp_rw [smul_smul, hm_sub]
        rw [Finset.sum_range_succ', add_right_comm, tk_sum_combine φ i m k m hm1]
      · have hm_ge : k + 1 ≤ m := by omega
        rw [min_eq_right (by omega), min_eq_right (by omega), min_eq_right hm_ge,
          Finset.mul_sum, Finset.smul_sum, tk_sum_shift φ i m k k (le_refl k)]
        conv_lhs => arg 2; rw [Finset.sum_range_succ]
        simp_rw [smul_smul, hm_sub]
        rw [tkCoeff_top m k hm_ge, Nat.sub_self, Finset.sum_range_succ, Nat.sub_self,
          Finset.sum_range_succ', ← tk_sum_combine φ i m k k hm1]
        abel

/-! ### Action of `L_{i,m}` on `1` -/

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.choose_succ_succ', mul_add, Nat.choose_one_right, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma poly_expand_comp (P : Polynomial ℂ) (K : ℕ) (hdeg : P.natDegree ≤ K) (c : ℂ) :
    P.comp (Polynomial.X + Polynomial.C c) =
      ∑ r ∈ Finset.range (K + 1),
        Polynomial.C (P.coeff r) * (Polynomial.X + Polynomial.C c) ^ r := by
  conv_lhs => rw [Polynomial.as_sum_range' P (K + 1) (by omega), Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp]

private lemma coeff_comp_X_add_C (P : Polynomial ℂ) (K n : ℕ) (hdeg : P.natDegree ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff n =
      ∑ r ∈ Finset.range (K + 1), P.coeff r * (c ^ (r - n) * (r.choose n : ℂ)) := by
  rw [poly_expand_comp P K hdeg c, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]

private lemma coeff_comp_top (P : Polynomial ℂ) (K : ℕ) (hdeg : P.natDegree ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff K = P.coeff K := by
  rw [coeff_comp_X_add_C P K K hdeg c, Finset.sum_range_succ,
    Finset.sum_eq_zero fun r hr ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]]
  simp

private lemma coeff_comp_sub_one (P : Polynomial ℂ) (K : ℕ) (hdeg : P.natDegree ≤ K)
    (hK : 1 ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff (K - 1) =
      P.coeff (K - 1) + P.coeff K * (c * (K : ℂ)) := by
  have h1 : K = (K - 1) + 1 := by omega
  rw [coeff_comp_X_add_C P K (K - 1) hdeg c, Finset.sum_range_succ]
  conv_lhs => arg 1; rw [h1, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero fun r hr ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]]
  have hch : (K.choose (K - 1) : ℂ) = (K : ℂ) := by
    rw [← Nat.choose_symm (by omega : K - 1 ≤ K), show K - (K - 1) = 1 by omega,
      Nat.choose_one_right]
  simp [show K - (K - 1) = 1 by omega, hch]

private lemma coeff_comp_sub_two (P : Polynomial ℂ) (K : ℕ) (hdeg : P.natDegree ≤ K)
    (hK : 2 ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff (K - 2) =
      P.coeff (K - 2) + P.coeff (K - 1) * (c * ((K - 1 : ℕ) : ℂ)) +
        P.coeff K * (c ^ 2 * (K.choose (K - 2) : ℂ)) := by
  have hsum1 : ∀ f : ℕ → ℂ,
      ∑ r ∈ Finset.range K, f r = (∑ r ∈ Finset.range (K - 1), f r) + f (K - 1) :=
    fun f ↦ by conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
  have hsum2 : ∀ f : ℕ → ℂ,
      ∑ r ∈ Finset.range (K - 1), f r = (∑ r ∈ Finset.range (K - 2), f r) + f (K - 2) :=
    fun f ↦ by conv_lhs => rw [show K - 1 = (K - 2) + 1 by omega, Finset.sum_range_succ]
  rw [coeff_comp_X_add_C P K (K - 2) hdeg c, Finset.sum_range_succ, hsum1, hsum2,
    Finset.sum_eq_zero fun r hr ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]]
  have h1m : K - 1 - (K - 2) = 1 := by omega
  have h2m : K - (K - 2) = 2 := by omega
  have hch1 : ((K - 1).choose (K - 2) : ℂ) = ((K - 1 : ℕ) : ℂ) := by
    rw [← Nat.choose_symm (by omega : K - 2 ≤ K - 1), h1m, Nat.choose_one_right]
  rw [h1m, h2m, hch1, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
    pow_one, zero_add]

private lemma poly_eq_linear_of_diff_eq (P : Polynomial ℂ) (γ α : ℂ)
    (hP :
      (2 : Polynomial ℂ) * Polynomial.C γ =
        (Polynomial.X ^ 2 - Polynomial.C (α ^ 2 - α)) *
          ((2 : ℂ) • P - P.comp (Polynomial.X + 1) - P.comp (Polynomial.X - 1)) +
          (2 : ℂ) • P -
          Polynomial.X * (P.comp (Polynomial.X + 1) - P.comp (Polynomial.X - 1))) :
    P = Polynomial.C γ + Polynomial.C (P.coeff 1) * Polynomial.X := by
  have h1c : (Polynomial.X + 1 : Polynomial ℂ) = Polynomial.X + Polynomial.C 1 := by simp
  have hmc : (Polynomial.X - 1 : Polynomial ℂ) = Polynomial.X + Polynomial.C (-1) := by
    simp [sub_eq_add_neg]
  have hdeg : P.natDegree ≤ 1 := by
    by_contra! hgt
    have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
    have hK2 : 2 ≤ P.natDegree := hgt
    set K := P.natDegree
    have hlead : P.coeff K ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    rw [h1c, hmc] at hP
    have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff K) hP
    have hlhs : ((2 : Polynomial ℂ) * Polynomial.C γ).coeff K = 0 := by
      rw [← Polynomial.C_ofNat, ← map_mul, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    set D2 :=
      (2 : ℂ) • P - P.comp (Polynomial.X + Polynomial.C 1) -
        P.comp (Polynomial.X + Polynomial.C (-1))
    set D1 :=
      P.comp (Polynomial.X + Polynomial.C 1) - P.comp (Polynomial.X + Polynomial.C (-1))
    have hrhs_expand :
        ((Polynomial.X ^ 2 - Polynomial.C (α ^ 2 - α)) * D2 + (2 : ℂ) • P -
            Polynomial.X * D1).coeff K =
          (Polynomial.X ^ 2 * D2).coeff K - (Polynomial.C (α ^ 2 - α) * D2).coeff K +
            ((2 : ℂ) • P).coeff K - (Polynomial.X * D1).coeff K := by
      simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_add]
    have hx2 : (Polynomial.X ^ 2 * D2).coeff K = -((K : ℂ) * ((K : ℂ) - 1)) * P.coeff K := by
      have hch : 2 * (K.choose (K - 2) : ℂ) = (K : ℂ) * ((K : ℂ) - 1) := by
        rw [← Nat.choose_symm (by omega : K - 2 ≤ K), show K - (K - 2) = 2 by omega]
        have h2 : (2 * K.choose 2 : ℂ) = ((K * (K - 1) : ℕ) : ℂ) := by
          exact_mod_cast two_mul_choose_two K
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at h2
        simpa using h2
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hK2 h)]
      simp only [D2, Polynomial.coeff_sub, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
        coeff_comp_sub_two P K (le_refl K) hK2]
      calc
        2 * P.coeff (K - 2) -
            (P.coeff (K - 2) + P.coeff (K - 1) * (1 * ((K - 1 : ℕ) : ℂ)) +
              P.coeff K * (1 ^ 2 * (K.choose (K - 2) : ℂ))) -
            (P.coeff (K - 2) + P.coeff (K - 1) * (-1 * ((K - 1 : ℕ) : ℂ)) +
              P.coeff K * ((-1) ^ 2 * (K.choose (K - 2) : ℂ)))
            = -(2 * (K.choose (K - 2) : ℂ)) * P.coeff K := by ring
        _ = -((K : ℂ) * ((K : ℂ) - 1)) * P.coeff K := by rw [hch]
    have hcd2 : (Polynomial.C (α ^ 2 - α) * D2).coeff K = 0 := by
      simp only [D2, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.smul_eq_C_mul,
        coeff_comp_top P K (le_refl K)]
      ring
    have h2p : ((2 : ℂ) • P).coeff K = 2 * P.coeff K := by simp
    have hx1 : (Polynomial.X * D1).coeff K = 2 * (K : ℂ) * P.coeff K := by
      rw [← pow_one Polynomial.X, Polynomial.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ K) h)]
      simp only [D1, Polynomial.coeff_sub, coeff_comp_sub_one P K (le_refl K) (by omega)]
      ring
    rw [hlhs, hrhs_expand, hx2, hcd2, h2p, hx1] at hcoeff
    have hpoly_zero : -(((K - 1 : ℕ) : ℂ) * ((K + 2 : ℕ) : ℂ)) * P.coeff K = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      calc
        -(((K : ℂ) - 1) * ((K : ℂ) + 2)) * P.coeff K
            = -((K : ℂ) * ((K : ℂ) - 1)) * P.coeff K - 0 + 2 * P.coeff K -
                2 * (K : ℂ) * P.coeff K := by ring
        _ = 0 := hcoeff.symm
    have hprod_ne : -(((K - 1 : ℕ) : ℂ) * ((K + 2 : ℕ) : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by omega)))
    exact hlead ((mul_eq_zero.mp hpoly_zero).resolve_left hprod_ne)
  have hlin : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have hsimp :
      (Polynomial.X ^ 2 - Polynomial.C (α ^ 2 - α)) *
          ((2 : ℂ) • P - P.comp (Polynomial.X + 1) - P.comp (Polynomial.X - 1)) +
          (2 : ℂ) • P -
        Polynomial.X * (P.comp (Polynomial.X + 1) - P.comp (Polynomial.X - 1)) =
      Polynomial.C (2 * P.coeff 0) := by
    conv_lhs => rw [hlin]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.smul_eq_C_mul, map_mul, map_ofNat]
    ring
  rw [hsimp] at hP
  have hc0 := congrArg (fun q : Polynomial ℂ ↦ q.coeff 0) hP
  simp only [Polynomial.coeff_ofNat_mul, Polynomial.coeff_C_zero] at hc0
  have h0_eq : P.coeff 0 = γ := (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hc0).symm
  rw [← h0_eq]
  conv_lhs => rw [hlin]
  ring

section CommutatorStep

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WPlus M]

private lemma diff_m_pred_left (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α β : ℂ) (m : ℕ)
    (ih : ∀ j : ℤ, φ ⁅WAlg.gen .plus j m, φ.symm 1⁆ = W1ActionOnOne lam α β j m) (i : ℤ) :
    Polynomial.C (lam ^ i) * (((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus 0 m, φ.symm 1⁆) -
        ((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus i m, φ.symm 1⁆ =
      Polynomial.C (lam ^ i) * Polynomial.C ((i : ℂ) * (((m + 1 : ℕ) : ℂ) * α * β ^ m)) := by
  rw [ih 0, ih i]
  cases m with
  | zero =>
    simp only [W1ActionOnOne, ↓reduceIte, zpow_zero, map_one, one_mul, one_smul, pow_zero,
      mul_one, Int.cast_zero, zero_mul, Nat.cast_one, zero_add, map_mul, map_intCast, map_zero]
    ring
  | succ k =>
    simp only [W1ActionOnOne, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zpow_zero,
      map_one, one_mul, Nat.add_sub_cancel, Int.cast_zero, zero_mul, sub_zero,
      Polynomial.smul_eq_C_mul]
    rw [pow_succ β k]
    simp only [map_mul, map_sub, map_natCast, map_intCast, map_pow]
    ring

private lemma diff_m_pred_right (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α β : ℂ) (hlam : lam ≠ 0)
    (m : ℕ) (ih : ∀ j : ℤ, φ ⁅WAlg.gen .plus j m, φ.symm 1⁆ = W1ActionOnOne lam α β j m)
    (i : ℤ) :
    ((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus 0 m, φ.symm 1⁆ -
        Polynomial.C (lam ^ (-i)) * (((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus i m, φ.symm 1⁆) =
      Polynomial.C ((i : ℂ) * (((m + 1 : ℕ) : ℂ) * α * β ^ m)) := by
  have hleft := congrArg (fun p : Polynomial ℂ ↦ Polynomial.C (lam ^ (-i)) * p)
    (diff_m_pred_left φ lam α β m ih i)
  have hlamC : Polynomial.C (lam ^ (-i)) * Polynomial.C (lam ^ i) = 1 := by
    rw [← map_mul, ← zpow_add₀ hlam, neg_add_cancel, zpow_zero, map_one]
  calc
    ((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus 0 m, φ.symm 1⁆ -
        Polynomial.C (lam ^ (-i)) * (((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus i m, φ.symm 1⁆)
        = Polynomial.C (lam ^ (-i)) *
            (Polynomial.C (lam ^ i) * (((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus 0 m, φ.symm 1⁆) -
              ((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus i m, φ.symm 1⁆) := by
          rw [mul_sub, ← mul_assoc, hlamC, one_mul]
    _ = _ := by rw [hleft, ← mul_assoc, hlamC, one_mul]

variable [LieModule ℂ WPlus M]

private lemma eq_comm_one (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α β : ℂ)
    (hVir : VirAction M φ lam α) (m : ℕ)
    (ih : ∀ j : ℤ, φ ⁅WAlg.gen .plus j m, φ.symm 1⁆ = W1ActionOnOne lam α β j m) (i : ℤ) :
    (i : ℂ) • φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆ =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆ -
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆).comp (Polynomial.X - Polynomial.C (i : ℂ)) +
        Polynomial.C (lam ^ i) * Polynomial.C ((i : ℂ) * (((m + 1 : ℕ) : ℂ) * α * β ^ m)) := by
  have hbr := action_bracket_eq φ (WAlg.gen .plus 0 (m + 1)) (WAlg.gen .plus i 0) 1
  have hleft : ⁅WAlg.gen .plus 0 (m + 1), WAlg.gen .plus i 0⁆ =
      (i : ℂ) • WAlg.gen .plus i (m + 1) + ((m + 1 : ℕ) : ℂ) • WAlg.gen .plus i m := by
    rw [WAlg.bracket_wPlus_gen]; simp
  have h1 : φ ⁅WAlg.gen .plus i 0, φ.symm 1⁆ =
      Polynomial.C (-(lam ^ i * ((i : ℂ) * α))) + Polynomial.C (lam ^ i) * Polynomial.X := by
    have hv := hVir i 0
    simp only [pow_zero, mul_one] at hv
    rw [hv]; simp only [map_neg, map_mul]; ring
  have h2 : φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm (φ ⁅WAlg.gen .plus i 0, φ.symm 1⁆)⁆ =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆ +
        Polynomial.C (lam ^ i) * (((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus 0 m, φ.symm 1⁆) := by
    rw [h1, action_linear φ lam α hVir 0 (m + 1)]
    simp only [Int.cast_zero, map_zero, sub_zero, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul,
      map_neg, map_mul]
    ring
  have h3 :
      φ ⁅WAlg.gen .plus i 0, φ.symm (φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆).comp (Polynomial.X - Polynomial.C (i : ℂ)) :=
    action_gen_zero φ lam α hVir i _
  rw [hleft, add_lie, smul_lie, smul_lie, map_add, map_smul, map_smul, h2, h3] at hbr
  have hsub := congrArg (· - ((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus i m, φ.symm 1⁆) hbr
  rw [add_sub_cancel_right] at hsub
  rw [hsub, ← diff_m_pred_left φ lam α β m ih i]
  abel

private lemma eq_comm_two (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α β : ℂ) (hlam : lam ≠ 0)
    (hVir : VirAction M φ lam α) (m : ℕ)
    (ih : ∀ j : ℤ, φ ⁅WAlg.gen .plus j m, φ.symm 1⁆ = W1ActionOnOne lam α β j m) (i : ℤ) :
    (2 * (i : ℂ)) • φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆ =
      Polynomial.C (lam ^ (-i)) * (Polynomial.X + Polynomial.C ((i : ℂ) * α)) *
          (φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆).comp (Polynomial.X + Polynomial.C (i : ℂ)) -
        Polynomial.C (lam ^ (-i)) *
          (Polynomial.X + Polynomial.C ((i : ℂ) * α) - Polynomial.C (i : ℂ)) *
          φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆ +
        Polynomial.C ((i : ℂ) * (((m + 1 : ℕ) : ℂ) * α * β ^ m)) := by
  have hbr := action_bracket_eq φ (WAlg.gen .plus (-i) 0) (WAlg.gen .plus i (m + 1)) 1
  have hleft : ⁅WAlg.gen .plus (-i) 0, WAlg.gen .plus i (m + 1)⁆ =
      (2 * (i : ℂ)) • WAlg.gen .plus 0 (m + 1) - ((m + 1 : ℕ) : ℂ) • WAlg.gen .plus 0 m := by
    rw [WAlg.bracket_wPlus_gen]
    have hi : -i + i = 0 := neg_add_cancel i
    have hc1 : ((i - -i : ℤ) : ℂ) = 2 * (i : ℂ) := by push_cast; ring
    have hc2 : (((0 : ℕ) - (m + 1 : ℕ) : ℤ) : ℂ) = -((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hi, hc1, hc2, zero_add, sub_eq_add_neg, neg_smul]; simp
  have h1 : φ ⁅WAlg.gen .plus (-i) 0, φ.symm 1⁆ =
      Polynomial.C (lam ^ (-i) * ((i : ℂ) * α)) + Polynomial.C (lam ^ (-i)) * Polynomial.X := by
    have hv := hVir (-i) 0
    simp only [pow_zero, mul_one, Int.cast_neg, neg_mul] at hv
    rw [hv, map_neg, sub_neg_eq_add, mul_add, add_comm, ← map_mul]
  have h2 :
      φ ⁅WAlg.gen .plus (-i) 0, φ.symm (φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆)⁆ =
        Polynomial.C (lam ^ (-i)) * (Polynomial.X + Polynomial.C ((i : ℂ) * α)) *
          (φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆).comp
            (Polynomial.X + Polynomial.C (i : ℂ)) := by
    simpa [Int.cast_neg, neg_mul, sub_neg_eq_add] using
      action_gen_zero φ lam α hVir (-i) (φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆)
  have h3 :
      φ ⁅WAlg.gen .plus i (m + 1), φ.symm (φ ⁅WAlg.gen .plus (-i) 0, φ.symm 1⁆)⁆ =
        Polynomial.C (lam ^ (-i)) *
            (Polynomial.X + Polynomial.C ((i : ℂ) * α) - Polynomial.C (i : ℂ)) *
            φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆ +
          Polynomial.C (lam ^ (-i)) *
            (((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus i m, φ.symm 1⁆) := by
    rw [h1, action_linear φ lam α hVir i (m + 1)]
    simp only [Nat.add_sub_cancel, Polynomial.smul_eq_C_mul, map_mul]
    ring
  rw [hleft, sub_lie, smul_lie, smul_lie, map_sub, map_smul, map_smul, h2, h3] at hbr
  have hadd := congrArg (· + ((m + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus 0 m, φ.symm 1⁆) hbr
  rw [sub_add_cancel] at hadd
  rw [hadd, ← diff_m_pred_right φ lam α β hlam m ih i]
  abel

private lemma eq_diff_poly_one (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α β : ℂ) (hlam : lam ≠ 0)
    (hVir : VirAction M φ lam α) (m : ℕ)
    (ih : ∀ j : ℤ, φ ⁅WAlg.gen .plus j m, φ.symm 1⁆ = W1ActionOnOne lam α β j m) :
    (2 : Polynomial ℂ) * Polynomial.C (((m + 1 : ℕ) : ℂ) * α * β ^ m) =
      (Polynomial.X ^ 2 - Polynomial.C (α ^ 2 - α)) *
        ((2 : ℂ) • φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆ -
          (φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆).comp (Polynomial.X + 1) -
          (φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆).comp (Polynomial.X - 1)) +
        (2 : ℂ) • φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆ -
        Polynomial.X *
          ((φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆).comp (Polynomial.X + 1) -
            (φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆).comp (Polynomial.X - 1)) := by
  set P := φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆
  set Q := φ ⁅WAlg.gen .plus 1 (m + 1), φ.symm 1⁆
  set γ := ((m + 1 : ℕ) : ℂ) * α * β ^ m
  have h1 := eq_comm_one φ lam α β hVir m ih 1
  have h2 := eq_comm_two φ lam α β hlam hVir m ih 1
  simp only [Int.cast_one, one_mul, mul_one, one_smul, zpow_one, Polynomial.C_1] at h1 h2
  have h1_shift := congrArg (fun p : Polynomial ℂ ↦ p.comp (Polynomial.X + 1)) h1
  have hcomp_cancel : (P.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = P := by
    rw [Polynomial.comp_assoc]; simp
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp] at h1_shift
  rw [hcomp_cancel] at h1_shift
  have hlamC : Polynomial.C (lam ^ (-1 : ℤ)) * Polynomial.C lam = 1 := by
    rw [← map_mul, zpow_neg_one, inv_mul_cancel₀ hlam, map_one]
  change (2 : ℂ) • P =
      Polynomial.C (lam ^ (-1 : ℤ)) * (Polynomial.X + Polynomial.C α) *
          Q.comp (Polynomial.X + 1) -
        Polynomial.C (lam ^ (-1 : ℤ)) * (Polynomial.X + Polynomial.C α - 1) * Q +
        Polynomial.C γ at h2
  change Q =
      Polynomial.C lam * (Polynomial.X - Polynomial.C α) * P -
        Polynomial.C lam * (Polynomial.X - Polynomial.C α) * P.comp (Polynomial.X - 1) +
        Polynomial.C lam * Polynomial.C γ at h1
  rw [h1_shift, h1] at h2
  have h2' : (2 : ℂ) • P =
      (Polynomial.C (lam ^ (-1 : ℤ)) * Polynomial.C lam) * (Polynomial.X + Polynomial.C α) *
          ((Polynomial.X + 1 - Polynomial.C α) * P.comp (Polynomial.X + 1) -
            (Polynomial.X + 1 - Polynomial.C α) * P + Polynomial.C γ) -
        (Polynomial.C (lam ^ (-1 : ℤ)) * Polynomial.C lam) * (Polynomial.X + Polynomial.C α - 1) *
          ((Polynomial.X - Polynomial.C α) * P -
            (Polynomial.X - Polynomial.C α) * P.comp (Polynomial.X - 1) + Polynomial.C γ) +
        Polynomial.C γ := by rw [h2]; ring
  rw [hlamC, one_mul, one_mul] at h2'
  simp only [Polynomial.smul_eq_C_mul, map_sub, map_pow, map_ofNat] at h2' ⊢
  have hsub := congrArg (fun p : Polynomial ℂ ↦ (2 : Polynomial ℂ) * Polynomial.C γ +
      (2 : Polynomial ℂ) * P - p) h2'
  rw [add_sub_cancel_right] at hsub
  rw [hsub]
  ring

private lemma F_i_m_of_F_zero_m (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α β b : ℂ)
    (hVir : VirAction M φ lam α) (m : ℕ)
    (ih : ∀ j : ℤ, φ ⁅WAlg.gen .plus j m, φ.symm 1⁆ = W1ActionOnOne lam α β j m)
    (h0m : φ ⁅WAlg.gen .plus 0 (m + 1), φ.symm 1⁆ =
      Polynomial.C (((m + 1 : ℕ) : ℂ) * α * β ^ m) + Polynomial.C b * Polynomial.X)
    (i : ℤ) :
    φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆ =
      Polynomial.C (lam ^ i) *
        (Polynomial.C (((m + 1 : ℕ) : ℂ) * α * β ^ m - (i : ℂ) * α * b) +
          Polynomial.C b * Polynomial.X) := by
  by_cases hi0 : i = 0
  · subst hi0; simpa using h0m
  · have hi_ne : (i : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi0
    have hcomm := eq_comm_one φ lam α β hVir m ih i
    rw [h0m] at hcomm
    have hcomp :
        (Polynomial.C (((m + 1 : ℕ) : ℂ) * α * β ^ m) + Polynomial.C b * Polynomial.X).comp
            (Polynomial.X - Polynomial.C (i : ℂ)) =
          Polynomial.C (((m + 1 : ℕ) : ℂ) * α * β ^ m) +
            Polynomial.C b * (Polynomial.X - Polynomial.C (i : ℂ)) := by simp
    rw [hcomp] at hcomm
    have hmul :
        (i : ℂ) • φ ⁅WAlg.gen .plus i (m + 1), φ.symm 1⁆ =
          (i : ℂ) • (Polynomial.C (lam ^ i) *
            (Polynomial.C (((m + 1 : ℕ) : ℂ) * α * β ^ m - (i : ℂ) * α * b) +
              Polynomial.C b * Polynomial.X)) := by
      rw [hcomm, Polynomial.smul_eq_C_mul]; simp only [map_sub, map_mul]; ring
    exact smul_right_injective (Polynomial ℂ) hi_ne hmul

end CommutatorStep

/-- Explicit formula for the $\mathcal{W}(1)$-action of $L_{i,m}$ on $1$. -/
theorem lemma_w1_action_on_1
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WPlus M] [LieModule ℂ WPlus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .plus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k) :
    ∃ β : ℂ, ∀ (i : ℤ) (m : ℕ),
      φ ⁅WAlg.gen .plus i m, φ.symm 1⁆ =
        Polynomial.C (lam ^ i) *
          if m = 0 then (Polynomial.X - Polynomial.C ((i : ℂ) * α))
          else Polynomial.C (β ^ (m - 1)) *
            (Polynomial.C ((m : ℂ) * α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X) := by
  let β : ℂ := (φ ⁅WAlg.gen .plus 0 1, φ.symm 1⁆).coeff 1
  refine ⟨β, fun i m ↦ ?_⟩
  change φ ⁅WAlg.gen .plus i m, φ.symm 1⁆ = W1ActionOnOne lam α β i m
  revert i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i
    match m with
    | 0 => simpa [W1ActionOnOne] using hVir i 0
    | 1 =>
      have ih0 : ∀ j : ℤ, φ ⁅WAlg.gen .plus j 0, φ.symm 1⁆ = W1ActionOnOne lam α β j 0 :=
        fun j ↦ ih 0 (by omega) j
      have hdiff := eq_diff_poly_one φ lam α β hlam hVir 0 ih0
      have h01 : φ ⁅WAlg.gen .plus 0 1, φ.symm 1⁆ =
          Polynomial.C (((1 : ℕ) : ℂ) * α * β ^ 0) + Polynomial.C β * Polynomial.X :=
        poly_eq_linear_of_diff_eq (φ ⁅WAlg.gen .plus 0 1, φ.symm 1⁆)
          (((1 : ℕ) : ℂ) * α * β ^ 0) α hdiff
      simpa [W1ActionOnOne] using F_i_m_of_F_zero_m φ lam α β β hVir 0 ih0 h01 i
    | n + 2 =>
      set b : ℂ := (φ ⁅WAlg.gen .plus 0 (n + 2), φ.symm 1⁆).coeff 1
      have ih1 : ∀ j : ℤ,
          φ ⁅WAlg.gen .plus j (n + 1), φ.symm 1⁆ = W1ActionOnOne lam α β j (n + 1) :=
        fun j ↦ ih (n + 1) (by omega) j
      have hdiff := eq_diff_poly_one φ lam α β hlam hVir (n + 1) ih1
      have h0m : φ ⁅WAlg.gen .plus 0 (n + 2), φ.symm 1⁆ =
          Polynomial.C (((n + 2 : ℕ) : ℂ) * α * β ^ (n + 1)) + Polynomial.C b * Polynomial.X :=
        poly_eq_linear_of_diff_eq (φ ⁅WAlg.gen .plus 0 (n + 2), φ.symm 1⁆)
          (((n + 2 : ℕ) : ℂ) * α * β ^ (n + 1)) α hdiff
      have him := F_i_m_of_F_zero_m φ lam α β b hVir (n + 1) ih1 h0m i
      have hbr := action_bracket_eq φ (WAlg.gen .plus 1 1) (WAlg.gen .plus 0 (n + 1)) 1
      have hleft : ⁅WAlg.gen .plus 1 1, WAlg.gen .plus 0 (n + 1)⁆ =
          -WAlg.gen .plus 1 (n + 2) - (n : ℂ) • WAlg.gen .plus 1 (n + 1) := by
        rw [WAlg.bracket_wPlus_gen]
        have h1 : ((0 - 1 : ℤ) : ℂ) = -1 := by norm_num
        have h2 : (((1 : ℕ) - (n + 1 : ℕ) : ℤ) : ℂ) = -(n : ℂ) := by push_cast; ring
        rw [add_zero, show 1 + (n + 1) = n + 2 by omega, show n + 2 - 1 = n + 1 by omega,
          h1, h2, neg_one_smul, neg_smul, sub_eq_add_neg]
      have hF11 : φ ⁅WAlg.gen .plus 1 1, φ.symm 1⁆ =
          Polynomial.C (lam * (α - α * β)) + Polynomial.C (lam * β) * Polynomial.X := by
        rw [ih 1 (by omega) 1, W1ActionOnOne_eq]; simp
      have hF10 : φ ⁅WAlg.gen .plus 1 0, φ.symm 1⁆ =
          Polynomial.C (-(lam * α)) + Polynomial.C lam * Polynomial.X := by
        have hv := hVir 1 0
        simp only [pow_zero, mul_one, zpow_one, Int.cast_one, one_mul] at hv
        rw [hv, map_neg, map_mul]; ring
      have hF0np1 : φ ⁅WAlg.gen .plus 0 (n + 1), φ.symm 1⁆ =
          Polynomial.C (((n + 1 : ℕ) : ℂ) * α * β ^ n) +
            Polynomial.C (β ^ (n + 1)) * Polynomial.X := by
        rw [ih1 0, W1ActionOnOne_eq]; simp
      have hF1np1 : φ ⁅WAlg.gen .plus 1 (n + 1), φ.symm 1⁆ =
          Polynomial.C (lam * (((n + 1 : ℕ) : ℂ) * α * β ^ n - α * β ^ (n + 1))) +
            Polynomial.C (lam * β ^ (n + 1)) * Polynomial.X := by
        rw [ih1 1, W1ActionOnOne_eq]; simp [mul_sub]
      have hF1np2 : φ ⁅WAlg.gen .plus 1 (n + 2), φ.symm 1⁆ =
          Polynomial.C (lam * (((n + 2 : ℕ) : ℂ) * α * β ^ (n + 1) - α * b)) +
            Polynomial.C (lam * b) * Polynomial.X := by
        have h := F_i_m_of_F_zero_m φ lam α β b hVir (n + 1) ih1 h0m 1
        simp only [zpow_one, Int.cast_one, one_mul] at h
        rw [h]; simp only [map_mul, map_sub]; ring
      have hF0n_c1 : (φ ⁅WAlg.gen .plus 0 n, φ.symm 1⁆).coeff 1 = β ^ n := by
        rw [ih n (by omega) 0]
        cases n with
        | zero => simp [W1ActionOnOne]
        | succ k =>
          rw [W1ActionOnOne_eq, Polynomial.coeff_add, Polynomial.coeff_C,
            ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), zero_add,
            Polynomial.coeff_C_mul_X, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            zpow_zero, one_mul]
      have hterm1 :
          φ ⁅WAlg.gen .plus 1 1, φ.symm (φ ⁅WAlg.gen .plus 0 (n + 1), φ.symm 1⁆)⁆ =
            Polynomial.C (((n + 1 : ℕ) : ℂ) * α * β ^ n) *
                φ ⁅WAlg.gen .plus 1 1, φ.symm 1⁆ +
              Polynomial.C (β ^ (n + 1)) *
                ((Polynomial.X - 1) * φ ⁅WAlg.gen .plus 1 1, φ.symm 1⁆ +
                  φ ⁅WAlg.gen .plus 1 0, φ.symm 1⁆) := by
        rw [hF0np1, action_linear φ lam α hVir 1 1]; simp
      have hterm2 :
          φ ⁅WAlg.gen .plus 0 (n + 1), φ.symm (φ ⁅WAlg.gen .plus 1 1, φ.symm 1⁆)⁆ =
            Polynomial.C (lam * (α - α * β)) * φ ⁅WAlg.gen .plus 0 (n + 1), φ.symm 1⁆ +
              Polynomial.C (lam * β) *
                (Polynomial.X * φ ⁅WAlg.gen .plus 0 (n + 1), φ.symm 1⁆ +
                  ((n + 1 : ℕ) : ℂ) • φ ⁅WAlg.gen .plus 0 n, φ.symm 1⁆) := by
        rw [hF11, action_linear φ lam α hVir 0 (n + 1)]; simp
      rw [hleft, sub_lie, neg_lie, smul_lie, map_sub, map_neg, map_smul, hterm1, hterm2] at hbr
      have hX11 : (Polynomial.X - 1) * φ ⁅WAlg.gen .plus 1 1, φ.symm 1⁆ =
          Polynomial.C (-(lam * (α - α * β))) +
            Polynomial.C (lam * (α - α * β) - lam * β) * Polynomial.X +
            Polynomial.C (lam * β) * Polynomial.X ^ 2 := by
        rw [hF11]; simp only [map_sub, map_neg]; ring
      have hX0n : Polynomial.X * φ ⁅WAlg.gen .plus 0 (n + 1), φ.symm 1⁆ =
          Polynomial.C (((n + 1 : ℕ) : ℂ) * α * β ^ n) * Polynomial.X +
            Polynomial.C (β ^ (n + 1)) * Polynomial.X ^ 2 := by rw [hF0np1]; ring
      rw [hX11, hX0n, hF1np2, hF1np1, hF11, hF10, hF0np1] at hbr
      have hc1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hbr
      have hX2 : (Polynomial.X ^ 2 : Polynomial ℂ).coeff 1 = 0 := by simp
      simp only [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_add,
        Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        one_ne_zero, ↓reduceIte, Polynomial.coeff_X, hX2, hF0n_c1, mul_one, zero_add,
        mul_zero] at hc1
      have hmul_eq : lam * (-b - (n : ℂ) * β ^ (n + 1)) =
          lam * (-β ^ (n + 2) - (n : ℂ) * β ^ (n + 1)) := by
        calc
          lam * (-b - (n : ℂ) * β ^ (n + 1))
              = -(lam * b) - (n : ℂ) * (lam * β ^ (n + 1)) := by ring
          _ = ((n + 1 : ℕ) : ℂ) * α * β ^ n * (lam * β) +
                β ^ (n + 1) * (lam * (α - α * β) - lam * β + 0 + lam) -
                (lam * (α - α * β) * β ^ (n + 1) +
                  lam * β * (((n + 1 : ℕ) : ℂ) * α * β ^ n + 0 + (n + 1 : ℕ) * β ^ n)) := hc1
          _ = lam * (-(β ^ (n + 1) * β) - (n : ℂ) * β ^ (n + 1)) := by push_cast; ring
          _ = lam * (-β ^ (n + 2) - (n : ℂ) * β ^ (n + 1)) := by rw [← pow_succ β (n + 1)]
      have hcan : -b - (n : ℂ) * β ^ (n + 1) = -β ^ (n + 2) - (n : ℂ) * β ^ (n + 1) :=
        mul_left_cancel₀ hlam hmul_eq
      have hb : b = β ^ (n + 2) := by
        rw [sub_eq_add_neg, sub_eq_add_neg] at hcan
        exact neg_inj.mp (add_right_cancel hcan)
      rw [him, hb, W1ActionOnOne_eq]
      simp only [map_mul, map_sub, map_pow]
      ring

end Papers.arxiv_2403_04213
