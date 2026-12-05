module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.TableRepBasis

/-!
# Real Spinor Data Table for Vector Space Dimension $n = 5$, Part B ($Cl_{2,3}, Cl_{1,4}$)

This module formalizes all rows (Items 1–7) of the $Cl_{2,3}$ and $Cl_{1,4}$ real spinor data
tables in dimension $n = 5$ of Table VII (`spinorTables.tex`, lines 800–908) in
A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering:

* $Cl_{2,3}[\mathbb{C}(4)]$,
* $Cl_{1,4}[{}^2\mathbb{H}(2)]$,

together with formal counterexamples and sharp repairs for the Row 7 spinor-norm coefficient
discrepancies in $Cl_{2,3}$ and $Cl_{1,4}$, all under standard Lean axioms.

## Main declarations

* $Cl_{2,3}[\mathbb{C}(4)]$: `cl23P`, `cl23P₁`, `cl23GenMat`, `cl23AlgEquiv`, `cl23AlgEquiv_gen`,
  `cl23CornerRingEquiv`, `cl23_corner_basis`, `cl23IdealBasis`, `cl23_ideal_span`, `cl23Spinor`,
  `cl23AlgEquiv_spinor`, `cl23Spinor_normSq`, and `cl23_row7_erratum_counterexample`.
* $Cl_{1,4}[{}^2\mathbb{H}(2)]$: `cl14P`, `cl14P₁`, `cl14P₃`, `involute_cl14P₁`, `cl14AlgEquiv`,
  `cl14_blockDiag_gen`, `cl14CornerRingEquiv`, `cl14_corner_basis`, `cl14IdealBasis₁`,
  `cl14IdealBasis₂`, `cl14_ideal_span₁`, `cl14_ideal_span₂`, `cl14Spinor`,
  `cl14_blockDiag_spinor`, `cl14Spinor_normSq`, and `cl14_row7_erratum_counterexample`.

## Source correspondence

* `spinorTables.tex` lines 800–908 (`Table VII`): $Cl_{2,3}$ and $Cl_{1,4}$.

## Formalization Notes

* `cl23_row7_erratum_counterexample` (`spinorTables.tex` line 847, $Cl_{2,3}$ Row 7): the
  compiled table prints `1/8 (s₁² + ⋯ + s₈²)` whereas the primitive idempotent
  $P_1 = \frac{1}{4}(1+\mathbf{e}_1)(1+\mathbf{e}_{23})$ has $k = 2$ factors and scalar trace
  $2^{-2} = \frac{1}{4}$, giving norm squared $\frac{1}{4}\sum_{i=1}^8 s_i^2$.
* `cl14_row7_erratum_counterexample` (`spinorTables.tex` lines 904–905, $Cl_{1,4}$ Row 7): the
  compiled table prints `1/8 (s₁² + ⋯ + s₁₆²)` whereas $P_1$ has $k = 2$ factors and scalar
  trace $\frac{1}{4}$, giving norm squared $\frac{1}{4}\sum_{i=1}^{16} s_i^2$.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff
open scoped Papers.arxiv_2412_14677

/-! ### Private local helpers for table proofs -/

private def bladeSignInt (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma realBlade_mul_eq_signInt (p q : ℕ) (s t : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q t =
      (bladeSignInt p q s t : ℝ) • realBlade p q (s ∆ t) := by
  rw [realBlade_mul_realBlade]; congr 1; rw [bladeSignInt, bladeMulSign_def]; push_cast; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, TauCeti.realCliffordWeight_of_lt hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma realBlade_sq_one_of_sign {p q : ℕ} {s : Finset (Fin (p + q))}
    (h : bladeSignInt p q s s = 1) : realBlade p q s * realBlade p q s = 1 := by
  rw [realBlade_mul_eq_signInt, symmDiff_self, Finset.bot_eq_empty, h, Int.cast_one, one_smul,
    realBlade_empty]

private lemma commute_realBlade_of_sign {p q : ℕ} {s t : Finset (Fin (p + q))}
    (h : bladeSignInt p q s t = bladeSignInt p q t s) :
    Commute (realBlade p q s) (realBlade p q t) := by
  rw [Commute, SemiconjBy, realBlade_mul_eq_signInt, realBlade_mul_eq_signInt, symmDiff_comm t s, h]

private lemma involutionCube_two_eq {p q : ℕ} (u₀ u₁ : RealCl p q) (b₀ b₁ : Bool) :
    involutionCube ![u₀, u₁] ![b₀, b₁] =
      involutionFactor u₀ b₀ * involutionFactor u₁ b₁ := by
  rw [involutionCube_def]
  change involutionFactor u₀ b₀ * (involutionFactor u₁ b₁ * 1) = _
  rw [mul_one]

private lemma completeOrthogonalIdempotents_two {p q : ℕ} {u₀ u₁ : RealCl p q}
    (h0 : u₀ * u₀ = 1) (h1 : u₁ * u₁ = 1) (hcomm : Commute u₀ u₁) :
    CompleteOrthogonalIdempotents (involutionCube ![u₀, u₁]) := by
  refine completeOrthogonalIdempotents_involutionCube
    (fun i ↦ by fin_cases i <;> assumption) (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;>
    [exact absurd rfl hij; exact hcomm; exact hcomm.symm; exact absurd rfl hij]

private lemma scalarTrace_involutionCube_two_tt {p q : ℕ} {s₀ s₁ : Finset (Fin (p + q))}
    (h₀ : s₀ ≠ ∅) (h₁ : s₁ ≠ ∅) (h₀₁ : s₀ ∆ s₁ ≠ ∅) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
      (involutionCube ![realBlade p q s₀, realBlade p q s₁] ![true, true]) =
      (2 : ℝ)⁻¹ ^ 2 := by
  rw [involutionCube_two_eq]
  exact scalarTrace_involutionFactor_mul2_real h₀ h₁ h₀₁

private lemma monoMat_diag_half_mul {d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    {σ₀ σ₁ : Fin d → Fin d} {c₀ c₁ : Fin d → K}
    (hσ₀ : ∀ r, σ₀ r = r) (hσ₁ : ∀ r, σ₁ r = r) {M : Matrix (Fin d) (Fin d) K}
    (hM : ∀ r s : Fin d, r ≠ s → M r s = 0)
    (hdiag : ∀ r : Fin d,
      ((2⁻¹ : ℝ) • ((1 : K) + c₀ r)) * ((2⁻¹ : ℝ) • ((1 : K) + c₁ r)) = M r r) :
    ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) K) + monoMat σ₀ c₀)) *
        ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) K) + monoMat σ₁ c₁)) = M := by
  ext r s
  have hrow : ∀ (σ : Fin d → Fin d) (c : Fin d → K) (hσ : ∀ t, σ t = t) (a b : Fin d),
      ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) K) + monoMat σ c)) a b =
        if a = b then (2⁻¹ : ℝ) • ((1 : K) + c a) else 0 := fun σ c hσ a b ↦ by
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, monoMat_apply, hσ a,
      eq_comm (a := b)]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [hrow σ₀ c₀ hσ₀ r r, hrow σ₁ c₁ hσ₁ r s]
    simp only [↓reduceIte]
    split_ifs with hrs
    · subst hrs; exact hdiag r
    · rw [mul_zero, hM r s hrs]
  · intro k _ hkr
    rw [hrow σ₀ c₀ hσ₀ r k, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkr, zero_mul]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma monoLift_gen_P₁ {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    {σ : Fin (p + q) → Fin d → Fin d} {c : Fin (p + q) → Fin d → D}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) (k : Fin (p + q)) :
    ρ (realGen p q k * P₁) =
      colMat 0 fun r ↦ c k r * (Pi.single (0 : Fin d) (1 : D) : Fin d → D) (σ k r) := by
  rw [map_mul, hgen, hP₁, matE_eq_colMat, monoMat_mul_colMat]

private lemma monoLift_pair_P₁ {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    {σ : Fin (p + q) → Fin d → Fin d} {c : Fin (p + q) → Fin d → D}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b : Fin (p + q)} (hab : a < b) :
    ρ (realBlade p q {a, b} * P₁) =
      colMat 0 fun r ↦
        c a r * (c b (σ a r) * (Pi.single (0 : Fin d) (1 : D) : Fin d → D) (σ b (σ a r))) := by
  rw [realBlade_pair hab, map_mul, map_mul, hgen, hgen, hP₁, matE_eq_colMat, mul_assoc,
    monoMat_mul_colMat, monoMat_mul_colMat]

private lemma monoLift_triple_P₁ {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    {σ : Fin (p + q) → Fin d → Fin d} {c : Fin (p + q) → Fin d → D}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b m : Fin (p + q)} (hab : a < b)
    (hbm : b < m) :
    ρ (realBlade p q {a, b, m} * P₁) =
      colMat 0 fun r ↦
        c a r * (c b (σ a r) * (c m (σ b (σ a r)) *
          (Pi.single (0 : Fin d) (1 : D) : Fin d → D) (σ m (σ b (σ a r))))) := by
  rw [realBlade_triple hab hbm, map_mul, map_mul, map_mul, hgen, hgen, hgen, hP₁,
    matE_eq_colMat, mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
    monoMat_mul_colMat]

private lemma complex4_col_close (f g : Fin 4 → ℂ)
    (h : ∀ r : Fin 4, (f r).re = (g r).re ∧ (f r).im = (g r).im) :
    colMat 0 f = colMat 0 g :=
  congrArg (colMat 0) (funext fun r ↦ Complex.ext (h r).1 (h r).2)

private lemma quat2_col_close (f g : Fin 2 → ℍ[ℝ])
    (h : ∀ r : Fin 2,
      (f r).re = (g r).re ∧ (f r).imI = (g r).imI ∧
        (f r).imJ = (g r).imJ ∧ (f r).imK = (g r).imK) :
    colMat 0 f = colMat 0 g :=
  congrArg (colMat 0) (funext fun r ↦ QuaternionAlgebra.ext (h r).1 (h r).2.1 (h r).2.2.1
    (h r).2.2.2)

private lemma complex4_spinor_eq_of_basis {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) (S : Fin 8 → RealCl p q)
    (cols : Fin 8 → Fin 4 → ℂ) (hcol : ∀ i : Fin 8, ρ (S i) = colMat 0 (cols i))
    (s : Fin 8 → ℝ) (Ψ : RealCl p q) (hΨ : Ψ = ∑ i : Fin 8, s i • S i) (v : Fin 4 → ℂ)
    (hv : ∀ r : Fin 4,
      (∑ i : Fin 8, s i • cols i r).re = (v r).re ∧
        (∑ i : Fin 8, s i • cols i r).im = (v r).im)
    (m : Matrix (Fin 4) (Fin 4) ℂ) (hm : colMat 0 v = m) :
    ρ Ψ = m ∧ ρ Ψ = colMat 0 v := by
  have hcm : ρ Ψ = colMat 0 v := by
    rw [hΨ, map_sum]
    simp_rw [map_smul, hcol, smul_colMat]
    have hsum : ∀ (u : Fin 8 → Fin 4 → ℂ),
        ∑ i : Fin 8, colMat 0 (u i) = colMat 0 (fun r ↦ ∑ i : Fin 8, u i r) := by
      intro u; ext r c; simp [Matrix.sum_apply, colMat_apply]
    rw [hsum]
    exact complex4_col_close _ _ hv
  exact ⟨hcm.trans hm, hcm⟩

private lemma linearIndependent_and_span_complex4 {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) {S : Fin 8 → RealCl p q}
    {P₁ : RealCl p q} (hP₁ : IsIdempotentElem P₁)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ 2)
    (hmem : ∀ i : Fin 8, S i ∈ (Ideal.span {P₁} : Ideal (RealCl p q)))
    {w : (Fin 8 → ℝ) → Fin 4 → ℂ}
    (hspin : ∀ s : Fin 8 → ℝ, ρ (∑ i : Fin 8, s i • S i) = colMat 0 (w s))
    (hinj : ∀ s : Fin 8 → ℝ,
      w s 0 = 0 → w s 1 = 0 → w s 2 = 0 → w s 3 = 0 → ∀ i : Fin 8, s i = 0) :
    LinearIndependent ℝ S ∧
      Submodule.span ℝ (Set.range S) =
        (Ideal.span {P₁} : Ideal (RealCl p q)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ S := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : ρ (∑ i : Fin 8, g i • S i) = 0 := by rw [hg, map_zero]
    rw [hspin g] at h0
    have hcol : ∀ r : Fin 4, w g r = 0 := fun r ↦ by
      simpa [colMat_apply] using congrFun (congrFun h0 r) 0
    exact hinj g (hcol 0) (hcol 1) (hcol 2) (hcol 3)
  have hdim : Module.finrank ℝ (Ideal.span {P₁} : Ideal (RealCl p q)) = 8 := by
    have hpq : p + q = 5 := by
      have hfr := LinearEquiv.finrank_eq ρ.toLinearEquiv
      rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm, finrank_matrix_over,
        Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin] at hfr
      have hpow : 2 ^ (p + q) = 2 ^ 5 := by omega
      exact Nat.pow_right_injective (by norm_num) hpow
    simpa [hpq] using finrank_span_realCl_of_scalarTrace (p := p) (q := q) (k := 2) (by omega)
      hP₁ htr
  exact ⟨hli, ideal_span_eq_of_linearIndependent P₁ S hmem hli hdim⟩

private lemma complex4_spinor_normSq_aux {p q : ℕ}
    {σ : Fin (p + q) → Fin 4 → Fin 4} {c : Fin (p + q) → Fin 4 → ℂ}
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ ℂ (TauCeti.realCliffordWeight p q i))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj_c : ∀ i r, star (c i (σ i r)) = TauCeti.realCliffordWeight p q i • c i r)
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ)
    (hρ : ∀ x, ρ x = monoGenLiftReal σ c hinv hsq hcomm hanti x)
    {P₁ Ψ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ 2)
    {v : Fin 4 → ℂ} (hΨ : ρ Ψ = colMat 0 v) {s : Fin 8 → ℝ}
    (hv : ∑ r : Fin 4, star (v r) * v r = algebraMap ℝ ℂ (∑ i : Fin 8, s i ^ 2)) :
    realSpinorNormSq p q Ψ = (4⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  have hadj : ∀ i : Fin (p + q),
      (ρ.toAlgHom (realGen p q i))ᴴ =
        TauCeti.realCliffordWeight p q i • ρ.toAlgHom (realGen p q i) := fun i ↦ by
    change (ρ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ (realGen p q i)
    rw [hρ]
    exact monoGenLiftReal_adj (p := p) (q := q) σ c hinv hsq hcomm hanti hadj_c i
  have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace ρ.toAlgHom ρ.injective hadj hP₁ htr
    hΨ hv).1
  rw [hn, show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num]

private lemma ideal_span_of_four_complex {p q : ℕ} {P₁ a b c : RealCl p q} :
    (Ideal.span {P₁, a * P₁, b * P₁, c * P₁} : Ideal (RealCl p q)) = Ideal.span {P₁} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact Ideal.subset_span rfl
    all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le]; rintro _ rfl
    exact Ideal.subset_span (Set.mem_insert _ _)

private lemma colMat_single_mul_i_matE {d : ℕ} [NeZero d] (k : Fin d) :
    (colMat 0 (Pi.single k (1 : ℂ)) : Matrix (Fin d) (Fin d) ℂ) * (Complex.I • matE 0 0) =
      colMat 0 (Pi.single k Complex.I) := by
  rw [← matE_eq_colMat, mul_smul_comm, matE_def, matE_def, Matrix.single_mul_single_same,
    mul_one, ← matE_def, matE_eq_colMat, smul_colMat]
  ext r c; simp [colMat_apply, Pi.single_apply]

private lemma colMat_neg_single_neg_I {d : ℕ} [NeZero d] (k : Fin d)
    (M : Matrix (Fin d) (Fin d) ℂ) (h : M = colMat 0 (Pi.single k (-Complex.I))) :
    -M = colMat 0 (Pi.single k Complex.I) := by
  rw [h, colMat_neg]; congr 1; funext r; by_cases hr : r = k <;> simp [hr]

private lemma complex4_colSpan_of_idealBasis {p q : ℕ}
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) (B₀ B₁ : Fin 4 → RealCl p q)
    (h0 : ρ (B₀ 0) = colMat 0 (Pi.single 0 1))
    (h1 : ρ (B₀ 1) = colMat 0 (Pi.single 1 1))
    (h2 : ρ (B₀ 2) = colMat 0 (Pi.single 2 1))
    (h3 : ρ (B₀ 3) = colMat 0 (Pi.single 3 1))
    (g0 : ρ (B₁ 0) = colMat 0 (Pi.single 0 Complex.I))
    (g1 : ρ (B₁ 1) = colMat 0 (Pi.single 1 Complex.I))
    (g2 : ρ (B₁ 2) = colMat 0 (Pi.single 2 Complex.I))
    (g3 : ρ (B₁ 3) = colMat 0 (Pi.single 3 Complex.I))
    (v : Fin 4 → ℂ) :
    ∃ x : RealCl p q, ρ x = colMat 0 v :=
  colSpan_of_basis_real_complex 0 ρ B₀ B₁
    (fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3])
    (fun i ↦ by fin_cases i <;> [exact g0; exact g1; exact g2; exact g3]) v

private lemma complex4_ideal_mul_i {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) {c a b : RealCl p q}
    (hc : ρ c = Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ)) (k : Fin 4)
    (ha : ρ a = colMat 0 (Pi.single k (1 : ℂ)))
    (hb : ρ b = colMat 0 (Pi.single k Complex.I)) :
    a * c = b := by
  apply ρ.injective
  rw [map_mul, ha, hc, hb, colMat_single_mul_i_matE]

private lemma complex4_ideal_mul_neg_i {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) {c a b : RealCl p q}
    (hc : ρ c = Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ)) (k : Fin 4)
    (ha : ρ a = colMat 0 (Pi.single k (1 : ℂ)))
    (hb : ρ b = colMat 0 (Pi.single k (-Complex.I))) :
    a * c = -b := by
  refine complex4_ideal_mul_i ρ hc k ha ?_
  rw [map_neg]
  exact colMat_neg_single_neg_I k (ρ b) hb

private lemma quat2_col_sum_eq {p q : ℕ}
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (S : Fin 8 → RealCl p q) (cols : Fin 8 → Fin 2 → ℍ[ℝ])
    (hcol : ∀ i : Fin 8, ρ (S i) = colMat 0 (cols i))
    (s : Fin 8 → ℝ) (v : Fin 2 → ℍ[ℝ])
    (hv : ∀ r : Fin 2,
      (∑ i : Fin 8, s i • cols i r).re = (v r).re ∧
        (∑ i : Fin 8, s i • cols i r).imI = (v r).imI ∧
        (∑ i : Fin 8, s i • cols i r).imJ = (v r).imJ ∧
        (∑ i : Fin 8, s i • cols i r).imK = (v r).imK) :
    ρ (∑ i : Fin 8, s i • S i) = colMat 0 v := by
  rw [map_sum]
  simp_rw [map_smul, hcol, smul_colMat]
  have hsum : ∀ (u : Fin 8 → Fin 2 → ℍ[ℝ]),
      ∑ i : Fin 8, colMat 0 (u i) = colMat 0 (fun r ↦ ∑ i : Fin 8, u i r) := by
    intro u; apply Matrix.ext; intro r c; simp [Matrix.sum_apply, colMat_apply]
  rw [hsum]
  exact quat2_col_close _ _ hv

private lemma linearIndependent_and_span_quat2_block {p q : ℕ}
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (hpq : p + q = 5)
    {S : Fin 8 → RealCl p q} {P : RealCl p q} (hP : IsIdempotentElem P)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P = (2 : ℝ)⁻¹ ^ 2)
    (hmem : ∀ i : Fin 8, S i ∈ (Ideal.span {P} : Ideal (RealCl p q)))
    {w : (Fin 8 → ℝ) → Fin 2 → ℍ[ℝ]}
    (hspin : ∀ s : Fin 8 → ℝ, ρ (∑ i : Fin 8, s i • S i) = colMat 0 (w s))
    (hinj : ∀ s : Fin 8 → ℝ, w s 0 = 0 → w s 1 = 0 → ∀ i : Fin 8, s i = 0) :
    LinearIndependent ℝ S ∧
      Submodule.span ℝ (Set.range S) =
        (Ideal.span {P} : Ideal (RealCl p q)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ S := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : ρ (∑ i : Fin 8, g i • S i) = 0 := by rw [hg, map_zero]
    rw [hspin g] at h0
    have hcol : ∀ r : Fin 2, w g r = 0 := fun r ↦ by
      simpa [colMat_apply] using congrFun (congrFun h0 r) 0
    exact hinj g (hcol 0) (hcol 1)
  have hdim : Module.finrank ℝ (Ideal.span {P} : Ideal (RealCl p q)) = 8 := by
    simpa [hpq] using finrank_span_realCl_of_scalarTrace (p := p) (q := q) (k := 2) (by omega)
      hP htr
  exact ⟨hli, ideal_span_eq_of_linearIndependent P S hmem hli hdim⟩

private lemma blockDiag_mono_diag {K : Type*} [Ring K] [Algebra ℝ K] (a b c d : K) :
    blockDiagAlgHom ℝ 2 (monoMat ![0, 1] ![a, b], monoMat ![0, 1] ![c, d]) =
      a • (matE 0 0 : Matrix (Fin 4) (Fin 4) K) + b • matE 1 1 + c • matE 2 2 +
        d • matE 3 3 := by
  rw [blockDiagAlgHom_monoMat]
  apply Matrix.ext; intro r c'; fin_cases r <;> fin_cases c' <;> simp [matE_apply]

private lemma blockDiag_mono_anti {K : Type*} [Ring K] [Algebra ℝ K] (a b c d : K) :
    blockDiagAlgHom ℝ 2 (monoMat ![1, 0] ![a, b], monoMat ![1, 0] ![c, d]) =
      a • (matE 0 1 : Matrix (Fin 4) (Fin 4) K) + b • matE 1 0 + c • matE 2 3 +
        d • matE 3 2 := by
  rw [blockDiagAlgHom_monoMat]
  apply Matrix.ext; intro r c'; fin_cases r <;> fin_cases c' <;> simp [matE_apply]

private lemma blockDiag_mono_anti_smul (q : ℍ[ℝ]) :
    blockDiagAlgHom ℝ 2 (monoMat ![1, 0] ![-q, -q], monoMat ![1, 0] ![q, q]) =
      q • (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 + matE 2 3 + matE 3 2) := by
  rw [blockDiag_mono_anti]
  simp [smul_add, smul_neg, sub_eq_add_neg, add_assoc]

/-! ### $Cl_{2,3}[\mathbb{C}(4)]$ (Table VII Part B + Row 7 Erratum) -/

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{2,3}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{23})$. -/
noncomputable def cl23P (ε : Fin 2 → Bool) : RealCl 2 3 :=
  involutionCube ![realGen 2 3 0, realBlade 2 3 {1, 2}] ε

theorem cl23P_def (ε : Fin 2 → Bool) :
    cl23P ε = involutionCube ![realGen 2 3 0, realBlade 2 3 {1, 2}] ε := by rfl

/-- `cl23P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl23P : CompleteOrthogonalIdempotents cl23P := by
  have hcl : cl23P = involutionCube ![realBlade 2 3 {0}, realBlade 2 3 {1, 2}] := by
    funext ε; rw [cl23P_def, realBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (realBlade_sq_one_of_sign (p := 2) (q := 3) (s := {0}) (by decide))
    (realBlade_sq_one_of_sign (p := 2) (q := 3) (s := {1, 2}) (by decide))
    (commute_realBlade_of_sign (p := 2) (q := 3) (s := {0}) (t := {1, 2}) (by decide))

/-- Primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{23})$ of
$Cl_{2,3}$. -/
noncomputable def cl23P₁ : RealCl 2 3 := cl23P (fun _ ↦ true)

theorem cl23P₁_def : cl23P₁ = cl23P (fun _ ↦ true) := by rfl

theorem isIdempotentElem_cl23P₁ : IsIdempotentElem cl23P₁ :=
  completeOrthogonalIdempotents_cl23P.idem _

private def cl23Sigma : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 3, 0, 1]]

private noncomputable def cl23Coeff : Fin 5 → Fin 4 → ℂ :=
  ![![1, -1, -1, 1], ![1, 1, 1, 1], ![-1, 1, -1, 1], ![-1, 1, 1, -1],
    ![-Complex.I, Complex.I, -Complex.I, Complex.I]]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_5$ of $Cl_{2,3}$. -/
noncomputable def cl23GenMat : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i ↦ monoMat (cl23Sigma i) (cl23Coeff i)

theorem cl23GenMat_def :
    cl23GenMat = ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1],
      monoMat ![1, 0, 3, 2] ![1, 1, 1, 1], monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1],
      monoMat ![2, 3, 0, 1] ![-1, 1, 1, -1],
      monoMat ![2, 3, 0, 1] ![-Complex.I, Complex.I, -Complex.I, Complex.I]] := by
  funext i; fin_cases i <;> rfl

private lemma cl23_hinv : ∀ i r, cl23Sigma i (cl23Sigma i r) = r := fun i r ↦ by
  fin_cases i <;> fin_cases r <;> rfl

private lemma cl23_hsq : ∀ i r, cl23Coeff i r * cl23Coeff i (cl23Sigma i r) =
    algebraMap ℝ ℂ (TauCeti.realCliffordWeight 2 3 i) := fun i r ↦ by
  fin_cases i <;> fin_cases r <;>
    simp [cl23Sigma, cl23Coeff, TauCeti.realCliffordWeight_of_lt,
      TauCeti.realCliffordWeight_of_le]

private lemma cl23_hcomm : ∀ i j, i ≠ j → ∀ r,
    cl23Sigma j (cl23Sigma i r) = cl23Sigma i (cl23Sigma j r) := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> first | exact absurd rfl hij | rfl

private lemma cl23_hanti : ∀ i j, i ≠ j → ∀ r,
    cl23Coeff i r * cl23Coeff j (cl23Sigma i r) +
      cl23Coeff j r * cl23Coeff i (cl23Sigma j r) = 0 := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;> fin_cases r <;>
    first | exact absurd rfl hij | simp [cl23Sigma, cl23Coeff]

private lemma cl23_hadj : ∀ i r,
    star (cl23Coeff i (cl23Sigma i r)) = TauCeti.realCliffordWeight 2 3 i • cl23Coeff i r :=
  fun i r ↦ by
    fin_cases i <;> fin_cases r <;>
      simp [cl23Sigma, cl23Coeff, TauCeti.realCliffordWeight_of_lt,
        TauCeti.realCliffordWeight_of_le]

private noncomputable def cl23Lift : RealCl 2 3 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftReal cl23Sigma cl23Coeff cl23_hinv cl23_hsq cl23_hcomm cl23_hanti

private lemma cl23Lift_gen (i : Fin 5) : cl23Lift (realGen 2 3 i) = cl23GenMat i :=
  monoGenLiftReal_gen (p := 2) (q := 3)
    cl23Sigma cl23Coeff cl23_hinv cl23_hsq cl23_hcomm cl23_hanti i

private lemma cl23Lift_cl23P₁ : cl23Lift cl23P₁ = matE 0 0 := by
  rw [cl23P₁_def, cl23P_def, show (fun _ : Fin 2 ↦ true) = ![true, true] by
    ext i; fin_cases i <;> rfl, involutionCube_two_eq, involutionFactor_true, involutionFactor_true,
    realBlade_pair (by decide : (1 : Fin 5) < 2)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_mul, cl23Lift_gen 0,
    cl23Lift_gen 1, cl23Lift_gen 2]
  simp only [cl23GenMat, monoMat_mul_monoMat]
  exact monoMat_diag_half_mul (fun r ↦ by fin_cases r <;> rfl)
    (fun r ↦ by fin_cases r <;> rfl)
    (fun r s hrs ↦ by
      simp only [matE_apply]; rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd rfl hrs)
    fun r ↦ by fin_cases r <;> apply Complex.ext <;>
      simp [cl23Sigma, cl23Coeff, matE_apply]; norm_num

/-- Row 3/Row 5 real 8-element basis of the minimal left ideal $Cl_{2,3} P_1$. -/
noncomputable def cl23IdealBasis : Fin 8 → RealCl 2 3 :=
  ![cl23P₁, realBlade 2 3 {3, 4} * cl23P₁, realGen 2 3 1 * cl23P₁,
    realBlade 2 3 {1, 3, 4} * cl23P₁, realGen 2 3 3 * cl23P₁, realGen 2 3 4 * cl23P₁,
    realBlade 2 3 {1, 3} * cl23P₁, realBlade 2 3 {1, 4} * cl23P₁]

theorem cl23IdealBasis_def :
    cl23IdealBasis =
      ![cl23P₁, realBlade 2 3 {3, 4} * cl23P₁, realGen 2 3 1 * cl23P₁,
        realBlade 2 3 {1, 3, 4} * cl23P₁, realGen 2 3 3 * cl23P₁, realGen 2 3 4 * cl23P₁,
        realBlade 2 3 {1, 3} * cl23P₁, realBlade 2 3 {1, 4} * cl23P₁] := by rfl

private lemma cl23Lift_idealBasis (i : Fin 8) :
    cl23Lift (cl23IdealBasis i) =
      colMat 0 (![Pi.single 0 1, Pi.single 0 Complex.I, Pi.single 1 1, Pi.single 1 Complex.I,
        Pi.single 2 1, Pi.single 2 (-Complex.I), Pi.single 3 1, Pi.single 3 (-Complex.I)] i) := by
  fin_cases i <;> dsimp [cl23IdealBasis]
  · exact cl23Lift_cl23P₁.trans (matE_eq_colMat 0 0)
  · rw [monoLift_pair_P₁ cl23Lift cl23Lift_gen cl23Lift_cl23P₁ (by decide : (3 : Fin 5) < 4)]
    exact complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl23Sigma, cl23Coeff]
  · rw [monoLift_gen_P₁ cl23Lift cl23Lift_gen cl23Lift_cl23P₁ 1]
    exact complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl23Sigma, cl23Coeff]
  · rw [monoLift_triple_P₁ cl23Lift cl23Lift_gen cl23Lift_cl23P₁ (by decide : (1 : Fin 5) < 3)
      (by decide : (3 : Fin 5) < 4)]
    exact complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl23Sigma, cl23Coeff]
  · rw [monoLift_gen_P₁ cl23Lift cl23Lift_gen cl23Lift_cl23P₁ 3]
    exact complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl23Sigma, cl23Coeff]
  · rw [monoLift_gen_P₁ cl23Lift cl23Lift_gen cl23Lift_cl23P₁ 4]
    exact complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl23Sigma, cl23Coeff]
  · rw [monoLift_pair_P₁ cl23Lift cl23Lift_gen cl23Lift_cl23P₁ (by decide : (1 : Fin 5) < 3)]
    exact complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl23Sigma, cl23Coeff]
  · rw [monoLift_pair_P₁ cl23Lift cl23Lift_gen cl23Lift_cl23P₁ (by decide : (1 : Fin 5) < 4)]
    exact complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl23Sigma, cl23Coeff]

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{2,3} \simeq_{\mathbb{R}} M_4(\mathbb{C})$. -/
noncomputable def cl23AlgEquiv : RealCl 2 3 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenEquivReal (p := 2) (q := 3) (d := 4) (D := ℂ) 0 cl23Sigma cl23Coeff cl23_hinv
    cl23_hsq cl23_hcomm cl23_hanti cl23_hadj
    (by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]; norm_num)
    (complex4_colSpan_of_idealBasis cl23Lift
      ![cl23IdealBasis 0, cl23IdealBasis 2, cl23IdealBasis 4, cl23IdealBasis 6]
      ![cl23IdealBasis 1, cl23IdealBasis 3, -cl23IdealBasis 5, -cl23IdealBasis 7]
      (cl23Lift_idealBasis 0) (cl23Lift_idealBasis 2) (cl23Lift_idealBasis 4)
      (cl23Lift_idealBasis 6) (cl23Lift_idealBasis 1) (cl23Lift_idealBasis 3)
      (by dsimp; rw [map_neg]; exact colMat_neg_single_neg_I 2 _ (cl23Lift_idealBasis 5))
      (by dsimp; rw [map_neg]; exact colMat_neg_single_neg_I 3 _ (cl23Lift_idealBasis 7)))

private lemma cl23AlgEquiv_apply_eq (x : RealCl 2 3) : cl23AlgEquiv x = cl23Lift x :=
  monoGenEquivReal_apply (p := 2) (q := 3) (d := 4) (D := ℂ) 0 cl23Sigma cl23Coeff cl23_hinv
    cl23_hsq cl23_hcomm cl23_hanti cl23_hadj _ _ x

@[simp]
theorem cl23AlgEquiv_cl23P₁ : cl23AlgEquiv cl23P₁ = matE 0 0 := by
  rw [cl23AlgEquiv_apply_eq, cl23Lift_cl23P₁]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_5$ of $Cl_{2,3}$. -/
theorem cl23AlgEquiv_gen :
    (∀ i : Fin 5, cl23AlgEquiv (realGen 2 3 i) = cl23GenMat i) ∧
      cl23AlgEquiv (realGen 2 3 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      cl23AlgEquiv (realGen 2 3 1) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 + matE 2 3 + matE 3 2 ∧
      cl23AlgEquiv (realGen 2 3 2) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 - matE 2 3 + matE 3 2 ∧
      cl23AlgEquiv (realGen 2 3 3) =
        -(matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 + matE 2 0 - matE 3 1 ∧
      cl23AlgEquiv (realGen 2 3 4) =
        Complex.I • (-(matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 - matE 2 0 + matE 3 1) :=
  ⟨fun i ↦ by rw [cl23AlgEquiv_apply_eq, cl23Lift_gen],
    by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [cl23AlgEquiv_apply_eq, cl23Lift_gen]; ext r c; fin_cases r <;> fin_cases c <;>
          simp [cl23GenMat, cl23Sigma, cl23Coeff, matE_apply])⟩

/-- `cl23P₁` is a primitive idempotent in $Cl_{2,3}$. -/
theorem isPrimitiveIdempotent_cl23P₁ : TauCeti.IsPrimitiveIdempotent cl23P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl23AlgEquiv cl23AlgEquiv_cl23P₁

/-- Row 2 ring isomorphism $P_1 Cl_{2,3} P_1 \simeq \mathbb{C}$. -/
noncomputable def cl23CornerRingEquiv : isIdempotentElem_cl23P₁.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 cl23AlgEquiv.toRingEquiv isIdempotentElem_cl23P₁
    cl23AlgEquiv_cl23P₁

@[simp]
theorem cl23CornerRingEquiv_apply (x : isIdempotentElem_cl23P₁.Corner) :
    cl23CornerRingEquiv x = cl23AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl23AlgEquiv.toRingEquiv isIdempotentElem_cl23P₁
    cl23AlgEquiv_cl23P₁ x

/-- Row 2 two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_{45} P_1\}$ mapping to
$\{E_{11}, \mathrm{i} E_{11}\}$. -/
theorem cl23_corner_basis :
    cl23P₁ * 1 * cl23P₁ = cl23P₁ ∧
      cl23P₁ * realBlade 2 3 {3, 4} * cl23P₁ = realBlade 2 3 {3, 4} * cl23P₁ ∧
      cl23AlgEquiv (cl23P₁ * 1 * cl23P₁) = (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      cl23AlgEquiv (cl23P₁ * realBlade 2 3 {3, 4} * cl23P₁) =
        Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : cl23P₁ * 1 * cl23P₁ = cl23P₁ := by rw [mul_one, isIdempotentElem_cl23P₁.eq]
  have he45 : cl23AlgEquiv (realBlade 2 3 {3, 4} * cl23P₁) =
      Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
    change cl23AlgEquiv (cl23IdealBasis 1) = _
    rw [cl23AlgEquiv_apply_eq, cl23Lift_idealBasis 1]
    ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]
  have h2 : cl23P₁ * realBlade 2 3 {3, 4} * cl23P₁ = realBlade 2 3 {3, 4} * cl23P₁ := by
    apply cl23AlgEquiv.injective
    rw [mul_assoc, map_mul, cl23AlgEquiv_cl23P₁, he45, mul_smul_comm,
      (isIdempotentElem_matE (0 : Fin 4)).eq]
  exact ⟨h1, h2, by rw [h1, cl23AlgEquiv_cl23P₁], by rw [h2, he45]⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{2,3} P_1$. -/
noncomputable def cl23Spinor (s : Fin 8 → ℝ) : RealCl 2 3 :=
  (s 0 • 1 + s 1 • realBlade 2 3 {3, 4} + s 2 • realGen 2 3 1 +
      s 3 • realBlade 2 3 {1, 3, 4} + s 4 • realGen 2 3 3 + s 5 • realGen 2 3 4 +
      s 6 • realBlade 2 3 {1, 3} + s 7 • realBlade 2 3 {1, 4}) * cl23P₁

theorem cl23Spinor_def (s : Fin 8 → ℝ) :
    cl23Spinor s =
      (s 0 • 1 + s 1 • realBlade 2 3 {3, 4} + s 2 • realGen 2 3 1 +
          s 3 • realBlade 2 3 {1, 3, 4} + s 4 • realGen 2 3 3 + s 5 • realGen 2 3 4 +
          s 6 • realBlade 2 3 {1, 3} + s 7 • realBlade 2 3 {1, 4}) * cl23P₁ := by rfl

private lemma cl23Spinor_eq_sum (s : Fin 8 → ℝ) :
    cl23Spinor s = ∑ i : Fin 8, s i • cl23IdealBasis i := by
  rw [cl23Spinor_def, Fin.sum_univ_eight]
  simp only [cl23IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_mul, smul_mul_assoc, one_mul, add_assoc]

/-- Row 6 complex $4 \times 4$ matrix representation $\hat{\Psi}$ of `cl23Spinor s`. -/
theorem cl23AlgEquiv_spinor (s : Fin 8 → ℝ) :
    cl23AlgEquiv (cl23Spinor s) =
        ((s 0 : ℂ) + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) +
          ((s 2 : ℂ) + Complex.I * s 3) • matE 1 0 +
          ((s 4 : ℂ) - Complex.I * s 5) • matE 2 0 +
          ((s 6 : ℂ) - Complex.I * s 7) • matE 3 0 ∧
      cl23AlgEquiv (cl23Spinor s) =
        colMat 0 ![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) + Complex.I * s 3,
          (s 4 : ℂ) - Complex.I * s 5, (s 6 : ℂ) - Complex.I * s 7] :=
  complex4_spinor_eq_of_basis cl23AlgEquiv cl23IdealBasis _
    (fun i ↦ by rw [cl23AlgEquiv_apply_eq, cl23Lift_idealBasis]) s (cl23Spinor s)
    (cl23Spinor_eq_sum s) _
    (fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_eight]) _
    (by ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply])

private lemma cl23_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 3) cl23P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl23P₁_def, cl23P_def, ← realBlade_singleton,
    show (fun _ : Fin 2 ↦ true) = ![true, true] by ext i; fin_cases i <;> rfl]
  exact scalarTrace_involutionCube_two_tt (by decide) (by decide) (by decide)

/-- Row 3: `cl23IdealBasis` is an $\mathbb{R}$-basis of $Cl_{2,3} P_1$, generated over the
corner $\mathbb{C}$ by $\{P_1, \mathbf{e}_2 P_1, \mathbf{e}_4 P_1, \mathbf{e}_{24} P_1\}$. -/
theorem cl23_ideal_span :
    LinearIndependent ℝ cl23IdealBasis ∧
      Submodule.span ℝ (Set.range cl23IdealBasis) =
        (Ideal.span {cl23P₁} : Ideal (RealCl 2 3)).restrictScalars ℝ ∧
      (Ideal.span {cl23P₁, realGen 2 3 1 * cl23P₁, realGen 2 3 3 * cl23P₁,
        realBlade 2 3 {1, 3} * cl23P₁} : Ideal (RealCl 2 3)) = Ideal.span {cl23P₁} ∧
      (realGen 2 3 1 * cl23P₁) * (cl23P₁ * realBlade 2 3 {3, 4} * cl23P₁) =
        realBlade 2 3 {1, 3, 4} * cl23P₁ ∧
      (realGen 2 3 3 * cl23P₁) * (cl23P₁ * realBlade 2 3 {3, 4} * cl23P₁) =
        -(realGen 2 3 4 * cl23P₁) ∧
      (realBlade 2 3 {1, 3} * cl23P₁) * (cl23P₁ * realBlade 2 3 {3, 4} * cl23P₁) =
        -(realBlade 2 3 {1, 4} * cl23P₁) := by
  have hmem : ∀ i : Fin 8, cl23IdealBasis i ∈ (Ideal.span {cl23P₁} : Ideal (RealCl 2 3)) :=
    fun i ↦ by
      fin_cases i <;> dsimp [cl23IdealBasis]
      · exact Ideal.subset_span rfl
      all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_complex4 cl23AlgEquiv isIdempotentElem_cl23P₁
    cl23_scalarTrace_P₁ hmem (fun g ↦ by rw [← cl23Spinor_eq_sum]; exact (cl23AlgEquiv_spinor g).2)
    fun g h0 h1 h2 h3 i ↦ by
      fin_cases i <;> first
        | simpa using congrArg Complex.re h0 | simpa using congrArg Complex.im h0
        | simpa using congrArg Complex.re h1 | simpa using congrArg Complex.im h1
        | simpa using congrArg Complex.re h2 | simpa using congrArg Complex.im h2
        | simpa using congrArg Complex.re h3 | simpa using congrArg Complex.im h3
  refine ⟨hli, hsp, ideal_span_of_four_complex, ?_, ?_, ?_⟩
  · exact complex4_ideal_mul_i cl23AlgEquiv cl23_corner_basis.2.2.2 1
      (by rw [cl23AlgEquiv_apply_eq]; exact cl23Lift_idealBasis 2)
      (by rw [cl23AlgEquiv_apply_eq]; exact cl23Lift_idealBasis 3)
  · exact complex4_ideal_mul_neg_i cl23AlgEquiv cl23_corner_basis.2.2.2 2
      (by rw [cl23AlgEquiv_apply_eq]; exact cl23Lift_idealBasis 4)
      (by rw [cl23AlgEquiv_apply_eq]; exact cl23Lift_idealBasis 5)
  · exact complex4_ideal_mul_neg_i cl23AlgEquiv cl23_corner_basis.2.2.2 3
      (by rw [cl23AlgEquiv_apply_eq]; exact cl23Lift_idealBasis 6)
      (by rw [cl23AlgEquiv_apply_eq]; exact cl23Lift_idealBasis 7)

/-- Row 7 squared spinor norm in $Cl_{2,3}$:
$-\langle \mathbf{e}_{12} \cliffordconjugate{\Psi} \mathbf{e}_{12} \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^8 s_i^2$. -/
theorem cl23Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 2 3 (cl23Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 3)
          (realBlade 2 3 {0, 1} * star (cl23Spinor s) * realBlade 2 3 {0, 1} *
            cl23Spinor s) ∧
      realSpinorNormSq 2 3 (cl23Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_star (p := 2) (q := 3) (by decide) (cl23Spinor s)
    rw [posIndexFinset_two, show 2 * (2 - 1) / 2 = 1 by norm_num, pow_one, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hv : ∑ r : Fin 4,
        star ((![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) + Complex.I * s 3,
          (s 4 : ℂ) - Complex.I * s 5, (s 6 : ℂ) - Complex.I * s 7] : Fin 4 → ℂ) r) *
          (![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) + Complex.I * s 3,
          (s 4 : ℂ) - Complex.I * s 5, (s 6 : ℂ) - Complex.I * s 7] : Fin 4 → ℂ) r =
        algebraMap ℝ ℂ (∑ i : Fin 8, s i ^ 2) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_eight]
      apply Complex.ext <;> simp [pow_two] <;> ring
    exact complex4_spinor_normSq_aux cl23_hinv cl23_hsq cl23_hcomm cl23_hanti cl23_hadj
      cl23AlgEquiv cl23AlgEquiv_apply_eq cl23AlgEquiv_cl23P₁ cl23_scalarTrace_P₁
      (cl23AlgEquiv_spinor s).2 hv

/-- Erratum (`spinorTables.tex`, $Cl_{2,3}$ Row 7): the printed factor $1/8$ disagrees with the
true spinor norm squared $\frac{1}{4}\sum_{i=1}^8 s_i^2$ at `s := Pi.single 0 1` ($1/4 \ne 1/8$).
-/
theorem cl23_row7_erratum_counterexample :
    let s : Fin 8 → ℝ := Pi.single 0 1
    realSpinorNormSq 2 3 (cl23Spinor s) ≠ (8⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  intro s h
  rw [(cl23Spinor_normSq s).2, Fin.sum_univ_eight] at h
  simp [s] at h

/-! ### $Cl_{1,4}[{}^2\mathbb{H}(2)]$ (Table VII Part B + Row 7 Erratum) -/

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{1,4}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{2345})$. -/
noncomputable def cl14P (ε : Fin 2 → Bool) : RealCl 1 4 :=
  involutionCube ![realGen 1 4 0, realBlade 1 4 {1, 2, 3, 4}] ε

theorem cl14P_def (ε : Fin 2 → Bool) :
    cl14P ε = involutionCube ![realGen 1 4 0, realBlade 1 4 {1, 2, 3, 4}] ε := by rfl

/-- `cl14P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl14P : CompleteOrthogonalIdempotents cl14P := by
  have hcl : cl14P = involutionCube ![realBlade 1 4 {0}, realBlade 1 4 {1, 2, 3, 4}] := by
    funext ε; rw [cl14P_def, realBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (realBlade_sq_one_of_sign (p := 1) (q := 4) (s := {0}) (by decide))
    (realBlade_sq_one_of_sign (p := 1) (q := 4) (s := {1, 2, 3, 4}) (by decide))
    (commute_realBlade_of_sign (p := 1) (q := 4) (s := {0}) (t := {1, 2, 3, 4}) (by decide))

/-- Primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{2345})$ of
$Cl_{1,4}$. -/
noncomputable def cl14P₁ : RealCl 1 4 := cl14P ![true, true]

/-- Complementary primitive idempotent
$P_3 = \widehat{P_1} = \frac{1}{4}(1 - \mathbf{e}_1)(1 + \mathbf{e}_{2345})$ of $Cl_{1,4}$. -/
noncomputable def cl14P₃ : RealCl 1 4 := cl14P ![false, true]

theorem cl14P₁_def : cl14P₁ = cl14P ![true, true] := by rfl
theorem cl14P₃_def : cl14P₃ = cl14P ![false, true] := by rfl

theorem isIdempotentElem_cl14P₁ : IsIdempotentElem cl14P₁ :=
  completeOrthogonalIdempotents_cl14P.idem _

theorem isIdempotentElem_cl14P₃ : IsIdempotentElem cl14P₃ :=
  completeOrthogonalIdempotents_cl14P.idem _

/-- Grade inversion exchanges $P_1$ and $P_3$ in $Cl_{1,4}$: $\widehat{P_1} = P_3$. -/
@[simp]
theorem involute_cl14P₁ : CliffordAlgebra.involute cl14P₁ = cl14P₃ := by
  rw [cl14P₁_def, cl14P₃_def]; simp_rw [cl14P_def]
  rw [involutionCube_two_eq, involutionCube_two_eq,
    involutionFactor_true, involutionFactor_true, involutionFactor_false, map_mul,
    invOf_two_realCl, map_mul, map_mul, AlgHom.commutes, map_add, map_add, map_one,
    realGen_def, CliffordAlgebra.involute_ι, involute_realBlade]
  have h4 : (({1, 2, 3, 4} : Finset (Fin 5)).card : ℕ) = 4 := by decide
  rw [h4]; norm_num; rw [sub_eq_add_neg]

private def cl14Sigma : Fin 5 → Fin 2 → Fin 2 :=
  ![![0, 1], ![1, 0], ![1, 0], ![1, 0], ![1, 0]]

private def cl14Coeff₁ : Fin 5 → Fin 2 → ℍ[ℝ] :=
  ![![1, -1], ![1, -1], ![-quatQ1, -quatQ1], ![-quatQ2, -quatQ2], ![-quatQ3, -quatQ3]]

private def cl14Coeff₂ : Fin 5 → Fin 2 → ℍ[ℝ] :=
  ![![-1, 1], ![-1, 1], ![quatQ1, quatQ1], ![quatQ2, quatQ2], ![quatQ3, quatQ3]]

private lemma cl14Coeff₂_eq_neg (i : Fin 5) (r : Fin 2) :
    cl14Coeff₂ i r = -cl14Coeff₁ i r := by
  fin_cases i <;> fin_cases r <;> simp [cl14Coeff₁, cl14Coeff₂]

private lemma cl14_hinv : ∀ i r, cl14Sigma i (cl14Sigma i r) = r := fun i r ↦ by
  fin_cases i <;> fin_cases r <;> rfl

private lemma cl14_hsq₁ : ∀ i r, cl14Coeff₁ i r * cl14Coeff₁ i (cl14Sigma i r) =
    algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight 1 4 i) := fun i r ↦ by
  fin_cases i <;> fin_cases r <;> apply QuaternionAlgebra.ext <;>
    simp [cl14Sigma, cl14Coeff₁, TauCeti.realCliffordWeight_of_lt,
      TauCeti.realCliffordWeight_of_le, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl14_hcomm : ∀ i j, i ≠ j → ∀ r,
    cl14Sigma j (cl14Sigma i r) = cl14Sigma i (cl14Sigma j r) := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> first | exact absurd rfl hij | rfl

private lemma cl14_hanti₁ : ∀ i j, i ≠ j → ∀ r,
    cl14Coeff₁ i r * cl14Coeff₁ j (cl14Sigma i r) +
      cl14Coeff₁ j r * cl14Coeff₁ i (cl14Sigma j r) = 0 := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> apply QuaternionAlgebra.ext <;>
      simp [cl14Sigma, cl14Coeff₁, quatQ1_def, quatQ2_def, quatQ3_def])

private lemma cl14_hadj₁ : ∀ i r,
    star (cl14Coeff₁ i (cl14Sigma i r)) = TauCeti.realCliffordWeight 1 4 i • cl14Coeff₁ i r :=
  fun i r ↦ by
    fin_cases i <;> fin_cases r <;> apply QuaternionAlgebra.ext <;>
      simp [cl14Sigma, cl14Coeff₁, TauCeti.realCliffordWeight_of_lt,
        TauCeti.realCliffordWeight_of_le, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl14_hsq₂ : ∀ i r, cl14Coeff₂ i r * cl14Coeff₂ i (cl14Sigma i r) =
    algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight 1 4 i) := fun i r ↦ by
  simp only [cl14Coeff₂_eq_neg, neg_mul_neg]; exact cl14_hsq₁ i r

private lemma cl14_hanti₂ : ∀ i j, i ≠ j → ∀ r,
    cl14Coeff₂ i r * cl14Coeff₂ j (cl14Sigma i r) +
      cl14Coeff₂ j r * cl14Coeff₂ i (cl14Sigma j r) = 0 := fun i j hij r ↦ by
  simp only [cl14Coeff₂_eq_neg, neg_mul_neg]; exact cl14_hanti₁ i j hij r

private lemma cl14_hadj₂ : ∀ i r,
    star (cl14Coeff₂ i (cl14Sigma i r)) = TauCeti.realCliffordWeight 1 4 i • cl14Coeff₂ i r :=
  fun i r ↦ by simp only [cl14Coeff₂_eq_neg, star_neg, smul_neg, cl14_hadj₁ i r]

private noncomputable def cl14Lift₁ : RealCl 1 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenLiftReal cl14Sigma cl14Coeff₁ cl14_hinv cl14_hsq₁ cl14_hcomm cl14_hanti₁

private noncomputable def cl14Lift₂ : RealCl 1 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenLiftReal cl14Sigma cl14Coeff₂ cl14_hinv cl14_hsq₂ cl14_hcomm cl14_hanti₂

private lemma cl14Lift₁_gen (i : Fin 5) :
    cl14Lift₁ (realGen 1 4 i) = monoMat (cl14Sigma i) (cl14Coeff₁ i) :=
  monoGenLiftReal_gen (p := 1) (q := 4)
    cl14Sigma cl14Coeff₁ cl14_hinv cl14_hsq₁ cl14_hcomm cl14_hanti₁ i

private lemma cl14Lift₂_gen (i : Fin 5) :
    cl14Lift₂ (realGen 1 4 i) = monoMat (cl14Sigma i) (cl14Coeff₂ i) :=
  monoGenLiftReal_gen (p := 1) (q := 4)
    cl14Sigma cl14Coeff₂ cl14_hinv cl14_hsq₂ cl14_hcomm cl14_hanti₂ i

private lemma cl14Lift₂_eq_involute (x : RealCl 1 4) :
    cl14Lift₂ x = cl14Lift₁ (CliffordAlgebra.involute x) := by
  have h : cl14Lift₂ = cl14Lift₁.comp CliffordAlgebra.involute := by
    refine CliffordAlgebra.hom_ext ((Pi.basisFun ℝ (Fin 5)).ext fun i ↦ ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Pi.basisFun_apply]
    rw [← realGen_def, cl14Lift₂_gen, realGen_def, CliffordAlgebra.involute_ι, map_neg,
      ← realGen_def, cl14Lift₁_gen]
    apply Matrix.ext; intro r c
    by_cases hc : c = cl14Sigma i r <;> simp [cl14Coeff₂_eq_neg, monoMat_apply, hc]
  exact congrArg (· x) h

private lemma cl14Lift₁_cl14P₁ : cl14Lift₁ cl14P₁ = matE 0 0 := by
  rw [cl14P₁_def, cl14P_def, involutionCube_two_eq, involutionFactor_true, involutionFactor_true,
    realBlade_quad (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)
      (by decide : (3 : Fin 5) < 4)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_mul, map_mul, map_mul,
    cl14Lift₁_gen 0, cl14Lift₁_gen 1, cl14Lift₁_gen 2, cl14Lift₁_gen 3, cl14Lift₁_gen 4]
  simp only [monoMat_mul_monoMat]
  exact monoMat_diag_half_mul (fun r ↦ by fin_cases r <;> rfl)
    (fun r ↦ by fin_cases r <;> rfl)
    (fun r s hrs ↦ by
      simp only [matE_apply]; rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd rfl hrs)
    fun r ↦ by
      fin_cases r <;> apply QuaternionAlgebra.ext <;>
        simp [cl14Sigma, cl14Coeff₁, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]; norm_num

private lemma cl14Lift₁_cl14P₃ : cl14Lift₁ cl14P₃ = 0 := by
  rw [cl14P₃_def, cl14P_def, involutionCube_two_eq, involutionFactor_false, involutionFactor_true,
    sub_eq_add_neg, realBlade_quad (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)
      (by decide : (3 : Fin 5) < 4)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_neg, map_mul, map_mul, map_mul,
    cl14Lift₁_gen 0, cl14Lift₁_gen 1, cl14Lift₁_gen 2, cl14Lift₁_gen 3, cl14Lift₁_gen 4]
  have hneg : -monoMat (cl14Sigma 0) (cl14Coeff₁ 0) = monoMat (cl14Sigma 0) (-cl14Coeff₁ 0) := by
    apply Matrix.ext; intro r c; by_cases hc : c = cl14Sigma 0 r <;> simp [monoMat_apply, hc]
  rw [hneg]
  simp only [monoMat_mul_monoMat]
  exact monoMat_diag_half_mul (fun r ↦ by fin_cases r <;> rfl)
    (fun r ↦ by fin_cases r <;> rfl) (fun _ _ _ ↦ rfl)
    fun r ↦ by
      fin_cases r <;> apply QuaternionAlgebra.ext <;>
        simp [cl14Sigma, cl14Coeff₁, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl14Lift₂_cl14P₁ : cl14Lift₂ cl14P₁ = 0 := by
  rw [cl14Lift₂_eq_involute, involute_cl14P₁, cl14Lift₁_cl14P₃]

private lemma cl14Lift₂_cl14P₃ : cl14Lift₂ cl14P₃ = matE 0 0 := by
  rw [cl14Lift₂_eq_involute, ← involute_cl14P₁, CliffordAlgebra.involute_involute,
    cl14Lift₁_cl14P₁]

/-- Row 5 first-ideal 8-element real basis of $Cl_{1,4} P_1$. -/
noncomputable def cl14IdealBasis₁ : Fin 8 → RealCl 1 4 :=
  ![-cl14P₁, -(realBlade 1 4 {1, 2} * cl14P₁), realBlade 1 4 {1, 3} * cl14P₁,
    realBlade 1 4 {1, 4} * cl14P₁, -(realGen 1 4 1 * cl14P₁), realGen 1 4 2 * cl14P₁,
    -(realGen 1 4 3 * cl14P₁), realGen 1 4 4 * cl14P₁]

/-- Row 5 second-ideal 8-element real basis of $Cl_{1,4} \widehat{P_1} = Cl_{1,4} P_3$. -/
noncomputable def cl14IdealBasis₂ : Fin 8 → RealCl 1 4 :=
  ![-cl14P₃, -(realBlade 1 4 {1, 2} * cl14P₃), realBlade 1 4 {1, 3} * cl14P₃,
    realBlade 1 4 {1, 4} * cl14P₃, realGen 1 4 1 * cl14P₃, -(realGen 1 4 2 * cl14P₃),
    realGen 1 4 3 * cl14P₃, -(realGen 1 4 4 * cl14P₃)]

theorem cl14IdealBasis₁_def :
    cl14IdealBasis₁ =
      ![-cl14P₁, -(realBlade 1 4 {1, 2} * cl14P₁), realBlade 1 4 {1, 3} * cl14P₁,
        realBlade 1 4 {1, 4} * cl14P₁, -(realGen 1 4 1 * cl14P₁), realGen 1 4 2 * cl14P₁,
        -(realGen 1 4 3 * cl14P₁), realGen 1 4 4 * cl14P₁] := by rfl

theorem cl14IdealBasis₂_def :
    cl14IdealBasis₂ =
      ![-cl14P₃, -(realBlade 1 4 {1, 2} * cl14P₃), realBlade 1 4 {1, 3} * cl14P₃,
        realBlade 1 4 {1, 4} * cl14P₃, realGen 1 4 1 * cl14P₃, -(realGen 1 4 2 * cl14P₃),
        realGen 1 4 3 * cl14P₃, -(realGen 1 4 4 * cl14P₃)] := by rfl

private lemma cl14IdealBasis₂_eq_involute (i : Fin 8) :
    cl14IdealBasis₂ i = CliffordAlgebra.involute (cl14IdealBasis₁ i) := by
  have hb : ∀ {a b : Fin 5}, a ≠ b →
      CliffordAlgebra.involute (realBlade 1 4 {a, b}) = realBlade 1 4 {a, b} := fun h ↦ by
    rw [involute_realBlade, Finset.card_pair h]; norm_num
  fin_cases i <;>
    simp [cl14IdealBasis₁_def, cl14IdealBasis₂_def, map_neg, map_mul, involute_cl14P₁,
      hb (by decide : (1 : Fin 5) ≠ 2), hb (by decide : (1 : Fin 5) ≠ 3),
      hb (by decide : (1 : Fin 5) ≠ 4), realGen_def, CliffordAlgebra.involute_ι]

private lemma cl14Lift₁_idealBasis (i : Fin 8) :
    cl14Lift₁ (cl14IdealBasis₁ i) =
      colMat 0 (![![-1, 0], ![quatQ1, 0], ![-quatQ2, 0], ![-quatQ3, 0],
        ![0, 1], ![0, -quatQ1], ![0, quatQ2], ![0, -quatQ3]] i) := by
  fin_cases i <;> dsimp [cl14IdealBasis₁]
  · rw [map_neg, cl14Lift₁_cl14P₁, matE_eq_colMat, colMat_neg]
    exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp
  · rw [map_neg, monoLift_pair_P₁ cl14Lift₁ cl14Lift₁_gen cl14Lift₁_cl14P₁
      (by decide : (1 : Fin 5) < 2), colMat_neg]
    exact quat2_col_close _ _ fun r ↦ by
      fin_cases r <;> simp [cl14Sigma, cl14Coeff₁, quatQ1_def]
  · rw [monoLift_pair_P₁ cl14Lift₁ cl14Lift₁_gen cl14Lift₁_cl14P₁ (by decide : (1 : Fin 5) < 3)]
    exact quat2_col_close _ _ fun r ↦ by
      fin_cases r <;> simp [cl14Sigma, cl14Coeff₁, quatQ2_def]
  · rw [monoLift_pair_P₁ cl14Lift₁ cl14Lift₁_gen cl14Lift₁_cl14P₁ (by decide : (1 : Fin 5) < 4)]
    exact quat2_col_close _ _ fun r ↦ by
      fin_cases r <;> simp [cl14Sigma, cl14Coeff₁, quatQ3_def]
  · rw [map_neg, monoLift_gen_P₁ cl14Lift₁ cl14Lift₁_gen cl14Lift₁_cl14P₁ 1, colMat_neg]
    exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl14Sigma, cl14Coeff₁]
  · rw [monoLift_gen_P₁ cl14Lift₁ cl14Lift₁_gen cl14Lift₁_cl14P₁ 2]
    exact quat2_col_close _ _ fun r ↦ by
      fin_cases r <;> simp [cl14Sigma, cl14Coeff₁, quatQ1_def]
  · rw [map_neg, monoLift_gen_P₁ cl14Lift₁ cl14Lift₁_gen cl14Lift₁_cl14P₁ 3, colMat_neg]
    exact quat2_col_close _ _ fun r ↦ by
      fin_cases r <;> simp [cl14Sigma, cl14Coeff₁, quatQ2_def]
  · rw [monoLift_gen_P₁ cl14Lift₁ cl14Lift₁_gen cl14Lift₁_cl14P₁ 4]
    exact quat2_col_close _ _ fun r ↦ by
      fin_cases r <;> simp [cl14Sigma, cl14Coeff₁, quatQ3_def]

private lemma cl14Lift₂_idealBasis (i : Fin 8) :
    cl14Lift₂ (cl14IdealBasis₂ i) =
      colMat 0 (![![-1, 0], ![quatQ1, 0], ![-quatQ2, 0], ![-quatQ3, 0],
        ![0, 1], ![0, -quatQ1], ![0, quatQ2], ![0, -quatQ3]] i) := by
  rw [cl14IdealBasis₂_eq_involute, cl14Lift₂_eq_involute, CliffordAlgebra.involute_involute,
    cl14Lift₁_idealBasis]

private lemma cl14Lift₁_idealBasis₂_zero (i : Fin 8) :
    cl14Lift₁ (cl14IdealBasis₂ i) = 0 := by
  fin_cases i <;> simp [cl14IdealBasis₂_def, cl14Lift₁_cl14P₃]

private lemma cl14Lift₂_idealBasis₁_zero (i : Fin 8) :
    cl14Lift₂ (cl14IdealBasis₁ i) = 0 := by
  rw [cl14Lift₂_eq_involute, ← cl14IdealBasis₂_eq_involute, cl14Lift₁_idealBasis₂_zero]

private lemma cl14_col_pos (q : ℍ[ℝ]) (k : Fin 8) (i : Fin 2)
    (h : (![![-1, 0], ![quatQ1, 0], ![-quatQ2, 0], ![-quatQ3, 0],
      ![0, 1], ![0, -quatQ1], ![0, quatQ2], ![0, -quatQ3]] : Fin 8 → Fin 2 → ℍ[ℝ]) k =
      Pi.single i q) :
    cl14Lift₁ (cl14IdealBasis₁ k) = colMat 0 (Pi.single i q) := by
  rw [cl14Lift₁_idealBasis, h]

private lemma cl14_col_neg (q : ℍ[ℝ]) (k : Fin 8) (i : Fin 2)
    (h : -((![![-1, 0], ![quatQ1, 0], ![-quatQ2, 0], ![-quatQ3, 0],
      ![0, 1], ![0, -quatQ1], ![0, quatQ2], ![0, -quatQ3]] : Fin 8 → Fin 2 → ℍ[ℝ]) k) =
      Pi.single i q) :
    cl14Lift₁ (-cl14IdealBasis₁ k) = colMat 0 (Pi.single i q) := by
  rw [map_neg, cl14Lift₁_idealBasis, colMat_neg, h]

private lemma cl14_pair_col (q : ℍ[ℝ]) {a b : RealCl 1 4}
    (ha : cl14Lift₁ a = colMat 0 (Pi.single 0 q))
    (hb : cl14Lift₁ b = colMat 0 (Pi.single 1 q))
    (ha0 : cl14Lift₂ a = 0) (hb0 : cl14Lift₂ b = 0) :
    (∀ i : Fin 2, cl14Lift₁ (![a, b] i) = colMat 0 (Pi.single i q) ∧ cl14Lift₂ (![a, b] i) = 0) ∧
    (∀ i : Fin 2,
      cl14Lift₁ (![CliffordAlgebra.involute a, CliffordAlgebra.involute b] i) = 0 ∧
      cl14Lift₂ (![CliffordAlgebra.involute a, CliffordAlgebra.involute b] i) =
        colMat 0 (Pi.single i q)) :=
  ⟨fun i ↦ by fin_cases i <;> [exact ⟨ha, ha0⟩; exact ⟨hb, hb0⟩],
   fun i ↦ by
    fin_cases i
    · exact ⟨by dsimp; rw [← cl14Lift₂_eq_involute, ha0],
        by dsimp; rw [cl14Lift₂_eq_involute, CliffordAlgebra.involute_involute, ha]⟩
    · exact ⟨by dsimp; rw [← cl14Lift₂_eq_involute, hb0],
        by dsimp; rw [cl14Lift₂_eq_involute, CliffordAlgebra.involute_involute, hb]⟩⟩

private lemma cl14Lift_colBasis :
    (∀ i : Fin 2, cl14Lift₁ (![-cl14IdealBasis₁ 0, cl14IdealBasis₁ 4] i) =
      colMat 0 (Pi.single i 1) ∧ cl14Lift₂ (![-cl14IdealBasis₁ 0, cl14IdealBasis₁ 4] i) = 0) ∧
    (∀ i : Fin 2, cl14Lift₁ (![cl14IdealBasis₁ 1, -cl14IdealBasis₁ 5] i) =
      colMat 0 (Pi.single i quatQ1) ∧ cl14Lift₂ (![cl14IdealBasis₁ 1, -cl14IdealBasis₁ 5] i) = 0) ∧
    (∀ i : Fin 2, cl14Lift₁ (![-cl14IdealBasis₁ 2, cl14IdealBasis₁ 6] i) =
      colMat 0 (Pi.single i quatQ2) ∧ cl14Lift₂ (![-cl14IdealBasis₁ 2, cl14IdealBasis₁ 6] i) = 0) ∧
    (∀ i : Fin 2, cl14Lift₁ (![-cl14IdealBasis₁ 3, -cl14IdealBasis₁ 7] i) =
      colMat 0 (Pi.single i quatQ3) ∧
      cl14Lift₂ (![-cl14IdealBasis₁ 3, -cl14IdealBasis₁ 7] i) = 0) ∧
    (∀ i : Fin 2, cl14Lift₁ (![CliffordAlgebra.involute (-cl14IdealBasis₁ 0),
        CliffordAlgebra.involute (cl14IdealBasis₁ 4)] i) = 0 ∧
      cl14Lift₂ (![CliffordAlgebra.involute (-cl14IdealBasis₁ 0),
        CliffordAlgebra.involute (cl14IdealBasis₁ 4)] i) = colMat 0 (Pi.single i 1)) ∧
    (∀ i : Fin 2, cl14Lift₁ (![CliffordAlgebra.involute (cl14IdealBasis₁ 1),
        CliffordAlgebra.involute (-cl14IdealBasis₁ 5)] i) = 0 ∧
      cl14Lift₂ (![CliffordAlgebra.involute (cl14IdealBasis₁ 1),
        CliffordAlgebra.involute (-cl14IdealBasis₁ 5)] i) = colMat 0 (Pi.single i quatQ1)) ∧
    (∀ i : Fin 2, cl14Lift₁ (![CliffordAlgebra.involute (-cl14IdealBasis₁ 2),
        CliffordAlgebra.involute (cl14IdealBasis₁ 6)] i) = 0 ∧
      cl14Lift₂ (![CliffordAlgebra.involute (-cl14IdealBasis₁ 2),
        CliffordAlgebra.involute (cl14IdealBasis₁ 6)] i) = colMat 0 (Pi.single i quatQ2)) ∧
    (∀ i : Fin 2, cl14Lift₁ (![CliffordAlgebra.involute (-cl14IdealBasis₁ 3),
        CliffordAlgebra.involute (-cl14IdealBasis₁ 7)] i) = 0 ∧
      cl14Lift₂ (![CliffordAlgebra.involute (-cl14IdealBasis₁ 3),
        CliffordAlgebra.involute (-cl14IdealBasis₁ 7)] i) = colMat 0 (Pi.single i quatQ3)) := by
  have p0 := cl14_pair_col 1
    (cl14_col_neg 1 0 0 (by funext r; fin_cases r <;> simp))
    (cl14_col_pos 1 4 1 (by funext r; fin_cases r <;> simp))
    (by rw [map_neg, cl14Lift₂_idealBasis₁_zero 0, neg_zero]) (cl14Lift₂_idealBasis₁_zero 4)
  have p1 := cl14_pair_col quatQ1
    (cl14_col_pos quatQ1 1 0 (by funext r; fin_cases r <;> simp))
    (cl14_col_neg quatQ1 5 1 (by funext r; fin_cases r <;> simp))
    (cl14Lift₂_idealBasis₁_zero 1) (by rw [map_neg, cl14Lift₂_idealBasis₁_zero 5, neg_zero])
  have p2 := cl14_pair_col quatQ2
    (cl14_col_neg quatQ2 2 0 (by funext r; fin_cases r <;> simp))
    (cl14_col_pos quatQ2 6 1 (by funext r; fin_cases r <;> simp))
    (by rw [map_neg, cl14Lift₂_idealBasis₁_zero 2, neg_zero]) (cl14Lift₂_idealBasis₁_zero 6)
  have p3 := cl14_pair_col quatQ3
    (cl14_col_neg quatQ3 3 0 (by funext r; fin_cases r <;> simp))
    (cl14_col_neg quatQ3 7 1 (by funext r; fin_cases r <;> simp))
    (by rw [map_neg, cl14Lift₂_idealBasis₁_zero 3, neg_zero])
    (by rw [map_neg, cl14Lift₂_idealBasis₁_zero 7, neg_zero])
  exact ⟨p0.1, p1.1, p2.1, p3.1, p0.2, p1.2, p2.2, p3.2⟩

/-- Canonical $\mathbb{R}$-algebra isomorphism
$Cl_{1,4} \simeq_{\mathbb{R}} M_2(\mathbb{H}) \times M_2(\mathbb{H})$. -/
noncomputable def cl14AlgEquiv :
    RealCl 1 4 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] × Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenEquivRealProd (p := 1) (q := 4) (d := 2) (D := ℍ[ℝ]) 0
    cl14Sigma cl14Coeff₁ cl14_hinv cl14_hsq₁ cl14_hcomm cl14_hanti₁ cl14_hadj₁
    cl14Sigma cl14Coeff₂ cl14_hinv cl14_hsq₂ cl14_hcomm cl14_hanti₂ cl14_hadj₂
    (by rw [finrank_quaternion_real]; norm_num)
    (colSpan_prod_of_basis_quat 0 cl14Lift₁ cl14Lift₂ _ _ _ _ _ _ _ _
      cl14Lift_colBasis.1 cl14Lift_colBasis.2.1 cl14Lift_colBasis.2.2.1
      cl14Lift_colBasis.2.2.2.1 cl14Lift_colBasis.2.2.2.2.1 cl14Lift_colBasis.2.2.2.2.2.1
      cl14Lift_colBasis.2.2.2.2.2.2.1 cl14Lift_colBasis.2.2.2.2.2.2.2)

private lemma cl14AlgEquiv_apply_eq (x : RealCl 1 4) :
    cl14AlgEquiv x = (cl14Lift₁ x, cl14Lift₂ x) :=
  monoGenEquivRealProd_apply (p := 1) (q := 4) (d := 2) (D := ℍ[ℝ]) 0
    cl14Sigma cl14Coeff₁ cl14_hinv cl14_hsq₁ cl14_hcomm cl14_hanti₁ cl14_hadj₁
    cl14Sigma cl14Coeff₂ cl14_hinv cl14_hsq₂ cl14_hcomm cl14_hanti₂ cl14_hadj₂ _ _ x

@[simp]
theorem cl14AlgEquiv_cl14P₁ : cl14AlgEquiv cl14P₁ = (matE 0 0, 0) := by
  rw [cl14AlgEquiv_apply_eq, cl14Lift₁_cl14P₁, cl14Lift₂_cl14P₁]

@[simp]
theorem cl14AlgEquiv_cl14P₃ : cl14AlgEquiv cl14P₃ = (0, matE 0 0) := by
  rw [cl14AlgEquiv_apply_eq, cl14Lift₁_cl14P₃, cl14Lift₂_cl14P₃]

theorem isPrimitiveIdempotent_cl14P₁ : TauCeti.IsPrimitiveIdempotent cl14P₁ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE 0 cl14AlgEquiv cl14AlgEquiv_cl14P₁

theorem isPrimitiveIdempotent_cl14P₃ : TauCeti.IsPrimitiveIdempotent cl14P₃ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE_snd 0 cl14AlgEquiv cl14AlgEquiv_cl14P₃

/-- Row 4 block-diagonal quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_5$
of $Cl_{1,4}$. -/
theorem cl14_blockDiag_gen :
    blockDiagAlgHom ℝ 2 (cl14AlgEquiv (realGen 1 4 0)) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      blockDiagAlgHom ℝ 2 (cl14AlgEquiv (realGen 1 4 1)) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 - matE 2 3 + matE 3 2 ∧
      blockDiagAlgHom ℝ 2 (cl14AlgEquiv (realGen 1 4 2)) =
        quatQ1 • (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 + matE 2 3 + matE 3 2) ∧
      blockDiagAlgHom ℝ 2 (cl14AlgEquiv (realGen 1 4 3)) =
        quatQ2 • (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 + matE 2 3 + matE 3 2) ∧
      blockDiagAlgHom ℝ 2 (cl14AlgEquiv (realGen 1 4 4)) =
        quatQ3 •
          (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 + matE 2 3 + matE 3 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cl14AlgEquiv_apply_eq, cl14Lift₁_gen, cl14Lift₂_gen]
    dsimp [cl14Sigma, cl14Coeff₁, cl14Coeff₂]
    rw [blockDiag_mono_diag]; simp [sub_eq_add_neg, add_assoc]
  · rw [cl14AlgEquiv_apply_eq, cl14Lift₁_gen, cl14Lift₂_gen]
    dsimp [cl14Sigma, cl14Coeff₁, cl14Coeff₂]
    rw [blockDiag_mono_anti]; simp [sub_eq_add_neg, add_assoc]
  · rw [cl14AlgEquiv_apply_eq, cl14Lift₁_gen, cl14Lift₂_gen]
    dsimp [cl14Sigma, cl14Coeff₁, cl14Coeff₂]; exact blockDiag_mono_anti_smul quatQ1
  · rw [cl14AlgEquiv_apply_eq, cl14Lift₁_gen, cl14Lift₂_gen]
    dsimp [cl14Sigma, cl14Coeff₁, cl14Coeff₂]; exact blockDiag_mono_anti_smul quatQ2
  · rw [cl14AlgEquiv_apply_eq, cl14Lift₁_gen, cl14Lift₂_gen]
    dsimp [cl14Sigma, cl14Coeff₁, cl14Coeff₂]; exact blockDiag_mono_anti_smul quatQ3

/-- Row 2 corner ring isomorphism $P_1 Cl_{1,4} P_1 \simeq \mathbb{H}$. -/
noncomputable def cl14CornerRingEquiv : isIdempotentElem_cl14P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapProdMatE 0 cl14AlgEquiv.toRingEquiv isIdempotentElem_cl14P₁
    cl14AlgEquiv_cl14P₁

@[simp]
theorem cl14CornerRingEquiv_apply (x : isIdempotentElem_cl14P₁.Corner) :
    cl14CornerRingEquiv x = (cl14AlgEquiv x.1).1 0 0 :=
  cornerRingEquivOfMapProdMatE_apply 0 cl14AlgEquiv.toRingEquiv isIdempotentElem_cl14P₁
    cl14AlgEquiv_cl14P₁ x

private lemma cl14_corner_helper {b : RealCl 1 4} {q : ℍ[ℝ]}
    (h1 : cl14Lift₁ (b * cl14P₁) = colMat 0 ![q, 0]) :
    cl14P₁ * b * cl14P₁ = b * cl14P₁ ∧
      cl14AlgEquiv (cl14P₁ * b * cl14P₁) =
        (q • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]), 0) := by
  have hcol : colMat 0 ![q, 0] = q • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
    apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]
  have hmul : (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * (q • matE 0 0) = q • matE 0 0 := by
    apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, matE_apply]
  have h2 : cl14Lift₂ (b * cl14P₁) = 0 := by rw [map_mul, cl14Lift₂_cl14P₁, mul_zero]
  have hbp : cl14P₁ * b * cl14P₁ = b * cl14P₁ := by
    apply cl14AlgEquiv.injective
    rw [mul_assoc, map_mul, cl14AlgEquiv_cl14P₁, cl14AlgEquiv_apply_eq, h1, h2, hcol,
      Prod.mk_mul_mk, hmul, zero_mul]
  exact ⟨hbp, by rw [hbp, cl14AlgEquiv_apply_eq, h1, h2, hcol]⟩

/-- Row 2 two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_{23} P_1, P_1 \mathbf{e}_{24} P_1,
P_1 \mathbf{e}_{25} P_1\}$ mapping to $\{1, -q_1, -q_2, -q_3\} E_{11}$ in block 1. -/
theorem cl14_corner_basis :
    cl14P₁ * 1 * cl14P₁ = cl14P₁ ∧
      cl14P₁ * realBlade 1 4 {1, 2} * cl14P₁ = realBlade 1 4 {1, 2} * cl14P₁ ∧
      cl14P₁ * realBlade 1 4 {1, 3} * cl14P₁ = realBlade 1 4 {1, 3} * cl14P₁ ∧
      cl14P₁ * realBlade 1 4 {1, 4} * cl14P₁ = realBlade 1 4 {1, 4} * cl14P₁ ∧
      cl14AlgEquiv (cl14P₁ * 1 * cl14P₁) =
        ((1 : ℍ[ℝ]) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]), 0) ∧
      cl14AlgEquiv (cl14P₁ * realBlade 1 4 {1, 2} * cl14P₁) =
        ((-quatQ1) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]), 0) ∧
      cl14AlgEquiv (cl14P₁ * realBlade 1 4 {1, 3} * cl14P₁) =
        ((-quatQ2) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]), 0) ∧
      cl14AlgEquiv (cl14P₁ * realBlade 1 4 {1, 4} * cl14P₁) =
        ((-quatQ3) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]), 0) := by
  have h1 : cl14P₁ * 1 * cl14P₁ = cl14P₁ := by rw [mul_one, isIdempotentElem_cl14P₁.eq]
  have c23 := cl14_corner_helper (b := realBlade 1 4 {1, 2}) (q := -quatQ1) <| by
    have h := congrArg Neg.neg (cl14Lift₁_idealBasis 1)
    dsimp [cl14IdealBasis₁] at h
    rw [map_neg, neg_neg, colMat_neg] at h
    rw [h]; exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [quatQ1_def]
  have c24 := cl14_corner_helper (b := realBlade 1 4 {1, 3}) (q := -quatQ2) (cl14Lift₁_idealBasis 2)
  have c25 := cl14_corner_helper (b := realBlade 1 4 {1, 4}) (q := -quatQ3) (cl14Lift₁_idealBasis 3)
  exact ⟨h1, c23.1, c24.1, c25.1, by rw [h1, one_smul, cl14AlgEquiv_cl14P₁],
    c23.2, c24.2, c25.2⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{1,4}$. -/
noncomputable def cl14Spinor (s : Fin 16 → ℝ) : RealCl 1 4 :=
  (-s 0 • 1 - s 1 • realBlade 1 4 {1, 2} + s 2 • realBlade 1 4 {1, 3} +
      s 3 • realBlade 1 4 {1, 4} - s 4 • realGen 1 4 1 + s 5 • realGen 1 4 2 -
      s 6 • realGen 1 4 3 + s 7 • realGen 1 4 4) * cl14P₁ +
    (-s 8 • 1 - s 9 • realBlade 1 4 {1, 2} + s 10 • realBlade 1 4 {1, 3} +
        s 11 • realBlade 1 4 {1, 4} + s 12 • realGen 1 4 1 - s 13 • realGen 1 4 2 +
        s 14 • realGen 1 4 3 - s 15 • realGen 1 4 4) * cl14P₃

theorem cl14Spinor_def (s : Fin 16 → ℝ) :
    cl14Spinor s =
      (-s 0 • 1 - s 1 • realBlade 1 4 {1, 2} + s 2 • realBlade 1 4 {1, 3} +
          s 3 • realBlade 1 4 {1, 4} - s 4 • realGen 1 4 1 + s 5 • realGen 1 4 2 -
          s 6 • realGen 1 4 3 + s 7 • realGen 1 4 4) * cl14P₁ +
        (-s 8 • 1 - s 9 • realBlade 1 4 {1, 2} + s 10 • realBlade 1 4 {1, 3} +
            s 11 • realBlade 1 4 {1, 4} + s 12 • realGen 1 4 1 - s 13 • realGen 1 4 2 +
            s 14 • realGen 1 4 3 - s 15 • realGen 1 4 4) * cl14P₃ := by rfl

private lemma cl14Spinor_eq_sum (s : Fin 16 → ℝ) :
    cl14Spinor s =
      (∑ i : Fin 8, s (Fin.castAdd 8 i) • cl14IdealBasis₁ i) +
        ∑ i : Fin 8, s (Fin.natAdd 8 i) • cl14IdealBasis₂ i := by
  rw [cl14Spinor_def, Fin.sum_univ_eight, Fin.sum_univ_eight]
  simp only [cl14IdealBasis₁_def, cl14IdealBasis₂_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_neg, neg_smul, sub_eq_add_neg, add_mul,
    neg_mul, smul_mul_assoc, one_mul, add_assoc]
  rfl

private lemma cl14_col_sum (ρ : RealCl 1 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (B : Fin 8 → RealCl 1 4)
    (hcol : ∀ i : Fin 8, ρ (B i) =
      colMat 0 (![![-1, 0], ![quatQ1, 0], ![-quatQ2, 0], ![-quatQ3, 0],
        ![0, 1], ![0, -quatQ1], ![0, quatQ2], ![0, -quatQ3]] i))
    (g : Fin 8 → ℝ) :
    ρ (∑ i : Fin 8, g i • B i) =
      colMat 0 ![⟨-g 0, g 1, -g 2, -g 3⟩, ⟨g 4, -g 5, g 6, -g 7⟩] :=
  quat2_col_sum_eq ρ B _ hcol g _ fun r ↦ by
    fin_cases r <;> simp [Fin.sum_univ_eight, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl14Lift_spinor_pair (s : Fin 16 → ℝ) :
    cl14Lift₁ (cl14Spinor s) =
        colMat 0 ![⟨-s 0, s 1, -s 2, -s 3⟩, ⟨s 4, -s 5, s 6, -s 7⟩] ∧
      cl14Lift₂ (cl14Spinor s) =
        colMat 0 ![⟨-s 8, s 9, -s 10, -s 11⟩, ⟨s 12, -s 13, s 14, -s 15⟩] := by
  have hzero₁ : cl14Lift₁ (∑ i : Fin 8, s (Fin.natAdd 8 i) • cl14IdealBasis₂ i) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, cl14Lift₁_idealBasis₂_zero, smul_zero]
  have hzero₂ : cl14Lift₂ (∑ i : Fin 8, s (Fin.castAdd 8 i) • cl14IdealBasis₁ i) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, cl14Lift₂_idealBasis₁_zero, smul_zero]
  refine ⟨?_, ?_⟩
  · rw [cl14Spinor_eq_sum, map_add, hzero₁, add_zero]
    exact cl14_col_sum cl14Lift₁ cl14IdealBasis₁ cl14Lift₁_idealBasis (fun i ↦ s (Fin.castAdd 8 i))
  · rw [cl14Spinor_eq_sum, map_add, hzero₂, zero_add]
    exact cl14_col_sum cl14Lift₂ cl14IdealBasis₂ cl14Lift₂_idealBasis (fun i ↦ s (Fin.natAdd 8 i))

/-- Row 6 block-diagonal $4 \times 4$ quaternionic matrix representation $\hat{\Psi}$ of
`cl14Spinor s`. -/
theorem cl14_blockDiag_spinor (s : Fin 16 → ℝ) :
    blockDiagAlgHom ℝ 2 (cl14AlgEquiv (cl14Spinor s)) =
      (-algebraMap ℝ ℍ[ℝ] (s 0) + s 1 • quatQ1 - s 2 • quatQ2 - s 3 • quatQ3) •
          (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) +
        (algebraMap ℝ ℍ[ℝ] (s 4) - s 5 • quatQ1 + s 6 • quatQ2 - s 7 • quatQ3) • matE 1 0 +
        (-algebraMap ℝ ℍ[ℝ] (s 8) + s 9 • quatQ1 - s 10 • quatQ2 - s 11 • quatQ3) • matE 2 2 +
        (algebraMap ℝ ℍ[ℝ] (s 12) - s 13 • quatQ1 + s 14 • quatQ2 - s 15 • quatQ3) •
          matE 3 2 := by
  rw [cl14AlgEquiv_apply_eq, (cl14Lift_spinor_pair s).1, (cl14Lift_spinor_pair s).2,
    blockDiagAlgHom_colMat_two]
  have hq : ∀ a b c d : ℝ,
      (⟨a, b, c, d⟩ : ℍ[ℝ]) =
        algebraMap ℝ ℍ[ℝ] a + b • quatQ1 + c • quatQ2 + d • quatQ3 := fun a b c d ↦ by
    apply QuaternionAlgebra.ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hq, neg_smul, sub_eq_add_neg,
    Algebra.algebraMap_eq_smul_one]

private lemma cl14_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 4) cl14P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl14P₁_def, cl14P_def, ← realBlade_singleton]
  exact scalarTrace_involutionCube_two_tt (by decide) (by decide) (by decide)

private lemma cl14_scalarTrace_P₃ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 4) cl14P₃ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [← involute_cl14P₁, CliffordAlgebra.scalarTrace_involute]
  exact cl14_scalarTrace_P₁

private lemma cl14_ideal_inj_helper (g : Fin 8 → ℝ)
    (h0 : (⟨-g 0, g 1, -g 2, -g 3⟩ : ℍ[ℝ]) = 0)
    (h1 : (⟨g 4, -g 5, g 6, -g 7⟩ : ℍ[ℝ]) = 0) :
    ∀ i : Fin 8, g i = 0 := fun i ↦ by
  fin_cases i <;> first
    | simpa using congrArg QuaternionAlgebra.re h0 | simpa using congrArg QuaternionAlgebra.imI h0
    | simpa using congrArg QuaternionAlgebra.imJ h0 | simpa using congrArg QuaternionAlgebra.imK h0
    | simpa using congrArg QuaternionAlgebra.re h1 | simpa using congrArg QuaternionAlgebra.imI h1
    | simpa using congrArg QuaternionAlgebra.imJ h1 | simpa using congrArg QuaternionAlgebra.imK h1

private lemma cl14_ideal_span_aux (ρ : RealCl 1 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {B : Fin 8 → RealCl 1 4} {P b : RealCl 1 4} (hP : IsIdempotentElem P)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 4) P = (2 : ℝ)⁻¹ ^ 2)
    (hcol : ∀ i : Fin 8, ρ (B i) =
      colMat 0 (![![-1, 0], ![quatQ1, 0], ![-quatQ2, 0], ![-quatQ3, 0],
        ![0, 1], ![0, -quatQ1], ![0, quatQ2], ![0, -quatQ3]] i))
    (hmem : ∀ i : Fin 8, B i ∈ (Ideal.span {P} : Ideal (RealCl 1 4)))
    (hb : b ∈ (Ideal.span {P} : Ideal (RealCl 1 4))) :
    LinearIndependent ℝ B ∧
      Submodule.span ℝ (Set.range B) =
        (Ideal.span {P} : Ideal (RealCl 1 4)).restrictScalars ℝ ∧
      (Ideal.span {realBlade 1 4 {1, 4} * P, b} : Ideal (RealCl 1 4)) = Ideal.span {P} := by
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_quat2_block ρ rfl hP htr hmem
    (cl14_col_sum ρ B hcol) cl14_ideal_inj_helper
  refine ⟨hli, hsp, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]; rintro _ (rfl | rfl)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact hb
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hsq : realBlade 1 4 {1, 4} * realBlade 1 4 {1, 4} = -1 := by
      rw [realBlade_mul_eq_signInt, symmDiff_self, Finset.bot_eq_empty, realBlade_empty]
      have hs : bladeSignInt 1 4 {1, 4} {1, 4} = -1 := by decide
      rw [hs, Int.cast_neg, Int.cast_one, neg_one_smul]
    have hP_eq : (-realBlade 1 4 {1, 4}) * (realBlade 1 4 {1, 4} * P) = P := by
      rw [neg_mul, ← mul_assoc, hsq, neg_one_mul, neg_neg]
    have hmem0 : realBlade 1 4 {1, 4} * P ∈
        (Ideal.span {realBlade 1 4 {1, 4} * P, b} : Ideal (RealCl 1 4)) :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hres := Ideal.mul_mem_left
      (Ideal.span {realBlade 1 4 {1, 4} * P, b} : Ideal (RealCl 1 4))
      (-realBlade 1 4 {1, 4}) hmem0
    rwa [hP_eq] at hres

/-- Row 3: `cl14IdealBasis₁` is an $\mathbb{R}$-basis of $Cl_{1,4} P_1$, which equals the left
ideal generated by $\{\mathbf{e}_{25} P_1, \mathbf{e}_5 P_1\}$. -/
theorem cl14_ideal_span₁ :
    LinearIndependent ℝ cl14IdealBasis₁ ∧
      Submodule.span ℝ (Set.range cl14IdealBasis₁) =
        (Ideal.span {cl14P₁} : Ideal (RealCl 1 4)).restrictScalars ℝ ∧
      (Ideal.span {realBlade 1 4 {1, 4} * cl14P₁, realGen 1 4 4 * cl14P₁} :
        Ideal (RealCl 1 4)) = Ideal.span {cl14P₁} :=
  cl14_ideal_span_aux cl14Lift₁ isIdempotentElem_cl14P₁ cl14_scalarTrace_P₁ cl14Lift₁_idealBasis
    (fun i ↦ by
      fin_cases i <;> dsimp [cl14IdealBasis₁]
      · exact Submodule.neg_mem _ (Ideal.subset_span rfl)
      all_goals first
        | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

/-- Row 3: `cl14IdealBasis₂` is an $\mathbb{R}$-basis of $Cl_{1,4} P_3$, which equals the left
ideal generated by $\{\widehat{\mathbf{e}_{25} P_1}, \widehat{\mathbf{e}_5 P_1}\}$. -/
theorem cl14_ideal_span₂ :
    LinearIndependent ℝ cl14IdealBasis₂ ∧
      Submodule.span ℝ (Set.range cl14IdealBasis₂) =
        (Ideal.span {cl14P₃} : Ideal (RealCl 1 4)).restrictScalars ℝ ∧
      (Ideal.span {CliffordAlgebra.involute (realBlade 1 4 {1, 4} * cl14P₁),
        CliffordAlgebra.involute (realGen 1 4 4 * cl14P₁)} :
        Ideal (RealCl 1 4)) = Ideal.span {cl14P₃} := by
  have hi25 : CliffordAlgebra.involute (realBlade 1 4 {1, 4} * cl14P₁) =
      realBlade 1 4 {1, 4} * cl14P₃ := by
    rw [map_mul, involute_cl14P₁, involute_realBlade,
      show ({1, 4} : Finset (Fin 5)).card = 2 by decide]
    norm_num
  have hi5 : CliffordAlgebra.involute (realGen 1 4 4 * cl14P₁) = -(realGen 1 4 4 * cl14P₃) := by
    rw [map_mul, involute_cl14P₁, realGen_def, CliffordAlgebra.involute_ι, neg_mul]
  rw [hi25, hi5]
  exact cl14_ideal_span_aux cl14Lift₂ isIdempotentElem_cl14P₃ cl14_scalarTrace_P₃
    cl14Lift₂_idealBasis
    (fun i ↦ by
      fin_cases i <;> dsimp [cl14IdealBasis₂]
      · exact Submodule.neg_mem _ (Ideal.subset_span rfl)
      all_goals first
        | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    (Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))

/-- Row 7 squared spinor norm in $Cl_{1,4}$:
$\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^{16} s_i^2$. -/
theorem cl14Spinor_normSq (s : Fin 16 → ℝ) :
    realSpinorNormSq 1 4 (cl14Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 4)
          (realGen 1 4 0 * CliffordAlgebra.reverse (cl14Spinor s) * realGen 1 4 0 *
            cl14Spinor s) ∧
      realSpinorNormSq 1 4 (cl14Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_reverse (p := 1) (q := 4) ⟨0, rfl⟩ (cl14Spinor s)
    rw [posIndexFinset_one, realBlade_singleton, show 1 * (1 - 1) / 2 = 0 by norm_num,
      pow_zero, one_smul] at hdag
    rw [realSpinorNormSq_def, hdag]
  · have hinj : Function.Injective (AlgHom.prod cl14Lift₁ cl14Lift₂) := fun x y h ↦
      cl14AlgEquiv.injective (by simpa [cl14AlgEquiv_apply_eq] using h)
    have hv : ∀ (t : Fin 8 → ℝ), ∑ r : Fin 2,
        star ((![⟨-t 0, t 1, -t 2, -t 3⟩, ⟨t 4, -t 5, t 6, -t 7⟩] : Fin 2 → ℍ[ℝ]) r) *
          (![⟨-t 0, t 1, -t 2, -t 3⟩, ⟨t 4, -t 5, t 6, -t 7⟩] : Fin 2 → ℍ[ℝ]) r =
        algebraMap ℝ ℍ[ℝ] (∑ i : Fin 8, t i ^ 2) := fun t ↦ by
      rw [Fin.sum_univ_two, star_mul_self_quat, star_mul_self_quat, ← map_add, Fin.sum_univ_eight]
      dsimp; congr 1; ring
    have hn := realSpinorNormSq_semisimple_of_colMat cl14Lift₁ cl14Lift₂ hinj
      (monoGenLiftReal_adj (p := 1) (q := 4) cl14Sigma cl14Coeff₁ cl14_hinv cl14_hsq₁
        cl14_hcomm cl14_hanti₁ cl14_hadj₁)
      (monoGenLiftReal_adj (p := 1) (q := 4) cl14Sigma cl14Coeff₂ cl14_hinv cl14_hsq₂
        cl14_hcomm cl14_hanti₂ cl14_hadj₂)
      ⟨cl14Lift₁_cl14P₁, cl14Lift₂_cl14P₁⟩ ⟨cl14Lift₁_cl14P₃, cl14Lift₂_cl14P₃⟩
      cl14_scalarTrace_P₁ cl14_scalarTrace_P₃ (cl14Lift_spinor_pair s)
      (hv (fun i ↦ s (Fin.castAdd 8 i))) (hv (fun i ↦ s (Fin.natAdd 8 i)))
    rw [hn, ← Fin.sum_univ_add (fun i : Fin (8 + 8) ↦ s i ^ 2),
      show ((2 : ℝ)⁻¹ ^ 2 : ℝ) = 4⁻¹ by norm_num]

/-- Erratum (`spinorTables.tex`, $Cl_{1,4}$ Row 7): the printed factor $1/8$ disagrees with the
true spinor norm squared $\frac{1}{4}\sum_{i=1}^{16} s_i^2$ at `s := Pi.single 0 1` ($1/4 \ne 1/8$).
-/
theorem cl14_row7_erratum_counterexample :
    let s : Fin 16 → ℝ := Pi.single 0 1
    realSpinorNormSq 1 4 (cl14Spinor s) ≠ (8⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  intro s h
  rw [(cl14Spinor_normSq s).2] at h
  have hs : ∑ i : Fin 16, s i ^ 2 = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [s]
    · intro i _ hi; simp [s, hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [hs] at h; norm_num at h

end Papers.arxiv_2412_14677
