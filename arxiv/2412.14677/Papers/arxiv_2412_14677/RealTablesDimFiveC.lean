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
# Real Spinor Data Table for Vector Space Dimension $n = 5$, Part C ($Cl_{0,5}$)

This module formalizes every row (Items 1–7) of the $Cl_{0,5}[\mathbb{C}(4)]$ real spinor data
table in dimension $n = 5$ of Table VII (`spinorTables.tex`, lines 911–963) in
A. Acus and A. Dargys, `arXiv:2412.14677v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14677.cl05P`, `cl05P₁`, `cl05GenMat`, `cl05AlgEquiv`,
  `cl05AlgEquiv_gen`, `cl05CornerRingEquiv`, `cl05_corner_basis`, `cl05IdealBasis`,
  `cl05_ideal_span`, `cl05Spinor`, `cl05AlgEquiv_spinor`, and `cl05Spinor_normSq`.

## Source correspondence

* `spinorTables.tex` lines 911–963 (`Table VII`): $Cl_{0,5}[\mathbb{C}(4)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff

private def cl05BladeSignInt (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma cl05_realBlade_mul_eq_signInt (p q : ℕ) (s t : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q t =
      (cl05BladeSignInt p q s t : ℝ) • realBlade p q (s ∆ t) := by
  rw [realBlade_mul_realBlade]; congr 1; rw [cl05BladeSignInt, bladeMulSign_def]; push_cast
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, TauCeti.realCliffordWeight_of_lt hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma cl05_realBlade_sq_one_of_sign {p q : ℕ} {s : Finset (Fin (p + q))}
    (h : cl05BladeSignInt p q s s = 1) : realBlade p q s * realBlade p q s = 1 := by
  rw [cl05_realBlade_mul_eq_signInt, symmDiff_self, Finset.bot_eq_empty, h, Int.cast_one,
    one_smul, realBlade_empty]

private lemma cl05_commute_realBlade_of_sign {p q : ℕ} {s t : Finset (Fin (p + q))}
    (h : cl05BladeSignInt p q s t = cl05BladeSignInt p q t s) :
    Commute (realBlade p q s) (realBlade p q t) := by
  rw [Commute, SemiconjBy, cl05_realBlade_mul_eq_signInt, cl05_realBlade_mul_eq_signInt,
    symmDiff_comm t s, h]

private lemma cl05_involutionCube_two_eq {p q : ℕ} (u₀ u₁ : RealCl p q) (b₀ b₁ : Bool) :
    involutionCube ![u₀, u₁] ![b₀, b₁] =
      involutionFactor u₀ b₀ * involutionFactor u₁ b₁ := by
  rw [involutionCube_def]
  change involutionFactor u₀ b₀ * (involutionFactor u₁ b₁ * 1) = _
  rw [mul_one]

private lemma cl05_completeOrthogonalIdempotents_two {p q : ℕ} {u₀ u₁ : RealCl p q}
    (h0 : u₀ * u₀ = 1) (h1 : u₁ * u₁ = 1) (hcomm : Commute u₀ u₁) :
    CompleteOrthogonalIdempotents (involutionCube ![u₀, u₁]) := by
  refine completeOrthogonalIdempotents_involutionCube
    (fun i ↦ by fin_cases i <;> assumption) (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;>
    [exact absurd rfl hij; exact hcomm; exact hcomm.symm; exact absurd rfl hij]

private lemma cl05_scalarTrace_involutionCube_two_tt {p q : ℕ} {s₀ s₁ : Finset (Fin (p + q))}
    (h₀ : s₀ ≠ ∅) (h₁ : s₁ ≠ ∅) (h₀₁ : s₀ ∆ s₁ ≠ ∅) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
      (involutionCube ![realBlade p q s₀, realBlade p q s₁] ![true, true]) =
      (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl05_involutionCube_two_eq]
  exact scalarTrace_involutionFactor_mul2_real h₀ h₁ h₀₁

private lemma cl05_monoMat_diag_half_mul {d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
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

private lemma cl05_monoLift_gen_P₁ {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    {σ : Fin (p + q) → Fin d → Fin d} {c : Fin (p + q) → Fin d → D}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) (k : Fin (p + q)) :
    ρ (realGen p q k * P₁) =
      colMat 0 fun r ↦ c k r * (Pi.single (0 : Fin d) (1 : D) : Fin d → D) (σ k r) := by
  rw [map_mul, hgen, hP₁, matE_eq_colMat, monoMat_mul_colMat]

private lemma cl05_monoLift_pair_P₁ {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    {σ : Fin (p + q) → Fin d → Fin d} {c : Fin (p + q) → Fin d → D}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b : Fin (p + q)} (hab : a < b) :
    ρ (realBlade p q {a, b} * P₁) =
      colMat 0 fun r ↦
        c a r * (c b (σ a r) * (Pi.single (0 : Fin d) (1 : D) : Fin d → D) (σ b (σ a r))) := by
  rw [realBlade_pair hab, map_mul, map_mul, hgen, hgen, hP₁, matE_eq_colMat, mul_assoc,
    monoMat_mul_colMat, monoMat_mul_colMat]

private lemma cl05_complex4_col_close (f g : Fin 4 → ℂ)
    (h : ∀ r : Fin 4, (f r).re = (g r).re ∧ (f r).im = (g r).im) :
    colMat 0 f = colMat 0 g :=
  congrArg (colMat 0) (funext fun r ↦ Complex.ext (h r).1 (h r).2)

private lemma cl05_complex4_spinor_eq_of_basis {p q : ℕ}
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
    exact cl05_complex4_col_close _ _ hv
  exact ⟨hcm.trans hm, hcm⟩

private lemma cl05_linearIndependent_and_span_complex4 {p q : ℕ}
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

private lemma cl05_complex4_spinor_normSq_aux {p q : ℕ}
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

private lemma cl05_ideal_span_of_four_complex {p q : ℕ} {P₁ a b c : RealCl p q} :
    (Ideal.span {P₁, a * P₁, b * P₁, c * P₁} : Ideal (RealCl p q)) = Ideal.span {P₁} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact Ideal.subset_span rfl
    all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le]; rintro _ rfl
    exact Ideal.subset_span (Set.mem_insert _ _)

private lemma cl05_colMat_single_mul_i_matE {d : ℕ} [NeZero d] (k : Fin d) :
    (colMat 0 (Pi.single k (1 : ℂ)) : Matrix (Fin d) (Fin d) ℂ) * (Complex.I • matE 0 0) =
      colMat 0 (Pi.single k Complex.I) := by
  rw [← matE_eq_colMat, mul_smul_comm, matE_def, matE_def, Matrix.single_mul_single_same,
    mul_one, ← matE_def, matE_eq_colMat, smul_colMat]
  ext r c; simp [colMat_apply, Pi.single_apply]

private lemma cl05_colMat_neg_single_neg_I {d : ℕ} [NeZero d] (k : Fin d)
    (M : Matrix (Fin d) (Fin d) ℂ) (h : M = colMat 0 (Pi.single k (-Complex.I))) :
    -M = colMat 0 (Pi.single k Complex.I) := by
  rw [h, colMat_neg]; congr 1; funext r; by_cases hr : r = k <;> simp [hr]

private lemma cl05_complex4_colSpan_of_idealBasis {p q : ℕ}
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

private lemma cl05_complex4_ideal_mul_i {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) {c a b : RealCl p q}
    (hc : ρ c = Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ)) (k : Fin 4)
    (ha : ρ a = colMat 0 (Pi.single k (1 : ℂ)))
    (hb : ρ b = colMat 0 (Pi.single k Complex.I)) :
    a * c = b := by
  apply ρ.injective
  rw [map_mul, ha, hc, hb, cl05_colMat_single_mul_i_matE]

private lemma cl05_complex4_ideal_mul_neg_i {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) {c a b : RealCl p q}
    (hc : ρ c = Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ)) (k : Fin 4)
    (ha : ρ a = colMat 0 (Pi.single k (1 : ℂ)))
    (hb : ρ b = colMat 0 (Pi.single k (-Complex.I))) :
    a * c = -b := by
  refine cl05_complex4_ideal_mul_i ρ hc k ha ?_
  rw [map_neg]
  exact cl05_colMat_neg_single_neg_I k (ρ b) hb

/-! ### $Cl_{0,5}[\mathbb{C}(4)]$ (Table VII Part B) -/

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{0,5}$ generated by
$(\mathbf{e}_{123}, \mathbf{e}_{145})$. -/
noncomputable def cl05P (ε : Fin 2 → Bool) : RealCl 0 5 :=
  involutionCube ![realBlade 0 5 {0, 1, 2}, realBlade 0 5 {0, 3, 4}] ε

theorem cl05P_def (ε : Fin 2 → Bool) :
    cl05P ε = involutionCube ![realBlade 0 5 {0, 1, 2}, realBlade 0 5 {0, 3, 4}] ε := by rfl

/-- `cl05P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl05P : CompleteOrthogonalIdempotents cl05P :=
  cl05_completeOrthogonalIdempotents_two
    (cl05_realBlade_sq_one_of_sign (p := 0) (q := 5) (s := {0, 1, 2}) (by decide))
    (cl05_realBlade_sq_one_of_sign (p := 0) (q := 5) (s := {0, 3, 4}) (by decide))
    (cl05_commute_realBlade_of_sign (p := 0) (q := 5) (s := {0, 1, 2}) (t := {0, 3, 4})
      (by decide))

/-- Primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_{123})(1 + \mathbf{e}_{145})$ of
$Cl_{0,5}$. -/
noncomputable def cl05P₁ : RealCl 0 5 := cl05P ![true, true]

theorem cl05P₁_def : cl05P₁ = cl05P ![true, true] := by rfl

theorem isIdempotentElem_cl05P₁ : IsIdempotentElem cl05P₁ :=
  completeOrthogonalIdempotents_cl05P.idem _

private def cl05Sigma : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 3, 0, 1]]

private noncomputable def cl05Coeff : Fin 5 → Fin 4 → ℂ :=
  ![![Complex.I, -Complex.I, -Complex.I, Complex.I], ![-1, 1, -1, 1],
    ![Complex.I, Complex.I, Complex.I, Complex.I], ![-1, 1, 1, -1],
    ![Complex.I, -Complex.I, Complex.I, -Complex.I]]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_5$ of $Cl_{0,5}$. -/
noncomputable def cl05GenMat : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i ↦ monoMat (cl05Sigma i) (cl05Coeff i)

theorem cl05GenMat_def :
    cl05GenMat = ![monoMat ![0, 1, 2, 3] ![Complex.I, -Complex.I, -Complex.I, Complex.I],
      monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1],
      monoMat ![1, 0, 3, 2] ![Complex.I, Complex.I, Complex.I, Complex.I],
      monoMat ![2, 3, 0, 1] ![-1, 1, 1, -1],
      monoMat ![2, 3, 0, 1] ![Complex.I, -Complex.I, Complex.I, -Complex.I]] := by
  funext i; fin_cases i <;> rfl

private lemma cl05_hinv : ∀ i r, cl05Sigma i (cl05Sigma i r) = r := fun i r ↦ by
  fin_cases i <;> fin_cases r <;> rfl

private lemma cl05_hsq : ∀ i r, cl05Coeff i r * cl05Coeff i (cl05Sigma i r) =
    algebraMap ℝ ℂ (TauCeti.realCliffordWeight 0 5 i) := fun i r ↦ by
  fin_cases i <;> fin_cases r <;> simp [cl05Sigma, cl05Coeff, TauCeti.realCliffordWeight_of_le]

private lemma cl05_hcomm : ∀ i j, i ≠ j → ∀ r,
    cl05Sigma j (cl05Sigma i r) = cl05Sigma i (cl05Sigma j r) := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> first | exact absurd rfl hij | rfl

private lemma cl05_hanti : ∀ i j, i ≠ j → ∀ r,
    cl05Coeff i r * cl05Coeff j (cl05Sigma i r) +
      cl05Coeff j r * cl05Coeff i (cl05Sigma j r) = 0 := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;> fin_cases r <;>
    first | exact absurd rfl hij | simp [cl05Sigma, cl05Coeff]

private lemma cl05_hadj : ∀ i r,
    star (cl05Coeff i (cl05Sigma i r)) = TauCeti.realCliffordWeight 0 5 i • cl05Coeff i r :=
  fun i r ↦ by
    fin_cases i <;> fin_cases r <;> simp [cl05Sigma, cl05Coeff, TauCeti.realCliffordWeight_of_le]

private noncomputable def cl05Lift : RealCl 0 5 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftReal cl05Sigma cl05Coeff cl05_hinv cl05_hsq cl05_hcomm cl05_hanti

private lemma cl05Lift_gen (i : Fin 5) : cl05Lift (realGen 0 5 i) = cl05GenMat i :=
  monoGenLiftReal_gen (p := 0) (q := 5)
    cl05Sigma cl05Coeff cl05_hinv cl05_hsq cl05_hcomm cl05_hanti i

private lemma cl05Lift_cl05P₁ : cl05Lift cl05P₁ = matE 0 0 := by
  rw [cl05P₁_def, cl05P_def, cl05_involutionCube_two_eq, involutionFactor_true,
    involutionFactor_true,
    realBlade_triple (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 2),
    realBlade_triple (by decide : (0 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_mul, map_mul, map_mul, map_mul,
    cl05Lift_gen 0, cl05Lift_gen 1, cl05Lift_gen 2, cl05Lift_gen 3, cl05Lift_gen 4]
  simp only [cl05GenMat, monoMat_mul_monoMat]
  exact cl05_monoMat_diag_half_mul (fun r ↦ by fin_cases r <;> rfl)
    (fun r ↦ by fin_cases r <;> rfl)
    (fun r s hrs ↦ by
      simp only [matE_apply]; rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd rfl hrs)
    fun r ↦ by fin_cases r <;> apply Complex.ext <;>
      simp [cl05Sigma, cl05Coeff, matE_apply]; norm_num

/-- Row 3/Row 5 real 8-element basis of the minimal left ideal $Cl_{0,5} P_1$. -/
noncomputable def cl05IdealBasis : Fin 8 → RealCl 0 5 :=
  ![cl05P₁, realGen 0 5 0 * cl05P₁, realGen 0 5 1 * cl05P₁, -(realGen 0 5 2 * cl05P₁),
    realGen 0 5 3 * cl05P₁, -(realGen 0 5 4 * cl05P₁), realBlade 0 5 {1, 3} * cl05P₁,
    realBlade 0 5 {1, 4} * cl05P₁]

theorem cl05IdealBasis_def :
    cl05IdealBasis =
      ![cl05P₁, realGen 0 5 0 * cl05P₁, realGen 0 5 1 * cl05P₁, -(realGen 0 5 2 * cl05P₁),
        realGen 0 5 3 * cl05P₁, -(realGen 0 5 4 * cl05P₁), realBlade 0 5 {1, 3} * cl05P₁,
        realBlade 0 5 {1, 4} * cl05P₁] := by rfl

private lemma cl05Lift_idealBasis (i : Fin 8) :
    cl05Lift (cl05IdealBasis i) =
      colMat 0 (![Pi.single 0 1, Pi.single 0 Complex.I, Pi.single 1 1, Pi.single 1 (-Complex.I),
        Pi.single 2 1, Pi.single 2 (-Complex.I), Pi.single 3 1, Pi.single 3 Complex.I] i) := by
  fin_cases i <;> dsimp [cl05IdealBasis]
  · exact cl05Lift_cl05P₁.trans (matE_eq_colMat 0 0)
  · rw [cl05_monoLift_gen_P₁ cl05Lift cl05Lift_gen cl05Lift_cl05P₁ 0]
    exact cl05_complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl05Sigma, cl05Coeff]
  · rw [cl05_monoLift_gen_P₁ cl05Lift cl05Lift_gen cl05Lift_cl05P₁ 1]
    exact cl05_complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl05Sigma, cl05Coeff]
  · rw [map_neg, cl05_monoLift_gen_P₁ cl05Lift cl05Lift_gen cl05Lift_cl05P₁ 2, colMat_neg]
    exact cl05_complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl05Sigma, cl05Coeff]
  · rw [cl05_monoLift_gen_P₁ cl05Lift cl05Lift_gen cl05Lift_cl05P₁ 3]
    exact cl05_complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl05Sigma, cl05Coeff]
  · rw [map_neg, cl05_monoLift_gen_P₁ cl05Lift cl05Lift_gen cl05Lift_cl05P₁ 4, colMat_neg]
    exact cl05_complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl05Sigma, cl05Coeff]
  · rw [cl05_monoLift_pair_P₁ cl05Lift cl05Lift_gen cl05Lift_cl05P₁ (by decide : (1 : Fin 5) < 3)]
    exact cl05_complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl05Sigma, cl05Coeff]
  · rw [cl05_monoLift_pair_P₁ cl05Lift cl05Lift_gen cl05Lift_cl05P₁ (by decide : (1 : Fin 5) < 4)]
    exact cl05_complex4_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl05Sigma, cl05Coeff]

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{0,5} \simeq_{\mathbb{R}} M_4(\mathbb{C})$. -/
noncomputable def cl05AlgEquiv : RealCl 0 5 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenEquivReal (p := 0) (q := 5) (d := 4) (D := ℂ) 0 cl05Sigma cl05Coeff cl05_hinv
    cl05_hsq cl05_hcomm cl05_hanti cl05_hadj
    (by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]; norm_num)
    (cl05_complex4_colSpan_of_idealBasis cl05Lift
      ![cl05IdealBasis 0, cl05IdealBasis 2, cl05IdealBasis 4, cl05IdealBasis 6]
      ![cl05IdealBasis 1, -cl05IdealBasis 3, -cl05IdealBasis 5, cl05IdealBasis 7]
      (cl05Lift_idealBasis 0) (cl05Lift_idealBasis 2) (cl05Lift_idealBasis 4)
      (cl05Lift_idealBasis 6) (cl05Lift_idealBasis 1)
      (by dsimp; rw [map_neg]; exact cl05_colMat_neg_single_neg_I 1 _ (cl05Lift_idealBasis 3))
      (by dsimp; rw [map_neg]; exact cl05_colMat_neg_single_neg_I 2 _ (cl05Lift_idealBasis 5))
      (cl05Lift_idealBasis 7))

private lemma cl05AlgEquiv_apply_eq (x : RealCl 0 5) : cl05AlgEquiv x = cl05Lift x :=
  monoGenEquivReal_apply (p := 0) (q := 5) (d := 4) (D := ℂ) 0 cl05Sigma cl05Coeff cl05_hinv
    cl05_hsq cl05_hcomm cl05_hanti cl05_hadj _ _ x

@[simp]
theorem cl05AlgEquiv_cl05P₁ : cl05AlgEquiv cl05P₁ = matE 0 0 := by
  rw [cl05AlgEquiv_apply_eq, cl05Lift_cl05P₁]

/-- Row 4 complex $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_5$ of $Cl_{0,5}$. -/
theorem cl05AlgEquiv_gen :
    (∀ i : Fin 5, cl05AlgEquiv (realGen 0 5 i) = cl05GenMat i) ∧
      cl05AlgEquiv (realGen 0 5 0) =
        Complex.I • ((matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 1 - matE 2 2 + matE 3 3) ∧
      cl05AlgEquiv (realGen 0 5 1) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 - matE 2 3 + matE 3 2 ∧
      cl05AlgEquiv (realGen 0 5 2) =
        Complex.I • ((matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 + matE 2 3 + matE 3 2) ∧
      cl05AlgEquiv (realGen 0 5 3) =
        -(matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 + matE 2 0 - matE 3 1 ∧
      cl05AlgEquiv (realGen 0 5 4) =
        Complex.I • ((matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 3 + matE 2 0 - matE 3 1) :=
  ⟨fun i ↦ by rw [cl05AlgEquiv_apply_eq, cl05Lift_gen],
    by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [cl05AlgEquiv_apply_eq, cl05Lift_gen]; ext r c; fin_cases r <;> fin_cases c <;>
          simp [cl05GenMat, cl05Sigma, cl05Coeff, matE_apply])⟩

/-- `cl05P₁` is a primitive idempotent in $Cl_{0,5}$. -/
theorem isPrimitiveIdempotent_cl05P₁ : TauCeti.IsPrimitiveIdempotent cl05P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl05AlgEquiv cl05AlgEquiv_cl05P₁

/-- Row 2 ring isomorphism $P_1 Cl_{0,5} P_1 \simeq \mathbb{C}$. -/
noncomputable def cl05CornerRingEquiv : isIdempotentElem_cl05P₁.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 cl05AlgEquiv.toRingEquiv isIdempotentElem_cl05P₁
    cl05AlgEquiv_cl05P₁

@[simp]
theorem cl05CornerRingEquiv_apply (x : isIdempotentElem_cl05P₁.Corner) :
    cl05CornerRingEquiv x = cl05AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl05AlgEquiv.toRingEquiv isIdempotentElem_cl05P₁
    cl05AlgEquiv_cl05P₁ x

/-- Row 2 two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_1 P_1\}$ mapping to
$\{E_{11}, \mathrm{i} E_{11}\}$. -/
theorem cl05_corner_basis :
    cl05P₁ * 1 * cl05P₁ = cl05P₁ ∧
      cl05P₁ * realGen 0 5 0 * cl05P₁ = realGen 0 5 0 * cl05P₁ ∧
      cl05AlgEquiv (cl05P₁ * 1 * cl05P₁) = (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      cl05AlgEquiv (cl05P₁ * realGen 0 5 0 * cl05P₁) =
        Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : cl05P₁ * 1 * cl05P₁ = cl05P₁ := by rw [mul_one, isIdempotentElem_cl05P₁.eq]
  have he1 : cl05AlgEquiv (realGen 0 5 0 * cl05P₁) =
      Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
    change cl05AlgEquiv (cl05IdealBasis 1) = _
    rw [cl05AlgEquiv_apply_eq, cl05Lift_idealBasis 1]
    ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]
  have h2 : cl05P₁ * realGen 0 5 0 * cl05P₁ = realGen 0 5 0 * cl05P₁ := by
    apply cl05AlgEquiv.injective
    rw [mul_assoc, map_mul, cl05AlgEquiv_cl05P₁, he1, mul_smul_comm,
      (isIdempotentElem_matE (0 : Fin 4)).eq]
  exact ⟨h1, h2, by rw [h1, cl05AlgEquiv_cl05P₁], by rw [h2, he1]⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{0,5} P_1$. -/
noncomputable def cl05Spinor (s : Fin 8 → ℝ) : RealCl 0 5 :=
  (s 0 • 1 + s 1 • realGen 0 5 0 + s 2 • realGen 0 5 1 - s 3 • realGen 0 5 2 +
      s 4 • realGen 0 5 3 - s 5 • realGen 0 5 4 + s 6 • realBlade 0 5 {1, 3} +
      s 7 • realBlade 0 5 {1, 4}) * cl05P₁

theorem cl05Spinor_def (s : Fin 8 → ℝ) :
    cl05Spinor s =
      (s 0 • 1 + s 1 • realGen 0 5 0 + s 2 • realGen 0 5 1 - s 3 • realGen 0 5 2 +
          s 4 • realGen 0 5 3 - s 5 • realGen 0 5 4 + s 6 • realBlade 0 5 {1, 3} +
          s 7 • realBlade 0 5 {1, 4}) * cl05P₁ := by rfl

private lemma cl05Spinor_eq_sum (s : Fin 8 → ℝ) :
    cl05Spinor s = ∑ i : Fin 8, s i • cl05IdealBasis i := by
  rw [cl05Spinor_def, Fin.sum_univ_eight]
  simp only [cl05IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_neg, add_assoc]

/-- Row 6 complex $4 \times 4$ matrix representation $\hat{\Psi}$ of `cl05Spinor s`. -/
theorem cl05AlgEquiv_spinor (s : Fin 8 → ℝ) :
    cl05AlgEquiv (cl05Spinor s) =
        ((s 0 : ℂ) + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) +
          ((s 2 : ℂ) - Complex.I * s 3) • matE 1 0 +
          ((s 4 : ℂ) - Complex.I * s 5) • matE 2 0 +
          ((s 6 : ℂ) + Complex.I * s 7) • matE 3 0 ∧
      cl05AlgEquiv (cl05Spinor s) =
        colMat 0 ![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) - Complex.I * s 3,
          (s 4 : ℂ) - Complex.I * s 5, (s 6 : ℂ) + Complex.I * s 7] :=
  cl05_complex4_spinor_eq_of_basis cl05AlgEquiv cl05IdealBasis _
    (fun i ↦ by rw [cl05AlgEquiv_apply_eq, cl05Lift_idealBasis]) s (cl05Spinor s)
    (cl05Spinor_eq_sum s) _
    (fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_eight]) _
    (by ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply])

private lemma cl05_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 5) cl05P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl05P₁_def, cl05P_def]
  exact cl05_scalarTrace_involutionCube_two_tt (by decide) (by decide) (by decide)

/-- Row 3: `cl05IdealBasis` is an $\mathbb{R}$-basis of $Cl_{0,5} P_1$, generated over the
corner $\mathbb{C}$ by $\{P_1, \mathbf{e}_2 P_1, \mathbf{e}_4 P_1, \mathbf{e}_{24} P_1\}$. -/
theorem cl05_ideal_span :
    LinearIndependent ℝ cl05IdealBasis ∧
      Submodule.span ℝ (Set.range cl05IdealBasis) =
        (Ideal.span {cl05P₁} : Ideal (RealCl 0 5)).restrictScalars ℝ ∧
      (Ideal.span {cl05P₁, realGen 0 5 1 * cl05P₁, realGen 0 5 3 * cl05P₁,
        realBlade 0 5 {1, 3} * cl05P₁} : Ideal (RealCl 0 5)) = Ideal.span {cl05P₁} ∧
      (realGen 0 5 1 * cl05P₁) * (cl05P₁ * realGen 0 5 0 * cl05P₁) =
        realGen 0 5 2 * cl05P₁ ∧
      (realGen 0 5 3 * cl05P₁) * (cl05P₁ * realGen 0 5 0 * cl05P₁) =
        realGen 0 5 4 * cl05P₁ ∧
      (realBlade 0 5 {1, 3} * cl05P₁) * (cl05P₁ * realGen 0 5 0 * cl05P₁) =
        realBlade 0 5 {1, 4} * cl05P₁ := by
  have hmem : ∀ i : Fin 8, cl05IdealBasis i ∈ (Ideal.span {cl05P₁} : Ideal (RealCl 0 5)) :=
    fun i ↦ by
      fin_cases i <;> dsimp [cl05IdealBasis]
      · exact Ideal.subset_span rfl
      all_goals first
        | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨hli, hsp⟩ := cl05_linearIndependent_and_span_complex4 cl05AlgEquiv
    isIdempotentElem_cl05P₁ cl05_scalarTrace_P₁ hmem
    (fun g ↦ by rw [← cl05Spinor_eq_sum]; exact (cl05AlgEquiv_spinor g).2)
    fun g h0 h1 h2 h3 i ↦ by
      fin_cases i <;> first
        | simpa using congrArg Complex.re h0 | simpa using congrArg Complex.im h0
        | simpa using congrArg Complex.re h1 | simpa using congrArg Complex.im h1
        | simpa using congrArg Complex.re h2 | simpa using congrArg Complex.im h2
        | simpa using congrArg Complex.re h3 | simpa using congrArg Complex.im h3
  refine ⟨hli, hsp, cl05_ideal_span_of_four_complex, ?_, ?_, ?_⟩
  · rw [← neg_neg (realGen 0 5 2 * cl05P₁)]
    exact cl05_complex4_ideal_mul_neg_i cl05AlgEquiv cl05_corner_basis.2.2.2 1
      (by rw [cl05AlgEquiv_apply_eq]; exact cl05Lift_idealBasis 2)
      (by rw [cl05AlgEquiv_apply_eq]; exact cl05Lift_idealBasis 3)
  · rw [← neg_neg (realGen 0 5 4 * cl05P₁)]
    exact cl05_complex4_ideal_mul_neg_i cl05AlgEquiv cl05_corner_basis.2.2.2 2
      (by rw [cl05AlgEquiv_apply_eq]; exact cl05Lift_idealBasis 4)
      (by rw [cl05AlgEquiv_apply_eq]; exact cl05Lift_idealBasis 5)
  · exact cl05_complex4_ideal_mul_i cl05AlgEquiv cl05_corner_basis.2.2.2 3
      (by rw [cl05AlgEquiv_apply_eq]; exact cl05Lift_idealBasis 6)
      (by rw [cl05AlgEquiv_apply_eq]; exact cl05Lift_idealBasis 7)

/-- Row 7 squared spinor norm in $Cl_{0,5}$:
$\langle \cliffordconjugate{\Psi} \Psi \rangle_0 = \frac{1}{4}\sum_{i=1}^8 s_i^2$. -/
theorem cl05Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 0 5 (cl05Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 5)
          (star (cl05Spinor s) * cl05Spinor s) ∧
      realSpinorNormSq 0 5 (cl05Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_star (p := 0) (q := 5) (by decide) (cl05Spinor s)
    rw [posIndexFinset_zero, realBlade_empty, show 0 * (0 - 1) / 2 = 0 by norm_num,
      pow_zero, one_smul, one_mul, mul_one] at hdag
    rw [realSpinorNormSq_def, hdag]
  · have hv : ∑ r : Fin 4,
        star ((![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) - Complex.I * s 3,
          (s 4 : ℂ) - Complex.I * s 5, (s 6 : ℂ) + Complex.I * s 7] : Fin 4 → ℂ) r) *
          (![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) - Complex.I * s 3,
          (s 4 : ℂ) - Complex.I * s 5, (s 6 : ℂ) + Complex.I * s 7] : Fin 4 → ℂ) r =
        algebraMap ℝ ℂ (∑ i : Fin 8, s i ^ 2) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_eight]
      apply Complex.ext <;> simp [pow_two] <;> ring
    exact cl05_complex4_spinor_normSq_aux cl05_hinv cl05_hsq cl05_hcomm cl05_hanti cl05_hadj
      cl05AlgEquiv cl05AlgEquiv_apply_eq cl05AlgEquiv_cl05P₁ cl05_scalarTrace_P₁
      (cl05AlgEquiv_spinor s).2 hv

end Papers.arxiv_2412_14677
