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
# Real Spinor Data Tables for Vector Space Dimension $n = 6$, Part A ($Cl_{6,0}, Cl_{5,1}$)

This module formalizes all seven rows (Items 1–7) of the $Cl_{6,0}[\mathbb{H}(4)]$ and
$Cl_{5,1}[\mathbb{H}(4)]$ real spinor data tables in dimension $n = 6$ from Table VIII
(`spinorTables.tex`, lines 966–1075) in A. Acus and A. Dargys,
`arXiv:2412.14677v1`, under standard Lean axioms.

## Main declarations

* $Cl_{6,0}[\mathbb{H}(4)]$: `cl60P`, `cl60P₁`–`cl60P₄`, `involute_cl60P₁`,
  `completeOrthogonalIdempotents_cl60P`, `isIdempotentElem_cl60P₁`,
  `isPrimitiveIdempotent_cl60P₁`, `cl60CornerRingEquiv`, `cl60_corner_basis`, `cl60IdealBasis`,
  `cl60_ideal_span`, `cl60GenMat`, `cl60AlgEquiv`, `cl60AlgEquiv_gen`, `cl60Spinor`,
  `cl60AlgEquiv_spinor`, and `cl60Spinor_normSq`.
* $Cl_{5,1}[\mathbb{H}(4)]$: `cl51P`, `cl51P₁`–`cl51P₄`, `involute_cl51P₁`,
  `completeOrthogonalIdempotents_cl51P`, `isIdempotentElem_cl51P₁`,
  `isPrimitiveIdempotent_cl51P₁`, `cl51CornerRingEquiv`, `cl51_corner_basis`, `cl51IdealBasis`,
  `cl51_ideal_span`, `cl51GenMat`, `cl51AlgEquiv`, `cl51AlgEquiv_gen`, `cl51Spinor`,
  `cl51AlgEquiv_spinor`, and `cl51Spinor_normSq`.

## Source correspondence

* `spinorTables.tex` lines 966–1018 (`Table VIII`): $Cl_{6,0}[\mathbb{H}(4)]$.
* `spinorTables.tex` lines 1022–1075 (`Table VIII`): $Cl_{5,1}[\mathbb{H}(4)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix Quaternion symmDiff
open scoped Papers.arxiv_2412_14677

/-! ### Private local helpers for $M_4(\mathbb{H})$ tables -/

private def bladeSignInt6A (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma realBlade_mul_eq_signInt6A (p q : ℕ) (s t : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q t = (bladeSignInt6A p q s t : ℝ) • realBlade p q (s ∆ t) := by
  rw [realBlade_mul_realBlade]; congr 1; rw [bladeSignInt6A, bladeMulSign_def]; push_cast
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, TauCeti.realCliffordWeight_of_lt hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma realBlade_sq_one_of_sign6A {p q : ℕ} {s : Finset (Fin (p + q))}
    (h : bladeSignInt6A p q s s = 1) : realBlade p q s * realBlade p q s = 1 := by
  rw [realBlade_mul_eq_signInt6A, symmDiff_self, Finset.bot_eq_empty, h, Int.cast_one,
    one_smul, realBlade_empty]

private lemma commute_realBlade_of_sign6A {p q : ℕ} {s t : Finset (Fin (p + q))}
    (h : bladeSignInt6A p q s t = bladeSignInt6A p q t s) :
    Commute (realBlade p q s) (realBlade p q t) := by
  rw [Commute, SemiconjBy, realBlade_mul_eq_signInt6A, realBlade_mul_eq_signInt6A,
    symmDiff_comm t s, h]

private lemma involutionCube_two_eq6A {p q : ℕ} (u₀ u₁ : RealCl p q) (b₀ b₁ : Bool) :
    involutionCube ![u₀, u₁] ![b₀, b₁] = involutionFactor u₀ b₀ * involutionFactor u₁ b₁ := by
  rw [involutionCube_def]; change involutionFactor u₀ b₀ * (involutionFactor u₁ b₁ * 1) = _
  rw [mul_one]

private lemma completeOrthogonalIdempotents_two6A {p q : ℕ} {u₀ u₁ : RealCl p q}
    (h0 : u₀ * u₀ = 1) (h1 : u₁ * u₁ = 1) (hcomm : Commute u₀ u₁) :
    CompleteOrthogonalIdempotents (involutionCube ![u₀, u₁]) := by
  refine completeOrthogonalIdempotents_involutionCube
    (fun i ↦ by fin_cases i <;> assumption) (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;>
    [exact absurd rfl hij; exact hcomm; exact hcomm.symm; exact absurd rfl hij]

private lemma scalarTrace_involutionCube_two_tt6A {p q : ℕ} {s₀ s₁ : Finset (Fin (p + q))}
    (h₀ : s₀ ≠ ∅) (h₁ : s₁ ≠ ∅) (h₀₁ : s₀ ∆ s₁ ≠ ∅) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
      (involutionCube ![realBlade p q s₀, realBlade p q s₁] ![true, true]) = (2 : ℝ)⁻¹ ^ 2 := by
  rw [involutionCube_two_eq6A]; exact scalarTrace_involutionFactor_mul2_real h₀ h₁ h₀₁

private def qOfVec (v : Fin 4 → ℤ) : ℍ[ℝ] := ⟨v 0, v 1, v 2, v 3⟩
private def qMulVec (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]
private def qAddVec (a b : Fin 4 → ℤ) : Fin 4 → ℤ := fun k ↦ a k + b k
private def qStarVec (a : Fin 4 → ℤ) : Fin 4 → ℤ := ![a 0, -a 1, -a 2, -a 3]
private def qNegVec (a : Fin 4 → ℤ) : Fin 4 → ℤ := fun k ↦ -a k

private lemma qOfVec_mul (a b : Fin 4 → ℤ) : qOfVec a * qOfVec b = qOfVec (qMulVec a b) := by
  apply QuaternionAlgebra.ext <;> simp [qOfVec, qMulVec] <;> ring
private lemma qOfVec_add (a b : Fin 4 → ℤ) : qOfVec a + qOfVec b = qOfVec (qAddVec a b) := by
  apply QuaternionAlgebra.ext <;> simp [qOfVec, qAddVec]
private lemma qOfVec_star (a : Fin 4 → ℤ) : star (qOfVec a) = qOfVec (qStarVec a) := by
  apply QuaternionAlgebra.ext <;> simp [qOfVec, qStarVec]
private lemma qOfVec_neg (a : Fin 4 → ℤ) : -qOfVec a = qOfVec (qNegVec a) := by
  apply QuaternionAlgebra.ext <;> simp [qOfVec, qNegVec]
private lemma qOfVec_zero : qOfVec 0 = 0 := by apply QuaternionAlgebra.ext <;> simp [qOfVec]
private lemma qOfVec_one : (1 : ℍ[ℝ]) = qOfVec ![1, 0, 0, 0] := by
  apply QuaternionAlgebra.ext <;> simp [qOfVec]

private lemma monoLift_idem2_matE00 {p q d : ℕ} [NeZero d] {K : Type*} [Ring K] [Algebra ℝ K]
    (L : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) K) {u₀ u₁ : RealCl p q} {c₀ c₁ : Fin d → K}
    (h₀ : L u₀ = monoMat id c₀) (h₁ : L u₁ = monoMat id c₁)
    (hdiag : ∀ r : Fin d,
      ((2⁻¹ : ℝ) • ((1 : K) + c₀ r)) * ((2⁻¹ : ℝ) • ((1 : K) + c₁ r)) =
        if r = 0 then 1 else 0) :
    L (involutionCube ![u₀, u₁] ![true, true]) = matE 0 0 := by
  rw [involutionCube_two_eq6A, involutionFactor_true, involutionFactor_true, invOf_two_realCl]
  simp_rw [← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, h₀, h₁]; ext r s
  have hrow : ∀ (c : Fin d → K) (a b : Fin d),
      ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) K) + monoMat id c)) a b =
        if a = b then (2⁻¹ : ℝ) • ((1 : K) + c a) else 0 := fun c a b ↦ by
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, monoMat_apply, id_eq,
      eq_comm (a := b)]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [hrow c₀ r r, hrow c₁ r s]; simp only [↓reduceIte]
    split_ifs with hrs
    · subst hrs; simpa [matE_apply, eq_comm (a := r)] using hdiag r
    · rw [mul_zero]; by_cases h : 0 = r ∧ 0 = s
      · exact absurd (h.1.symm.trans h.2) hrs
      · simp [matE_apply, h]
  · intro k _ hkr; rw [hrow c₀ r k, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkr, zero_mul]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma monoLift_gen_P₁6A {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D) {σ : Fin (p + q) → Fin d → Fin d}
    {c : Fin (p + q) → Fin d → D} (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) (k : Fin (p + q)) :
    ρ (realGen p q k * P₁) =
      colMat 0 fun r ↦ c k r * (Pi.single (0 : Fin d) (1 : D) : Fin d → D) (σ k r) := by
  rw [map_mul, hgen, hP₁, matE_eq_colMat, monoMat_mul_colMat]

private lemma monoLift_pair_P₁6A {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D) {σ : Fin (p + q) → Fin d → Fin d}
    {c : Fin (p + q) → Fin d → D} (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b : Fin (p + q)} (hab : a < b) :
    ρ (realBlade p q {a, b} * P₁) =
      colMat 0 fun r ↦ c a r *
        (c b (σ a r) * (Pi.single (0 : Fin d) (1 : D) : Fin d → D) (σ b (σ a r))) := by
  rw [realBlade_pair hab, map_mul, map_mul, hgen, hgen, hP₁, matE_eq_colMat, mul_assoc,
    monoMat_mul_colMat, monoMat_mul_colMat]

private lemma monoLift_triple_P₁6A {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D) {σ : Fin (p + q) → Fin d → Fin d}
    {c : Fin (p + q) → Fin d → D} (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b m : Fin (p + q)} (hab : a < b)
    (hbm : b < m) :
    ρ (realBlade p q {a, b, m} * P₁) =
      colMat 0 fun r ↦ c a r * (c b (σ a r) * (c m (σ b (σ a r)) *
        (Pi.single (0 : Fin d) (1 : D) : Fin d → D) (σ m (σ b (σ a r))))) := by
  rw [realBlade_triple hab hbm, map_mul, map_mul, map_mul, hgen, hgen, hgen, hP₁,
    matE_eq_colMat, mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
    monoMat_mul_colMat]

private lemma quat4_col_close (f g : Fin 4 → ℍ[ℝ])
    (h : ∀ r : Fin 4, (f r).re = (g r).re ∧ (f r).imI = (g r).imI ∧
      (f r).imJ = (g r).imJ ∧ (f r).imK = (g r).imK) :
    colMat 0 f = colMat 0 g :=
  congrArg (colMat 0) (funext fun r ↦ QuaternionAlgebra.ext (h r).1 (h r).2.1 (h r).2.2.1
    (h r).2.2.2)

private lemma quat4_col_zero_unpack {a b c d : ℝ} (h : (⟨a, b, c, d⟩ : ℍ[ℝ]) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simpa [QuaternionAlgebra.ext_iff] using h

private lemma sum_fin16_eq {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ i : Fin 16, f i = (((f 0 + f 1 + f 2 + f 3) + (f 4 + f 5 + f 6 + f 7)) +
      ((f 8 + f 9 + f 10 + f 11) + (f 12 + f 13 + f 14 + f 15))) := by
  rw [← (finCongr (show 8 + 8 = 16 by rfl)).sum_comp f, Fin.sum_univ_add,
    Fin.sum_univ_eight, Fin.sum_univ_eight]
  dsimp [finCongr]; simp only [add_assoc]

private lemma quat4_colMat_eq_matE_sum (q₀ q₁ q₂ q₃ : ℍ[ℝ]) :
    colMat 0 ![q₀, q₁, q₂, q₃] =
      q₀ • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) +
        q₁ • matE 1 0 + q₂ • matE 2 0 + q₃ • matE 3 0 := by
  rw [colMat_eq_sum_matE, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]

private lemma quat4_col_normSq_sum (q₀ q₁ q₂ q₃ : ℍ[ℝ]) (S : ℝ)
    (h : q₀.re ^ 2 + q₀.imI ^ 2 + q₀.imJ ^ 2 + q₀.imK ^ 2 +
      (q₁.re ^ 2 + q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2) +
      (q₂.re ^ 2 + q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2) +
      (q₃.re ^ 2 + q₃.imI ^ 2 + q₃.imJ ^ 2 + q₃.imK ^ 2) = S) :
    ∑ r : Fin 4, star (![q₀, q₁, q₂, q₃] r) * ![q₀, q₁, q₂, q₃] r =
      algebraMap ℝ ℍ[ℝ] S := by
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    star_mul_self_quat, ← map_add, h]

private lemma quat4_spinor_eq_of_basis {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ]) (S : Fin 16 → RealCl p q)
    (cols : Fin 16 → Fin 4 → ℍ[ℝ]) (hcol : ∀ i : Fin 16, ρ (S i) = colMat 0 (cols i))
    (s : Fin 16 → ℝ) (Ψ : RealCl p q) (hΨ : Ψ = ∑ i : Fin 16, s i • S i) (v : Fin 4 → ℍ[ℝ])
    (hv : ∀ r : Fin 4, (∑ i : Fin 16, s i • cols i r).re = (v r).re ∧
      (∑ i : Fin 16, s i • cols i r).imI = (v r).imI ∧
      (∑ i : Fin 16, s i • cols i r).imJ = (v r).imJ ∧
      (∑ i : Fin 16, s i • cols i r).imK = (v r).imK)
    (m : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) (hm : colMat 0 v = m) :
    ρ Ψ = m ∧ ρ Ψ = colMat 0 v := by
  have hcm : ρ Ψ = colMat 0 v := by
    rw [hΨ, map_sum]; simp_rw [map_smul, hcol, smul_colMat]
    have hsum : ∀ (u : Fin 16 → Fin 4 → ℍ[ℝ]),
        ∑ i : Fin 16, colMat 0 (u i) = colMat 0 (fun r ↦ ∑ i : Fin 16, u i r) := by
      intro u; apply Matrix.ext; intro r c; simp [Matrix.sum_apply, colMat_apply]
    rw [hsum]; exact quat4_col_close _ _ hv
  exact ⟨hcm.trans hm, hcm⟩

private lemma linearIndependent_and_span_quat4 {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ]) {S : Fin 16 → RealCl p q}
    {P₁ : RealCl p q} (hP₁ : IsIdempotentElem P₁)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ 2)
    (hmem : ∀ i : Fin 16, S i ∈ (Ideal.span {P₁} : Ideal (RealCl p q)))
    {w : (Fin 16 → ℝ) → Fin 4 → ℍ[ℝ]}
    (hspin : ∀ s : Fin 16 → ℝ, ρ (∑ i : Fin 16, s i • S i) = colMat 0 (w s))
    (hinj : ∀ s : Fin 16 → ℝ,
      w s 0 = 0 → w s 1 = 0 → w s 2 = 0 → w s 3 = 0 → ∀ i : Fin 16, s i = 0) :
    LinearIndependent ℝ S ∧
      Submodule.span ℝ (Set.range S) =
        (Ideal.span {P₁} : Ideal (RealCl p q)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ S := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : ρ (∑ i : Fin 16, g i • S i) = 0 := by rw [hg, map_zero]
    rw [hspin g] at h0
    have hcol : ∀ r : Fin 4, w g r = 0 := fun r ↦ by
      simpa [colMat_apply] using congrFun (congrFun h0 r) 0
    exact hinj g (hcol 0) (hcol 1) (hcol 2) (hcol 3)
  have hdim : Module.finrank ℝ (Ideal.span {P₁} : Ideal (RealCl p q)) = 16 := by
    have hpq : p + q = 6 := by
      have hfr := LinearEquiv.finrank_eq ρ.toLinearEquiv
      rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm, finrank_matrix_over,
        finrank_quaternion_real] at hfr
      exact Nat.pow_right_injective (by norm_num) (by omega : 2 ^ (p + q) = 2 ^ 6)
    simpa [hpq] using finrank_span_realCl_of_scalarTrace (p := p) (q := q) (k := 2) (by omega)
      hP₁ htr
  exact ⟨hli, ideal_span_eq_of_linearIndependent P₁ S hmem hli hdim⟩

private lemma quat4_spinor_normSq_aux {p q : ℕ}
    {σ : Fin (p + q) → Fin 4 → Fin 4} {c : Fin (p + q) → Fin 4 → ℍ[ℝ]}
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight p q i))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (hadj_c : ∀ i r, star (c i (σ i r)) = TauCeti.realCliffordWeight p q i • c i r)
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    (hρ : ∀ x, ρ x = monoGenLiftReal σ c hinv hsq hcomm hanti x)
    {P₁ Ψ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ 2)
    {v : Fin 4 → ℍ[ℝ]} (hΨ : ρ Ψ = colMat 0 v) {s : Fin 16 → ℝ}
    (hv : ∑ r : Fin 4, star (v r) * v r = algebraMap ℝ ℍ[ℝ] (∑ i : Fin 16, s i ^ 2)) :
    realSpinorNormSq p q Ψ = (4⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  have hadj : ∀ i : Fin (p + q), (ρ.toAlgHom (realGen p q i))ᴴ =
        TauCeti.realCliffordWeight p q i • ρ.toAlgHom (realGen p q i) := fun i ↦ by
    change (ρ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ (realGen p q i)
    rw [hρ]; exact monoGenLiftReal_adj (p := p) (q := q) σ c hinv hsq hcomm hanti hadj_c i
  have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace ρ.toAlgHom ρ.injective hadj hP₁ htr
    hΨ hv).1
  rw [hn, show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num]

private lemma colMat_single_quat4 (r : Fin 4) (q : ℍ[ℝ]) :
    colMat 0 (Pi.single r q) = q • (matE r 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) := by
  rw [matE_eq_colMat, smul_colMat]; congr 1; funext u; by_cases hu : u = r <;> simp [hu]

private lemma colMat_single_mul_smul_matE00 {d : ℕ} [NeZero d] {K : Type*} [Semiring K]
    (r : Fin d) (a b : K) :
    (colMat (0 : Fin d) (Pi.single r a) : Matrix (Fin d) (Fin d) K) * (b • matE 0 0) =
      colMat (0 : Fin d) (Pi.single r (a * b)) := by
  ext u w; rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin d)]
  · simp only [colMat_apply, Matrix.smul_apply, matE_apply, Pi.single_apply, smul_eq_mul]
    by_cases hw : w = 0 <;> by_cases hu : u = r <;> simp [hw, hu, eq_comm]
  · intro k _ hk; simp [matE_apply, hk.symm]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin d)) h0

private lemma colMat_neg_single {d : ℕ} [NeZero d] {K : Type*} [Ring K] (r : Fin d) (a : K) :
    -(colMat 0 (Pi.single r a) : Matrix (Fin d) (Fin d) K) = colMat 0 (Pi.single r (-a)) := by
  rw [colMat_neg]; congr 1; funext u; by_cases hu : u = r <;> simp [hu]

private lemma quat4_corner_of_lift {p q : ℕ} (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {P₁ b : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {q₀ : ℍ[ℝ]}
    (hb : ρ (b * P₁) = q₀ • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ])) :
    P₁ * b * P₁ = b * P₁ ∧ ρ (P₁ * b * P₁) = q₀ • matE 0 0 := by
  have hmul : (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) * (q₀ • matE 0 0) = q₀ • matE 0 0 := by
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, matE_apply]
  have heq : P₁ * b * P₁ = b * P₁ := by
    apply ρ.injective; rw [mul_assoc, map_mul, hP₁, hb, hmul]
  exact ⟨heq, by rw [heq, hb]⟩

private lemma quat4_corner_of_col {p q : ℕ} (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {P₁ b : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {q₀ : ℍ[ℝ]}
    (hb : ρ (b * P₁) = colMat 0 (Pi.single 0 q₀)) :
    P₁ * b * P₁ = b * P₁ ∧ ρ (P₁ * b * P₁) = q₀ • matE 0 0 :=
  quat4_corner_of_lift ρ hP₁ (hb.trans (colMat_single_quat4 0 q₀))

private lemma quat4_corner_of_neg_col {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {P₁ b : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {q₀ : ℍ[ℝ]}
    (hb : ρ (-(b * P₁)) = colMat 0 (Pi.single 0 q₀)) :
    P₁ * b * P₁ = b * P₁ ∧ ρ (P₁ * b * P₁) = (-q₀) • matE 0 0 :=
  quat4_corner_of_col ρ hP₁ <| by
    have h := congrArg Neg.neg hb; rwa [map_neg, neg_neg, colMat_neg_single] at h

private lemma quat4_ideal_mul_corner {p q : ℕ} (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    (r : Fin 4) {g c x : RealCl p q} {a b d : ℍ[ℝ]} (hab : a * b = d)
    (hg : ρ g = colMat 0 (Pi.single r a))
    (hc : ρ c = b • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]))
    (hx : ρ x = colMat 0 (Pi.single r d)) :
    g * c = x := by
  apply ρ.injective; rw [map_mul, hg, hc, hx, colMat_single_mul_smul_matE00, hab]

private lemma quat4_ideal_mul_corner_neg {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    (r : Fin 4) {g c x : RealCl p q} {a b d : ℍ[ℝ]} (hab : a * b = -d)
    (hg : ρ g = colMat 0 (Pi.single r a))
    (hc : ρ c = b • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]))
    (hx : ρ x = colMat 0 (Pi.single r d)) :
    g * c = -x :=
  quat4_ideal_mul_corner ρ r hab hg hc (by rw [map_neg, hx, colMat_neg_single])

private lemma quat4_col_pos {p q : ℕ} {L : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ]}
    {S : Fin 16 → RealCl p q} {cols : Fin 16 → Fin 4 → ℍ[ℝ]}
    (hL : ∀ k, L (S k) = colMat 0 (cols k)) (k : Fin 16) (r : Fin 4) (q₀ : ℍ[ℝ])
    (h : cols k = Pi.single r q₀) : L (S k) = colMat 0 (Pi.single r q₀) := by rw [hL k, h]

private lemma quat4_col_neg {p q : ℕ} {L : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ]}
    {S : Fin 16 → RealCl p q} {cols : Fin 16 → Fin 4 → ℍ[ℝ]}
    (hL : ∀ k, L (S k) = colMat 0 (cols k)) (k : Fin 16) (r : Fin 4) (q₀ : ℍ[ℝ])
    (h : cols k = Pi.single r (-q₀)) : L (-S k) = colMat 0 (Pi.single r q₀) := by
  rw [map_neg, hL k, h, colMat_neg_single, neg_neg]

/-! ### Part 1: $Cl_{6,0}[\mathbb{H}(4)]$ (Table VIII, top) -/

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{6,0}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{2345})$. -/
noncomputable def cl60P (ε : Fin 2 → Bool) : RealCl 6 0 :=
  involutionCube ![realGen 6 0 0, realBlade 6 0 {1, 2, 3, 4}] ε

theorem cl60P_def (ε : Fin 2 → Bool) :
    cl60P ε = involutionCube ![realGen 6 0 0, realBlade 6 0 {1, 2, 3, 4}] ε := by rfl

/-- `cl60P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl60P : CompleteOrthogonalIdempotents cl60P := by
  have hcl : cl60P = involutionCube ![realBlade 6 0 {0}, realBlade 6 0 {1, 2, 3, 4}] := by
    funext ε; rw [cl60P_def, realBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two6A
    (realBlade_sq_one_of_sign6A (p := 6) (q := 0) (s := {0}) (by decide))
    (realBlade_sq_one_of_sign6A (p := 6) (q := 0) (s := {1, 2, 3, 4}) (by decide))
    (commute_realBlade_of_sign6A (p := 6) (q := 0) (s := {0}) (t := {1, 2, 3, 4}) (by decide))

/-- Primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{2345})$ of
$Cl_{6,0}$. -/
noncomputable def cl60P₁ : RealCl 6 0 := cl60P ![true, true]
/-- Orthogonal idempotent $P_2 = (+, -)$ of $Cl_{6,0}$. -/
noncomputable def cl60P₂ : RealCl 6 0 := cl60P ![true, false]
/-- Orthogonal idempotent $P_3 = \widehat{P_1} = (-, +)$ of $Cl_{6,0}$. -/
noncomputable def cl60P₃ : RealCl 6 0 := cl60P ![false, true]
/-- Orthogonal idempotent $P_4 = (-, -)$ of $Cl_{6,0}$. -/
noncomputable def cl60P₄ : RealCl 6 0 := cl60P ![false, false]

theorem cl60P₁_def : cl60P₁ = cl60P ![true, true] := by rfl
theorem cl60P₂_def : cl60P₂ = cl60P ![true, false] := by rfl
theorem cl60P₃_def : cl60P₃ = cl60P ![false, true] := by rfl
theorem cl60P₄_def : cl60P₄ = cl60P ![false, false] := by rfl

theorem isIdempotentElem_cl60P₁ : IsIdempotentElem cl60P₁ :=
  completeOrthogonalIdempotents_cl60P.idem _

/-- Grade inversion sends $P_1$ to $P_3$ in $Cl_{6,0}$: $\widehat{P_1} = P_3$. -/
@[simp]
theorem involute_cl60P₁ : CliffordAlgebra.involute cl60P₁ = cl60P₃ := by
  have hi2345 :
      CliffordAlgebra.involute (realBlade 6 0 {1, 2, 3, 4}) = realBlade 6 0 {1, 2, 3, 4} := by
    rw [involute_realBlade]; norm_num
  rw [cl60P₁_def, cl60P₃_def, cl60P_def, cl60P_def, involutionCube_two_eq6A,
    involutionCube_two_eq6A, involutionFactor_true, involutionFactor_true,
    involutionFactor_false, map_mul, map_mul, map_mul, invOf_two_realCl, AlgHom.commutes,
    map_add, map_add, map_one, realGen_def, CliffordAlgebra.involute_ι, hi2345,
    ← sub_eq_add_neg]

private def cl60Sigma : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1]]

private def cl60Vec : Fin 6 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![-1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]],
    ![![0, 0, 1, 0], ![0, 0, -1, 0], ![0, 0, 1, 0], ![0, 0, -1, 0]],
    ![![0, 0, 0, -1], ![0, 0, 0, 1], ![0, 0, 0, -1], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0], ![-1, 0, 0, 0]]]

private def cl60Coeff : Fin 6 → Fin 4 → ℍ[ℝ] :=
  ![![1, -1, -1, 1], ![1, 1, 1, 1], ![quatQ1, -quatQ1, quatQ1, -quatQ1],
    ![quatQ2, -quatQ2, quatQ2, -quatQ2], ![-quatQ3, quatQ3, -quatQ3, quatQ3], ![1, -1, 1, -1]]

private lemma cl60Coeff_eq (i : Fin 6) (r : Fin 4) : cl60Coeff i r = qOfVec (cl60Vec i r) := by
  fin_cases i <;> fin_cases r <;> apply QuaternionAlgebra.ext <;>
    simp [cl60Coeff, cl60Vec, qOfVec, quatQ1_def, quatQ2_def, quatQ3_def]

/-- Row 4 quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$Cl_{6,0}$. -/
def cl60GenMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  fun i ↦ monoMat (cl60Sigma i) (cl60Coeff i)

theorem cl60GenMat_def :
    cl60GenMat = ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1], monoMat ![1, 0, 3, 2] ![1, 1, 1, 1],
      monoMat ![1, 0, 3, 2] ![quatQ1, -quatQ1, quatQ1, -quatQ1],
      monoMat ![1, 0, 3, 2] ![quatQ2, -quatQ2, quatQ2, -quatQ2],
      monoMat ![1, 0, 3, 2] ![-quatQ3, quatQ3, -quatQ3, quatQ3],
      monoMat ![2, 3, 0, 1] ![1, -1, 1, -1]] := by
  funext i; fin_cases i <;> rfl

private lemma cl60_hsq : ∀ i r, cl60Coeff i r * cl60Coeff i (cl60Sigma i r) =
    algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight 6 0 i) := fun i r ↦ by
  rw [TauCeti.realCliffordWeight_of_lt (by omega : (i : ℕ) < 6), map_one,
    cl60Coeff_eq, cl60Coeff_eq, qOfVec_mul, qOfVec_one]
  congr 1; exact (by decide : ∀ (i : Fin 6) (r : Fin 4),
    qMulVec (cl60Vec i r) (cl60Vec i (cl60Sigma i r)) = ![1, 0, 0, 0]) i r

private lemma cl60_hanti : ∀ i j, i ≠ j → ∀ r,
    cl60Coeff i r * cl60Coeff j (cl60Sigma i r) +
      cl60Coeff j r * cl60Coeff i (cl60Sigma j r) = 0 := fun i j hij r ↦ by
  rw [cl60Coeff_eq, cl60Coeff_eq, cl60Coeff_eq, cl60Coeff_eq, qOfVec_mul, qOfVec_mul,
    qOfVec_add, ← qOfVec_zero]
  congr 1; exact (by decide : ∀ (i j : Fin 6), i ≠ j → ∀ (r : Fin 4),
    qAddVec (qMulVec (cl60Vec i r) (cl60Vec j (cl60Sigma i r)))
      (qMulVec (cl60Vec j r) (cl60Vec i (cl60Sigma j r))) = 0) i j hij r

private lemma cl60_hadj : ∀ i r,
    star (cl60Coeff i (cl60Sigma i r)) = TauCeti.realCliffordWeight 6 0 i • cl60Coeff i r :=
  fun i r ↦ by
    rw [TauCeti.realCliffordWeight_of_lt (by omega : (i : ℕ) < 6), one_smul,
      cl60Coeff_eq, cl60Coeff_eq, qOfVec_star]
    congr 1; exact (by decide : ∀ (i : Fin 6) (r : Fin 4),
      qStarVec (cl60Vec i (cl60Sigma i r)) = cl60Vec i r) i r

private noncomputable def cl60Lift : RealCl 6 0 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  monoGenLiftReal cl60Sigma cl60Coeff (by decide) cl60_hsq (by decide) cl60_hanti

private lemma cl60Lift_gen (i : Fin 6) : cl60Lift (realGen 6 0 i) = cl60GenMat i :=
  monoGenLiftReal_gen (p := 6) (q := 0) cl60Sigma cl60Coeff _ cl60_hsq _ cl60_hanti i

private lemma cl60Lift_cl60P₁ : cl60Lift cl60P₁ = matE 0 0 := by
  have he2345 : cl60Lift (realBlade 6 0 {1, 2, 3, 4}) = monoMat id ![1, -1, 1, -1] := by
    rw [realBlade_quad (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3)
      (by decide : (3 : Fin 6) < 4), map_mul, map_mul, map_mul, cl60Lift_gen 1, cl60Lift_gen 2,
      cl60Lift_gen 3, cl60Lift_gen 4]
    simp only [cl60GenMat, monoMat_mul_monoMat]
    refine congrArg₂ monoMat (funext (by decide))
      (funext fun r ↦ by fin_cases r <;> apply QuaternionAlgebra.ext <;>
        simp [cl60Sigma, cl60Coeff, quatQ1_def, quatQ2_def, quatQ3_def])
  have he0 : cl60Lift (realGen 6 0 0) = monoMat id ![1, -1, -1, 1] := by
    rw [cl60Lift_gen 0]; dsimp [cl60GenMat]; congr 1; funext r; fin_cases r <;> rfl
  rw [cl60P₁_def, cl60P_def]
  exact monoLift_idem2_matE00 cl60Lift he0 he2345 fun r ↦ by
    fin_cases r <;> apply QuaternionAlgebra.ext <;> simp; norm_num

/-- Row 3/Row 5 real 16-element basis of the minimal left ideal $Cl_{6,0} P_1$. -/
noncomputable def cl60IdealBasis : Fin 16 → RealCl 6 0 :=
  ![-cl60P₁, realBlade 6 0 {1, 2} * cl60P₁, -(realBlade 6 0 {1, 3} * cl60P₁),
    realBlade 6 0 {1, 4} * cl60P₁, realGen 6 0 1 * cl60P₁, -(realGen 6 0 2 * cl60P₁),
    realGen 6 0 3 * cl60P₁, realGen 6 0 4 * cl60P₁, -(realGen 6 0 5 * cl60P₁),
    realBlade 6 0 {1, 2, 5} * cl60P₁, -(realBlade 6 0 {1, 3, 5} * cl60P₁),
    realBlade 6 0 {1, 4, 5} * cl60P₁, realBlade 6 0 {1, 5} * cl60P₁,
    -(realBlade 6 0 {2, 5} * cl60P₁), realBlade 6 0 {3, 5} * cl60P₁,
    realBlade 6 0 {4, 5} * cl60P₁]

theorem cl60IdealBasis_def :
    cl60IdealBasis = ![-cl60P₁, realBlade 6 0 {1, 2} * cl60P₁,
      -(realBlade 6 0 {1, 3} * cl60P₁), realBlade 6 0 {1, 4} * cl60P₁,
      realGen 6 0 1 * cl60P₁, -(realGen 6 0 2 * cl60P₁), realGen 6 0 3 * cl60P₁,
      realGen 6 0 4 * cl60P₁, -(realGen 6 0 5 * cl60P₁), realBlade 6 0 {1, 2, 5} * cl60P₁,
      -(realBlade 6 0 {1, 3, 5} * cl60P₁), realBlade 6 0 {1, 4, 5} * cl60P₁,
      realBlade 6 0 {1, 5} * cl60P₁, -(realBlade 6 0 {2, 5} * cl60P₁),
      realBlade 6 0 {3, 5} * cl60P₁, realBlade 6 0 {4, 5} * cl60P₁] := by rfl

private def cl60IdealCols : Fin 16 → Fin 4 → ℍ[ℝ] :=
  ![Pi.single 0 (-1), Pi.single 0 (-quatQ1), Pi.single 0 quatQ2, Pi.single 0 quatQ3,
    Pi.single 1 1, Pi.single 1 quatQ1, Pi.single 1 (-quatQ2), Pi.single 1 quatQ3,
    Pi.single 2 (-1), Pi.single 2 (-quatQ1), Pi.single 2 quatQ2, Pi.single 2 quatQ3,
    Pi.single 3 1, Pi.single 3 quatQ1, Pi.single 3 (-quatQ2), Pi.single 3 quatQ3]

private lemma cl60Lift_idealBasis (i : Fin 16) :
    cl60Lift (cl60IdealBasis i) = colMat 0 (cl60IdealCols i) := by
  have hg k := monoLift_gen_P₁6A cl60Lift cl60Lift_gen cl60Lift_cl60P₁ k
  have hp {a b : Fin 6} (h : a < b) :=
    monoLift_pair_P₁6A cl60Lift cl60Lift_gen cl60Lift_cl60P₁ h
  have ht {a b m : Fin 6} (h1 : a < b) (h2 : b < m) :=
    monoLift_triple_P₁6A cl60Lift cl60Lift_gen cl60Lift_cl60P₁ h1 h2
  fin_cases i <;> dsimp [cl60IdealBasis, cl60IdealCols] <;>
    [ rw [map_neg, cl60Lift_cl60P₁, matE_eq_colMat, colMat_neg]
    ; rw [hp (by decide : (1 : Fin 6) < 2)]
    ; rw [map_neg, hp (by decide : (1 : Fin 6) < 3), colMat_neg]
    ; rw [hp (by decide : (1 : Fin 6) < 4)]
    ; rw [hg 1]
    ; rw [map_neg, hg 2, colMat_neg]
    ; rw [hg 3]
    ; rw [hg 4]
    ; rw [map_neg, hg 5, colMat_neg]
    ; rw [ht (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 5)]
    ; rw [map_neg, ht (by decide : (1 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5), colMat_neg]
    ; rw [ht (by decide : (1 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5)]
    ; rw [hp (by decide : (1 : Fin 6) < 5)]
    ; rw [map_neg, hp (by decide : (2 : Fin 6) < 5), colMat_neg]
    ; rw [hp (by decide : (3 : Fin 6) < 5)]
    ; rw [hp (by decide : (4 : Fin 6) < 5)]
    ] <;>
    exact quat4_col_close _ _ fun r ↦ by
      fin_cases r <;> simp [cl60Sigma, cl60Coeff, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl60_colSpan : ∀ v : Fin 4 → ℍ[ℝ], ∃ x : RealCl 6 0, cl60Lift x = colMat 0 v := by
  have p := quat4_col_pos cl60Lift_idealBasis
  have n := quat4_col_neg cl60Lift_idealBasis
  exact colSpan_of_basis_quat 0 cl60Lift
    ![-cl60IdealBasis 0, cl60IdealBasis 4, -cl60IdealBasis 8, cl60IdealBasis 12]
    ![-cl60IdealBasis 1, cl60IdealBasis 5, -cl60IdealBasis 9, cl60IdealBasis 13]
    ![cl60IdealBasis 2, -cl60IdealBasis 6, cl60IdealBasis 10, -cl60IdealBasis 14]
    ![cl60IdealBasis 3, cl60IdealBasis 7, cl60IdealBasis 11, cl60IdealBasis 15]
    (fun i ↦ by fin_cases i <;> [exact n 0 0 1 rfl; exact p 4 1 1 rfl;
                                  exact n 8 2 1 rfl; exact p 12 3 1 rfl])
    (fun i ↦ by fin_cases i <;> [exact n 1 0 quatQ1 rfl; exact p 5 1 quatQ1 rfl;
                                  exact n 9 2 quatQ1 rfl; exact p 13 3 quatQ1 rfl])
    (fun i ↦ by fin_cases i <;> [exact p 2 0 quatQ2 rfl; exact n 6 1 quatQ2 rfl;
                                  exact p 10 2 quatQ2 rfl; exact n 14 3 quatQ2 rfl])
    (fun i ↦ by fin_cases i <;> [exact p 3 0 quatQ3 rfl; exact p 7 1 quatQ3 rfl;
                                  exact p 11 2 quatQ3 rfl; exact p 15 3 quatQ3 rfl])

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{6,0} \simeq_{\mathbb{R}} M_4(\mathbb{H})$. -/
noncomputable def cl60AlgEquiv : RealCl 6 0 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  monoGenEquivReal (p := 6) (q := 0) (d := 4) (D := ℍ[ℝ]) 0 cl60Sigma cl60Coeff (by decide)
    cl60_hsq (by decide) cl60_hanti cl60_hadj (by rw [finrank_quaternion_real]; norm_num)
    cl60_colSpan

private lemma cl60AlgEquiv_apply_eq (x : RealCl 6 0) : cl60AlgEquiv x = cl60Lift x :=
  monoGenEquivReal_apply (p := 6) (q := 0) (d := 4) (D := ℍ[ℝ]) 0 cl60Sigma cl60Coeff _
    cl60_hsq _ cl60_hanti cl60_hadj _ _ x

@[simp]
theorem cl60AlgEquiv_cl60P₁ : cl60AlgEquiv cl60P₁ = matE 0 0 := by
  rw [cl60AlgEquiv_apply_eq, cl60Lift_cl60P₁]

/-- `cl60P₁` is a primitive idempotent in $Cl_{6,0}$. -/
theorem isPrimitiveIdempotent_cl60P₁ : TauCeti.IsPrimitiveIdempotent cl60P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl60AlgEquiv cl60AlgEquiv_cl60P₁

/-- Row 4 quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$Cl_{6,0}$. -/
theorem cl60AlgEquiv_gen :
    (∀ i : Fin 6, cl60AlgEquiv (realGen 6 0 i) = cl60GenMat i) ∧
      cl60AlgEquiv (realGen 6 0 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      cl60AlgEquiv (realGen 6 0 1) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 0 + matE 2 3 + matE 3 2 ∧
      cl60AlgEquiv (realGen 6 0 2) =
        quatQ1 • ((matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 + matE 2 3 - matE 3 2) ∧
      cl60AlgEquiv (realGen 6 0 3) =
        quatQ2 • ((matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 + matE 2 3 - matE 3 2) ∧
      cl60AlgEquiv (realGen 6 0 4) =
        quatQ3 • (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 0 - matE 2 3 + matE 3 2) ∧
      cl60AlgEquiv (realGen 6 0 5) =
        (matE 0 2 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 3 + matE 2 0 - matE 3 1 :=
  ⟨fun i ↦ by rw [cl60AlgEquiv_apply_eq, cl60Lift_gen],
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [cl60AlgEquiv_apply_eq, cl60Lift_gen, cl60GenMat, monoMat_eq_sum_matE,
          Fin.sum_univ_four]
         simp only [cl60Sigma, cl60Coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val, smul_add, smul_neg, neg_smul, one_smul, sub_eq_add_neg, add_assoc])⟩

/-- Row 2 ring isomorphism $P_1 Cl_{6,0} P_1 \simeq \mathbb{H}$. -/
noncomputable def cl60CornerRingEquiv : isIdempotentElem_cl60P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapMatE 0 cl60AlgEquiv.toRingEquiv isIdempotentElem_cl60P₁ cl60AlgEquiv_cl60P₁

@[simp]
theorem cl60CornerRingEquiv_apply (x : isIdempotentElem_cl60P₁.Corner) :
    cl60CornerRingEquiv x = cl60AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl60AlgEquiv.toRingEquiv isIdempotentElem_cl60P₁
    cl60AlgEquiv_cl60P₁ x

/-- Row 2 two-sided corner basis
$\{P_1 1 P_1, P_1 \mathbf{e}_{23} P_1, P_1 \mathbf{e}_{24} P_1, P_1 \mathbf{e}_{25} P_1\}$
mapping to $\{E_{11}, -q_1 E_{11}, -q_2 E_{11}, q_3 E_{11}\}$. -/
theorem cl60_corner_basis :
    cl60P₁ * 1 * cl60P₁ = cl60P₁ ∧
      cl60P₁ * realBlade 6 0 {1, 2} * cl60P₁ = realBlade 6 0 {1, 2} * cl60P₁ ∧
      cl60P₁ * realBlade 6 0 {1, 3} * cl60P₁ = realBlade 6 0 {1, 3} * cl60P₁ ∧
      cl60P₁ * realBlade 6 0 {1, 4} * cl60P₁ = realBlade 6 0 {1, 4} * cl60P₁ ∧
      cl60AlgEquiv (cl60P₁ * 1 * cl60P₁) =
        (1 : ℍ[ℝ]) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl60AlgEquiv (cl60P₁ * realBlade 6 0 {1, 2} * cl60P₁) =
        (-quatQ1) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl60AlgEquiv (cl60P₁ * realBlade 6 0 {1, 3} * cl60P₁) =
        (-quatQ2) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl60AlgEquiv (cl60P₁ * realBlade 6 0 {1, 4} * cl60P₁) =
        quatQ3 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) := by
  have h1 : cl60P₁ * 1 * cl60P₁ = cl60P₁ := by rw [mul_one, isIdempotentElem_cl60P₁.eq]
  have c23 := quat4_corner_of_col cl60AlgEquiv cl60AlgEquiv_cl60P₁
    ((cl60AlgEquiv_apply_eq _).trans (cl60Lift_idealBasis 1))
  have c24 := quat4_corner_of_neg_col cl60AlgEquiv cl60AlgEquiv_cl60P₁
    ((cl60AlgEquiv_apply_eq _).trans (cl60Lift_idealBasis 2))
  have c25 := quat4_corner_of_col cl60AlgEquiv cl60AlgEquiv_cl60P₁
    ((cl60AlgEquiv_apply_eq _).trans (cl60Lift_idealBasis 3))
  exact ⟨h1, c23.1, c24.1, c25.1, by rw [h1, one_smul, cl60AlgEquiv_cl60P₁], c23.2, c24.2, c25.2⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{6,0} P_1$. -/
noncomputable def cl60Spinor (s : Fin 16 → ℝ) : RealCl 6 0 :=
  (-(s 0 • 1) + s 1 • realBlade 6 0 {1, 2} - s 2 • realBlade 6 0 {1, 3} +
    s 3 • realBlade 6 0 {1, 4} + s 4 • realGen 6 0 1 - s 5 • realGen 6 0 2 +
    s 6 • realGen 6 0 3 + s 7 • realGen 6 0 4 - s 8 • realGen 6 0 5 +
    s 9 • realBlade 6 0 {1, 2, 5} - s 10 • realBlade 6 0 {1, 3, 5} +
    s 11 • realBlade 6 0 {1, 4, 5} + s 12 • realBlade 6 0 {1, 5} -
    s 13 • realBlade 6 0 {2, 5} + s 14 • realBlade 6 0 {3, 5} +
    s 15 • realBlade 6 0 {4, 5}) * cl60P₁

theorem cl60Spinor_def (s : Fin 16 → ℝ) :
    cl60Spinor s = (-(s 0 • 1) + s 1 • realBlade 6 0 {1, 2} - s 2 • realBlade 6 0 {1, 3} +
      s 3 • realBlade 6 0 {1, 4} + s 4 • realGen 6 0 1 - s 5 • realGen 6 0 2 +
      s 6 • realGen 6 0 3 + s 7 • realGen 6 0 4 - s 8 • realGen 6 0 5 +
      s 9 • realBlade 6 0 {1, 2, 5} - s 10 • realBlade 6 0 {1, 3, 5} +
      s 11 • realBlade 6 0 {1, 4, 5} + s 12 • realBlade 6 0 {1, 5} -
      s 13 • realBlade 6 0 {2, 5} + s 14 • realBlade 6 0 {3, 5} +
      s 15 • realBlade 6 0 {4, 5}) * cl60P₁ := by rfl

private lemma cl60Spinor_eq_sum (s : Fin 16 → ℝ) :
    cl60Spinor s = ∑ i : Fin 16, s i • cl60IdealBasis i := by
  rw [cl60Spinor_def, sum_fin16_eq]
  simp only [cl60IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_neg, add_assoc]

/-- Row 6 quaternionic $4 \times 4$ matrix representation $\hat{\Psi}$ of `cl60Spinor s`. -/
theorem cl60AlgEquiv_spinor (s : Fin 16 → ℝ) :
    cl60AlgEquiv (cl60Spinor s) =
        (-algebraMap ℝ ℍ[ℝ] (s 0) - s 1 • quatQ1 + s 2 • quatQ2 + s 3 • quatQ3) •
            (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) +
          (algebraMap ℝ ℍ[ℝ] (s 4) + s 5 • quatQ1 - s 6 • quatQ2 + s 7 • quatQ3) • matE 1 0 +
          (-algebraMap ℝ ℍ[ℝ] (s 8) - s 9 • quatQ1 + s 10 • quatQ2 + s 11 • quatQ3) •
            matE 2 0 +
          (algebraMap ℝ ℍ[ℝ] (s 12) + s 13 • quatQ1 - s 14 • quatQ2 + s 15 • quatQ3) •
            matE 3 0 ∧
      cl60AlgEquiv (cl60Spinor s) =
        colMat 0 ![⟨-s 0, -s 1, s 2, s 3⟩, ⟨s 4, s 5, -s 6, s 7⟩, ⟨-s 8, -s 9, s 10, s 11⟩,
          ⟨s 12, s 13, -s 14, s 15⟩] := by
  refine quat4_spinor_eq_of_basis cl60AlgEquiv cl60IdealBasis cl60IdealCols
    (fun i ↦ by rw [cl60AlgEquiv_apply_eq, cl60Lift_idealBasis]) s (cl60Spinor s)
    (cl60Spinor_eq_sum s) _ (fun r ↦ by
      rw [sum_fin16_eq]; fin_cases r <;> simp [cl60IdealCols, quatQ1_def, quatQ2_def, quatQ3_def])
    _ ?_
  rw [quat4_colMat_eq_matE_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    · congr 1; apply QuaternionAlgebra.ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl60_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 6 0) cl60P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl60P₁_def, cl60P_def, ← realBlade_singleton]
  exact scalarTrace_involutionCube_two_tt6A (by decide) (by decide) (by decide)

/-- Row 3: `cl60IdealBasis` is an $\mathbb{R}$-basis of $Cl_{6,0} P_1$, generated over the
corner $\mathbb{H}$ by $\{\mathbf{e}_{25} P_1, \mathbf{e}_5 P_1, \mathbf{e}_{256} P_1,
\mathbf{e}_{56} P_1\}$ via right multiplication by the Row 2 corner basis. -/
theorem cl60_ideal_span :
    let row3 : Fin 4 → RealCl 6 0 :=
      ![realBlade 6 0 {1, 4} * cl60P₁, realGen 6 0 4 * cl60P₁,
        realBlade 6 0 {1, 4, 5} * cl60P₁, realBlade 6 0 {4, 5} * cl60P₁]
    let corner : Fin 4 → RealCl 6 0 :=
      ![cl60P₁ * 1 * cl60P₁, cl60P₁ * realBlade 6 0 {1, 2} * cl60P₁,
        cl60P₁ * realBlade 6 0 {1, 3} * cl60P₁, cl60P₁ * realBlade 6 0 {1, 4} * cl60P₁]
    LinearIndependent ℝ cl60IdealBasis ∧
      Submodule.span ℝ (Set.range cl60IdealBasis) =
        (Ideal.span {cl60P₁} : Ideal (RealCl 6 0)).restrictScalars ℝ ∧
      (Ideal.span {row3 0, row3 1, row3 2, row3 3} : Ideal (RealCl 6 0)) = Ideal.span {cl60P₁} ∧
      (cl60AlgEquiv (row3 0) = quatQ3 • matE 0 0 ∧
        cl60AlgEquiv (row3 1) = quatQ3 • matE 1 0 ∧
        cl60AlgEquiv (row3 2) = quatQ3 • matE 2 0 ∧
        cl60AlgEquiv (row3 3) = quatQ3 • matE 3 0) ∧
      (row3 0 * corner 0 = cl60IdealBasis 3 ∧ row3 0 * corner 1 = -cl60IdealBasis 2 ∧
        row3 0 * corner 2 = -cl60IdealBasis 1 ∧ row3 0 * corner 3 = cl60IdealBasis 0 ∧
        row3 1 * corner 0 = cl60IdealBasis 7 ∧ row3 1 * corner 1 = cl60IdealBasis 6 ∧
        row3 1 * corner 2 = cl60IdealBasis 5 ∧ row3 1 * corner 3 = -cl60IdealBasis 4 ∧
        row3 2 * corner 0 = cl60IdealBasis 11 ∧ row3 2 * corner 1 = -cl60IdealBasis 10 ∧
        row3 2 * corner 2 = -cl60IdealBasis 9 ∧ row3 2 * corner 3 = cl60IdealBasis 8 ∧
        row3 3 * corner 0 = cl60IdealBasis 15 ∧ row3 3 * corner 1 = cl60IdealBasis 14 ∧
        row3 3 * corner 2 = cl60IdealBasis 13 ∧ row3 3 * corner 3 = -cl60IdealBasis 12) := by
  have hmem : ∀ i : Fin 16, cl60IdealBasis i ∈ (Ideal.span {cl60P₁} : Ideal (RealCl 6 0)) := by
    rw [cl60IdealBasis_def]; intro i; fin_cases i
    · exact Submodule.neg_mem _ (Ideal.subset_span rfl)
    all_goals first
      | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_quat4 cl60AlgEquiv isIdempotentElem_cl60P₁
    cl60_scalarTrace_P₁ hmem
    (fun g ↦ by rw [← cl60Spinor_eq_sum]; exact (cl60AlgEquiv_spinor g).2)
    fun g h0 h1 h2 h3 i ↦ by
      have ⟨_, _, _, _⟩ := quat4_col_zero_unpack h0
      have ⟨_, _, _, _⟩ := quat4_col_zero_unpack h1
      have ⟨_, _, _, _⟩ := quat4_col_zero_unpack h2
      have ⟨_, _, _, _⟩ := quat4_col_zero_unpack h3
      simp only [neg_eq_zero] at *; fin_cases i <;> assumption
  have hid : (Ideal.span {realBlade 6 0 {1, 4} * cl60P₁, realGen 6 0 4 * cl60P₁,
      realBlade 6 0 {1, 4, 5} * cl60P₁, realBlade 6 0 {4, 5} * cl60P₁} :
      Ideal (RealCl 6 0)) = Ideal.span {cl60P₁} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl | rfl | rfl) <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rintro _ rfl
      have he5sq : realGen 6 0 4 * realGen 6 0 4 = 1 := by
        rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
      simpa [← mul_assoc, he5sq] using Ideal.mul_mem_left _ (realGen 6 0 4)
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) :
          realGen 6 0 4 * cl60P₁ ∈ _)
  have hcol (k : Fin 16) : cl60AlgEquiv (cl60IdealBasis k) = colMat 0 (cl60IdealCols k) := by
    rw [cl60AlgEquiv_apply_eq, cl60Lift_idealBasis k]
  have hc := cl60_corner_basis.2.2.2.2
  have hg0 : cl60AlgEquiv (realBlade 6 0 {1, 4} * cl60P₁) =
      colMat 0 (Pi.single 0 quatQ3) := hcol 3
  have hg1 : cl60AlgEquiv (realGen 6 0 4 * cl60P₁) = colMat 0 (Pi.single 1 quatQ3) := hcol 7
  have hg2 : cl60AlgEquiv (realBlade 6 0 {1, 4, 5} * cl60P₁) =
      colMat 0 (Pi.single 2 quatQ3) := hcol 11
  have hg3 : cl60AlgEquiv (realBlade 6 0 {4, 5} * cl60P₁) =
      colMat 0 (Pi.single 3 quatQ3) := hcol 15
  have mp := quat4_ideal_mul_corner (p := 6) (q := 0) cl60AlgEquiv
  have mn := quat4_ideal_mul_corner_neg (p := 6) (q := 0) cl60AlgEquiv
  exact ⟨hli, hsp, hid,
    ⟨hg0.trans (colMat_single_quat4 0 _), hg1.trans (colMat_single_quat4 1 _),
      hg2.trans (colMat_single_quat4 2 _), hg3.trans (colMat_single_quat4 3 _)⟩,
    mp 0 (mul_one _) hg0 hc.1 (hcol 3), mn 0 (by simp) hg0 hc.2.1 (hcol 2),
    mn 0 (by simp) hg0 hc.2.2.1 (hcol 1), mp 0 (by simp) hg0 hc.2.2.2 (hcol 0),
    mp 1 (mul_one _) hg1 hc.1 (hcol 7), mp 1 (by simp) hg1 hc.2.1 (hcol 6),
    mp 1 (by simp) hg1 hc.2.2.1 (hcol 5), mn 1 (by simp) hg1 hc.2.2.2 (hcol 4),
    mp 2 (mul_one _) hg2 hc.1 (hcol 11), mn 2 (by simp) hg2 hc.2.1 (hcol 10),
    mn 2 (by simp) hg2 hc.2.2.1 (hcol 9), mp 2 (by simp) hg2 hc.2.2.2 (hcol 8),
    mp 3 (mul_one _) hg3 hc.1 (hcol 15), mp 3 (by simp) hg3 hc.2.1 (hcol 14),
    mp 3 (by simp) hg3 hc.2.2.1 (hcol 13), mn 3 (by simp) hg3 hc.2.2.2 (hcol 12)⟩

/-- Row 7 squared Hermitian spinor norm in $Cl_{6,0}$:
$\langle \widetilde{\Psi} \Psi \rangle_0 = \frac{1}{4}\sum_{i=1}^{16} s_i^2$. -/
theorem cl60Spinor_normSq (s : Fin 16 → ℝ) :
    realSpinorNormSq 6 0 (cl60Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 6 0)
          (CliffordAlgebra.reverse (cl60Spinor s) * cl60Spinor s) ∧
      realSpinorNormSq 6 0 (cl60Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  refine ⟨realSpinorNormSq_zero_right 6 (cl60Spinor s), ?_⟩
  exact quat4_spinor_normSq_aux (by decide) cl60_hsq (by decide) cl60_hanti cl60_hadj
    cl60AlgEquiv cl60AlgEquiv_apply_eq cl60AlgEquiv_cl60P₁ cl60_scalarTrace_P₁
    (cl60AlgEquiv_spinor s).2
    (quat4_col_normSq_sum _ _ _ _ _ (by rw [sum_fin16_eq]; dsimp; ring))

/-! ### Part 2: $Cl_{5,1}[\mathbb{H}(4)]$ (Table VIII, bottom) -/

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{5,1}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{26})$. -/
noncomputable def cl51P (ε : Fin 2 → Bool) : RealCl 5 1 :=
  involutionCube ![realGen 5 1 0, realBlade 5 1 {1, 5}] ε

theorem cl51P_def (ε : Fin 2 → Bool) :
    cl51P ε = involutionCube ![realGen 5 1 0, realBlade 5 1 {1, 5}] ε := by rfl

/-- `cl51P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl51P : CompleteOrthogonalIdempotents cl51P := by
  have hcl : cl51P = involutionCube ![realBlade 5 1 {0}, realBlade 5 1 {1, 5}] := by
    funext ε; rw [cl51P_def, realBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two6A
    (realBlade_sq_one_of_sign6A (p := 5) (q := 1) (s := {0}) (by decide))
    (realBlade_sq_one_of_sign6A (p := 5) (q := 1) (s := {1, 5}) (by decide))
    (commute_realBlade_of_sign6A (p := 5) (q := 1) (s := {0}) (t := {1, 5}) (by decide))

/-- Primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{26})$ of
$Cl_{5,1}$. -/
noncomputable def cl51P₁ : RealCl 5 1 := cl51P ![true, true]
/-- Orthogonal idempotent $P_2 = (+, -)$ of $Cl_{5,1}$. -/
noncomputable def cl51P₂ : RealCl 5 1 := cl51P ![true, false]
/-- Orthogonal idempotent $P_3 = (-, +)$ of $Cl_{5,1}$. -/
noncomputable def cl51P₃ : RealCl 5 1 := cl51P ![false, true]
/-- Orthogonal idempotent $P_4 = (-, -)$ of $Cl_{5,1}$. -/
noncomputable def cl51P₄ : RealCl 5 1 := cl51P ![false, false]

theorem cl51P₁_def : cl51P₁ = cl51P ![true, true] := by rfl
theorem cl51P₂_def : cl51P₂ = cl51P ![true, false] := by rfl
theorem cl51P₃_def : cl51P₃ = cl51P ![false, true] := by rfl
theorem cl51P₄_def : cl51P₄ = cl51P ![false, false] := by rfl

theorem isIdempotentElem_cl51P₁ : IsIdempotentElem cl51P₁ :=
  completeOrthogonalIdempotents_cl51P.idem _

/-- Grade inversion sends $P_1$ to $P_3$ in $Cl_{5,1}$: $\widehat{P_1} = P_3$. -/
@[simp]
theorem involute_cl51P₁ : CliffordAlgebra.involute cl51P₁ = cl51P₃ := by
  have hi26 : CliffordAlgebra.involute (realBlade 5 1 {1, 5}) = realBlade 5 1 {1, 5} := by
    rw [involute_realBlade]; norm_num
  rw [cl51P₁_def, cl51P₃_def, cl51P_def, cl51P_def, involutionCube_two_eq6A,
    involutionCube_two_eq6A, involutionFactor_true, involutionFactor_true,
    involutionFactor_false, map_mul, map_mul, map_mul, invOf_two_realCl, AlgHom.commutes,
    map_add, map_add, map_one, realGen_def, CliffordAlgebra.involute_ι, hi26,
    ← sub_eq_add_neg]

private def cl51Sigma : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 0, 3, 2]]

private def cl51Vec : Fin 6 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![-1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0], ![-1, 0, 0, 0]],
    ![![0, -1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]],
    ![![0, 0, -1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, -1, 0]],
    ![![-1, 0, 0, 0], ![1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0]]]

private def cl51Coeff : Fin 6 → Fin 4 → ℍ[ℝ] :=
  ![![1, -1, -1, 1], ![1, 1, 1, 1], ![1, -1, 1, -1],
    ![-quatQ1, quatQ1, quatQ1, -quatQ1], ![-quatQ2, quatQ2, quatQ2, -quatQ2], ![-1, 1, -1, 1]]

private lemma cl51Coeff_eq (i : Fin 6) (r : Fin 4) : cl51Coeff i r = qOfVec (cl51Vec i r) := by
  fin_cases i <;> fin_cases r <;> apply QuaternionAlgebra.ext <;>
    simp [cl51Coeff, cl51Vec, qOfVec, quatQ1_def, quatQ2_def]

/-- Row 4 quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$Cl_{5,1}$. -/
def cl51GenMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  fun i ↦ monoMat (cl51Sigma i) (cl51Coeff i)

theorem cl51GenMat_def :
    cl51GenMat = ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1], monoMat ![1, 0, 3, 2] ![1, 1, 1, 1],
      monoMat ![2, 3, 0, 1] ![1, -1, 1, -1],
      monoMat ![2, 3, 0, 1] ![-quatQ1, quatQ1, quatQ1, -quatQ1],
      monoMat ![2, 3, 0, 1] ![-quatQ2, quatQ2, quatQ2, -quatQ2],
      monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1]] := by
  funext i; fin_cases i <;> rfl

private lemma cl51_hsq : ∀ i r, cl51Coeff i r * cl51Coeff i (cl51Sigma i r) =
    algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight 5 1 i) := fun i r ↦ by
  rw [cl51Coeff_eq, cl51Coeff_eq, qOfVec_mul]
  by_cases hi : (i : ℕ) < 5
  · rw [TauCeti.realCliffordWeight_of_lt hi, map_one, qOfVec_one]
    congr 1; exact (by decide : ∀ (i : Fin 6), (i : ℕ) < 5 → ∀ (r : Fin 4),
      qMulVec (cl51Vec i r) (cl51Vec i (cl51Sigma i r)) = ![1, 0, 0, 0]) i hi r
  · rw [TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi), map_neg, map_one,
      qOfVec_one, qOfVec_neg]
    congr 1; exact (by decide : ∀ (i : Fin 6), 5 ≤ (i : ℕ) → ∀ (r : Fin 4),
      qMulVec (cl51Vec i r) (cl51Vec i (cl51Sigma i r)) = qNegVec ![1, 0, 0, 0])
      i (Nat.le_of_not_lt hi) r

private lemma cl51_hanti : ∀ i j, i ≠ j → ∀ r,
    cl51Coeff i r * cl51Coeff j (cl51Sigma i r) +
      cl51Coeff j r * cl51Coeff i (cl51Sigma j r) = 0 := fun i j hij r ↦ by
  rw [cl51Coeff_eq, cl51Coeff_eq, cl51Coeff_eq, cl51Coeff_eq, qOfVec_mul, qOfVec_mul,
    qOfVec_add, ← qOfVec_zero]
  congr 1; exact (by decide : ∀ (i j : Fin 6), i ≠ j → ∀ (r : Fin 4),
    qAddVec (qMulVec (cl51Vec i r) (cl51Vec j (cl51Sigma i r)))
      (qMulVec (cl51Vec j r) (cl51Vec i (cl51Sigma j r))) = 0) i j hij r

private lemma cl51_hadj : ∀ i r,
    star (cl51Coeff i (cl51Sigma i r)) = TauCeti.realCliffordWeight 5 1 i • cl51Coeff i r :=
  fun i r ↦ by
    rw [cl51Coeff_eq, cl51Coeff_eq, qOfVec_star]
    by_cases hi : (i : ℕ) < 5
    · rw [TauCeti.realCliffordWeight_of_lt hi, one_smul]
      congr 1; exact (by decide : ∀ (i : Fin 6), (i : ℕ) < 5 → ∀ (r : Fin 4),
        qStarVec (cl51Vec i (cl51Sigma i r)) = cl51Vec i r) i hi r
    · rw [TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi), neg_smul, one_smul,
        qOfVec_neg]
      congr 1; exact (by decide : ∀ (i : Fin 6), 5 ≤ (i : ℕ) → ∀ (r : Fin 4),
        qStarVec (cl51Vec i (cl51Sigma i r)) = qNegVec (cl51Vec i r))
        i (Nat.le_of_not_lt hi) r

private noncomputable def cl51Lift : RealCl 5 1 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  monoGenLiftReal cl51Sigma cl51Coeff (by decide) cl51_hsq (by decide) cl51_hanti

private lemma cl51Lift_gen (i : Fin 6) : cl51Lift (realGen 5 1 i) = cl51GenMat i :=
  monoGenLiftReal_gen (p := 5) (q := 1) cl51Sigma cl51Coeff _ cl51_hsq _ cl51_hanti i

private lemma cl51Lift_cl51P₁ : cl51Lift cl51P₁ = matE 0 0 := by
  have he26 : cl51Lift (realBlade 5 1 {1, 5}) = monoMat id ![1, -1, 1, -1] := by
    rw [realBlade_pair (by decide : (1 : Fin 6) < 5), map_mul, cl51Lift_gen 1, cl51Lift_gen 5]
    simp only [cl51GenMat, monoMat_mul_monoMat]
    refine congrArg₂ monoMat (funext (by decide))
      (funext fun r ↦ by fin_cases r <;> simp [cl51Sigma, cl51Coeff])
  have he0 : cl51Lift (realGen 5 1 0) = monoMat id ![1, -1, -1, 1] := by
    rw [cl51Lift_gen 0]; dsimp [cl51GenMat]; congr 1; funext r; fin_cases r <;> rfl
  rw [cl51P₁_def, cl51P_def]
  exact monoLift_idem2_matE00 cl51Lift he0 he26 fun r ↦ by
    fin_cases r <;> apply QuaternionAlgebra.ext <;> simp; norm_num

/-- Row 3/Row 5 real 16-element basis of the minimal left ideal $Cl_{5,1} P_1$. -/
noncomputable def cl51IdealBasis : Fin 16 → RealCl 5 1 :=
  ![cl51P₁, realBlade 5 1 {2, 3} * cl51P₁, realBlade 5 1 {2, 4} * cl51P₁,
    realBlade 5 1 {3, 4} * cl51P₁, realGen 5 1 1 * cl51P₁, realBlade 5 1 {1, 2, 3} * cl51P₁,
    realBlade 5 1 {1, 2, 4} * cl51P₁, realBlade 5 1 {1, 3, 4} * cl51P₁,
    realGen 5 1 2 * cl51P₁, -(realGen 5 1 3 * cl51P₁), -(realGen 5 1 4 * cl51P₁),
    realBlade 5 1 {2, 3, 4} * cl51P₁, realBlade 5 1 {1, 2} * cl51P₁,
    -(realBlade 5 1 {1, 3} * cl51P₁), -(realBlade 5 1 {1, 4} * cl51P₁),
    realBlade 5 1 {1, 2, 3, 4} * cl51P₁]

theorem cl51IdealBasis_def :
    cl51IdealBasis = ![cl51P₁, realBlade 5 1 {2, 3} * cl51P₁,
      realBlade 5 1 {2, 4} * cl51P₁, realBlade 5 1 {3, 4} * cl51P₁,
      realGen 5 1 1 * cl51P₁, realBlade 5 1 {1, 2, 3} * cl51P₁,
      realBlade 5 1 {1, 2, 4} * cl51P₁, realBlade 5 1 {1, 3, 4} * cl51P₁,
      realGen 5 1 2 * cl51P₁, -(realGen 5 1 3 * cl51P₁), -(realGen 5 1 4 * cl51P₁),
      realBlade 5 1 {2, 3, 4} * cl51P₁, realBlade 5 1 {1, 2} * cl51P₁,
      -(realBlade 5 1 {1, 3} * cl51P₁), -(realBlade 5 1 {1, 4} * cl51P₁),
      realBlade 5 1 {1, 2, 3, 4} * cl51P₁] := by rfl

private def cl51IdealCols : Fin 16 → Fin 4 → ℍ[ℝ] :=
  ![Pi.single 0 1, Pi.single 0 quatQ1, Pi.single 0 quatQ2, Pi.single 0 (-quatQ3),
    Pi.single 1 1, Pi.single 1 quatQ1, Pi.single 1 quatQ2, Pi.single 1 (-quatQ3),
    Pi.single 2 1, Pi.single 2 (-quatQ1), Pi.single 2 (-quatQ2), Pi.single 2 (-quatQ3),
    Pi.single 3 1, Pi.single 3 (-quatQ1), Pi.single 3 (-quatQ2), Pi.single 3 (-quatQ3)]

private lemma cl51Lift_idealBasis (i : Fin 16) :
    cl51Lift (cl51IdealBasis i) = colMat 0 (cl51IdealCols i) := by
  have hg k := monoLift_gen_P₁6A cl51Lift cl51Lift_gen cl51Lift_cl51P₁ k
  have hp {a b : Fin 6} (h : a < b) :=
    monoLift_pair_P₁6A cl51Lift cl51Lift_gen cl51Lift_cl51P₁ h
  have ht {a b m : Fin 6} (h1 : a < b) (h2 : b < m) :=
    monoLift_triple_P₁6A cl51Lift cl51Lift_gen cl51Lift_cl51P₁ h1 h2
  fin_cases i <;> dsimp [cl51IdealBasis, cl51IdealCols] <;>
    [ exact cl51Lift_cl51P₁.trans (matE_eq_colMat 0 0)
    ; rw [hp (by decide : (2 : Fin 6) < 3)]
    ; rw [hp (by decide : (2 : Fin 6) < 4)]
    ; rw [hp (by decide : (3 : Fin 6) < 4)]
    ; rw [hg 1]
    ; rw [ht (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3)]
    ; rw [ht (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 4)]
    ; rw [ht (by decide : (1 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4)]
    ; rw [hg 2]
    ; rw [map_neg, hg 3, colMat_neg]
    ; rw [map_neg, hg 4, colMat_neg]
    ; rw [ht (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4)]
    ; rw [hp (by decide : (1 : Fin 6) < 2)]
    ; rw [map_neg, hp (by decide : (1 : Fin 6) < 3), colMat_neg]
    ; rw [map_neg, hp (by decide : (1 : Fin 6) < 4), colMat_neg]
    ; ( rw [realBlade_quad (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3)
          (by decide : (3 : Fin 6) < 4), map_mul, map_mul, map_mul, map_mul, cl51Lift_gen 1,
          cl51Lift_gen 2, cl51Lift_gen 3, cl51Lift_gen 4, cl51Lift_cl51P₁, matE_eq_colMat,
          mul_assoc, mul_assoc, mul_assoc]
        dsimp [cl51GenMat]
        rw [monoMat_mul_colMat, monoMat_mul_colMat, monoMat_mul_colMat, monoMat_mul_colMat] )
    ] <;>
    exact quat4_col_close _ _ fun r ↦ by
      fin_cases r <;> simp [cl51Sigma, cl51Coeff, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl51_colSpan : ∀ v : Fin 4 → ℍ[ℝ], ∃ x : RealCl 5 1, cl51Lift x = colMat 0 v := by
  have p := quat4_col_pos cl51Lift_idealBasis
  have n := quat4_col_neg cl51Lift_idealBasis
  exact colSpan_of_basis_quat 0 cl51Lift
    ![cl51IdealBasis 0, cl51IdealBasis 4, cl51IdealBasis 8, cl51IdealBasis 12]
    ![cl51IdealBasis 1, cl51IdealBasis 5, -cl51IdealBasis 9, -cl51IdealBasis 13]
    ![cl51IdealBasis 2, cl51IdealBasis 6, -cl51IdealBasis 10, -cl51IdealBasis 14]
    ![-cl51IdealBasis 3, -cl51IdealBasis 7, -cl51IdealBasis 11, -cl51IdealBasis 15]
    (fun i ↦ by fin_cases i <;> [exact p 0 0 1 rfl; exact p 4 1 1 rfl;
                                  exact p 8 2 1 rfl; exact p 12 3 1 rfl])
    (fun i ↦ by fin_cases i <;> [exact p 1 0 quatQ1 rfl; exact p 5 1 quatQ1 rfl;
                                  exact n 9 2 quatQ1 rfl; exact n 13 3 quatQ1 rfl])
    (fun i ↦ by fin_cases i <;> [exact p 2 0 quatQ2 rfl; exact p 6 1 quatQ2 rfl;
                                  exact n 10 2 quatQ2 rfl; exact n 14 3 quatQ2 rfl])
    (fun i ↦ by fin_cases i <;> [exact n 3 0 quatQ3 rfl; exact n 7 1 quatQ3 rfl;
                                  exact n 11 2 quatQ3 rfl; exact n 15 3 quatQ3 rfl])

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{5,1} \simeq_{\mathbb{R}} M_4(\mathbb{H})$. -/
noncomputable def cl51AlgEquiv : RealCl 5 1 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  monoGenEquivReal (p := 5) (q := 1) (d := 4) (D := ℍ[ℝ]) 0 cl51Sigma cl51Coeff (by decide)
    cl51_hsq (by decide) cl51_hanti cl51_hadj (by rw [finrank_quaternion_real]; norm_num)
    cl51_colSpan

private lemma cl51AlgEquiv_apply_eq (x : RealCl 5 1) : cl51AlgEquiv x = cl51Lift x :=
  monoGenEquivReal_apply (p := 5) (q := 1) (d := 4) (D := ℍ[ℝ]) 0 cl51Sigma cl51Coeff _
    cl51_hsq _ cl51_hanti cl51_hadj _ _ x

@[simp]
theorem cl51AlgEquiv_cl51P₁ : cl51AlgEquiv cl51P₁ = matE 0 0 := by
  rw [cl51AlgEquiv_apply_eq, cl51Lift_cl51P₁]

/-- `cl51P₁` is a primitive idempotent in $Cl_{5,1}$. -/
theorem isPrimitiveIdempotent_cl51P₁ : TauCeti.IsPrimitiveIdempotent cl51P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl51AlgEquiv cl51AlgEquiv_cl51P₁

/-- Row 4 quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$Cl_{5,1}$. -/
theorem cl51AlgEquiv_gen :
    (∀ i : Fin 6, cl51AlgEquiv (realGen 5 1 i) = cl51GenMat i) ∧
      cl51AlgEquiv (realGen 5 1 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      cl51AlgEquiv (realGen 5 1 1) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 0 + matE 2 3 + matE 3 2 ∧
      cl51AlgEquiv (realGen 5 1 2) =
        (matE 0 2 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 3 + matE 2 0 - matE 3 1 ∧
      cl51AlgEquiv (realGen 5 1 3) =
        quatQ1 • (-(matE 0 2 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 3 + matE 2 0 - matE 3 1) ∧
      cl51AlgEquiv (realGen 5 1 4) =
        quatQ2 • (-(matE 0 2 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 3 + matE 2 0 - matE 3 1) ∧
      cl51AlgEquiv (realGen 5 1 5) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 0 - matE 2 3 + matE 3 2 :=
  ⟨fun i ↦ by rw [cl51AlgEquiv_apply_eq, cl51Lift_gen],
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [cl51AlgEquiv_apply_eq, cl51Lift_gen, cl51GenMat, monoMat_eq_sum_matE,
          Fin.sum_univ_four]
         simp only [cl51Sigma, cl51Coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val, smul_add, smul_neg, neg_smul, one_smul, sub_eq_add_neg, add_assoc])⟩

/-- Row 2 ring isomorphism $P_1 Cl_{5,1} P_1 \simeq \mathbb{H}$. -/
noncomputable def cl51CornerRingEquiv : isIdempotentElem_cl51P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapMatE 0 cl51AlgEquiv.toRingEquiv isIdempotentElem_cl51P₁ cl51AlgEquiv_cl51P₁

@[simp]
theorem cl51CornerRingEquiv_apply (x : isIdempotentElem_cl51P₁.Corner) :
    cl51CornerRingEquiv x = cl51AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl51AlgEquiv.toRingEquiv isIdempotentElem_cl51P₁
    cl51AlgEquiv_cl51P₁ x

/-- Row 2 two-sided corner basis
$\{P_1 1 P_1, P_1 \mathbf{e}_{34} P_1, P_1 \mathbf{e}_{35} P_1, P_1 \mathbf{e}_{45} P_1\}$
mapping to $\{E_{11}, q_1 E_{11}, q_2 E_{11}, -q_3 E_{11}\}$. -/
theorem cl51_corner_basis :
    cl51P₁ * 1 * cl51P₁ = cl51P₁ ∧
      cl51P₁ * realBlade 5 1 {2, 3} * cl51P₁ = realBlade 5 1 {2, 3} * cl51P₁ ∧
      cl51P₁ * realBlade 5 1 {2, 4} * cl51P₁ = realBlade 5 1 {2, 4} * cl51P₁ ∧
      cl51P₁ * realBlade 5 1 {3, 4} * cl51P₁ = realBlade 5 1 {3, 4} * cl51P₁ ∧
      cl51AlgEquiv (cl51P₁ * 1 * cl51P₁) =
        (1 : ℍ[ℝ]) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl51AlgEquiv (cl51P₁ * realBlade 5 1 {2, 3} * cl51P₁) =
        quatQ1 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl51AlgEquiv (cl51P₁ * realBlade 5 1 {2, 4} * cl51P₁) =
        quatQ2 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl51AlgEquiv (cl51P₁ * realBlade 5 1 {3, 4} * cl51P₁) =
        (-quatQ3) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) := by
  have h1 : cl51P₁ * 1 * cl51P₁ = cl51P₁ := by rw [mul_one, isIdempotentElem_cl51P₁.eq]
  have c34 := quat4_corner_of_col cl51AlgEquiv cl51AlgEquiv_cl51P₁
    ((cl51AlgEquiv_apply_eq _).trans (cl51Lift_idealBasis 1))
  have c35 := quat4_corner_of_col cl51AlgEquiv cl51AlgEquiv_cl51P₁
    ((cl51AlgEquiv_apply_eq _).trans (cl51Lift_idealBasis 2))
  have c45 := quat4_corner_of_col cl51AlgEquiv cl51AlgEquiv_cl51P₁
    ((cl51AlgEquiv_apply_eq _).trans (cl51Lift_idealBasis 3))
  exact ⟨h1, c34.1, c35.1, c45.1, by rw [h1, one_smul, cl51AlgEquiv_cl51P₁], c34.2, c35.2, c45.2⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{5,1} P_1$. -/
noncomputable def cl51Spinor (s : Fin 16 → ℝ) : RealCl 5 1 :=
  (s 0 • 1 + s 1 • realBlade 5 1 {2, 3} + s 2 • realBlade 5 1 {2, 4} +
    s 3 • realBlade 5 1 {3, 4} + s 4 • realGen 5 1 1 + s 5 • realBlade 5 1 {1, 2, 3} +
    s 6 • realBlade 5 1 {1, 2, 4} + s 7 • realBlade 5 1 {1, 3, 4} + s 8 • realGen 5 1 2 -
    s 9 • realGen 5 1 3 - s 10 • realGen 5 1 4 + s 11 • realBlade 5 1 {2, 3, 4} +
    s 12 • realBlade 5 1 {1, 2} - s 13 • realBlade 5 1 {1, 3} - s 14 • realBlade 5 1 {1, 4} +
    s 15 • realBlade 5 1 {1, 2, 3, 4}) * cl51P₁

theorem cl51Spinor_def (s : Fin 16 → ℝ) :
    cl51Spinor s = (s 0 • 1 + s 1 • realBlade 5 1 {2, 3} + s 2 • realBlade 5 1 {2, 4} +
      s 3 • realBlade 5 1 {3, 4} + s 4 • realGen 5 1 1 + s 5 • realBlade 5 1 {1, 2, 3} +
      s 6 • realBlade 5 1 {1, 2, 4} + s 7 • realBlade 5 1 {1, 3, 4} + s 8 • realGen 5 1 2 -
      s 9 • realGen 5 1 3 - s 10 • realGen 5 1 4 + s 11 • realBlade 5 1 {2, 3, 4} +
      s 12 • realBlade 5 1 {1, 2} - s 13 • realBlade 5 1 {1, 3} -
      s 14 • realBlade 5 1 {1, 4} + s 15 • realBlade 5 1 {1, 2, 3, 4}) * cl51P₁ := by rfl

private lemma cl51Spinor_eq_sum (s : Fin 16 → ℝ) :
    cl51Spinor s = ∑ i : Fin 16, s i • cl51IdealBasis i := by
  rw [cl51Spinor_def, sum_fin16_eq]
  simp only [cl51IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_neg, add_assoc]

/-- Row 6 quaternionic $4 \times 4$ matrix representation $\hat{\Psi}$ of `cl51Spinor s`. -/
theorem cl51AlgEquiv_spinor (s : Fin 16 → ℝ) :
    cl51AlgEquiv (cl51Spinor s) =
        (algebraMap ℝ ℍ[ℝ] (s 0) + s 1 • quatQ1 + s 2 • quatQ2 - s 3 • quatQ3) •
            (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) +
          (algebraMap ℝ ℍ[ℝ] (s 4) + s 5 • quatQ1 + s 6 • quatQ2 - s 7 • quatQ3) • matE 1 0 +
          (algebraMap ℝ ℍ[ℝ] (s 8) - s 9 • quatQ1 - s 10 • quatQ2 - s 11 • quatQ3) • matE 2 0 +
          (algebraMap ℝ ℍ[ℝ] (s 12) - s 13 • quatQ1 - s 14 • quatQ2 - s 15 • quatQ3) •
            matE 3 0 ∧
      cl51AlgEquiv (cl51Spinor s) =
        colMat 0 ![⟨s 0, s 1, s 2, -s 3⟩, ⟨s 4, s 5, s 6, -s 7⟩, ⟨s 8, -s 9, -s 10, -s 11⟩,
          ⟨s 12, -s 13, -s 14, -s 15⟩] := by
  refine quat4_spinor_eq_of_basis cl51AlgEquiv cl51IdealBasis cl51IdealCols
    (fun i ↦ by rw [cl51AlgEquiv_apply_eq, cl51Lift_idealBasis]) s (cl51Spinor s)
    (cl51Spinor_eq_sum s) _ (fun r ↦ by
      rw [sum_fin16_eq]; fin_cases r <;> simp [cl51IdealCols, quatQ1_def, quatQ2_def, quatQ3_def])
    _ ?_
  rw [quat4_colMat_eq_matE_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    · congr 1; apply QuaternionAlgebra.ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl51_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 5 1) cl51P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl51P₁_def, cl51P_def, ← realBlade_singleton]
  exact scalarTrace_involutionCube_two_tt6A (by decide) (by decide) (by decide)

/-- Row 3: `cl51IdealBasis` is an $\mathbb{R}$-basis of $Cl_{5,1} P_1$, generated over the
corner $\mathbb{H}$ by $\{P_1, \mathbf{e}_2 P_1, \mathbf{e}_3 P_1, \mathbf{e}_{23} P_1\}$ via
right multiplication by the Row 2 corner basis. -/
theorem cl51_ideal_span :
    let row3 : Fin 4 → RealCl 5 1 :=
      ![cl51P₁, realGen 5 1 1 * cl51P₁, realGen 5 1 2 * cl51P₁,
        realBlade 5 1 {1, 2} * cl51P₁]
    let corner : Fin 4 → RealCl 5 1 :=
      ![cl51P₁ * 1 * cl51P₁, cl51P₁ * realBlade 5 1 {2, 3} * cl51P₁,
        cl51P₁ * realBlade 5 1 {2, 4} * cl51P₁, cl51P₁ * realBlade 5 1 {3, 4} * cl51P₁]
    LinearIndependent ℝ cl51IdealBasis ∧
      Submodule.span ℝ (Set.range cl51IdealBasis) =
        (Ideal.span {cl51P₁} : Ideal (RealCl 5 1)).restrictScalars ℝ ∧
      (Ideal.span {row3 0, row3 1, row3 2, row3 3} : Ideal (RealCl 5 1)) = Ideal.span {cl51P₁} ∧
      (cl51AlgEquiv (row3 0) = matE 0 0 ∧
        cl51AlgEquiv (row3 1) = matE 1 0 ∧
        cl51AlgEquiv (row3 2) = matE 2 0 ∧
        cl51AlgEquiv (row3 3) = matE 3 0) ∧
      (row3 0 * corner 0 = cl51IdealBasis 0 ∧ row3 0 * corner 1 = cl51IdealBasis 1 ∧
        row3 0 * corner 2 = cl51IdealBasis 2 ∧ row3 0 * corner 3 = cl51IdealBasis 3 ∧
        row3 1 * corner 0 = cl51IdealBasis 4 ∧ row3 1 * corner 1 = cl51IdealBasis 5 ∧
        row3 1 * corner 2 = cl51IdealBasis 6 ∧ row3 1 * corner 3 = cl51IdealBasis 7 ∧
        row3 2 * corner 0 = cl51IdealBasis 8 ∧ row3 2 * corner 1 = -cl51IdealBasis 9 ∧
        row3 2 * corner 2 = -cl51IdealBasis 10 ∧ row3 2 * corner 3 = cl51IdealBasis 11 ∧
        row3 3 * corner 0 = cl51IdealBasis 12 ∧ row3 3 * corner 1 = -cl51IdealBasis 13 ∧
        row3 3 * corner 2 = -cl51IdealBasis 14 ∧ row3 3 * corner 3 = cl51IdealBasis 15) := by
  have hmem : ∀ i : Fin 16, cl51IdealBasis i ∈ (Ideal.span {cl51P₁} : Ideal (RealCl 5 1)) := by
    rw [cl51IdealBasis_def]; intro i; fin_cases i
    · exact Ideal.subset_span rfl
    all_goals first
      | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_quat4 cl51AlgEquiv isIdempotentElem_cl51P₁
    cl51_scalarTrace_P₁ hmem
    (fun g ↦ by rw [← cl51Spinor_eq_sum]; exact (cl51AlgEquiv_spinor g).2)
    fun g h0 h1 h2 h3 i ↦ by
      have ⟨_, _, _, _⟩ := quat4_col_zero_unpack h0
      have ⟨_, _, _, _⟩ := quat4_col_zero_unpack h1
      have ⟨_, _, _, _⟩ := quat4_col_zero_unpack h2
      have ⟨_, _, _, _⟩ := quat4_col_zero_unpack h3
      simp only [neg_eq_zero] at *; fin_cases i <;> assumption
  have hid : (Ideal.span {cl51P₁, realGen 5 1 1 * cl51P₁, realGen 5 1 2 * cl51P₁,
      realBlade 5 1 {1, 2} * cl51P₁} : Ideal (RealCl 5 1)) = Ideal.span {cl51P₁} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact Ideal.subset_span rfl
      all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rintro _ rfl; exact Ideal.subset_span (Set.mem_insert _ _)
  have hcol (k : Fin 16) : cl51AlgEquiv (cl51IdealBasis k) = colMat 0 (cl51IdealCols k) := by
    rw [cl51AlgEquiv_apply_eq, cl51Lift_idealBasis k]
  have hc := cl51_corner_basis.2.2.2.2
  have hg0 : cl51AlgEquiv cl51P₁ = colMat 0 (Pi.single 0 1) := hcol 0
  have hg1 : cl51AlgEquiv (realGen 5 1 1 * cl51P₁) = colMat 0 (Pi.single 1 1) := hcol 4
  have hg2 : cl51AlgEquiv (realGen 5 1 2 * cl51P₁) = colMat 0 (Pi.single 2 1) := hcol 8
  have hg3 : cl51AlgEquiv (realBlade 5 1 {1, 2} * cl51P₁) = colMat 0 (Pi.single 3 1) := hcol 12
  have mp := quat4_ideal_mul_corner (p := 5) (q := 1) cl51AlgEquiv
  have mn := quat4_ideal_mul_corner_neg (p := 5) (q := 1) cl51AlgEquiv
  exact ⟨hli, hsp, hid,
    ⟨cl51AlgEquiv_cl51P₁, hg1.trans (matE_eq_colMat 1 0).symm,
      hg2.trans (matE_eq_colMat 2 0).symm, hg3.trans (matE_eq_colMat 3 0).symm⟩,
    mp 0 (mul_one _) hg0 hc.1 (hcol 0), mp 0 (one_mul _) hg0 hc.2.1 (hcol 1),
    mp 0 (one_mul _) hg0 hc.2.2.1 (hcol 2), mp 0 (one_mul _) hg0 hc.2.2.2 (hcol 3),
    mp 1 (mul_one _) hg1 hc.1 (hcol 4), mp 1 (one_mul _) hg1 hc.2.1 (hcol 5),
    mp 1 (one_mul _) hg1 hc.2.2.1 (hcol 6), mp 1 (one_mul _) hg1 hc.2.2.2 (hcol 7),
    mp 2 (mul_one _) hg2 hc.1 (hcol 8), mn 2 (by simp) hg2 hc.2.1 (hcol 9),
    mn 2 (by simp) hg2 hc.2.2.1 (hcol 10), mp 2 (one_mul _) hg2 hc.2.2.2 (hcol 11),
    mp 3 (mul_one _) hg3 hc.1 (hcol 12), mn 3 (by simp) hg3 hc.2.1 (hcol 13),
    mn 3 (by simp) hg3 hc.2.2.1 (hcol 14), mp 3 (one_mul _) hg3 hc.2.2.2 (hcol 15)⟩

/-- Row 7 squared Hermitian spinor norm in $Cl_{5,1}$:
$-\langle \mathbf{e}_6 \cliffordconjugate{\Psi} \mathbf{e}_6 \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^{16} s_i^2$. -/
theorem cl51Spinor_normSq (s : Fin 16 → ℝ) :
    realSpinorNormSq 5 1 (cl51Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 5 1)
          (realGen 5 1 5 * star (cl51Spinor s) * realGen 5 1 5 * cl51Spinor s) ∧
      realSpinorNormSq 5 1 (cl51Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_negBlade_star (p := 5) (q := 1) ⟨0, rfl⟩ (cl51Spinor s)
    have h5 : (⟨5, by omega⟩ : Fin 6) = 5 := rfl
    rw [negIndexFinset_one 5, h5, realBlade_singleton, show 1 * (1 + 1) / 2 = 1 by norm_num,
      pow_one, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · exact quat4_spinor_normSq_aux (by decide) cl51_hsq (by decide) cl51_hanti cl51_hadj
      cl51AlgEquiv cl51AlgEquiv_apply_eq cl51AlgEquiv_cl51P₁ cl51_scalarTrace_P₁
      (cl51AlgEquiv_spinor s).2
      (quat4_col_normSq_sum _ _ _ _ _ (by rw [sum_fin16_eq]; dsimp; ring))

end Papers.arxiv_2412_14677
