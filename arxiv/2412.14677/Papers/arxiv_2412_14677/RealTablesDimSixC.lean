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
# Real Spinor Data Tables in Dimension $n = 6$, Part C ($Cl_{2,4}, Cl_{1,5}$)

This module formalizes every row (Items 1–7) of the $Cl_{2,4}[\mathbb{H}(4)]$ and
$Cl_{1,5}[\mathbb{H}(4)]$ real spinor data tables in dimension $n = 6$ of Tables VIII–IX
(`spinorTables.tex`, lines 1199–1310) in A. Acus and A. Dargys,
`arXiv:2412.14677v1`, under standard Lean axioms. (The $Cl_{0,6}[\mathbb{R}(8)]$ table is
formalized in `RealTablesDimSixD`.)

## Main declarations

* $Cl_{2,4}[\mathbb{H}(4)]$: `cl24P`, `completeOrthogonalIdempotents_cl24P`, `cl24P₁`,
  `isIdempotentElem_cl24P₁`, `isPrimitiveIdempotent_cl24P₁`, `cl24CornerRingEquiv`,
  `cl24_corner_basis`, `cl24IdealBasis`, `cl24_ideal_span`, `cl24GenMat`, `cl24AlgEquiv`,
  `cl24AlgEquiv_gen`, `cl24Spinor`, `cl24AlgEquiv_spinor`, `cl24Spinor_normSq`.
* $Cl_{1,5}[\mathbb{H}(4)]$: `cl15P`, `completeOrthogonalIdempotents_cl15P`, `cl15P₁`,
  `isIdempotentElem_cl15P₁`, `isPrimitiveIdempotent_cl15P₁`, `cl15CornerRingEquiv`,
  `cl15_corner_basis`, `cl15IdealBasis`, `cl15_ideal_span`, `cl15GenMat`, `cl15AlgEquiv`,
  `cl15AlgEquiv_gen`, `cl15Spinor`, `cl15AlgEquiv_spinor`, `cl15Spinor_normSq`.

## Source correspondence

* `spinorTables.tex` lines 1199–1253 (`Table VIII`): $Cl_{2,4}[\mathbb{H}(4)]$.
* `spinorTables.tex` lines 1258–1310 (`Table IX`): $Cl_{1,5}[\mathbb{H}(4)]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff
open scoped Papers.arxiv_2412_14677

/-! ### Private local helpers for fast finite computations -/

private def bladeSignInt (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1

private lemma realBlade_mul_eq_signInt (p q : ℕ) (s t : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q t =
      (bladeSignInt p q s t : ℝ) • realBlade p q (s ∆ t) := by
  rw [realBlade_mul_realBlade]; congr 1; rw [bladeSignInt, bladeMulSign_def]; push_cast
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, TauCeti.realCliffordWeight_of_lt hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma realBlade_sq_one_of_sign {p q : ℕ} {s : Finset (Fin (p + q))}
    (h : bladeSignInt p q s s = 1) : realBlade p q s * realBlade p q s = 1 := by
  rw [realBlade_mul_eq_signInt, symmDiff_self, Finset.bot_eq_empty, h, Int.cast_one,
    one_smul, realBlade_empty]

private lemma commute_realBlade_of_sign {p q : ℕ} {s t : Finset (Fin (p + q))}
    (h : bladeSignInt p q s t = bladeSignInt p q t s) :
    Commute (realBlade p q s) (realBlade p q t) := by
  rw [Commute, SemiconjBy, realBlade_mul_eq_signInt, realBlade_mul_eq_signInt,
    symmDiff_comm t s, h]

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

private lemma colMat_ext {d : ℕ} {K : Type*} [Zero K] {j : Fin d} {u v : Fin d → K}
    (h : ∀ r : Fin d, u r = v r) : colMat j u = colMat j v :=
  congrArg (colMat j) (funext h)

private lemma sum_colMat_eq_colMat {m d : ℕ} {K : Type*} [AddCommMonoid K]
    (j : Fin d) (u : Fin m → Fin d → K) :
    ∑ i : Fin m, colMat j (u i) = colMat j (fun r ↦ ∑ i : Fin m, u i r) := by
  ext r c
  simp only [Matrix.sum_apply, colMat_apply]
  split_ifs <;> simp

private lemma half_one_add_diag_monoMat_apply {d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    {σ : Fin d → Fin d} (hσ : ∀ t, σ t = t) (c : Fin d → K) (a b : Fin d) :
    ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) K) + monoMat σ c)) a b =
      if a = b then (2⁻¹ : ℝ) • ((1 : K) + c a) else 0 := by
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, monoMat_apply, hσ a,
    eq_comm (a := b)]
  split_ifs <;> simp

private lemma half_one_add_diag_monoMat_mul_apply {d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    {σ₀ σ₁ : Fin d → Fin d} (hσ₀ : ∀ t, σ₀ t = t) (hσ₁ : ∀ t, σ₁ t = t) (c₀ c₁ : Fin d → K)
    (r s : Fin d) :
    (((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) K) + monoMat σ₀ c₀)) *
      ((2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) K) + monoMat σ₁ c₁))) r s =
      if r = s then ((2⁻¹ : ℝ) • ((1 : K) + c₀ r)) * ((2⁻¹ : ℝ) • ((1 : K) + c₁ r)) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [half_one_add_diag_monoMat_apply hσ₀ _ r r, half_one_add_diag_monoMat_apply hσ₁ _ r s]
    simp only [↓reduceIte]; split_ifs <;> simp
  · intro k _ hkr
    rw [half_one_add_diag_monoMat_apply hσ₀ _ r k,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkr, zero_mul]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma monoLift_gen_P₁ {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    {σ : Fin (p + q) → Fin d → Fin d} {c : Fin (p + q) → Fin d → D}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) (k : Fin (p + q)) :
    ρ (realGen p q k * P₁) =
      colMat 0 fun r ↦ if σ k r = 0 then c k r else 0 := by
  rw [map_mul, hgen, hP₁, matE_eq_colMat, monoMat_mul_colMat]
  exact colMat_ext fun r ↦ by simp [Pi.single_apply]

private lemma monoLift_pair_P₁ {p q d : ℕ} [NeZero d] {D : Type*} [Ring D] [Algebra ℝ D]
    (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D)
    {σ : Fin (p + q) → Fin d → Fin d} {c : Fin (p + q) → Fin d → D}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (c k))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b : Fin (p + q)} (hab : a < b) :
    ρ (realBlade p q {a, b} * P₁) =
      colMat 0 fun r ↦ if σ b (σ a r) = 0 then c a r * c b (σ a r) else 0 := by
  rw [realBlade_pair hab, map_mul, map_mul, hgen, hgen, hP₁, matE_eq_colMat, mul_assoc,
    monoMat_mul_colMat, monoMat_mul_colMat]
  exact colMat_ext fun r ↦ by simp [Pi.single_apply]

/-! #### Fast integer-coded quaternion helpers for `Fin 4` (`ℍ[ℝ]`) -/

private abbrev Q4 := ℤ × ℤ × ℤ × ℤ

private def q4 (v : Q4) : ℍ[ℝ] := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

private def q4Mul (a b : Q4) : Q4 :=
  (a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

private def q4Neg (a : Q4) : Q4 := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

private def q4Add (a b : Q4) : Q4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def q4Star (a : Q4) : Q4 := (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

private def q4Smul (w : ℤ) (a : Q4) : Q4 := (w * a.1, w * a.2.1, w * a.2.2.1, w * a.2.2.2)

private lemma q4_zero : q4 (0, 0, 0, 0) = 0 := by ext <;> simp [q4]

private lemma q4_mul (a b : Q4) : q4 a * q4 b = q4 (q4Mul a b) := by
  ext <;> simp [q4, q4Mul] <;> ring

private lemma q4_neg (a : Q4) : -q4 a = q4 (q4Neg a) := by ext <;> simp [q4, q4Neg]

private lemma q4_add (a b : Q4) : q4 a + q4 b = q4 (q4Add a b) := by ext <;> simp [q4, q4Add]

private lemma q4_star (a : Q4) : star (q4 a) = q4 (q4Star a) := by ext <;> simp [q4, q4Star]

private lemma q4_smul (w : ℤ) (a : Q4) : (w : ℝ) • q4 a = q4 (q4Smul w a) := by
  ext <;> simp [q4, q4Smul]

private lemma q4_algebraMap (w : ℤ) :
    algebraMap ℝ ℍ[ℝ] (w : ℝ) = q4 (w, 0, 0, 0) := by
  ext <;> simp [q4]

private lemma q4_one : q4 (1, 0, 0, 0) = 1 := by ext <;> simp [q4]
private lemma q4_neg_one : q4 (-1, 0, 0, 0) = -1 := by ext <;> simp [q4]
private lemma q4_q1 : q4 (0, 1, 0, 0) = quatQ1 := by ext <;> simp [q4, quatQ1_def]
private lemma q4_neg_q1 : q4 (0, -1, 0, 0) = -quatQ1 := by ext <;> simp [q4, quatQ1_def]
private lemma q4_q2 : q4 (0, 0, 1, 0) = quatQ2 := by ext <;> simp [q4, quatQ2_def]
private lemma q4_neg_q2 : q4 (0, 0, -1, 0) = -quatQ2 := by ext <;> simp [q4, quatQ2_def]
private lemma q4_q3 : q4 (0, 0, 0, 1) = quatQ3 := by ext <;> simp [q4, quatQ3_def]
private lemma q4_neg_q3 : q4 (0, 0, 0, -1) = -quatQ3 := by ext <;> simp [q4, quatQ3_def]

private lemma weight_eq_intCast (p q : ℕ) (i : Fin (p + q)) :
    TauCeti.realCliffordWeight p q i = ((if (i : ℕ) < p then (1 : ℤ) else -1 : ℤ) : ℝ) := by
  by_cases hi : (i : ℕ) < p
  · simp [hi, TauCeti.realCliffordWeight_of_lt]
  · simp [hi, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hi)]

private lemma q4_hsq_of_int {p q : ℕ} {σ : Fin (p + q) → Fin 4 → Fin 4}
    {cq : Fin (p + q) → Fin 4 → Q4}
    (h : ∀ i r, q4Mul (cq i r) (cq i (σ i r)) =
      (if (i : ℕ) < p then (1 : ℤ) else -1, 0, 0, 0))
    (i : Fin (p + q)) (r : Fin 4) :
    q4 (cq i r) * q4 (cq i (σ i r)) =
      algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight p q i) := by
  rw [q4_mul, h i r, weight_eq_intCast, q4_algebraMap]

private lemma q4_hanti_of_int {n : ℕ} {σ : Fin n → Fin 4 → Fin 4} {cq : Fin n → Fin 4 → Q4}
    (h : ∀ i j, i ≠ j → ∀ r,
      q4Add (q4Mul (cq i r) (cq j (σ i r))) (q4Mul (cq j r) (cq i (σ j r))) = (0, 0, 0, 0))
    (i j : Fin n) (hij : i ≠ j) (r : Fin 4) :
    q4 (cq i r) * q4 (cq j (σ i r)) + q4 (cq j r) * q4 (cq i (σ j r)) = 0 := by
  rw [q4_mul, q4_mul, q4_add, h i j hij r, q4_zero]

private lemma q4_hadj_of_int {p q : ℕ} {σ : Fin (p + q) → Fin 4 → Fin 4}
    {cq : Fin (p + q) → Fin 4 → Q4}
    (h : ∀ i r, q4Star (cq i (σ i r)) =
      q4Smul (if (i : ℕ) < p then (1 : ℤ) else -1) (cq i r))
    (i : Fin (p + q)) (r : Fin 4) :
    star (q4 (cq i (σ i r))) = TauCeti.realCliffordWeight p q i • q4 (cq i r) := by
  rw [q4_star, h i r, weight_eq_intCast, ← q4_smul]

private lemma sum_fin16_eq {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ i : Fin 16, f i =
      (f 0 + f 1 + f 2 + f 3) + (f 4 + f 5 + f 6 + f 7) +
        (f 8 + f 9 + f 10 + f 11) + (f 12 + f 13 + f 14 + f 15) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 +
    (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) = _
  abel

private def specCol (s : Fin 16 → Fin 4 × Q4) (i : Fin 16) (r : Fin 4) : Q4 :=
  if r = (s i).1 then (s i).2 else (0, 0, 0, 0)

private lemma quat4_eq_basis (a b c d : ℝ) :
    (⟨a, b, c, d⟩ : ℍ[ℝ]) =
      algebraMap ℝ ℍ[ℝ] a + b • quatQ1 + c • quatQ2 + d • quatQ3 := by
  ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

private lemma colMat0_quat4_eq (q0 q1 q2 q3 : ℍ[ℝ]) :
    colMat 0 ![q0, q1, q2, q3] =
      q0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) +
        q1 • matE 1 0 + q2 • matE 2 0 + q3 • matE 3 0 := by
  rw [colMat_eq_sum_matE, Fin.sum_univ_four]; simp [add_assoc]

private lemma quat4_spinor_eq_of_basis {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ]) (S : Fin 16 → RealCl p q)
    (cols : Fin 16 → Fin 4 → ℍ[ℝ]) (hcol : ∀ i : Fin 16, ρ (S i) = colMat 0 (cols i))
    (s : Fin 16 → ℝ) (Ψ : RealCl p q) (hΨ : Ψ = ∑ i : Fin 16, s i • S i) (v : Fin 4 → ℍ[ℝ])
    (hv : ∀ r : Fin 4,
      (∑ i : Fin 16, s i • cols i r).re = (v r).re ∧
        (∑ i : Fin 16, s i • cols i r).imI = (v r).imI ∧
        (∑ i : Fin 16, s i • cols i r).imJ = (v r).imJ ∧
        (∑ i : Fin 16, s i • cols i r).imK = (v r).imK)
    (m : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) (hm : colMat 0 v = m) :
    ρ Ψ = m ∧ ρ Ψ = colMat 0 v := by
  have hcm : ρ Ψ = colMat 0 v := by
    rw [hΨ, map_sum]
    simp_rw [map_smul, hcol, smul_colMat]
    rw [sum_colMat_eq_colMat]
    exact colMat_ext fun r ↦ QuaternionAlgebra.ext (hv r).1 (hv r).2.1 (hv r).2.2.1 (hv r).2.2.2
  exact ⟨hcm.trans hm, hcm⟩

private def q4Dot (a b : Q4) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

private noncomputable def q4DotR (a : Q4) : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q := (a.1 : ℝ) * q.re + (a.2.1 : ℝ) * q.imI +
    (a.2.2.1 : ℝ) * q.imJ + (a.2.2.2 : ℝ) * q.imK
  map_add' x y := by dsimp; ring
  map_smul' r x := by dsimp; ring

private lemma linearIndependent_and_span_quat4_spec {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ]) (hpq : p + q = 6)
    {B : Fin 16 → RealCl p q} {spec : Fin 16 → Fin 4 × Q4}
    (hB : ∀ i : Fin 16, ρ (B i) = colMat 0 (fun r ↦ q4 (specCol spec i r)))
    (hdot : ∀ i j : Fin 16,
      q4Dot (spec i).2 (specCol spec j (spec i).1) = if j = i then 1 else 0)
    {P₁ : RealCl p q} (hP₁ : IsIdempotentElem P₁)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ 2)
    (hmem : ∀ i : Fin 16, B i ∈ (Ideal.span {P₁} : Ideal (RealCl p q))) :
    LinearIndependent ℝ B ∧
      Submodule.span ℝ (Set.range B) =
        (Ideal.span {P₁} : Ideal (RealCl p q)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ B := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have h0 : ρ (∑ j : Fin 16, g j • B j) = 0 := by rw [hg, map_zero]
    simp_rw [map_sum, map_smul, hB, smul_colMat, sum_colMat_eq_colMat] at h0
    have hentry := congrFun (congrFun h0 (spec i).1) 0
    simp only [colMat_apply, ↓reduceIte, Matrix.zero_apply] at hentry
    have hd := congrArg (q4DotR (spec i).2) hentry
    simp only [map_sum, Pi.smul_apply, map_smul, map_zero, smul_eq_mul] at hd
    have hq : ∀ j : Fin 16, g j * q4DotR (spec i).2 (q4 (specCol spec j (spec i).1)) =
        if j = i then g i else 0 := fun j ↦ by
      have hv : q4DotR (spec i).2 (q4 (specCol spec j (spec i).1)) =
          ((if j = i then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        rw [← hdot i j]; simp [q4DotR, q4Dot, q4]
      rw [hv]; split_ifs with hj
      · subst hj; simp
      · simp
    simp_rw [hq] at hd
    simpa using hd
  have hdim : Module.finrank ℝ (Ideal.span {P₁} : Ideal (RealCl p q)) = 16 := by
    simpa [hpq] using finrank_span_realCl_of_scalarTrace (p := p) (q := q) (k := 2) (by omega)
      hP₁ htr
  exact ⟨hli, ideal_span_eq_of_linearIndependent P₁ B hmem hli hdim⟩

private lemma quat4_spinor_normSq_aux {p q : ℕ}
    {σ : Fin (p + q) → Fin 4 → Fin 4} {cq : Fin (p + q) → Fin 4 → Q4}
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, q4Mul (cq i r) (cq i (σ i r)) =
      (if (i : ℕ) < p then (1 : ℤ) else -1, 0, 0, 0))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r,
      q4Add (q4Mul (cq i r) (cq j (σ i r))) (q4Mul (cq j r) (cq i (σ j r))) = (0, 0, 0, 0))
    (hadj_c : ∀ i r, q4Star (cq i (σ i r)) =
      q4Smul (if (i : ℕ) < p then (1 : ℤ) else -1) (cq i r))
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    (hρ : ∀ x, ρ x = monoGenLiftReal σ (fun a r ↦ q4 (cq a r)) hinv
      (q4_hsq_of_int hsq) hcomm (q4_hanti_of_int hanti) x)
    {P₁ Ψ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ 2)
    {v : Fin 4 → ℍ[ℝ]} (hΨ : ρ Ψ = colMat 0 v) {s : Fin 16 → ℝ}
    (hv : ∑ r : Fin 4, star (v r) * v r = algebraMap ℝ ℍ[ℝ] (∑ i : Fin 16, s i ^ 2)) :
    realSpinorNormSq p q Ψ = (4⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  have hadj : ∀ i : Fin (p + q),
      (ρ.toAlgHom (realGen p q i))ᴴ =
        TauCeti.realCliffordWeight p q i • ρ.toAlgHom (realGen p q i) := fun i ↦ by
    change (ρ (realGen p q i))ᴴ = TauCeti.realCliffordWeight p q i • ρ (realGen p q i)
    rw [hρ]
    exact monoGenLiftReal_adj (p := p) (q := q) σ (fun a r ↦ q4 (cq a r)) hinv
      (q4_hsq_of_int hsq) hcomm (q4_hanti_of_int hanti) (q4_hadj_of_int hadj_c) i
  have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace ρ.toAlgHom ρ.injective hadj hP₁ htr
    hΨ hv).1
  rw [hn, show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num]

private lemma quat4_basis_col_of_spec {p q : ℕ}
    (L : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {B : Fin 16 → RealCl p q} {spec : Fin 16 → Fin 4 × Q4}
    (hB : ∀ i, L (B i) = colMat 0 (fun r ↦ q4 (specCol spec i r)))
    (idx : Fin 4 → Fin 16) (sgn : Fin 4 → ℤ) (b : Q4)
    (h : ∀ i r, q4Smul (sgn i) (specCol spec (idx i) r) =
      if r = i then b else (0, 0, 0, 0)) (i : Fin 4) :
    L ((sgn i : ℝ) • B (idx i)) = colMat 0 (Pi.single i (q4 b)) := by
  rw [map_smul, hB (idx i), smul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [Pi.smul_apply, q4_smul, h i r]
  split_ifs with hr
  · subst hr; simp
  · simp [hr, q4_zero]

private noncomputable def quat4_algEquiv_of_spec {p q : ℕ} (hpq : p + q = 6)
    (σ : Fin (p + q) → Fin 4 → Fin 4) (cq : Fin (p + q) → Fin 4 → Q4)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, q4Mul (cq i r) (cq i (σ i r)) =
      (if (i : ℕ) < p then (1 : ℤ) else -1, 0, 0, 0))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r,
      q4Add (q4Mul (cq i r) (cq j (σ i r))) (q4Mul (cq j r) (cq i (σ j r))) = (0, 0, 0, 0))
    (hadj : ∀ i r, q4Star (cq i (σ i r)) =
      q4Smul (if (i : ℕ) < p then (1 : ℤ) else -1) (cq i r))
    {B : Fin 16 → RealCl p q} {spec : Fin 16 → Fin 4 × Q4}
    (hB : ∀ i, monoGenLiftReal σ (fun a r ↦ q4 (cq a r)) hinv (q4_hsq_of_int hsq) hcomm
      (q4_hanti_of_int hanti) (B i) = colMat 0 (fun r ↦ q4 (specCol spec i r)))
    (i0 : Fin 4 → Fin 16) (s0 : Fin 4 → ℤ) (i1 : Fin 4 → Fin 16) (s1 : Fin 4 → ℤ)
    (i2 : Fin 4 → Fin 16) (s2 : Fin 4 → ℤ) (i3 : Fin 4 → Fin 16) (s3 : Fin 4 → ℤ)
    (h0 : ∀ i r, q4Smul (s0 i) (specCol spec (i0 i) r) =
      if r = i then (1, 0, 0, 0) else (0, 0, 0, 0))
    (h1 : ∀ i r, q4Smul (s1 i) (specCol spec (i1 i) r) =
      if r = i then (0, 1, 0, 0) else (0, 0, 0, 0))
    (h2 : ∀ i r, q4Smul (s2 i) (specCol spec (i2 i) r) =
      if r = i then (0, 0, 1, 0) else (0, 0, 0, 0))
    (h3 : ∀ i r, q4Smul (s3 i) (specCol spec (i3 i) r) =
      if r = i then (0, 0, 0, 1) else (0, 0, 0, 0)) :
    RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  monoGenEquivReal 0 σ (fun a r ↦ q4 (cq a r)) hinv (q4_hsq_of_int hsq) hcomm
    (q4_hanti_of_int hanti) (q4_hadj_of_int hadj)
    (by rw [hpq, finrank_quaternion_real]; norm_num)
    (colSpan_of_basis_quat 0 _
      (fun i ↦ (s0 i : ℝ) • B (i0 i)) (fun i ↦ (s1 i : ℝ) • B (i1 i))
      (fun i ↦ (s2 i : ℝ) • B (i2 i)) (fun i ↦ (s3 i : ℝ) • B (i3 i))
      (fun i ↦ by rw [← q4_one]; exact quat4_basis_col_of_spec _ hB i0 s0 _ h0 i)
      (fun i ↦ by rw [← q4_q1]; exact quat4_basis_col_of_spec _ hB i1 s1 _ h1 i)
      (fun i ↦ by rw [← q4_q2]; exact quat4_basis_col_of_spec _ hB i2 s2 _ h2 i)
      (fun i ↦ by rw [← q4_q3]; exact quat4_basis_col_of_spec _ hB i3 s3 _ h3 i))

private lemma quat4_gen_col {p q : ℕ} (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {σ : Fin (p + q) → Fin 4 → Fin 4} {cq : Fin (p + q) → Fin 4 → Q4}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (fun r ↦ q4 (cq k r)))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) (k : Fin (p + q)) {w : Fin 4 → Q4}
    (h : ∀ r : Fin 4, (if σ k r = 0 then cq k r else (0, 0, 0, 0)) = w r) :
    ρ (realGen p q k * P₁) = colMat 0 (fun r ↦ q4 (w r)) := by
  rw [monoLift_gen_P₁ ρ hgen hP₁ k]
  refine colMat_ext fun r ↦ ?_
  rw [← h r]; split_ifs <;> simp [q4_zero]

private lemma quat4_pair_col {p q : ℕ} (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {σ : Fin (p + q) → Fin 4 → Fin 4} {cq : Fin (p + q) → Fin 4 → Q4}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (fun r ↦ q4 (cq k r)))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b : Fin (p + q)} (hab : a < b)
    {w : Fin 4 → Q4}
    (h : ∀ r : Fin 4,
      (if σ b (σ a r) = 0 then q4Mul (cq a r) (cq b (σ a r)) else (0, 0, 0, 0)) = w r) :
    ρ (realBlade p q {a, b} * P₁) = colMat 0 (fun r ↦ q4 (w r)) := by
  rw [monoLift_pair_P₁ ρ hgen hP₁ hab]
  refine colMat_ext fun r ↦ ?_
  rw [← h r]; split_ifs <;> simp [q4_mul, q4_zero]

private lemma quat4_triple_col {p q : ℕ} (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {σ : Fin (p + q) → Fin 4 → Fin 4} {cq : Fin (p + q) → Fin 4 → Q4}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (fun r ↦ q4 (cq k r)))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b m : Fin (p + q)} (hab : a < b)
    (hbm : b < m) {w : Fin 4 → Q4}
    (h : ∀ r : Fin 4,
      (if σ m (σ b (σ a r)) = 0 then q4Mul (cq a r) (q4Mul (cq b (σ a r)) (cq m (σ b (σ a r))))
       else (0, 0, 0, 0)) = w r) :
    ρ (realBlade p q {a, b, m} * P₁) = colMat 0 (fun r ↦ q4 (w r)) := by
  rw [realBlade_triple hab hbm, map_mul, map_mul, map_mul, hgen, hgen, hgen, hP₁,
    matE_eq_colMat, mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
    monoMat_mul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [← h r]; split_ifs with hs <;>
    simp only [Pi.single_apply, hs, ↓reduceIte, mul_one, mul_zero, q4_mul, q4_zero]

private lemma quat4_quad_col {p q : ℕ} (ρ : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {σ : Fin (p + q) → Fin 4 → Fin 4} {cq : Fin (p + q) → Fin 4 → Q4}
    (hgen : ∀ k, ρ (realGen p q k) = monoMat (σ k) (fun r ↦ q4 (cq k r)))
    {P₁ : RealCl p q} (hP₁ : ρ P₁ = matE 0 0) {a b m n : Fin (p + q)}
    (hab : a < b) (hbm : b < m) (hmn : m < n) {w : Fin 4 → Q4}
    (h : ∀ r : Fin 4,
      (if σ n (σ m (σ b (σ a r))) = 0 then
         q4Mul (cq a r) (q4Mul (cq b (σ a r)) (q4Mul (cq m (σ b (σ a r)))
           (cq n (σ m (σ b (σ a r))))))
       else (0, 0, 0, 0)) = w r) :
    ρ (realBlade p q {a, b, m, n} * P₁) = colMat 0 (fun r ↦ q4 (w r)) := by
  rw [realBlade_quad hab hbm hmn, map_mul, map_mul, map_mul, map_mul, hgen, hgen, hgen, hgen,
    hP₁, matE_eq_colMat, mul_assoc, mul_assoc, mul_assoc, monoMat_mul_colMat,
    monoMat_mul_colMat, monoMat_mul_colMat, monoMat_mul_colMat]
  refine colMat_ext fun r ↦ ?_
  rw [← h r]; split_ifs with hs <;>
    simp only [Pi.single_apply, hs, ↓reduceIte, mul_one, mul_zero, q4_mul, q4_zero]

private lemma quat4_neg_col {p q : ℕ} (L : RealCl p q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {x : RealCl p q} {u v : Fin 4 → Q4} (hx : L x = colMat 0 fun r ↦ q4 (u r))
    (h : ∀ r : Fin 4, q4Neg (u r) = v r) :
    L (-x) = colMat 0 fun r ↦ q4 (v r) := by
  rw [map_neg, hx, colMat_neg]
  exact colMat_ext fun r ↦ by rw [Pi.neg_apply, q4_neg, h r]

private lemma quat4_diag_half_mul2 {σ₀ σ₁ : Fin 4 → Fin 4} {c₀ c₁ : Fin 4 → Q4}
    (hσ₀ : ∀ r, σ₀ r = r) (hσ₁ : ∀ r, σ₁ r = r)
    (hdiag : ∀ r : Fin 4,
      q4Mul (q4Add (1, 0, 0, 0) (c₀ r)) (q4Add (1, 0, 0, 0) (c₁ r)) =
        if r = 0 then (4, 0, 0, 0) else (0, 0, 0, 0)) :
    ((2⁻¹ : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + monoMat σ₀ (fun r ↦ q4 (c₀ r)))) *
        ((2⁻¹ : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + monoMat σ₁ (fun r ↦ q4 (c₁ r)))) =
      matE 0 0 := by
  refine Matrix.ext fun r s ↦ ?_
  rw [half_one_add_diag_monoMat_mul_apply hσ₀ hσ₁ _ _ r s]
  split_ifs with hrs
  · subst hrs
    rw [smul_mul_smul_comm, ← q4_one, q4_add, q4_add, q4_mul, hdiag r]
    split_ifs with hr0
    · subst hr0; (apply QuaternionAlgebra.ext <;> simp [q4, matE_apply]); norm_num
    · rw [q4_zero, smul_zero]; symm; rw [matE_apply, ite_eq_right_iff]
      rintro ⟨h, _⟩; exact absurd h.symm hr0
  · symm; rw [matE_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd rfl hrs

private lemma quat4_corner_helper {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ]) {P₁ : RealCl p q}
    (hP₁ : ρ P₁ = matE 0 0) {b : RealCl p q} {u : Fin 4 → Q4}
    (hb : ρ (b * P₁) = colMat 0 (fun r ↦ q4 (u r))) {aq : Q4} {a : ℍ[ℝ]}
    (ha : q4 aq = a) (h : ∀ r : Fin 4, u r = if r = 0 then aq else (0, 0, 0, 0)) :
    P₁ * b * P₁ = b * P₁ ∧
      ρ (P₁ * b * P₁) = a • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) := by
  have hb' : ρ (b * P₁) = colMat 0 (Pi.single 0 a) := by
    rw [hb]; refine colMat_ext fun r ↦ ?_; rw [h r]
    split_ifs with hr
    · subst hr; simp [ha]
    · simp [hr, q4_zero]
  have hcol : colMat 0 (Pi.single (0 : Fin 4) a) =
      a • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) := by
    rw [matE_eq_colMat, smul_colMat]
    exact colMat_ext fun r ↦ by fin_cases r <;> simp
  have hmul : (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) * (a • matE 0 0) = a • matE 0 0 := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, matE_apply]
  have hbp : P₁ * b * P₁ = b * P₁ := by
    apply ρ.injective; rw [mul_assoc, map_mul, hP₁, hb', hcol, hmul]
  exact ⟨hbp, by rw [hbp, hb', hcol]⟩

private lemma colMat_zero_mul_smul_matE00 {d : ℕ} [NeZero d] {D : Type*} [Ring D]
    (u : Fin d → D) (q : D) :
    colMat 0 u * (q • (matE 0 0 : Matrix (Fin d) (Fin d) D)) =
      colMat 0 (fun r ↦ u r * q) := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · by_cases hc : c = 0
    · subst hc; simp [colMat_apply, matE_apply]
    · simp [colMat_apply, matE_apply, hc, Ne.symm hc]
  · intro k _ hk; simp [colMat_apply, hk]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma quat4_right_corner_eq {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {a b c : RealCl p q} {ua uc : Fin 4 → Q4} {qb : Q4} {qval : ℍ[ℝ]}
    (ha : ρ a = colMat 0 (fun r ↦ q4 (ua r)))
    (hb : ρ b = qval • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]))
    (hq : q4 qb = qval)
    (hc : ρ c = colMat 0 (fun r ↦ q4 (uc r)))
    (h : ∀ r : Fin 4, q4Mul (ua r) qb = uc r) :
    a * b = c := by
  apply ρ.injective
  rw [map_mul, ha, hb, hc, ← hq, colMat_zero_mul_smul_matE00]
  exact colMat_ext fun r ↦ by rw [q4_mul, h r]

private lemma quat4_right_corner_neg {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])
    {a b c : RealCl p q} {ua uc : Fin 4 → Q4} {qb : Q4} {qval : ℍ[ℝ]}
    (ha : ρ a = colMat 0 (fun r ↦ q4 (ua r)))
    (hb : ρ b = qval • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]))
    (hq : q4 qb = qval)
    (hc : ρ c = colMat 0 (fun r ↦ q4 (uc r)))
    (h : ∀ r : Fin 4, q4Mul (ua r) qb = q4Neg (uc r)) :
    a * b = -c := by
  apply ρ.injective
  rw [map_mul, map_neg, ha, hb, hc, ← hq, colMat_zero_mul_smul_matE00, colMat_neg]
  exact colMat_ext fun r ↦ by rw [q4_mul, h r, Pi.neg_apply, q4_neg]

private lemma quat4_sum_star_mul_self (a0 b0 c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : ℝ) :
    ∑ r : Fin 4,
        star ((![⟨a0, b0, c0, d0⟩, ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩,
          ⟨a3, b3, c3, d3⟩] : Fin 4 → ℍ[ℝ]) r) *
          (![⟨a0, b0, c0, d0⟩, ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩,
            ⟨a3, b3, c3, d3⟩] : Fin 4 → ℍ[ℝ]) r =
      algebraMap ℝ ℍ[ℝ] (a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 +
        a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + d1 ^ 2 + a2 ^ 2 + b2 ^ 2 + c2 ^ 2 + d2 ^ 2 +
        a3 ^ 2 + b3 ^ 2 + c3 ^ 2 + d3 ^ 2) := by
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_mul_self_quat,
    ← map_add]
  congr 1; ring

private lemma ideal_span_of_four_mul {p q : ℕ} {P₁ a b c d inv : RealCl p q}
    (hinv : inv * (a * P₁) = P₁) :
    (Ideal.span {a * P₁, b * P₁, c * P₁, d * P₁} : Ideal (RealCl p q)) = Ideal.span {P₁} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl) <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hmem : a * P₁ ∈
        (Ideal.span {a * P₁, b * P₁, c * P₁, d * P₁} : Ideal (RealCl p q)) :=
      Ideal.subset_span (Set.mem_insert _ _)
    simpa [hinv] using Ideal.mul_mem_left _ inv hmem

/-! ### Part 1: $Cl_{2,4}[\mathbb{H}(4)]$ (Table VIII Part B) -/

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{2,4}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{23})$. -/
noncomputable def cl24P (ε : Fin 2 → Bool) : RealCl 2 4 :=
  involutionCube ![realGen 2 4 0, realBlade 2 4 {1, 2}] ε

theorem cl24P_def (ε : Fin 2 → Bool) :
    cl24P ε = involutionCube ![realGen 2 4 0, realBlade 2 4 {1, 2}] ε := by rfl

/-- `cl24P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl24P : CompleteOrthogonalIdempotents cl24P := by
  have hcl : cl24P = involutionCube ![realBlade 2 4 {0}, realBlade 2 4 {1, 2}] := by
    funext ε; rw [cl24P_def, realBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (realBlade_sq_one_of_sign (p := 2) (q := 4) (s := {0}) (by decide))
    (realBlade_sq_one_of_sign (p := 2) (q := 4) (s := {1, 2}) (by decide))
    (commute_realBlade_of_sign (p := 2) (q := 4) (s := {0}) (t := {1, 2}) (by decide))

/-- Primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{23})$ of
$Cl_{2,4}$. -/
noncomputable def cl24P₁ : RealCl 2 4 := cl24P ![true, true]

theorem cl24P₁_def : cl24P₁ = cl24P ![true, true] := by rfl

theorem isIdempotentElem_cl24P₁ : IsIdempotentElem cl24P₁ :=
  completeOrthogonalIdempotents_cl24P.idem _

private def cl24Sigma : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 3, 0, 1], ![2, 3, 0, 1]]

private def cl24CoeffQ4 : Fin 6 → Fin 4 → Q4 :=
  ![![(1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0)],
    ![(1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0)],
    ![(-1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0)],
    ![(-1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0)],
    ![(0, -1, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0), (0, 1, 0, 0)],
    ![(0, 0, -1, 0), (0, 0, 1, 0), (0, 0, -1, 0), (0, 0, 1, 0)]]

/-- Row 4 quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$Cl_{2,4}$. -/
def cl24GenMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  fun i ↦ monoMat (cl24Sigma i) (fun r ↦ q4 (cl24CoeffQ4 i r))

theorem cl24GenMat_def :
    cl24GenMat = ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1],
      monoMat ![1, 0, 3, 2] ![1, 1, 1, 1], monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1],
      monoMat ![2, 3, 0, 1] ![-1, 1, 1, -1],
      monoMat ![2, 3, 0, 1] ![-quatQ1, quatQ1, -quatQ1, quatQ1],
      monoMat ![2, 3, 0, 1] ![-quatQ2, quatQ2, -quatQ2, quatQ2]] := by
  funext i; fin_cases i <;>
    · dsimp [cl24GenMat, cl24Sigma]; congr 1; funext r; fin_cases r <;>
        · dsimp [cl24CoeffQ4]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            q4_one, q4_neg_one, q4_q1, q4_neg_q1, q4_q2, q4_neg_q2]

private noncomputable def cl24Lift : RealCl 2 4 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  monoGenLiftReal cl24Sigma (fun i r ↦ q4 (cl24CoeffQ4 i r)) (by decide)
    (q4_hsq_of_int (p := 2) (q := 4) (by decide)) (by decide) (q4_hanti_of_int (by decide))

private lemma cl24Lift_gen (i : Fin 6) : cl24Lift (realGen 2 4 i) = cl24GenMat i :=
  monoGenLiftReal_gen (p := 2) (q := 4) cl24Sigma (fun i r ↦ q4 (cl24CoeffQ4 i r)) _ _ _ _ i

private lemma cl24Lift_cl24P₁ : cl24Lift cl24P₁ = matE 0 0 := by
  rw [cl24P₁_def, cl24P_def, involutionCube_two_eq, involutionFactor_true, involutionFactor_true,
    realBlade_pair (by decide : (1 : Fin 6) < 2)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_mul, cl24Lift_gen 0,
    cl24Lift_gen 1, cl24Lift_gen 2]
  simp only [cl24GenMat, monoMat_mul_monoMat, q4_mul]
  exact quat4_diag_half_mul2 (by decide) (by decide) (by decide)

/-- Row 3/Row 5 real 16-element basis of the minimal left ideal $Cl_{2,4} P_1$. -/
noncomputable def cl24IdealBasis : Fin 16 → RealCl 2 4 :=
  ![cl24P₁, realBlade 2 4 {3, 4} * cl24P₁, realBlade 2 4 {3, 5} * cl24P₁,
    realBlade 2 4 {4, 5} * cl24P₁, realGen 2 4 1 * cl24P₁, realBlade 2 4 {1, 3, 4} * cl24P₁,
    realBlade 2 4 {1, 3, 5} * cl24P₁, realBlade 2 4 {1, 4, 5} * cl24P₁,
    realGen 2 4 3 * cl24P₁, realGen 2 4 4 * cl24P₁, realGen 2 4 5 * cl24P₁,
    realBlade 2 4 {3, 4, 5} * cl24P₁, realBlade 2 4 {1, 3} * cl24P₁,
    realBlade 2 4 {1, 4} * cl24P₁, realBlade 2 4 {1, 5} * cl24P₁,
    realBlade 2 4 {1, 3, 4, 5} * cl24P₁]

theorem cl24IdealBasis_def :
    cl24IdealBasis =
      ![cl24P₁, realBlade 2 4 {3, 4} * cl24P₁, realBlade 2 4 {3, 5} * cl24P₁,
        realBlade 2 4 {4, 5} * cl24P₁, realGen 2 4 1 * cl24P₁,
        realBlade 2 4 {1, 3, 4} * cl24P₁, realBlade 2 4 {1, 3, 5} * cl24P₁,
        realBlade 2 4 {1, 4, 5} * cl24P₁, realGen 2 4 3 * cl24P₁, realGen 2 4 4 * cl24P₁,
        realGen 2 4 5 * cl24P₁, realBlade 2 4 {3, 4, 5} * cl24P₁,
        realBlade 2 4 {1, 3} * cl24P₁, realBlade 2 4 {1, 4} * cl24P₁,
        realBlade 2 4 {1, 5} * cl24P₁, realBlade 2 4 {1, 3, 4, 5} * cl24P₁] := by rfl

private def cl24ColSpec : Fin 16 → Fin 4 × Q4 :=
  ![(0, (1, 0, 0, 0)), (0, (0, 1, 0, 0)), (0, (0, 0, 1, 0)), (0, (0, 0, 0, 1)),
    (1, (1, 0, 0, 0)), (1, (0, 1, 0, 0)), (1, (0, 0, 1, 0)), (1, (0, 0, 0, 1)),
    (2, (1, 0, 0, 0)), (2, (0, -1, 0, 0)), (2, (0, 0, -1, 0)), (2, (0, 0, 0, 1)),
    (3, (1, 0, 0, 0)), (3, (0, -1, 0, 0)), (3, (0, 0, -1, 0)), (3, (0, 0, 0, 1))]

private lemma cl24Lift_idealBasis (i : Fin 16) :
    cl24Lift (cl24IdealBasis i) = colMat 0 (fun r ↦ q4 (specCol cl24ColSpec i r)) := by
  have hg := quat4_gen_col cl24Lift cl24Lift_gen cl24Lift_cl24P₁
  have hp := fun {a b} ↦ quat4_pair_col cl24Lift cl24Lift_gen cl24Lift_cl24P₁ (a := a) (b := b)
  have ht := fun {a b m} ↦
    quat4_triple_col cl24Lift cl24Lift_gen cl24Lift_cl24P₁ (a := a) (b := b) (m := m)
  fin_cases i <;> dsimp [cl24IdealBasis]
  · rw [cl24Lift_cl24P₁, matE_eq_colMat]
    exact colMat_ext fun r ↦ by fin_cases r <;> simp [specCol, cl24ColSpec, q4_one, q4_zero]
  · exact hp (by decide) (by decide)
  · exact hp (by decide) (by decide)
  · exact hp (by decide) (by decide)
  · exact hg 1 (by decide)
  · exact ht (by decide) (by decide) (by decide)
  · exact ht (by decide) (by decide) (by decide)
  · exact ht (by decide) (by decide) (by decide)
  · exact hg 3 (by decide)
  · exact hg 4 (by decide)
  · exact hg 5 (by decide)
  · exact ht (by decide) (by decide) (by decide)
  · exact hp (by decide) (by decide)
  · exact hp (by decide) (by decide)
  · exact hp (by decide) (by decide)
  · exact quat4_quad_col cl24Lift cl24Lift_gen cl24Lift_cl24P₁
      (by decide) (by decide) (by decide) (by decide)

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{2,4} \simeq_{\mathbb{R}} M_4(\mathbb{H})$. -/
noncomputable def cl24AlgEquiv : RealCl 2 4 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  quat4_algEquiv_of_spec rfl cl24Sigma cl24CoeffQ4 (by decide) (by decide) (by decide) (by decide)
    (by decide) cl24Lift_idealBasis ![0, 4, 8, 12] ![1, 1, 1, 1] ![1, 5, 9, 13] ![1, 1, -1, -1]
    ![2, 6, 10, 14] ![1, 1, -1, -1] ![3, 7, 11, 15] ![1, 1, 1, 1] (by decide) (by decide)
    (by decide) (by decide)

private lemma cl24AlgEquiv_apply_eq (x : RealCl 2 4) : cl24AlgEquiv x = cl24Lift x :=
  monoGenEquivReal_apply 0 _ _ _ _ _ _ _ _ _ x

@[simp]
theorem cl24AlgEquiv_cl24P₁ : cl24AlgEquiv cl24P₁ = matE 0 0 := by
  rw [cl24AlgEquiv_apply_eq, cl24Lift_cl24P₁]

/-- Row 4 quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$Cl_{2,4}$. -/
theorem cl24AlgEquiv_gen :
    (∀ i : Fin 6, cl24AlgEquiv (realGen 2 4 i) = cl24GenMat i) ∧
      cl24AlgEquiv (realGen 2 4 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      cl24AlgEquiv (realGen 2 4 1) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 0 + matE 2 3 + matE 3 2 ∧
      cl24AlgEquiv (realGen 2 4 2) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 0 - matE 2 3 + matE 3 2 ∧
      cl24AlgEquiv (realGen 2 4 3) =
        -(matE 0 2 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 3 + matE 2 0 - matE 3 1 ∧
      cl24AlgEquiv (realGen 2 4 4) =
        quatQ1 • (-(matE 0 2 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 3 - matE 2 0 + matE 3 1) ∧
      cl24AlgEquiv (realGen 2 4 5) =
        quatQ2 • (-(matE 0 2 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 3 - matE 2 0 +
          matE 3 1) := by
  refine ⟨fun i ↦ by rw [cl24AlgEquiv_apply_eq, cl24Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [cl24AlgEquiv_apply_eq, cl24Lift_gen, cl24GenMat, monoMat_eq_sum_matE, Fin.sum_univ_four]
    simp [cl24Sigma, cl24CoeffQ4, q4_one, q4_neg_one, q4_q1, q4_neg_q1, q4_q2, q4_neg_q2,
      smul_add, smul_neg, sub_eq_add_neg]

/-- `cl24P₁` is a primitive idempotent in $Cl_{2,4}$. -/
theorem isPrimitiveIdempotent_cl24P₁ : TauCeti.IsPrimitiveIdempotent cl24P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl24AlgEquiv cl24AlgEquiv_cl24P₁

/-- Row 2 ring isomorphism $P_1 Cl_{2,4} P_1 \simeq \mathbb{H}$. -/
noncomputable def cl24CornerRingEquiv : isIdempotentElem_cl24P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapMatE 0 cl24AlgEquiv.toRingEquiv isIdempotentElem_cl24P₁
    cl24AlgEquiv_cl24P₁

@[simp]
theorem cl24CornerRingEquiv_apply (x : isIdempotentElem_cl24P₁.Corner) :
    cl24CornerRingEquiv x = cl24AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl24AlgEquiv.toRingEquiv isIdempotentElem_cl24P₁
    cl24AlgEquiv_cl24P₁ x

/-- Row 2 two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_{45} P_1,
P_1 \mathbf{e}_{46} P_1, P_1 \mathbf{e}_{56} P_1\}$ mapping to
$\{E_{11}, q_1 E_{11}, q_2 E_{11}, q_3 E_{11}\}$. -/
theorem cl24_corner_basis :
    cl24P₁ * 1 * cl24P₁ = cl24P₁ ∧
      cl24P₁ * realBlade 2 4 {3, 4} * cl24P₁ = realBlade 2 4 {3, 4} * cl24P₁ ∧
      cl24P₁ * realBlade 2 4 {3, 5} * cl24P₁ = realBlade 2 4 {3, 5} * cl24P₁ ∧
      cl24P₁ * realBlade 2 4 {4, 5} * cl24P₁ = realBlade 2 4 {4, 5} * cl24P₁ ∧
      cl24AlgEquiv (cl24P₁ * 1 * cl24P₁) =
        (1 : ℍ[ℝ]) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl24AlgEquiv (cl24P₁ * realBlade 2 4 {3, 4} * cl24P₁) =
        quatQ1 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl24AlgEquiv (cl24P₁ * realBlade 2 4 {3, 5} * cl24P₁) =
        quatQ2 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl24AlgEquiv (cl24P₁ * realBlade 2 4 {4, 5} * cl24P₁) =
        quatQ3 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) := by
  have h1 : cl24P₁ * 1 * cl24P₁ = cl24P₁ := by rw [mul_one, isIdempotentElem_cl24P₁.eq]
  have c45 := quat4_corner_helper cl24AlgEquiv cl24AlgEquiv_cl24P₁
    (by rw [cl24AlgEquiv_apply_eq]; exact cl24Lift_idealBasis 1) q4_q1 (by decide)
  have c46 := quat4_corner_helper cl24AlgEquiv cl24AlgEquiv_cl24P₁
    (by rw [cl24AlgEquiv_apply_eq]; exact cl24Lift_idealBasis 2) q4_q2 (by decide)
  have c56 := quat4_corner_helper cl24AlgEquiv cl24AlgEquiv_cl24P₁
    (by rw [cl24AlgEquiv_apply_eq]; exact cl24Lift_idealBasis 3) q4_q3 (by decide)
  exact ⟨h1, c45.1, c46.1, c56.1, by rw [h1, one_smul, cl24AlgEquiv_cl24P₁],
    c45.2, c46.2, c56.2⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{2,4} P_1$. -/
noncomputable def cl24Spinor (s : Fin 16 → ℝ) : RealCl 2 4 :=
  (s 0 • 1 + s 1 • realBlade 2 4 {3, 4} + s 2 • realBlade 2 4 {3, 5} +
      s 3 • realBlade 2 4 {4, 5} + s 4 • realGen 2 4 1 + s 5 • realBlade 2 4 {1, 3, 4} +
      s 6 • realBlade 2 4 {1, 3, 5} + s 7 • realBlade 2 4 {1, 4, 5} + s 8 • realGen 2 4 3 +
      s 9 • realGen 2 4 4 + s 10 • realGen 2 4 5 + s 11 • realBlade 2 4 {3, 4, 5} +
      s 12 • realBlade 2 4 {1, 3} + s 13 • realBlade 2 4 {1, 4} + s 14 • realBlade 2 4 {1, 5} +
      s 15 • realBlade 2 4 {1, 3, 4, 5}) * cl24P₁

theorem cl24Spinor_def (s : Fin 16 → ℝ) :
    cl24Spinor s =
      (s 0 • 1 + s 1 • realBlade 2 4 {3, 4} + s 2 • realBlade 2 4 {3, 5} +
          s 3 • realBlade 2 4 {4, 5} + s 4 • realGen 2 4 1 + s 5 • realBlade 2 4 {1, 3, 4} +
          s 6 • realBlade 2 4 {1, 3, 5} + s 7 • realBlade 2 4 {1, 4, 5} + s 8 • realGen 2 4 3 +
          s 9 • realGen 2 4 4 + s 10 • realGen 2 4 5 + s 11 • realBlade 2 4 {3, 4, 5} +
          s 12 • realBlade 2 4 {1, 3} + s 13 • realBlade 2 4 {1, 4} +
          s 14 • realBlade 2 4 {1, 5} + s 15 • realBlade 2 4 {1, 3, 4, 5}) * cl24P₁ := by rfl

private lemma cl24Spinor_eq_sum (s : Fin 16 → ℝ) :
    cl24Spinor s = ∑ i : Fin 16, s i • cl24IdealBasis i := by
  rw [cl24Spinor_def, sum_fin16_eq]
  simp only [cl24IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_mul, smul_mul_assoc, one_mul, add_assoc]

/-- Row 6 quaternionic $4 \times 4$ matrix representation $\hat{\Psi}$ of `cl24Spinor s`. -/
theorem cl24AlgEquiv_spinor (s : Fin 16 → ℝ) :
    cl24AlgEquiv (cl24Spinor s) =
        (algebraMap ℝ ℍ[ℝ] (s 0) + s 1 • quatQ1 + s 2 • quatQ2 + s 3 • quatQ3) •
            (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) +
          (algebraMap ℝ ℍ[ℝ] (s 4) + s 5 • quatQ1 + s 6 • quatQ2 + s 7 • quatQ3) • matE 1 0 +
          (algebraMap ℝ ℍ[ℝ] (s 8) - s 9 • quatQ1 - s 10 • quatQ2 + s 11 • quatQ3) • matE 2 0 +
          (algebraMap ℝ ℍ[ℝ] (s 12) - s 13 • quatQ1 - s 14 • quatQ2 + s 15 • quatQ3) •
            matE 3 0 ∧
      cl24AlgEquiv (cl24Spinor s) =
        colMat 0 ![⟨s 0, s 1, s 2, s 3⟩, ⟨s 4, s 5, s 6, s 7⟩,
          ⟨s 8, -s 9, -s 10, s 11⟩, ⟨s 12, -s 13, -s 14, s 15⟩] := by
  refine quat4_spinor_eq_of_basis cl24AlgEquiv cl24IdealBasis
    (fun i r ↦ q4 (specCol cl24ColSpec i r))
    (fun i ↦ by rw [cl24AlgEquiv_apply_eq, cl24Lift_idealBasis]) s (cl24Spinor s)
    (cl24Spinor_eq_sum s) _ (fun r ↦ by
      fin_cases r <;> rw [sum_fin16_eq] <;> simp [specCol, cl24ColSpec, q4]) _ ?_
  rw [colMat0_quat4_eq]
  simp only [quat4_eq_basis, neg_smul, sub_eq_add_neg, add_assoc]

private lemma cl24_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 4) cl24P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl24P₁_def, cl24P_def, ← realBlade_singleton]
  exact scalarTrace_involutionCube_two_tt (by decide) (by decide) (by decide)

/-- Row 3: `cl24IdealBasis` is an $\mathbb{R}$-basis of $Cl_{2,4} P_1$, generated over the
corner $\mathbb{H}$ by $\{P_1, \mathbf{e}_2 P_1, \mathbf{e}_4 P_1, \mathbf{e}_{24} P_1\}$. -/
theorem cl24_ideal_span :
    LinearIndependent ℝ cl24IdealBasis ∧
      Submodule.span ℝ (Set.range cl24IdealBasis) =
        (Ideal.span {cl24P₁} : Ideal (RealCl 2 4)).restrictScalars ℝ ∧
      (Ideal.span {cl24P₁, realGen 2 4 1 * cl24P₁, realGen 2 4 3 * cl24P₁,
        realBlade 2 4 {1, 3} * cl24P₁} : Ideal (RealCl 2 4)) = Ideal.span {cl24P₁} ∧
      (cl24P₁ * (cl24P₁ * realBlade 2 4 {3, 4} * cl24P₁) = realBlade 2 4 {3, 4} * cl24P₁ ∧
       cl24P₁ * (cl24P₁ * realBlade 2 4 {3, 5} * cl24P₁) = realBlade 2 4 {3, 5} * cl24P₁ ∧
       cl24P₁ * (cl24P₁ * realBlade 2 4 {4, 5} * cl24P₁) = realBlade 2 4 {4, 5} * cl24P₁ ∧
       (realGen 2 4 1 * cl24P₁) * (cl24P₁ * realBlade 2 4 {3, 4} * cl24P₁) =
         realBlade 2 4 {1, 3, 4} * cl24P₁ ∧
       (realGen 2 4 1 * cl24P₁) * (cl24P₁ * realBlade 2 4 {3, 5} * cl24P₁) =
         realBlade 2 4 {1, 3, 5} * cl24P₁ ∧
       (realGen 2 4 1 * cl24P₁) * (cl24P₁ * realBlade 2 4 {4, 5} * cl24P₁) =
         realBlade 2 4 {1, 4, 5} * cl24P₁ ∧
       (realGen 2 4 3 * cl24P₁) * (cl24P₁ * realBlade 2 4 {3, 4} * cl24P₁) =
         -(realGen 2 4 4 * cl24P₁) ∧
       (realGen 2 4 3 * cl24P₁) * (cl24P₁ * realBlade 2 4 {3, 5} * cl24P₁) =
         -(realGen 2 4 5 * cl24P₁) ∧
       (realGen 2 4 3 * cl24P₁) * (cl24P₁ * realBlade 2 4 {4, 5} * cl24P₁) =
         realBlade 2 4 {3, 4, 5} * cl24P₁ ∧
       (realBlade 2 4 {1, 3} * cl24P₁) * (cl24P₁ * realBlade 2 4 {3, 4} * cl24P₁) =
         -(realBlade 2 4 {1, 4} * cl24P₁) ∧
       (realBlade 2 4 {1, 3} * cl24P₁) * (cl24P₁ * realBlade 2 4 {3, 5} * cl24P₁) =
         -(realBlade 2 4 {1, 5} * cl24P₁) ∧
       (realBlade 2 4 {1, 3} * cl24P₁) * (cl24P₁ * realBlade 2 4 {4, 5} * cl24P₁) =
         realBlade 2 4 {1, 3, 4, 5} * cl24P₁) := by
  have hmem : ∀ i : Fin 16, cl24IdealBasis i ∈ (Ideal.span {cl24P₁} : Ideal (RealCl 2 4)) := by
    intro i; fin_cases i <;> dsimp [cl24IdealBasis]
    · exact Ideal.subset_span rfl
    all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hL : ∀ i, cl24AlgEquiv (cl24IdealBasis i) =
      colMat 0 (fun r ↦ q4 (specCol cl24ColSpec i r)) :=
    fun i ↦ by rw [cl24AlgEquiv_apply_eq]; exact cl24Lift_idealBasis i
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_quat4_spec cl24AlgEquiv rfl hL (by decide)
    isIdempotentElem_cl24P₁ cl24_scalarTrace_P₁ hmem
  have hspan3 : (Ideal.span {cl24P₁, realGen 2 4 1 * cl24P₁, realGen 2 4 3 * cl24P₁,
      realBlade 2 4 {1, 3} * cl24P₁} : Ideal (RealCl 2 4)) = Ideal.span {cl24P₁} := by
    simpa using ideal_span_of_four_mul (P₁ := cl24P₁) (a := 1) (b := realGen 2 4 1)
      (c := realGen 2 4 3) (d := realBlade 2 4 {1, 3}) (inv := 1) (by rw [one_mul, one_mul])
  have cb45 := cl24_corner_basis.2.2.2.2.2.1
  have cb46 := cl24_corner_basis.2.2.2.2.2.2.1
  have cb56 := cl24_corner_basis.2.2.2.2.2.2.2
  refine ⟨hli, hsp, hspan3,
    quat4_right_corner_eq cl24AlgEquiv (hL 0) cb45 q4_q1 (hL 1) (by decide),
    quat4_right_corner_eq cl24AlgEquiv (hL 0) cb46 q4_q2 (hL 2) (by decide),
    quat4_right_corner_eq cl24AlgEquiv (hL 0) cb56 q4_q3 (hL 3) (by decide),
    quat4_right_corner_eq cl24AlgEquiv (hL 4) cb45 q4_q1 (hL 5) (by decide),
    quat4_right_corner_eq cl24AlgEquiv (hL 4) cb46 q4_q2 (hL 6) (by decide),
    quat4_right_corner_eq cl24AlgEquiv (hL 4) cb56 q4_q3 (hL 7) (by decide),
    quat4_right_corner_neg cl24AlgEquiv (hL 8) cb45 q4_q1 (hL 9) (by decide),
    quat4_right_corner_neg cl24AlgEquiv (hL 8) cb46 q4_q2 (hL 10) (by decide),
    quat4_right_corner_eq cl24AlgEquiv (hL 8) cb56 q4_q3 (hL 11) (by decide),
    quat4_right_corner_neg cl24AlgEquiv (hL 12) cb45 q4_q1 (hL 13) (by decide),
    quat4_right_corner_neg cl24AlgEquiv (hL 12) cb46 q4_q2 (hL 14) (by decide),
    quat4_right_corner_eq cl24AlgEquiv (hL 12) cb56 q4_q3 (hL 15) (by decide)⟩

/-- Row 7 squared spinor norm in $Cl_{2,4}$:
$-\langle \mathbf{e}_{12} \cliffordconjugate{\Psi} \mathbf{e}_{12} \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^{16} s_i^2$. -/
theorem cl24Spinor_normSq (s : Fin 16 → ℝ) :
    realSpinorNormSq 2 4 (cl24Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 4)
          (realBlade 2 4 {0, 1} * star (cl24Spinor s) * realBlade 2 4 {0, 1} *
            cl24Spinor s) ∧
      realSpinorNormSq 2 4 (cl24Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_star (p := 2) (q := 4) (by decide) (cl24Spinor s)
    rw [posIndexFinset_two, show 2 * (2 - 1) / 2 = 1 by norm_num, pow_one, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · refine quat4_spinor_normSq_aux (by decide) (by decide) (by decide) (by decide) (by decide)
      cl24AlgEquiv cl24AlgEquiv_apply_eq cl24AlgEquiv_cl24P₁ cl24_scalarTrace_P₁
      (cl24AlgEquiv_spinor s).2 ?_
    rw [quat4_sum_star_mul_self, sum_fin16_eq]; congr 1; ring

/-! ### Part 2: $Cl_{1,5}[\mathbb{H}(4)]$ (Table IX Part A) -/

private lemma q4Neg_neg (a : Q4) : q4Neg (q4Neg a) = a := by
  rcases a with ⟨a, b, c, d⟩; simp [q4Neg]

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{1,5}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{2345})$. -/
noncomputable def cl15P (ε : Fin 2 → Bool) : RealCl 1 5 :=
  involutionCube ![realGen 1 5 0, realBlade 1 5 {1, 2, 3, 4}] ε

theorem cl15P_def (ε : Fin 2 → Bool) :
    cl15P ε = involutionCube ![realGen 1 5 0, realBlade 1 5 {1, 2, 3, 4}] ε := by rfl

/-- `cl15P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl15P : CompleteOrthogonalIdempotents cl15P := by
  have hcl : cl15P = involutionCube ![realBlade 1 5 {0}, realBlade 1 5 {1, 2, 3, 4}] := by
    funext ε; rw [cl15P_def, realBlade_singleton]
  rw [hcl]
  exact completeOrthogonalIdempotents_two
    (realBlade_sq_one_of_sign (p := 1) (q := 5) (s := {0}) (by decide))
    (realBlade_sq_one_of_sign (p := 1) (q := 5) (s := {1, 2, 3, 4}) (by decide))
    (commute_realBlade_of_sign (p := 1) (q := 5) (s := {0}) (t := {1, 2, 3, 4}) (by decide))

/-- Primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{2345})$ of
$Cl_{1,5}$. -/
noncomputable def cl15P₁ : RealCl 1 5 := cl15P ![true, true]

theorem cl15P₁_def : cl15P₁ = cl15P ![true, true] := by rfl

theorem isIdempotentElem_cl15P₁ : IsIdempotentElem cl15P₁ :=
  completeOrthogonalIdempotents_cl15P.idem _

private def cl15Sigma : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 3, 2], ![1, 0, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1]]

private def cl15CoeffQ4 : Fin 6 → Fin 4 → Q4 :=
  ![![(1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0)],
    ![(1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0)],
    ![(0, -1, 0, 0), (0, -1, 0, 0), (0, -1, 0, 0), (0, -1, 0, 0)],
    ![(0, 0, -1, 0), (0, 0, -1, 0), (0, 0, -1, 0), (0, 0, -1, 0)],
    ![(0, 0, 0, -1), (0, 0, 0, -1), (0, 0, 0, -1), (0, 0, 0, -1)],
    ![(-1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0)]]

/-- Row 4 quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$Cl_{1,5}$. -/
def cl15GenMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  fun i ↦ monoMat (cl15Sigma i) (fun r ↦ q4 (cl15CoeffQ4 i r))

theorem cl15GenMat_def :
    cl15GenMat = ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1],
      monoMat ![1, 0, 3, 2] ![1, -1, 1, -1],
      monoMat ![1, 0, 3, 2] ![-quatQ1, -quatQ1, -quatQ1, -quatQ1],
      monoMat ![1, 0, 3, 2] ![-quatQ2, -quatQ2, -quatQ2, -quatQ2],
      monoMat ![1, 0, 3, 2] ![-quatQ3, -quatQ3, -quatQ3, -quatQ3],
      monoMat ![2, 3, 0, 1] ![-1, 1, 1, -1]] := by
  funext i; fin_cases i <;>
    · dsimp [cl15GenMat, cl15Sigma]; congr 1; funext r; fin_cases r <;>
        · dsimp [cl15CoeffQ4]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            q4_one, q4_neg_one, q4_neg_q1, q4_neg_q2, q4_neg_q3]

private noncomputable def cl15Lift : RealCl 1 5 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  monoGenLiftReal cl15Sigma (fun i r ↦ q4 (cl15CoeffQ4 i r)) (by decide)
    (q4_hsq_of_int (p := 1) (q := 5) (by decide)) (by decide) (q4_hanti_of_int (by decide))

private lemma cl15Lift_gen (i : Fin 6) : cl15Lift (realGen 1 5 i) = cl15GenMat i :=
  monoGenLiftReal_gen (p := 1) (q := 5) cl15Sigma (fun i r ↦ q4 (cl15CoeffQ4 i r)) _ _ _ _ i

private lemma cl15Lift_cl15P₁ : cl15Lift cl15P₁ = matE 0 0 := by
  rw [cl15P₁_def, cl15P_def, involutionCube_two_eq, involutionFactor_true, involutionFactor_true,
    realBlade_quad (by decide : (1 : Fin 6) < 2) (by decide) (by decide)]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, map_mul, map_mul, map_mul,
    cl15Lift_gen 0, cl15Lift_gen 1, cl15Lift_gen 2, cl15Lift_gen 3, cl15Lift_gen 4]
  simp only [cl15GenMat, monoMat_mul_monoMat, q4_mul]
  exact quat4_diag_half_mul2 (by decide) (by decide) (by decide)

/-- Row 3/Row 5 real 16-element basis of the minimal left ideal $Cl_{1,5} P_1$. -/
noncomputable def cl15IdealBasis : Fin 16 → RealCl 1 5 :=
  ![-cl15P₁, -(realBlade 1 5 {1, 2} * cl15P₁), realBlade 1 5 {1, 3} * cl15P₁,
    realBlade 1 5 {1, 4} * cl15P₁, -(realGen 1 5 1 * cl15P₁), realGen 1 5 2 * cl15P₁,
    -(realGen 1 5 3 * cl15P₁), realGen 1 5 4 * cl15P₁, -(realGen 1 5 5 * cl15P₁),
    -(realBlade 1 5 {1, 2, 5} * cl15P₁), realBlade 1 5 {1, 3, 5} * cl15P₁,
    realBlade 1 5 {1, 4, 5} * cl15P₁, -(realBlade 1 5 {1, 5} * cl15P₁),
    realBlade 1 5 {2, 5} * cl15P₁, -(realBlade 1 5 {3, 5} * cl15P₁),
    realBlade 1 5 {4, 5} * cl15P₁]

theorem cl15IdealBasis_def :
    cl15IdealBasis =
      ![-cl15P₁, -(realBlade 1 5 {1, 2} * cl15P₁), realBlade 1 5 {1, 3} * cl15P₁,
        realBlade 1 5 {1, 4} * cl15P₁, -(realGen 1 5 1 * cl15P₁), realGen 1 5 2 * cl15P₁,
        -(realGen 1 5 3 * cl15P₁), realGen 1 5 4 * cl15P₁, -(realGen 1 5 5 * cl15P₁),
        -(realBlade 1 5 {1, 2, 5} * cl15P₁), realBlade 1 5 {1, 3, 5} * cl15P₁,
        realBlade 1 5 {1, 4, 5} * cl15P₁, -(realBlade 1 5 {1, 5} * cl15P₁),
        realBlade 1 5 {2, 5} * cl15P₁, -(realBlade 1 5 {3, 5} * cl15P₁),
        realBlade 1 5 {4, 5} * cl15P₁] := by rfl

private def cl15ColSpec : Fin 16 → Fin 4 × Q4 :=
  ![(0, (-1, 0, 0, 0)), (0, (0, 1, 0, 0)), (0, (0, 0, -1, 0)), (0, (0, 0, 0, -1)),
    (1, (1, 0, 0, 0)), (1, (0, -1, 0, 0)), (1, (0, 0, 1, 0)), (1, (0, 0, 0, -1)),
    (2, (-1, 0, 0, 0)), (2, (0, 1, 0, 0)), (2, (0, 0, -1, 0)), (2, (0, 0, 0, -1)),
    (3, (1, 0, 0, 0)), (3, (0, -1, 0, 0)), (3, (0, 0, 1, 0)), (3, (0, 0, 0, -1))]

private lemma cl15Lift_idealBasis (i : Fin 16) :
    cl15Lift (cl15IdealBasis i) = colMat 0 (fun r ↦ q4 (specCol cl15ColSpec i r)) := by
  have hg := quat4_gen_col cl15Lift cl15Lift_gen cl15Lift_cl15P₁
  have hp := fun {a b} ↦ quat4_pair_col cl15Lift cl15Lift_gen cl15Lift_cl15P₁ (a := a) (b := b)
  have ht := fun {a b m} ↦
    quat4_triple_col cl15Lift cl15Lift_gen cl15Lift_cl15P₁ (a := a) (b := b) (m := m)
  have hn := fun (k : Fin 16) {x : RealCl 1 5}
      (hx : cl15Lift x = colMat 0 fun r ↦ q4 (q4Neg (specCol cl15ColSpec k r))) ↦
    quat4_neg_col cl15Lift hx fun r ↦ q4Neg_neg (specCol cl15ColSpec k r)
  fin_cases i <;> dsimp [cl15IdealBasis]
  · rw [map_neg, cl15Lift_cl15P₁, matE_eq_colMat, colMat_neg]
    exact colMat_ext fun r ↦ by fin_cases r <;> simp [specCol, cl15ColSpec, q4_neg_one, q4_zero]
  · exact hn 1 (hp (by decide) (by decide))
  · exact hp (by decide) (by decide)
  · exact hp (by decide) (by decide)
  · exact hn 4 (hg 1 (by decide))
  · exact hg 2 (by decide)
  · exact hn 6 (hg 3 (by decide))
  · exact hg 4 (by decide)
  · exact hn 8 (hg 5 (by decide))
  · exact hn 9 (ht (by decide) (by decide) (by decide))
  · exact ht (by decide) (by decide) (by decide)
  · exact ht (by decide) (by decide) (by decide)
  · exact hn 12 (hp (by decide) (by decide))
  · exact hp (by decide) (by decide)
  · exact hn 14 (hp (by decide) (by decide))
  · exact hp (by decide) (by decide)

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{1,5} \simeq_{\mathbb{R}} M_4(\mathbb{H})$. -/
noncomputable def cl15AlgEquiv : RealCl 1 5 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  quat4_algEquiv_of_spec rfl cl15Sigma cl15CoeffQ4 (by decide) (by decide) (by decide) (by decide)
    (by decide) cl15Lift_idealBasis ![0, 4, 8, 12] ![-1, 1, -1, 1] ![1, 5, 9, 13] ![1, -1, 1, -1]
    ![2, 6, 10, 14] ![-1, 1, -1, 1] ![3, 7, 11, 15] ![-1, -1, -1, -1] (by decide) (by decide)
    (by decide) (by decide)

private lemma cl15AlgEquiv_apply_eq (x : RealCl 1 5) : cl15AlgEquiv x = cl15Lift x :=
  monoGenEquivReal_apply 0 _ _ _ _ _ _ _ _ _ x

@[simp]
theorem cl15AlgEquiv_cl15P₁ : cl15AlgEquiv cl15P₁ = matE 0 0 := by
  rw [cl15AlgEquiv_apply_eq, cl15Lift_cl15P₁]

/-- Row 4 quaternionic $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_6$ of
$Cl_{1,5}$. -/
theorem cl15AlgEquiv_gen :
    (∀ i : Fin 6, cl15AlgEquiv (realGen 1 5 i) = cl15GenMat i) ∧
      cl15AlgEquiv (realGen 1 5 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      cl15AlgEquiv (realGen 1 5 1) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 + matE 2 3 - matE 3 2 ∧
      cl15AlgEquiv (realGen 1 5 2) =
        quatQ1 • (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 - matE 2 3 - matE 3 2) ∧
      cl15AlgEquiv (realGen 1 5 3) =
        quatQ2 • (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 - matE 2 3 - matE 3 2) ∧
      cl15AlgEquiv (realGen 1 5 4) =
        quatQ3 • (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 - matE 2 3 - matE 3 2) ∧
      cl15AlgEquiv (realGen 1 5 5) =
        -(matE 0 2 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 3 + matE 2 0 - matE 3 1 := by
  refine ⟨fun i ↦ by rw [cl15AlgEquiv_apply_eq, cl15Lift_gen], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [cl15AlgEquiv_apply_eq, cl15Lift_gen, cl15GenMat, monoMat_eq_sum_matE, Fin.sum_univ_four]
    simp [cl15Sigma, cl15CoeffQ4, q4_one, q4_neg_one, q4_neg_q1, q4_neg_q2, q4_neg_q3,
      smul_add, smul_neg, sub_eq_add_neg]

/-- `cl15P₁` is a primitive idempotent in $Cl_{1,5}$. -/
theorem isPrimitiveIdempotent_cl15P₁ : TauCeti.IsPrimitiveIdempotent cl15P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl15AlgEquiv cl15AlgEquiv_cl15P₁

/-- Row 2 ring isomorphism $P_1 Cl_{1,5} P_1 \simeq \mathbb{H}$. -/
noncomputable def cl15CornerRingEquiv : isIdempotentElem_cl15P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapMatE 0 cl15AlgEquiv.toRingEquiv isIdempotentElem_cl15P₁
    cl15AlgEquiv_cl15P₁

@[simp]
theorem cl15CornerRingEquiv_apply (x : isIdempotentElem_cl15P₁.Corner) :
    cl15CornerRingEquiv x = cl15AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl15AlgEquiv.toRingEquiv isIdempotentElem_cl15P₁
    cl15AlgEquiv_cl15P₁ x

/-- Row 2 two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_{23} P_1,
P_1 \mathbf{e}_{24} P_1, P_1 \mathbf{e}_{25} P_1\}$ mapping to
$\{E_{11}, -q_1 E_{11}, -q_2 E_{11}, -q_3 E_{11}\}$. -/
theorem cl15_corner_basis :
    cl15P₁ * 1 * cl15P₁ = cl15P₁ ∧
      cl15P₁ * realBlade 1 5 {1, 2} * cl15P₁ = realBlade 1 5 {1, 2} * cl15P₁ ∧
      cl15P₁ * realBlade 1 5 {1, 3} * cl15P₁ = realBlade 1 5 {1, 3} * cl15P₁ ∧
      cl15P₁ * realBlade 1 5 {1, 4} * cl15P₁ = realBlade 1 5 {1, 4} * cl15P₁ ∧
      cl15AlgEquiv (cl15P₁ * 1 * cl15P₁) =
        (1 : ℍ[ℝ]) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl15AlgEquiv (cl15P₁ * realBlade 1 5 {1, 2} * cl15P₁) =
        (-quatQ1) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl15AlgEquiv (cl15P₁ * realBlade 1 5 {1, 3} * cl15P₁) =
        (-quatQ2) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) ∧
      cl15AlgEquiv (cl15P₁ * realBlade 1 5 {1, 4} * cl15P₁) =
        (-quatQ3) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) := by
  have h1 : cl15P₁ * 1 * cl15P₁ = cl15P₁ := by rw [mul_one, isIdempotentElem_cl15P₁.eq]
  have hc23 : cl15AlgEquiv (realBlade 1 5 {1, 2} * cl15P₁) =
      colMat 0 fun r ↦ q4 (q4Neg (specCol cl15ColSpec 1 r)) := by
    rw [cl15AlgEquiv_apply_eq, ← neg_neg (realBlade 1 5 {1, 2} * cl15P₁)]
    exact quat4_neg_col cl15Lift (cl15Lift_idealBasis 1) fun _ ↦ rfl
  have c23 := quat4_corner_helper cl15AlgEquiv cl15AlgEquiv_cl15P₁ hc23 q4_neg_q1 (by decide)
  have c24 := quat4_corner_helper cl15AlgEquiv cl15AlgEquiv_cl15P₁
    (by rw [cl15AlgEquiv_apply_eq]; exact cl15Lift_idealBasis 2) q4_neg_q2 (by decide)
  have c25 := quat4_corner_helper cl15AlgEquiv cl15AlgEquiv_cl15P₁
    (by rw [cl15AlgEquiv_apply_eq]; exact cl15Lift_idealBasis 3) q4_neg_q3 (by decide)
  exact ⟨h1, c23.1, c24.1, c25.1, by rw [h1, one_smul, cl15AlgEquiv_cl15P₁],
    c23.2, c24.2, c25.2⟩

/-- Row 5 general algebraic spinor $\Psi(s)$ in $Cl_{1,5} P_1$. -/
noncomputable def cl15Spinor (s : Fin 16 → ℝ) : RealCl 1 5 :=
  (-s 0 • 1 - s 1 • realBlade 1 5 {1, 2} + s 2 • realBlade 1 5 {1, 3} +
      s 3 • realBlade 1 5 {1, 4} - s 4 • realGen 1 5 1 + s 5 • realGen 1 5 2 -
      s 6 • realGen 1 5 3 + s 7 • realGen 1 5 4 - s 8 • realGen 1 5 5 -
      s 9 • realBlade 1 5 {1, 2, 5} + s 10 • realBlade 1 5 {1, 3, 5} +
      s 11 • realBlade 1 5 {1, 4, 5} - s 12 • realBlade 1 5 {1, 5} +
      s 13 • realBlade 1 5 {2, 5} - s 14 • realBlade 1 5 {3, 5} +
      s 15 • realBlade 1 5 {4, 5}) * cl15P₁

theorem cl15Spinor_def (s : Fin 16 → ℝ) :
    cl15Spinor s =
      (-s 0 • 1 - s 1 • realBlade 1 5 {1, 2} + s 2 • realBlade 1 5 {1, 3} +
          s 3 • realBlade 1 5 {1, 4} - s 4 • realGen 1 5 1 + s 5 • realGen 1 5 2 -
          s 6 • realGen 1 5 3 + s 7 • realGen 1 5 4 - s 8 • realGen 1 5 5 -
          s 9 • realBlade 1 5 {1, 2, 5} + s 10 • realBlade 1 5 {1, 3, 5} +
          s 11 • realBlade 1 5 {1, 4, 5} - s 12 • realBlade 1 5 {1, 5} +
          s 13 • realBlade 1 5 {2, 5} - s 14 • realBlade 1 5 {3, 5} +
          s 15 • realBlade 1 5 {4, 5}) * cl15P₁ := by rfl

private lemma cl15Spinor_eq_sum (s : Fin 16 → ℝ) :
    cl15Spinor s = ∑ i : Fin 16, s i • cl15IdealBasis i := by
  rw [cl15Spinor_def, sum_fin16_eq]
  simp only [cl15IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, neg_smul, smul_neg, one_mul, add_assoc]

/-- Row 6 quaternionic $4 \times 4$ matrix representation $\hat{\Psi}$ of `cl15Spinor s`. -/
theorem cl15AlgEquiv_spinor (s : Fin 16 → ℝ) :
    cl15AlgEquiv (cl15Spinor s) =
        (-algebraMap ℝ ℍ[ℝ] (s 0) + s 1 • quatQ1 - s 2 • quatQ2 - s 3 • quatQ3) •
            (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) +
          (algebraMap ℝ ℍ[ℝ] (s 4) - s 5 • quatQ1 + s 6 • quatQ2 - s 7 • quatQ3) • matE 1 0 +
          (-algebraMap ℝ ℍ[ℝ] (s 8) + s 9 • quatQ1 - s 10 • quatQ2 - s 11 • quatQ3) • matE 2 0 +
          (algebraMap ℝ ℍ[ℝ] (s 12) - s 13 • quatQ1 + s 14 • quatQ2 - s 15 • quatQ3) •
            matE 3 0 ∧
      cl15AlgEquiv (cl15Spinor s) =
        colMat 0 ![⟨-s 0, s 1, -s 2, -s 3⟩, ⟨s 4, -s 5, s 6, -s 7⟩,
          ⟨-s 8, s 9, -s 10, -s 11⟩, ⟨s 12, -s 13, s 14, -s 15⟩] := by
  refine quat4_spinor_eq_of_basis cl15AlgEquiv cl15IdealBasis
    (fun i r ↦ q4 (specCol cl15ColSpec i r))
    (fun i ↦ by rw [cl15AlgEquiv_apply_eq, cl15Lift_idealBasis]) s (cl15Spinor s)
    (cl15Spinor_eq_sum s) _ (fun r ↦ by
      fin_cases r <;> rw [sum_fin16_eq] <;> simp [specCol, cl15ColSpec, q4]) _ ?_
  rw [colMat0_quat4_eq]
  simp only [quat4_eq_basis, map_neg, neg_smul, sub_eq_add_neg, add_assoc]

private lemma cl15_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 5) cl15P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl15P₁_def, cl15P_def, ← realBlade_singleton]
  exact scalarTrace_involutionCube_two_tt (by decide) (by decide) (by decide)

/-- Row 3: `cl15IdealBasis` is an $\mathbb{R}$-basis of $Cl_{1,5} P_1$, generated over the
corner $\mathbb{H}$ by
$\{\mathbf{e}_{25} P_1, \mathbf{e}_5 P_1, \mathbf{e}_{256} P_1, \mathbf{e}_{56} P_1\}$. -/
theorem cl15_ideal_span :
    LinearIndependent ℝ cl15IdealBasis ∧
      Submodule.span ℝ (Set.range cl15IdealBasis) =
        (Ideal.span {cl15P₁} : Ideal (RealCl 1 5)).restrictScalars ℝ ∧
      (Ideal.span {realBlade 1 5 {1, 4} * cl15P₁, realGen 1 5 4 * cl15P₁,
        realBlade 1 5 {1, 4, 5} * cl15P₁, realBlade 1 5 {4, 5} * cl15P₁} :
          Ideal (RealCl 1 5)) = Ideal.span {cl15P₁} ∧
      ((realBlade 1 5 {1, 4} * cl15P₁) * (cl15P₁ * 1 * cl15P₁) =
          realBlade 1 5 {1, 4} * cl15P₁ ∧
       (realBlade 1 5 {1, 4} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 2} * cl15P₁) =
         -(realBlade 1 5 {1, 3} * cl15P₁) ∧
       (realBlade 1 5 {1, 4} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 3} * cl15P₁) =
         realBlade 1 5 {1, 2} * cl15P₁ ∧
       (realBlade 1 5 {1, 4} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 4} * cl15P₁) = -cl15P₁ ∧
       (realGen 1 5 4 * cl15P₁) * (cl15P₁ * 1 * cl15P₁) = realGen 1 5 4 * cl15P₁ ∧
       (realGen 1 5 4 * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 2} * cl15P₁) =
         -(realGen 1 5 3 * cl15P₁) ∧
       (realGen 1 5 4 * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 3} * cl15P₁) =
         realGen 1 5 2 * cl15P₁ ∧
       (realGen 1 5 4 * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 4} * cl15P₁) =
         realGen 1 5 1 * cl15P₁ ∧
       (realBlade 1 5 {1, 4, 5} * cl15P₁) * (cl15P₁ * 1 * cl15P₁) =
         realBlade 1 5 {1, 4, 5} * cl15P₁ ∧
       (realBlade 1 5 {1, 4, 5} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 2} * cl15P₁) =
         -(realBlade 1 5 {1, 3, 5} * cl15P₁) ∧
       (realBlade 1 5 {1, 4, 5} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 3} * cl15P₁) =
         realBlade 1 5 {1, 2, 5} * cl15P₁ ∧
       (realBlade 1 5 {1, 4, 5} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 4} * cl15P₁) =
         -(realGen 1 5 5 * cl15P₁) ∧
       (realBlade 1 5 {4, 5} * cl15P₁) * (cl15P₁ * 1 * cl15P₁) =
         realBlade 1 5 {4, 5} * cl15P₁ ∧
       (realBlade 1 5 {4, 5} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 2} * cl15P₁) =
         -(realBlade 1 5 {3, 5} * cl15P₁) ∧
       (realBlade 1 5 {4, 5} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 3} * cl15P₁) =
         realBlade 1 5 {2, 5} * cl15P₁ ∧
       (realBlade 1 5 {4, 5} * cl15P₁) * (cl15P₁ * realBlade 1 5 {1, 4} * cl15P₁) =
         realBlade 1 5 {1, 5} * cl15P₁) := by
  have hmem : ∀ i : Fin 16, cl15IdealBasis i ∈ (Ideal.span {cl15P₁} : Ideal (RealCl 1 5)) := by
    intro i; fin_cases i <;> dsimp [cl15IdealBasis]
    · exact neg_mem (Ideal.subset_span rfl)
    · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hL : ∀ i, cl15AlgEquiv (cl15IdealBasis i) =
      colMat 0 (fun r ↦ q4 (specCol cl15ColSpec i r)) :=
    fun i ↦ by rw [cl15AlgEquiv_apply_eq]; exact cl15Lift_idealBasis i
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_quat4_spec cl15AlgEquiv rfl hL (by decide)
    isIdempotentElem_cl15P₁ cl15_scalarTrace_P₁ hmem
  have hinv : (-realBlade 1 5 {1, 4}) * (realBlade 1 5 {1, 4} * cl15P₁) = cl15P₁ := by
    rw [neg_mul, ← mul_assoc, realBlade_mul_eq_signInt, symmDiff_self, Finset.bot_eq_empty,
      realBlade_empty, show bladeSignInt 1 5 {1, 4} {1, 4} = -1 by decide]
    simp
  have hspan3 := ideal_span_of_four_mul (P₁ := cl15P₁) (a := realBlade 1 5 {1, 4})
    (b := realGen 1 5 4) (c := realBlade 1 5 {1, 4, 5}) (d := realBlade 1 5 {4, 5}) hinv
  have cb1 := cl15_corner_basis.2.2.2.2.1
  have cb23 := cl15_corner_basis.2.2.2.2.2.1
  have cb24 := cl15_corner_basis.2.2.2.2.2.2.1
  have cb25 := cl15_corner_basis.2.2.2.2.2.2.2
  refine ⟨hli, hsp, hspan3,
    quat4_right_corner_eq cl15AlgEquiv (hL 3) cb1 q4_one (hL 3) (by decide),
    quat4_right_corner_neg cl15AlgEquiv (hL 3) cb23 q4_neg_q1 (hL 2) (by decide),
    (quat4_right_corner_neg cl15AlgEquiv (hL 3) cb24 q4_neg_q2 (hL 1) (by decide)).trans
      (neg_neg _),
    quat4_right_corner_eq cl15AlgEquiv (hL 3) cb25 q4_neg_q3 (hL 0) (by decide),
    quat4_right_corner_eq cl15AlgEquiv (hL 7) cb1 q4_one (hL 7) (by decide),
    quat4_right_corner_eq cl15AlgEquiv (hL 7) cb23 q4_neg_q1 (hL 6) (by decide),
    quat4_right_corner_eq cl15AlgEquiv (hL 7) cb24 q4_neg_q2 (hL 5) (by decide),
    (quat4_right_corner_neg cl15AlgEquiv (hL 7) cb25 q4_neg_q3 (hL 4) (by decide)).trans
      (neg_neg _),
    quat4_right_corner_eq cl15AlgEquiv (hL 11) cb1 q4_one (hL 11) (by decide),
    quat4_right_corner_neg cl15AlgEquiv (hL 11) cb23 q4_neg_q1 (hL 10) (by decide),
    (quat4_right_corner_neg cl15AlgEquiv (hL 11) cb24 q4_neg_q2 (hL 9) (by decide)).trans
      (neg_neg _),
    quat4_right_corner_eq cl15AlgEquiv (hL 11) cb25 q4_neg_q3 (hL 8) (by decide),
    quat4_right_corner_eq cl15AlgEquiv (hL 15) cb1 q4_one (hL 15) (by decide),
    quat4_right_corner_eq cl15AlgEquiv (hL 15) cb23 q4_neg_q1 (hL 14) (by decide),
    quat4_right_corner_eq cl15AlgEquiv (hL 15) cb24 q4_neg_q2 (hL 13) (by decide),
    (quat4_right_corner_neg cl15AlgEquiv (hL 15) cb25 q4_neg_q3 (hL 12) (by decide)).trans
      (neg_neg _)⟩

/-- Row 7 squared spinor norm in $Cl_{1,5}$:
$\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle_0 =
\frac{1}{4}\sum_{i=1}^{16} s_i^2$. -/
theorem cl15Spinor_normSq (s : Fin 16 → ℝ) :
    realSpinorNormSq 1 5 (cl15Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 5)
          (realGen 1 5 0 * CliffordAlgebra.reverse (cl15Spinor s) * realGen 1 5 0 *
            cl15Spinor s) ∧
      realSpinorNormSq 1 5 (cl15Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_reverse (p := 1) (q := 5) (by decide) (cl15Spinor s)
    rw [posIndexFinset_one, realBlade_singleton, show 1 * (1 - 1) / 2 = 0 by norm_num, pow_zero,
      one_smul] at hdag
    rw [realSpinorNormSq_def, hdag]
  · refine quat4_spinor_normSq_aux (by decide) (by decide) (by decide) (by decide) (by decide)
      cl15AlgEquiv cl15AlgEquiv_apply_eq cl15AlgEquiv_cl15P₁ cl15_scalarTrace_P₁
      (cl15AlgEquiv_spinor s).2 ?_
    rw [quat4_sum_star_mul_self, sum_fin16_eq]; congr 1; ring

end Papers.arxiv_2412_14677
