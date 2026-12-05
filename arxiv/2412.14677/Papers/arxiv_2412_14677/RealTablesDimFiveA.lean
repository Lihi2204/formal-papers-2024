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
# Real Spinor Data Table for Vector Space Dimension $n = 5$, Part A ($Cl_{5,0}, Cl_{4,1}, Cl_{3,2}$)

This module formalizes every row (Items 1–7) of the first three $n = 5$ real spinor tables
(`spinorTables.tex`, lines 627–796, Table VII Part A) in A. Acus and A. Dargys,
`arXiv:2412.14677v1`, covering $Cl_{5,0} \cong M_2(\mathbb{H}) \times M_2(\mathbb{H})$,
$Cl_{4,1} \cong M_4(\mathbb{C})$, and $Cl_{3,2} \cong M_4(\mathbb{R}) \times M_4(\mathbb{R})$,
all under standard Lean axioms.

## Main declarations

* $Cl_{5,0}[{}^2\mathbb{H}(2)]$: `cl50P`, `cl50P₁`–`cl50P₄`, `cl50Sigma`, `cl50Coeff₁`,
  `cl50Coeff₂`, `cl50AlgEquiv`, `cl50_blockDiag_gen`, `cl50CornerRingEquiv`, `cl50_corner_basis`,
  `cl50IdealBasis₁`, `cl50IdealBasis₂`, `cl50_ideal_span₁`, `cl50_ideal_span₂`, `cl50Spinor`,
  `cl50_blockDiag_spinor`, `cl50Spinor_normSq`.
* $Cl_{4,1}[\mathbb{C}(4)]$: `cl41P`, `cl41P₁`–`cl41P₄`, `cl41AlgEquiv`, `cl41AlgEquiv_gen`,
  `cl41CornerRingEquiv`, `cl41_corner_basis`, `cl41IdealBasis`, `cl41_ideal_span`, `cl41Spinor`,
  `cl41AlgEquiv_spinor`, `cl41Spinor_normSq`.
* $Cl_{3,2}[{}^2\mathbb{R}(4)]$: `cl32P`, `cl32P₁`, `cl32P₅`, `cl32AlgEquiv`,
  `cl32_blockDiag_gen`, `cl32CornerRingEquiv`, `cl32_corner_basis`, `cl32IdealBasis₁`,
  `cl32IdealBasis₂`, `cl32_ideal_span₁`, `cl32_ideal_span₂`, `cl32Spinor`,
  `cl32_blockDiag_spinor`, `cl32Spinor_normSq`.

## Source correspondence

* `spinorTables.tex` lines 627–796 (`Table VII`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff
open scoped Papers.arxiv_2412_14677

/-! ### Private local helpers for $n = 5$ idempotents, monomial matrices, and ideals -/

private def bladeSignInt (p q : ℕ) (s t : Finset (Fin (p + q))) : ℤ :=
  (-1 : ℤ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, if (i : ℕ) < p then (1 : ℤ) else -1
private lemma realBlade_mul_eq_signInt (p q : ℕ) (s t : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q t = (bladeSignInt p q s t : ℝ) • realBlade p q (s ∆ t) := by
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
private lemma involutionCube_two_eq {R : Type*} [Ring R] [Invertible (2 : R)]
    (u v : R) (b₀ b₁ : Bool) :
    involutionCube ![u, v] ![b₀, b₁] = involutionFactor u b₀ * involutionFactor v b₁ := by
  rw [involutionCube_def]; change involutionFactor u b₀ * (involutionFactor v b₁ * 1) = _
  rw [mul_one]
private lemma involutionCube_three_eq {R : Type*} [Ring R] [Invertible (2 : R)]
    (u v w : R) (b₀ b₁ b₂ : Bool) :
    involutionCube ![u, v, w] ![b₀, b₁, b₂] =
      involutionFactor u b₀ * involutionFactor v b₁ * involutionFactor w b₂ := by
  rw [involutionCube_def]
  change involutionFactor u b₀ * (involutionFactor v b₁ * (involutionFactor w b₂ * 1)) = _
  rw [mul_one, mul_assoc]
private lemma completeOrthogonalIdempotents_two {R : Type*} [Ring R] [Invertible (2 : R)]
    {u v : R} (hu : u * u = 1) (hv : v * v = 1) (huv : Commute u v) :
    CompleteOrthogonalIdempotents (involutionCube ![u, v]) :=
  completeOrthogonalIdempotents_involutionCube (fun i ↦ by fin_cases i <;> assumption)
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact huv | exact huv.symm

private lemma negCoeff_sq {n d : ℕ} {D : Type*} [Ring D] [Algebra ℝ D] (w : Fin n → ℝ)
    {σ : Fin n → Fin d → Fin d} {c : Fin n → Fin d → D}
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ D (w i)) (i : Fin n) (r : Fin d) :
    (-c i r) * (-c i (σ i r)) = algebraMap ℝ D (w i) := by rw [neg_mul_neg]; exact hsq i r

private lemma negCoeff_anti {n d : ℕ} {D : Type*} [Ring D]
    {σ : Fin n → Fin d → Fin d} {c : Fin n → Fin d → D}
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0)
    (i j : Fin n) (hij : i ≠ j) (r : Fin d) :
    (-c i r) * (-c j (σ i r)) + (-c j r) * (-c i (σ j r)) = 0 := by
  simp only [neg_mul_neg]; exact hanti i j hij r

private lemma negCoeff_adj {n d : ℕ} {D : Type*} [Ring D] [StarRing D] [Algebra ℝ D]
    (w : Fin n → ℝ) {σ : Fin n → Fin d → Fin d} {c : Fin n → Fin d → D}
    (hadj : ∀ i r, star (c i (σ i r)) = w i • c i r) (i : Fin n) (r : Fin d) :
    star (-c i (σ i r)) = w i • (-c i r) := by rw [star_neg, smul_neg, hadj i r]

private noncomputable def negMonoLift {p q d : ℕ} {D : Type*} [Ring D] [Algebra ℝ D]
    (σ : Fin (p + q) → Fin d → Fin d) (c : Fin (p + q) → Fin d → D)
    (hinv : ∀ i r, σ i (σ i r) = r)
    (hsq : ∀ i r, c i r * c i (σ i r) = algebraMap ℝ D (TauCeti.realCliffordWeight p q i))
    (hcomm : ∀ i j, i ≠ j → ∀ r, σ j (σ i r) = σ i (σ j r))
    (hanti : ∀ i j, i ≠ j → ∀ r, c i r * c j (σ i r) + c j r * c i (σ j r) = 0) :
    RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) D :=
  monoGenLiftReal σ (fun i r ↦ -c i r) hinv
    (negCoeff_sq (TauCeti.realCliffordWeight p q) hsq) hcomm (negCoeff_anti hanti)

private lemma lift_invFactor_diag {p q d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    (L : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) K) (x : RealCl p q) (b : Bool)
    (c : Fin d → K) (hx : L x = monoMat id c) :
    L (involutionFactor x b) =
      (2⁻¹ : ℝ) • monoMat id (fun r ↦ if b then 1 + c r else 1 - c r) := by
  rw [involutionFactor_def, invOf_two_realCl, ← Algebra.smul_def, map_smul, map_add, map_one]
  congr 1; ext r s; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, hx, Matrix.add_apply, Matrix.neg_apply,
      Matrix.one_apply, monoMat_apply, id_eq]
    by_cases h : r = s
    · subst h; simp [sub_eq_add_neg]
    · simp [h, Ne.symm h]
  · simp only [↓reduceIte, hx, Matrix.add_apply, Matrix.one_apply, monoMat_apply, id_eq]
    by_cases h : r = s
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma smul_monoMat_id_mul {d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    (α β : ℝ) (a b : Fin d → K) :
    (α • monoMat id a) * (β • monoMat id b) = (α * β) • monoMat id (fun r ↦ a r * b r) := by
  rw [smul_mul_smul_comm, monoMat_mul_monoMat]; rfl

private lemma lift_idem2_diag {p q d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    (L : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) K) {u v : RealCl p q} {b₀ b₁ : Bool}
    {c₀ c₁ : Fin d → K} (hu : L u = monoMat id c₀) (hv : L v = monoMat id c₁) :
    L (involutionFactor u b₀ * involutionFactor v b₁) =
      ((2⁻¹ : ℝ) * 2⁻¹) • monoMat id (fun r ↦
        (if b₀ then 1 + c₀ r else 1 - c₀ r) * (if b₁ then 1 + c₁ r else 1 - c₁ r)) := by
  rw [map_mul, lift_invFactor_diag L u b₀ c₀ hu, lift_invFactor_diag L v b₁ c₁ hv,
    smul_monoMat_id_mul]

private lemma smul_monoMat_id_eq_matE_zero {d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    [NeZero d] (α : ℝ) (a : Fin d → K) (h0 : α • a 0 = 1)
    (hne : ∀ r : Fin d, r ≠ 0 → a r = 0) :
    α • monoMat id a = matE 0 0 := by
  ext r c; simp only [Matrix.smul_apply, monoMat_apply, id_eq, matE_apply]
  by_cases hc1 : c = r <;> by_cases hc2 : 0 = r ∧ 0 = c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h, ite_eq_left_iff.mpr fun h ↦ absurd hc2 h,
      ← hc2.1, h0]
  · have hr0 : r ≠ 0 := fun h ↦ hc2 ⟨h.symm, hc1 ▸ h.symm⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h, ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
      hne r hr0, smul_zero]
  · exact absurd (hc2.2.symm.trans hc2.1) hc1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1, ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
      smul_zero]

private lemma smul_monoMat_id_eq_zero {d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    (α : ℝ) (a : Fin d → K) (h0 : ∀ r : Fin d, a r = 0) :
    α • monoMat id a = 0 := by
  ext r c; by_cases hc : c = r
  · subst hc; simp [monoMat_apply, h0 c]
  · simp [monoMat_apply, hc]

private lemma lift_gen_mul_matE {p q d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K] [NeZero d]
    {L : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) K} {P : RealCl p q} (hP : L P = matE 0 0)
    {i : Fin (p + q)} {σ : Fin d → Fin d} {c : Fin d → K}
    (hgen : L (realGen p q i) = monoMat σ c) :
    L (realGen p q i * P) = colMat 0 (fun r ↦ if σ r = 0 then c r else 0) := by
  rw [map_mul, hgen, hP, matE_eq_colMat, monoMat_mul_colMat]
  congr 1; funext r; simp [Pi.single_apply]

private lemma lift_pair_mul_matE {p q d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K] [NeZero d]
    {L : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) K} {P : RealCl p q} (hP : L P = matE 0 0)
    {a b : Fin (p + q)} (hab : a < b) {σa σb : Fin d → Fin d} {ca cb : Fin d → K}
    (ha : L (realGen p q a) = monoMat σa ca) (hb : L (realGen p q b) = monoMat σb cb) :
    L (realBlade p q {a, b} * P) =
      colMat 0 (fun r ↦ if σb (σa r) = 0 then ca r * cb (σa r) else 0) := by
  rw [realBlade_pair hab, map_mul, map_mul, ha, hb, hP, matE_eq_colMat, mul_assoc,
    monoMat_mul_colMat, monoMat_mul_colMat]
  congr 1; funext r; simp [Pi.single_apply]

private lemma quat2_col_close (f g : Fin 2 → ℍ[ℝ])
    (h : ∀ r : Fin 2, (f r).re = (g r).re ∧ (f r).imI = (g r).imI ∧
      (f r).imJ = (g r).imJ ∧ (f r).imK = (g r).imK) :
    colMat 0 f = colMat 0 g :=
  congrArg (colMat 0) (funext fun r ↦ QuaternionAlgebra.ext (h r).1 (h r).2.1 (h r).2.2.1
    (h r).2.2.2)

private lemma colMat_single_quat (j r : Fin 2) (q : ℍ[ℝ]) :
    colMat j (Pi.single r q) = q • (matE r j : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases j <;>
    simp [colMat_apply, matE_apply]

private lemma matE00_mul_smul_matE00 {d : ℕ} {D : Type*} [Ring D] [NeZero d] (q : D) :
    (matE 0 0 : Matrix (Fin d) (Fin d) D) * (q • matE 0 0) = q • matE 0 0 := by
  ext r c; rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · by_cases hr : 0 = r <;> by_cases hc : 0 = c <;> simp [matE_apply, hr, hc]
  · intro k _ hk; simp [matE_apply, hk.symm]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma sum_colMat_of_basis {p q d : ℕ} {K : Type*} [Ring K] [Algebra ℝ K]
    (L : RealCl p q →ₐ[ℝ] Matrix (Fin d) (Fin d) K) (j : Fin d) (B : Fin d → RealCl p q)
    (hB : ∀ i : Fin d, L (B i) = colMat j (Pi.single i 1)) (v : Fin d → ℝ) :
    L (∑ i : Fin d, v i • B i) = colMat j (fun i ↦ algebraMap ℝ K (v i)) := by
  rw [map_sum]; simp_rw [map_smul, hB, smul_colMat]
  ext r c; simp only [Matrix.sum_apply, colMat_apply]
  by_cases hc : c = j
  · subst hc; simp [Algebra.smul_def, Pi.single_apply]
  · simp [hc]

private lemma ideal_span_two_mul_left {A : Type*} [Ring A] (a e P : A) (he : e * e = 1) :
    (Ideal.span {a * P, e * P} : Ideal A) = Ideal.span {P} := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ (rfl | rfl) <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]
    have hmem : e * P ∈ (Ideal.span {a * P, e * P} : Ideal A) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    simpa [← mul_assoc, he] using Ideal.mul_mem_left _ e hmem

private lemma linearIndependent_and_span_realCl {p q k m : ℕ} {S : Fin m → RealCl p q}
    {P : RealCl p q} (hP : IsIdempotentElem P) (hk : k ≤ p + q) (hdim2 : 2 ^ (p + q - k) = m)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P = (2 : ℝ)⁻¹ ^ k)
    (hmem : ∀ i : Fin m, S i ∈ (Ideal.span {P} : Ideal (RealCl p q)))
    (hli : LinearIndependent ℝ S) :
    LinearIndependent ℝ S ∧
      Submodule.span ℝ (Set.range S) =
        (Ideal.span {P} : Ideal (RealCl p q)).restrictScalars ℝ := by
  have hdim : Module.finrank ℝ (Ideal.span {P} : Ideal (RealCl p q)) = m := by
    rw [finrank_span_realCl_of_scalarTrace hk hP htr, hdim2]
  exact ⟨hli, ideal_span_eq_of_linearIndependent P S hmem hli hdim⟩

/-! ### Part 1: $Cl_{5,0}[{}^2\mathbb{H}(2)]$ (Table VII Part A, column 1) -/

/-- Row 1: mutually annihilating idempotent quadruple
`P_ε = ¼(1 ± e₁)(1 ± e₂₃₄₅)` in $Cl_{5,0}$. -/
noncomputable def cl50P (ε : Fin 2 → Bool) : RealCl 5 0 :=
  involutionCube ![realGen 5 0 0, realBlade 5 0 {1, 2, 3, 4}] ε

theorem cl50P_def (ε : Fin 2 → Bool) :
    cl50P ε = involutionCube ![realGen 5 0 0, realBlade 5 0 {1, 2, 3, 4}] ε := by rfl

/-- Complete orthogonal idempotent family for $Cl_{5,0}$. -/
theorem completeOrthogonalIdempotents_cl50P : CompleteOrthogonalIdempotents cl50P :=
  completeOrthogonalIdempotents_two
    (by rw [← realBlade_singleton]; exact realBlade_sq_one_of_sign (by decide))
    (realBlade_sq_one_of_sign (by decide))
    (by rw [← realBlade_singleton]; exact commute_realBlade_of_sign (by decide))

/-- First primitive idempotent $P_1 = \frac{1}{4}(1+\mathbf{e}_1)(1+\mathbf{e}_{2345})$. -/
noncomputable def cl50P₁ : RealCl 5 0 := cl50P ![true, true]
/-- Second primitive idempotent $P_2 = \frac{1}{4}(1+\mathbf{e}_1)(1-\mathbf{e}_{2345})$. -/
noncomputable def cl50P₂ : RealCl 5 0 := cl50P ![true, false]
/-- Third primitive idempotent $P_3 = \frac{1}{4}(1-\mathbf{e}_1)(1+\mathbf{e}_{2345})$. -/
noncomputable def cl50P₃ : RealCl 5 0 := cl50P ![false, true]
/-- Fourth primitive idempotent $P_4 = \frac{1}{4}(1-\mathbf{e}_1)(1-\mathbf{e}_{2345})$. -/
noncomputable def cl50P₄ : RealCl 5 0 := cl50P ![false, false]

theorem cl50P₁_def : cl50P₁ = cl50P ![true, true] := by rfl
theorem cl50P₂_def : cl50P₂ = cl50P ![true, false] := by rfl
theorem cl50P₃_def : cl50P₃ = cl50P ![false, true] := by rfl
theorem cl50P₄_def : cl50P₄ = cl50P ![false, false] := by rfl

theorem cl50P₁_eq :
    cl50P₁ =
      involutionFactor (realGen 5 0 0) true *
        involutionFactor (realBlade 5 0 {1, 2, 3, 4}) true :=
  involutionCube_two_eq _ _ true true

theorem cl50P₃_eq :
    cl50P₃ =
      involutionFactor (realGen 5 0 0) false *
        involutionFactor (realBlade 5 0 {1, 2, 3, 4}) true :=
  involutionCube_two_eq _ _ false true

/-- Grade inversion exchanges $P_1$ and $P_3$ in $Cl_{5,0}$: $\widehat{P_1} = P_3$. -/
@[simp]
theorem involute_cl50P₁ : CliffordAlgebra.involute cl50P₁ = cl50P₃ := by
  have hi1234 :
      CliffordAlgebra.involute (realBlade 5 0 {1, 2, 3, 4}) = realBlade 5 0 {1, 2, 3, 4} := by
    rw [involute_realBlade]; norm_num
  rw [cl50P₁_eq, cl50P₃_eq, map_mul, involutionFactor_true, involutionFactor_true,
    involutionFactor_false, map_mul, map_mul, invOf_two_realCl, AlgHom.commutes, map_add,
    map_add, map_one, realGen_def, CliffordAlgebra.involute_ι, hi1234, ← sub_eq_add_neg]

theorem isIdempotentElem_cl50P₁ : IsIdempotentElem cl50P₁ :=
  completeOrthogonalIdempotents_cl50P.idem ![true, true]

theorem isIdempotentElem_cl50P₃ : IsIdempotentElem cl50P₃ :=
  completeOrthogonalIdempotents_cl50P.idem ![false, true]

/-- Row-monomial column permutation data for $Cl_{5,0}$. -/
def cl50Sigma : Fin 5 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0], ![1, 0], ![1, 0], ![1, 0]]

/-- First-block quaternionic row-monomial coefficients for $Cl_{5,0}$. -/
def cl50Coeff₁ : Fin 5 → Fin 2 → ℍ[ℝ] :=
  ![![1, -1], ![1, 1], ![quatQ1, -quatQ1], ![quatQ2, -quatQ2], ![-quatQ3, quatQ3]]

/-- Second-block quaternionic row-monomial coefficients for $Cl_{5,0}$. -/
def cl50Coeff₂ : Fin 5 → Fin 2 → ℍ[ℝ] :=
  ![![-1, 1], ![-1, -1], ![-quatQ1, quatQ1], ![-quatQ2, quatQ2], ![quatQ3, -quatQ3]]

theorem cl50Sigma_def :
    cl50Sigma = ![![0, 1], ![1, 0], ![1, 0], ![1, 0], ![1, 0]] := by rfl

theorem cl50Coeff₁_def :
    cl50Coeff₁ =
      ![![1, -1], ![1, 1], ![quatQ1, -quatQ1], ![quatQ2, -quatQ2], ![-quatQ3, quatQ3]] := by rfl

theorem cl50Coeff₂_def :
    cl50Coeff₂ =
      ![![-1, 1], ![-1, -1], ![-quatQ1, quatQ1], ![-quatQ2, quatQ2], ![quatQ3, -quatQ3]] := by rfl

private lemma cl50Coeff₂_eq_neg (i : Fin 5) (r : Fin 2) : cl50Coeff₂ i r = -cl50Coeff₁ i r := by
  fin_cases i <;> fin_cases r <;> simp [cl50Coeff₁, cl50Coeff₂]

private lemma cl50_hinv (i : Fin 5) (r : Fin 2) : cl50Sigma i (cl50Sigma i r) = r := by
  fin_cases i <;> fin_cases r <;> rfl

private lemma cl50_hcomm (i j : Fin 5) (_hij : i ≠ j) (r : Fin 2) :
    cl50Sigma j (cl50Sigma i r) = cl50Sigma i (cl50Sigma j r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> rfl

private lemma cl50_hsq₁ (i : Fin 5) (r : Fin 2) :
    cl50Coeff₁ i r * cl50Coeff₁ i (cl50Sigma i r) =
      algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight 5 0 i) := by
  rw [TauCeti.realCliffordWeight_of_lt (by omega : (i : ℕ) < 5), map_one]
  fin_cases i <;> fin_cases r <;> simp [cl50Sigma, cl50Coeff₁]

private lemma cl50_hanti₁ (i j : Fin 5) (hij : i ≠ j) (r : Fin 2) :
    cl50Coeff₁ i r * cl50Coeff₁ j (cl50Sigma i r) +
      cl50Coeff₁ j r * cl50Coeff₁ i (cl50Sigma j r) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> simp [cl50Sigma, cl50Coeff₁])

private lemma cl50_hadj₁ (i : Fin 5) (r : Fin 2) :
    star (cl50Coeff₁ i (cl50Sigma i r)) = TauCeti.realCliffordWeight 5 0 i • cl50Coeff₁ i r := by
  rw [TauCeti.realCliffordWeight_of_lt (by omega : (i : ℕ) < 5), one_smul]
  fin_cases i <;> fin_cases r <;> simp [cl50Sigma, cl50Coeff₁]

private noncomputable def cl50Lift₁ : RealCl 5 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenLiftReal cl50Sigma cl50Coeff₁ cl50_hinv cl50_hsq₁ cl50_hcomm cl50_hanti₁

private noncomputable def cl50Lift₂ : RealCl 5 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  negMonoLift cl50Sigma cl50Coeff₁ cl50_hinv cl50_hsq₁ cl50_hcomm cl50_hanti₁

private lemma cl50Lift₁_gen (i : Fin 5) :
    cl50Lift₁ (realGen 5 0 i) = monoMat (cl50Sigma i) (cl50Coeff₁ i) :=
  monoGenLiftReal_gen (p := 5) (q := 0) cl50Sigma cl50Coeff₁ cl50_hinv cl50_hsq₁ cl50_hcomm
    cl50_hanti₁ i

private lemma cl50Lift₂_gen (i : Fin 5) :
    cl50Lift₂ (realGen 5 0 i) = monoMat (cl50Sigma i) (cl50Coeff₂ i) := by
  rw [cl50Lift₂, negMonoLift, monoGenLiftReal_gen]
  congr 1; exact funext fun r ↦ (cl50Coeff₂_eq_neg i r).symm

private lemma cl50Lift₁_adj (i : Fin 5) :
    (cl50Lift₁ (realGen 5 0 i))ᴴ =
      TauCeti.realCliffordWeight 5 0 i • cl50Lift₁ (realGen 5 0 i) :=
  monoGenLiftReal_adj (p := 5) (q := 0) cl50Sigma cl50Coeff₁ cl50_hinv cl50_hsq₁ cl50_hcomm
    cl50_hanti₁ cl50_hadj₁ i

private lemma cl50Lift₂_adj (i : Fin 5) :
    (cl50Lift₂ (realGen 5 0 i))ᴴ =
      TauCeti.realCliffordWeight 5 0 i • cl50Lift₂ (realGen 5 0 i) :=
  monoGenLiftReal_adj (p := 5) (q := 0) cl50Sigma (fun i r ↦ -cl50Coeff₁ i r) cl50_hinv
    (negCoeff_sq (TauCeti.realCliffordWeight 5 0) cl50_hsq₁) cl50_hcomm
    (negCoeff_anti cl50_hanti₁) (negCoeff_adj (TauCeti.realCliffordWeight 5 0) cl50_hadj₁) i

private lemma cl50Lift_e2345 {L : RealCl 5 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {ε : ℝ}
    (hgen : ∀ i : Fin 5, L (realGen 5 0 i) = monoMat (cl50Sigma i) (ε • cl50Coeff₁ i))
    (hε : ε = 1 ∨ ε = -1) :
    L (realBlade 5 0 {1, 2, 3, 4}) = monoMat id ![1, -1] := by
  rw [realBlade_quad (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)
    (by decide : (3 : Fin 5) < 4), map_mul, map_mul, map_mul, hgen 1, hgen 2, hgen 3, hgen 4]
  simp only [monoMat_mul_monoMat]
  congr 1
  · funext r; fin_cases r <;> rfl
  · funext r; fin_cases r <;> rcases hε with rfl | rfl <;>
      · apply QuaternionAlgebra.ext <;>
          simp [cl50Sigma, cl50Coeff₁, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl50Lift_cl50P₁_and_P₃ :
    (cl50Lift₁ cl50P₁ = matE 0 0 ∧ cl50Lift₂ cl50P₁ = 0) ∧
      (cl50Lift₁ cl50P₃ = 0 ∧ cl50Lift₂ cl50P₃ = matE 0 0) := by
  have he4₁ := cl50Lift_e2345 (fun i ↦ by rw [one_smul]; exact cl50Lift₁_gen i) (Or.inl rfl)
  have he4₂ := cl50Lift_e2345
    (fun i ↦ by rw [cl50Lift₂_gen]; congr 1; exact funext fun r ↦ by simp [cl50Coeff₂_eq_neg])
    (Or.inr rfl)
  have hg0₁ : cl50Lift₁ (realGen 5 0 0) = monoMat id ![1, -1] := by
    rw [cl50Lift₁_gen 0]; congr 1; funext r; fin_cases r <;> rfl
  have hg0₂ : cl50Lift₂ (realGen 5 0 0) = monoMat id ![-1, 1] := by
    rw [cl50Lift₂_gen 0]; congr 1; funext r; fin_cases r <;> rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [cl50P₁_eq, lift_idem2_diag cl50Lift₁ hg0₁ he4₁]
    exact smul_monoMat_id_eq_matE_zero _ _ (by ext <;> simp; norm_num)
      fun r hr ↦ by fin_cases r <;> first | exact absurd rfl hr | simp
  · rw [cl50P₁_eq, lift_idem2_diag cl50Lift₂ hg0₂ he4₂]
    exact smul_monoMat_id_eq_zero _ _ fun r ↦ by fin_cases r <;> simp
  · rw [cl50P₃_eq, lift_idem2_diag cl50Lift₁ hg0₁ he4₁]
    exact smul_monoMat_id_eq_zero _ _ fun r ↦ by fin_cases r <;> simp
  · rw [cl50P₃_eq, lift_idem2_diag cl50Lift₂ hg0₂ he4₂]
    exact smul_monoMat_id_eq_matE_zero _ _ (by ext <;> simp; norm_num)
      fun r hr ↦ by fin_cases r <;> first | exact absurd rfl hr | simp

/-- Row 3 / Row 5 first minimal left-ideal basis of $Cl_{5,0} P_1$. -/
noncomputable def cl50IdealBasis₁ : Fin 8 → RealCl 5 0 :=
  ![-cl50P₁, realBlade 5 0 {1, 2} * cl50P₁, -(realBlade 5 0 {1, 3} * cl50P₁),
    realBlade 5 0 {1, 4} * cl50P₁, realGen 5 0 1 * cl50P₁, -(realGen 5 0 2 * cl50P₁),
    realGen 5 0 3 * cl50P₁, realGen 5 0 4 * cl50P₁]

/-- Row 3 / Row 5 second minimal left-ideal basis of $Cl_{5,0} P_3$. -/
noncomputable def cl50IdealBasis₂ : Fin 8 → RealCl 5 0 :=
  ![-cl50P₃, realBlade 5 0 {1, 2} * cl50P₃, -(realBlade 5 0 {1, 3} * cl50P₃),
    realBlade 5 0 {1, 4} * cl50P₃, -(realGen 5 0 1 * cl50P₃), realGen 5 0 2 * cl50P₃,
    -(realGen 5 0 3 * cl50P₃), -(realGen 5 0 4 * cl50P₃)]

theorem cl50IdealBasis₁_def :
    cl50IdealBasis₁ =
      ![-cl50P₁, realBlade 5 0 {1, 2} * cl50P₁, -(realBlade 5 0 {1, 3} * cl50P₁),
        realBlade 5 0 {1, 4} * cl50P₁, realGen 5 0 1 * cl50P₁, -(realGen 5 0 2 * cl50P₁),
        realGen 5 0 3 * cl50P₁, realGen 5 0 4 * cl50P₁] := by rfl

theorem cl50IdealBasis₂_def :
    cl50IdealBasis₂ =
      ![-cl50P₃, realBlade 5 0 {1, 2} * cl50P₃, -(realBlade 5 0 {1, 3} * cl50P₃),
        realBlade 5 0 {1, 4} * cl50P₃, -(realGen 5 0 1 * cl50P₃), realGen 5 0 2 * cl50P₃,
        -(realGen 5 0 3 * cl50P₃), -(realGen 5 0 4 * cl50P₃)] := by rfl

/-- Row 5: general spinor $\Psi$ in $Cl_{5,0}$ (`lines 695–696`). -/
noncomputable def cl50Spinor (s : Fin 16 → ℝ) : RealCl 5 0 :=
  (-(s 0 • 1) + s 1 • realBlade 5 0 {1, 2} - s 2 • realBlade 5 0 {1, 3} +
      s 3 • realBlade 5 0 {1, 4} + s 4 • realGen 5 0 1 - s 5 • realGen 5 0 2 +
      s 6 • realGen 5 0 3 + s 7 • realGen 5 0 4) * cl50P₁ +
    (-(s 8 • 1) + s 9 • realBlade 5 0 {1, 2} - s 10 • realBlade 5 0 {1, 3} +
        s 11 • realBlade 5 0 {1, 4} - s 12 • realGen 5 0 1 + s 13 • realGen 5 0 2 -
        s 14 • realGen 5 0 3 - s 15 • realGen 5 0 4) * CliffordAlgebra.involute cl50P₁

theorem cl50Spinor_def (s : Fin 16 → ℝ) :
    cl50Spinor s =
      (-(s 0 • 1) + s 1 • realBlade 5 0 {1, 2} - s 2 • realBlade 5 0 {1, 3} +
          s 3 • realBlade 5 0 {1, 4} + s 4 • realGen 5 0 1 - s 5 • realGen 5 0 2 +
          s 6 • realGen 5 0 3 + s 7 • realGen 5 0 4) * cl50P₁ +
        (-(s 8 • 1) + s 9 • realBlade 5 0 {1, 2} - s 10 • realBlade 5 0 {1, 3} +
            s 11 • realBlade 5 0 {1, 4} - s 12 • realGen 5 0 1 + s 13 • realGen 5 0 2 -
            s 14 • realGen 5 0 3 - s 15 • realGen 5 0 4) *
          CliffordAlgebra.involute cl50P₁ := by rfl

private lemma cl50Lift_ideal_aux {L : RealCl 5 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    {P : RealCl 5 0} {ε : ℝ} (hP : L P = matE 0 0) (hε : ε = 1 ∨ ε = -1)
    (hgen : ∀ i : Fin 5, L (realGen 5 0 i) = monoMat (cl50Sigma i) (ε • cl50Coeff₁ i))
    (i : Fin 8) :
    L (![-P, realBlade 5 0 {1, 2} * P, -(realBlade 5 0 {1, 3} * P), realBlade 5 0 {1, 4} * P,
      ε • (realGen 5 0 1 * P), -(ε • (realGen 5 0 2 * P)), ε • (realGen 5 0 3 * P),
      ε • (realGen 5 0 4 * P)] i) =
      ![-matE 0 0, (-quatQ1) • matE 0 0, quatQ2 • matE 0 0, quatQ3 • matE 0 0,
        matE 1 0, quatQ1 • matE 1 0, (-quatQ2) • matE 1 0, quatQ3 • matE 1 0] i := by
  fin_cases i <;> dsimp
  · rw [map_neg, hP]
  all_goals
    first
    | rw [lift_pair_mul_matE hP (by decide) (hgen 1) (hgen 2), ← colMat_single_quat 0 0]
    | rw [map_neg, lift_pair_mul_matE hP (by decide) (hgen 1) (hgen 3), colMat_neg,
        ← colMat_single_quat 0 0]
    | rw [lift_pair_mul_matE hP (by decide) (hgen 1) (hgen 4), ← colMat_single_quat 0 0]
    | rw [map_smul, lift_gen_mul_matE hP (hgen 1), smul_colMat, matE_eq_colMat]
    | rw [map_neg, map_smul, lift_gen_mul_matE hP (hgen 2), smul_colMat, colMat_neg,
        ← colMat_single_quat 0 1]
    | rw [map_smul, lift_gen_mul_matE hP (hgen 3), smul_colMat, ← colMat_single_quat 0 1]
    | rw [map_smul, lift_gen_mul_matE hP (hgen 4), smul_colMat, ← colMat_single_quat 0 1]
    exact quat2_col_close _ _ fun r ↦ by
      rcases hε with rfl | rfl <;> fin_cases r <;>
        simp [cl50Sigma, cl50Coeff₁, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl50Lift_idealBasis₁ (i : Fin 8) :
    cl50Lift₁ (cl50IdealBasis₁ i) =
        ![-matE 0 0, (-quatQ1) • matE 0 0, quatQ2 • matE 0 0, quatQ3 • matE 0 0,
          matE 1 0, quatQ1 • matE 1 0, (-quatQ2) • matE 1 0, quatQ3 • matE 1 0] i ∧
      cl50Lift₂ (cl50IdealBasis₁ i) = 0 := by
  have hP := cl50Lift_cl50P₁_and_P₃.1
  refine ⟨?_, by rw [cl50IdealBasis₁_def]; fin_cases i <;> simp [hP.2]⟩
  simpa [cl50IdealBasis₁_def] using cl50Lift_ideal_aux hP.1 (Or.inl rfl)
    (fun k ↦ by rw [one_smul]; exact cl50Lift₁_gen k) i

private lemma cl50Lift_idealBasis₂ (i : Fin 8) :
    cl50Lift₁ (cl50IdealBasis₂ i) = 0 ∧
      cl50Lift₂ (cl50IdealBasis₂ i) =
        ![-matE 0 0, (-quatQ1) • matE 0 0, quatQ2 • matE 0 0, quatQ3 • matE 0 0,
          matE 1 0, quatQ1 • matE 1 0, (-quatQ2) • matE 1 0, quatQ3 • matE 1 0] i := by
  have hP := cl50Lift_cl50P₁_and_P₃.2
  refine ⟨by rw [cl50IdealBasis₂_def]; fin_cases i <;> simp [hP.1], ?_⟩
  simpa [cl50IdealBasis₂_def] using cl50Lift_ideal_aux hP.2 (Or.inr rfl)
    (fun k ↦ by rw [cl50Lift₂_gen]; congr 1; exact funext fun r ↦ by simp [cl50Coeff₂_eq_neg]) i

private lemma quat2_sum_ideal (L : RealCl 5 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (B : Fin 8 → RealCl 5 0)
    (hB : ∀ i : Fin 8, L (B i) =
      ![-matE 0 0, (-quatQ1) • matE 0 0, quatQ2 • matE 0 0, quatQ3 • matE 0 0,
        matE 1 0, quatQ1 • matE 1 0, (-quatQ2) • matE 1 0, quatQ3 • matE 1 0] i)
    (s : Fin 8 → ℝ) :
    L (∑ i : Fin 8, s i • B i) =
      colMat 0 ![⟨-s 0, -s 1, s 2, s 3⟩, ⟨s 4, s 5, -s 6, s 7⟩] := by
  rw [map_sum]; simp_rw [map_smul, hB]; rw [Fin.sum_univ_eight]
  apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
    simp [colMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl50Lift_spinor_pair (s : Fin 16 → ℝ) :
    cl50Lift₁ (cl50Spinor s) =
        colMat 0 ![⟨-s 0, -s 1, s 2, s 3⟩, ⟨s 4, s 5, -s 6, s 7⟩] ∧
      cl50Lift₂ (cl50Spinor s) =
        colMat 0 ![⟨-s 8, -s 9, s 10, s 11⟩, ⟨s 12, s 13, -s 14, s 15⟩] := by
  have hspin : cl50Spinor s =
      (∑ i : Fin 8, s (Fin.castAdd 8 i) • cl50IdealBasis₁ i) +
        ∑ i : Fin 8, s (Fin.natAdd 8 i) • cl50IdealBasis₂ i := by
    rw [cl50Spinor_def, involute_cl50P₁, Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp only [cl50IdealBasis₁_def, cl50IdealBasis₂_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_neg,
      add_assoc]
    rfl
  have hz₁ : cl50Lift₁ (∑ i : Fin 8, s (Fin.natAdd 8 i) • cl50IdealBasis₂ i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, (cl50Lift_idealBasis₂ i).1, smul_zero]
  have hz₂ : cl50Lift₂ (∑ i : Fin 8, s (Fin.castAdd 8 i) • cl50IdealBasis₁ i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, (cl50Lift_idealBasis₁ i).2, smul_zero]
  rw [hspin, map_add, map_add, hz₁, hz₂, add_zero, zero_add]
  exact ⟨quat2_sum_ideal cl50Lift₁ cl50IdealBasis₁ (fun i ↦ (cl50Lift_idealBasis₁ i).1)
      (fun i ↦ s (Fin.castAdd 8 i)),
    quat2_sum_ideal cl50Lift₂ cl50IdealBasis₂ (fun i ↦ (cl50Lift_idealBasis₂ i).2)
      (fun i ↦ s (Fin.natAdd 8 i))⟩

/-- Row 4: canonical $\mathbb{R}$-algebra isomorphism
$Cl_{5,0} \simeq_{\mathbb{R}} M_2(\mathbb{H}) \times M_2(\mathbb{H})$. -/
noncomputable def cl50AlgEquiv :
    RealCl 5 0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] × Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenEquivRealProd (p := 5) (q := 0) (d := 2) (D := ℍ[ℝ]) 0 cl50Sigma cl50Coeff₁ cl50_hinv
    cl50_hsq₁ cl50_hcomm cl50_hanti₁ cl50_hadj₁ cl50Sigma (fun i r ↦ -cl50Coeff₁ i r) cl50_hinv
    (negCoeff_sq (TauCeti.realCliffordWeight 5 0) cl50_hsq₁) cl50_hcomm
    (negCoeff_anti cl50_hanti₁) (negCoeff_adj (TauCeti.realCliffordWeight 5 0) cl50_hadj₁)
    (by rw [finrank_quaternion_real]; norm_num) fun v₁ v₂ ↦ by
      let s : Fin 16 → ℝ :=
        ![-(v₁ 0).re, -(v₁ 0).imI, (v₁ 0).imJ, (v₁ 0).imK,
          (v₁ 1).re, (v₁ 1).imI, -(v₁ 1).imJ, (v₁ 1).imK,
          -(v₂ 0).re, -(v₂ 0).imI, (v₂ 0).imJ, (v₂ 0).imK,
          (v₂ 1).re, (v₂ 1).imI, -(v₂ 1).imJ, (v₂ 1).imK]
      have h := cl50Lift_spinor_pair s
      exact ⟨cl50Spinor s, h.1.trans (quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [s]),
        h.2.trans (quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [s])⟩

private lemma cl50AlgEquiv_apply_eq (x : RealCl 5 0) :
    cl50AlgEquiv x = (cl50Lift₁ x, cl50Lift₂ x) :=
  monoGenEquivRealProd_apply (p := 5) (q := 0) (d := 2) (D := ℍ[ℝ]) 0 cl50Sigma cl50Coeff₁
    cl50_hinv cl50_hsq₁ cl50_hcomm cl50_hanti₁ cl50_hadj₁ cl50Sigma _ cl50_hinv _ cl50_hcomm _ _
    _ _ x

@[simp]
theorem cl50AlgEquiv_cl50P₁ : cl50AlgEquiv cl50P₁ = (matE 0 0, 0) := by
  rw [cl50AlgEquiv_apply_eq, cl50Lift_cl50P₁_and_P₃.1.1, cl50Lift_cl50P₁_and_P₃.1.2]

@[simp]
theorem cl50AlgEquiv_cl50P₃ : cl50AlgEquiv cl50P₃ = (0, matE 0 0) := by
  rw [cl50AlgEquiv_apply_eq, cl50Lift_cl50P₁_and_P₃.2.1, cl50Lift_cl50P₁_and_P₃.2.2]

/-- Row 1: `cl50P₁` and `cl50P₃` are primitive idempotents in $Cl_{5,0}$. -/
theorem isPrimitiveIdempotent_cl50P₁ : TauCeti.IsPrimitiveIdempotent cl50P₁ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE 0 cl50AlgEquiv cl50AlgEquiv_cl50P₁

theorem isPrimitiveIdempotent_cl50P₃ : TauCeti.IsPrimitiveIdempotent cl50P₃ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE_snd 0 cl50AlgEquiv cl50AlgEquiv_cl50P₃

/-- Row 4: $4 \times 4$ quaternionic block-diagonal generator matrices for $Cl_{5,0}$ (`lines
674–679`). -/
theorem cl50_blockDiag_gen :
    blockDiagAlgHom ℝ 2 (cl50AlgEquiv (realGen 5 0 0)) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      blockDiagAlgHom ℝ 2 (cl50AlgEquiv (realGen 5 0 1)) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 0 - matE 2 3 - matE 3 2 ∧
      blockDiagAlgHom ℝ 2 (cl50AlgEquiv (realGen 5 0 2)) =
        quatQ1 • ((matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 - matE 2 3 + matE 3 2) ∧
      blockDiagAlgHom ℝ 2 (cl50AlgEquiv (realGen 5 0 3)) =
        quatQ2 • ((matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) - matE 1 0 - matE 2 3 + matE 3 2) ∧
      blockDiagAlgHom ℝ 2 (cl50AlgEquiv (realGen 5 0 4)) =
        quatQ3 • (-(matE 0 1 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) + matE 1 0 + matE 2 3 - matE 3 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [cl50AlgEquiv_apply_eq, cl50Lift₁_gen, cl50Lift₂_gen, blockDiagAlgHom_monoMat,
      monoMat_eq_sum_matE, Fin.sum_univ_four]
    simp only [cl50Sigma, cl50Coeff₁, cl50Coeff₂, Nat.reduceMul]
    dsimp [Fin.cast]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_neg, neg_smul, one_smul,
      sub_eq_add_neg]

/-- Row 2: corner ring isomorphism $P_1 Cl_{5,0} P_1 \simeq \mathbb{H}$. -/
noncomputable def cl50CornerRingEquiv : isIdempotentElem_cl50P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapProdMatE 0 cl50AlgEquiv.toRingEquiv isIdempotentElem_cl50P₁
    cl50AlgEquiv_cl50P₁

@[simp]
theorem cl50CornerRingEquiv_apply (x : isIdempotentElem_cl50P₁.Corner) :
    cl50CornerRingEquiv x = (cl50AlgEquiv x.1).1 0 0 :=
  cornerRingEquivOfMapProdMatE_apply 0 cl50AlgEquiv.toRingEquiv isIdempotentElem_cl50P₁
    cl50AlgEquiv_cl50P₁ x

/-- Row 2: two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_{23} P_1,
P_1 \mathbf{e}_{24} P_1, P_1 \mathbf{e}_{25} P_1\}$ mapping to
$\{(E_{11}, 0), (-q_1 E_{11}, 0), (-q_2 E_{11}, 0), (q_3 E_{11}, 0)\}$. -/
theorem cl50_corner_basis :
    cl50AlgEquiv (cl50P₁ * 1 * cl50P₁) = ((1 : ℍ[ℝ]) • matE 0 0, 0) ∧
      cl50AlgEquiv (cl50P₁ * realBlade 5 0 {1, 2} * cl50P₁) = ((-quatQ1) • matE 0 0, 0) ∧
      cl50AlgEquiv (cl50P₁ * realBlade 5 0 {1, 3} * cl50P₁) = ((-quatQ2) • matE 0 0, 0) ∧
      cl50AlgEquiv (cl50P₁ * realBlade 5 0 {1, 4} * cl50P₁) = (quatQ3 • matE 0 0, 0) := by
  have hmul : ∀ (b : RealCl 5 0) (q : ℍ[ℝ]),
      cl50Lift₁ (b * cl50P₁) = q • matE 0 0 → cl50Lift₂ (b * cl50P₁) = 0 →
      cl50AlgEquiv (cl50P₁ * b * cl50P₁) = (q • matE 0 0, 0) := fun b q h1 h2 ↦ by
    rw [mul_assoc, map_mul, cl50AlgEquiv_cl50P₁, cl50AlgEquiv_apply_eq, h1, h2]
    exact Prod.ext (matE00_mul_smul_matE00 q) (mul_zero 0)
  refine ⟨by rw [mul_one, isIdempotentElem_cl50P₁.eq, cl50AlgEquiv_cl50P₁, one_smul],
    hmul _ _ (cl50Lift_idealBasis₁ 1).1 (cl50Lift_idealBasis₁ 1).2, ?_,
    hmul _ _ (cl50Lift_idealBasis₁ 3).1 (cl50Lift_idealBasis₁ 3).2⟩
  refine hmul _ _ ?_ ?_
  · simpa [cl50IdealBasis₁_def, ← neg_smul] using congrArg Neg.neg (cl50Lift_idealBasis₁ 2).1
  · simpa [cl50IdealBasis₁_def] using (cl50Lift_idealBasis₁ 2).2

private lemma scalarTrace_cl50P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 5 0) cl50P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl50P₁_eq, ← realBlade_singleton]
  exact scalarTrace_involutionFactor_mul2_real (by decide) (by decide) (by decide)

private lemma scalarTrace_cl50P₃ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 5 0) cl50P₃ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [← involute_cl50P₁, CliffordAlgebra.scalarTrace_involute]; exact scalarTrace_cl50P₁

private lemma cl50_ideal_span_aux (L : RealCl 5 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (B : Fin 8 → RealCl 5 0) (P : RealCl 5 0) (hP : IsIdempotentElem P)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 5 0) P = (2 : ℝ)⁻¹ ^ 2)
    (hB : ∀ i : Fin 8, L (B i) =
      ![-matE 0 0, (-quatQ1) • matE 0 0, quatQ2 • matE 0 0, quatQ3 • matE 0 0,
        matE 1 0, quatQ1 • matE 1 0, (-quatQ2) • matE 1 0, quatQ3 • matE 1 0] i)
    (hmem : ∀ i : Fin 8, B i ∈ (Ideal.span {P} : Ideal (RealCl 5 0))) :
    LinearIndependent ℝ B ∧
      Submodule.span ℝ (Set.range B) =
        (Ideal.span {P} : Ideal (RealCl 5 0)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ B := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : L (∑ i : Fin 8, g i • B i) = 0 := by rw [hg, map_zero]
    rw [quat2_sum_ideal L B hB g] at h0
    have h00 : (⟨-g 0, -g 1, g 2, g 3⟩ : ℍ[ℝ]) = 0 := by simpa using congrFun (congrFun h0 0) 0
    have h10 : (⟨g 4, g 5, -g 6, g 7⟩ : ℍ[ℝ]) = 0 := by simpa using congrFun (congrFun h0 1) 0
    rcases QuaternionAlgebra.ext_iff.mp h00 with ⟨_, _, _, _⟩
    rcases QuaternionAlgebra.ext_iff.mp h10 with ⟨_, _, _, _⟩
    intro i; fin_cases i <;> simp_all
  exact linearIndependent_and_span_realCl hP (by omega) (by norm_num) htr hmem hli

/-- Row 3: `cl50IdealBasis₁` spans the minimal left ideal $Cl_{5,0} P_1$, generated by
$\{\mathbf{e}_{25} P_1, \mathbf{e}_5 P_1\}$. -/
theorem cl50_ideal_span₁ :
    LinearIndependent ℝ cl50IdealBasis₁ ∧
      Submodule.span ℝ (Set.range cl50IdealBasis₁) =
        (Ideal.span {cl50P₁} : Ideal (RealCl 5 0)).restrictScalars ℝ ∧
      (Ideal.span {realBlade 5 0 {1, 4} * cl50P₁, realGen 5 0 4 * cl50P₁} :
        Ideal (RealCl 5 0)) = Ideal.span {cl50P₁} := by
  have hmem : ∀ i : Fin 8, cl50IdealBasis₁ i ∈ (Ideal.span {cl50P₁} : Ideal (RealCl 5 0)) := by
    rw [cl50IdealBasis₁_def]; intro i; fin_cases i
    · exact Submodule.neg_mem _ (Ideal.subset_span rfl)
    all_goals first
      | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨hli, hsp⟩ := cl50_ideal_span_aux cl50Lift₁ cl50IdealBasis₁ cl50P₁
    isIdempotentElem_cl50P₁ scalarTrace_cl50P₁ (fun i ↦ (cl50Lift_idealBasis₁ i).1) hmem
  exact ⟨hli, hsp, ideal_span_two_mul_left (realBlade 5 0 {1, 4}) (realGen 5 0 4) cl50P₁ (by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one])⟩

/-- Row 3: `cl50IdealBasis₂` spans the minimal left ideal $Cl_{5,0} P_3$, generated by
$\{\widehat{\mathbf{e}_{25} P_1}, \widehat{\mathbf{e}_5 P_1}\}$. -/
theorem cl50_ideal_span₂ :
    LinearIndependent ℝ cl50IdealBasis₂ ∧
      Submodule.span ℝ (Set.range cl50IdealBasis₂) =
        (Ideal.span {cl50P₃} : Ideal (RealCl 5 0)).restrictScalars ℝ ∧
      (Ideal.span {CliffordAlgebra.involute (realBlade 5 0 {1, 4} * cl50P₁),
          CliffordAlgebra.involute (realGen 5 0 4 * cl50P₁)} : Ideal (RealCl 5 0)) =
        Ideal.span {cl50P₃} := by
  have hmem : ∀ i : Fin 8, cl50IdealBasis₂ i ∈ (Ideal.span {cl50P₃} : Ideal (RealCl 5 0)) := by
    rw [cl50IdealBasis₂_def]; intro i; fin_cases i
    · exact Submodule.neg_mem _ (Ideal.subset_span rfl)
    all_goals first
      | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨hli, hsp⟩ := cl50_ideal_span_aux cl50Lift₂ cl50IdealBasis₂ cl50P₃
    isIdempotentElem_cl50P₃ scalarTrace_cl50P₃ (fun i ↦ (cl50Lift_idealBasis₂ i).2) hmem
  have hi25 : CliffordAlgebra.involute (realBlade 5 0 {1, 4} * cl50P₁) =
      realBlade 5 0 {1, 4} * cl50P₃ := by
    rw [map_mul, involute_cl50P₁, involute_realBlade]; norm_num
  have hi5 : CliffordAlgebra.involute (realGen 5 0 4 * cl50P₁) =
      (-realGen 5 0 4) * cl50P₃ := by
    rw [map_mul, involute_cl50P₁, realGen_def, CliffordAlgebra.involute_ι]
  rw [hi25, hi5]
  exact ⟨hli, hsp, ideal_span_two_mul_left (realBlade 5 0 {1, 4}) (-realGen 5 0 4) cl50P₃ (by
    rw [neg_mul_neg, realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one])⟩

/-- Row 6: $4 \times 4$ quaternionic block-diagonal spinor matrix $\hat{\Psi}$ for $Cl_{5,0}$
(`lines 708–712`). -/
theorem cl50_blockDiag_spinor (s : Fin 16 → ℝ) :
    blockDiagAlgHom ℝ 2 (cl50AlgEquiv (cl50Spinor s)) =
      (-algebraMap ℝ ℍ[ℝ] (s 0) - s 1 • quatQ1 + s 2 • quatQ2 + s 3 • quatQ3) •
          (matE 0 0 : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) +
        (algebraMap ℝ ℍ[ℝ] (s 4) + s 5 • quatQ1 - s 6 • quatQ2 + s 7 • quatQ3) • matE 1 0 +
        (-algebraMap ℝ ℍ[ℝ] (s 8) - s 9 • quatQ1 + s 10 • quatQ2 + s 11 • quatQ3) • matE 2 2 +
        (algebraMap ℝ ℍ[ℝ] (s 12) + s 13 • quatQ1 - s 14 • quatQ2 + s 15 • quatQ3) •
          matE 3 2 := by
  rw [cl50AlgEquiv_apply_eq, (cl50Lift_spinor_pair s).1, (cl50Lift_spinor_pair s).2,
    blockDiagAlgHom_colMat_two]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    · congr 1; apply QuaternionAlgebra.ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

/-- Row 7: squared Hermitian spinor norm
$\langle \widetilde{\Psi} \Psi \rangle_0 = \frac{1}{4}(s_1^2 + \cdots + s_{16}^2)$ in
$Cl_{5,0}$. -/
theorem cl50Spinor_normSq (s : Fin 16 → ℝ) :
    realSpinorNormSq 5 0 (cl50Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 5 0)
          (CliffordAlgebra.reverse (cl50Spinor s) * cl50Spinor s) ∧
      realSpinorNormSq 5 0 (cl50Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 16, s i ^ 2 := by
  refine ⟨realSpinorNormSq_zero_right 5 (cl50Spinor s), ?_⟩
  let v₁ : Fin 2 → ℍ[ℝ] := ![⟨-s 0, -s 1, s 2, s 3⟩, ⟨s 4, s 5, -s 6, s 7⟩]
  let v₂ : Fin 2 → ℍ[ℝ] := ![⟨-s 8, -s 9, s 10, s 11⟩, ⟨s 12, s 13, -s 14, s 15⟩]
  have hv₁ : ∑ r : Fin 2, star (v₁ r) * v₁ r =
      algebraMap ℝ ℍ[ℝ] (∑ i : Fin 8, s (Fin.castAdd 8 i) ^ 2) := by
    rw [Fin.sum_univ_two, star_mul_self_quat, star_mul_self_quat, ← map_add, Fin.sum_univ_eight]
    dsimp [v₁]; congr 1; ring
  have hv₂ : ∑ r : Fin 2, star (v₂ r) * v₂ r =
      algebraMap ℝ ℍ[ℝ] (∑ i : Fin 8, s (Fin.natAdd 8 i) ^ 2) := by
    rw [Fin.sum_univ_two, star_mul_self_quat, star_mul_self_quat, ← map_add, Fin.sum_univ_eight]
    dsimp [v₂]; congr 1; ring
  have hinj : Function.Injective (AlgHom.prod cl50Lift₁ cl50Lift₂) := fun x y h ↦
    cl50AlgEquiv.injective (by simpa [cl50AlgEquiv_apply_eq] using h)
  have hnorm := realSpinorNormSq_semisimple_of_colMat cl50Lift₁ cl50Lift₂ hinj cl50Lift₁_adj
    cl50Lift₂_adj cl50Lift_cl50P₁_and_P₃.1 cl50Lift_cl50P₁_and_P₃.2 scalarTrace_cl50P₁
    scalarTrace_cl50P₃ (cl50Lift_spinor_pair s) hv₁ hv₂
  rw [hnorm, show ((2 : ℝ)⁻¹) ^ 2 = 4⁻¹ by norm_num,
    ← Fin.sum_univ_add (fun i : Fin (8 + 8) ↦ s i ^ 2)]

/-! ### Part 2: $Cl_{4,1}[\mathbb{C}(4)]$ (Table VII Part A, column 2) -/

/-- Row 1: mutually annihilating idempotent quadruple
`P_ε = ¼(1 ± e₁)(1 ± e₂₅)` in $Cl_{4,1}$. -/
noncomputable def cl41P (ε : Fin 2 → Bool) : RealCl 4 1 :=
  involutionCube ![realGen 4 1 0, realBlade 4 1 {1, 4}] ε

theorem cl41P_def (ε : Fin 2 → Bool) :
    cl41P ε = involutionCube ![realGen 4 1 0, realBlade 4 1 {1, 4}] ε := by rfl

/-- Complete orthogonal idempotent family for $Cl_{4,1}$. -/
theorem completeOrthogonalIdempotents_cl41P : CompleteOrthogonalIdempotents cl41P :=
  completeOrthogonalIdempotents_two
    (by rw [← realBlade_singleton]; exact realBlade_sq_one_of_sign (by decide))
    (realBlade_sq_one_of_sign (by decide))
    (by rw [← realBlade_singleton]; exact commute_realBlade_of_sign (by decide))

/-- First primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{25})$. -/
noncomputable def cl41P₁ : RealCl 4 1 := cl41P ![true, true]
/-- Second primitive idempotent $P_2 = \frac{1}{4}(1 + \mathbf{e}_1)(1 - \mathbf{e}_{25})$. -/
noncomputable def cl41P₂ : RealCl 4 1 := cl41P ![true, false]
/-- Third primitive idempotent $P_3 = \frac{1}{4}(1 - \mathbf{e}_1)(1 + \mathbf{e}_{25})$. -/
noncomputable def cl41P₃ : RealCl 4 1 := cl41P ![false, true]
/-- Fourth primitive idempotent $P_4 = \frac{1}{4}(1 - \mathbf{e}_1)(1 - \mathbf{e}_{25})$. -/
noncomputable def cl41P₄ : RealCl 4 1 := cl41P ![false, false]

theorem cl41P₁_def : cl41P₁ = cl41P ![true, true] := by rfl
theorem cl41P₂_def : cl41P₂ = cl41P ![true, false] := by rfl
theorem cl41P₃_def : cl41P₃ = cl41P ![false, true] := by rfl
theorem cl41P₄_def : cl41P₄ = cl41P ![false, false] := by rfl

theorem cl41P₁_eq :
    cl41P₁ =
      involutionFactor (realGen 4 1 0) true * involutionFactor (realBlade 4 1 {1, 4}) true :=
  involutionCube_two_eq _ _ true true

theorem isIdempotentElem_cl41P₁ : IsIdempotentElem cl41P₁ :=
  completeOrthogonalIdempotents_cl41P.idem ![true, true]

private def cl41Sigma : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 0, 3, 2]]

private noncomputable def cl41Coeff : Fin 5 → Fin 4 → ℂ :=
  ![![1, -1, -1, 1], ![1, 1, 1, 1], ![1, -1, 1, -1],
    ![-Complex.I, Complex.I, Complex.I, -Complex.I], ![-1, 1, -1, 1]]

private lemma cl41_hinv (i : Fin 5) (r : Fin 4) : cl41Sigma i (cl41Sigma i r) = r := by
  fin_cases i <;> fin_cases r <;> rfl

private lemma cl41_hcomm (i j : Fin 5) (_hij : i ≠ j) (r : Fin 4) :
    cl41Sigma j (cl41Sigma i r) = cl41Sigma i (cl41Sigma j r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> rfl

private lemma cl41_hsq (i : Fin 5) (r : Fin 4) :
    cl41Coeff i r * cl41Coeff i (cl41Sigma i r) =
      algebraMap ℝ ℂ (TauCeti.realCliffordWeight 4 1 i) := by
  fin_cases i <;> fin_cases r <;>
    simp [cl41Sigma, cl41Coeff, TauCeti.realCliffordWeight_of_lt,
      TauCeti.realCliffordWeight_of_le, Complex.I_mul_I]

private lemma cl41_hanti (i j : Fin 5) (hij : i ≠ j) (r : Fin 4) :
    cl41Coeff i r * cl41Coeff j (cl41Sigma i r) +
      cl41Coeff j r * cl41Coeff i (cl41Sigma j r) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> simp [cl41Sigma, cl41Coeff])

private lemma cl41_hadj (i : Fin 5) (r : Fin 4) :
    star (cl41Coeff i (cl41Sigma i r)) = TauCeti.realCliffordWeight 4 1 i • cl41Coeff i r := by
  fin_cases i <;> fin_cases r <;>
    simp [cl41Sigma, cl41Coeff, TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]

private noncomputable def cl41Lift : RealCl 4 1 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenLiftReal cl41Sigma cl41Coeff cl41_hinv cl41_hsq cl41_hcomm cl41_hanti

private lemma cl41Lift_gen (i : Fin 5) :
    cl41Lift (realGen 4 1 i) = monoMat (cl41Sigma i) (cl41Coeff i) :=
  monoGenLiftReal_gen (p := 4) (q := 1) cl41Sigma cl41Coeff cl41_hinv cl41_hsq cl41_hcomm
    cl41_hanti i

private lemma cl41Lift_adj (i : Fin 5) :
    (cl41Lift (realGen 4 1 i))ᴴ = TauCeti.realCliffordWeight 4 1 i • cl41Lift (realGen 4 1 i) :=
  monoGenLiftReal_adj (p := 4) (q := 1) cl41Sigma cl41Coeff cl41_hinv cl41_hsq cl41_hcomm
    cl41_hanti cl41_hadj i

private lemma cl41Lift_cl41P₁ : cl41Lift cl41P₁ = matE 0 0 := by
  have he14 : cl41Lift (realBlade 4 1 {1, 4}) = monoMat id ![1, -1, 1, -1] := by
    rw [realBlade_pair (by decide : (1 : Fin 5) < 4), map_mul, cl41Lift_gen, cl41Lift_gen,
      monoMat_mul_monoMat]
    congr 1 <;> funext r <;> fin_cases r <;> simp [cl41Sigma, cl41Coeff]
  have he0 : cl41Lift (realGen 4 1 0) = monoMat id ![1, -1, -1, 1] := by
    rw [cl41Lift_gen 0]; congr 1; funext r; fin_cases r <;> rfl
  rw [cl41P₁_eq, lift_idem2_diag cl41Lift he0 he14]
  exact smul_monoMat_id_eq_matE_zero _ _ (by simp; norm_num) fun r hr ↦ by
    fin_cases r <;> first | exact absurd rfl hr | simp

private lemma cl41_colBasis_re (i : Fin 4) :
    cl41Lift (![cl41P₁, realGen 4 1 1 * cl41P₁, realGen 4 1 2 * cl41P₁,
      realBlade 4 1 {1, 2} * cl41P₁] i) = colMat 0 (Pi.single i 1) := by
  fin_cases i <;> dsimp
  · exact cl41Lift_cl41P₁.trans (matE_eq_colMat 0 0)
  · rw [lift_gen_mul_matE cl41Lift_cl41P₁ (cl41Lift_gen 1)]
    congr 1; funext r; fin_cases r <;> simp [cl41Sigma, cl41Coeff]
  · rw [lift_gen_mul_matE cl41Lift_cl41P₁ (cl41Lift_gen 2)]
    congr 1; funext r; fin_cases r <;> simp [cl41Sigma, cl41Coeff]
  · rw [lift_pair_mul_matE cl41Lift_cl41P₁ (by decide) (cl41Lift_gen 1) (cl41Lift_gen 2)]
    congr 1; funext r; fin_cases r <;> simp [cl41Sigma, cl41Coeff]

private lemma cl41_colBasis_im (i : Fin 4) :
    cl41Lift (![realBlade 4 1 {2, 3} * cl41P₁, realBlade 4 1 {1, 2, 3} * cl41P₁,
      realGen 4 1 3 * cl41P₁, realBlade 4 1 {1, 3} * cl41P₁] i) =
      colMat 0 (Pi.single i Complex.I) := by
  fin_cases i <;> dsimp
  · rw [lift_pair_mul_matE cl41Lift_cl41P₁ (by decide) (cl41Lift_gen 2) (cl41Lift_gen 3)]
    congr 1; funext r; fin_cases r <;> simp [cl41Sigma, cl41Coeff]
  · rw [realBlade_triple (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3),
      map_mul, map_mul, map_mul, cl41Lift_cl41P₁, cl41Lift_gen, cl41Lift_gen, cl41Lift_gen,
      matE_eq_colMat, mul_assoc, mul_assoc, monoMat_mul_colMat, monoMat_mul_colMat,
      monoMat_mul_colMat]
    congr 1; funext r; fin_cases r <;> simp [cl41Sigma, cl41Coeff, Pi.single_apply]
  · rw [lift_gen_mul_matE cl41Lift_cl41P₁ (cl41Lift_gen 3)]
    congr 1; funext r; fin_cases r <;> simp [cl41Sigma, cl41Coeff]
  · rw [lift_pair_mul_matE cl41Lift_cl41P₁ (by decide) (cl41Lift_gen 1) (cl41Lift_gen 3)]
    congr 1; funext r; fin_cases r <;> simp [cl41Sigma, cl41Coeff]

/-- Row 4: canonical $\mathbb{R}$-algebra isomorphism
$Cl_{4,1} \simeq_{\mathbb{R}} M_4(\mathbb{C})$. -/
noncomputable def cl41AlgEquiv : RealCl 4 1 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  monoGenEquivReal (p := 4) (q := 1) (d := 4) (D := ℂ) 0 cl41Sigma cl41Coeff cl41_hinv
    cl41_hsq cl41_hcomm cl41_hanti cl41_hadj
    (by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]; norm_num)
    (colSpan_of_basis_real_complex 0 cl41Lift _ _ cl41_colBasis_re cl41_colBasis_im)

private lemma cl41AlgEquiv_apply_eq (x : RealCl 4 1) : cl41AlgEquiv x = cl41Lift x :=
  monoGenEquivReal_apply (p := 4) (q := 1) (d := 4) (D := ℂ) 0 cl41Sigma cl41Coeff cl41_hinv
    cl41_hsq cl41_hcomm cl41_hanti cl41_hadj _ _ x

@[simp]
theorem cl41AlgEquiv_cl41P₁ : cl41AlgEquiv cl41P₁ = matE 0 0 := by
  rw [cl41AlgEquiv_apply_eq, cl41Lift_cl41P₁]

/-- Row 1: `cl41P₁` is a primitive idempotent in $Cl_{4,1}$. -/
theorem isPrimitiveIdempotent_cl41P₁ : TauCeti.IsPrimitiveIdempotent cl41P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl41AlgEquiv cl41AlgEquiv_cl41P₁

/-- Row 4: $4 \times 4$ complex generator matrices for $Cl_{4,1}$ (`lines 684–689`). -/
theorem cl41AlgEquiv_gen :
    cl41AlgEquiv (realGen 4 1 0) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      cl41AlgEquiv (realGen 4 1 1) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 + matE 2 3 + matE 3 2 ∧
      cl41AlgEquiv (realGen 4 1 2) =
        (matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) - matE 1 3 + matE 2 0 - matE 3 1 ∧
      cl41AlgEquiv (realGen 4 1 3) =
        Complex.I • (-(matE 0 2 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 3 + matE 2 0 - matE 3 1) ∧
      cl41AlgEquiv (realGen 4 1 4) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℂ) + matE 1 0 - matE 2 3 + matE 3 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [cl41AlgEquiv_apply_eq, cl41Lift_gen, monoMat_eq_sum_matE, Fin.sum_univ_four]
    simp [cl41Sigma, cl41Coeff, smul_add, sub_eq_add_neg]

/-- Row 2: corner ring isomorphism $P_1 Cl_{4,1} P_1 \simeq \mathbb{C}$. -/
noncomputable def cl41CornerRingEquiv : isIdempotentElem_cl41P₁.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 cl41AlgEquiv.toRingEquiv isIdempotentElem_cl41P₁ cl41AlgEquiv_cl41P₁

@[simp]
theorem cl41CornerRingEquiv_apply (x : isIdempotentElem_cl41P₁.Corner) :
    cl41CornerRingEquiv x = cl41AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl41AlgEquiv.toRingEquiv isIdempotentElem_cl41P₁
    cl41AlgEquiv_cl41P₁ x

/-- Row 2: two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_{34} P_1\}$ mapping to
$\{E_{11}, \mathrm{i} E_{11}\}$. -/
theorem cl41_corner_basis :
    cl41P₁ * 1 * cl41P₁ = cl41P₁ ∧
      cl41P₁ * realBlade 4 1 {2, 3} * cl41P₁ = realBlade 4 1 {2, 3} * cl41P₁ ∧
      cl41AlgEquiv (cl41P₁ * 1 * cl41P₁) = matE 0 0 ∧
      cl41AlgEquiv (cl41P₁ * realBlade 4 1 {2, 3} * cl41P₁) =
        Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : cl41P₁ * 1 * cl41P₁ = cl41P₁ := by rw [mul_one, isIdempotentElem_cl41P₁.eq]
  have he34 : cl41AlgEquiv (realBlade 4 1 {2, 3} * cl41P₁) =
      Complex.I • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have h := cl41_colBasis_im 0
    dsimp at h
    rw [← cl41AlgEquiv_apply_eq] at h
    rw [h, matE_eq_colMat, smul_colMat]
    congr 1; funext j; fin_cases j <;> simp
  have h2 : cl41P₁ * realBlade 4 1 {2, 3} * cl41P₁ = realBlade 4 1 {2, 3} * cl41P₁ := by
    apply cl41AlgEquiv.injective
    rw [mul_assoc, map_mul, cl41AlgEquiv_cl41P₁, he34, mul_smul_comm,
      (isIdempotentElem_matE (0 : Fin 4)).eq]
  refine ⟨h1, h2, by rw [h1, cl41AlgEquiv_cl41P₁], by rw [h2, he34]⟩

/-- Row 3 / Row 5: 8-element real basis of the minimal left ideal $Cl_{4,1} P_1$. -/
noncomputable def cl41IdealBasis : Fin 8 → RealCl 4 1 :=
  ![cl41P₁, realBlade 4 1 {2, 3} * cl41P₁, realGen 4 1 1 * cl41P₁,
    realBlade 4 1 {1, 2, 3} * cl41P₁, realGen 4 1 2 * cl41P₁, -(realGen 4 1 3 * cl41P₁),
    realBlade 4 1 {1, 2} * cl41P₁, -(realBlade 4 1 {1, 3} * cl41P₁)]

theorem cl41IdealBasis_def :
    cl41IdealBasis =
      ![cl41P₁, realBlade 4 1 {2, 3} * cl41P₁, realGen 4 1 1 * cl41P₁,
        realBlade 4 1 {1, 2, 3} * cl41P₁, realGen 4 1 2 * cl41P₁, -(realGen 4 1 3 * cl41P₁),
        realBlade 4 1 {1, 2} * cl41P₁, -(realBlade 4 1 {1, 3} * cl41P₁)] := by rfl

/-- Row 5: general spinor $\Psi$ in $Cl_{4,1}$ (`lines 701–702`). -/
noncomputable def cl41Spinor (s : Fin 8 → ℝ) : RealCl 4 1 :=
  (s 0 • 1 + s 1 • realBlade 4 1 {2, 3} + s 2 • realGen 4 1 1 + s 3 • realBlade 4 1 {1, 2, 3} +
    s 4 • realGen 4 1 2 - s 5 • realGen 4 1 3 + s 6 • realBlade 4 1 {1, 2} -
    s 7 • realBlade 4 1 {1, 3}) * cl41P₁

theorem cl41Spinor_def (s : Fin 8 → ℝ) :
    cl41Spinor s =
      (s 0 • 1 + s 1 • realBlade 4 1 {2, 3} + s 2 • realGen 4 1 1 +
        s 3 • realBlade 4 1 {1, 2, 3} + s 4 • realGen 4 1 2 - s 5 • realGen 4 1 3 +
        s 6 • realBlade 4 1 {1, 2} - s 7 • realBlade 4 1 {1, 3}) * cl41P₁ := by rfl

private lemma cl41Spinor_eq_sum (s : Fin 8 → ℝ) :
    cl41Spinor s = ∑ i : Fin 8, s i • cl41IdealBasis i := by
  rw [cl41Spinor_def, Fin.sum_univ_eight]
  simp only [cl41IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_neg, add_assoc]

private lemma cl41AlgEquiv_spinor_col (s : Fin 8 → ℝ) :
    cl41AlgEquiv (cl41Spinor s) =
      colMat 0 ![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) + Complex.I * s 3,
        (s 4 : ℂ) - Complex.I * s 5, (s 6 : ℂ) - Complex.I * s 7] := by
  rw [cl41Spinor_eq_sum, map_sum, Fin.sum_univ_eight]
  have hr := cl41_colBasis_re
  have hi := cl41_colBasis_im
  simp only [← cl41AlgEquiv_apply_eq] at hr hi
  have h0 := hr 0; have h2 := hr 1; have h4 := hr 2; have h6 := hr 3
  have h1 := hi 0; have h3 := hi 1; have h5 := hi 2; have h7 := hi 3
  dsimp at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [cl41IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_smul, map_neg, h0, h1, h2, h3, h4, h5, h6, h7, colMat_neg, smul_colMat, colMat_add]
  congr 1; funext r; fin_cases r <;> apply Complex.ext <;> simp [mul_comm]

/-- Row 6: $4 \times 4$ complex column-matrix spinor $\hat{\Psi}$ for $Cl_{4,1}$
(`lines 716–719`). -/
theorem cl41AlgEquiv_spinor (s : Fin 8 → ℝ) :
    cl41AlgEquiv (cl41Spinor s) =
      ((s 0 : ℂ) + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((s 2 : ℂ) + Complex.I * s 3) • matE 1 0 +
        ((s 4 : ℂ) - Complex.I * s 5) • matE 2 0 +
        ((s 6 : ℂ) - Complex.I * s 7) • matE 3 0 := by
  rw [cl41AlgEquiv_spinor_col, colMat_eq_sum_matE, Fin.sum_univ_four]; simp [add_assoc]

private lemma scalarTrace_cl41P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 4 1) cl41P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl41P₁_eq, ← realBlade_singleton]
  exact scalarTrace_involutionFactor_mul2_real (by decide) (by decide) (by decide)

/-- Row 3: `cl41IdealBasis` spans the minimal left ideal $Cl_{4,1} P_1$, generated over
$\mathbb{C}$ by $\{P_1, \mathbf{e}_2 P_1, \mathbf{e}_3 P_1, \mathbf{e}_{23} P_1\}$. -/
theorem cl41_ideal_span :
    LinearIndependent ℝ cl41IdealBasis ∧
      Submodule.span ℝ (Set.range cl41IdealBasis) =
        (Ideal.span {cl41P₁} : Ideal (RealCl 4 1)).restrictScalars ℝ ∧
      (Ideal.span {cl41P₁, realGen 4 1 1 * cl41P₁, realGen 4 1 2 * cl41P₁,
        realBlade 4 1 {1, 2} * cl41P₁} : Ideal (RealCl 4 1)) = Ideal.span {cl41P₁} := by
  have hli : LinearIndependent ℝ cl41IdealBasis := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : cl41AlgEquiv (cl41Spinor g) = 0 := by rw [cl41Spinor_eq_sum, hg, map_zero]
    rw [cl41AlgEquiv_spinor_col, ← colMat_zero 0] at h0
    have hv := colMat_injective 0 h0
    intro i; fin_cases i
    · simpa using congrArg Complex.re (congrFun hv 0)
    · simpa using congrArg Complex.im (congrFun hv 0)
    · simpa using congrArg Complex.re (congrFun hv 1)
    · simpa using congrArg Complex.im (congrFun hv 1)
    · simpa using congrArg Complex.re (congrFun hv 2)
    · simpa using congrArg Complex.im (congrFun hv 2)
    · simpa using congrArg Complex.re (congrFun hv 3)
    · simpa using congrArg Complex.im (congrFun hv 3)
  have hmem : ∀ i : Fin 8, cl41IdealBasis i ∈ (Ideal.span {cl41P₁} : Ideal (RealCl 4 1)) := by
    rw [cl41IdealBasis_def]; intro i; fin_cases i
    · exact Ideal.subset_span rfl
    all_goals first
      | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨_, hsp⟩ := linearIndependent_and_span_realCl isIdempotentElem_cl41P₁
    (by omega) (by norm_num) scalarTrace_cl41P₁ hmem hli
  refine ⟨hli, hsp, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact Ideal.subset_span rfl
    all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rintro _ rfl; exact Ideal.subset_span (Set.mem_insert _ _)

/-- Row 7: squared Hermitian spinor norm
$-\langle \mathbf{e}_5 \cliffordconjugate{\Psi} \mathbf{e}_5 \Psi \rangle_0 =
\frac{1}{4}(s_1^2 + \cdots + s_8^2)$ in $Cl_{4,1}$. -/
theorem cl41Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 4 1 (cl41Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 4 1)
          (realGen 4 1 4 * star (cl41Spinor s) * realGen 4 1 4 * cl41Spinor s) ∧
      realSpinorNormSq 4 1 (cl41Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_negBlade_star (p := 4) (q := 1) ⟨0, rfl⟩ (cl41Spinor s)
    have h4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
    rw [negIndexFinset_one 4, h4, realBlade_singleton, show 1 * (1 + 1) / 2 = 1 by norm_num,
      pow_one, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · let v : Fin 4 → ℂ := ![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) + Complex.I * s 3,
      (s 4 : ℂ) - Complex.I * s 5, (s 6 : ℂ) - Complex.I * s 7]
    have hΨ : cl41Lift (cl41Spinor s) = colMat 0 v := by
      rw [← cl41AlgEquiv_apply_eq]; exact cl41AlgEquiv_spinor_col s
    have hv : ∑ r : Fin 4, star (v r) * v r = algebraMap ℝ ℂ (∑ i : Fin 8, s i ^ 2) := by
      rw [Fin.sum_univ_four]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        star_mul_self_complex, ← map_add, Fin.sum_univ_eight]
      congr 1; simp; ring
    have hinj : Function.Injective cl41Lift := fun x y h ↦
      cl41AlgEquiv.injective (by simpa [cl41AlgEquiv_apply_eq] using h)
    have hnorm := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl41Lift hinj cl41Lift_adj
      cl41Lift_cl41P₁ scalarTrace_cl41P₁ hΨ hv).1
    rw [hnorm, show ((2 : ℝ)⁻¹) ^ 2 = 4⁻¹ by norm_num]

/-! ### Part 3: $Cl_{3,2}[{}^2\mathbb{R}(4)]$ (Table VII Part A, bottom) -/

/-- Row 1: mutually annihilating idempotent octuple
`P_ε = ⅛(1 ± e₁)(1 ± e₂₄)(1 ± e₃₅)` in $Cl_{3,2}$. -/
noncomputable def cl32P (ε : Fin 3 → Bool) : RealCl 3 2 :=
  involutionCube ![realGen 3 2 0, realBlade 3 2 {1, 3}, realBlade 3 2 {2, 4}] ε

theorem cl32P_def (ε : Fin 3 → Bool) :
    cl32P ε =
      involutionCube ![realGen 3 2 0, realBlade 3 2 {1, 3}, realBlade 3 2 {2, 4}] ε := by rfl

/-- Complete orthogonal idempotent family for $Cl_{3,2}$. -/
theorem completeOrthogonalIdempotents_cl32P : CompleteOrthogonalIdempotents cl32P := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> dsimp
    · rw [← realBlade_singleton]; exact realBlade_sq_one_of_sign (p := 3) (q := 2) (by decide)
    · exact realBlade_sq_one_of_sign (p := 3) (q := 2) (by decide)
    · exact realBlade_sq_one_of_sign (p := 3) (q := 2) (by decide)
  · fin_cases i <;> fin_cases j <;> dsimp <;> first
      | exact absurd rfl hij
      | (try rw [← realBlade_singleton]); exact commute_realBlade_of_sign (p := 3) (q := 2)
          (by decide)

/-- First primitive idempotent $P_1$ of $Cl_{3,2}$. -/
noncomputable def cl32P₁ : RealCl 3 2 := cl32P ![true, true, true]
/-- Fifth primitive idempotent $P_5 = \widehat{P_1}$ of $Cl_{3,2}$. -/
noncomputable def cl32P₅ : RealCl 3 2 := cl32P ![false, true, true]

theorem cl32P₁_def : cl32P₁ = cl32P ![true, true, true] := by rfl
theorem cl32P₅_def : cl32P₅ = cl32P ![false, true, true] := by rfl

theorem cl32P₁_eq :
    cl32P₁ =
      involutionFactor (realGen 3 2 0) true * involutionFactor (realBlade 3 2 {1, 3}) true *
        involutionFactor (realBlade 3 2 {2, 4}) true :=
  involutionCube_three_eq _ _ _ true true true

theorem cl32P₅_eq :
    cl32P₅ =
      involutionFactor (realGen 3 2 0) false * involutionFactor (realBlade 3 2 {1, 3}) true *
        involutionFactor (realBlade 3 2 {2, 4}) true :=
  involutionCube_three_eq _ _ _ false true true

/-- Grade inversion exchanges $P_1$ and $P_5$ in $Cl_{3,2}$: $\widehat{P_1} = P_5$. -/
@[simp]
theorem involute_cl32P₁ : CliffordAlgebra.involute cl32P₁ = cl32P₅ := by
  have hi13 : CliffordAlgebra.involute (realBlade 3 2 {1, 3}) = realBlade 3 2 {1, 3} := by
    rw [involute_realBlade]; norm_num
  have hi24 : CliffordAlgebra.involute (realBlade 3 2 {2, 4}) = realBlade 3 2 {2, 4} := by
    rw [involute_realBlade]; norm_num
  rw [cl32P₁_eq, cl32P₅_eq, map_mul, map_mul, involutionFactor_true, involutionFactor_true,
    involutionFactor_true, involutionFactor_false, map_mul, map_mul, map_mul, invOf_two_realCl,
    AlgHom.commutes, map_add, map_add, map_add, map_one, realGen_def, CliffordAlgebra.involute_ι,
    hi13, hi24, ← sub_eq_add_neg]

theorem isIdempotentElem_cl32P₁ : IsIdempotentElem cl32P₁ :=
  completeOrthogonalIdempotents_cl32P.idem ![true, true, true]

theorem isIdempotentElem_cl32P₅ : IsIdempotentElem cl32P₅ :=
  completeOrthogonalIdempotents_cl32P.idem ![false, true, true]

private def cl32Sigma : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![1, 0, 3, 2], ![2, 3, 0, 1]]

private def cl32Coeff₁ : Fin 5 → Fin 4 → ℝ :=
  ![![1, -1, -1, 1], ![1, 1, 1, 1], ![1, -1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, 1, -1]]

private lemma cl32_hinv (i : Fin 5) (r : Fin 4) : cl32Sigma i (cl32Sigma i r) = r := by
  fin_cases i <;> fin_cases r <;> rfl

private lemma cl32_hcomm (i j : Fin 5) (_hij : i ≠ j) (r : Fin 4) :
    cl32Sigma j (cl32Sigma i r) = cl32Sigma i (cl32Sigma j r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> rfl

private lemma cl32_hsq₁ (i : Fin 5) (r : Fin 4) :
    cl32Coeff₁ i r * cl32Coeff₁ i (cl32Sigma i r) =
      algebraMap ℝ ℝ (TauCeti.realCliffordWeight 3 2 i) := by
  fin_cases i <;> fin_cases r <;>
    simp [cl32Sigma, cl32Coeff₁, TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]

private lemma cl32_hanti₁ (i j : Fin 5) (hij : i ≠ j) (r : Fin 4) :
    cl32Coeff₁ i r * cl32Coeff₁ j (cl32Sigma i r) +
      cl32Coeff₁ j r * cl32Coeff₁ i (cl32Sigma j r) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> norm_num [cl32Sigma, cl32Coeff₁])

private lemma cl32_hadj₁ (i : Fin 5) (r : Fin 4) :
    star (cl32Coeff₁ i (cl32Sigma i r)) = TauCeti.realCliffordWeight 3 2 i • cl32Coeff₁ i r := by
  fin_cases i <;> fin_cases r <;>
    simp [cl32Sigma, cl32Coeff₁, TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]

private noncomputable def cl32Lift₁ : RealCl 3 2 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  monoGenLiftReal cl32Sigma cl32Coeff₁ cl32_hinv cl32_hsq₁ cl32_hcomm cl32_hanti₁

private noncomputable def cl32Lift₂ : RealCl 3 2 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  negMonoLift cl32Sigma cl32Coeff₁ cl32_hinv cl32_hsq₁ cl32_hcomm cl32_hanti₁

private lemma cl32Lift₁_gen (i : Fin 5) :
    cl32Lift₁ (realGen 3 2 i) = monoMat (cl32Sigma i) (cl32Coeff₁ i) :=
  monoGenLiftReal_gen (p := 3) (q := 2) cl32Sigma cl32Coeff₁ cl32_hinv cl32_hsq₁ cl32_hcomm
    cl32_hanti₁ i

private lemma cl32Lift₂_gen (i : Fin 5) :
    cl32Lift₂ (realGen 3 2 i) = monoMat (cl32Sigma i) (fun r ↦ -cl32Coeff₁ i r) :=
  monoGenLiftReal_gen (p := 3) (q := 2) cl32Sigma (fun i r ↦ -cl32Coeff₁ i r) cl32_hinv
    (negCoeff_sq (TauCeti.realCliffordWeight 3 2) cl32_hsq₁) cl32_hcomm
    (negCoeff_anti cl32_hanti₁) i

private lemma cl32Lift₁_adj (i : Fin 5) :
    (cl32Lift₁ (realGen 3 2 i))ᴴ =
      TauCeti.realCliffordWeight 3 2 i • cl32Lift₁ (realGen 3 2 i) :=
  monoGenLiftReal_adj (p := 3) (q := 2) cl32Sigma cl32Coeff₁ cl32_hinv cl32_hsq₁ cl32_hcomm
    cl32_hanti₁ cl32_hadj₁ i

private lemma cl32Lift₂_adj (i : Fin 5) :
    (cl32Lift₂ (realGen 3 2 i))ᴴ =
      TauCeti.realCliffordWeight 3 2 i • cl32Lift₂ (realGen 3 2 i) :=
  monoGenLiftReal_adj (p := 3) (q := 2) cl32Sigma (fun i r ↦ -cl32Coeff₁ i r) cl32_hinv
    (negCoeff_sq (TauCeti.realCliffordWeight 3 2) cl32_hsq₁) cl32_hcomm
    (negCoeff_anti cl32_hanti₁) (negCoeff_adj (TauCeti.realCliffordWeight 3 2) cl32_hadj₁) i

private lemma cl32Lift_cl32P₁_and_P₅ :
    (cl32Lift₁ cl32P₁ = matE 0 0 ∧ cl32Lift₂ cl32P₁ = 0) ∧
      (cl32Lift₁ cl32P₅ = 0 ∧ cl32Lift₂ cl32P₅ = matE 0 0) := by
  have he13 : ∀ {L : RealCl 3 2 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ} {ε : ℝ}, (ε = 1 ∨ ε = -1) →
      L (realGen 3 2 1) = monoMat (cl32Sigma 1) (ε • cl32Coeff₁ 1) →
      L (realGen 3 2 3) = monoMat (cl32Sigma 3) (ε • cl32Coeff₁ 3) →
      L (realBlade 3 2 {1, 3}) = monoMat id ![1, -1, 1, -1] := fun hε g1 g3 ↦ by
    rw [realBlade_pair (by decide : (1 : Fin 5) < 3), map_mul, g1, g3, monoMat_mul_monoMat]
    congr 1 <;> funext r <;> rcases hε with rfl | rfl <;> fin_cases r <;>
      simp [cl32Sigma, cl32Coeff₁]
  have he24 : ∀ {L : RealCl 3 2 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ} {ε : ℝ}, (ε = 1 ∨ ε = -1) →
      L (realGen 3 2 2) = monoMat (cl32Sigma 2) (ε • cl32Coeff₁ 2) →
      L (realGen 3 2 4) = monoMat (cl32Sigma 4) (ε • cl32Coeff₁ 4) →
      L (realBlade 3 2 {2, 4}) = monoMat id ![1, 1, -1, -1] := fun hε g2 g4 ↦ by
    rw [realBlade_pair (by decide : (2 : Fin 5) < 4), map_mul, g2, g4, monoMat_mul_monoMat]
    congr 1 <;> funext r <;> rcases hε with rfl | rfl <;> fin_cases r <;>
      simp [cl32Sigma, cl32Coeff₁]
  have hg₁ : ∀ i : Fin 5,
      cl32Lift₁ (realGen 3 2 i) = monoMat (cl32Sigma i) ((1 : ℝ) • cl32Coeff₁ i) := fun i ↦ by
    rw [one_smul]; exact cl32Lift₁_gen i
  have hg₂ : ∀ i : Fin 5,
      cl32Lift₂ (realGen 3 2 i) = monoMat (cl32Sigma i) ((-1 : ℝ) • cl32Coeff₁ i) := fun i ↦ by
    rw [cl32Lift₂_gen]; congr 1; exact funext fun r ↦ by simp
  have he13₁ := he13 (Or.inl rfl) (hg₁ 1) (hg₁ 3); have he13₂ := he13 (Or.inr rfl) (hg₂ 1) (hg₂ 3)
  have he24₁ := he24 (Or.inl rfl) (hg₁ 2) (hg₁ 4); have he24₂ := he24 (Or.inr rfl) (hg₂ 2) (hg₂ 4)
  have hg0₁ : cl32Lift₁ (realGen 3 2 0) = monoMat id ![1, -1, -1, 1] := by
    rw [cl32Lift₁_gen 0]; congr 1; funext r; fin_cases r <;> rfl
  have hg0₂ : cl32Lift₂ (realGen 3 2 0) = monoMat id ![-1, 1, 1, -1] := by
    rw [cl32Lift₂_gen 0]; congr 1 <;> funext r <;> fin_cases r <;> simp [cl32Sigma, cl32Coeff₁]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [cl32P₁_eq, map_mul, lift_idem2_diag cl32Lift₁ hg0₁ he13₁,
      lift_invFactor_diag cl32Lift₁ _ true _ he24₁, smul_monoMat_id_mul]
    exact smul_monoMat_id_eq_matE_zero _ _ (by norm_num) fun r hr ↦ by
      fin_cases r <;> first | exact absurd rfl hr | norm_num
  · rw [cl32P₁_eq, map_mul, lift_idem2_diag cl32Lift₂ hg0₂ he13₂,
      lift_invFactor_diag cl32Lift₂ _ true _ he24₂, smul_monoMat_id_mul]
    exact smul_monoMat_id_eq_zero _ _ fun r ↦ by fin_cases r <;> norm_num
  · rw [cl32P₅_eq, map_mul, lift_idem2_diag cl32Lift₁ hg0₁ he13₁,
      lift_invFactor_diag cl32Lift₁ _ true _ he24₁, smul_monoMat_id_mul]
    exact smul_monoMat_id_eq_zero _ _ fun r ↦ by fin_cases r <;> norm_num
  · rw [cl32P₅_eq, map_mul, lift_idem2_diag cl32Lift₂ hg0₂ he13₂,
      lift_invFactor_diag cl32Lift₂ _ true _ he24₂, smul_monoMat_id_mul]
    exact smul_monoMat_id_eq_matE_zero _ _ (by norm_num) fun r hr ↦ by
      fin_cases r <;> first | exact absurd rfl hr | norm_num

/-- Row 3 / Row 5 first minimal left-ideal basis of $Cl_{3,2} P_1$. -/
noncomputable def cl32IdealBasis₁ : Fin 4 → RealCl 3 2 :=
  ![cl32P₁, realGen 3 2 1 * cl32P₁, realGen 3 2 2 * cl32P₁, realBlade 3 2 {1, 2} * cl32P₁]

/-- Row 3 / Row 5 second minimal left-ideal basis of $Cl_{3,2} P_5$. -/
noncomputable def cl32IdealBasis₂ : Fin 4 → RealCl 3 2 :=
  ![cl32P₅, CliffordAlgebra.involute (realGen 3 2 1 * cl32P₁),
    CliffordAlgebra.involute (realGen 3 2 2 * cl32P₁),
    CliffordAlgebra.involute (realBlade 3 2 {1, 2} * cl32P₁)]

theorem cl32IdealBasis₁_def :
    cl32IdealBasis₁ =
      ![cl32P₁, realGen 3 2 1 * cl32P₁, realGen 3 2 2 * cl32P₁,
        realBlade 3 2 {1, 2} * cl32P₁] := by rfl

theorem cl32IdealBasis₂_def :
    cl32IdealBasis₂ =
      ![cl32P₅, CliffordAlgebra.involute (realGen 3 2 1 * cl32P₁),
        CliffordAlgebra.involute (realGen 3 2 2 * cl32P₁),
        CliffordAlgebra.involute (realBlade 3 2 {1, 2} * cl32P₁)] := by rfl

/-- Row 5: general spinor $\Psi$ in $Cl_{3,2}$ (`lines 779–780`). -/
noncomputable def cl32Spinor (s : Fin 8 → ℝ) : RealCl 3 2 :=
  (s 0 • 1 + s 1 • realGen 3 2 1 + s 2 • realGen 3 2 2 + s 3 • realBlade 3 2 {1, 2}) * cl32P₁ +
    (s 4 • 1 - s 5 • realGen 3 2 1 - s 6 • realGen 3 2 2 + s 7 • realBlade 3 2 {1, 2}) *
      CliffordAlgebra.involute cl32P₁

theorem cl32Spinor_def (s : Fin 8 → ℝ) :
    cl32Spinor s =
      (s 0 • 1 + s 1 • realGen 3 2 1 + s 2 • realGen 3 2 2 + s 3 • realBlade 3 2 {1, 2}) *
          cl32P₁ +
        (s 4 • 1 - s 5 • realGen 3 2 1 - s 6 • realGen 3 2 2 + s 7 • realBlade 3 2 {1, 2}) *
          CliffordAlgebra.involute cl32P₁ := by rfl

private lemma cl32_involute_basis (i : Fin 4) :
    cl32IdealBasis₂ i =
      ![cl32P₅, -(realGen 3 2 1 * cl32P₅), -(realGen 3 2 2 * cl32P₅),
        realBlade 3 2 {1, 2} * cl32P₅] i := by
  rw [cl32IdealBasis₂_def]; fin_cases i <;> dsimp
  · rw [map_mul, involute_cl32P₁, realGen_def, CliffordAlgebra.involute_ι, neg_mul]
  · rw [map_mul, involute_cl32P₁, realGen_def, CliffordAlgebra.involute_ι, neg_mul]
  · rw [map_mul, involute_cl32P₁, involute_realBlade 3 2 {1, 2}]; norm_num

private lemma cl32Lift_col_aux {L : RealCl 3 2 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ} {P : RealCl 3 2}
    {ε : ℝ} (hP : L P = matE 0 0) (hε : ε = 1 ∨ ε = -1)
    (hgen : ∀ i : Fin 5, L (realGen 3 2 i) = monoMat (cl32Sigma i) (ε • cl32Coeff₁ i))
    (i : Fin 4) :
    L (![P, ε • (realGen 3 2 1 * P), ε • (realGen 3 2 2 * P), realBlade 3 2 {1, 2} * P] i) =
      colMat 0 (Pi.single i 1) := by
  fin_cases i <;> dsimp
  · exact hP.trans (matE_eq_colMat 0 0)
  · rw [map_smul, lift_gen_mul_matE hP (hgen 1), smul_colMat]
    congr 1; funext r; rcases hε with rfl | rfl <;> fin_cases r <;>
      simp [cl32Sigma, cl32Coeff₁]
  · rw [map_smul, lift_gen_mul_matE hP (hgen 2), smul_colMat]
    congr 1; funext r; rcases hε with rfl | rfl <;> fin_cases r <;>
      simp [cl32Sigma, cl32Coeff₁]
  · rw [lift_pair_mul_matE hP (by decide) (hgen 1) (hgen 2)]
    congr 1; funext r; rcases hε with rfl | rfl <;> fin_cases r <;>
      simp [cl32Sigma, cl32Coeff₁]

private lemma cl32Lift_colBasis₁ (i : Fin 4) :
    cl32Lift₁ (cl32IdealBasis₁ i) = colMat 0 (Pi.single i 1) ∧
      cl32Lift₂ (cl32IdealBasis₁ i) = 0 := by
  have hP := cl32Lift_cl32P₁_and_P₅.1
  refine ⟨?_, by rw [cl32IdealBasis₁_def]; fin_cases i <;> simp [hP.2]⟩
  simpa [cl32IdealBasis₁_def] using cl32Lift_col_aux hP.1 (Or.inl rfl)
    (fun k ↦ by rw [one_smul]; exact cl32Lift₁_gen k) i

private lemma cl32Lift_colBasis₂ (i : Fin 4) :
    cl32Lift₁ (cl32IdealBasis₂ i) = 0 ∧
      cl32Lift₂ (cl32IdealBasis₂ i) = colMat 0 (Pi.single i 1) := by
  have hP := cl32Lift_cl32P₁_and_P₅.2
  rw [cl32_involute_basis i]
  refine ⟨by fin_cases i <;> simp [hP.1], ?_⟩
  simpa using cl32Lift_col_aux hP.2 (Or.inr rfl)
    (fun k ↦ by rw [cl32Lift₂_gen]; congr 1; exact funext fun r ↦ by simp) i

private lemma cl32Lift_spinor_pair (s : Fin 8 → ℝ) :
    cl32Lift₁ (cl32Spinor s) = colMat 0 ![s 0, s 1, s 2, s 3] ∧
      cl32Lift₂ (cl32Spinor s) = colMat 0 ![s 4, s 5, s 6, s 7] := by
  have hspin : cl32Spinor s =
      (∑ i : Fin 4, s (Fin.castAdd 4 i) • cl32IdealBasis₁ i) +
        ∑ i : Fin 4, s (Fin.natAdd 4 i) • cl32IdealBasis₂ i := by
    rw [cl32Spinor_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [cl32IdealBasis₁_def, cl32_involute_basis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_neg,
      involute_cl32P₁, add_assoc]
    rfl
  have hz₁ : cl32Lift₁ (∑ i : Fin 4, s (Fin.natAdd 4 i) • cl32IdealBasis₂ i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, (cl32Lift_colBasis₂ i).1, smul_zero]
  have hz₂ : cl32Lift₂ (∑ i : Fin 4, s (Fin.castAdd 4 i) • cl32IdealBasis₁ i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, (cl32Lift_colBasis₁ i).2, smul_zero]
  rw [hspin, map_add, map_add, hz₁, hz₂, add_zero, zero_add]
  refine ⟨?_, ?_⟩
  · rw [sum_colMat_of_basis cl32Lift₁ 0 cl32IdealBasis₁ (fun i ↦ (cl32Lift_colBasis₁ i).1)]
    congr 1; funext r; fin_cases r <;> rfl
  · rw [sum_colMat_of_basis cl32Lift₂ 0 cl32IdealBasis₂ (fun i ↦ (cl32Lift_colBasis₂ i).2)]
    congr 1; funext r; fin_cases r <;> rfl

/-- Row 4: canonical $\mathbb{R}$-algebra isomorphism
$Cl_{3,2} \simeq_{\mathbb{R}} M_4(\mathbb{R}) \times M_4(\mathbb{R})$. -/
noncomputable def cl32AlgEquiv :
    RealCl 3 2 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ :=
  monoGenEquivRealProd (p := 3) (q := 2) (d := 4) (D := ℝ) 0 cl32Sigma cl32Coeff₁ cl32_hinv
    cl32_hsq₁ cl32_hcomm cl32_hanti₁ cl32_hadj₁ cl32Sigma (fun i r ↦ -cl32Coeff₁ i r) cl32_hinv
    (negCoeff_sq (TauCeti.realCliffordWeight 3 2) cl32_hsq₁) cl32_hcomm
    (negCoeff_anti cl32_hanti₁) (negCoeff_adj (TauCeti.realCliffordWeight 3 2) cl32_hadj₁)
    (by rw [Module.finrank_self]; norm_num)
    (colSpan_prod_of_basis_real 0 cl32Lift₁ cl32Lift₂ cl32IdealBasis₁ cl32IdealBasis₂
      cl32Lift_colBasis₁ cl32Lift_colBasis₂)

private lemma cl32AlgEquiv_apply_eq (x : RealCl 3 2) :
    cl32AlgEquiv x = (cl32Lift₁ x, cl32Lift₂ x) :=
  monoGenEquivRealProd_apply (p := 3) (q := 2) (d := 4) (D := ℝ) 0 cl32Sigma cl32Coeff₁
    cl32_hinv cl32_hsq₁ cl32_hcomm cl32_hanti₁ cl32_hadj₁ cl32Sigma _ cl32_hinv _ cl32_hcomm _ _
    _ _ x

@[simp]
theorem cl32AlgEquiv_cl32P₁ : cl32AlgEquiv cl32P₁ = (matE 0 0, 0) := by
  rw [cl32AlgEquiv_apply_eq, cl32Lift_cl32P₁_and_P₅.1.1, cl32Lift_cl32P₁_and_P₅.1.2]

@[simp]
theorem cl32AlgEquiv_cl32P₅ : cl32AlgEquiv cl32P₅ = (0, matE 0 0) := by
  rw [cl32AlgEquiv_apply_eq, cl32Lift_cl32P₁_and_P₅.2.1, cl32Lift_cl32P₁_and_P₅.2.2]

/-- Row 1: `cl32P₁` and `cl32P₅` are primitive idempotents in $Cl_{3,2}$. -/
theorem isPrimitiveIdempotent_cl32P₁ : TauCeti.IsPrimitiveIdempotent cl32P₁ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE 0 cl32AlgEquiv cl32AlgEquiv_cl32P₁

theorem isPrimitiveIdempotent_cl32P₅ : TauCeti.IsPrimitiveIdempotent cl32P₅ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE_snd 0 cl32AlgEquiv cl32AlgEquiv_cl32P₅

/-- Row 4: $8 \times 8$ block-diagonal generator matrices for $Cl_{3,2}$ (`lines 768–773`). -/
theorem cl32_blockDiag_gen :
    blockDiagAlgHom ℝ 4 (cl32AlgEquiv (realGen 3 2 0)) =
        (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 1 - matE 2 2 + matE 3 3 -
          matE 4 4 + matE 5 5 + matE 6 6 - matE 7 7 ∧
      blockDiagAlgHom ℝ 4 (cl32AlgEquiv (realGen 3 2 1)) =
        (matE 0 1 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 0 + matE 2 3 + matE 3 2 -
          matE 4 5 - matE 5 4 - matE 6 7 - matE 7 6 ∧
      blockDiagAlgHom ℝ 4 (cl32AlgEquiv (realGen 3 2 2)) =
        (matE 0 2 : Matrix (Fin 8) (Fin 8) ℝ) - matE 1 3 + matE 2 0 - matE 3 1 -
          matE 4 6 + matE 5 7 - matE 6 4 + matE 7 5 ∧
      blockDiagAlgHom ℝ 4 (cl32AlgEquiv (realGen 3 2 3)) =
        -(matE 0 1 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 0 - matE 2 3 + matE 3 2 +
          matE 4 5 - matE 5 4 + matE 6 7 - matE 7 6 ∧
      blockDiagAlgHom ℝ 4 (cl32AlgEquiv (realGen 3 2 4)) =
        -(matE 0 2 : Matrix (Fin 8) (Fin 8) ℝ) + matE 1 3 + matE 2 0 - matE 3 1 +
          matE 4 6 - matE 5 7 - matE 6 4 + matE 7 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [cl32AlgEquiv_apply_eq, cl32Lift₁_gen, cl32Lift₂_gen, blockDiagAlgHom_monoMat,
      monoMat_eq_sum_matE, Fin.sum_univ_eight]
    dsimp [Fin.cast]
    simp [cl32Sigma, cl32Coeff₁, sub_eq_add_neg]

/-- Row 2: corner ring isomorphism $P_1 Cl_{3,2} P_1 \simeq \mathbb{R}$. -/
noncomputable def cl32CornerRingEquiv : isIdempotentElem_cl32P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapProdMatE 0 cl32AlgEquiv.toRingEquiv isIdempotentElem_cl32P₁
    cl32AlgEquiv_cl32P₁

@[simp]
theorem cl32CornerRingEquiv_apply (x : isIdempotentElem_cl32P₁.Corner) :
    cl32CornerRingEquiv x = (cl32AlgEquiv x.1).1 0 0 :=
  cornerRingEquivOfMapProdMatE_apply 0 cl32AlgEquiv.toRingEquiv isIdempotentElem_cl32P₁
    cl32AlgEquiv_cl32P₁ x

/-- Row 2: two-sided corner basis $\{P_1 1 P_1\} = \{P_1\}$ mapping to $(E_{11}, 0)$. -/
theorem cl32_corner_basis :
    cl32P₁ * 1 * cl32P₁ = cl32P₁ ∧ cl32AlgEquiv (cl32P₁ * 1 * cl32P₁) = (matE 0 0, 0) := by
  have h1 : cl32P₁ * 1 * cl32P₁ = cl32P₁ := by rw [mul_one, isIdempotentElem_cl32P₁.eq]
  exact ⟨h1, by rw [h1, cl32AlgEquiv_cl32P₁]⟩

private lemma scalarTrace_cl32P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 2) cl32P₁ = (2 : ℝ)⁻¹ ^ 3 := by
  rw [cl32P₁_eq, ← realBlade_singleton]
  exact scalarTrace_involutionFactor_mul3_real (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma scalarTrace_cl32P₅ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 2) cl32P₅ = (2 : ℝ)⁻¹ ^ 3 := by
  rw [← involute_cl32P₁, CliffordAlgebra.scalarTrace_involute]; exact scalarTrace_cl32P₁

private lemma cl32_ideal_li (L : RealCl 3 2 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ)
    (B : Fin 4 → RealCl 3 2) (hB : ∀ i : Fin 4, L (B i) = colMat 0 (Pi.single i 1)) :
    LinearIndependent ℝ B := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
  have h0 : colMat (0 : Fin 4) g = colMat 0 0 := by
    have hsum := sum_colMat_of_basis L 0 B hB g
    rw [hg, map_zero] at hsum
    simpa using hsum.symm
  exact fun i ↦ congrFun (colMat_injective 0 h0) i

/-- Row 3: `cl32IdealBasis₁` spans the minimal left ideal $Cl_{3,2} P_1$. -/
theorem cl32_ideal_span₁ :
    LinearIndependent ℝ cl32IdealBasis₁ ∧
      Submodule.span ℝ (Set.range cl32IdealBasis₁) =
        (Ideal.span {cl32P₁} : Ideal (RealCl 3 2)).restrictScalars ℝ := by
  have hmem : ∀ i : Fin 4, cl32IdealBasis₁ i ∈ (Ideal.span {cl32P₁} : Ideal (RealCl 3 2)) := by
    rw [cl32IdealBasis₁_def]; intro i; fin_cases i
    · exact Ideal.subset_span rfl
    all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact linearIndependent_and_span_realCl isIdempotentElem_cl32P₁
    (by omega) (by norm_num) scalarTrace_cl32P₁ hmem
    (cl32_ideal_li cl32Lift₁ cl32IdealBasis₁ fun i ↦ (cl32Lift_colBasis₁ i).1)

/-- Row 3: `cl32IdealBasis₂` spans the minimal left ideal $Cl_{3,2} P_5$. -/
theorem cl32_ideal_span₂ :
    LinearIndependent ℝ cl32IdealBasis₂ ∧
      Submodule.span ℝ (Set.range cl32IdealBasis₂) =
        (Ideal.span {cl32P₅} : Ideal (RealCl 3 2)).restrictScalars ℝ := by
  have hmem : ∀ i : Fin 4, cl32IdealBasis₂ i ∈ (Ideal.span {cl32P₅} : Ideal (RealCl 3 2)) := by
    intro i; rw [cl32_involute_basis i]; fin_cases i <;> dsimp
    · exact Ideal.subset_span rfl
    all_goals first
      | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  exact linearIndependent_and_span_realCl isIdempotentElem_cl32P₅
    (by omega) (by norm_num) scalarTrace_cl32P₅ hmem
    (cl32_ideal_li cl32Lift₂ cl32IdealBasis₂ fun i ↦ (cl32Lift_colBasis₂ i).2)

/-- Row 6: $8 \times 8$ block-diagonal spinor matrix $\hat{\Psi}$ for $Cl_{3,2}$
(`lines 786–787`). -/
theorem cl32_blockDiag_spinor (s : Fin 8 → ℝ) :
    blockDiagAlgHom ℝ 4 (cl32AlgEquiv (cl32Spinor s)) =
      s 0 • (matE 0 0 : Matrix (Fin 8) (Fin 8) ℝ) + s 1 • matE 1 0 +
        s 2 • matE 2 0 + s 3 • matE 3 0 + s 4 • matE 4 4 +
        s 5 • matE 5 4 + s 6 • matE 6 4 + s 7 • matE 7 4 := by
  rw [cl32AlgEquiv_apply_eq, (cl32Lift_spinor_pair s).1, (cl32Lift_spinor_pair s).2,
    blockDiagAlgHom_colMat_four]
  simp

/-- Row 7: squared Hermitian spinor norm
$-\langle \mathbf{e}_{45} \widetilde{\Psi} \mathbf{e}_{45} \Psi \rangle_0 =
\frac{1}{8}(s_1^2 + \cdots + s_8^2)$ in $Cl_{3,2}$. -/
theorem cl32Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 3 2 (cl32Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 2)
          (realBlade 3 2 {3, 4} * CliffordAlgebra.reverse (cl32Spinor s) *
            realBlade 3 2 {3, 4} * cl32Spinor s) ∧
      realSpinorNormSq 3 2 (cl32Spinor s) = (8⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_negBlade_reverse (p := 3) (q := 2) (by decide) (cl32Spinor s)
    have h3 : (⟨3, by omega⟩ : Fin 5) = 3 := rfl
    have h4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
    rw [negIndexFinset_two 3, h3, h4, show 2 * (2 + 1) / 2 = 3 by norm_num,
      show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hv₁ : ∑ r : Fin 4, star (![s 0, s 1, s 2, s 3] r) * ![s 0, s 1, s 2, s 3] r =
        algebraMap ℝ ℝ (∑ i : Fin 4, s (Fin.castAdd 4 i) ^ 2) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [pow_two]
    have hv₂ : ∑ r : Fin 4, star (![s 4, s 5, s 6, s 7] r) * ![s 4, s 5, s 6, s 7] r =
        algebraMap ℝ ℝ (∑ i : Fin 4, s (Fin.natAdd 4 i) ^ 2) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [pow_two]
    have hinj : Function.Injective (AlgHom.prod cl32Lift₁ cl32Lift₂) := fun x y h ↦
      cl32AlgEquiv.injective (by simpa [cl32AlgEquiv_apply_eq] using h)
    have hnorm := realSpinorNormSq_semisimple_of_colMat cl32Lift₁ cl32Lift₂ hinj cl32Lift₁_adj
      cl32Lift₂_adj cl32Lift_cl32P₁_and_P₅.1 cl32Lift_cl32P₁_and_P₅.2 scalarTrace_cl32P₁
      scalarTrace_cl32P₅ (cl32Lift_spinor_pair s) hv₁ hv₂
    rw [hnorm, show ((2 : ℝ)⁻¹) ^ 3 = 8⁻¹ by norm_num,
      ← Fin.sum_univ_add (fun i : Fin (4 + 4) ↦ s i ^ 2)]

end Papers.arxiv_2412_14677
