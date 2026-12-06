module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Hoang Trinh, Nhat-Minh Le-Phan,
   Hyo-Sung Ahn, "The networked input-output economic problem", arXiv:2412.13564 (v2),
   https://arxiv.org/abs/2412.13564. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2412_13564.ClosedModel

/-!
# Convergence and Productivity of the Open Networked Input–Output Model

Formalizes Sections I-B and II-C of Minh Hoang Trinh, Nhat-Minh Le-Phan, and Hyo-Sung Ahn,
*The networked input-output economic problem* (`arXiv:2412.13564v2`):

1. **Spectral contraction and invertibility (`Lemma 5`, `lem:c15_invertibility`)**:
   `open_perronRoot_aggMatrix_lt_one` and `open_isUnit_one_sub_aggMatrix`, proving
   `perronRoot (aggMatrix W A) < 1` and `IsUnit (1 - aggMatrix W A)` in the open networked model.
2. **Hawkins–Simon characterization (`Lemma 2`, `lem:c15_productive_matrix`)**:
   `leadingPrincipalFinset` and `hawkinsSimon_tfae`, establishing the five-way equivalence
   between productivity of `M : Matrix (Fin n) (Fin n) ℝ`, nonnegativity of `(1 - M)⁻¹`,
   `(1 - M).IsNonsingularMMatrix`, `(1 - M).IsPMatrix` (positivity of all nonempty principal
   minors), and positivity of all successive leading principal minors of `1 - M`.
3. **Productivity of the aggregated matrix (`Lemma 6`, `lem:c15_barA_productive`)**:
   `open_aggMatrix_isProductive` (and the column-strictness variant
   `open_aggMatrix_isProductive_of_col_strict`).
4. **Asymptotic equilibrium and nonnegativity (`Theorem 2`, `thm:c15_open-io-model`)**:
   `open_model_tendsto`, proving global exponential convergence
   `‖orbit W A y x₀ k - x*‖ ≤ C * ‖x₀ - x*‖ * ρ ^ k` (`ρ ∈ (0, 1)`) and
   `orbit W A y x₀ k → (1 - aggMatrix W A)⁻¹ *ᵥ y` to the unique equilibrium price vector, and
   entrywise nonnegativity whenever `∀ ip, 0 ≤ y ip`.

## Main declarations

* `Papers.arxiv_2412_13564.open_perronRoot_aggMatrix_lt_one`,
  `Papers.arxiv_2412_13564.open_isUnit_one_sub_aggMatrix`
* `Papers.arxiv_2412_13564.leadingPrincipalFinset`,
  `Papers.arxiv_2412_13564.hawkinsSimon_tfae`
* `Papers.arxiv_2412_13564.open_aggMatrix_isProductive`,
  `Papers.arxiv_2412_13564.open_aggMatrix_isProductive_of_col_strict`
* `Papers.arxiv_2412_13564.open_model_tendsto`

## Source correspondence

* `draft.tex` (`arXiv:2412.13564v2`):
  * Section I-B, Lemma 2 (`lem:c15_productive_matrix`): `leadingPrincipalFinset`,
    `hawkinsSimon_tfae`.
  * Section II-C, Lemma 5 (`lem:c15_invertibility`): `open_perronRoot_aggMatrix_lt_one`,
    `open_isUnit_one_sub_aggMatrix`.
  * Section II-C, Lemma 6 (`lem:c15_barA_productive`): `open_aggMatrix_isProductive`,
    `open_aggMatrix_isProductive_of_col_strict`.
  * Section II-C, Theorem 2 (`thm:c15_open-io-model`): `open_model_tendsto`.
-/

public section

namespace Papers.arxiv_2412_13564

open Filter Matrix
open scoped Topology

/-! ### 1. Spectral radius `< 1` and invertibility of `I - Ā` (Lemma 5) -/

section LemmaFive

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- **Lemma 5 (spectral bound, `lem:c15_invertibility`)**: under Assumptions 1 and 2,
`HasOutRootSelfLoop W`, and `OpenModelHyp W A y`, the spectral radius `perronRoot (aggMatrix W A)`
is strictly less than `1`. -/
theorem open_perronRoot_aggMatrix_lt_one {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ}
    {y : V × I → ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A) (hloop : HasOutRootSelfLoop W)
    (hopen : OpenModelHyp W A y) :
    Matrix.perronRoot (aggMatrix W A) < 1 := by
  classical
  obtain ⟨⟨i₀, hi₀_out, j₀, hj₀_out, hWi₀j₀, hstrict⟩, _⟩ :=
    (openModelHyp_def W A y).mp hopen
  obtain ⟨q₀, hq₀_lt⟩ := ((isStrictlyColSubstochastic_def _).mp hstrict).2
  have hneI : Nonempty I := ⟨q₀⟩
  have h1_sto := ((assumptionOne_def W).mp h1).1
  have h2' := (assumptionTwo_def W A).mp h2
  have hWnn : ∀ u v, 0 ≤ W u v := fun u v ↦ nonneg_of_mem_colStochastic h1_sto
  have hAgg_col : IsColSubstochastic (aggMatrix W A) := by
    rw [isColSubstochastic_iff]
    refine ⟨fun ⟨i, p⟩ ⟨j, q⟩ ↦ ?_, fun ⟨j, q⟩ ↦ ?_⟩
    · rcases (hWnn i j).eq_or_lt with h0 | hpos
      · rw [aggMatrix_apply, ← h0, zero_mul]
      · rw [aggMatrix_apply]
        exact mul_nonneg (hWnn i j) ((h2' i j hpos).1.nonneg p q)
    · simp only [Fintype.sum_prod_type]
      have hterm : ∀ i : V, ∑ p : I, aggMatrix W A (i, p) (j, q) ≤ W i j := by
        intro i
        rcases (hWnn i j).eq_or_lt with h0 | hpos
        · simp [aggMatrix_apply, ← h0]
        · simp only [aggMatrix_apply, ← Finset.mul_sum]
          exact mul_le_of_le_one_right (hWnn i j) ((h2' i j hpos).2 q)
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (sum_col_of_mem_colStochastic h1_sto j)
  have hT_sub : (aggMatrix W A)ᵀ.IsRowSubstochastic :=
    transpose_isRowSubstochastic_iff.mpr hAgg_col
  have hj₀q₀_lt : ∑ ip : V × I, (aggMatrix W A)ᵀ (j₀, q₀) ip < 1 := by
    simp only [transpose_apply, Fintype.sum_prod_type, aggMatrix_apply, ← Finset.mul_sum]
    have hsum1 : ∑ i : V, W i j₀ = 1 := sum_col_of_mem_colStochastic h1_sto j₀
    rw [← hsum1]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rcases (hWnn i j₀).eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact mul_le_of_le_one_right (hWnn i j₀) ((h2' i j₀ hpos).2 q₀)
    · exact mul_lt_of_lt_one_right hWi₀j₀ hq₀_lt
  have hroots : inRoots (aggMatrix W A)ᵀ.supportDigraph =
      {ip : V × I | ip.1 ∈ outRoots W.supportDigraph} :=
    inRoots_aggMatrix_transpose h1 h2 hloop
  have hj₀q₀_in : (j₀, q₀) ∈ inRoots (aggMatrix W A)ᵀ.supportDigraph := by
    rw [hroots]; exact hj₀_out
  rw [← Matrix.perronRoot_transpose]
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hT_sub fun ip ↦ ?_
  have hwalk : Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj ip (j₀, q₀) :=
    mem_inRoots_iff.mp hj₀q₀_in ip
  obtain ⟨m, hm_pos⟩ :=
    (Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos hT_sub.nonneg ip (j₀, q₀)).mp hwalk
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  have hm_sub : ((aggMatrix W A)ᵀ ^ m).IsRowSubstochastic := hT_sub.pow m
  have hstep : ∑ jq : V × I, ((aggMatrix W A)ᵀ ^ (m + 1)) ip jq =
      ∑ u : V × I, ((aggMatrix W A)ᵀ ^ m) ip u * ∑ jq : V × I, (aggMatrix W A)ᵀ u jq := by
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hstep]
  calc ∑ u : V × I, ((aggMatrix W A)ᵀ ^ m) ip u * ∑ jq : V × I, (aggMatrix W A)ᵀ u jq
      < ∑ u : V × I, ((aggMatrix W A)ᵀ ^ m) ip u := by
        refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨(j₀, q₀), Finset.mem_univ _, ?_⟩
        · exact mul_le_of_le_one_right (hm_sub.nonneg ip u) (hT_sub.rowSum_le_one u)
        · exact mul_lt_of_lt_one_right hm_pos hj₀q₀_lt
    _ ≤ 1 := hm_sub.rowSum_le_one ip

/-- **Lemma 5 (invertibility, `lem:c15_invertibility`)**: under Assumptions 1 and 2,
`HasOutRootSelfLoop W`, and `OpenModelHyp W A y`, the matrix `1 - aggMatrix W A` is a unit
(invertible). -/
theorem open_isUnit_one_sub_aggMatrix {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ}
    {y : V × I → ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A) (hloop : HasOutRootSelfLoop W)
    (hopen : OpenModelHyp W A y) :
    IsUnit ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (open_perronRoot_aggMatrix_lt_one h1 h2 hloop hopen)

end LemmaFive

/-! ### 2. Hawkins–Simon condition (Lemma 2) -/

section LemmaTwo

/-- Index subset `{0, ..., k}` of `Fin n` defining the `(k + 1)`-st leading principal minor. -/
@[nolint defsWithUnderscore]
def leadingPrincipalFinset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ≤ k

/-- Membership in `leadingPrincipalFinset n k` iff `(i : ℕ) ≤ k`. -/
@[simp, grind =]
theorem mem_leadingPrincipalFinset_iff {n k : ℕ} {i : Fin n} :
    i ∈ leadingPrincipalFinset n k ↔ (i : ℕ) ≤ k := by
  simp [leadingPrincipalFinset]

/-- The top leading principal index subset of `Fin (n + 1)` is `Finset.univ`. -/
@[simp]
theorem leadingPrincipalFinset_self (n : ℕ) :
    leadingPrincipalFinset (n + 1) n = Finset.univ := by
  ext i
  simp only [mem_leadingPrincipalFinset_iff, Finset.mem_univ, iff_true]
  exact Nat.le_of_lt_succ i.2

/-- A real Z-matrix `N : Matrix (Fin n) (Fin n) ℝ` whose `n` successive leading principal minors
are strictly positive is a nonsingular M-matrix. -/
private lemma isNonsingularMMatrix_of_isZMatrix_of_leadingPrincipalMinor_pos :
    ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}, N.IsZMatrix →
      (∀ (k : ℕ), k < n → 0 < N.principalMinor (leadingPrincipalFinset n k)) →
      N.IsNonsingularMMatrix
  | 0, N, hZ, _ => by
    rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
    refine ⟨hZ, fun s hs ↦ ?_⟩
    obtain ⟨i, _⟩ := hs
    exact Fin.elim0 i
  | n + 1, N, hZ, hlead => by
    let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
        invFun := fun i ↦ if hi : (i : ℕ) < n then Sum.inl ⟨i, hi⟩ else Sum.inr ()
        left_inv := by
          rintro (i | ⟨⟩)
          · simp [i.2]
          · simp
        right_inv := by
          intro i
          by_cases hi : (i : ℕ) < n
          · simp [hi]
          · have hlast : (Fin.last n : ℕ) = (i : ℕ) := by
              have := i.2; simp only [Fin.val_last]; omega
            simp [hi, Fin.ext hlast] }
    let N' : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := N.submatrix e e
    let A : Matrix (Fin n) (Fin n) ℝ := N'.toBlocks₁₁
    let B : Matrix (Fin n) Unit ℝ := N'.toBlocks₁₂
    let C : Matrix Unit (Fin n) ℝ := N'.toBlocks₂₁
    let D : Matrix Unit Unit ℝ := N'.toBlocks₂₂
    have hN'_blocks : N' = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks N').symm
    have hA_eq : A = N.submatrix Fin.castSuccEmb Fin.castSuccEmb := by
      ext i j; rfl
    have hA_Z : A.IsZMatrix := by
      rw [Matrix.isZMatrix_iff]; intro i j hij
      exact hZ.offDiag_nonpos (Fin.castSucc_injective n |>.ne hij)
    have hA_lead : ∀ (k : ℕ), k < n → 0 < A.principalMinor (leadingPrincipalFinset n k) := by
      intro k hk
      have hminor_eq : A.principalMinor (leadingPrincipalFinset n k) =
          N.principalMinor (leadingPrincipalFinset (n + 1) k) := by
        rw [hA_eq, Matrix.principalMinor_submatrix]
        congr 1
        ext x
        simp only [Finset.mem_map, mem_leadingPrincipalFinset_iff, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          refine ⟨⟨(x : ℕ), lt_of_le_of_lt hx hk⟩, hx, ?_⟩
          ext; rfl
      rw [hminor_eq]
      exact hlead k (Nat.lt_succ_of_lt hk)
    have hA_M : A.IsNonsingularMMatrix :=
      isNonsingularMMatrix_of_isZMatrix_of_leadingPrincipalMinor_pos hA_Z hA_lead
    have hA_H : A.IsHMatrix := hA_M.isHMatrix
    obtain ⟨huA, hAinv_nn⟩ := ((Matrix.isHMatrix_tfae A).out 1 4).mp hA_H
    rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix hA_Z
      fun i ↦ (hA_M.isPMatrix.diag_pos i).le] at huA hAinv_nn
    have hdetA_pos : 0 < A.det := hA_M.det_pos
    let : Invertible A := huA.invertible
    have hN'_det : N'.det = N.det := Matrix.det_submatrix_equiv_self e N
    have hN_det_pos : 0 < N.det := by
      have htop := hlead n (Nat.lt_succ_self n)
      rwa [leadingPrincipalFinset_self, Matrix.principalMinor_univ] at htop
    have hschur_det : N'.det = A.det * (D - C * ⅟A * B).det := by
      rw [hN'_blocks]; exact Matrix.det_fromBlocks₁₁ A B C D
    have hS_det_pos : 0 < (D - C * ⅟A * B).det := by
      have hmul_pos : 0 < A.det * (D - C * ⅟A * B).det := by linarith
      exact pos_of_mul_pos_right hmul_pos hdetA_pos.le
    have hS_pos : 0 < (D - C * A⁻¹ * B) () () := by
      rw [← invOf_eq_nonsing_inv A]
      simpa [Matrix.det_unique] using hS_det_pos
    have hB_nonpos : ∀ i : Fin n, B i () ≤ 0 := fun i ↦
      hZ.offDiag_nonpos (Fin.castSucc_lt_last i).ne
    have hC_nonpos : ∀ j : Fin n, C () j ≤ 0 := fun j ↦
      hZ.offDiag_nonpos (Fin.castSucc_lt_last j).ne'
    let u : Fin n → ℝ := A⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
    have hu_pos : ∀ i : Fin n, 0 < u i := by
      intro i
      have hrow : ∃ j : Fin n, A⁻¹ i j ≠ 0 := by
        by_contra hall; push Not at hall
        have hinv_det : A⁻¹.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i hall
        have hmul : A * A⁻¹ = 1 :=
          Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp huA)
        have h1 : (A * A⁻¹).det = 0 := by rw [Matrix.det_mul, hinv_det, mul_zero]
        rw [hmul, Matrix.det_one] at h1; exact one_ne_zero h1
      obtain ⟨j, hj⟩ := hrow
      simp only [u, mulVec, dotProduct, mul_one]
      exact Finset.sum_pos' (fun k _ ↦ hAinv_nn.apply i k)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hAinv_nn.apply i j) hj.symm⟩
    have hAu : A *ᵥ u = fun _ ↦ (1 : ℝ) := by
      simp only [u, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp huA), Matrix.one_mulVec]
    let bVec : Fin n → ℝ := fun i ↦ -B i ()
    let v₀ : Fin n → ℝ := A⁻¹ *ᵥ bVec
    have hv₀_nn : ∀ i : Fin n, 0 ≤ v₀ i := fun i ↦
      hAinv_nn.mulVec_nonneg (fun j ↦ neg_nonneg.mpr (hB_nonpos j)) i
    have hAv₀ : A *ᵥ v₀ = bVec := by
      simp only [v₀, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp huA), Matrix.one_mulVec]
    let sC : ℝ := ∑ j : Fin n, C () j * u j
    let ε : ℝ := (D - C * A⁻¹ * B) () () / (2 * (1 + |sC|))
    have hdenom_pos : 0 < 2 * (1 + |sC|) := by positivity
    have hε_pos : 0 < ε := div_pos hS_pos hdenom_pos
    let vTop : Fin n → ℝ := v₀ + ε • u
    let vBot : Unit → ℝ := fun _ ↦ (1 : ℝ)
    let v' : Fin n ⊕ Unit → ℝ := Sum.elim vTop vBot
    have hv'_pos : ∀ x : Fin n ⊕ Unit, 0 < v' x := by
      rintro (i | ⟨⟩)
      · simp only [v', Sum.elim_inl, vTop, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hv₀_nn i, mul_pos hε_pos (hu_pos i)]
      · simp [v', vBot]
    have hN'v'_pos : ∀ x : Fin n ⊕ Unit, 0 < (N' *ᵥ v') x := by
      rw [hN'_blocks]
      rintro (i | ⟨⟩)
      · have h0 : (A *ᵥ vTop + B *ᵥ vBot) i = (bVec i + ε * 1) + (B *ᵥ vBot) i := by
          simp only [vTop, mulVec_add, mulVec_smul, hAv₀, hAu, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
        have hB : (B *ᵥ vBot) i = -bVec i := by
          simp [mulVec, dotProduct, vBot, bVec]
        simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl]
        have hadd : (A *ᵥ vTop + B *ᵥ vBot) i = ε := by
          rw [h0, hB]; ring
        change 0 < (A *ᵥ (v' ∘ Sum.inl) + B *ᵥ (v' ∘ Sum.inr)) i
        have heq1 : v' ∘ Sum.inl = vTop := rfl
        have heq2 : v' ∘ Sum.inr = vBot := rfl
        rw [heq1, heq2, hadd]
        exact hε_pos
      · have hC_v0 : (C *ᵥ v₀) () = -((C * A⁻¹ * B) () ()) := by
          simp only [v₀, bVec, mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum,
            Finset.sum_mul, mul_neg, Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        have hD_bot : (D *ᵥ vBot) () = D () () := by
          simp [mulVec, dotProduct, vBot]
        have h1 : (C *ᵥ v₀) () + (D *ᵥ vBot) () = (D - C * A⁻¹ * B) () () := by
          rw [hC_v0, hD_bot, Matrix.sub_apply]; ring
        have h2 : (C *ᵥ u) () = sC := rfl
        have hCtop : (C *ᵥ vTop + D *ᵥ vBot) () = (D - C * A⁻¹ * B) () () + ε * sC := by
          have hv : C *ᵥ vTop = C *ᵥ v₀ + ε • (C *ᵥ u) := by
            simp only [vTop, mulVec_add, mulVec_smul]
          calc (C *ᵥ vTop + D *ᵥ vBot) ()
              = (C *ᵥ v₀) () + ε * (C *ᵥ u) () + (D *ᵥ vBot) () := by
                rw [hv]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            _ = ((C *ᵥ v₀) () + (D *ᵥ vBot) ()) + ε * sC := by rw [h2]; ring
            _ = (D - C * A⁻¹ * B) () () + ε * sC := by rw [h1]
        have hbound : -|sC| ≤ sC := neg_abs_le sC
        have hmul_le : ε * (-|sC|) ≤ ε * sC := mul_le_mul_of_nonneg_left hbound hε_pos.le
        have hε_abs : ε * |sC| < (D - C * A⁻¹ * B) () () := by
          have hmul_eq : ε * |sC| = ((D - C * A⁻¹ * B) () () * |sC|) / (2 * (1 + |sC|)) := by
            dsimp [ε]; ring
          rw [hmul_eq, div_lt_iff₀ hdenom_pos]
          nlinarith [abs_nonneg sC, hS_pos]
        simp only [Matrix.fromBlocks_mulVec, Sum.elim_inr]
        change 0 < (C *ᵥ (v' ∘ Sum.inl) + D *ᵥ (v' ∘ Sum.inr)) ()
        have heq1 : v' ∘ Sum.inl = vTop := rfl
        have heq2 : v' ∘ Sum.inr = vBot := rfl
        rw [heq1, heq2, hCtop]
        linarith
    let r : Fin (n + 1) → ℝ := fun i ↦ v' (e.symm i)
    have hr_pos : ∀ i : Fin (n + 1), 0 < r i := fun i ↦ hv'_pos (e.symm i)
    have hNr_pos : ∀ i : Fin (n + 1), 0 < (N *ᵥ r) i := by
      intro i
      have heq : (N *ᵥ r) i = (N' *ᵥ v') (e.symm i) := by
        simp only [N', r, mulVec, dotProduct, Matrix.submatrix_apply]
        rw [← Equiv.sum_comp e]
        simp
      rw [heq]
      exact hN'v'_pos (e.symm i)
    have hN_H : N.IsHMatrix := by
      refine (Matrix.isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos N).mpr
        ⟨r, hr_pos, fun i ↦ ?_⟩
      rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix hZ]
      · exact hNr_pos i
      · intro j
        have hrow : 0 < N j j * r j + ∑ k ∈ Finset.univ.erase j, N j k * r k := by
          have := hNr_pos j
          simp only [mulVec, dotProduct] at this
          rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at this
        have hoff_le : ∑ k ∈ Finset.univ.erase j, N j k * r k ≤ 0 :=
          Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonpos_of_nonneg
            (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hk).symm) (hr_pos k).le
        have hdiag_mul : 0 < N j j * r j := by linarith
        exact (pos_of_mul_pos_left hdiag_mul (hr_pos j).le).le
    rw [Matrix.isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hZ] at hN_H
    · exact hN_H
    · intro j
      have hrow : 0 < N j j * r j + ∑ k ∈ Finset.univ.erase j, N j k * r k := by
        have := hNr_pos j
        simp only [mulVec, dotProduct] at this
        rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at this
      have hoff_le : ∑ k ∈ Finset.univ.erase j, N j k * r k ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonpos_of_nonneg
          (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hk).symm) (hr_pos k).le
      exact (pos_of_mul_pos_left (by linarith) (hr_pos j).le).le

/-- **Lemma 2 (`lem:c15_productive_matrix`, Hawkins–Simon condition)**: for any entrywise
nonnegative square matrix `M : Matrix (Fin n) (Fin n) ℝ`, the following five conditions are
equivalent:
1. `IsProductive M` (`∃ r > 0, r - M *ᵥ r > 0`);
2. `1 - M` is invertible with entrywise nonnegative inverse `(1 - M)⁻¹ ≥ 0`;
3. `1 - M` is a nonsingular M-matrix;
4. `1 - M` is a P-matrix (every nonempty principal minor of `1 - M` is positive);
5. every successive leading principal minor of `1 - M` is strictly positive. -/
theorem hawkinsSimon_tfae {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    List.TFAE
      [ IsProductive M,
        IsUnit (1 - M) ∧ ∀ i j, 0 ≤ (1 - M)⁻¹ i j,
        (1 - M).IsNonsingularMMatrix,
        (1 - M).IsPMatrix,
        ∀ (k : ℕ), k < n → 0 < (1 - M).principalMinor (leadingPrincipalFinset n k) ] := by
  have hZ : (1 - M).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    simp [Matrix.one_apply_ne hij, hM i j]
  have h13 : IsProductive M → (1 - M).IsNonsingularMMatrix := by
    intro hprod
    obtain ⟨_, r, hr_pos, hr_sub⟩ := (isProductive_def M).mp hprod
    have hNr_pos : ∀ i : Fin n, 0 < ((1 - M) *ᵥ r) i := fun i ↦ by
      simpa [sub_mulVec, one_mulVec] using hr_sub i
    have hdiag : ∀ j : Fin n, 0 ≤ (1 - M) j j := by
      intro j
      have hrow : 0 < (1 - M) j j * r j + ∑ k ∈ Finset.univ.erase j, (1 - M) j k * r k := by
        have h1 := hNr_pos j
        simp only [mulVec, dotProduct] at h1
        rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h1
      have hoff_le : ∑ k ∈ Finset.univ.erase j, (1 - M) j k * r k ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonpos_of_nonneg
          (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hk).symm) (hr_pos k).le
      exact (pos_of_mul_pos_left (by linarith) (hr_pos j).le).le
    have hH : (1 - M).IsHMatrix := by
      refine (Matrix.isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos (1 - M)).mpr
        ⟨r, hr_pos, fun i ↦ ?_⟩
      rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix hZ hdiag]
      exact hNr_pos i
    exact (Matrix.isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hZ hdiag).mp hH
  have h32 : (1 - M).IsNonsingularMMatrix → IsUnit (1 - M) ∧ ∀ i j, 0 ≤ (1 - M)⁻¹ i j := by
    intro hM_mat
    have hdiag : ∀ i : Fin n, 0 ≤ (1 - M) i i := fun i ↦ (hM_mat.isPMatrix.diag_pos i).le
    obtain ⟨hu, hinv⟩ := ((Matrix.isHMatrix_tfae (1 - M)).out 1 4).mp hM_mat.isHMatrix
    rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix hZ hdiag] at hu hinv
    exact ⟨hu, fun i j ↦ hinv.apply i j⟩
  have h21 : (IsUnit (1 - M) ∧ ∀ i j, 0 ≤ (1 - M)⁻¹ i j) → IsProductive M := by
    rintro ⟨hu, hinv⟩
    have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hmul : (1 - M) * (1 - M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    have hinv_det : (1 - M)⁻¹.det ≠ 0 := by
      intro h0
      have h1 : ((1 - M) * (1 - M)⁻¹).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
      rw [hmul, Matrix.det_one] at h1; exact one_ne_zero h1
    let r : Fin n → ℝ := (1 - M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
    have hr_pos : ∀ i : Fin n, 0 < r i := by
      intro i
      have hrow : ∃ j : Fin n, (1 - M)⁻¹ i j ≠ 0 := by
        by_contra hall; push Not at hall
        exact hinv_det (Matrix.det_eq_zero_of_row_eq_zero i hall)
      obtain ⟨j, hj⟩ := hrow
      simp only [r, mulVec, dotProduct, mul_one]
      exact Finset.sum_pos' (fun k _ ↦ hinv i k)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hinv i j) hj.symm⟩
    refine (isProductive_def M).mpr ⟨hM, r, hr_pos, fun i ↦ ?_⟩
    have h1 : ((1 - M) *ᵥ r) i = 1 := by
      simp only [r, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    simpa [sub_mulVec, one_mulVec] using show 0 < ((1 - M) *ᵥ r) i by rw [h1]; exact zero_lt_one
  have h34 : (1 - M).IsNonsingularMMatrix ↔ (1 - M).IsPMatrix :=
    ⟨fun h ↦ h.isPMatrix,
      fun hP ↦ Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩⟩
  have h45 : (1 - M).IsPMatrix →
      ∀ (k : ℕ), k < n → 0 < (1 - M).principalMinor (leadingPrincipalFinset n k) := by
    intro hP k hk
    exact hP (leadingPrincipalFinset n k)
      ⟨⟨0, lt_of_le_of_lt (Nat.zero_le k) hk⟩, by simp⟩
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_have 3 ↔ 4 := h34
  tfae_have 4 → 5 := h45
  tfae_have 5 → 3 := isNonsingularMMatrix_of_isZMatrix_of_leadingPrincipalMinor_pos hZ
  tfae_finish

end LemmaTwo

/-! ### 3. Productivity of `aggMatrix W A` and convergence of `OpenModel` (Lemma 6 & Theorem 2) -/

section LemmaSixAndTheoremTwo

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
private lemma tendsto_finset_sum_open {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (l : α → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isProductive_of_isUnit_one_sub_of_inv_nonneg {M : Matrix (V × I) (V × I) ℝ}
    (hM_nn : ∀ ip jq, 0 ≤ M ip jq)
    (hu : IsUnit ((1 : Matrix (V × I) (V × I) ℝ) - M))
    (hinv_nn : ∀ u v, 0 ≤ ((1 : Matrix (V × I) (V × I) ℝ) - M)⁻¹ u v) :
    IsProductive M := by
  have hdet : IsUnit ((1 : Matrix (V × I) (V × I) ℝ) - M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmul : ((1 : Matrix (V × I) (V × I) ℝ) - M) *
      ((1 : Matrix (V × I) (V × I) ℝ) - M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hinv_det : ((1 : Matrix (V × I) (V × I) ℝ) - M)⁻¹.det ≠ 0 := by
    intro h0
    have h1 : (((1 : Matrix (V × I) (V × I) ℝ) - M) *
        ((1 : Matrix (V × I) (V × I) ℝ) - M)⁻¹).det = 0 := by
      rw [Matrix.det_mul, h0, mul_zero]
    rw [hmul, Matrix.det_one] at h1; exact one_ne_zero h1
  let r : V × I → ℝ := ((1 : Matrix (V × I) (V × I) ℝ) - M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
  have hr_pos : ∀ ip : V × I, 0 < r ip := by
    intro ip
    have hrow : ∃ jq : V × I, ((1 : Matrix (V × I) (V × I) ℝ) - M)⁻¹ ip jq ≠ 0 := by
      by_contra hall; push Not at hall
      exact hinv_det (Matrix.det_eq_zero_of_row_eq_zero ip hall)
    obtain ⟨jq, hjq⟩ := hrow
    simp only [r, mulVec, dotProduct, mul_one]
    exact Finset.sum_pos' (fun k _ ↦ hinv_nn ip k)
      ⟨jq, Finset.mem_univ jq, lt_of_le_of_ne (hinv_nn ip jq) hjq.symm⟩
  refine (isProductive_def M).mpr ⟨hM_nn, r, hr_pos, fun ip ↦ ?_⟩
  have h1 : (((1 : Matrix (V × I) (V × I) ℝ) - M) *ᵥ r) ip = 1 := by
    simp only [r, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  simpa [sub_mulVec, one_mulVec] using show
    0 < (((1 : Matrix (V × I) (V × I) ℝ) - M) *ᵥ r) ip by rw [h1]; exact zero_lt_one

/-- **Lemma 6 (`lem:c15_barA_productive`)**: in the open networked input–output model
under Assumptions 1 and 2 and `HasOutRootSelfLoop W`, the aggregated matrix `aggMatrix W A` is
productive (`IsProductive (aggMatrix W A)`). (This strictly generalizes `draft.tex`,
which also assumes an additional block-sum hypothesis.) -/
theorem open_aggMatrix_isProductive {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ}
    {y : V × I → ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A) (hloop : HasOutRootSelfLoop W)
    (hopen : OpenModelHyp W A y) :
    IsProductive (aggMatrix W A) := by
  have hρ : Matrix.perronRoot (aggMatrix W A) < 1 :=
    open_perronRoot_aggMatrix_lt_one h1 h2 hloop hopen
  have h1_sto := ((assumptionOne_def W).mp h1).1
  have h2' := (assumptionTwo_def W A).mp h2
  have hWnn : ∀ u v, 0 ≤ W u v := fun u v ↦ nonneg_of_mem_colStochastic h1_sto
  have hAgg_nn : ∀ ip jq : V × I, 0 ≤ aggMatrix W A ip jq := by
    intro ⟨i, p⟩ ⟨j, q⟩
    rcases (hWnn i j).eq_or_lt with h0 | hpos
    · rw [aggMatrix_apply, ← h0, zero_mul]
    · rw [aggMatrix_apply]
      exact mul_nonneg (hWnn i j) ((h2' i j hpos).1.nonneg p q)
  exact isProductive_of_isUnit_one_sub_of_inv_nonneg hAgg_nn
    (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ)
    (Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hAgg_nn hρ)

/-- **Column-wise strict-substochasticity criterion for productivity (`draft.tex` Lemma 6)**:
under Assumptions 1 and 2, if every agent column `j` has at least one active outgoing
edge `0 < W i j` whose input–output matrix `A i j` has all column sums strictly less than `1`,
then `aggMatrix W A` is productive without requiring `HasOutRootSelfLoop W` or `OpenModelHyp`. -/
theorem open_aggMatrix_isProductive_of_col_strict {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A)
    (hcol_strict : ∀ j : V, ∃ i : V, 0 < W i j ∧ ∀ q : I, ∑ p : I, A i j p q < 1) :
    IsProductive (aggMatrix W A) := by
  have h1_sto := ((assumptionOne_def W).mp h1).1
  have h2' := (assumptionTwo_def W A).mp h2
  have hWnn : ∀ u v, 0 ≤ W u v := fun u v ↦ nonneg_of_mem_colStochastic h1_sto
  have hAgg_nn : ∀ ip jq : V × I, 0 ≤ aggMatrix W A ip jq := by
    intro ⟨i, p⟩ ⟨j, q⟩
    rcases (hWnn i j).eq_or_lt with h0 | hpos
    · rw [aggMatrix_apply, ← h0, zero_mul]
    · rw [aggMatrix_apply]
      exact mul_nonneg (hWnn i j) ((h2' i j hpos).1.nonneg p q)
  have hcol_lt : ∀ jq : V × I, ∑ ip : V × I, aggMatrix W A ip jq < 1 := by
    intro ⟨j, q⟩
    obtain ⟨i₀, hWi₀j, hq_lt⟩ := hcol_strict j
    simp only [Fintype.sum_prod_type]
    have hsum1 : ∑ i : V, W i j = 1 := sum_col_of_mem_colStochastic h1_sto j
    rw [← hsum1]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rcases (hWnn i j).eq_or_lt with h0 | hpos
      · simp [aggMatrix_apply, ← h0]
      · simp only [aggMatrix_apply, ← Finset.mul_sum]
        exact mul_le_of_le_one_right (hWnn i j) ((h2' i j hpos).2 q)
    · simp only [aggMatrix_apply, ← Finset.mul_sum]
      exact mul_lt_of_lt_one_right hWi₀j (hq_lt q)
  let N : Matrix (V × I) (V × I) ℝ := (1 - aggMatrix W A)ᵀ
  have hZ : N.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro jq ip hne
    simp only [N, transpose_apply, Matrix.sub_apply, Matrix.one_apply_ne hne.symm, zero_sub,
      neg_nonpos]
    exact hAgg_nn ip jq
  have hN_one_pos : ∀ jq : V × I, 0 < (N *ᵥ fun _ ↦ (1 : ℝ)) jq := by
    intro jq
    have hrow : (N *ᵥ fun _ ↦ (1 : ℝ)) jq = 1 - ∑ ip : V × I, aggMatrix W A ip jq := by
      simp only [N, mulVec, dotProduct, transpose_apply, Matrix.sub_apply, Matrix.one_apply,
        mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hrow]
    exact sub_pos.mpr (hcol_lt jq)
  have hdiag : ∀ jq : V × I, 0 ≤ N jq jq := by
    intro jq
    have hrow : 0 < N jq jq * 1 + ∑ ip ∈ Finset.univ.erase jq, N jq ip * 1 := by
      have h1 := hN_one_pos jq
      simp only [mulVec, dotProduct] at h1
      rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jq)] at h1
    have hoff_le : ∑ ip ∈ Finset.univ.erase jq, N jq ip * 1 ≤ 0 :=
      Finset.sum_nonpos fun ip hip ↦ by
        rw [mul_one]
        exact hZ.offDiag_nonpos (Finset.ne_of_mem_erase hip).symm
    linarith
  have hN_H : N.IsHMatrix := by
    refine (Matrix.isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos N).mpr
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun jq ↦ ?_⟩
    rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix hZ hdiag]
    exact hN_one_pos jq
  obtain ⟨huN, hNinv_nn⟩ := ((Matrix.isHMatrix_tfae N).out 1 4).mp hN_H
  rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix hZ hdiag] at huN hNinv_nn
  have hu : IsUnit ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) := by
    rw [Matrix.isUnit_iff_isUnit_det] at huN ⊢
    dsimp [N] at huN
    rwa [Matrix.det_transpose] at huN
  have hinv_eq : ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ = (N⁻¹)ᵀ := by
    have hN_eq : (1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A = Nᵀ := by
      simp [N, Matrix.transpose_transpose]
    rw [hN_eq, Matrix.transpose_nonsing_inv]
  exact isProductive_of_isUnit_one_sub_of_inv_nonneg hAgg_nn hu fun u v ↦ by
    rw [hinv_eq, transpose_apply]; exact hNinv_nn.apply v u

/-- **Theorem 2 (`thm:c15_open-io-model`, global exponential convergence and nonnegativity of the
open model)**: under Assumptions 1 and 2, `HasOutRootSelfLoop W`, and `OpenModelHyp W A y`:
1. `(i)` `1 - aggMatrix W A` is invertible, `x* := (1 - aggMatrix W A)⁻¹ *ᵥ y` is the unique
   equilibrium solving `x* = aggMatrix W A *ᵥ x* + y`, and `orbit W A y x₀ k` converges globally
   exponentially to `x*`: there exist `C > 0` and `ρ ∈ (0, 1)` (independent of `x₀`) such that
   `‖orbit W A y x₀ k - x*‖ ≤ C * ‖x₀ - x*‖ * ρ ^ k` for all `x₀` and `k`, and in particular
   `orbit W A y x₀ k → x*` as `k → ∞`.
2. `(ii)` Whenever `∀ ip, 0 ≤ y ip` (the standing demand nonnegativity from Section I-B),
   `0 ≤ x* ip` for every `ip : V × I` (strictly generalizing `draft.tex`, which also
   assumes an extra block-sum condition). -/
theorem open_model_tendsto {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ}
    {y : V × I → ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A) (hloop : HasOutRootSelfLoop W)
    (hopen : OpenModelHyp W A y) :
    IsUnit ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) ∧
    (∃! xStar : V × I → ℝ, xStar = aggMatrix W A *ᵥ xStar + y) ∧
    (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₀ : V × I → ℝ) (k : ℕ),
      ‖orbit W A y x₀ k - ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ *ᵥ y‖ ≤
        C * ‖x₀ - ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ *ᵥ y‖ * ρ ^ k) ∧
    (∀ x₀ : V × I → ℝ, Tendsto (fun k : ℕ ↦ orbit W A y x₀ k) atTop
      (𝓝 (((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ *ᵥ y))) ∧
    ((∀ ip : V × I, 0 ≤ y ip) →
      ∀ ip : V × I, 0 ≤ (((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ *ᵥ y) ip) := by
  have hρ : Matrix.perronRoot (aggMatrix W A) < 1 :=
    open_perronRoot_aggMatrix_lt_one h1 h2 hloop hopen
  have hu : IsUnit ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  have hdet : IsUnit ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmul : ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) *
      ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hmul' : ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ *
      ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  let xStar : V × I → ℝ := ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ *ᵥ y
  have hxStar_sol : xStar = aggMatrix W A *ᵥ xStar + y := by
    have hsub : ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) *ᵥ xStar = y := by
      simp only [xStar, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add, add_comm] at hsub
    exact hsub
  have hxStar_uniq : ∀ x : V × I → ℝ, x = aggMatrix W A *ᵥ x + y → x = xStar := by
    intro x hx
    have hsub : ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) *ᵥ x = y := by
      rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add, add_comm]; exact hx
    calc x = ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ *ᵥ
          (((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A) *ᵥ x) := by
          simp only [Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]
      _ = xStar := by rw [hsub]
  have herr : ∀ (x₀ : V × I → ℝ) (k : ℕ),
      orbit W A y x₀ k - xStar = (aggMatrix W A ^ k) *ᵥ (x₀ - xStar) := by
    intro x₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep_diff : orbit W A y x₀ (k + 1) - xStar =
          aggMatrix W A *ᵥ (orbit W A y x₀ k - xStar) := by
        rw [orbit_succ, step_def]
        conv_lhs => rw [hxStar_sol]
        rw [mulVec_sub]
        ext ip
        simp [Pi.add_apply, Pi.sub_apply]
      rw [hstep_diff, ih, pow_succ', ← Matrix.mulVec_mulVec]
  have hne_VI : Nonempty (V × I) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ((openModelHyp_def W A y).mp hopen).2 (Subsingleton.elim _ _)
  have hexp : ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₀ : V × I → ℝ) (k : ℕ),
      ‖orbit W A y x₀ k - xStar‖ ≤ C * ‖x₀ - xStar‖ * ρ ^ k := by
    obtain ⟨C₁, hC₁, ρ, ⟨hρ₀, hρ₁⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
    refine ⟨C₁ * (Fintype.card (V × I) : ℝ),
      mul_pos hC₁ (Nat.cast_pos.mpr Fintype.card_pos), ρ, ⟨hρ₀, hρ₁⟩, fun x₀ k ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg
      (mul_nonneg (mul_pos hC₁ (Nat.cast_pos.mpr Fintype.card_pos)).le (norm_nonneg _))
      (pow_nonneg hρ₀.le k))).mpr fun ip ↦ ?_
    rw [herr x₀ k]
    simp only [Real.norm_eq_abs, mulVec, dotProduct]
    calc |∑ jq : V × I, (aggMatrix W A ^ k) ip jq * (x₀ jq - xStar jq)|
        ≤ ∑ jq : V × I, |(aggMatrix W A ^ k) ip jq * (x₀ jq - xStar jq)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ jq : V × I, |(aggMatrix W A ^ k) ip jq| * |x₀ jq - xStar jq| := by
          refine Finset.sum_congr rfl fun jq _ ↦ abs_mul _ _
      _ ≤ ∑ _jq : V × I, (C₁ * ρ ^ k) * ‖x₀ - xStar‖ := by
          refine Finset.sum_le_sum fun jq _ ↦ mul_le_mul (hbound k ip jq) ?_ (abs_nonneg _)
            (mul_nonneg hC₁.le (pow_nonneg hρ₀.le k))
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₀ - xStar) jq
      _ = C₁ * (Fintype.card (V × I) : ℝ) * ‖x₀ - xStar‖ * ρ ^ k := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hpow_zero : Tendsto (fun k : ℕ ↦ aggMatrix W A ^ k) atTop (𝓝 0) :=
    Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ
  have hlim : ∀ x₀ : V × I → ℝ, Tendsto (fun k : ℕ ↦ orbit W A y x₀ k) atTop (𝓝 xStar) := by
    intro x₀
    have hdiff_zero : Tendsto (fun k : ℕ ↦ orbit W A y x₀ k - xStar) atTop (𝓝 0) := by
      simp_rw [herr x₀]
      refine tendsto_pi_nhds.mpr fun ip ↦ ?_
      simp only [mulVec, dotProduct, Pi.zero_apply]
      have hsum : Tendsto
          (fun k : ℕ ↦ ∑ jq : V × I, (aggMatrix W A ^ k) ip jq * (x₀ jq - xStar jq))
          atTop (𝓝 (∑ jq : V × I, (0 : Matrix (V × I) (V × I) ℝ) ip jq * (x₀ jq - xStar jq))) :=
        tendsto_finset_sum_open Finset.univ
          (fun jq k ↦ (aggMatrix W A ^ k) ip jq * (x₀ jq - xStar jq))
          (fun jq ↦ (0 : Matrix (V × I) (V × I) ℝ) ip jq * (x₀ jq - xStar jq))
          fun jq _ ↦ ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpow_zero ip)) jq).mul_const _
      simpa using hsum
    have hadd := hdiff_zero.add_const xStar
    simpa [sub_add_cancel] using hadd
  have hnonneg :
      (∀ ip : V × I, 0 ≤ y ip) →
      ∀ ip : V × I, 0 ≤ (((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ *ᵥ y) ip := by
    intro hy_nn ip
    have hprod : IsProductive (aggMatrix W A) :=
      open_aggMatrix_isProductive h1 h2 hloop hopen
    have hAgg_nn : ∀ u v : V × I, 0 ≤ aggMatrix W A u v := ((isProductive_def _).mp hprod).1
    have hinv_nn : ∀ u v : V × I,
        0 ≤ ((1 : Matrix (V × I) (V × I) ℝ) - aggMatrix W A)⁻¹ u v :=
      Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hAgg_nn hρ
    simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg fun jq _ ↦ mul_nonneg (hinv_nn ip jq) (hy_nn jq)
  exact ⟨hu, ⟨xStar, hxStar_sol, hxStar_uniq⟩, hexp, hlim, hnonneg⟩

end LemmaSixAndTheoremTwo

end Papers.arxiv_2412_13564
