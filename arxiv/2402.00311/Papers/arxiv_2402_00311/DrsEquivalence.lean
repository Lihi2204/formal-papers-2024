module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yinjun Wang, Haixiang Lan, and Yinyu Ye, "A Tuning-Free Primal-Dual Splitting Algorithm for
Large-Scale Semidefinite Programming", arXiv:2402.00311, https://arxiv.org/abs/2402.00311.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_00311.Defs

/-!
# Non-Stationary DRS Convergence and PDHG–DRS Equivalence (Appendix)

Formalization of the Appendix results of Wang, Lan, and Ye,
*A Tuning-Free Primal-Dual Splitting Algorithm for Large-Scale Semidefinite Programming*
(`arXiv:2402.00311`):

1. **Theorem A.1**: `theorem_drs` (weak convergence of non-stationary
   Douglas–Rachford splitting for maximally monotone operators on a real Hilbert space, from
   Lorenz–Tran-Dinh 2019) and its finite-dimensional strong specialization `theorem_drs_finDim`.
2. **Lemma A.1**:
   - `lemma1_euclidean`: unconditional existence of `T : EuclideanSpace ℝ (Fin m) →L[ℝ]
     EuclideanSpace ℝ (Fin m)` satisfying `T ∘ T† = R⁻¹ • id - A ∘ A†` whenever `0 < R` and
     `R * sdpOpNormSq A ≤ 1` (requiring no `m ≤ n^2` restriction).
   - `lemma1_matrix`: constructive existence on `Matrix (Fin n) (Fin n) ℝ →L[ℝ]
     EuclideanSpace ℝ (Fin m)` under the paper's proof hypothesis `m ≤ n * n`.
3. **PDHG–DRS monotone inclusion equivalence (`Appendix.tex`, Eq. (17)–(168))**:
   - Monotone operators `sdpDrsB C` and `sdpDrsA A T b` on `WithLp 2 (SymmFrobenius (Fin n) × Ĥ)`,
     their subdifferential characterizations, maximal monotonicity, and zero-set equivalence with
     `IsSdpSubdiffKkt A b C` / `IsSdpKktPair A b C`.
   - Closed-form resolvent formulas `resolvent_sdpDrsB` and `resolvent_sdpDrsA`.
   - Exact algebraic equivalence `nonstatDrsStep_sdpDrs_eq` equating one step of non-stationary
     DRS to the PDHG primal–dual update `(X^k, y^{k+1})` (`pdhgDrsOrderSeq`), yielding
     `pdhgDrsOrderSeq_tendsto_isSdpKktPair`.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `Papers.arxiv_2402_00311`:

- `theorem_drs`, `theorem_drs_finDim`, `lemma1_euclidean`, `lemma1_matrix`.
- `sdpDrsB`, `sdpDrsA`, `sdpDrsAffineSet`, `isMaximalMonotone_sdpDrsB`,
  `isMaximalMonotone_sdpDrsA`, `resolvent_sdpDrsB`, `resolvent_sdpDrsA`,
  `mem_zeroSet_opAdd_sdpDrs_iff`.
- `pdhgDrsOrderStep`, `pdhgDrsOrderSeq`, `nonstatDrsStep_sdpDrs_eq`,
  `pdhgDrsOrderSeq_tendsto_isSdpKktPair`.

## Source correspondence

- `Appendix.tex`: Eq. (3) (lines 22–36), Eq. (11)–(21) (lines 41–78), and lines 80–168.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2402_00311/Errata.lean` for the
missing `m ≤ n^2` and `0 < R ≤ 1 / λ_max(A^T A)` conditions in Lemma A.1.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_00311

section TheoremDRS

/-- **Theorem A.1 (`Appendix.tex`, lines 201–213)**: weak convergence of non-stationary
Douglas–Rachford splitting (`MonotoneOperator.nonstatDrsSeq`) for maximally monotone operators
`A, B : H → Set H` with `(zeroSet (opAdd A B)).Nonempty` under bounded step sizes
`α k ∈ [αMin, αMax]` (`0 < αMin`) and summable step variation `∑ |α (k + 1) - α k| < ∞`. -/
theorem theorem_drs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B)
    (hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty)
    {α : ℕ → ℝ} {αMin αMax : ℝ} (hαMin : 0 < αMin)
    (hα_Icc : ∀ k, α k ∈ Set.Icc αMin αMax)
    (hα_var : Summable (fun k ↦ |α (k + 1) - α k|)) (z₀ : H) :
    ∃ αLim ∈ Set.Icc αMin αMax, ∃ zStar xStar : H,
      Tendsto α atTop (𝓝 αLim) ∧
      zStar ∈ Function.fixedPoints (MonotoneOperator.drsOp A B αLim) ∧
      xStar = MonotoneOperator.resolvent B αLim zStar ∧
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (MonotoneOperator.nonstatDrsSeq A B α z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H zStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H
          (MonotoneOperator.resolvent B (α k) (MonotoneOperator.nonstatDrsSeq A B α z₀ k)))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  MonotoneOperator.nonstationary_drs_tendsto_toWeakSpace hA hB hzer hαMin hα_Icc hα_var
    (fun _ ↦ rfl)

/-- Finite-dimensional strong specialization of `theorem_drs`. -/
theorem theorem_drs_finDim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H]
    {A B : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B)
    (hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty)
    {α : ℕ → ℝ} {αMin αMax : ℝ} (hαMin : 0 < αMin)
    (hα_Icc : ∀ k, α k ∈ Set.Icc αMin αMax)
    (hα_var : Summable (fun k ↦ |α (k + 1) - α k|)) (z₀ : H) :
    ∃ αLim ∈ Set.Icc αMin αMax, ∃ zStar xStar : H,
      Tendsto α atTop (𝓝 αLim) ∧
      zStar ∈ Function.fixedPoints (MonotoneOperator.drsOp A B αLim) ∧
      xStar = MonotoneOperator.resolvent B αLim zStar ∧
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B) ∧
      Tendsto (MonotoneOperator.nonstatDrsSeq A B α z₀) atTop (𝓝 zStar) ∧
      Tendsto (fun k ↦ MonotoneOperator.resolvent B (α k)
          (MonotoneOperator.nonstatDrsSeq A B α z₀ k)) atTop (𝓝 xStar) :=
  MonotoneOperator.nonstationary_drs_seq_tendsto_of_finiteDimensional hA hB hzer hαMin hα_Icc
    hα_var z₀

end TheoremDRS

section Lemma1

variable {n m : ℕ}

private lemma posSemidef_inv_one_sub_sdpGramMatrix
    (A : Fin m → Matrix.SymmFrobenius (Fin n)) {R : ℝ} (hR : 0 < R)
    (hRA : R * sdpOpNormSq A ≤ 1) :
    (R⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - sdpGramMatrix A).PosSemidef := by
  have hHerm : (R⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - sdpGramMatrix A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      sdpGramMatrix_apply]
    rw [real_inner_comm (A j) (A i)]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun y ↦ ?_
  have hy_norm : star y ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ y =
      ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [Matrix.one_mulVec, dotProduct, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_trivial, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  have hy_gram : star y ⬝ᵥ sdpGramMatrix A *ᵥ y =
      ‖sdpAdjointOp A (WithLp.toLp 2 y)‖ ^ 2 := by
    have h1 : star y ⬝ᵥ sdpGramMatrix A *ᵥ y =
        inner ℝ (WithLp.toLp 2 y) ((sdpGramMatrix A).toEuclideanLin (WithLp.toLp 2 y)) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, star_trivial, mul_comm]
    rw [h1, toEuclideanLin_sdpGramMatrix, real_inner_comm,
      inner_sdpForwardOp_eq_inner_sdpAdjointOp, real_inner_self_eq_norm_sq]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hy_norm, hy_gram]
  have hbound : sdpOpNormSq A ≤ R⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hR).mpr (by linarith [mul_comm R (sdpOpNormSq A)])
  have hnorm := norm_sdpAdjointOp_sq_le A (WithLp.toLp 2 y)
  nlinarith [sq_nonneg ‖WithLp.toLp 2 y‖]

/-- **Lemma A.1 (`Appendix.tex`, lines 171–174) — dimension-free Hilbert-space form**: for any
`n m : ℕ`, `A : Fin m → Matrix.SymmFrobenius (Fin n)`, and `0 < R` with
`R * sdpOpNormSq A ≤ 1`, there exists `T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)`
such that `T ∘ T† = R⁻¹ • id - A ∘ A†`. -/
theorem lemma1_euclidean (A : Fin m → Matrix.SymmFrobenius (Fin n)) {R : ℝ} (hR : 0 < R)
    (hRA : R * sdpOpNormSq A ≤ 1) :
    ∃ T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
      T.comp T.adjoint =
        R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) -
          (sdpForwardOp A).comp (sdpAdjointOp A) := by
  classical
  open scoped MatrixOrder in
  let S : Matrix (Fin m) (Fin m) ℝ := R⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - sdpGramMatrix A
  have hS_psd : S.PosSemidef := posSemidef_inv_one_sub_sdpGramMatrix A hR hRA
  let M : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt S
  have hM_herm : M.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hMM : M * M = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hT_symm : (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM_herm
  have hT_adj : T.adjoint = T := by
    ext x : 1
    refine ext_inner_left ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hT_symm z x
  refine ⟨T, ?_⟩
  ext y : 1
  rw [hT_adj, ContinuousLinearMap.comp_apply]
  change M.toEuclideanLin (M.toEuclideanLin y) =
    R⁻¹ • y - sdpForwardOp A (sdpAdjointOp A y)
  have hL : M.toEuclideanLin (M.toEuclideanLin y) = S.toEuclideanLin y := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hMM]
  rw [hL, ← toEuclideanLin_sdpGramMatrix]
  ext i
  simp only [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]

/-- **Lemma A.1 (`Appendix.tex`, lines 171–174) — matrix-domain form under `m ≤ n * n`**: when
`m ≤ n * n`, `0 < R`, and `R * sdpOpNormSq A ≤ 1`, there exists a continuous linear operator
`T : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m)` (with Frobenius inner product on
`WithLp 2 (Matrix (Fin n) (Fin n) ℝ)` / `EuclideanSpace ℝ (Fin n × Fin n)`) satisfying
`T ∘ T† = R⁻¹ • id - A ∘ A†`. -/
theorem lemma1_matrix (A : Fin m → Matrix.SymmFrobenius (Fin n)) {R : ℝ} (hR : 0 < R)
    (hRA : R * sdpOpNormSq A ≤ 1) (hm : m ≤ n * n) :
    ∃ T : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
      T.comp T.adjoint =
        R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) -
          (sdpForwardOp A).comp (sdpAdjointOp A) := by
  obtain ⟨T₀, hT₀⟩ := lemma1_euclidean A hR hRA
  let f : Fin m ↪ Fin n × Fin n :=
    (⟨Fin.castLE hm, Fin.castLE_injective hm⟩ : Fin m ↪ Fin (n * n)).trans
      finProdFinEquiv.symm.toEmbedding
  let emb : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun p ↦ if h : ∃ i, f i = p then v.ofLp h.choose else 0
        map_add' := fun u v ↦ by
          ext p
          simp only [PiLp.add_apply]
          split_ifs <;> simp
        map_smul' := fun r v ↦ by
          ext p
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp }
  have hemb_inner : ∀ u v : EuclideanSpace ℝ (Fin m), inner ℝ (emb u) (emb v) = inner ℝ u v := by
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have hsum : ∑ p : Fin n × Fin n,
        (if h : ∃ i, f i = p then v.ofLp h.choose else 0) *
          (if h : ∃ i, f i = p then u.ofLp h.choose else 0) =
        ∑ i : Fin m, v.ofLp i * u.ofLp i := by
      have hsub : (∑ p : Fin n × Fin n,
          (if h : ∃ i, f i = p then v.ofLp h.choose else 0) *
            (if h : ∃ i, f i = p then u.ofLp h.choose else 0)) =
          ∑ p ∈ Finset.univ.image f,
            (if h : ∃ i, f i = p then v.ofLp h.choose else 0) *
              (if h : ∃ i, f i = p then u.ofLp h.choose else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
        have hnot : ¬∃ i, f i = p := by
          rintro ⟨i, rfl⟩
          exact hp (Finset.mem_image_of_mem f (Finset.mem_univ i))
        simp [hnot]
      rw [hsub, Finset.sum_image (fun i _ j _ h ↦ f.injective h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hex : ∃ j, f j = f i := ⟨i, rfl⟩
      simp
    simpa [RCLike.inner_apply, conj_trivial, emb] using hsum
  have hadj_emb : emb.adjoint.comp emb = ContinuousLinearMap.id ℝ _ := by
    ext u : 1
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hemb_inner]
    rfl
  refine ⟨T₀.comp emb.adjoint, ?_⟩
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc emb.adjoint emb,
    hadj_emb, ContinuousLinearMap.id_comp, hT₀]

end Lemma1

section DRSEquivalence

variable {n m : ℕ}

/-- Auxiliary lifted Hilbert space $\mathbb{S}^n \times \widehat{H}$ equipped with the $\ell^2$
product inner product (`WithLp 2`). -/
abbrev SdpDrsSpace (n : ℕ) (H' : Type*) : Type _ :=
  WithLp 2 (Matrix.SymmFrobenius (Fin n) × H')

/-- Monotone operator $B = \partial f$ on `SdpDrsSpace n H'`, where
$f(X, \widehat{X}) = \langle C, X \rangle_F + \mathbb{I}_{\mathbb{S}_+^n}(X) +
\mathbb{I}_{=0}(\widehat{X})$. -/
def sdpDrsB {H' : Type*} [Zero H'] (C : Matrix.SymmFrobenius (Fin n)) :
    SdpDrsSpace n H' → Set (SdpDrsSpace n H') :=
  fun z ↦ {u | z.snd = 0 ∧
    u.fst - C ∈ VariationalAnalysis.convexNormalCone (ProperCone.psdCone (Fin n) : Set _) z.fst}

/-- Membership characterization for `sdpDrsB`. -/
@[simp, grind =]
theorem mem_sdpDrsB_iff {H' : Type*} [Zero H'] {C : Matrix.SymmFrobenius (Fin n)}
    {z u : SdpDrsSpace n H'} :
    u ∈ sdpDrsB C z ↔
      z.snd = 0 ∧
        u.fst - C ∈
          VariationalAnalysis.convexNormalCone (ProperCone.psdCone (Fin n) : Set _) z.fst :=
  Iff.rfl

/-- `sdpDrsB C` is maximally monotone on `SdpDrsSpace n H'`. -/
theorem isMaximalMonotone_sdpDrsB {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (C : Matrix.SymmFrobenius (Fin n)) :
    MonotoneOperator.IsMaximalMonotone (sdpDrsB (H' := H') C) := by
  have hmono : MonotoneOperator.IsSetMonotone (sdpDrsB (H' := H') C) := by
    intro x y u v hu hv
    rw [mem_sdpDrsB_iff] at hu hv
    have h1 := MonotoneOperator.isSetMonotone_convexNormalCone _ hu.2 hv.2
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
      hu.1, hv.1, sub_zero, inner_zero_left, add_zero]
    rwa [show (u.fst - C) - (v.fst - C) = u.fst - v.fst by abel] at h1
  refine ⟨hmono, fun x u h ↦ ?_⟩
  have hx2 : x.snd = 0 := by
    by_contra hx2_ne
    have hx2_pos : 0 < ‖x.snd‖ := norm_pos_iff.mpr hx2_ne
    have hscale : ∀ t : ℝ,
        WithLp.toLp 2 (C, t • x.snd) ∈ sdpDrsB (H' := H') C (WithLp.toLp 2 (0, 0)) := fun t ↦
      ⟨rfl, by simp⟩
    have hlin : ∀ t : ℝ,
        0 ≤ inner ℝ x.fst (u.fst - C) + (inner ℝ x.snd u.snd - t * ‖x.snd‖ ^ 2) := by
      intro t
      have ht := h (hscale t)
      rw [WithLp.prod_inner_apply] at ht
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
        WithLp.toLp_fst, WithLp.toLp_snd, sub_zero] at ht
      rw [inner_sub_right x.snd u.snd (t • x.snd), real_inner_smul_right,
        real_inner_self_eq_norm_sq] at ht
      linarith
    have hcontra := hlin ((inner ℝ x.fst (u.fst - C) + inner ℝ x.snd u.snd + 1) / ‖x.snd‖ ^ 2)
    have hsq_pos : (0 : ℝ) < ‖x.snd‖ ^ 2 := sq_pos_of_pos hx2_pos
    rw [div_mul_cancel₀ _ hsq_pos.ne'] at hcontra
    linarith
  refine ⟨hx2, ?_⟩
  have hmaxN := MonotoneOperator.isMaximalMonotone_convexNormalCone
    (ProperCone.psdCone (Fin n)).nonempty (ProperCone.psdCone (Fin n)).isClosed
    (ProperCone.psdCone (Fin n)).convex
  refine hmaxN.mem_of_monotone fun y v hv ↦ ?_
  have hy_mem : WithLp.toLp 2 (v + C, (0 : H')) ∈ sdpDrsB (H' := H') C (WithLp.toLp 2 (y, 0)) := by
    rw [mem_sdpDrsB_iff]
    exact ⟨rfl, by simpa using hv⟩
  have hineq := h hy_mem
  rw [WithLp.prod_inner_apply] at hineq
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, hx2, sub_zero, inner_zero_left, add_zero] at hineq
  rwa [show u.fst - (v + C) = (u.fst - C) - v by abel] at hineq

/-- Closed-form resolvent of `sdpDrsB C`:
`J_{α B}(Z, Ẑ) = (Proj_{S_+^n}(Z - α C), 0)`. -/
theorem resolvent_sdpDrsB {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] (C : Matrix.SymmFrobenius (Fin n)) {α : ℝ} (hα : 0 < α)
    (z : SdpDrsSpace n H') :
    MonotoneOperator.resolvent (sdpDrsB C) α z =
      WithLp.toLp 2 ((ProperCone.psdCone (Fin n)).proj (z.fst - α • C), (0 : H')) := by
  symm
  rw [(isMaximalMonotone_sdpDrsB C).eq_resolvent_iff_mem hα, mem_sdpDrsB_iff]
  refine ⟨rfl, ?_⟩
  have hnorm := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    (ProperCone.psdCone (Fin n)).nonempty (ProperCone.psdCone (Fin n)).isClosed
    (ProperCone.psdCone (Fin n)).convex (z.fst - α • C)
  rw [VariationalAnalysis.nearestPointProj_properCone_eq_proj] at hnorm
  have hscaled := VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hα.le) hnorm
  have heq : α⁻¹ • (z.fst - α • C - (ProperCone.psdCone (Fin n)).proj (z.fst - α • C)) =
      (α⁻¹ • (z -
        WithLp.toLp 2 ((ProperCone.psdCone (Fin n)).proj (z.fst - α • C), (0 : H')))).fst -
        C := by
    simp only [WithLp.smul_fst, WithLp.sub_fst, WithLp.toLp_fst, smul_sub,
      smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    abel
  rwa [← heq]

/-- Affine constraint set `{(X, X̂) | A(X) + T(X̂) = b}` in `SdpDrsSpace n H'`. -/
def sdpDrsAffineSet {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (A : Fin m → Matrix.SymmFrobenius (Fin n)) (T : H' →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : Set (SdpDrsSpace n H') :=
  {z | sdpForwardOp A z.fst + T z.snd = b}

/-- Membership characterization for `sdpDrsAffineSet`. -/
@[simp, grind =]
theorem mem_sdpDrsAffineSet_iff {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {T : H' →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {z : SdpDrsSpace n H'} :
    z ∈ sdpDrsAffineSet A T b ↔ sdpForwardOp A z.fst + T z.snd = b := by rfl

/-- `sdpDrsAffineSet A T b` is convex and closed. -/
theorem convex_sdpDrsAffineSet {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (A : Fin m → Matrix.SymmFrobenius (Fin n)) (T : H' →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : Convex ℝ (sdpDrsAffineSet A T b) := by
  intro z₁ hz₁ z₂ hz₂ a₁ a₂ _ _ hab
  rw [mem_sdpDrsAffineSet_iff] at hz₁ hz₂ ⊢
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
    map_add, map_smul]
  calc a₁ • sdpForwardOp A z₁.fst + a₂ • sdpForwardOp A z₂.fst +
          (a₁ • T z₁.snd + a₂ • T z₂.snd)
      = a₁ • (sdpForwardOp A z₁.fst + T z₁.snd) +
          a₂ • (sdpForwardOp A z₂.fst + T z₂.snd) := by
          simp only [smul_add]; abel
    _ = (a₁ + a₂) • b := by rw [hz₁, hz₂, add_smul]
    _ = b := by rw [hab, one_smul]

/-- `sdpDrsAffineSet A T b` is closed. -/
theorem isClosed_sdpDrsAffineSet {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (A : Fin m → Matrix.SymmFrobenius (Fin n)) (T : H' →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : IsClosed (sdpDrsAffineSet A T b) := by
  have hcont : Continuous (fun z : SdpDrsSpace n H' ↦ sdpForwardOp A z.fst + T z.snd) :=
    ((sdpForwardOp A).continuous.comp (WithLp.continuous_fst 2 _ _)).add
      (T.continuous.comp (WithLp.continuous_snd 2 _ _))
  exact isClosed_singleton.preimage hcont

/-- Monotone operator $A = \partial g$ on `SdpDrsSpace n H'`, where
$g(X, \widehat{X}) = \mathbb{I}_{=b}(\mathcal{A}(X) + \mathcal{T}(\widehat{X}))$. -/
noncomputable def sdpDrsA {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (A : Fin m → Matrix.SymmFrobenius (Fin n)) (T : H' →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : SdpDrsSpace n H' → Set (SdpDrsSpace n H') :=
  VariationalAnalysis.convexNormalCone (sdpDrsAffineSet A T b)

/-- `sdpDrsA A T b` is maximally monotone whenever `sdpDrsAffineSet A T b` is nonempty. -/
theorem isMaximalMonotone_sdpDrsA {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {T : H' →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    (hne : (sdpDrsAffineSet A T b).Nonempty) :
    MonotoneOperator.IsMaximalMonotone (sdpDrsA A T b) :=
  MonotoneOperator.isMaximalMonotone_convexNormalCone hne (isClosed_sdpDrsAffineSet A T b)
    (convex_sdpDrsAffineSet A T b)

/-- Closed-form resolvent of `sdpDrsA A T b` when `T ∘ T† + A ∘ A† = R⁻¹ • id` and `0 < R`:
`yNext = (R / α) • (A(w.fst) + T(w.snd) - b)` and
`J_{α A}(w) = (w.fst - α A†(yNext), w.snd - α T†(yNext))`. -/
theorem resolvent_sdpDrsA {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {T : H' →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    {R : ℝ} (hR : 0 < R)
    (hT : T.comp T.adjoint + (sdpForwardOp A).comp (sdpAdjointOp A) =
      R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
    (hne : (sdpDrsAffineSet A T b).Nonempty) {α : ℝ} (hα : 0 < α) (w : SdpDrsSpace n H') :
    let yNext := (R / α) • (sdpForwardOp A w.fst + T w.snd - b)
    MonotoneOperator.resolvent (sdpDrsA A T b) α w =
      WithLp.toLp 2 (w.fst - α • sdpAdjointOp A yNext, w.snd - α • T.adjoint yNext) := by
  intro yNext
  symm
  rw [(isMaximalMonotone_sdpDrsA hne).eq_resolvent_iff_mem hα, sdpDrsA,
    VariationalAnalysis.mem_convexNormalCone_iff]
  have hmem : WithLp.toLp 2 (w.fst - α • sdpAdjointOp A yNext, w.snd - α • T.adjoint yNext) ∈
      sdpDrsAffineSet A T b := by
    rw [mem_sdpDrsAffineSet_iff]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_sub, map_smul]
    have hTT : sdpForwardOp A (sdpAdjointOp A yNext) + T (T.adjoint yNext) = R⁻¹ • yNext := by
      have h := DFunLike.congr_fun hT yNext
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply] at h
      rw [add_comm]
      exact h
    have hsub : (sdpForwardOp A w.fst - α • sdpForwardOp A (sdpAdjointOp A yNext)) +
        (T w.snd - α • T (T.adjoint yNext)) =
        (sdpForwardOp A w.fst + T w.snd) -
          α • (sdpForwardOp A (sdpAdjointOp A yNext) + T (T.adjoint yNext)) := by
      rw [smul_add]; abel
    rw [hsub, hTT, show yNext = (R / α) • (sdpForwardOp A w.fst + T w.snd - b) from rfl,
      smul_smul, smul_smul,
      show α * R⁻¹ * (R / α) = 1 by field_simp [hα.ne', hR.ne'], one_smul]
    abel
  refine ⟨hmem, fun z hz ↦ ?_⟩
  rw [mem_sdpDrsAffineSet_iff] at hz
  have hdiff :
      α⁻¹ • (w -
          WithLp.toLp 2 (w.fst - α • sdpAdjointOp A yNext, w.snd - α • T.adjoint yNext)) =
        WithLp.toLp 2 (sdpAdjointOp A yNext, T.adjoint yNext) := by
    apply (WithLp.equiv 2 _).injective
    ext1
    · simp only [WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.smul_fst, WithLp.sub_fst,
        WithLp.toLp_fst, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    · simp only [WithLp.equiv_apply, WithLp.ofLp_snd, WithLp.smul_snd, WithLp.sub_snd,
        WithLp.toLp_snd, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  rw [hdiff, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd]
  rw [real_inner_comm _ (sdpAdjointOp A yNext), ← inner_sdpForwardOp_eq_inner_sdpAdjointOp,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm yNext, ← inner_add_right]
  have hL : sdpForwardOp A (z.fst - (w.fst - α • sdpAdjointOp A yNext)) +
      T (z.snd - (w.snd - α • T.adjoint yNext)) = 0 := by
    simp only [map_sub, map_smul]
    have hm := mem_sdpDrsAffineSet_iff.mp hmem
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_sub, map_smul] at hm
    have heq :
        (sdpForwardOp A z.fst -
            (sdpForwardOp A w.fst - α • sdpForwardOp A (sdpAdjointOp A yNext))) +
          (T z.snd - (T w.snd - α • T (T.adjoint yNext))) =
        (sdpForwardOp A z.fst + T z.snd) -
          ((sdpForwardOp A w.fst - α • sdpForwardOp A (sdpAdjointOp A yNext)) +
            (T w.snd - α • T (T.adjoint yNext))) := by abel
    rw [heq, hz, hm, sub_self]
  rw [hL, inner_zero_right]

/-- Exact characterization of `zeroSet (opAdd (sdpDrsA A T b) (sdpDrsB C))` when
`T ∘ T† + A ∘ A† = R⁻¹ • id` and `0 < R`: `(X, X̂)` is a zero iff `X̂ = 0` and there exists
a dual multiplier `y` satisfying `IsSdpKktPair A b C X y` (equivalently `IsSdpSubdiffKkt A b C X`).
-/
theorem mem_zeroSet_opAdd_sdpDrs_iff {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {T : H' →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {R : ℝ} (hR : 0 < R)
    (hT : T.comp T.adjoint + (sdpForwardOp A).comp (sdpAdjointOp A) =
      R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
    {z : SdpDrsSpace n H'} :
    z ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd (sdpDrsA A T b) (sdpDrsB C)) ↔
      z.snd = 0 ∧ ∃ y : EuclideanSpace ℝ (Fin m), IsSdpKktPair A b C z.fst y := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, huA, v, hvB, huv⟩
    rw [mem_sdpDrsB_iff] at hvB
    rw [sdpDrsA, VariationalAnalysis.mem_convexNormalCone_iff, mem_sdpDrsAffineSet_iff,
      hvB.1, map_zero, add_zero] at huA
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left huv
    have hL_orth : ∀ h : SdpDrsSpace n H', sdpForwardOp A h.fst + T h.snd = 0 →
        inner ℝ u h = 0 := fun h hh ↦ by
      have hp := huA.2 (z + h) (by
        rw [mem_sdpDrsAffineSet_iff]
        simp only [WithLp.add_fst, WithLp.add_snd, map_add, hvB.1, zero_add]
        have heq : (sdpForwardOp A z.fst + sdpForwardOp A h.fst) + T h.snd =
            sdpForwardOp A z.fst + (sdpForwardOp A h.fst + T h.snd) := by abel
        rw [heq, hh, add_zero, huA.1])
      have hn := huA.2 (z - h) (by
        rw [mem_sdpDrsAffineSet_iff]
        simp only [WithLp.sub_fst, WithLp.sub_snd, map_sub, hvB.1, zero_sub]
        have heq : (sdpForwardOp A z.fst - sdpForwardOp A h.fst) + (-T h.snd) =
            sdpForwardOp A z.fst - (sdpForwardOp A h.fst + T h.snd) := by abel
        rw [map_neg, heq, hh, sub_zero, huA.1])
      rw [add_sub_cancel_left] at hp
      rw [sub_sub_cancel_left, inner_neg_right] at hn
      linarith
    let y : EuclideanSpace ℝ (Fin m) := R • (sdpForwardOp A u.fst + T u.snd)
    have hu_adj : u = WithLp.toLp 2 (sdpAdjointOp A y, T.adjoint y) := by
      have hdiff_orth :
          sdpForwardOp A (u.fst - sdpAdjointOp A y) + T (u.snd - T.adjoint y) = 0 := by
        rw [map_sub, map_sub]
        have hTT : sdpForwardOp A (sdpAdjointOp A y) + T (T.adjoint y) = R⁻¹ • y := by
          have h := DFunLike.congr_fun hT y
          simp only [add_apply, ContinuousLinearMap.comp_apply,
            smul_apply, ContinuousLinearMap.id_apply] at h
          rw [add_comm]
          exact h
        have hsub : (sdpForwardOp A u.fst - sdpForwardOp A (sdpAdjointOp A y)) +
            (T u.snd - T (T.adjoint y)) =
            (sdpForwardOp A u.fst + T u.snd) -
              (sdpForwardOp A (sdpAdjointOp A y) + T (T.adjoint y)) := by abel
        rw [hsub, hTT, show y = R • (sdpForwardOp A u.fst + T u.snd) from rfl, smul_smul,
          inv_mul_cancel₀ hR.ne', one_smul, sub_self]
      have hperp := hL_orth (u - WithLp.toLp 2 (sdpAdjointOp A y, T.adjoint y)) (by
        simpa only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
          using hdiff_orth)
      have hnorm_sq : ‖u - WithLp.toLp 2 (sdpAdjointOp A y, T.adjoint y)‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left]
        have h2 : inner ℝ (WithLp.toLp 2 (sdpAdjointOp A y, T.adjoint y))
            (u - WithLp.toLp 2 (sdpAdjointOp A y, T.adjoint y)) = 0 := by
          rw [WithLp.prod_inner_apply]
          simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
            WithLp.toLp_fst, WithLp.toLp_snd]
          rw [real_inner_comm _ (sdpAdjointOp A y), ← inner_sdpForwardOp_eq_inner_sdpAdjointOp,
            ContinuousLinearMap.adjoint_inner_left, real_inner_comm y, ← inner_add_right,
            hdiff_orth, inner_zero_right]
        linarith
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm_sq
      exact hnorm_sq
    have hv1 : v.fst = -sdpAdjointOp A y := by
      have h1 : u.fst = -v.fst := by rw [hu_eq]; rfl
      have h2 : u.fst = sdpAdjointOp A y := by rw [hu_adj]; rfl
      rw [← h2, h1, neg_neg]
    have hv_norm := hvB.2
    rw [hv1] at hv_norm
    rw [VariationalAnalysis.mem_convexNormalCone_iff] at hv_norm
    refine ⟨hvB.1, y, ?_⟩
    rw [isSdpKktPair_iff]
    refine ⟨hv_norm.1, huA.1, ?_, ?_⟩
    · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
      intro Z hZ
      have hin := hv_norm.2 (z.fst + Z) ((ProperCone.psdCone (Fin n)).add_mem hv_norm.1 hZ)
      rw [add_sub_cancel_left, show -sdpAdjointOp A y - C = -(C + sdpAdjointOp A y) by abel,
        inner_neg_left, neg_nonpos] at hin
      exact hin
    · have h0 := hv_norm.2 0 (ProperCone.psdCone (Fin n)).zero_mem
      have h2 := hv_norm.2 ((2 : ℝ) • z.fst)
        ((ProperCone.psdCone (Fin n)).smul_mem hv_norm.1 zero_le_two)
      rw [zero_sub, show -sdpAdjointOp A y - C = -(C + sdpAdjointOp A y) by abel,
        inner_neg_left, inner_neg_right, neg_neg] at h0
      rw [show (2 : ℝ) • z.fst - z.fst = z.fst by rw [two_smul]; abel,
        show -sdpAdjointOp A y - C = -(C + sdpAdjointOp A y) by abel,
        inner_neg_left, neg_nonpos] at h2
      linarith
  · rintro ⟨hz2, y, hkkt⟩
    have hkkt' := isSdpKktPair_iff.mp hkkt
    refine ⟨WithLp.toLp 2 (sdpAdjointOp A y, T.adjoint y), ?_,
      WithLp.toLp 2 (-sdpAdjointOp A y, -T.adjoint y), ?_, ?_⟩
    · rw [sdpDrsA, VariationalAnalysis.mem_convexNormalCone_iff]
      refine ⟨by rw [mem_sdpDrsAffineSet_iff, hz2, map_zero, add_zero, hkkt'.2.1], fun w hw ↦ ?_⟩
      rw [mem_sdpDrsAffineSet_iff] at hw
      rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd]
      rw [real_inner_comm _ (sdpAdjointOp A y), ← inner_sdpForwardOp_eq_inner_sdpAdjointOp,
        ContinuousLinearMap.adjoint_inner_left, real_inner_comm y, ← inner_add_right,
        map_sub, map_sub, hz2, map_zero, sub_zero,
        show (sdpForwardOp A w.fst - sdpForwardOp A z.fst) + T w.snd =
          (sdpForwardOp A w.fst + T w.snd) - sdpForwardOp A z.fst by abel,
        hw, hkkt'.2.1, sub_self, inner_zero_right]
    · rw [mem_sdpDrsB_iff]
      refine ⟨hz2, ?_⟩
      rw [VariationalAnalysis.mem_convexNormalCone_iff]
      refine ⟨hkkt'.1, fun W hW ↦ ?_⟩
      simp only [WithLp.toLp_fst]
      rw [show -sdpAdjointOp A y - C = -(C + sdpAdjointOp A y) by abel,
        inner_neg_left, inner_sub_right, hkkt'.2.2.2, sub_zero, neg_nonpos]
      exact ProperCone.inner_nonneg_of_mem_psdCone hkkt'.2.2.1 hW
    · apply (WithLp.equiv 2 _).injective
      ext1 <;> simp

/-- One step of DRS-ordered PDHG (`Appendix.tex`, Eq. (165)–(166), Algorithm 5 order):
given `(XPrev, yCurr)` and step parameters `αPrev, αCurr`,
- `XCurr = Proj_{S_+^n}(XPrev - αPrev (A^T(yCurr) + C))`
- `yNext = yCurr + (R / αCurr) (A(XCurr + (αCurr / αPrev)(XCurr - XPrev)) - b)`. -/
noncomputable def pdhgDrsOrderStep (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (R αPrev αCurr : ℝ) (XPrev : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let XCurr := (ProperCone.psdCone (Fin n)).proj (XPrev - αPrev • (sdpAdjointOp A yCurr + C))
  let θ := αCurr / αPrev
  let β := R / αCurr
  let yNext := yCurr + β • (sdpForwardOp A (XCurr + θ • (XCurr - XPrev)) - b)
  (XCurr, yNext)

/-- Definitional formula for `pdhgDrsOrderStep`. -/
theorem pdhgDrsOrderStep_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (R αPrev αCurr : ℝ) (XPrev : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    pdhgDrsOrderStep A b C R αPrev αCurr XPrev yCurr =
      let XCurr := (ProperCone.psdCone (Fin n)).proj (XPrev - αPrev • (sdpAdjointOp A yCurr + C))
      (XCurr, yCurr + (R / αCurr) •
        (sdpForwardOp A (XCurr + (αCurr / αPrev) • (XCurr - XPrev)) - b)) := by rfl

/-- Exact algebraic equivalence between one step of non-stationary DRS
(`MonotoneOperator.nonstatDrsStep`) on `(sdpDrsA A T b, sdpDrsB C)` and `pdhgDrsOrderStep`
(`Appendix.tex`, Eq. (41)–(168)). -/
theorem nonstatDrsStep_sdpDrs_eq {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {T : H' →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    (C : Matrix.SymmFrobenius (Fin n)) {R αPrev αCurr : ℝ} (hR : 0 < R)
    (hT : T.comp T.adjoint + (sdpForwardOp A).comp (sdpAdjointOp A) =
      R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
    (hne : (sdpDrsAffineSet A T b).Nonempty)
    (hPrev : 0 < αPrev) (hCurr : 0 < αCurr)
    (XPrev : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    let z : SdpDrsSpace n H' :=
      WithLp.toLp 2 (XPrev - αPrev • sdpAdjointOp A yCurr, -(αPrev • T.adjoint yCurr))
    let st := pdhgDrsOrderStep A b C R αPrev αCurr XPrev yCurr
    MonotoneOperator.nonstatDrsStep (sdpDrsA A T b) (sdpDrsB C) αPrev αCurr z =
      WithLp.toLp 2 (st.1 - αCurr • sdpAdjointOp A st.2, -(αCurr • T.adjoint st.2)) := by
  intro z st
  have hresB : MonotoneOperator.resolvent (sdpDrsB (H' := H') C) αPrev z =
      WithLp.toLp 2 (st.1, (0 : H')) := by
    rw [resolvent_sdpDrsB C hPrev z]
    congr 1
    ext1
    · dsimp only [z, st, pdhgDrsOrderStep]
      rw [WithLp.toLp_fst]
      congr 1
      rw [smul_add, sub_add_eq_sub_sub]
    · rfl
  let w : SdpDrsSpace n H' :=
    MonotoneOperator.resolvent (sdpDrsB C) αPrev z +
      (αCurr / αPrev) • (MonotoneOperator.resolvent (sdpDrsB C) αPrev z - z)
  have hw1 : w.fst = st.1 + (αCurr / αPrev) • (st.1 - XPrev) + αCurr • sdpAdjointOp A yCurr := by
    dsimp only [w]
    rw [hresB]
    simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.sub_fst, WithLp.toLp_fst, z]
    rw [show st.1 - (XPrev - αPrev • sdpAdjointOp A yCurr) =
        (st.1 - XPrev) + αPrev • sdpAdjointOp A yCurr by abel,
      smul_add, smul_smul, div_mul_cancel₀ _ hPrev.ne']
    abel
  have hw2 : w.snd = αCurr • T.adjoint yCurr := by
    dsimp only [w]
    rw [hresB]
    simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.sub_snd, WithLp.toLp_snd,
      z, zero_add, zero_sub, neg_neg, smul_smul, div_mul_cancel₀ _ hPrev.ne']
  have hTT_y : sdpForwardOp A (sdpAdjointOp A yCurr) + T (T.adjoint yCurr) = R⁻¹ • yCurr := by
    have h := DFunLike.congr_fun hT yCurr
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply] at h
    rw [add_comm]
    exact h
  have hL_w : sdpForwardOp A w.fst + T w.snd - b =
      (sdpForwardOp A (st.1 + (αCurr / αPrev) • (st.1 - XPrev)) - b) +
        (αCurr / R) • yCurr := by
    rw [hw1, hw2, map_add, map_smul, map_smul, add_assoc, ← smul_add, hTT_y, smul_smul,
      ← div_eq_mul_inv αCurr R]
    abel
  have hy_eq : (R / αCurr) • (sdpForwardOp A w.fst + T w.snd - b) = st.2 := by
    rw [hL_w, smul_add, smul_smul,
      show (R / αCurr) * (αCurr / R) = 1 by field_simp [hR.ne', hCurr.ne'], one_smul]
    dsimp only [st, pdhgDrsOrderStep]
    abel
  rw [MonotoneOperator.nonstatDrsStep_def]
  change MonotoneOperator.resolvent (sdpDrsA A T b) αCurr w +
      (αCurr / αPrev) • (z - MonotoneOperator.resolvent (sdpDrsB C) αPrev z) = _
  rw [resolvent_sdpDrsA hR hT hne hCurr w, hy_eq, hresB]
  apply (WithLp.equiv 2 _).injective
  ext1
  · simp only [WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.add_fst, WithLp.smul_fst,
      WithLp.sub_fst, WithLp.toLp_fst, hw1, z]
    rw [show (XPrev - αPrev • sdpAdjointOp A yCurr) - st.1 =
        -((st.1 - XPrev) + αPrev • sdpAdjointOp A yCurr) by abel,
      smul_neg, smul_add, smul_smul, div_mul_cancel₀ _ hPrev.ne']
    abel
  · simp only [WithLp.equiv_apply, WithLp.ofLp_snd, WithLp.add_snd, WithLp.smul_snd,
      WithLp.sub_snd, WithLp.toLp_snd, hw2, z, sub_zero, smul_neg, smul_smul,
      div_mul_cancel₀ _ hPrev.ne']
    abel

/-- DRS-ordered PDHG sequence generated by iterating `pdhgDrsOrderStep` along a step-size
schedule `α : ℕ → ℝ` (where `X k` uses `α (k - 1)` and `y (k + 1)` uses `α k`, matching
Algorithm 5 and Appendix Eq. (165)–(166)). -/
noncomputable def pdhgDrsOrderSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (R : ℝ) (α : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    ℕ → Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)
  | 0 => (X₀, y₁)
  | k + 1 =>
    let cur := pdhgDrsOrderSeq A b C R α X₀ y₁ k
    pdhgDrsOrderStep A b C R (α k) (α (k + 1)) cur.1 cur.2

/-- Initial iterate of `pdhgDrsOrderSeq`. -/
@[simp, grind =]
theorem pdhgDrsOrderSeq_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (R : ℝ) (α : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    pdhgDrsOrderSeq A b C R α X₀ y₁ 0 = (X₀, y₁) := by rfl

/-- Recursive step of `pdhgDrsOrderSeq`. -/
@[simp, grind =]
theorem pdhgDrsOrderSeq_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (R : ℝ) (α : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    pdhgDrsOrderSeq A b C R α X₀ y₁ (k + 1) =
      pdhgDrsOrderStep A b C R (α k) (α (k + 1))
        (pdhgDrsOrderSeq A b C R α X₀ y₁ k).1
        (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2 := by rfl

/-- Convergence of the DRS-ordered PDHG sequence `pdhgDrsOrderSeq` deduced directly from
`theorem_drs_finDim` and `nonstatDrsStep_sdpDrs_eq` (`0 < R`, `R * sdpOpNormSq A ≤ 1`). -/
theorem pdhgDrsOrderSeq_tendsto_isSdpKktPair
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {R : ℝ} (hR : 0 < R) (hRA : R * sdpOpNormSq A ≤ 1)
    {α : ℕ → ℝ} {αMin αMax : ℝ} (hαMin : 0 < αMin)
    (hα_Icc : ∀ k, α k ∈ Set.Icc αMin αMax)
    (hα_var : Summable (fun k ↦ |α (k + 1) - α k|))
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    ∃ XStar : Matrix.SymmFrobenius (Fin n), ∃ yStar : EuclideanSpace ℝ (Fin m),
      IsSdpKktPair A b C XStar yStar ∧
      IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (pdhgDrsOrderSeq A b C R α X₀ y₁ k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2) atTop (𝓝 yStar) := by
  obtain ⟨T, hT⟩ := lemma1_euclidean A hR hRA
  have hT' : T.comp T.adjoint + (sdpForwardOp A).comp (sdpAdjointOp A) =
      R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [hT]
    abel
  obtain ⟨X₀', y₀', hkkt₀⟩ := hkkt_ex
  have hkkt₀' := isSdpKktPair_iff.mp hkkt₀
  have hne : (sdpDrsAffineSet A T b).Nonempty :=
    ⟨WithLp.toLp 2 (X₀', 0), by simp [mem_sdpDrsAffineSet_iff, hkkt₀'.2.1]⟩
  have hzer : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (sdpDrsA A T b) (sdpDrsB C))).Nonempty :=
    ⟨WithLp.toLp 2 (X₀', 0), (mem_zeroSet_opAdd_sdpDrs_iff hR hT').mpr ⟨rfl, y₀', hkkt₀⟩⟩
  let z₀ : SdpDrsSpace n (EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (X₀ - α 0 • sdpAdjointOp A y₁, -(α 0 • T.adjoint y₁))
  have hα_pos : ∀ k, 0 < α k := fun k ↦ hαMin.trans_le (hα_Icc k).1
  obtain ⟨αLim, hαLim, zStar, xStar, hα_lim, hzStar, hx_eq, hxStar, hz_lim, hx_lim⟩ :=
    theorem_drs_finDim (isMaximalMonotone_sdpDrsA hne) (isMaximalMonotone_sdpDrsB C)
      hzer hαMin hα_Icc hα_var z₀
  have hseq_eq : ∀ k : ℕ,
      MonotoneOperator.nonstatDrsSeq (sdpDrsA A T b) (sdpDrsB C) α z₀ k =
        let st := pdhgDrsOrderSeq A b C R α X₀ y₁ k
        WithLp.toLp 2 (st.1 - α k • sdpAdjointOp A st.2, -(α k • T.adjoint st.2)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [MonotoneOperator.nonstatDrsSeq_succ, ih, pdhgDrsOrderSeq_succ]
      exact nonstatDrsStep_sdpDrs_eq C hR hT' hne (hα_pos k) (hα_pos (k + 1)) _ _
  have hX_eq : ∀ k : ℕ,
      (MonotoneOperator.resolvent (sdpDrsB C) (α k)
        (MonotoneOperator.nonstatDrsSeq (sdpDrsA A T b) (sdpDrsB C) α z₀ k)).fst =
      (pdhgDrsOrderSeq A b C R α X₀ y₁ (k + 1)).1 := fun k ↦ by
    rw [hseq_eq k, resolvent_sdpDrsB C (hα_pos k)]
    dsimp only [pdhgDrsOrderSeq_succ, pdhgDrsOrderStep]
    simp only [WithLp.toLp_fst]
    congr 1
    rw [smul_add, sub_add_eq_sub_sub]
  have hX_tendsto : Tendsto (fun k ↦ (pdhgDrsOrderSeq A b C R α X₀ y₁ k).1)
      atTop (𝓝 xStar.fst) := by
    have hx_fst : Tendsto (fun k ↦
        (MonotoneOperator.resolvent (sdpDrsB C) (α k)
          (MonotoneOperator.nonstatDrsSeq (sdpDrsA A T b) (sdpDrsB C) α z₀ k)).fst)
        atTop (𝓝 xStar.fst) :=
      (WithLp.continuous_fst 2 _ _).continuousAt.tendsto.comp hx_lim
    have hx_shift : Tendsto (fun k ↦ (pdhgDrsOrderSeq A b C R α X₀ y₁ (k + 1)).1)
        atTop (𝓝 xStar.fst) :=
      hx_fst.congr fun k ↦ hX_eq k
    exact (tendsto_add_atTop_iff_nat 1).mp hx_shift
  have hαLim_pos : 0 < αLim := hαMin.trans_le hαLim.1
  have hfix := ((isMaximalMonotone_sdpDrsA hne).mem_fixedPoints_drsOp_iff
    (isMaximalMonotone_sdpDrsB C) hαLim_pos).mp hzStar
  obtain ⟨w, hwB, hwA, hz_eq⟩ := hfix
  rw [← hx_eq] at hz_eq hwA hwB
  rw [mem_sdpDrsB_iff] at hwB
  have hx2 : xStar.snd = 0 := hwB.1
  have huA : -w ∈ sdpDrsA A T b xStar := hwA
  rw [sdpDrsA, VariationalAnalysis.mem_convexNormalCone_iff, mem_sdpDrsAffineSet_iff,
    hx2, map_zero, add_zero] at huA
  have hL_orth : ∀ h : SdpDrsSpace n (EuclideanSpace ℝ (Fin m)),
      sdpForwardOp A h.fst + T h.snd = 0 → inner ℝ (-w) h = 0 := fun h hh ↦ by
    have hp := huA.2 (xStar + h) (by
      rw [mem_sdpDrsAffineSet_iff]
      simp only [WithLp.add_fst, WithLp.add_snd, map_add, hx2, zero_add]
      have heq : (sdpForwardOp A xStar.fst + sdpForwardOp A h.fst) + T h.snd =
          sdpForwardOp A xStar.fst + (sdpForwardOp A h.fst + T h.snd) := by abel
      rw [heq, hh, add_zero, huA.1])
    have hn := huA.2 (xStar - h) (by
      rw [mem_sdpDrsAffineSet_iff]
      simp only [WithLp.sub_fst, WithLp.sub_snd, map_sub, hx2, zero_sub]
      have heq : (sdpForwardOp A xStar.fst - sdpForwardOp A h.fst) + (-T h.snd) =
          sdpForwardOp A xStar.fst - (sdpForwardOp A h.fst + T h.snd) := by abel
      rw [map_neg, heq, hh, sub_zero, huA.1])
    rw [add_sub_cancel_left] at hp
    rw [sub_sub_cancel_left, inner_neg_right] at hn
    linarith
  let yLim : EuclideanSpace ℝ (Fin m) := R • (sdpForwardOp A (-w).fst + T (-w).snd)
  have hu_adj : -w = WithLp.toLp 2 (sdpAdjointOp A yLim, T.adjoint yLim) := by
    have hdiff_orth : sdpForwardOp A ((-w).fst - sdpAdjointOp A yLim) +
        T ((-w).snd - T.adjoint yLim) = 0 := by
      rw [map_sub, map_sub]
      have hTT : sdpForwardOp A (sdpAdjointOp A yLim) + T (T.adjoint yLim) = R⁻¹ • yLim := by
        have h := DFunLike.congr_fun hT' yLim
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.id_apply] at h
        rw [add_comm]
        exact h
      have hsub : (sdpForwardOp A (-w).fst - sdpForwardOp A (sdpAdjointOp A yLim)) +
          (T (-w).snd - T (T.adjoint yLim)) =
          (sdpForwardOp A (-w).fst + T (-w).snd) -
            (sdpForwardOp A (sdpAdjointOp A yLim) + T (T.adjoint yLim)) := by abel
      rw [hsub, hTT, show yLim = R • (sdpForwardOp A (-w).fst + T (-w).snd) from rfl, smul_smul,
        inv_mul_cancel₀ hR.ne', one_smul, sub_self]
    have hperp := hL_orth (-w - WithLp.toLp 2 (sdpAdjointOp A yLim, T.adjoint yLim)) (by
      simpa only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
        using hdiff_orth)
    have hnorm_sq : ‖-w - WithLp.toLp 2 (sdpAdjointOp A yLim, T.adjoint yLim)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      have h2 : inner ℝ (WithLp.toLp 2 (sdpAdjointOp A yLim, T.adjoint yLim))
          (-w - WithLp.toLp 2 (sdpAdjointOp A yLim, T.adjoint yLim)) = 0 := by
        rw [WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
          WithLp.toLp_fst, WithLp.toLp_snd]
        rw [real_inner_comm _ (sdpAdjointOp A yLim), ← inner_sdpForwardOp_eq_inner_sdpAdjointOp,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm yLim, ← inner_add_right,
          hdiff_orth, inner_zero_right]
      linarith
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm_sq
    exact hnorm_sq
  have hw1 : w.fst = -sdpAdjointOp A yLim := by
    have h1 : (-w).fst = -w.fst := rfl
    have h2 : (-w).fst = sdpAdjointOp A yLim := by rw [hu_adj]; rfl
    rw [← h2, h1, neg_neg]
  have hw2 : w.snd = -T.adjoint yLim := by
    have h1 : (-w).snd = -w.snd := rfl
    have h2 : (-w).snd = T.adjoint yLim := by rw [hu_adj]; rfl
    rw [← h2, h1, neg_neg]
  have hkktLim : IsSdpKktPair A b C xStar.fst yLim := by
    rw [isSdpKktPair_iff]
    have hw_norm := hwB.2
    rw [hw1, VariationalAnalysis.mem_convexNormalCone_iff] at hw_norm
    refine ⟨hw_norm.1, huA.1, ?_, ?_⟩
    · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
      intro Z hZ
      have hin := hw_norm.2 (xStar.fst + Z) ((ProperCone.psdCone (Fin n)).add_mem hw_norm.1 hZ)
      rw [add_sub_cancel_left, show -sdpAdjointOp A yLim - C = -(C + sdpAdjointOp A yLim) by abel,
        inner_neg_left, neg_nonpos] at hin
      exact hin
    · have h0 := hw_norm.2 0 (ProperCone.psdCone (Fin n)).zero_mem
      have h2 := hw_norm.2 ((2 : ℝ) • xStar.fst)
        ((ProperCone.psdCone (Fin n)).smul_mem hw_norm.1 zero_le_two)
      rw [zero_sub, show -sdpAdjointOp A yLim - C = -(C + sdpAdjointOp A yLim) by abel,
        inner_neg_left, inner_neg_right, neg_neg] at h0
      rw [show (2 : ℝ) • xStar.fst - xStar.fst = xStar.fst by rw [two_smul]; abel,
        show -sdpAdjointOp A yLim - C = -(C + sdpAdjointOp A yLim) by abel,
        inner_neg_left, neg_nonpos] at h2
      linarith
  have hy_tendsto : Tendsto (fun k ↦ (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2)
      atTop (𝓝 yLim) := by
    let Φ : SdpDrsSpace n (EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (sdpForwardOp A).comp (WithLp.fstL 2 ℝ _ _) + T.comp (WithLp.sndL 2 ℝ _ _)
    have hΦ_z : ∀ k : ℕ,
        Φ (MonotoneOperator.nonstatDrsSeq (sdpDrsA A T b) (sdpDrsB C) α z₀ k) =
          sdpForwardOp A (pdhgDrsOrderSeq A b C R α X₀ y₁ k).1 -
            (α k / R) • (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2 := fun k ↦ by
      rw [hseq_eq k]
      dsimp only [Φ]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        map_sub, map_smul, map_neg]
      have hTT := DFunLike.congr_fun hT' (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply] at hTT
      rw [add_comm] at hTT
      rw [sub_eq_add_neg, add_assoc, ← neg_add, ← smul_add, hTT, smul_smul,
        ← div_eq_mul_inv, ← sub_eq_add_neg]
    have hΦ_zStar : Φ zStar = b - (αLim / R) • yLim := by
      rw [hz_eq]
      dsimp only [Φ]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        WithLp.fstL_apply, WithLp.sndL_apply, hx2, hw1, hw2,
        map_add, map_smul, map_neg, map_zero, huA.1, add_zero]
      have hTT := DFunLike.congr_fun hT' yLim
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply] at hTT
      rw [add_comm] at hTT
      rw [← neg_add, smul_neg, hTT, smul_smul, ← div_eq_mul_inv, sub_eq_add_neg]
    have hΦ_lim : Tendsto (fun k ↦
        sdpForwardOp A (pdhgDrsOrderSeq A b C R α X₀ y₁ k).1 -
          (α k / R) • (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2)
        atTop (𝓝 (b - (αLim / R) • yLim)) := by
      rw [← hΦ_zStar]
      exact (Φ.continuous.continuousAt.tendsto.comp hz_lim).congr fun k ↦ hΦ_z k
    have hAx_lim : Tendsto (fun k ↦ sdpForwardOp A (pdhgDrsOrderSeq A b C R α X₀ y₁ k).1)
        atTop (𝓝 b) := by
      have h := (sdpForwardOp A).continuous.continuousAt.tendsto.comp hX_tendsto
      rw [huA.1] at h
      exact h
    have hscaled_lim : Tendsto (fun k ↦ (α k / R) • (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2)
        atTop (𝓝 ((αLim / R) • yLim)) := by
      have hsub := hAx_lim.sub hΦ_lim
      simpa only [sub_sub_cancel] using hsub
    have hinv_lim : Tendsto (fun k ↦ R / α k) atTop (𝓝 (R / αLim)) :=
      tendsto_const_nhds.div hα_lim hαLim_pos.ne'
    have hfin := hinv_lim.smul hscaled_lim
    have hcongr1 : (fun k ↦ (R / α k) • (α k / R) • (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2) =
        (fun k ↦ (pdhgDrsOrderSeq A b C R α X₀ y₁ k).2) := by
      funext k
      rw [smul_smul, show R / α k * (α k / R) = 1 by field_simp [hR.ne', (hα_pos k).ne'],
        one_smul]
    have hcongr2 : (R / αLim) • (αLim / R) • yLim = yLim := by
      rw [smul_smul, show R / αLim * (αLim / R) = 1 by field_simp [hR.ne', hαLim_pos.ne'],
        one_smul]
    rwa [hcongr1, hcongr2] at hfin
  exact ⟨xStar.fst, yLim, hkktLim, hkktLim.isSdpSubdiffKkt, hX_tendsto, hy_tendsto⟩

end DRSEquivalence

end Papers.arxiv_2402_00311
