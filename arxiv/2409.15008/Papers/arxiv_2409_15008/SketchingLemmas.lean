module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Miani, Lorenzo Beretta, Søren
   Hauberg, "Sketched Lanczos uncertainty score: a low-memory summary of the Fisher
   information", arXiv:2409.15008 (v1), https://arxiv.org/abs/2409.15008. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15008.LanczosSubspace
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.PosDef

/-!
# Sketching Low-Rank Matrices, Orthonormalizing the Sketch, and Matrix-Query Extensions

Formalization of Section 3.1 and Appendix A (A.1–A.3) of Marco Miani, Lorenzo Beretta, and Søren
Hauberg, *"Sketched Lanczos uncertainty score: a low-memory summary of the Fisher information"*
(`arXiv:2409.15008v1`), under standard Lean axioms.

## Main declarations

- `colVec`, `transpose_toEuclideanLin_apply_eq_inner_colVec`, `norm_colVec_le`,
  `abs_sketched_quadForm_apply_sub_le`, `abs_norm_sketched_quadForm_sub_le_of_colwise`,
  `norm_sketched_quadForm_sub_le_of_sup`, `probReal_realSRFT_sketch_quadForm_hom`,
  `probReal_realSRFT_sketch_quadForm_unit`, `probReal_realSRFT_sketch_quadForm_of_norm_le`,
  `probReal_realSRFT_sketch_quadForm_of_poly_delta`.
- `orthSketchProxy`, `orthSketchProxy_gram_and_range`, `orthSketch_deterministic`,
  `probReal_realSRFT_orthonormalize_sketch`,
  `probReal_realSRFT_orthonormalize_sketch_of_poly_delta`.
- `frobenius_norm_sq_eq_sum_colVec`, `frobenius_sq_sketched_sub_le`,
  `probReal_realSRFT_sketch_matrix`, `frobenius_sq_orthSketch_sub_le`,
  `probReal_realSRFT_orthonormalize_sketch_matrix`,
  `probReal_realSRFT_orthonormalize_sketch_matrix_of_poly_delta`,
  `exists_sketchingLemmas_witness_fin_two`.

## Source correspondence

- `sections/03method.tex:19-26` &
  `sections/appendix/dimensionality_reduction.tex:31-44`: §1 coordinatewise polarization & union
  bound for sketching low-rank matrices.
- `sections/03method.tex:33-44`
  & `sections/appendix/dimensionality_reduction.tex:47-70`: §2 sketch
  orthonormalization, range invariance, and $k \times k$ Gram closeness.
- `sections/appendix/dimensionality_reduction.tex:76-100`:
  §3 matrix-query Frobenius extension.

## Formalization notes

- `sections/03method.tex:35-43` & `sections/appendix/dimensionality_reduction.tex:76-85`
  (`arXiv:2409.15008v1`): the oblivious high-probability guarantees hold per fixed $(V, v)$ and per
  fixed $(V, J)$ (matching their proofs in `dimensionality_reduction.tex:55, 69, 88`), and use
  $\log(4 p / \delta)$ for unrestricted $\delta \in (0, 1/2)$ or $\log p$ under $\delta \ge
  p^{-\gamma}$; see `README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2409_15008

open MeasureTheory ProbabilityTheory WithLp
open Matrix (realSRFT srftMeasure IsSubspaceEmbedding toEuclideanLin)
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Coordinatewise Polarization and Sketching Low-Rank Matrices -/

/-- The $i$-th column of $U \in \mathbb{R}^{p \times m}$ in `EuclideanSpace ℝ (Fin p)`. -/
def colVec {p m : ℕ} (U : Matrix (Fin p) (Fin m) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin p) :=
  U.toEuclideanLin (EuclideanSpace.single i 1)

theorem colVec_def {p m : ℕ} (U : Matrix (Fin p) (Fin m) ℝ) (i : Fin m) :
    colVec U i = U.toEuclideanLin (EuclideanSpace.single i 1) := by
  rfl

@[simp] theorem colVec_apply {p m : ℕ} (U : Matrix (Fin p) (Fin m) ℝ) (i : Fin m) (j : Fin p) :
    colVec U i j = U j i := by
  simp [colVec, toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

private lemma colVec_mul {s p m : ℕ} (S : Matrix (Fin s) (Fin p) ℝ) (U : Matrix (Fin p) (Fin m) ℝ)
    (i : Fin m) : colVec (S * U) i = S.toEuclideanLin (colVec U i) := by
  simp [colVec, toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Coordinate $i$ of $U^\top v$ equals the Euclidean inner product $\langle U^i, v\rangle$. -/
theorem transpose_toEuclideanLin_apply_eq_inner_colVec {p k : ℕ} (U : Matrix (Fin p) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (i : Fin k) : (Uᵀ.toEuclideanLin v) i = ⟪colVec U i, v⟫ := by
  have hi : (Uᵀ.toEuclideanLin v) i = ⟪EuclideanSpace.single i (1 : ℝ), Uᵀ.toEuclideanLin v⟫ := by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [hi, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, colVec]

/-- Coordinate $i$ of $(S U)^\top (S v)$ equals $\langle S U^i, S v\rangle$. -/
theorem sketched_transpose_toEuclideanLin_apply_eq_inner {s p k : ℕ}
    (S : Matrix (Fin s) (Fin p) ℝ) (U : Matrix (Fin p) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (i : Fin k) :
    (((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin v)) i =
      ⟪S.toEuclideanLin (colVec U i), S.toEuclideanLin v⟫ := by
  rw [transpose_toEuclideanLin_apply_eq_inner_colVec, colVec_mul]

private lemma finrank_span_pair_le_two {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    Module.finrank ℝ ↥(Submodule.span ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin p)))) ≤ 2 := by
  classical
  have hset : ({x, y} : Set (EuclideanSpace ℝ (Fin p))) = (({x, y} : Finset _) : Set _) := by
    simp
  rw [hset]
  exact (finrank_span_finset_le_card ({x, y} : Finset _)).trans Finset.card_le_two

private lemma probReal_forall_fin_gt {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {E : Fin m → Set Ω} {δ : ℝ}
    (hE : ∀ i : Fin m, 1 - δ / (m : ℝ) < μ.real (E i)) :
    1 - δ < μ.real {ω | ∀ i : Fin m, ω ∈ E i} := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let A : Set Ω := {ω | ∀ i, ω ∈ E i}
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ht : ∀ i : Fin m, μ.real (E i)ᶜ < δ / m := fun i ↦ by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith [hE i]
  have hsum : μ.real Aᶜ < δ :=
    calc μ.real Aᶜ ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), μ.real (E i)ᶜ := by
          have hcompl : Aᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin m)), (E i)ᶜ := by
            ext ω
            simp [A]
          rw [hcompl]
          exact measureReal_biUnion_finset_le Finset.univ fun i ↦ (E i)ᶜ
      _ < ∑ _i ∈ (Finset.univ : Finset (Fin m)), (δ / (m : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ht i
      _ = δ := by
          simp [Finset.card_univ, nsmul_eq_mul]
          field_simp [hm0.ne']
  linarith [probReal_compl_eq_one_sub (μ := μ) (s := A) MeasurableSet.of_discrete]

private lemma probReal_inter_gt {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω} {δ₁ δ₂ : ℝ}
    (hA : 1 - δ₁ < μ.real A) (hB : 1 - δ₂ < μ.real B) :
    1 - (δ₁ + δ₂) < μ.real (A ∩ B) := by
  have hAc : μ.real Aᶜ < δ₁ := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith
  have hBc : μ.real Bᶜ < δ₂ := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith
  have hcup : μ.real (A ∩ B)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le Aᶜ Bᶜ
  linarith [probReal_compl_eq_one_sub (μ := μ) (s := A ∩ B) MeasurableSet.of_discrete]

private lemma half_le_log_nat {p : ℕ} (hp : 2 ≤ p) : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
  have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hp1 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) h2
  exact hlog2.trans (Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hp))

private lemma poly_delta_term_bound {p k t : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (ht : 1 ≤ t) {δ γ : ℝ}
    (hδ0 : 0 < δ) (hγ : 0 < γ) (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ) :
    2 * (k : ℝ) + Real.log (4 * p * t / δ) ≤ (γ + 9) * t * k * Real.log p := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hlogp := half_le_log_nat hp
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have htk : (1 : ℝ) ≤ t * k := by nlinarith
  have h4 : (4 : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hd : δ⁻¹ ≤ (p : ℝ) ^ γ :=
    (inv_anti₀ (Real.rpow_pos_of_pos hp_pos _) hδ_poly).trans_eq (by
      rw [Real.rpow_neg hp_pos.le, inv_inv])
  have hquot : 4 * (p : ℝ) / δ ≤ (p : ℝ) ^ (γ + 3) := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h4 hp_pos.le) hd
      (inv_nonneg.mpr hδ0.le) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add_one hp_pos.ne' 2, ← Real.rpow_add hp_pos]
    congr 1
    ring
  have hlog_p := (Real.log_le_log (by positivity) hquot).trans_eq (Real.log_rpow hp_pos _)
  have hlog_t : Real.log (t : ℝ) ≤ t :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlog_pt : Real.log (4 * (p : ℝ) * t / δ) ≤ (γ + 3) * Real.log p + t := by
    have hsplit : 4 * (p : ℝ) * t / δ = (4 * p / δ) * t := by
      ring
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right htk (by positivity : 0 ≤ (γ + 3) * Real.log (p : ℝ))]

private lemma finrank_range_sup_span_singleton_le {p k : ℕ} (hk : 1 ≤ k)
    (V : Matrix (Fin p) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    Module.finrank ℝ ↥(LinearMap.range V.toEuclideanLin ⊔
      Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin p)))) ≤ 2 * k := by
  have h1 := V.toEuclideanLin.finrank_range_le.trans_eq (by simp [finrank_euclideanSpace] : _ = k)
  by_cases hv : v ∈ LinearMap.range V.toEuclideanLin
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v _).mpr hv)]
    omega
  · rw [Submodule.finrank_sup_span_singleton hv]
    omega

section L2OperatorSection

open scoped Matrix.Norms.L2Operator

/-- Every column of $U$ has Euclidean norm bounded by $\|U\|_{2 \to 2}$. -/
theorem norm_colVec_le {p m : ℕ} (U : Matrix (Fin p) (Fin m) ℝ) (i : Fin m) :
    ‖colVec U i‖ ≤ ‖U‖ := by
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  have hle := U.l2_opNorm_mulVec e
  have h1 : ‖e‖ = 1 := by
    simp [e, EuclideanSpace.single]
  rwa [h1, mul_one] at hle

/-- Coordinatewise 2D polarization error bound on $\mathrm{span}\{U^i, v\}$. -/
theorem abs_sketched_quadForm_apply_sub_le {s p k : ℕ} {S : Matrix (Fin s) (Fin p) ℝ}
    {U : Matrix (Fin p) (Fin k) ℝ} {v : EuclideanSpace ℝ (Fin p)} {i : Fin k} {ε' : ℝ}
    (hS : S.IsSubspaceEmbedding (Submodule.span ℝ {colVec U i, v}) ε') :
    |(((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin v)) i - (Uᵀ.toEuclideanLin v) i| ≤
      ε' * ‖U‖ * ‖v‖ := by
  rw [sketched_transpose_toEuclideanLin_apply_eq_inner,
    transpose_toEuclideanLin_apply_eq_inner_colVec, abs_sub_comm]
  exact (hS.abs_inner_sub_le (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_colVec_le U i) hS.nonneg) (norm_nonneg v))

/-- Summing coordinatewise $(\varepsilon / \sqrt{k})$-subspace embedding bounds over $i$. -/
theorem abs_norm_sketched_quadForm_sub_le_of_colwise {s p k : ℕ} (hk : 1 ≤ k)
    {S : Matrix (Fin s) (Fin p) ℝ} {U : Matrix (Fin p) (Fin k) ℝ} {v : EuclideanSpace ℝ (Fin p)}
    {ε : ℝ} (hε : 0 ≤ ε) (hcol : ∀ i : Fin k,
      S.IsSubspaceEmbedding (Submodule.span ℝ {colVec U i, v}) (ε / Real.sqrt k)) :
    ‖((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin v) - Uᵀ.toEuclideanLin v‖ ≤ ε * ‖U‖ * ‖v‖ ∧
      |‖((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin v)‖ - ‖Uᵀ.toEuclideanLin v‖| ≤
        ε * ‖U‖ * ‖v‖ := by
  set a := ((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin v)
  set b := Uᵀ.toEuclideanLin v
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hvec : ‖a - b‖ ≤ ε * ‖U‖ * ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin k, ‖(a - b) i‖ ^ 2
        ≤ ∑ _i : Fin k, (ε / Real.sqrt k * ‖U‖ * ‖v‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sketched_quadForm_apply_sub_le (hcol i)) 2
      _ = (k : ℝ) * (ε ^ 2 / (Real.sqrt k) ^ 2 * ‖U‖ ^ 2 * ‖v‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = (ε * ‖U‖ * ‖v‖) ^ 2 := by
          rw [Real.sq_sqrt hk0.le]
          field_simp [hk0.ne']
  exact ⟨hvec, (abs_norm_sub_norm_le a b).trans hvec⟩

/-- Deterministic $(k + 1)$-subspace bound on $\mathrm{range}(U) \sqcup \mathrm{span}\{v\}$. -/
theorem norm_sketched_quadForm_sub_le_of_sup {s p k : ℕ} {S : Matrix (Fin s) (Fin p) ℝ}
    {U : Matrix (Fin p) (Fin k) ℝ} {v : EuclideanSpace ℝ (Fin p)} {ε₀ : ℝ}
    (hS : S.IsSubspaceEmbedding
      (LinearMap.range U.toEuclideanLin ⊔ Submodule.span ℝ ({v} : Set _)) ε₀) :
    ‖((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin v) - Uᵀ.toEuclideanLin v‖ ≤ ε₀ * ‖U‖ * ‖v‖ := by
  let Bv : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
  have hBv (c : EuclideanSpace ℝ (Fin 1)) : Bv.toEuclideanLin c = (c 0) • v := by
    ext j
    simp [Bv, toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hBv_r : LinearMap.range Bv.toEuclideanLin ≤
      LinearMap.range U.toEuclideanLin ⊔ Submodule.span ℝ ({v} : Set _) := by
    rintro _ ⟨c, rfl⟩
    rw [hBv]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hBv_n : ‖Bv‖ ≤ ‖v‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun c ↦ ?_
    have hc : |c 0| = ‖c‖ := by
      rw [← Real.sqrt_sq_eq_abs, PiLp.norm_eq_of_L2]
      simp
    change ‖Bv.toEuclideanLin c‖ ≤ ‖v‖ * ‖c‖
    rw [hBv, norm_smul, Real.norm_eq_abs, hc, mul_comm]
  have hop := hS.l2_opNorm_conjTranspose_mul_sub_one_mul_le le_sup_left hBv_r
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hBv_e0 : (Matrix.toLpLin 2 2 Bv) e0 = v := by
    simpa [toEuclideanLin, e0, EuclideanSpace.single] using hBv e0
  have hid : (Uᴴ * (Sᴴ * S - 1) * Bv).toEuclideanLin e0 =
      ((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin v) - Uᵀ.toEuclideanLin v := by
    have hmat : Uᴴ * (Sᴴ * S - 1) * Bv = ((S * U)ᵀ * S - Uᵀ) * Bv := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_assoc]
    rw [hmat]
    simp [toEuclideanLin, Matrix.toLpLin_mul_same, map_sub, hBv_e0]
  have he0 : ‖e0‖ = 1 := by
    simp [e0, EuclideanSpace.single]
  have h1 : ε₀ * ‖U‖ * ‖Bv‖ ≤ ε₀ * ‖U‖ * ‖v‖ := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBv_n
      (mul_nonneg hS.nonneg (norm_nonneg U))
  have hop_e0 : ‖(Uᴴ * (Sᴴ * S - 1) * Bv).toEuclideanLin e0‖ ≤ ε₀ * ‖U‖ * ‖Bv‖ := by
    refine ((Uᴴ * (Sᴴ * S - 1) * Bv).l2_opNorm_mulVec e0).trans ?_
    rw [he0, mul_one]
    exact hop
  rw [← hid]
  exact hop_e0.trans h1

/-- Homogeneous SRFT matrix-vector norm preservation via coordinatewise 2D polarization. -/
theorem probReal_realSRFT_sketch_quadForm_hom {p k s : ℕ} [NeZero p] (hk : 1 ≤ k)
    (U : Matrix (Fin p) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin p)) {ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs : 96 * (k : ℝ) * ε⁻¹ ^ 2 * (2 + Real.log (4 * p * k / δ)) * Real.log (16 * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | |‖((realSRFT p s ω * U)ᵀ).toEuclideanLin
      ((realSRFT p s ω).toEuclideanLin v)‖ - ‖Uᵀ.toEuclideanLin v‖| ≤ ε * ‖U‖ * ‖v‖} := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hsq : 1 ≤ Real.sqrt k := by
    rw [Real.le_sqrt zero_le_one hk0.le]
    linarith
  have hs_col : 96 * (ε / Real.sqrt k)⁻¹ ^ 2 * (((2 : ℕ) : ℝ) + Real.log (4 * p / (δ / k))) *
      Real.log (8 * ((2 : ℕ) : ℝ) / (δ / k)) ≤ s := by
    have h1 : (ε / Real.sqrt k)⁻¹ ^ 2 = k * ε⁻¹ ^ 2 := by
      rw [inv_div, div_pow, Real.sq_sqrt hk0.le]
      ring
    have h2 : 4 * (p : ℝ) / (δ / k) = 4 * p * k / δ := by
      field_simp [hk0.ne', hδ0.ne']
    have h3 : 8 * ((2 : ℕ) : ℝ) / (δ / k) = 16 * k / δ := by
      push_cast
      field_simp [hk0.ne', hδ0.ne']
      ring
    rw [h1, h2, h3, Nat.cast_ofNat]
    linarith
  exact (probReal_forall_fin_gt hk fun i : Fin k ↦
    Matrix.probReal_realSRFT_isSubspaceEmbedding (k := 2) (by omega)
      (finrank_span_pair_le_two (colVec U i) v) (div_pos hε0 (by positivity))
      ((div_le_self hε0.le hsq).trans_lt (by linarith)) (div_pos hδ0 hk0)
      ((div_le_self hδ0.le hk1).trans_lt (by linarith)) hs_col).trans_le
    (measureReal_mono fun _ hω ↦ (abs_norm_sketched_quadForm_sub_le_of_colwise hk hε0.le hω).2)

/-- Unit-bounded SRFT matrix-vector norm preservation ($\|v\|_2 \le 1$, $\|U\| \le 1$). -/
theorem probReal_realSRFT_sketch_quadForm_unit {p k s : ℕ} [NeZero p] (hk : 1 ≤ k)
    {U : Matrix (Fin p) (Fin k) ℝ} {v : EuclideanSpace ℝ (Fin p)} (hv : ‖v‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs : 96 * (k : ℝ) * ε⁻¹ ^ 2 * (2 + Real.log (4 * p * k / δ)) * Real.log (16 * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | |‖((realSRFT p s ω * U)ᵀ).toEuclideanLin
      ((realSRFT p s ω).toEuclideanLin v)‖ - ‖Uᵀ.toEuclideanLin v‖| ≤ ε} := by
  have hprod : ε * ‖U‖ * ‖v‖ ≤ ε := by
    nlinarith [mul_le_mul hU hv (norm_nonneg v) zero_le_one]
  exact (probReal_realSRFT_sketch_quadForm_hom hk U v hε0 hε1 hδ0 hδ1 hs).trans_le
    (measureReal_mono fun _ hω ↦ le_trans hω hprod)

/-- Bounded-norm ($\|v\|_2, \|U\| \le B$) SRFT matrix-vector norm preservation. -/
theorem probReal_realSRFT_sketch_quadForm_of_norm_le {p k s : ℕ} [NeZero p] (hk : 1 ≤ k)
    {U : Matrix (Fin p) (Fin k) ℝ} {v : EuclideanSpace ℝ (Fin p)} {B ε δ : ℝ} (hB : 0 < B)
    (hv : ‖v‖ ≤ B) (hU : ‖U‖ ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs : 96 * (1 + B ^ 2) ^ 2 * (k : ℝ) * ε⁻¹ ^ 2 * (2 + Real.log (4 * p * k / δ)) *
      Real.log (16 * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | |‖((realSRFT p s ω * U)ᵀ).toEuclideanLin
      ((realSRFT p s ω).toEuclideanLin v)‖ - ‖Uᵀ.toEuclideanLin v‖| ≤ ε} := by
  let M := 1 + B ^ 2
  have hM0 : 0 < M := by positivity
  have hM1 : 1 ≤ M := by nlinarith
  have hs' : 96 * (k : ℝ) * (ε / M)⁻¹ ^ 2 * (2 + Real.log (4 * p * k / δ)) *
      Real.log (16 * k / δ) ≤ s := by
    have hpow : (ε / M)⁻¹ ^ 2 = M ^ 2 * ε⁻¹ ^ 2 := by
      rw [inv_div]
      ring
    rw [hpow]
    dsimp [M] at *
    linarith
  have hUV_sq : ‖U‖ * ‖v‖ ≤ B ^ 2 := by
    rw [sq]
    exact mul_le_mul hU hv (norm_nonneg v) hB.le
  have hUV : ‖U‖ * ‖v‖ ≤ M := hUV_sq.trans (by
    dsimp [M]
    linarith)
  have hprod : (ε / M) * ‖U‖ * ‖v‖ ≤ ε := by
    simpa only [mul_assoc, div_mul_cancel₀ ε hM0.ne'] using
      mul_le_mul_of_nonneg_left hUV (div_nonneg hε0.le hM0.le)
  exact (probReal_realSRFT_sketch_quadForm_hom hk U v (div_pos hε0 hM0)
    ((div_le_self hε0.le hM1).trans_lt hε1) hδ0 hδ1 hs').trans_le
    (measureReal_mono fun _ hω ↦ le_trans hω hprod)

/-- Polynomial-failure-probability ($\delta \ge p^{-\gamma}$) SRFT matrix-vector guarantee. -/
theorem probReal_realSRFT_sketch_quadForm_of_poly_delta {p k s : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (U : Matrix (Fin p) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin p)) {ε δ γ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : 0 < γ) (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ)
    (hs : 480 * (γ + 3) * (k : ℝ) * ε⁻¹ ^ 2 * Real.log p * Real.log (16 * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | |‖((realSRFT p s ω * U)ᵀ).toEuclideanLin
      ((realSRFT p s ω).toEuclideanLin v)‖ - ‖Uᵀ.toEuclideanLin v‖| ≤ ε * ‖U‖ * ‖v‖} := by
  have : NeZero p := ⟨by omega⟩
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hlogp := half_le_log_nat hp
  have h16 : 1 ≤ 16 * (k : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hlog2 := Real.log_nonneg h16
  have hterm : ((2 * k : ℕ) : ℝ) + Real.log p ≤ 5 * k * Real.log p := by
    push_cast
    nlinarith
  have hs' : 96 * (γ + 3) * ε⁻¹ ^ 2 * (((2 * k : ℕ) : ℝ) + Real.log p) *
      Real.log (8 * ((2 * k : ℕ) : ℝ) / δ) ≤ s := by
    have h8 : 8 * ((2 * k : ℕ) : ℝ) / δ = 16 * k / δ := by
      push_cast
      ring
    rw [h8]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm (by positivity)) hlog2)
      |>.trans_eq (by ring)).trans hs
  exact (Matrix.probReal_realSRFT_isSubspaceEmbedding_of_poly_delta (k := 2 * k) hp (by omega)
    (finrank_range_sup_span_singleton_le hk U v) hε0 (by linarith) hδ0 (by linarith) hγ hδ_poly
    hs').trans_le (measureReal_mono fun _ hω ↦
      (abs_norm_sub_norm_le _ _).trans (norm_sketched_quadForm_sub_le_of_sup hω))

/-! ### 2. Orthonormalizing the Sketch -/

/-- Unsketched orthonormalization proxy $\bar U = V R_S^{-1} \in \mathbb{R}^{p \times k}$. -/
def orthSketchProxy {p k : ℕ} (V : Matrix (Fin p) (Fin k) ℝ)
    (R_S : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin p) (Fin k) ℝ :=
  V * R_S⁻¹

theorem orthSketchProxy_def {p k : ℕ} (V : Matrix (Fin p) (Fin k) ℝ)
    (R_S : Matrix (Fin k) (Fin k) ℝ) : orthSketchProxy V R_S = V * R_S⁻¹ := by
  rfl

private lemma l2_opNorm_le_one_of_orthonormal {m k : ℕ} {U : Matrix (Fin m) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma norm_transpose_le_of_orthonormal {m k : ℕ} {U : Matrix (Fin m) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (v : EuclideanSpace ℝ (Fin m)) : ‖Uᵀ.toEuclideanLin v‖ ≤ ‖v‖ := by
  have hUT : ‖Uᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact l2_opNorm_le_one_of_orthonormal hU
  exact (Uᵀ.l2_opNorm_mulVec v).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hUT (norm_nonneg v))

private lemma abs_sub_le_three_mul {nx ny nz nv ε₀ : ℝ} (hnz0 : 0 ≤ nz) (hnv0 : 0 ≤ nv)
    (hε0 : 0 ≤ ε₀) (hε_half : ε₀ ≤ 1 / 2) (hnx : nx ≤ nv) (hny_hi : ny ≤ nx + ε₀ * nv)
    (hnx_hi : nx ≤ ny + ε₀ * nv) (hnz_hi : nz ≤ (Real.sqrt (1 - ε₀))⁻¹ * ny)
    (hny_lo : ny ≤ Real.sqrt (1 + ε₀) * nz) : |nz - nx| ≤ 3 * ε₀ * nv := by
  have h1_pos : 0 < 1 - ε₀ := by linarith
  set c := (Real.sqrt (1 - ε₀))⁻¹
  have hs_pos := Real.sqrt_pos.mpr h1_pos
  have hinv1 : 1 ≤ c := (one_le_inv₀ hs_pos).mpr (by
    rw [Real.sqrt_le_one]
    linarith)
  have hsq : (1 + ε₀) ^ 2 ≤ ((1 + 3 * ε₀) * Real.sqrt (1 - ε₀)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1_pos.le]
    have hε2 : ε₀ ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hε2 hε0]
  have hdiv : (1 + ε₀) * c ≤ 1 + 3 * ε₀ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hs_pos]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hhi : nz - nx ≤ 3 * ε₀ * nv :=
    calc nz - nx ≤ c * (nx + ε₀ * nv) - nx :=
          sub_le_sub_right (hnz_hi.trans (mul_le_mul_of_nonneg_left hny_hi (by positivity))) _
      _ = (c - 1) * nx + c * ε₀ * nv := by ring
      _ ≤ (c - 1) * nv + c * ε₀ * nv :=
          add_le_add (mul_le_mul_of_nonneg_left hnx (sub_nonneg.mpr hinv1)) le_rfl
      _ = ((1 + ε₀) * c - 1) * nv := by ring
      _ ≤ 3 * ε₀ * nv := mul_le_mul_of_nonneg_right (by linarith) hnv0
  have hlo : -(3 * ε₀ * nv) ≤ nz - nx := by
    by_cases hzv : nv ≤ nz
    · linarith [mul_nonneg hε0 hnv0]
    · have hs1p : Real.sqrt (1 + ε₀) ≤ 1 + ε₀ := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have hny_z : ny ≤ nz + ε₀ * nv := by
        refine (hny_lo.trans (mul_le_mul_of_nonneg_right hs1p hnz0)).trans ?_
        rw [one_add_mul]
        linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hzv) hε0]
      linarith [mul_nonneg hε0 hnv0]
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Proxy range invariance, sketched Gram identity, and $k \times k$ Gram closeness
(`sections/appendix/dimensionality_reduction.tex:61-66`): under full-column-rank $V = U R$,
column-orthonormal $S V = U_S R_S$, and an $\varepsilon_0$-subspace embedding $S$ on
$\mathrm{range}(V)$, the proxy $\bar U = V R_S^{-1}$ satisfies $S \bar U = U_S$,
$\mathrm{range}(\bar U) = \mathrm{range}(U)$, $\bar U^\top S^\top S \bar U = I_k$, and
$\|\bar U^\top \bar U - I_k\|_2 \le \varepsilon_0 / (1 - \varepsilon_0)$. -/
theorem orthSketchProxy_gram_and_range {s p k : ℕ} {S : Matrix (Fin s) (Fin p) ℝ}
    {V U : Matrix (Fin p) (Fin k) ℝ} {R R_S : Matrix (Fin k) (Fin k) ℝ}
    {U_S : Matrix (Fin s) (Fin k) ℝ} {ε₀ : ℝ}
    (hV : Function.Injective V.mulVec) (hFV : IsOrthonormalFactorization V U R)
    (hFSV : IsOrthonormalFactorization (S * V) U_S R_S)
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε₀) :
    S * orthSketchProxy V R_S = U_S ∧
      LinearMap.range (orthSketchProxy V R_S).toEuclideanLin =
        LinearMap.range U.toEuclideanLin ∧
      (orthSketchProxy V R_S)ᵀ * (Sᵀ * S) * orthSketchProxy V R_S = 1 ∧
      ‖(orthSketchProxy V R_S)ᵀ * orthSketchProxy V R_S - 1‖ ≤ ε₀ / (1 - ε₀) := by
  obtain ⟨hVUR, hUTU⟩ := isOrthonormalFactorization_iff_transpose.mp hFV
  obtain ⟨hSV_eq, hUS_orth⟩ := isOrthonormalFactorization_iff_transpose.mp hFSV
  have hUH : Uᴴ * U = 1 := by
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hSU_emb : S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε₀ := by
    rwa [← hFV.range_eq hV]
  have hSV_inj : Function.Injective (S * V).mulVec := fun x y hxy ↦ by
    have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp (hFV.isUnit_right hV)
    have hmul : (S * U) *ᵥ (R *ᵥ x) = (S * U) *ᵥ (R *ᵥ y) := by
      simpa only [hVUR, ← Matrix.mul_assoc, Matrix.mulVec_mulVec] using hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hRdet] using
      congrArg R⁻¹.mulVec ((hSU_emb.mulVec_injective_mul hUH) hmul)
  have hRSdet := (Matrix.isUnit_iff_isUnit_det R_S).mp (hFSV.isUnit_right hSV_inj)
  let P := orthSketchProxy V R_S
  have hS_proxy : S * P = U_S := by
    dsimp only [P]
    rw [orthSketchProxy_def, ← Matrix.mul_assoc, hSV_eq, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R_S hRSdet, Matrix.mul_one]
  have hrange : LinearMap.range P.toEuclideanLin = LinearMap.range U.toEuclideanLin := by
    rw [← hFV.range_eq hV]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨R_S⁻¹.toEuclideanLin y, ?_⟩
      simp [P, orthSketchProxy_def, toEuclideanLin, Matrix.toLpLin_mul_same]
    · rintro _ ⟨y, rfl⟩
      have hPR : P * R_S = V := by
        dsimp only [P]
        rw [orthSketchProxy_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul R_S hRSdet,
          Matrix.mul_one]
      refine ⟨R_S.toEuclideanLin y, ?_⟩
      rw [← hPR]
      simp [toEuclideanLin, Matrix.toLpLin_mul_same]
  have hgram : Pᵀ * (Sᵀ * S) * P = 1 := by
    calc Pᵀ * (Sᵀ * S) * P = (S * P)ᵀ * (S * P) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [hS_proxy, hUS_orth]
  have h1_pos := hS.one_sub_pos
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp (hFV.isUnit_right hV)
  let A := R * R_S⁻¹
  let B := R_S * R⁻¹
  have hAB : A * B = 1 := by
    dsimp [A, B]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R_S⁻¹, Matrix.nonsing_inv_mul R_S hRSdet,
      Matrix.one_mul, Matrix.mul_nonsing_inv R hRdet]
  have hSU_eq : S * U = U_S * B := by
    rw [← Matrix.mul_one U, ← Matrix.mul_nonsing_inv R hRdet, ← Matrix.mul_assoc U, ← hVUR,
      ← Matrix.mul_assoc S, hSV_eq, Matrix.mul_assoc]
  let G := (S * U)ᴴ * (S * U)
  have hG_det := (Matrix.isUnit_iff_isUnit_det G).mp (hSU_emb.isUnit_sketchedGram hUH)
  have hG_eq : G = Bᵀ * B := by
    simp only [G, Matrix.conjTranspose_eq_transpose_of_trivial, hSU_eq, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc U_Sᵀ, hUS_orth, Matrix.one_mul]
  have hAAT : A * Aᵀ = G⁻¹ := by
    have hGA : G * (A * Aᵀ) = 1 := by
      rw [hG_eq, Matrix.mul_assoc, ← Matrix.mul_assoc B, mul_eq_one_comm.mp hAB, Matrix.one_mul,
        ← Matrix.transpose_mul, hAB, Matrix.transpose_one]
    rw [← Matrix.one_mul (A * Aᵀ), ← Matrix.nonsing_inv_mul G hG_det, Matrix.mul_assoc, hGA,
      Matrix.mul_one]
  have hinv := hSU_emb.l2_opNorm_sketchedGram_inv_le hUH
  have hA_op : ‖A‖ ≤ (Real.sqrt (1 - ε₀))⁻¹ := by
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rwa [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hAAT, inv_pow,
      Real.sq_sqrt h1_pos.le]
  have hP_eq : P = U * A := by
    dsimp only [P, A]
    rw [orthSketchProxy_def, hVUR, Matrix.mul_assoc]
  have hP_op : ‖P‖ ≤ (Real.sqrt (1 - ε₀))⁻¹ := by
    rw [hP_eq]
    refine (Matrix.l2_opNorm_mul U A).trans ?_
    have hU1 := l2_opNorm_le_one_of_orthonormal hUTU
    exact (mul_le_mul_of_nonneg_right hU1 (norm_nonneg A)).trans (by simpa using hA_op)
  have hSP_emb : S.IsSubspaceEmbedding (LinearMap.range P.toEuclideanLin) ε₀ := by
    rwa [hrange]
  have hdiff : Pᵀ * P - 1 = -(Pᴴ * (Sᴴ * S - 1) * P) := by
    calc Pᵀ * P - 1
        = Pᵀ * P - Pᵀ * (Sᵀ * S) * P := by rw [hgram]
      _ = -(Pᵀ * (Sᵀ * S - 1) * P) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          abel
      _ = -(Pᴴ * (Sᴴ * S - 1) * P) := by
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hnorm_P : ‖Pᵀ * P - 1‖ ≤ ε₀ / (1 - ε₀) := by
    rw [hdiff, norm_neg]
    refine (hSP_emb.l2_opNorm_conjTranspose_mul_sub_one_mul_le le_rfl le_rfl).trans ?_
    have hP2 : ‖P‖ * ‖P‖ ≤ (1 - ε₀)⁻¹ := by
      refine (mul_le_mul hP_op hP_op (norm_nonneg P) (by positivity)).trans_eq ?_
      rw [← sq, inv_pow, Real.sq_sqrt h1_pos.le]
    rw [mul_assoc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hP2 hS.nonneg
  exact ⟨hS_proxy, hrange, hgram, hnorm_P⟩

/-- Deterministic sketch orthonormalization on $\mathrm{range}(V) \sqcup \mathrm{span}\{v\}$. -/
theorem orthSketch_deterministic {s p k : ℕ} {S : Matrix (Fin s) (Fin p) ℝ}
    {V : Matrix (Fin p) (Fin k) ℝ} {v : EuclideanSpace ℝ (Fin p)} {ε₀ : ℝ}
    (hV : Function.Injective V.mulVec) (hS : S.IsSubspaceEmbedding
      (LinearMap.range V.toEuclideanLin ⊔ Submodule.span ℝ ({v} : Set _)) ε₀) (hε₀ : ε₀ ≤ 1 / 2) :
    Function.Injective (S * V).mulVec ∧ (∃ U_S R_S, IsOrthonormalFactorization (S * V) U_S R_S) ∧
      ∀ U R U_S R_S, IsOrthonormalFactorization V U R →
        IsOrthonormalFactorization (S * V) U_S R_S → S * orthSketchProxy V R_S = U_S ∧
        ‖U * Uᵀ - orthSketchProxy V R_S * (orthSketchProxy V R_S)ᵀ‖ ≤ ε₀ / (1 - ε₀) ∧
        |‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)‖ - ‖Uᵀ.toEuclideanLin v‖| ≤ 3 * ε₀ * ‖v‖ := by
  have hSV_inj : Function.Injective (S * V).mulVec := fun x y hxy ↦ by
    let z : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x - WithLp.toLp 2 y
    have hSz : S.toEuclideanLin (V.toEuclideanLin z) = 0 := by
      have hcomp : S.toEuclideanLin (V.toEuclideanLin z) = (S * V).toEuclideanLin z := by
        simp [toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hcomp]
      simp [z, map_sub, toEuclideanLin, Matrix.toLpLin_toLp, hxy]
    have hVz := hS.eq_zero_of_apply_eq_zero (Submodule.mem_sup_left ⟨z, rfl⟩) hSz
    exact hV (sub_eq_zero.mp (by
      simpa [z, map_sub, toEuclideanLin, Matrix.toLpLin_toLp] using congrArg WithLp.ofLp hVz))
  refine ⟨hSV_inj, exists_orthonormalFactorization_of_mulVec_injective hSV_inj,
    fun U R U_S R_S hFV hFSV ↦ ?_⟩
  obtain ⟨hVUR, hUTU⟩ := isOrthonormalFactorization_iff_transpose.mp hFV
  obtain ⟨hSV_eq, hUS_orth⟩ := isOrthonormalFactorization_iff_transpose.mp hFSV
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp (hFV.isUnit_right hV)
  have hRSdet := (Matrix.isUnit_iff_isUnit_det R_S).mp (hFSV.isUnit_right hSV_inj)
  have hS_proxy : S * orthSketchProxy V R_S = U_S := by
    rw [orthSketchProxy_def, ← Matrix.mul_assoc, hSV_eq, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R_S hRSdet, Matrix.mul_one]
  let A := R * R_S⁻¹
  let B := R_S * R⁻¹
  have hpU : orthSketchProxy V R_S = U * A := by
    rw [orthSketchProxy, hVUR, Matrix.mul_assoc]
  have hAB : A * B = 1 := by
    dsimp [A, B]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R_S⁻¹,
      Matrix.nonsing_inv_mul R_S hRSdet, Matrix.one_mul, Matrix.mul_nonsing_inv R hRdet]
  have hSU_eq : S * U = U_S * B := by
    rw [← Matrix.mul_one U, ← Matrix.mul_nonsing_inv R hRdet, ← Matrix.mul_assoc U, ← hVUR,
      ← Matrix.mul_assoc S, hSV_eq, Matrix.mul_assoc]
  have hS_U := hS
  rw [hFV.range_eq hV] at hS_U
  have hSU_emb := hS_U.mono le_sup_left
  have h0 := hS.nonneg
  have h1_pos := hS.one_sub_pos
  have hUH : Uᴴ * U = 1 := by
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_op := l2_opNorm_le_one_of_orthonormal hUTU
  let G := (S * U)ᴴ * (S * U)
  have hG_det := (Matrix.isUnit_iff_isUnit_det G).mp (hSU_emb.isUnit_sketchedGram hUH)
  have hG_eq : G = Bᵀ * B := by
    simp only [G, Matrix.conjTranspose_eq_transpose_of_trivial, hSU_eq, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc U_Sᵀ, hUS_orth, Matrix.one_mul]
  have hAAT : A * Aᵀ = G⁻¹ := by
    have hGA : G * (A * Aᵀ) = 1 := by
      rw [hG_eq, Matrix.mul_assoc, ← Matrix.mul_assoc B, mul_eq_one_comm.mp hAB, Matrix.one_mul,
        ← Matrix.transpose_mul, hAB, Matrix.transpose_one]
    rw [← Matrix.one_mul (A * Aᵀ), ← Matrix.nonsing_inv_mul G hG_det, Matrix.mul_assoc, hGA,
      Matrix.mul_one]
  have herr : ‖G - 1‖ ≤ ε₀ := by
    have hUU : ‖U‖ * ‖U‖ ≤ 1 := by
      nlinarith [norm_nonneg U]
    have hG1 : G - 1 = Uᴴ * (Sᴴ * S - 1) * U := by
      dsimp [G]
      rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_one, hUH, Matrix.mul_assoc]
    rw [hG1]
    exact (hSU_emb.l2_opNorm_conjTranspose_mul_sub_one_mul_le le_rfl le_rfl).trans (by nlinarith)
  have hinv := hSU_emb.l2_opNorm_sketchedGram_inv_le hUH
  have hD_norm : ‖(1 : Matrix (Fin k) (Fin k) ℝ) - A * Aᵀ‖ ≤ ε₀ / (1 - ε₀) := by
    have h1A : 1 - A * Aᵀ = (G - 1) * G⁻¹ := by
      rw [hAAT, Matrix.sub_mul, Matrix.mul_nonsing_inv G hG_det, Matrix.one_mul]
    rw [h1A, div_eq_mul_inv]
    exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
  have horth : ‖U * Uᵀ - orthSketchProxy V R_S * (orthSketchProxy V R_S)ᵀ‖ ≤ ε₀ / (1 - ε₀) := by
    have hUT_op : ‖Uᵀ‖ ≤ 1 := by
      rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    have hproj_sub : U * Uᵀ - orthSketchProxy V R_S * (orthSketchProxy V R_S)ᵀ =
        U * (1 - A * Aᵀ) * Uᵀ := by
      rw [hpU]
      simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hproj_sub]
    have h1 : ‖U * (1 - A * Aᵀ)‖ ≤ 1 * (ε₀ / (1 - ε₀)) :=
      (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
    exact (Matrix.l2_opNorm_mul _ _).trans ((by gcongr : _ ≤ (1 * (ε₀ / (1 - ε₀))) * 1).trans_eq
      (by ring))
  have hAT_op : ‖Aᵀ‖ ≤ (Real.sqrt (1 - ε₀))⁻¹ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rwa [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hAAT, inv_pow,
        Real.sq_sqrt h1_pos.le]
  have hBT_op : ‖Bᵀ‖ ≤ Real.sqrt (1 + ε₀) := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose, sq,
      ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← hG_eq, Real.sq_sqrt (by linarith)]
    have hGt : ‖G‖ ≤ ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ + ‖G - 1‖ := by
      simpa only [add_sub_cancel] using norm_add_le (1 : Matrix (Fin k) (Fin k) ℝ) (G - 1)
    linarith [Matrix.l2_opNorm_one_le (n := Fin k) (𝕜 := ℝ)]
  set x := Uᵀ.toEuclideanLin v
  set y := ((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin v)
  set z := U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)
  have hyx : ‖y - x‖ ≤ ε₀ * ‖v‖ := (norm_sketched_quadForm_sub_le_of_sup hS_U).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hU_op h0) (norm_nonneg v))
  have hz_eq : z = Aᵀ.toEuclideanLin y := by
    have hUST : U_Sᵀ = Aᵀ * (S * U)ᵀ := by
      rw [← hS_proxy, hpU, ← Matrix.mul_assoc, Matrix.transpose_mul]
    simp [z, y, hUST, toEuclideanLin, Matrix.toLpLin_mul_same]
  have hy_eq : y = Bᵀ.toEuclideanLin z := by
    have hBTAT : Bᵀ * Aᵀ = 1 := by
      rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
    rw [hz_eq]
    simpa [toEuclideanLin, Matrix.toLpLin_mul_same] using
      (congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.toEuclideanLin y) hBTAT).symm
  have hy_hi : ‖y‖ ≤ ‖x‖ + ε₀ * ‖v‖ := by
    simpa only [add_sub_cancel] using (norm_add_le x (y - x)).trans (add_le_add le_rfl hyx)
  have hx_hi : ‖x‖ ≤ ‖y‖ + ε₀ * ‖v‖ := by
    simpa only [add_sub_cancel] using
      (norm_add_le y (x - y)).trans (add_le_add le_rfl ((norm_sub_rev x y).trans_le hyx))
  have hz_hi : ‖z‖ ≤ (Real.sqrt (1 - ε₀))⁻¹ * ‖y‖ := by
    rw [hz_eq]
    exact (Aᵀ.l2_opNorm_mulVec y).trans (by gcongr)
  have hy_lo : ‖y‖ ≤ Real.sqrt (1 + ε₀) * ‖z‖ := by
    rw [hy_eq]
    exact (Bᵀ.l2_opNorm_mulVec z).trans (by gcongr)
  exact ⟨hS_proxy, horth, abs_sub_le_three_mul (norm_nonneg z) (norm_nonneg v) h0 hε₀
    (norm_transpose_le_of_orthonormal hUTU v) hy_hi hx_hi hz_hi hy_lo⟩

/-- Oblivious SRFT guarantee for orthonormalizing the sketch. -/
theorem probReal_realSRFT_orthonormalize_sketch {p k s : ℕ} [NeZero p] (hk : 1 ≤ k)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : Function.Injective V.mulVec)
    (v : EuclideanSpace ℝ (Fin p)) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (hs : 864 * ε⁻¹ ^ 2 * (2 * k + Real.log (4 * p / δ)) *
      Real.log (16 * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | Function.Injective (realSRFT p s ω * V).mulVec ∧
      ∀ U R U_S R_S, IsOrthonormalFactorization V U R →
        IsOrthonormalFactorization (realSRFT p s ω * V) U_S R_S →
        ‖U * Uᵀ - orthSketchProxy V R_S * (orthSketchProxy V R_S)ᵀ‖ ≤ ε ∧
          |‖U_Sᵀ.toEuclideanLin ((realSRFT p s ω).toEuclideanLin v)‖ -
            ‖Uᵀ.toEuclideanLin v‖| ≤ ε * ‖v‖} := by
  have hs' : 96 * (ε / 3)⁻¹ ^ 2 * (((2 * k : ℕ) : ℝ) + Real.log (4 * p / δ)) *
      Real.log (8 * ((2 * k : ℕ) : ℝ) / δ) ≤ s := by
    have hpow : (ε / 3)⁻¹ ^ 2 = 9 * ε⁻¹ ^ 2 := by
      rw [inv_div]
      ring
    have h8 : 8 * ((2 * k : ℕ) : ℝ) / δ = 16 * k / δ := by
      push_cast
      ring
    rw [hpow, h8]
    push_cast
    linarith
  refine (Matrix.probReal_realSRFT_isSubspaceEmbedding (k := 2 * k) (by omega)
    (finrank_range_sup_span_singleton_le hk V v) (by positivity) (by linarith) hδ0 (by linarith)
    hs').trans_le (measureReal_mono fun ω hω ↦ ?_)
  obtain ⟨hinj, -, hdet⟩ := orthSketch_deterministic hV hω (by linarith)
  refine ⟨hinj, fun U R U_S R_S hFV hFSV ↦ ?_⟩
  obtain ⟨-, horth, hproj⟩ := hdet U R U_S R_S hFV hFSV
  have hdiv : ε / 3 / (1 - ε / 3) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hmul3 : 3 * (ε / 3) = ε := by
    ring
  exact ⟨horth.trans hdiv, by simpa only [hmul3] using hproj⟩

/-- Polynomial-failure-probability ($\delta \ge p^{-\gamma}$) SRFT sketch orthonormalization. -/
theorem probReal_realSRFT_orthonormalize_sketch_of_poly_delta {p k s : ℕ} (hp : 2 ≤ p)
    (hk : 1 ≤ k) {V : Matrix (Fin p) (Fin k) ℝ} (hV : Function.Injective V.mulVec)
    (v : EuclideanSpace ℝ (Fin p)) {ε δ γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (hγ : 0 < γ) (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ)
    (hs : 864 * (γ + 9) * (k : ℝ) * ε⁻¹ ^ 2 * Real.log p * Real.log (16 * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | Function.Injective (realSRFT p s ω * V).mulVec ∧
      ∀ U R U_S R_S, IsOrthonormalFactorization V U R →
        IsOrthonormalFactorization (realSRFT p s ω * V) U_S R_S →
        ‖U * Uᵀ - orthSketchProxy V R_S * (orthSketchProxy V R_S)ᵀ‖ ≤ ε ∧
          |‖U_Sᵀ.toEuclideanLin ((realSRFT p s ω).toEuclideanLin v)‖ -
            ‖Uᵀ.toEuclideanLin v‖| ≤ ε * ‖v‖} := by
  have : NeZero p := ⟨by omega⟩
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hterm : 2 * (k : ℝ) + Real.log (4 * p / δ) ≤ (γ + 9) * k * Real.log p := by
    simpa only [Nat.cast_one, mul_one] using poly_delta_term_bound hp hk le_rfl hδ0 hγ hδ_poly
  have h16 : 1 ≤ 16 * (k : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hlog2 := Real.log_nonneg h16
  exact probReal_realSRFT_orthonormalize_sketch hk hV v hε0 hε1 hδ0 hδ1
    (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm (by positivity)) hlog2)
      |>.trans_eq (by ring)).trans hs)

end L2OperatorSection

/-! ### 3. Extension to Matrix Queries -/

section FrobeniusSection

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm of $M \in \mathbb{R}^{m \times t}$ equals $\sum_{i=1}^t \|M^i\|_2^2$. -/
theorem frobenius_norm_sq_eq_sum_colVec {m t : ℕ} (M : Matrix (Fin m) (Fin t) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin t, ‖colVec M i‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Real.rpow_two, colVec_apply]

/-- Columnwise Frobenius-square aggregation for direct sketching $(S U)^\top (S J)$ of an
orthonormal basis $U$ ($U^\top U = I_k$). -/
theorem frobenius_sq_sketched_sub_le {s p k t : ℕ} {S : Matrix (Fin s) (Fin p) ℝ}
    {U : Matrix (Fin p) (Fin k) ℝ} {J : Matrix (Fin p) (Fin t) ℝ}
    {ε : ℝ} (hε1 : ε ≤ 1) (hU : Uᵀ * U = 1) (hcol : ∀ i : Fin t,
      |‖((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin (colVec J i))‖ -
        ‖Uᵀ.toEuclideanLin (colVec J i)‖| ≤ (ε / 3) * ‖colVec J i‖) :
    |‖(S * U)ᵀ * (S * J)‖ ^ 2 - ‖Uᵀ * J‖ ^ 2| ≤ ε * ‖J‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec ((S * U)ᵀ * (S * J)),
    frobenius_norm_sq_eq_sum_colVec (Uᵀ * J), frobenius_norm_sq_eq_sum_colVec J,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [colVec_mul, colVec_mul, colVec_mul]
  set a := ‖((S * U)ᵀ).toEuclideanLin (S.toEuclideanLin (colVec J i))‖
  set b := ‖Uᵀ.toEuclideanLin (colVec J i)‖
  set c := ‖colVec J i‖
  have hb := norm_transpose_le_of_orthonormal hU (colVec J i)
  have hsum : a + b ≤ 3 * c := by
    have hhi := (abs_le.mp (hcol i)).2
    nlinarith [norm_nonneg (colVec J i)]
  have hfac : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by
    ring
  calc |a ^ 2 - b ^ 2| = (a + b) * |a - b| := by
        rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (3 * c) * ((ε / 3) * c) := mul_le_mul hsum (hcol i) (abs_nonneg _) (by positivity)
    _ = ε * c ^ 2 := by ring

/-- Oblivious SRFT matrix-query guarantee for pre-orthonormalized $U$ ($U^\top U = I_k$):
$|\|(S U)^\top (S J)\|_F^2 - \|U^\top J\|_F^2| \le \varepsilon \|J\|_F^2$ with probability
$> 1 - \delta$. -/
theorem probReal_realSRFT_sketch_matrix {p k t s : ℕ} [NeZero p]
    (hk : 1 ≤ k) (ht : 1 ≤ t) {U : Matrix (Fin p) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (J : Matrix (Fin p) (Fin t) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs : 864 * (k : ℝ) * ε⁻¹ ^ 2 * (2 + Real.log (4 * p * t * k / δ)) *
      Real.log (16 * t * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real
      {ω | |‖(realSRFT p s ω * U)ᵀ * (realSRFT p s ω * J)‖ ^ 2 - ‖Uᵀ * J‖ ^ 2| ≤ ε * ‖J‖ ^ 2} := by
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have hs_col : 96 * (k : ℝ) * (ε / 3)⁻¹ ^ 2 * (2 + Real.log (4 * p * k / (δ / t))) *
      Real.log (16 * k / (δ / t)) ≤ s := by
    have hpow : (ε / 3)⁻¹ ^ 2 = 9 * ε⁻¹ ^ 2 := by
      rw [inv_div]
      ring
    have h1 : 4 * (p : ℝ) * k / (δ / t) = 4 * p * t * k / δ := by
      field_simp [ht_pos.ne', hδ0.ne']
    have h2 : 16 * (k : ℝ) / (δ / t) = 16 * t * k / δ := by
      field_simp [ht_pos.ne', hδ0.ne']
    rw [hpow, h1, h2]
    linarith
  have hU_op : (open scoped Matrix.Norms.L2Operator in ‖U‖) ≤ 1 :=
    l2_opNorm_le_one_of_orthonormal hU
  refine (probReal_forall_fin_gt ht fun i : Fin t ↦
    probReal_realSRFT_sketch_quadForm_hom hk U (colVec J i) (by positivity : 0 < ε / 3)
      (by linarith) (div_pos hδ0 ht_pos) ((div_le_self hδ0.le ht1).trans_lt hδ1) hs_col).trans_le
    (measureReal_mono fun ω hω ↦ ?_)
  refine frobenius_sq_sketched_sub_le (by linarith) hU fun i ↦ (hω i).trans ?_
  have hle : (ε / 3) * (open scoped Matrix.Norms.L2Operator in ‖U‖) ≤ ε / 3 := by
    nlinarith
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg (colVec J i))

/-- Columnwise Frobenius-square aggregation for matrix-query sketch orthonormalization. -/
theorem frobenius_sq_orthSketch_sub_le {s p k t : ℕ} {S : Matrix (Fin s) (Fin p) ℝ}
    {U : Matrix (Fin p) (Fin k) ℝ} {U_S : Matrix (Fin s) (Fin k) ℝ} {J : Matrix (Fin p) (Fin t) ℝ}
    {ε : ℝ} (hε1 : ε ≤ 1) (hU : Uᵀ * U = 1) (hcol : ∀ i : Fin t,
      |‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin (colVec J i))‖ -
        ‖Uᵀ.toEuclideanLin (colVec J i)‖| ≤ (ε / 3) * ‖colVec J i‖) :
    |‖U_Sᵀ * (S * J)‖ ^ 2 - ‖Uᵀ * J‖ ^ 2| ≤ ε * ‖J‖ ^ 2 ∧
      |(‖J‖ ^ 2 - ‖U_Sᵀ * (S * J)‖ ^ 2) - (‖J‖ ^ 2 - ‖Uᵀ * J‖ ^ 2)| ≤ ε * ‖J‖ ^ 2 := by
  have hmain : |‖U_Sᵀ * (S * J)‖ ^ 2 - ‖Uᵀ * J‖ ^ 2| ≤ ε * ‖J‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_colVec (U_Sᵀ * (S * J)),
      frobenius_norm_sq_eq_sum_colVec (Uᵀ * J), frobenius_norm_sq_eq_sum_colVec J,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [colVec_mul, colVec_mul, colVec_mul]
    set a := ‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin (colVec J i))‖
    set b := ‖Uᵀ.toEuclideanLin (colVec J i)‖
    set c := ‖colVec J i‖
    have hb := norm_transpose_le_of_orthonormal hU (colVec J i)
    have hsum : a + b ≤ 3 * c := by
      have hhi := (abs_le.mp (hcol i)).2
      nlinarith [norm_nonneg (colVec J i)]
    have hfac : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by
      ring
    calc |a ^ 2 - b ^ 2| = (a + b) * |a - b| := by
          rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (3 * c) * ((ε / 3) * c) := mul_le_mul hsum (hcol i) (abs_nonneg _) (by positivity)
      _ = ε * c ^ 2 := by ring
  have hneg : (‖J‖ ^ 2 - ‖U_Sᵀ * (S * J)‖ ^ 2) - (‖J‖ ^ 2 - ‖Uᵀ * J‖ ^ 2) =
      -(‖U_Sᵀ * (S * J)‖ ^ 2 - ‖Uᵀ * J‖ ^ 2) := by
    ring
  exact ⟨hmain, by simpa only [hneg, abs_neg] using hmain⟩

/-- Oblivious SRFT matrix-query sketch orthonormalization guarantee. -/
theorem probReal_realSRFT_orthonormalize_sketch_matrix {p k t s : ℕ} [NeZero p]
    (hk : 1 ≤ k) (ht : 1 ≤ t) {V : Matrix (Fin p) (Fin k) ℝ} (hV : Function.Injective V.mulVec)
    (J : Matrix (Fin p) (Fin t) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (hs : 7776 * ε⁻¹ ^ 2 * (2 * k + Real.log (4 * p * t / δ)) *
      Real.log (16 * t * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | Function.Injective (realSRFT p s ω * V).mulVec ∧
      ∀ U R U_S R_S, IsOrthonormalFactorization V U R →
        IsOrthonormalFactorization (realSRFT p s ω * V) U_S R_S →
        |‖U_Sᵀ * (realSRFT p s ω * J)‖ ^ 2 - ‖Uᵀ * J‖ ^ 2| ≤ ε * ‖J‖ ^ 2 ∧
          (1 - ε) * ‖J‖ ^ 2 - ‖Uᵀ * J‖ ^ 2 ≤ ‖J‖ ^ 2 - ‖U_Sᵀ * (realSRFT p s ω * J)‖ ^ 2 ∧
          ‖J‖ ^ 2 - ‖U_Sᵀ * (realSRFT p s ω * J)‖ ^ 2 ≤ (1 + ε) * ‖J‖ ^ 2 - ‖Uᵀ * J‖ ^ 2} := by
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have hs_col : 864 * (ε / 3)⁻¹ ^ 2 * (2 * k + Real.log (4 * p / (δ / t))) *
      Real.log (16 * k / (δ / t)) ≤ s := by
    have hpow : (ε / 3)⁻¹ ^ 2 = 9 * ε⁻¹ ^ 2 := by
      rw [inv_div]
      ring
    have h1 : 4 * (p : ℝ) / (δ / t) = 4 * p * t / δ := by
      field_simp [ht_pos.ne', hδ0.ne']
    have h2 : 16 * (k : ℝ) / (δ / t) = 16 * t * k / δ := by
      field_simp [ht_pos.ne', hδ0.ne']
    rw [hpow, h1, h2]
    linarith
  refine (probReal_forall_fin_gt ht fun i : Fin t ↦
    probReal_realSRFT_orthonormalize_sketch hk hV (colVec J i) (by positivity : 0 < ε / 3)
      (by linarith) (div_pos hδ0 ht_pos) ((div_le_self hδ0.le ht1).trans_lt hδ1) hs_col).trans_le
    (measureReal_mono fun ω hω ↦ ⟨(hω ⟨0, by omega⟩).1, fun U R U_S R_S hFV hFSV ↦ ?_⟩)
  have hUTU := (isOrthonormalFactorization_iff_transpose.mp hFV).2
  have hf := (frobenius_sq_orthSketch_sub_le (by linarith) hUTU
    (fun i ↦ ((hω i).2 U R U_S R_S hFV hFSV).2)).1
  obtain ⟨hlo, hhi⟩ := abs_le.mp hf
  exact ⟨hf, by linarith, by linarith⟩

/-- Polynomial-failure-probability ($\delta \ge p^{-\gamma}$) matrix-query guarantee. -/
theorem probReal_realSRFT_orthonormalize_sketch_matrix_of_poly_delta {p k t s : ℕ}
    (hp : 2 ≤ p) (hk : 1 ≤ k) (ht : 1 ≤ t) {V : Matrix (Fin p) (Fin k) ℝ}
    (hV : Function.Injective V.mulVec) (J : Matrix (Fin p) (Fin t) ℝ) {ε δ γ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : 0 < γ) (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ)
    (hs : 7776 * (γ + 9) * t * k * ε⁻¹ ^ 2 * Real.log p * Real.log (16 * t * k / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω | Function.Injective (realSRFT p s ω * V).mulVec ∧
      ∀ U R U_S R_S, IsOrthonormalFactorization V U R →
        IsOrthonormalFactorization (realSRFT p s ω * V) U_S R_S →
        |‖U_Sᵀ * (realSRFT p s ω * J)‖ ^ 2 - ‖Uᵀ * J‖ ^ 2| ≤ ε * ‖J‖ ^ 2 ∧
          (1 - ε) * ‖J‖ ^ 2 - ‖Uᵀ * J‖ ^ 2 ≤ ‖J‖ ^ 2 - ‖U_Sᵀ * (realSRFT p s ω * J)‖ ^ 2 ∧
          ‖J‖ ^ 2 - ‖U_Sᵀ * (realSRFT p s ω * J)‖ ^ 2 ≤ (1 + ε) * ‖J‖ ^ 2 - ‖Uᵀ * J‖ ^ 2} := by
  have : NeZero p := ⟨by omega⟩
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have hterm := poly_delta_term_bound hp hk ht hδ0 hγ hδ_poly
  have h16 : 1 ≤ 16 * (t : ℝ) * k / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog2 := Real.log_nonneg h16
  exact probReal_realSRFT_orthonormalize_sketch_matrix hk ht hV J hε0 hε1 hδ0 hδ1
    (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm (by positivity)) hlog2)
      |>.trans_eq (by ring)).trans hs)

/-- Simultaneous SRFT guarantee for a pre-orthonormalized block $U_0 \in \mathbb{R}^{p \times k_0}$
and a full-column-rank block $V_1 \in \mathbb{R}^{p \times k_1}$ on a matrix query
$J \in \mathbb{R}^{p \times t}$ (used for Preconditioned Sketched Lanczos). -/
theorem probReal_realSRFT_precond_sketch_matrix {p k₀ k₁ t s : ℕ} [NeZero p]
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (ht : 1 ≤ t)
    {U₀ : Matrix (Fin p) (Fin k₀) ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {V₁ : Matrix (Fin p) (Fin k₁) ℝ} (hV₁ : Function.Injective V₁.mulVec)
    (J : Matrix (Fin p) (Fin t) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs₀ : 3456 * (k₀ : ℝ) * ε⁻¹ ^ 2 * (2 + Real.log (8 * p * t * k₀ / δ)) *
      Real.log (32 * t * k₀ / δ) ≤ s)
    (hs₁ : 31104 * ε⁻¹ ^ 2 * (2 * k₁ + Real.log (8 * p * t / δ)) *
      Real.log (32 * t * k₁ / δ) ≤ s) :
    1 - δ < (srftMeasure (Fin p) s).real {ω |
      |‖(realSRFT p s ω * U₀)ᵀ * (realSRFT p s ω * J)‖ ^ 2 - ‖U₀ᵀ * J‖ ^ 2| ≤
        (ε / 2) * ‖J‖ ^ 2 ∧
      Function.Injective (realSRFT p s ω * V₁).mulVec ∧
      ∀ U₁ R₁ U_S R_S, IsOrthonormalFactorization V₁ U₁ R₁ →
        IsOrthonormalFactorization (realSRFT p s ω * V₁) U_S R_S →
        |‖U_Sᵀ * (realSRFT p s ω * J)‖ ^ 2 - ‖U₁ᵀ * J‖ ^ 2| ≤ (ε / 2) * ‖J‖ ^ 2} := by
  have hs₀' : 864 * (k₀ : ℝ) * (ε / 2)⁻¹ ^ 2 * (2 + Real.log (4 * p * t * k₀ / (δ / 2))) *
      Real.log (16 * t * k₀ / (δ / 2)) ≤ s := by
    have hpow : (ε / 2)⁻¹ ^ 2 = 4 * ε⁻¹ ^ 2 := by
      rw [inv_div]
      ring
    have h1 : 4 * (p : ℝ) * t * k₀ / (δ / 2) = 8 * p * t * k₀ / δ := by
      field_simp [hδ0.ne']
      ring
    have h2 : 16 * (t : ℝ) * k₀ / (δ / 2) = 32 * t * k₀ / δ := by
      field_simp [hδ0.ne']
      ring
    rw [hpow, h1, h2]
    linarith
  have hs₁' : 7776 * (ε / 2)⁻¹ ^ 2 * (2 * k₁ + Real.log (4 * p * t / (δ / 2))) *
      Real.log (16 * t * k₁ / (δ / 2)) ≤ s := by
    have hpow : (ε / 2)⁻¹ ^ 2 = 4 * ε⁻¹ ^ 2 := by
      rw [inv_div]
      ring
    have h1 : 4 * (p : ℝ) * t / (δ / 2) = 8 * p * t / δ := by
      field_simp [hδ0.ne']
      ring
    have h2 : 16 * (t : ℝ) * k₁ / (δ / 2) = 32 * t * k₁ / δ := by
      field_simp [hδ0.ne']
      ring
    rw [hpow, h1, h2]
    linarith
  have hp₀ := probReal_realSRFT_sketch_matrix hk₀ ht hU₀ J
    (by positivity : 0 < ε / 2) (by linarith) (by positivity : 0 < δ / 2) (by linarith) hs₀'
  have hp₁ := probReal_realSRFT_orthonormalize_sketch_matrix hk₁ ht hV₁ J
    (by positivity : 0 < ε / 2) (by linarith) (by positivity : 0 < δ / 2) (by linarith) hs₁'
  have hinter := probReal_inter_gt hp₀ hp₁
  rw [add_halves] at hinter
  exact hinter.trans_le (measureReal_mono fun ω ⟨h₀, h₁⟩ ↦
    ⟨h₀, h₁.1, fun U₁ R₁ U_S R_S hFV hFSV ↦ (h₁.2 U₁ R₁ U_S R_S hFV hFSV).1⟩)

/-- Concrete non-degenerate `Fin 2` witness inhabiting the SRFT matrix-query guarantee. -/
theorem exists_sketchingLemmas_witness_fin_two :
    ∃ (V U : Matrix (Fin 2) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (J : Matrix (Fin 2) (Fin 1) ℝ) (s : ℕ), V ≠ 0 ∧ J ≠ 0 ∧ Function.Injective V.mulVec ∧
      IsOrthonormalFactorization V U R ∧ 3 / 4 < (srftMeasure (Fin 2) s).real {ω |
        Function.Injective (realSRFT 2 s ω * V).mulVec ∧ ∀ U' R' U_S R_S,
          IsOrthonormalFactorization V U' R' →
          IsOrthonormalFactorization (realSRFT 2 s ω * V) U_S R_S →
          |‖U_Sᵀ * (realSRFT 2 s ω * J)‖ ^ 2 - ‖U'ᵀ * J‖ ^ 2| ≤ (1 / 4 : ℝ) * ‖J‖ ^ 2} := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h0
    simp [U] at h00
  have hU_inj : Function.Injective U.mulVec := fun x y hxy ↦ by
    ext i
    fin_cases i
    simpa [U, Matrix.mulVec, dotProduct] using congrArg (fun w ↦ w 0) hxy
  have hQR : IsOrthonormalFactorization U U 1 := by
    refine isOrthonormalFactorization_iff_transpose.mpr ⟨(Matrix.mul_one U).symm, ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    simp [U, Matrix.mul_apply]
  set C : ℝ := 7776 * ((2 : ℝ) + 9) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (1 / 4 : ℝ)⁻¹ ^ 2 *
    Real.log ((2 : ℕ) : ℝ) * Real.log (16 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (1 / 4))
  have hpoly : ((2 : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ (1 / 4 : ℝ) := by
    rw [Nat.cast_ofNat, Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  have hprob := probReal_realSRFT_orthonormalize_sketch_matrix_of_poly_delta (s := Nat.ceil C)
    (by omega) (by omega) (by omega) hU_inj U (ε := 1 / 4) (δ := 1 / 4) (γ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpoly (Nat.le_ceil C)
  refine ⟨U, U, 1, U, Nat.ceil C, hU_ne, hU_ne, hU_inj, hQR, ?_⟩
  have h34 : (3 / 4 : ℝ) = 1 - 1 / 4 := by
    norm_num
  rw [h34]
  exact hprob.trans_le (measureReal_mono fun _ hω ↦
    ⟨hω.1, fun U' R' U_S R_S h1 h2 ↦ (hω.2 U' R' U_S R_S h1 h2).1⟩)

end FrobeniusSection

end Papers.arxiv_2409_15008
