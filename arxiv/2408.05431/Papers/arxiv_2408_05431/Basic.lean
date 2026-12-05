module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Gomez-Leos, Oscar López, "Simple
   and Nearly-Optimal Sampling for Rank-1 Tensor Completion via Gauss-Jordan", arXiv:2408.05431
   (v1), https://arxiv.org/abs/2408.05431v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-1 Tensor Completion Foundations: Exponential Form and Coefficient Matrix Rank

Formalizes the definitions, sign-magnitude exponential decomposition, coefficient matrix `A`,
rank theorem over `ZMod 2` and `ℝ`, binary-vs-real rank inequality, and partial-system consistency
lemma from Sections 1, 2, 3, and 5 of `arXiv:2408.05431v1`.

## Main declarations

* `Papers.arxiv_2408_05431.IsIncoherentSubspace`, `Papers.arxiv_2408_05431.cpRank`,
  `Papers.arxiv_2408_05431.IsIncoherentTensor`: subspace incoherence, tensor CP-rank, and tensor
  incoherence (`defn:incoherent-subspace`, `defn:CP`, `defn:incoherent-tensor`).
* `Papers.arxiv_2408_05431.IsRankOne`, `Papers.arxiv_2408_05431.HasNonzeroEntries`,
  `Papers.arxiv_2408_05431.signBit`, `Papers.arxiv_2408_05431.bitSign`,
  `Papers.arxiv_2408_05431.logAbs`: rank-1 tensors with nonzero entries and the sign/log-magnitude
  encodings.
* `Papers.arxiv_2408_05431.coeffRow`, `Papers.arxiv_2408_05431.coeffMatrix`,
  `Papers.arxiv_2408_05431.phiMatrix`, `Papers.arxiv_2408_05431.rowSpace`,
  `Papers.arxiv_2408_05431.subMatrixRows`: coefficient matrix `A`, reduced basis matrix `Φ` /
  `Φ̃`, row spaces, and `D_S A`.
* `Papers.arxiv_2408_05431.claim_samerowspace`,
  `Papers.arxiv_2408_05431.claim_phi_rowrank`, `Papers.arxiv_2408_05431.corollary_helper`,
  `Papers.arxiv_2408_05431.lemma_rankA`: row space equality and rank `dN - (N - 1)`.
* `Papers.arxiv_2408_05431.fact_r_gf2_rank`,
  `Papers.arxiv_2408_05431.observation_decomposition_lemma`,
  `Papers.arxiv_2408_05431.observation_isometry`,
  `Papers.arxiv_2408_05431.lemma_partial_sys_consistency`.
-/

@[expose] public section

namespace Papers.arxiv_2408_05431

open scoped InnerProductSpace Matrix

/-! ### 1. Rank-1 tensors, CP-rank, and incoherence -/

section TensorDefinitions

/-- A multi-way tensor `U : (Fin N → Fin d) → ℝ` is rank-1 if it factors as an outer product
`Matrix.outerProd u` for some mode vectors `u : Fin N → Fin d → ℝ`. -/
def IsRankOne {N d : ℕ} (U : (Fin N → Fin d) → ℝ) : Prop :=
  ∃ u : Fin N → Fin d → ℝ, U = Matrix.outerProd u

/-- Unfolding lemma for `IsRankOne`. -/
@[simp, grind =] theorem isRankOne_iff {N d : ℕ} (U : (Fin N → Fin d) → ℝ) :
    IsRankOne U ↔ ∃ u : Fin N → Fin d → ℝ, U = Matrix.outerProd u := Iff.rfl

/-- A tensor `U` belongs to `⊗_{i=1}^N ℝ_{≠ 0}^d` (has all nonzero entries) when every entry
`U idx` is nonzero. -/
def HasNonzeroEntries {N d : ℕ} (U : (Fin N → Fin d) → ℝ) : Prop :=
  ∀ idx : Fin N → Fin d, U idx ≠ 0

/-- Unfolding lemma for `HasNonzeroEntries`. -/
@[simp, grind =] theorem hasNonzeroEntries_iff {N d : ℕ} (U : (Fin N → Fin d) → ℝ) :
    HasNonzeroEntries U ↔ ∀ idx : Fin N → Fin d, U idx ≠ 0 := Iff.rfl

/-- An `r`-dimensional subspace `W ⊆ EuclideanSpace ℝ (Fin d)` is `μ`-incoherent if
`‖W.starProjection (EuclideanSpace.single i 1)‖ ≤ √(μ * finrank ℝ W / d)` for every `i`. -/
def IsIncoherentSubspace {d : ℕ} (μ : ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ i : Fin d,
    ‖W.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ≤
      Real.sqrt (μ * (Module.finrank ℝ W : ℝ) / (d : ℝ))

/-- Unfolding lemma for `IsIncoherentSubspace`. -/
theorem isIncoherentSubspace_def {d : ℕ} (μ : ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsIncoherentSubspace μ W ↔
      ∀ i : Fin d,
        ‖W.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ≤
          Real.sqrt (μ * (Module.finrank ℝ W : ℝ) / (d : ℝ)) := Iff.rfl

/-- CP-rank of a tensor `U : (Fin N → Fin d) → ℝ`: the minimal integer `r` such that
`U = ∑ k : Fin r, σ k • Matrix.outerProd (u k)`. -/
noncomputable def cpRank {N d : ℕ} (U : (Fin N → Fin d) → ℝ) : ℕ :=
  sInf {r : ℕ | ∃ (σ : Fin r → ℝ) (u : Fin r → Fin N → Fin d → ℝ),
    U = ∑ k, σ k • Matrix.outerProd (u k)}

/-- Definitional expansion of `cpRank`. -/
theorem cpRank_def {N d : ℕ} (U : (Fin N → Fin d) → ℝ) :
    cpRank U = sInf {r : ℕ | ∃ (σ : Fin r → ℝ) (u : Fin r → Fin N → Fin d → ℝ),
      U = ∑ k, σ k • Matrix.outerProd (u k)} := rfl

/-- Every finite tensor has a nonempty set of finite CP decompositions. -/
theorem cpRank_nonempty {N d : ℕ} (U : (Fin N → Fin d) → ℝ) :
    {r : ℕ | ∃ (σ : Fin r → ℝ) (u : Fin r → Fin N → Fin d → ℝ),
      U = ∑ k, σ k • Matrix.outerProd (u k)}.Nonempty := by
  let e := Fintype.equivFin (Fin N → Fin d)
  refine ⟨Fintype.card (Fin N → Fin d),
    fun k ↦ U (e.symm k),
    fun k m ↦ Pi.single (e.symm k m) (1 : ℝ), ?_⟩
  ext idx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsingle : ∀ k : Fin (Fintype.card (Fin N → Fin d)),
      Matrix.outerProd (fun m ↦ (Pi.single (e.symm k m) (1 : ℝ) : Fin d → ℝ)) idx =
        if k = e idx then 1 else 0 := by
    intro k
    rw [Matrix.outerProd_single_one]
    by_cases hk : idx = e.symm k
    · rw [hk, Pi.single_eq_same, Equiv.apply_symm_apply]
      simp
    · have hne : k ≠ e idx := fun h ↦ hk (e.symm_apply_eq.mpr h).symm
      rw [Pi.single_eq_of_ne hk, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  simp_rw [hsingle, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- For a nonzero rank-1 tensor, `cpRank U = 1`. -/
theorem cpRank_eq_one_of_isRankOne {N d : ℕ} {U : (Fin N → Fin d) → ℝ}
    (h1 : IsRankOne U) (hne : U ≠ 0) : cpRank U = 1 := by
  obtain ⟨u, rfl⟩ := h1
  have hmem : 1 ∈ {r : ℕ | ∃ (σ : Fin r → ℝ) (v : Fin r → Fin N → Fin d → ℝ),
      Matrix.outerProd u = ∑ k, σ k • Matrix.outerProd (v k)} :=
    ⟨fun _ ↦ 1, fun _ ↦ u, by simp⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  by_contra! hlt
  have hzero : cpRank (Matrix.outerProd u) = 0 := by omega
  have hmem0 := Nat.sInf_mem (cpRank_nonempty (Matrix.outerProd u))
  rw [← cpRank_def, hzero] at hmem0
  obtain ⟨σ, v, hv⟩ := hmem0
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hv
  exact hne hv

/-- A tensor `U` of CP-rank `r = cpRank U` is `μ`-incoherent (`defn:incoherent-tensor`) if it
admits an optimal rank-`r` decomposition whose mode factor spans in each mode `ℓ : Fin N`
are `μ`-incoherent subspaces of `EuclideanSpace ℝ (Fin d)`. (Using mode spans resolves the
`k`-vs-`ℓ` index swap in the background expression so rank-1 recovers `‖u_ℓ‖_∞ ≤ √(μ/d)`.) -/
def IsIncoherentTensor {N d : ℕ} (μ : ℝ) (U : (Fin N → Fin d) → ℝ) : Prop :=
  ∃ (σ : Fin (cpRank U) → ℝ) (u : Fin (cpRank U) → Fin N → Fin d → ℝ),
    U = ∑ k, σ k • Matrix.outerProd (u k) ∧
      (∀ k ℓ, u k ℓ ≠ 0) ∧
      ∀ ℓ : Fin N, IsIncoherentSubspace μ
        (Submodule.span ℝ (Set.range fun k : Fin (cpRank U) ↦
          (‖(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u k ℓ)‖)⁻¹ •
            (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u k ℓ)))

/-- Unfolding lemma for `IsIncoherentTensor`. -/
theorem isIncoherentTensor_def {N d : ℕ} (μ : ℝ) (U : (Fin N → Fin d) → ℝ) :
    IsIncoherentTensor μ U ↔
      ∃ (σ : Fin (cpRank U) → ℝ) (u : Fin (cpRank U) → Fin N → Fin d → ℝ),
        U = ∑ k, σ k • Matrix.outerProd (u k) ∧
          (∀ k ℓ, u k ℓ ≠ 0) ∧
          ∀ ℓ : Fin N, IsIncoherentSubspace μ
            (Submodule.span ℝ (Set.range fun k : Fin (cpRank U) ↦
              (‖(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u k ℓ)‖)⁻¹ •
                (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u k ℓ))) := Iff.rfl

private theorem rankOne_subspace_incoherent {d : ℕ} (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hinf : ∀ i : Fin d, |v i| ≤ Real.sqrt (μ / (d : ℝ))) :
    IsIncoherentSubspace μ (ℝ ∙ v) := by
  intro i
  rw [Submodule.starProjection_unit_singleton ℝ hv]
  have hfin : Module.finrank ℝ (ℝ ∙ v) = 1 :=
    finrank_span_singleton (fun h ↦ by simp [h] at hv)
  rw [hfin, Nat.cast_one, mul_one, norm_smul, hv, mul_one]
  have hin : ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
    rw [← EuclideanSpace.basisFun_apply (Fin d) ℝ i, EuclideanSpace.inner_basisFun_real]
  rw [hin]
  exact hinf i

/-- Rank-1 specialization remarked after `defn:incoherent-tensor`: if `U = Matrix.outerProd u`
with `U ≠ 0` and unit-norm factors `u ℓ` satisfying `‖u ℓ‖_∞ ≤ √(μ/d)`, then `U` is
`μ`-incoherent. -/
theorem isIncoherentTensor_of_rankOne_unit {N d : ℕ} {μ : ℝ}
    {u : Fin N → Fin d → ℝ} (hne : Matrix.outerProd u ≠ 0)
    (hnorm : ∀ ℓ : Fin N, ‖(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u ℓ)‖ = 1)
    (hinf : ∀ ℓ : Fin N, ∀ i : Fin d, |u ℓ i| ≤ Real.sqrt (μ / (d : ℝ))) :
    IsIncoherentTensor μ (Matrix.outerProd u) := by
  have hr : cpRank (Matrix.outerProd u) = 1 :=
    cpRank_eq_one_of_isRankOne ⟨u, rfl⟩ hne
  refine ⟨fun _ ↦ 1, fun _ ↦ u, ?_, fun _ ℓ h0 ↦ ?_, fun ℓ ↦ ?_⟩
  · simp [hr]
  · have hn := hnorm ℓ
    have h0' : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u ℓ) = 0 := by
      ext i
      simp [h0]
    rw [h0', norm_zero] at hn
    norm_num at hn
  · have : Nonempty (Fin (cpRank (Matrix.outerProd u))) := ⟨⟨0, by omega⟩⟩
    have hspan :
        Submodule.span ℝ (Set.range fun _ : Fin (cpRank (Matrix.outerProd u)) ↦
          (‖(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u ℓ)‖)⁻¹ •
            (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u ℓ)) =
          ℝ ∙ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (u ℓ) := by
      rw [Set.range_const, hnorm ℓ, inv_one, one_smul]
    rw [hspan]
    exact rankOne_subspace_incoherent μ _ (hnorm ℓ) (hinf ℓ)

end TensorDefinitions

/-! ### 2. Sign-magnitude / exponential transform -/

section ExponentialTransform

/-- Map `φ ∘ sgn : ℝ → ZMod 2` encoding positive reals as `0` and negative reals as `1`. -/
noncomputable def signBit (r : ℝ) : ZMod 2 := if 0 < r then 0 else 1

/-- Definitional expansion of `signBit`. -/
theorem signBit_def (r : ℝ) : signBit r = if 0 < r then 0 else 1 := rfl

/-- Inverse map `φ⁻¹ : ZMod 2 → ℝ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def bitSign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

/-- Definitional expansion of `bitSign`. -/
theorem bitSign_def (x : ZMod 2) : bitSign x = if x = 0 then 1 else -1 := rfl

/-- Log-magnitude `log |r|` of a real number. -/
noncomputable def logAbs (r : ℝ) : ℝ := Real.log |r|

/-- Definitional expansion of `logAbs`. -/
theorem logAbs_def (r : ℝ) : logAbs r = Real.log |r| := rfl

@[simp, grind =] theorem signBit_pos {r : ℝ} (hr : 0 < r) : signBit r = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

@[simp, grind =] theorem signBit_neg {r : ℝ} (hr : r < 0) : signBit r = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr.le)

@[simp, grind =] theorem bitSign_zero : bitSign 0 = 1 := rfl

@[simp, grind =] theorem bitSign_one : bitSign 1 = -1 := by norm_num [bitSign_def]

/-- `bitSign` converts `ZMod 2` addition into real multiplication (`φ⁻¹` homomorphism). -/
theorem bitSign_add (x y : ZMod 2) : bitSign (x + y) = bitSign x * bitSign y := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz x with rfl | rfl <;> rcases hz y with rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · rw [show (1 + 1 : ZMod 2) = 0 by decide]; norm_num

/-- Evaluation of `bitSign (signBit r)` as the sign `±1` for nonzero `r : ℝ`. -/
theorem bitSign_signBit {r : ℝ} (hr : r ≠ 0) :
    bitSign (signBit r) = if 0 < r then 1 else -1 := by
  rcases hr.lt_or_gt with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]

/-- Exact sign-magnitude reconstruction `bitSign (signBit r) * exp (logAbs r) = r` for `r ≠ 0`. -/
theorem bitSign_mul_exp_logAbs {r : ℝ} (hr : r ≠ 0) :
    bitSign (signBit r) * Real.exp (logAbs r) = r := by
  rw [bitSign_signBit hr, logAbs_def, Real.exp_log (abs_pos.mpr hr)]
  rcases hr.lt_or_gt with h | h
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h.le), abs_of_neg h]; ring
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', abs_of_pos h, one_mul]

/-- Multiplicative homomorphism law `signBit (a * b) = signBit a + signBit b` for nonzero reals. -/
theorem signBit_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signBit (a * b) = signBit a + signBit b := by
  rcases ha.lt_or_gt with ha' | ha' <;> rcases hb.lt_or_gt with hb' | hb'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
    rw [signBit_pos hab, signBit_neg ha', signBit_neg hb']
    decide
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha' hb'
    rw [signBit_neg hab, signBit_neg ha', signBit_pos hb']
    decide
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha' hb'
    rw [signBit_neg hab, signBit_pos ha', signBit_neg hb']
    decide
  · have hab : 0 < a * b := mul_pos ha' hb'
    rw [signBit_pos hab, signBit_pos ha', signBit_pos hb']
    decide

/-- Finite-product homomorphism law sending a product of nonzero reals to the `ZMod 2` sum of
`signBit`s. -/
theorem signBit_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    signBit (∏ i ∈ s, f i) = ∑ i ∈ s, signBit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signBit_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      signBit_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Log-magnitude homomorphism law sending a finite product of nonzero reals to the sum of
`logAbs` values. -/
theorem logAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    logAbs (∏ i ∈ s, f i) = ∑ i ∈ s, logAbs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logAbs_def]
  | insert a s ha ih =>
    have ha0 : |f a| ≠ 0 := abs_ne_zero.mpr (hf a (Finset.mem_insert_self a s))
    have hs0 : |∏ i ∈ s, f i| ≠ 0 :=
      abs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [logAbs_def, Finset.prod_insert ha, abs_mul, Real.log_mul ha0 hs0,
      Finset.sum_insert ha, ← logAbs_def, ← logAbs_def,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end ExponentialTransform

/-! ### 3. Coefficient matrix `A`, `Φ`, and rank over `ZMod 2` and `ℝ` -/

section CoefficientMatrix

/-- Indicator row `[e_{idx 0}, ..., e_{idx (N-1)}]` in `Fin N × Fin d → K`. -/
def coeffRow (K : Type*) [Zero K] [One K] {N d : ℕ} (idx : Fin N → Fin d) :
    Fin N × Fin d → K :=
  fun p ↦ if idx p.1 = p.2 then 1 else 0

/-- Definitional evaluation of `coeffRow`. -/
@[simp, grind =] theorem coeffRow_apply (K : Type*) [Zero K] [One K] {N d : ℕ}
    (idx : Fin N → Fin d) (p : Fin N × Fin d) :
    coeffRow K idx p = if idx p.1 = p.2 then 1 else 0 := rfl

/-- The `d^N × dN` coefficient matrix `A` whose rows enumerate all concatenations of `N`
standard basis vectors of length `d`. -/
def coeffMatrix (K : Type*) [Zero K] [One K] (N d : ℕ) :
    Matrix (Fin N → Fin d) (Fin N × Fin d) K :=
  Matrix.of fun idx p ↦ coeffRow K idx p

/-- Definitional entry of `coeffMatrix`. -/
@[simp, grind =] theorem coeffMatrix_apply (K : Type*) [Zero K] [One K] (N d : ℕ)
    (idx : Fin N → Fin d) (p : Fin N × Fin d) :
    coeffMatrix K N d idx p = coeffRow K idx p := rfl

/-- Definitional row of `coeffMatrix`. -/
@[simp, grind =] theorem coeffMatrix_row (K : Type*) [Zero K] [One K] (N d : ℕ)
    (idx : Fin N → Fin d) : (coeffMatrix K N d).row idx = coeffRow K idx := rfl

/-- Row selection submatrix `D_S A` restricted to row subset `S : Finset (Fin N → Fin d)`. -/
def subMatrixRows {K : Type*} {N d : ℕ}
    (M : Matrix (Fin N → Fin d) (Fin N × Fin d) K) (S : Finset (Fin N → Fin d)) :
    Matrix S (Fin N × Fin d) K :=
  M.submatrix Subtype.val id

/-- Definitional evaluation of `subMatrixRows`. -/
@[simp, grind =] theorem subMatrixRows_apply {K : Type*} {N d : ℕ}
    (M : Matrix (Fin N → Fin d) (Fin N × Fin d) K) (S : Finset (Fin N → Fin d))
    (x : S) (p : Fin N × Fin d) :
    subMatrixRows M S x p = M x.1 p := rfl

/-- Row-space `row_K(M)` as the `K`-span of the rows of `M`. -/
def rowSpace (K : Type*) [Ring K] {m n : Type*} (M : Matrix m n K) : Submodule K (n → K) :=
  Submodule.span K (Set.range M.row)

/-- Definitional expansion of `rowSpace`. -/
theorem rowSpace_def (K : Type*) [Ring K] {m n : Type*} (M : Matrix m n K) :
    rowSpace K M = Submodule.span K (Set.range M.row) := rfl

/-- Each row of `M` belongs to `rowSpace K M`. -/
theorem row_mem_rowSpace (K : Type*) [Ring K] {m n : Type*} (M : Matrix m n K) (i : m) :
    M.row i ∈ rowSpace K M :=
  Submodule.subset_span ⟨i, rfl⟩

/-- `Φ` / `Φ̃` basis matrix for `rowSpace K (coeffMatrix K N d)`: first row is `coeffRow K idx₀`,
followed by `[0, ..., e_0 - e_j, ..., 0]` for each mode `k : Fin N` and `j ≠ 0` in `Fin d`.
Over `ZMod 2`, `e_0 - e_j = e_0 + e_j`. -/
def phiMatrix (K : Type*) [Ring K] {N d : ℕ} (hd : 0 < d) (idx₀ : Fin N → Fin d) :
    Matrix (Unit ⊕ (Fin N × {j : Fin d // j ≠ ⟨0, hd⟩})) (Fin N × Fin d) K :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl () => coeffRow K idx₀ p
    | Sum.inr (k, j) =>
      if p.1 = k then (if p.2 = ⟨0, hd⟩ then 1 else 0) - (if p.2 = j.1 then 1 else 0)
      else 0

/-- Definitional row evaluation of `phiMatrix` on the base row `Sum.inl ()`. -/
@[simp, grind =] theorem phiMatrix_row_inl (K : Type*) [Ring K] {N d : ℕ} (hd : 0 < d)
    (idx₀ : Fin N → Fin d) : (phiMatrix K hd idx₀).row (Sum.inl ()) = coeffRow K idx₀ := rfl

/-- Definitional row evaluation of `phiMatrix` on a difference row `Sum.inr (k, j)`. -/
@[simp, grind =] theorem phiMatrix_row_inr (K : Type*) [Ring K] {N d : ℕ} (hd : 0 < d)
    (idx₀ : Fin N → Fin d) (k : Fin N) (j : {j : Fin d // j ≠ ⟨0, hd⟩}) :
    (phiMatrix K hd idx₀).row (Sum.inr (k, j)) = fun p : Fin N × Fin d ↦
      if p.1 = k then (if p.2 = ⟨0, hd⟩ then 1 else 0) - (if p.2 = j.1 then 1 else 0)
      else 0 := rfl

/-- Difference row `[0, ..., e_0 - e_j, ..., 0]` in `Fin N × Fin d → K` (equals `e_0 + e_j` over
`ZMod 2`). -/
def phiDiffRow (K : Type*) [Ring K] {N d : ℕ} (hd : 0 < d) (k : Fin N) (j : Fin d) :
    Fin N × Fin d → K :=
  fun p ↦ if p.1 = k then (if p.2 = ⟨0, hd⟩ then 1 else 0) - (if p.2 = j then 1 else 0) else 0

@[simp, grind =] theorem phiDiffRow_apply (K : Type*) [Ring K] {N d : ℕ} (hd : 0 < d)
    (k : Fin N) (j : Fin d) (p : Fin N × Fin d) :
    phiDiffRow K hd k j p =
      if p.1 = k then (if p.2 = ⟨0, hd⟩ then 1 else 0) - (if p.2 = j then 1 else 0) else 0 := rfl

private theorem phiDiffRow_mem_phiMatrix {K : Type*} [Ring K] {N d : ℕ} (hd : 0 < d)
    (idx₀ : Fin N → Fin d) (k : Fin N) (j : Fin d) :
    phiDiffRow K hd k j ∈ rowSpace K (phiMatrix K hd idx₀) := by
  by_cases hj : j = ⟨0, hd⟩
  · subst hj
    have hz : phiDiffRow K hd k ⟨0, hd⟩ = 0 := by
      ext p; simp [phiDiffRow_apply]
    rw [hz]
    exact Submodule.zero_mem _
  · have heq : phiDiffRow K hd k j = (phiMatrix K hd idx₀).row (Sum.inr (k, ⟨j, hj⟩)) := by
      ext p
      rw [phiDiffRow_apply, phiMatrix_row_inr]
    rw [heq]
    exact row_mem_rowSpace K (phiMatrix K hd idx₀) (Sum.inr (k, ⟨j, hj⟩))

private theorem phiDiffRow_eq_sub_coeff {K : Type*} [Ring K] {N d : ℕ} (hd : 0 < d)
    (k : Fin N) (j : Fin d) :
    phiDiffRow K hd k j =
      coeffRow K (Function.const (Fin N) ⟨0, hd⟩) -
        coeffRow K (Function.update (Function.const (Fin N) ⟨0, hd⟩) k j) := by
  ext ⟨k', j'⟩
  by_cases hk : k' = k
  · subst hk
    simp [phiDiffRow_apply, coeffRow_apply, eq_comm]
  · simp only [phiDiffRow_apply, Pi.sub_apply, coeffRow_apply, Function.const_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Function.update_of_ne hk]
    exact (sub_self _).symm

/-- `Claim` (`claim:samerowspace`): over any ring `K` (and in particular `ZMod 2` and `ℝ`), `Φ`
and `A` have the exact same row space (`row_K(Φ) = row_K(A)`). -/
theorem claim_samerowspace (K : Type*) [Ring K] {N d : ℕ} (hd : 0 < d)
    (idx₀ : Fin N → Fin d) :
    rowSpace K (phiMatrix K hd idx₀) = rowSpace K (coeffMatrix K N d) := by
  refine le_antisymm ?_ ?_
  · rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rcases r with ⟨⟩ | ⟨k, j⟩
    · exact row_mem_rowSpace K (coeffMatrix K N d) idx₀
    · have heq : (phiMatrix K hd idx₀).row (Sum.inr (k, j)) = phiDiffRow K hd k j.1 := by
        ext p; rw [phiMatrix_row_inr, phiDiffRow_apply]
      rw [heq, phiDiffRow_eq_sub_coeff hd k j.1]
      exact Submodule.sub_mem _
        (row_mem_rowSpace K (coeffMatrix K N d) (Function.const (Fin N) ⟨0, hd⟩))
        (row_mem_rowSpace K (coeffMatrix K N d)
          (Function.update (Function.const (Fin N) ⟨0, hd⟩) k j.1))
  · rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    have hdecomp :
        coeffRow K idx =
          coeffRow K idx₀ +
            ∑ k : Fin N, (phiDiffRow K hd k (idx₀ k) - phiDiffRow K hd k (idx k)) := by
      ext ⟨k', j'⟩
      simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, coeffRow_apply,
        phiDiffRow_apply]
      rw [Finset.sum_eq_single k']
      · simp [eq_comm]
      · intro k _ hk; simp [hk.symm]
      · simp
    rw [coeffMatrix_row, hdecomp]
    refine Submodule.add_mem _
      (by simpa using row_mem_rowSpace K (phiMatrix K hd idx₀) (Sum.inl ())) ?_
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.sub_mem _ (phiDiffRow_mem_phiMatrix hd idx₀ k (idx₀ k))
        (phiDiffRow_mem_phiMatrix hd idx₀ k (idx k))

/-- Linear independence of the rows of `phiMatrix K hd idx₀` over any ring `K` when `0 < d` and
`0 < N`. -/
theorem linearIndependent_phiMatrix_row (K : Type*) [Ring K] {N d : ℕ}
    (hN : 0 < N) (hd : 0 < d) (idx₀ : Fin N → Fin d) :
    LinearIndependent K (phiMatrix K hd idx₀).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have hcoord : ∀ p : Fin N × Fin d,
      (∑ x, c x • (phiMatrix K hd idx₀).row x) p = 0 := fun p ↦ congrFun hc p
  have hc_inr : ∀ k : Fin N, ∀ j : {j : Fin d // j ≠ ⟨0, hd⟩},
      c (Sum.inr (k, j)) = if idx₀ k = j.1 then c (Sum.inl ()) else 0 := by
    intro k j
    have hp := hcoord (k, j.1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_prod_type] at hp
    rw [phiMatrix_row_inl, coeffRow_apply] at hp
    simp_rw [phiMatrix_row_inr] at hp
    have h0ne : (⟨0, hd⟩ : Fin d) ≠ j.1 := j.2.symm
    have hsum :
        (∑ k' : Fin N, ∑ j' : {j : Fin d // j ≠ ⟨0, hd⟩},
          c (Sum.inr (k', j')) *
            if k = k' then
              (if j.1 = ⟨0, hd⟩ then (1 : K) else 0) - if j.1 = j'.1 then 1 else 0
            else 0) = -c (Sum.inr (k, j)) := by
      rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [hk'.symm]) (by simp),
        Finset.sum_eq_single j]
      · simp [h0ne.symm]
      · intro j' _ hj'
        have hjval : j.1 ≠ j'.1 := fun h ↦ hj' (Subtype.ext h.symm)
        simp [h0ne.symm, hjval]
      · simp
    rw [hsum] at hp
    by_cases hidx : idx₀ k = j.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hidx h), mul_one, add_neg_eq_zero] at hp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hidx h), ← hp]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hidx), mul_zero, zero_add, neg_eq_zero] at hp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hidx), hp]
  have hc_inl : c (Sum.inl ()) = 0 := by
    let k0 : Fin N := ⟨0, hN⟩
    let j0 : Fin d := ⟨0, hd⟩
    have hp := hcoord (k0, j0)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_prod_type] at hp
    rw [phiMatrix_row_inl, coeffRow_apply] at hp
    simp_rw [phiMatrix_row_inr] at hp
    have hsum :
        (∑ k' : Fin N, ∑ j' : {j : Fin d // j ≠ ⟨0, hd⟩},
          c (Sum.inr (k', j')) *
            if k0 = k' then
              (if j0 = ⟨0, hd⟩ then (1 : K) else 0) - if j0 = j'.1 then 1 else 0
            else 0) =
          ∑ j' : {j : Fin d // j ≠ ⟨0, hd⟩}, c (Sum.inr (k0, j')) := by
      rw [Finset.sum_eq_single k0 (fun k' _ hk' ↦ by simp [hk'.symm]) (by simp)]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hj0 : j0 ≠ j'.1 := j'.2.symm
      simp [j0, hj0]
    rw [hsum] at hp
    simp_rw [hc_inr k0] at hp
    by_cases h0 : idx₀ k0 = j0
    · have hzero : (∑ j' : {j : Fin d // j ≠ ⟨0, hd⟩},
          if idx₀ k0 = j'.1 then c (Sum.inl ()) else 0) = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by
          rw [h0]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm j'.2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), mul_one, hzero, add_zero] at hp
      exact hp
    · have hp' :
          (∑ j' : {j : Fin d // j ≠ ⟨0, hd⟩},
            if idx₀ k0 = j'.1 then c (Sum.inl ()) else 0) =
            c (Sum.inl ()) := by
        rw [Finset.sum_eq_single ⟨idx₀ k0, h0⟩]
        · simp
        · intro j' _ hj'
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (fun heq ↦ hj' (Subtype.ext heq.symm))
        · simp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), mul_zero, zero_add, hp'] at hp
      exact hp
  rcases r with ⟨⟩ | ⟨k, j⟩
  · exact hc_inl
  · rw [hc_inr k j, hc_inl, ite_eq_right_iff]
    exact fun _ ↦ rfl

/-- `Claim` (`claim:phi-rowrank`): `dim row_K(Φ) = dN - (N - 1)` over any field `K` (including
`ZMod 2` and `ℝ`) when `0 < d` and `0 < N`. -/
theorem claim_phi_rowrank (K : Type*) [Field K] {N d : ℕ}
    (hN : 0 < N) (hd : 0 < d) (idx₀ : Fin N → Fin d) :
    Module.finrank K (rowSpace K (phiMatrix K hd idx₀)) = d * N - (N - 1) := by
  have hli := linearIndependent_phiMatrix_row K hN hd idx₀
  rw [rowSpace_def, finrank_span_eq_card hli]
  have hcard_j : Fintype.card {j : Fin d // j ≠ ⟨0, hd⟩} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hcard_eq : Fintype.card {j : Fin d // j = ⟨0, hd⟩} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨⟨0, hd⟩, rfl⟩, fun ⟨j, hj⟩ ↦ Subtype.ext hj⟩
    rw [hcard_eq]
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, hcard_j]
  have hle : N - 1 ≤ d * N := Nat.le_trans (Nat.sub_le N 1) (Nat.le_mul_of_pos_left N hd)
  zify [hd, hN, hle]
  ring

/-- `Corollary` (`corollary:helper`): the rows of `Φ` constructed from any row `idx₀` of `A`
form a basis of `row_{ZMod 2}(A)` when `0 < d` and `0 < N`. -/
theorem corollary_helper {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (idx₀ : Fin N → Fin d) :
    LinearIndependent (ZMod 2) (phiMatrix (ZMod 2) hd idx₀).row ∧
      rowSpace (ZMod 2) (phiMatrix (ZMod 2) hd idx₀) =
        rowSpace (ZMod 2) (coeffMatrix (ZMod 2) N d) :=
  ⟨linearIndependent_phiMatrix_row (ZMod 2) hN hd idx₀,
    claim_samerowspace (ZMod 2) hd idx₀⟩

/-- `Lemma` (`lemma:rankA`): `rank_{F₂}(A) = rank_{ℝ}(A) = dN - (N - 1)` for `0 < d`, `0 < N`. -/
theorem lemma_rankA {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    (coeffMatrix (ZMod 2) N d).rank = d * N - (N - 1) ∧
      (coeffMatrix ℝ N d).rank = d * N - (N - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let idx₀ : Fin N → Fin d := fun _ ↦ ⟨0, hd⟩
  have hF2 : (coeffMatrix (ZMod 2) N d).rank = d * N - (N - 1) := by
    rw [Matrix.rank_eq_finrank_span_row, ← rowSpace_def,
      ← claim_samerowspace (ZMod 2) hd idx₀, claim_phi_rowrank (ZMod 2) hN hd idx₀]
  have hR : (coeffMatrix ℝ N d).rank = d * N - (N - 1) := by
    rw [Matrix.rank_eq_finrank_span_row, ← rowSpace_def,
      ← claim_samerowspace ℝ hd idx₀, claim_phi_rowrank ℝ hN hd idx₀]
  exact ⟨hF2, hR⟩

/-- `Fact` (`fact:r-gf2-rank`): for any integer matrix `B`, `rank_{F₂}(B) ≤ rank_{ℝ}(B)`. -/
theorem fact_r_gf2_rank {m n : Type*} [Finite m] [Fintype n] (B : Matrix m n ℤ) :
    (B.map (Int.castRingHom (ZMod 2))).rank ≤ (B.map (Int.castRingHom ℝ)).rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  obtain ⟨r, c, hdet⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero
      (A := B.map (Int.castRingHom (ZMod 2)))
      (p := (B.map (Int.castRingHom (ZMod 2))).rank)).mp le_rfl
  refine ⟨r, c, ?_⟩
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet ⊢
  intro hzero
  have hz : (B.submatrix r c).det = 0 := by
    simpa [Int.castRingHom] using hzero
  exact hdet (by simp [hz])

/-- Binary-matrix specialization of `fact:r-gf2-rank`: for any `{0, 1}` matrix represented as
`B : Matrix m n Bool`, `rank_{F₂}(B) ≤ rank_{ℝ}(B)`. -/
theorem fact_r_gf2_rank_bool {m n : Type*} [Finite m] [Fintype n] (B : Matrix m n Bool) :
    ((B.map fun b ↦ if b then (1 : ℤ) else 0).map (Int.castRingHom (ZMod 2))).rank ≤
      ((B.map fun b ↦ if b then (1 : ℤ) else 0).map (Int.castRingHom ℝ)).rank :=
  fact_r_gf2_rank (B.map fun b ↦ if b then (1 : ℤ) else 0)

end CoefficientMatrix

/-! ### 4. Exponential Decomposition, Isometry, and Partial System Consistency -/

section LinearSystems

/-- Consistency of `(A, f(U))` over `ZMod 2` and `(A, f̃(U))` over `ℝ` for rank-1 nonzero-entry
tensors, plus uniqueness from equivalent joint solution sets (`observation:decomposition_lemma`,
generalizing the target tensor `T` to arbitrary nonzero-entry tensors). -/
theorem observation_decomposition_lemma {N d : ℕ}
    {U : (Fin N → Fin d) → ℝ} (h1 : IsRankOne U) (h0 : HasNonzeroEntries U) :
    ((∃ y₁ : Fin N × Fin d → ZMod 2,
        coeffMatrix (ZMod 2) N d *ᵥ y₁ = fun idx ↦ signBit (U idx)) ∧
      (∃ y₂ : Fin N × Fin d → ℝ,
        coeffMatrix ℝ N d *ᵥ y₂ = fun idx ↦ logAbs (U idx))) ∧
      ∀ {T : (Fin N → Fin d) → ℝ}, HasNonzeroEntries T →
        (∀ (y₁ : Fin N × Fin d → ZMod 2) (y₂ : Fin N × Fin d → ℝ),
          (coeffMatrix (ZMod 2) N d *ᵥ y₁ = (fun idx ↦ signBit (T idx)) ∧
            coeffMatrix ℝ N d *ᵥ y₂ = (fun idx ↦ logAbs (T idx))) ↔
          (coeffMatrix (ZMod 2) N d *ᵥ y₁ = (fun idx ↦ signBit (U idx)) ∧
            coeffMatrix ℝ N d *ᵥ y₂ = (fun idx ↦ logAbs (U idx)))) →
        U = T := by
  obtain ⟨u, rfl⟩ := h1
  have hu : ∀ ℓ : Fin N, ∀ j : Fin d, u ℓ j ≠ 0 := by
    intro ℓ j hzero
    let idx : Fin N → Fin d := fun _ ↦ j
    have hU := h0 idx
    rw [Matrix.outerProd_apply] at hU
    exact hU (Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [idx, hzero]))
  let y₁₀ : Fin N × Fin d → ZMod 2 := fun p ↦ signBit (u p.1 p.2)
  let y₂₀ : Fin N × Fin d → ℝ := fun p ↦ logAbs (u p.1 p.2)
  have hy₁₀ : coeffMatrix (ZMod 2) N d *ᵥ y₁₀ = fun idx ↦ signBit (Matrix.outerProd u idx) := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, coeffMatrix_apply, coeffRow_apply]
    rw [Matrix.outerProd_apply,
      signBit_prod Finset.univ (fun k ↦ u k (idx k)) (fun k _ ↦ hu k (idx k))]
    have hsum :
        (∑ p : Fin N × Fin d, (if idx p.1 = p.2 then (1 : ZMod 2) else 0) * y₁₀ p) =
          ∑ k : Fin N, y₁₀ (k, idx k) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (idx k)]
      · simp
      · intro j _ hj; simp [hj.symm]
      · simp
    rw [hsum]
  have hy₂₀ : coeffMatrix ℝ N d *ᵥ y₂₀ = fun idx ↦ logAbs (Matrix.outerProd u idx) := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, coeffMatrix_apply, coeffRow_apply]
    rw [Matrix.outerProd_apply,
      logAbs_prod Finset.univ (fun k ↦ u k (idx k)) (fun k _ ↦ hu k (idx k))]
    have hsum :
        (∑ p : Fin N × Fin d, (if idx p.1 = p.2 then (1 : ℝ) else 0) * y₂₀ p) =
          ∑ k : Fin N, y₂₀ (k, idx k) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (idx k)]
      · simp
      · intro j _ hj; simp [hj.symm]
      · simp
    rw [hsum]
  refine ⟨⟨⟨y₁₀, hy₁₀⟩, ⟨y₂₀, hy₂₀⟩⟩, ?_⟩
  intro T hT0 heq
  have hjoint := (heq y₁₀ y₂₀).mpr ⟨hy₁₀, hy₂₀⟩
  rw [hy₁₀, hy₂₀] at hjoint
  have hs1 := congrFun hjoint.1
  have hs2 := congrFun hjoint.2
  ext idx
  rw [← bitSign_mul_exp_logAbs (h0 idx), ← bitSign_mul_exp_logAbs (hT0 idx), hs1 idx, hs2 idx]

/-- `Observation` (`observation:isometry`): the restricted entries `U|_S` correspond isomorphically
to the `S`-row-selected right-hand sides `D_S f(U)` and `D_S f̃(U)`, and `(y₁, y₂)` solves
`(D_S A y₁ = D_S f(U), D_S A y₂ = D_S f̃(U))` iff `(A y₁, A y₂)` matches `(f(U), f̃(U))` on `S`. -/
theorem observation_isometry {N d : ℕ} (S : Finset (Fin N → Fin d))
    {U : (Fin N → Fin d) → ℝ} (h0 : HasNonzeroEntries U)
    (y₁ : Fin N × Fin d → ZMod 2) (y₂ : Fin N × Fin d → ℝ) :
    (subMatrixRows (coeffMatrix (ZMod 2) N d) S *ᵥ y₁ = (fun x : S ↦ signBit (U x.1)) ∧
      subMatrixRows (coeffMatrix ℝ N d) S *ᵥ y₂ = (fun x : S ↦ logAbs (U x.1))) ↔
      ∀ idx ∈ S,
        ((coeffMatrix (ZMod 2) N d *ᵥ y₁) idx = signBit (U idx) ∧
          (coeffMatrix ℝ N d *ᵥ y₂) idx = logAbs (U idx) ∧
          bitSign (signBit (U idx)) * Real.exp (logAbs (U idx)) = U idx) := by
  constructor
  · rintro ⟨h1, h2⟩ idx hidx
    refine ⟨?_, ?_, bitSign_mul_exp_logAbs (h0 idx)⟩
    · simpa [Matrix.mulVec, subMatrixRows_apply] using congrFun h1 ⟨idx, hidx⟩
    · simpa [Matrix.mulVec, subMatrixRows_apply] using congrFun h2 ⟨idx, hidx⟩
  · intro h
    refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
    · simpa [Matrix.mulVec, subMatrixRows_apply] using (h x.1 x.2).1
    · simpa [Matrix.mulVec, subMatrixRows_apply] using (h x.1 x.2).2.1

/-- `Lemma` (`lemma:partial_sys_consistency`): over any field `K`, if `(A₁; A₂) z = (b₁; b₂)` is
consistent, `row_K(A₁) = row_K(A₁; A₂)`, and `A₁ x = b₁`, then `A₂ x = b₂` (and `(A₁; A₂) x =
(b₁; b₂)`). -/
theorem lemma_partial_sys_consistency {K : Type*} [Field K] {m₁ m₂ n : Type*}
    [Fintype n] (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K)
    (b₁ : m₁ → K) (b₂ : m₂ → K)
    (hcons : ∃ z : n → K, Matrix.fromRows A₁ A₂ *ᵥ z = Sum.elim b₁ b₂)
    (hrow : rowSpace K A₁ = rowSpace K (Matrix.fromRows A₁ A₂))
    {x : n → K} (hx : A₁ *ᵥ x = b₁) :
    A₂ *ᵥ x = b₂ ∧ Matrix.fromRows A₁ A₂ *ᵥ x = Sum.elim b₁ b₂ := by
  obtain ⟨z, hz⟩ := hcons
  have hz₁ : A₁ *ᵥ z = b₁ :=
    funext fun i ↦ by simpa [Matrix.mulVec] using congrFun hz (Sum.inl i)
  have hz₂ : A₂ *ᵥ z = b₂ :=
    funext fun i ↦ by simpa [Matrix.mulVec] using congrFun hz (Sum.inr i)
  have hker₁ : ∀ r ∈ rowSpace K A₁, r ⬝ᵥ (x - z) = 0 := by
    intro r hr
    rw [rowSpace_def] at hr
    refine Submodule.span_induction (p := fun r _ ↦ r ⬝ᵥ (x - z) = 0) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨i, rfl⟩
      have hi1 := congrFun hx i
      have hi2 := congrFun hz₁ i
      change A₁.row i ⬝ᵥ x = b₁ i at hi1
      change A₁.row i ⬝ᵥ z = b₁ i at hi2
      rw [dotProduct_sub, hi1, hi2, sub_self]
    · simp
    · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro c a _ ha; rw [smul_dotProduct, ha, smul_zero]
  have hx₂ : A₂ *ᵥ x = b₂ := by
    ext i
    have hmem : A₂.row i ∈ rowSpace K A₁ := by
      rw [hrow]
      exact row_mem_rowSpace K (Matrix.fromRows A₁ A₂) (Sum.inr i)
    have hdot := hker₁ (A₂.row i) hmem
    rw [dotProduct_sub] at hdot
    have hi2 := congrFun hz₂ i
    change A₂.row i ⬝ᵥ x = b₂ i
    change A₂.row i ⬝ᵥ z = b₂ i at hi2
    exact sub_eq_zero.mp hdot |>.trans hi2
  refine ⟨hx₂, funext fun i ↦ ?_⟩
  rcases i with i | i
  · simpa [Matrix.mulVec] using congrFun hx i
  · simpa [Matrix.mulVec] using congrFun hx₂ i

end LinearSystems

end Papers.arxiv_2408_05431
