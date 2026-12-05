module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.Defs
public import Papers.arxiv_2411_19890.Channels
public import Papers.arxiv_2411_19890.PureStateChannels

import PaperLib.InformationTheory.QuantumChannel.BkmMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef

import all Papers.arxiv_2411_19890.Channels

/-!
# Impossibility of a Reverse Data Processing Inequality (`arXiv:2411.19890`, Section 3)

Formalization of Section 3 of `arXiv:2411.19890`:
- Vanishing of the expansion coefficient $\widecheck{\eta}_{\mathcal{N}}$ for every non-unitary
  channel with $d_A \ge d_B$ (`expansionCoeff_eq_one_iff_isUnitary`,
  `expansionCoeff_eq_zero_iff_not_isUnitary`, `expansionCoeff_impossibility_cases`).
- Exact formula $\widecheck{\eta}_{\mathcal{E}_\nu} = 1 - \nu > 0$ for the $d$-to-$(d+1)$ erasure
  channel (`relativeEntropy_erasureChannel`, `expansionCoeff_erasureChannel`,
  `expansionCoeff_erasureChannel_pos`), together with concrete `Fin 2` witnesses.

## Source correspondence

- `Final.tex:170-179` (`Theorem 1.1`), `Final.tex:326-335`:
  `expansionCoeff_eq_one_iff_isUnitary`, `expansionCoeff_eq_zero_iff_not_isUnitary`,
  `expansionCoeff_impossibility_cases`.
- `Final.tex:338-340`: `relativeEntropy_erasureChannel`, `expansionCoeff_erasureChannel`,
  `expansionCoeff_erasureChannel_pos`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Unitary, Isometry, and Replacer Expansion Coefficients -/

section BasicCases

private lemma matrix_eq_of_mulVec_eq {m n : Type*} [Fintype m]
    {A B : Matrix n m ℂ} (h : ∀ x : m → ℂ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext i j
  have hcol := congrFun (h (Pi.single j (1 : ℂ))) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using hcol

private lemma card_eq_of_isUnitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {V : Matrix n m ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) :
    Fintype.card m = Fintype.card n := by
  have htr : (Vᴴ * V).trace = (V * Vᴴ).trace := Matrix.trace_mul_comm Vᴴ V
  rw [hV1, hV2, Matrix.trace_one, Matrix.trace_one] at htr
  exact_mod_cast htr

private lemma isometry_isUnitary_of_card_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hdim : Fintype.card n ≤ Fintype.card m)
    {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) : V * Vᴴ = 1 := by
  have hinj : Function.Injective V.mulVecLin := fun x y hxy ↦ by
    have h := congrArg (Vᴴ *ᵥ ·) hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hV] using h
  have hfin : Module.finrank ℂ (LinearMap.range V.mulVecLin) = Fintype.card m := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have hle : Fintype.card m ≤ Fintype.card n := by
    calc Fintype.card m = Module.finrank ℂ (LinearMap.range V.mulVecLin) := hfin.symm
      _ ≤ Module.finrank ℂ (n → ℂ) := Submodule.finrank_le _
      _ = Fintype.card n := Module.finrank_pi ℂ
  have htop : LinearMap.range V.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hfin, Module.finrank_pi]; exact le_antisymm hle hdim)
  refine matrix_eq_of_mulVec_eq fun y ↦ ?_
  have hy : y ∈ LinearMap.range V.mulVecLin := htop ▸ Submodule.mem_top
  obtain ⟨x, rfl⟩ := hy
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one,
    Matrix.one_mulVec]

private lemma exists_distinct_density_pair_ker_le (m : Type*) [Fintype m] [Nontrivial m] :
    ∃ ρ σ : Matrix m m ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne m
  let ρ : Matrix m m ℂ := Matrix.single i i 1
  let σ : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • 1
  have hρ : ρ.IsDensityMatrix := by
    let ψ : m → ℂ := fun k ↦ if k = i then 1 else 0
    have hψ : star ψ ⬝ᵥ ψ = 1 := by simp [ψ, dotProduct]
    have heq : ρ = Matrix.vecMulVec ψ (star ψ) := by
      ext a b; simp [ρ, ψ, Matrix.vecMulVec_apply]; split_ifs <;>
        simp_all [Matrix.single_apply] <;> grind
    exact heq ▸ (Matrix.isPureState_vecMulVec hψ).isDensityMatrix
  have hσ : σ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hne : ρ ≠ σ := fun h ↦ by
    have hjj := congrFun (congrFun h j) j
    have h0 : ρ j j = 0 := by simp [ρ, hij]
    have h1 : σ j j = ((Fintype.card m : ℝ)⁻¹ : ℂ) := by simp [σ, Complex.real_smul]
    rw [h0, h1] at hjj
    have hcard : (Fintype.card m : ℝ)⁻¹ = 0 := by exact_mod_cast hjj.symm
    exact (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne' hcard
  have hσpd : σ.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  exact ⟨ρ, σ, hρ, hσ, hne, by rw [LinearMap.ker_eq_bot.mpr hσpd.mulVec_injective]; exact bot_le⟩

/-- Any isometric channel has expansion coefficient `1` when `[Nontrivial m]`. -/
theorem expansionCoeff_ofIsometry {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nontrivial m] (V : Matrix n m ℂ) (hV : Vᴴ * V = 1) :
    expansionCoeff (QuantumChannel.ofIsometry V hV) = 1 := by
  refine le_antisymm (expansionCoeff_le_one _) ?_
  rw [expansionCoeff_def]
  simpa using le_relExpansionCoeff_of_forall (QuantumChannel.ofIsometry V hV)
    (QuantumChannel.id m) zero_le_one fun ρ σ _ _ _ ↦ by
      simp [QuantumChannel.ofIsometry_apply, Matrix.relativeEntropy_isometry_conj ρ σ hV]

/-- Every unitary channel $X \mapsto U X U^{\mathrm{H}}$ has $\widecheck{\eta} = 1$. -/
theorem expansionCoeff_ofUnitary {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m]
    (U : Matrix.unitaryGroup m ℂ) : expansionCoeff (QuantumChannel.ofUnitary U) = 1 := by
  rw [QuantumChannel.ofUnitary_def]; exact expansionCoeff_ofIsometry _ _

/-- Every replacer channel $X \mapsto \mathrm{Tr}(X) \sigma$ has $\widecheck{\eta} = 0$. -/
theorem expansionCoeff_replacer {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nontrivial m]
    (σ₀ : Matrix n n ℂ) (hσ₀ : σ₀.IsDensityMatrix) :
    expansionCoeff (QuantumChannel.replacer (m := m) σ₀ hσ₀) = 0 := by
  rw [expansionCoeff_def, relExpansionCoeff_def, ← le_zero_iff]
  obtain ⟨ρ, σ, hρ, hσ, hne, hker⟩ := exists_distinct_density_pair_ker_le m
  have hN_eq : QuantumChannel.replacer (m := m) σ₀ hσ₀ ρ =
      QuantumChannel.replacer (m := m) σ₀ hσ₀ σ := by
    simp [QuantumChannel.replacer_apply, hρ.trace, hσ.trace]
  have htop : ¬ (Matrix.relativeEntropy (QuantumChannel.replacer (m := m) σ₀ hσ₀ ρ)
        (QuantumChannel.replacer (m := m) σ₀ hσ₀ σ) = ⊤ ∧
      Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ) = ⊤) := fun ⟨_, h2⟩ ↦
    Matrix.relativeEntropy_eq_top_iff.mp
      (by rw [QuantumChannel.id_apply, QuantumChannel.id_apply] at h2; exact h2) hker
  have hmem : (Matrix.relativeEntropy (QuantumChannel.replacer (m := m) σ₀ hσ₀ ρ)
        (QuantumChannel.replacer (m := m) σ₀ hσ₀ σ)).toENNReal /
      (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal ∈
        relRatioSet (QuantumChannel.replacer (m := m) σ₀ hσ₀) (QuantumChannel.id m) := by
    rw [relRatioSet_def]
    exact ⟨ρ, σ, hρ, hσ, hne, hker,
      Or.inl (by rw [QuantumChannel.id_apply, QuantumChannel.id_apply]; exact hne), htop, rfl⟩
  refine (sInf_le hmem).trans_eq ?_
  simp [hN_eq, Matrix.relativeEntropy_self]

end BasicCases

/-! ### Impossibility Theorem (`Theorem 3.1` / `Theorem 1.1`) -/

section Impossibility

private lemma exists_onb_extend_unit_vec {m : Type*} [Fintype m] [Nonempty m]
    {φ₀ : m → ℂ} (hφ₀ : star φ₀ ⬝ᵥ φ₀ = 1) :
    ∃ φ : Fin (Fintype.card m) → (m → ℂ),
      φ ⟨0, Fintype.card_pos⟩ = φ₀ ∧
      ∀ i j : Fin (Fintype.card m), star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0 := by
  classical
  let d := Fintype.card m
  let u₀ : EuclideanSpace ℂ m := WithLp.toLp 2 φ₀
  have hu₀ : ‖u₀‖ = 1 := by
    have hre : RCLike.re ⟪u₀, u₀⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hφ₀]; simp
    rw [inner_self_eq_norm_sq] at hre
    nlinarith [norm_nonneg u₀]
  let i₀ : Fin d := ⟨0, Fintype.card_pos⟩
  let v : Fin d → EuclideanSpace ℂ m := fun i ↦ if i = i₀ then u₀ else 0
  have hv : Orthonormal ℂ (({i₀} : Set (Fin d)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subtype.ext
      ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)
    subst hab
    simp [v, Set.mem_singleton_iff.mp a.2, inner_self_eq_norm_sq_to_K, hu₀]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace.trans (Fintype.card_fin d).symm) hv
  have hbi : b i₀ = u₀ := by simpa [v] using hb i₀ (Set.mem_singleton i₀)
  refine ⟨fun i ↦ (b i).ofLp, congrArg WithLp.ofLp hbi, fun i j ↦ ?_⟩
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using b.inner_eq_ite i j

private lemma pigeonhole_mono_rank {d : ℕ} (hd : 2 ≤ d) (f : ℕ → ℕ)
    (hf1 : 2 ≤ f 1) (hmono : ∀ k, f k ≤ f (k + 1)) (hfd : f d ≤ d) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ < d ∧ f k₀ = f (k₀ + 1) := by
  by_contra h
  push Not at h
  have hstep (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) : f k < f (k + 1) :=
    lt_of_le_of_ne (hmono k) (h k hk1 hkd)
  have hlow (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) : k + 1 ≤ f k := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with hkeq | hklt
      · obtain rfl : k = 0 := by omega
        exact hf1
      · have ih' := ih (by omega) (by omega)
        have hlt := hstep k (by omega) (by omega)
        omega
  have := hlow d (by omega) le_rfl; omega

private lemma cfc_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : ℂ)) = Matrix.diagonal fun i ↦ (f (d i) : ℂ) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [D, Matrix.conjTranspose_apply, hij, eq_comm]
  ext i j
  let e : ι → EuclideanSpace ℂ ι := fun k ↦ EuclideanSpace.basisFun ι ℂ k
  have he (k : ι) : D.toEuclideanLin (e k) = (d k : ℂ) • e k := by
    ext r; simp [D, e, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (he j)
  have hcoord := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) hcfc
  simp only [e, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, PiLp.smul_apply,
    smul_eq_mul] at hcoord
  by_cases hij : i = j
  · subst hij; simpa [D] using hcoord
  · simpa [D, hij] using hcoord

private lemma neg_log_one_sub_ge {ε : ℝ} (hε1 : ε < 1) : ε ≤ -Real.log (1 - ε) := by
  have hle := Real.log_le_sub_one_of_pos (sub_pos.mpr hε1)
  linarith

private lemma card_filter_lt {d k₀ : ℕ} (hkd : k₀ ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k₀).card = k₀ := by
  induction k₀ with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < k + 1) =
        insert ⟨k, hkd⟩ (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.card_insert_of_notMem (by simp), ih (Nat.le_of_succ_le hkd)]

private lemma relativeEntropy_diag_pair {m : Type*} {d k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hkd : k₀ < d)
    (φ : Fin d → (m → ℂ)) [Fintype m] [DecidableEq m]
    (hφ : ∀ i j : Fin d, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0)
    {ε : ℝ} (hε1 : ε < 1) :
    let P := ∑ i : Fin d, if (i : ℕ) < k₀ then Matrix.vecMulVec (φ i) (star (φ i)) else 0
    let ρ := (k₀ : ℝ)⁻¹ • P
    let Q := Matrix.vecMulVec (φ ⟨k₀, hkd⟩) (star (φ ⟨k₀, hkd⟩))
    let σ := (1 - ε) • ρ + ε • Q
    Matrix.relativeEntropy ρ σ = ((-Real.log (1 - ε) : ℝ) : EReal) := by
  intro P ρ Q σ
  let U : Matrix m (Fin d) ℂ := Matrix.of fun a i ↦ φ i a
  have hU : Uᴴ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [dotProduct] using hφ i j
  let a : Fin d → ℝ := fun i ↦ if (i : ℕ) < k₀ then (k₀ : ℝ)⁻¹ else 0
  let b : Fin d → ℝ := fun i ↦
    if (i : ℕ) < k₀ then (1 - ε) * (k₀ : ℝ)⁻¹ else if (i : ℕ) = k₀ then ε else 0
  let Da : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i ↦ (a i : ℂ)
  let Db : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i ↦ (b i : ℂ)
  have hdiag_sum (c : Fin d → ℝ) : U * Matrix.diagonal (fun i ↦ (c i : ℂ)) * Uᴴ =
      ∑ i : Fin d, c i • Matrix.vecMulVec (φ i) (star (φ i)) := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [U, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hρ_eq : ρ = U * Da * Uᴴ := by
    rw [hdiag_sum a]; simp only [ρ, P, a, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  have hσ_eq : σ = U * Db * Uᴴ := by
    rw [hdiag_sum b]
    have hb_term (i : Fin d) : b i • Matrix.vecMulVec (φ i) (star (φ i)) =
        (1 - ε) • (a i • Matrix.vecMulVec (φ i) (star (φ i))) +
        (if (i : ℕ) = k₀ then ε else 0) • Matrix.vecMulVec (φ i) (star (φ i)) := by
      dsimp [a, b]
      by_cases h1 : (i : ℕ) < k₀ <;> by_cases h2 : (i : ℕ) = k₀
      · omega
      · simp [h1, h2, smul_smul]
      · simp [h2]
      · simp [h1, h2]
    simp_rw [hb_term, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [← hdiag_sum a, ← hρ_eq, Finset.sum_eq_single (⟨k₀, hkd⟩ : Fin d) (fun i _ hi ↦ by
      simp [show (i : ℕ) ≠ k₀ from fun h ↦ hi (Fin.ext h)]) (by simp)]
    dsimp [σ, Q]
    simp
  rw [hρ_eq, hσ_eq, Matrix.relativeEntropy_isometry_conj Da Db hU]
  have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hker : LinearMap.ker Db.mulVecLin ≤ LinearMap.ker Da.mulVecLin := by
    intro v hv; ext i
    have hvi := congrFun hv i
    simp only [Db, Da, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.zero_apply] at hvi ⊢
    dsimp [a, b] at hvi ⊢
    by_cases hi : (i : ℕ) < k₀
    · simp only [hi, ↓reduceIte, mul_eq_zero] at hvi ⊢
      have hne : Complex.ofReal ((1 - ε) * (k₀ : ℝ)⁻¹) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos h1ε_pos (inv_pos.mpr hk₀_pos)).ne'
      exact Or.inr (hvi.resolve_left hne)
    · simp [hi]
  rw [Matrix.relativeEntropy_of_ker_le hker, cfc_diagonal_real a Real.log,
    cfc_diagonal_real b Real.log]
  have htr : RCLike.re (Da * (Matrix.diagonal (fun i ↦ (Real.log (a i) : ℂ)) -
      Matrix.diagonal (fun i ↦ (Real.log (b i) : ℂ)))).trace = -Real.log (1 - ε) := by
    have hmat : Da * (Matrix.diagonal (fun i ↦ (Real.log (a i) : ℂ)) -
        Matrix.diagonal (fun i ↦ (Real.log (b i) : ℂ))) =
        Matrix.diagonal fun i ↦ ((a i * (Real.log (a i) - Real.log (b i)) : ℝ) : ℂ) := by
      ext i j
      simp only [Da, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; push_cast; ring
      · rfl
    rw [hmat, Matrix.trace_diagonal, map_sum]
    simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
    have hterm (i : Fin d) : a i * (Real.log (a i) - Real.log (b i)) =
        if (i : ℕ) < k₀ then (k₀ : ℝ)⁻¹ * (-Real.log (1 - ε)) else 0 := by
      dsimp [a, b]
      by_cases hi : (i : ℕ) < k₀
      · simp only [hi, ↓reduceIte]
        rw [Real.log_mul h1ε_pos.ne' (inv_pos.mpr hk₀_pos).ne']; ring
      · simp [hi]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, card_filter_lt hkd.le, ← mul_assoc, mul_inv_cancel₀ hk₀_pos.ne', one_mul]
  rw [htr]

private lemma bkm_relEntropy_quadratic_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix)
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let σ := (1 - ε) • A + ε • B
    (Matrix.relativeEntropy A σ).toENNReal ≤
      ENNReal.ofReal (2 * (Matrix.bkmMetric A (A - B)).toReal * ε ^ 2) := by
  intro σ
  have hε_lt1 : ε < 1 := lt_of_le_of_lt hε1 (by norm_num)
  have hσ_dm : σ.IsDensityMatrix := hA.convexComb hB ⟨hε0.le, hε_lt1.le⟩
  have hker_σA : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker A.mulVecLin := fun v hv ↦ by
    have hsub : (σ - (1 - ε) • A).PosSemidef := by
      have heq : σ - (1 - ε) • A = ε • B := by dsimp [σ]; abel
      rw [heq]; exact hB.posSemidef.smul hε0.le
    have hzero := (hA.posSemidef.smul (sub_nonneg.mpr hε_lt1.le)).mulVec_eq_zero_of_posSemidef_sub
      hsub hv
    rw [Matrix.smul_mulVec, smul_eq_zero] at hzero
    exact hzero.resolve_left (sub_ne_zero.mpr hε_lt1.ne')
  rw [hA.posSemidef.relativeEntropy_eq_lintegral_bkmMetric hσ_dm.posSemidef
    (hA.trace.trans hσ_dm.trace.symm) hker_σA, EReal.toENNReal_coe]
  have hdiff : A - σ = (ε : ℂ) • (A - B) := by
    dsimp [σ]; ext i j; simp [Complex.real_smul]; ring
  have hAB_ntop : Matrix.bkmMetric A (A - B) ≠ ⊤ := by
    rw [hA.posSemidef.bkmMetric_ne_top_iff_of_isHermitian (hA.isHermitian.sub hB.isHermitian)]
    intro v hv
    change (A - B) *ᵥ v = 0
    rw [Matrix.sub_mulVec, show A *ᵥ v = 0 from hv, show B *ᵥ v = 0 from hker hv, sub_zero]
  have hbound (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (1 - t) *
          Matrix.bkmMetric (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • A) (A - σ) ≤
        ENNReal.ofReal (2 * (Matrix.bkmMetric A (A - B)).toReal * ε ^ 2) := by
    let τ := ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • A
    have hτ_psd : τ.PosSemidef := by
      simp only [τ, Complex.coe_smul]
      exact (hσ_dm.posSemidef.smul (sub_nonneg.mpr ht.2.le)).add (hA.posSemidef.smul ht.1.le)
    have h2τ : ((2 : ℝ) • τ - A).PosSemidef := by
      have hcA : 0 ≤ 2 * ((1 - t) * (1 - ε) + t) - 1 := by nlinarith [ht.1, ht.2, hε0, hε1]
      have hcB : 0 ≤ 2 * ((1 - t) * ε) := by nlinarith [ht.1, ht.2, hε0]
      have heq : (2 : ℝ) • τ - A =
          (2 * ((1 - t) * (1 - ε) + t) - 1) • A + (2 * ((1 - t) * ε)) • B := by
        dsimp [τ, σ]; ext i j; simp [Complex.real_smul]; ring
      rw [heq]; exact (hA.posSemidef.smul hcA).add (hB.posSemidef.smul hcB)
    have hbkm1 := hA.posSemidef.bkmMetric_le_of_le_smul hτ_psd (by norm_num : (0 : ℝ) < 2) h2τ
      (A - σ)
    have hbkm2 : Matrix.bkmMetric A (A - σ) =
        ENNReal.ofReal (ε ^ 2) * Matrix.bkmMetric A (A - B) := by
      rw [hdiff, Matrix.bkmMetric_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    calc ENNReal.ofReal (1 - t) * Matrix.bkmMetric τ (A - σ)
        ≤ 1 * (ENNReal.ofReal 2 * (ENNReal.ofReal (ε ^ 2) * Matrix.bkmMetric A (A - B))) := by
            gcongr
            · exact ENNReal.ofReal_le_one.mpr (by linarith [ht.1])
            · rwa [← hbkm2]
      _ = ENNReal.ofReal (2 * (Matrix.bkmMetric A (A - B)).toReal * ε ^ 2) := by
            nth_rw 1 [← ENNReal.ofReal_toReal hAB_ntop]
            rw [one_mul, ← ENNReal.ofReal_mul (sq_nonneg ε), ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
  refine (setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hbound)).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- If `N` fails to preserve pure states and `card n ≤ card m`, then `expansionCoeff N = 0`. -/
theorem expansionCoeff_eq_zero_of_not_preserves_pureState
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nontrivial m]
    (N : QuantumChannel m n) (hdim : Fintype.card n ≤ Fintype.card m)
    (hnot : ¬ ∀ ρ : Matrix m m ℂ, ρ.IsPureState → (N ρ).IsPureState) :
    expansionCoeff N = 0 := by
  push Not at hnot
  obtain ⟨ρ₀, hρ₀_pure, hNρ₀_not⟩ := hnot
  obtain ⟨-, φ₀, hφ₀, rfl⟩ := (Matrix.isPureState_iff ρ₀).mp hρ₀_pure
  obtain ⟨φ, hφ0, hφ_onb⟩ := exists_onb_extend_unit_vec hφ₀
  let d := Fintype.card m
  have hd : 2 ≤ d := Fintype.one_lt_card
  let P : ℕ → Matrix m m ℂ := fun k ↦
    ∑ i : Fin d, if (i : ℕ) < k then Matrix.vecMulVec (φ i) (star (φ i)) else 0
  have hP_psd (k : ℕ) : (P k).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ ↦ by
      split_ifs; exacts [Matrix.posSemidef_vecMulVec_self_star _, Matrix.PosSemidef.zero]
  have hP_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : (P k₂ - P k₁).PosSemidef := by
    have hdiff : P k₂ - P k₁ = ∑ i : Fin d,
        if k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k₂ then Matrix.vecMulVec (φ i) (star (φ i)) else 0 := by
      dsimp [P]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : (i : ℕ) < k₁ <;> by_cases h2 : (i : ℕ) < k₂
      · simp [h1, h2, Nat.not_le_of_gt h1]
      · omega
      · simp [h1, h2, Nat.le_of_not_lt h1]
      · simp [h1, h2]
    rw [hdiff]
    exact Matrix.posSemidef_sum _ fun i _ ↦ by
      split_ifs; exacts [Matrix.posSemidef_vecMulVec_self_star _, Matrix.PosSemidef.zero]
  have hP1 : P 1 = Matrix.vecMulVec φ₀ (star φ₀) := by
    dsimp [P]
    rw [Finset.sum_eq_single ⟨0, Fintype.card_pos⟩ (fun i _ hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (Nat.lt_one_iff.mp h)) hi) (by simp),
      ite_eq_left_iff.mpr fun h ↦ absurd Nat.zero_lt_one h, hφ0]
  let f : ℕ → ℕ := fun k ↦ Module.finrank ℂ (LinearMap.range (N (P k)).mulVecLin)
  have hf1 : 2 ≤ f 1 := by
    have hdm : (N (P 1)).IsDensityMatrix := N.map_isDensityMatrix (hP1 ▸ hρ₀_pure.isDensityMatrix)
    have hne1 : f 1 ≠ 1 := fun h1 ↦ hNρ₀_not (by
      rw [← hP1]; exact (Matrix.isPureState_iff_finrank_range_eq_one hdm).mpr h1)
    have hne0 : f 1 ≠ 0 := fun h0 ↦ by
      have hbot : LinearMap.range (N (P 1)).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hzero : N (P 1) = 0 := matrix_eq_of_mulVec_eq fun x ↦ by
        have hx : (N (P 1)).mulVecLin x ∈ LinearMap.range (N (P 1)).mulVecLin := ⟨x, rfl⟩
        rw [hbot, Submodule.mem_bot] at hx; simpa using hx
      have htr := hdm.trace
      rw [hzero, Matrix.trace_zero] at htr; exact zero_ne_one htr
    omega
  have hker_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
      LinearMap.ker (N (P k₂)).mulVecLin ≤ LinearMap.ker (N (P k₁)).mulVecLin := fun v hv ↦ by
    have hsub : (N (P k₂) - N (P k₁)).PosSemidef := by
      rw [← N.map_sub]; exact N.map_posSemidef (hP_mono hk)
    exact (N.map_posSemidef (hP_psd k₁)).mulVec_eq_zero_of_posSemidef_sub hsub hv
  have hf_mono (k : ℕ) : f k ≤ f (k + 1) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N (P k)).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (N (P (k + 1))).mulVecLin
    have hker_le := Submodule.finrank_mono (hker_mono (Nat.le_succ k))
    dsimp [f] at *; omega
  have hfd : f d ≤ d := by
    calc f d ≤ Module.finrank ℂ (n → ℂ) := Submodule.finrank_le _
      _ = Fintype.card n := Module.finrank_pi ℂ
      _ ≤ d := hdim
  obtain ⟨k₀, hk₀1, hk₀d, hfeq⟩ := pigeonhole_mono_rank hd f hf1 hf_mono hfd
  have hker_eq : LinearMap.ker (N (P (k₀ + 1))).mulVecLin =
      LinearMap.ker (N (P k₀)).mulVecLin := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N (P k₀)).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (N (P (k₀ + 1))).mulVecLin
    dsimp [f] at hfeq
    exact Submodule.eq_of_le_of_finrank_eq (hker_mono (Nat.le_succ k₀)) (by omega)
  let ψ : m → ℂ := φ ⟨k₀, hk₀d⟩
  let Q : Matrix m m ℂ := Matrix.vecMulVec ψ (star ψ)
  have hP_succ : P (k₀ + 1) = P k₀ + Q := by
    dsimp [P, Q, ψ]
    have hQsum : ∑ i : Fin d,
        (if i = (⟨k₀, hk₀d⟩ : Fin d) then Matrix.vecMulVec (φ i) (star (φ i)) else 0) =
        Matrix.vecMulVec (φ ⟨k₀, hk₀d⟩) (star (φ ⟨k₀, hk₀d⟩)) := by
      rw [Finset.sum_eq_single (⟨k₀, hk₀d⟩ : Fin d) (fun i _ hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hi) (by simp),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [← hQsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) = k₀
    · have hif : i = ⟨k₀, hk₀d⟩ := Fin.ext hi
      subst hif; simp
    · have hiff : (i : ℕ) < k₀ + 1 ↔ (i : ℕ) < k₀ := by omega
      have hne : i ≠ ⟨k₀, hk₀d⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [hiff, hne]
  have hQ_pure : Q.IsPureState := Matrix.isPureState_vecMulVec (by
    simpa [ψ] using hφ_onb ⟨k₀, hk₀d⟩ ⟨k₀, hk₀d⟩)
  have hP_tr : (P k₀).trace = (k₀ : ℂ) := by
    dsimp [P]; rw [Matrix.trace_sum]
    have htr_i (i : Fin d) :
        (if (i : ℕ) < k₀ then Matrix.vecMulVec (φ i) (star (φ i)) else 0).trace =
          if (i : ℕ) < k₀ then (1 : ℂ) else 0 := by
      split_ifs with hi
      · exact (Matrix.isPureState_vecMulVec (by simpa using hφ_onb i i)).isDensityMatrix.trace
      · simp
    simp_rw [htr_i, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_filter_lt hk₀d.le]
  let ρ : Matrix m m ℂ := (k₀ : ℝ)⁻¹ • P k₀
  have hρ_dm : ρ.IsDensityMatrix := by
    have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀1
    refine Matrix.isDensityMatrix_iff.mpr ⟨(hP_psd k₀).smul (inv_nonneg.mpr hk₀_pos.le), ?_⟩
    rw [Matrix.trace_smul, hP_tr, Complex.real_smul]
    norm_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hker_NQ : LinearMap.ker (N ρ).mulVecLin ≤ LinearMap.ker (N Q).mulVecLin := by
    have hker_ρ : LinearMap.ker (N ρ).mulVecLin = LinearMap.ker (N (P k₀)).mulVecLin := by
      have hk0 : k₀ ≠ 0 := by omega
      ext v; simp [ρ, N.map_smul_real, hk0]
    rw [hker_ρ, ← hker_eq]
    intro v hv
    have hsub : (N (P (k₀ + 1)) - N Q).PosSemidef := by
      rw [hP_succ, N.map_add, add_sub_cancel_right]; exact N.map_posSemidef (hP_psd k₀)
    exact (N.map_posSemidef hQ_pure.isDensityMatrix.posSemidef).mulVec_eq_zero_of_posSemidef_sub
      hsub hv
  have hρQ_mul : ρ * Q = 0 := by
    rw [Matrix.smul_mul]
    suffices h : P k₀ * Q = 0 by rw [h, smul_zero]
    dsimp [P, Q, ψ]; rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · have hne : i ≠ ⟨k₀, hk₀d⟩ := fun h ↦ by
        have hv : (i : ℕ) = k₀ := congrArg Fin.val h; omega
      ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      have hsum0 : ∑ c : m, φ i a * star (φ i c) * (φ ⟨k₀, hk₀d⟩ c * star (φ ⟨k₀, hk₀d⟩ b)) =
          φ i a * (star (φ i) ⬝ᵥ φ ⟨k₀, hk₀d⟩) * star (φ ⟨k₀, hk₀d⟩ b) := by
        rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ by simp only [Pi.star_apply]; ring
      rw [hsum0, hφ_onb i ⟨k₀, hk₀d⟩, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        mul_zero, zero_mul]
    · simp
  have hρ_ne_Q : ρ ≠ Q := fun heq ↦ by
    have h1 := hQ_pure.mul_self; nth_rw 1 [← heq] at h1; rw [hρQ_mul] at h1
    have htr := hQ_pure.isDensityMatrix.trace; rw [← h1, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  let C₀ : ℝ := 2 * (Matrix.bkmMetric (N ρ) (N ρ - N Q)).toReal
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hbound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
      expansionCoeff N ≤ ENNReal.ofReal (C₀ * ε) := by
    have hε_lt1 : ε < 1 := lt_of_le_of_lt hε1 (by norm_num)
    let σ := (1 - ε) • ρ + ε • Q
    have hσ_dm : σ.IsDensityMatrix := hρ_dm.convexComb hQ_pure.isDensityMatrix ⟨hε0.le, hε_lt1.le⟩
    have hρ_ne_σ : ρ ≠ σ := fun heq ↦ by
      have h1 : σ - ρ = ε • (Q - ρ) := by dsimp [σ]; ext i j; simp [Complex.real_smul]; ring
      rw [sub_eq_zero.mpr heq.symm, eq_comm, smul_eq_zero] at h1
      exact hρ_ne_Q (sub_eq_zero.mp (h1.resolve_left hε0.ne')).symm
    have hker_σρ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := fun v hv ↦ by
      have hsub : (σ - (1 - ε) • ρ).PosSemidef := by
        rw [show σ - (1 - ε) • ρ = ε • Q by dsimp [σ]; abel]
        exact hQ_pure.isDensityMatrix.posSemidef.smul hε0.le
      have hzero :=
        (hρ_dm.posSemidef.smul (sub_nonneg.mpr hε_lt1.le)).mulVec_eq_zero_of_posSemidef_sub
          hsub hv
      rw [Matrix.smul_mulVec, smul_eq_zero] at hzero
      exact hzero.resolve_left (sub_ne_zero.mpr hε_lt1.ne')
    have hrel_in : Matrix.relativeEntropy ρ σ = ((-Real.log (1 - ε) : ℝ) : EReal) :=
      relativeEntropy_diag_pair hk₀1 hk₀d φ hφ_onb hε_lt1
    have htop : ¬ (Matrix.relativeEntropy (N ρ) (N σ) = ⊤ ∧
        Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ) = ⊤) :=
      fun ⟨_, h2⟩ ↦ by simp [QuantumChannel.id_apply, hrel_in] at h2
    have hmem : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
        (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal ∈
          relRatioSet N (QuantumChannel.id m) := by
      rw [relRatioSet_def]
      exact ⟨ρ, σ, hρ_dm, hσ_dm, hρ_ne_σ, hker_σρ,
        Or.inl (by rw [QuantumChannel.id_apply, QuantumChannel.id_apply]; exact hρ_ne_σ),
        htop, rfl⟩
    have hnum_le : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal ≤
        ENNReal.ofReal (C₀ * ε ^ 2) := by
      have hNσ : N σ = (1 - ε) • N ρ + ε • N Q := by
        dsimp [σ]; rw [N.map_add, N.map_smul_real (1 - ε) ρ, N.map_smul_real ε Q]
      rw [hNσ]
      exact bkm_relEntropy_quadratic_bound (N.map_isDensityMatrix hρ_dm)
        (N.map_isDensityMatrix hQ_pure.isDensityMatrix) hker_NQ hε0 hε1
    have hden_ge : ENNReal.ofReal ε ≤
        (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal := by
      have hlog_nn : 0 ≤ -Real.log (1 - ε) := hε0.le.trans (neg_log_one_sub_ge hε_lt1)
      rw [QuantumChannel.id_apply, QuantumChannel.id_apply, hrel_in,
        ← max_eq_left hlog_nn, ← EReal.coe_ennreal_ofReal, EReal.toENNReal_coe]
      exact ENNReal.ofReal_le_ofReal (neg_log_one_sub_ge hε_lt1)
    have hrat_le : (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
        (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal ≤
        ENNReal.ofReal (C₀ * ε) := by
      calc (Matrix.relativeEntropy (N ρ) (N σ)).toENNReal /
            (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal
          ≤ ENNReal.ofReal (C₀ * ε ^ 2) / ENNReal.ofReal ε := by gcongr
        _ = ENNReal.ofReal (C₀ * ε) := by
            rw [show C₀ * ε ^ 2 = (C₀ * ε) * ε by ring, ENNReal.ofReal_mul (mul_nonneg hC₀_nn
              hε0.le), ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hε0).ne'
              ENNReal.ofReal_lt_top.ne]
    rw [expansionCoeff_def, relExpansionCoeff_def]
    exact (sInf_le hmem).trans hrat_le
  by_contra hne0
  have hntop : expansionCoeff N ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (expansionCoeff_le_one N) (by simp))
  have hpos : 0 < (expansionCoeff N).toReal := ENNReal.toReal_pos hne0 hntop
  let δ : ℝ := (expansionCoeff N).toReal / 2
  have hδ : 0 < δ := div_pos hpos (by norm_num)
  let ε : ℝ := min (1 / 2) (δ / (C₀ + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hCε : C₀ * ε ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀_nn).trans ?_
    rw [← mul_div_assoc]; exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [hC₀_nn, hδ.le])
  have hlt : ENNReal.ofReal (C₀ * ε) < expansionCoeff N := by
    calc ENNReal.ofReal (C₀ * ε) < ENNReal.ofReal (expansionCoeff N).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by dsimp [δ] at hCε; linarith)
      _ = expansionCoeff N := ENNReal.ofReal_toReal hntop
  exact absurd (hbound ε hε0 (min_le_left _ _)) (not_le_of_gt hlt)

/-- **Theorem 3.1** (`Final.tex:326-335`) & **Theorem 1.1**
(`Final.tex:170-179`), equality-to-`1` characterization: for a quantum channel `N` with
`Fintype.card n ≤ Fintype.card m` and `[Nontrivial m]`, `expansionCoeff N = 1` iff `N` is a
unitary equivalence `X ↦ V * X * Vᴴ` (forcing `Fintype.card m = Fintype.card n`). -/
theorem expansionCoeff_eq_one_iff_isUnitary
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nontrivial m]
    (N : QuantumChannel m n) (hdim : Fintype.card n ≤ Fintype.card m) :
    expansionCoeff N = 1 ↔
      Fintype.card m = Fintype.card n ∧
        ∃ V : Matrix n m ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ X, N X = V * X * Vᴴ := by
  constructor
  · intro h1
    by_cases hpure : ∀ ρ : Matrix m m ℂ, ρ.IsPureState → (N ρ).IsPureState
    · rcases isIsometry_or_replacer_of_preserves_pureState N hpure with
          ⟨V, hV, rfl⟩ | ⟨φ, hφ, rfl⟩
      · have hVV := isometry_isUnitary_of_card_le hdim hV
        exact ⟨card_eq_of_isUnitary hV hVV, V, hV, hVV,
          fun X ↦ QuantumChannel.ofIsometry_apply V hV X⟩
      · rw [expansionCoeff_replacer] at h1; exact absurd h1 zero_ne_one
    · rw [expansionCoeff_eq_zero_of_not_preserves_pureState N hdim hpure] at h1
      exact absurd h1 zero_ne_one
  · rintro ⟨-, V, hV, -, hN⟩
    have hNeq : N = QuantumChannel.ofIsometry V hV :=
      QuantumChannel.ext fun X ↦ (hN X).trans (QuantumChannel.ofIsometry_apply V hV X).symm
    rw [hNeq]; exact expansionCoeff_ofIsometry V hV

/-- **Theorem 3.1** (`Final.tex:326-335`), vanishing
characterization: for a quantum channel `N` with `Fintype.card n ≤ Fintype.card m` and
`[Nontrivial m]`, `expansionCoeff N = 0` iff `N` is not a unitary equivalence. -/
theorem expansionCoeff_eq_zero_iff_not_isUnitary
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nontrivial m]
    (N : QuantumChannel m n) (hdim : Fintype.card n ≤ Fintype.card m) :
    expansionCoeff N = 0 ↔
      ¬ (Fintype.card m = Fintype.card n ∧
        ∃ V : Matrix n m ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ X, N X = V * X * Vᴴ) := by
  refine ⟨fun h0 hU ↦
    one_ne_zero (((expansionCoeff_eq_one_iff_isUnitary N hdim).mpr hU).symm.trans h0), ?_⟩
  intro hnotU
  by_cases hpure : ∀ ρ : Matrix m m ℂ, ρ.IsPureState → (N ρ).IsPureState
  · rcases isIsometry_or_replacer_of_preserves_pureState N hpure with
        ⟨V, hV, rfl⟩ | ⟨φ, hφ, rfl⟩
    · have hVV := isometry_isUnitary_of_card_le hdim hV
      exact absurd ⟨card_eq_of_isUnitary hV hVV, V, hV, hVV,
        fun X ↦ QuantumChannel.ofIsometry_apply V hV X⟩ hnotU
    · exact expansionCoeff_replacer φ hφ.isDensityMatrix
  · exact expansionCoeff_eq_zero_of_not_preserves_pureState N hdim hpure

/-- **Theorem 3.1** (`Final.tex:326-335`) & **Theorem 1.1** (`Final.tex:170-179`),
dichotomy form: for any channel `N : QuantumChannel m n` with `Fintype.card n ≤ Fintype.card m`
and `[Nontrivial m]`, either `N` is unitary with `Fintype.card m = Fintype.card n` and
`expansionCoeff N = 1`, or else `expansionCoeff N = 0`. -/
theorem expansionCoeff_impossibility_cases
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nontrivial m]
    (N : QuantumChannel m n) (hdim : Fintype.card n ≤ Fintype.card m) :
    (Fintype.card m = Fintype.card n ∧
        (∃ V : Matrix n m ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ X, N X = V * X * Vᴴ) ∧
        expansionCoeff N = 1) ∨
      (¬ (Fintype.card m = Fintype.card n ∧
          ∃ V : Matrix n m ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ X, N X = V * X * Vᴴ) ∧
        expansionCoeff N = 0) := by
  by_cases hU : Fintype.card m = Fintype.card n ∧
      ∃ V : Matrix n m ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ X, N X = V * X * Vᴴ
  · exact Or.inl ⟨hU.1, hU.2, (expansionCoeff_eq_one_iff_isUnitary N hdim).mpr hU⟩
  · exact Or.inr ⟨hU, (expansionCoeff_eq_zero_iff_not_isUnitary N hdim).mpr hU⟩

/-- Square-dimension specialization of **Theorem 3.1** for `N : QuantumChannel m m`:
`expansionCoeff N = 1` iff `N = QuantumChannel.ofUnitary U` for some `U ∈ U(m)`. -/
theorem expansionCoeff_eq_one_iff_exists_ofUnitary
    {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m] (N : QuantumChannel m m) :
    expansionCoeff N = 1 ↔ ∃ U : Matrix.unitaryGroup m ℂ, N = QuantumChannel.ofUnitary U := by
  rw [expansionCoeff_eq_one_iff_isUnitary N le_rfl]
  constructor
  · rintro ⟨-, V, -, hV2, hN⟩
    have hV_mem : V ∈ Matrix.unitaryGroup m ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hV2)
    exact ⟨⟨V, hV_mem⟩, QuantumChannel.ext fun X ↦
      (hN X).trans (QuantumChannel.ofUnitary_apply ⟨V, hV_mem⟩ X).symm⟩
  · rintro ⟨U, rfl⟩
    refine ⟨rfl, (U : Matrix m m ℂ), ?_, ?_, fun X ↦ QuantumChannel.ofUnitary_apply U X⟩
    · simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    · simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

/-- Square-dimension specialization of **Theorem 3.1** for `N : QuantumChannel m m`:
`expansionCoeff N = 0` iff `N` is not a unitary channel. -/
theorem expansionCoeff_eq_zero_iff_not_exists_ofUnitary
    {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m] (N : QuantumChannel m m) :
    expansionCoeff N = 0 ↔ ¬ ∃ U : Matrix.unitaryGroup m ℂ, N = QuantumChannel.ofUnitary U := by
  refine ⟨fun h0 hU ↦
    one_ne_zero (((expansionCoeff_eq_one_iff_exists_ofUnitary N).mpr hU).symm.trans h0), ?_⟩
  intro hnotU
  refine (expansionCoeff_eq_zero_iff_not_isUnitary N le_rfl).mpr ?_
  rintro ⟨-, V, -, hV2, hN⟩
  have hV_mem : V ∈ Matrix.unitaryGroup m ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hV2)
  exact hnotU ⟨⟨V, hV_mem⟩, QuantumChannel.ext fun X ↦
    (hN X).trans (QuantumChannel.ofUnitary_apply ⟨V, hV_mem⟩ X).symm⟩

end Impossibility

/-! ### Erasure Channel Counterexample and Non-Vacuity Witnesses -/

section ErasureAndWitnesses

private lemma someIso_apply (m : Type*) [DecidableEq m] (o : Option m) (j : m) :
    someIso m o j = if o = some j then 1 else 0 := rfl

private lemma someIso_conj_apply {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) (x y : Option m) :
    (someIso m * X * (someIso m)ᴴ) x y =
      Option.elim x 0 fun i ↦ Option.elim y 0 fun j ↦ X i j := by
  cases x <;> cases y <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, someIso_apply]

private def erasureBlockIso (m : Type*) [DecidableEq m] :
    Matrix (Fin 2 × Option m) (Option m) ℂ :=
  Matrix.of fun p o ↦
    if o = none then (if p = ((1 : Fin 2), (none : Option m)) then 1 else 0)
    else (if p = ((0 : Fin 2), o) then 1 else 0)

private lemma erasureBlockIso_conjTranspose_mul_self (m : Type*) [Fintype m] [DecidableEq m] :
    (erasureBlockIso m)ᴴ * erasureBlockIso m = 1 := by
  ext o₁ o₂
  simp only [erasureBlockIso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  cases o₁ <;> cases o₂
  · rw [Finset.sum_eq_single ((1 : Fin 2), (none : Option m))
      (fun p _ hp ↦ by simp [hp]) (by simp)]; simp
  · exact Finset.sum_eq_zero fun p _ ↦ by
      by_cases hp : p = ((1 : Fin 2), (none : Option m)) <;> simp [hp]
  · exact Finset.sum_eq_zero fun p _ ↦ by
      by_cases hp : p = ((1 : Fin 2), (none : Option m)) <;> simp [hp]
  · rename_i a b
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single ((0 : Fin 2), some a) (fun p _ hp ↦ by simp [hp]) (by simp)]; simp
    · simp only [Option.some.injEq, hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : p = ((0 : Fin 2), some a) <;> simp [hp, hab]

private lemma erasureBlockIso_mul_apply {m α : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix (Option m) α ℂ) (a : Fin 2) (o : Option m) (r : α) :
    (erasureBlockIso m * M) (a, o) r =
      if a = 0 then Option.elim o 0 fun i ↦ M (some i) r
      else Option.elim o (M none r) fun _ ↦ 0 := by
  simp only [Matrix.mul_apply, erasureBlockIso, Matrix.of_apply]
  fin_cases a <;> cases o <;> dsimp
  · exact Finset.sum_eq_zero fun q _ ↦ by cases q <;> simp
  · rename_i i
    rw [Finset.sum_eq_single (some i)
      (fun q _ hq ↦ by cases q with | none => simp | some k => simp [hq.symm]) (by simp)]; simp
  · rw [Finset.sum_eq_single (none : Option m)
      (fun q _ hq ↦ by cases q with | none => exact absurd rfl hq | some k => simp) (by simp)]; simp
  · exact Finset.sum_eq_zero fun q _ ↦ by cases q <;> simp

private lemma mul_erasureBlockIso_conjTranspose_apply {m α : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix α (Option m) ℂ) (x : α) (b : Fin 2) (o : Option m) :
    (M * (erasureBlockIso m)ᴴ) x (b, o) =
      if b = 0 then Option.elim o 0 fun j ↦ M x (some j)
      else Option.elim o (M x none) fun _ ↦ 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, erasureBlockIso, Matrix.of_apply]
  fin_cases b <;> cases o <;> dsimp
  · exact Finset.sum_eq_zero fun q _ ↦ by cases q <;> simp
  · rename_i j
    rw [Finset.sum_eq_single (some j)
      (fun q _ hq ↦ by cases q with | none => simp | some k => simp [hq.symm]) (by simp)]; simp
  · rw [Finset.sum_eq_single (none : Option m)
      (fun q _ hq ↦ by cases q with | none => exact absurd rfl hq | some k => simp) (by simp)]; simp
  · exact Finset.sum_eq_zero fun q _ ↦ by cases q <;> simp

private lemma erasureBlockIso_conj_someIso {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) :
    erasureBlockIso m * (someIso m * X * (someIso m)ᴴ) * (erasureBlockIso m)ᴴ =
      Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ (someIso m * X * (someIso m)ᴴ) := by
  ext ⟨a, o₁⟩ ⟨b, o₂⟩
  simp only [mul_erasureBlockIso_conjTranspose_apply, erasureBlockIso_mul_apply,
    someIso_conj_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  fin_cases a <;> fin_cases b <;> cases o₁ <;> cases o₂ <;> simp

private lemma erasureBlockIso_conj_single_none {m : Type*} [Fintype m] [DecidableEq m] :
    erasureBlockIso m * Matrix.single (none : Option m) (none : Option m) (1 : ℂ) *
        (erasureBlockIso m)ᴴ =
      Matrix.single (1 : Fin 2) 1 (1 : ℂ) ⊗ₖ
        Matrix.single (none : Option m) (none : Option m) (1 : ℂ) := by
  ext ⟨a, o₁⟩ ⟨b, o₂⟩
  simp only [mul_erasureBlockIso_conjTranspose_apply, erasureBlockIso_mul_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply]
  fin_cases a <;> fin_cases b <;> cases o₁ <;> cases o₂ <;> simp

/-- Exact relative entropy identity for the $d$-to-$(d+1)$ erasure channel (`Final.tex:339`):
$D(\mathcal{E}_\nu(\rho) \| \mathcal{E}_\nu(\sigma)) = (1 - \nu) D(\rho \| \sigma)$. -/
theorem relativeEntropy_erasureChannel {m : Type*} [Fintype m] [DecidableEq m]
    {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Matrix.relativeEntropy (erasureChannel m ν hν ρ) (erasureChannel m ν hν σ) =
      ((1 - ν : ℝ) : EReal) * Matrix.relativeEntropy ρ σ := by
  let W := erasureBlockIso m
  have hW : Wᴴ * W = 1 := erasureBlockIso_conjTranspose_mul_self m
  have h_conj (τ : Matrix m m ℂ) (hτ : τ.IsDensityMatrix) :
      W * erasureChannel m ν hν τ * Wᴴ =
        (1 - ν) • (Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ (someIso m * τ * (someIso m)ᴴ)) +
          (1 - (1 - ν)) • (Matrix.single (1 : Fin 2) 1 (1 : ℂ) ⊗ₖ
            Matrix.single (none : Option m) none (1 : ℂ)) := by
    rw [erasureChannel_apply, hτ.trace, one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, erasureBlockIso_conj_someIso (m := m),
      erasureBlockIso_conj_single_none (m := m), sub_sub_cancel]
  have hsome_dm (τ : Matrix m m ℂ) (hτ : τ.IsDensityMatrix) :
      (someIso m * τ * (someIso m)ᴴ).IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨hτ.posSemidef.mul_mul_conjTranspose_same _, ?_⟩
    rw [Matrix.trace_mul_cycle, someIso_conjTranspose_mul_self, Matrix.one_mul, hτ.trace]
  rw [← Matrix.relativeEntropy_isometry_conj (erasureChannel m ν hν ρ) (erasureChannel m ν hν σ) hW,
    h_conj ρ hρ, h_conj σ hσ, Matrix.relativeEntropy_blockDiag_convexComb
      (hsome_dm ρ hρ) (hsome_dm σ hσ) (isPureState_single_none m) (isPureState_single_none m)
      (mem_Icc_one_sub hν),
    Matrix.relativeEntropy_isometry_conj ρ σ (someIso_conjTranspose_mul_self m),
    Matrix.relativeEntropy_self, mul_zero, add_zero]

/-- Exact expansion coefficient of the erasure channel (`Final.tex:338-340`):
$\widecheck{\eta}_{\mathcal{E}_\nu} = 1 - \nu$. -/
theorem expansionCoeff_erasureChannel {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m]
    {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    expansionCoeff (erasureChannel m ν hν) = ENNReal.ofReal (1 - ν) := by
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  have hle : ENNReal.ofReal (1 - ν) ≤ expansionCoeff (erasureChannel m ν hν) := by
    rw [expansionCoeff_def]; refine le_relExpansionCoeff_of_forall _ _ h1ν fun ρ σ hρ hσ _ ↦ ?_
    rw [QuantumChannel.id_apply, QuantumChannel.id_apply, relativeEntropy_erasureChannel hν hρ hσ,
      EReal.coe_ennreal_ofReal, max_eq_left h1ν]
  refine le_antisymm ?_ hle
  obtain ⟨ρ, σ, hρ, hσ, hne, hker⟩ := exists_distinct_density_pair_ker_le m
  have hD_pos : (Matrix.relativeEntropy ρ σ).toENNReal ≠ 0 := fun h0 ↦ (lt_irrefl (0 : EReal))
    (lt_of_lt_of_le (hρ.relativeEntropy_pos_of_ne hσ hne) (EReal.toENNReal_eq_zero_iff.mp h0))
  have hD_ntop : (Matrix.relativeEntropy ρ σ).toENNReal ≠ ⊤ := fun htop ↦
    Matrix.relativeEntropy_eq_top_iff.mp
      (by cases h : Matrix.relativeEntropy ρ σ <;> simp [h] at htop ⊢) hker
  have htop : ¬ (Matrix.relativeEntropy (erasureChannel m ν hν ρ) (erasureChannel m ν hν σ) = ⊤ ∧
      Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ) = ⊤) := fun ⟨_, h2⟩ ↦
    Matrix.relativeEntropy_eq_top_iff.mp
      (by rw [QuantumChannel.id_apply, QuantumChannel.id_apply] at h2; exact h2) hker
  have hmem : (Matrix.relativeEntropy (erasureChannel m ν hν ρ)
        (erasureChannel m ν hν σ)).toENNReal /
      (Matrix.relativeEntropy (QuantumChannel.id m ρ) (QuantumChannel.id m σ)).toENNReal ∈
        relRatioSet (erasureChannel m ν hν) (QuantumChannel.id m) := by
    rw [relRatioSet_def]
    exact ⟨ρ, σ, hρ, hσ, hne, hker,
      Or.inl (by rw [QuantumChannel.id_apply, QuantumChannel.id_apply]; exact hne), htop, rfl⟩
  rw [expansionCoeff_def, relExpansionCoeff_def]
  refine (sInf_le hmem).trans_eq ?_
  rw [QuantumChannel.id_apply, QuantumChannel.id_apply, relativeEntropy_erasureChannel hν hρ hσ,
    show ((1 - ν : ℝ) : EReal) = ((ENNReal.ofReal (1 - ν) : ℝ≥0∞) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left h1ν]]
  nth_rw 1 [← EReal.coe_toENNReal (hρ.relativeEntropy_pos_of_ne hσ hne).le]
  rw [← EReal.coe_ennreal_mul, EReal.toENNReal_coe, ENNReal.mul_div_cancel_right hD_pos hD_ntop]

/-- Strict positivity of the erasure channel expansion coefficient for $\nu \in [0, 1)$. -/
theorem expansionCoeff_erasureChannel_pos {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m]
    {ν : ℝ} (hν : ν ∈ Set.Ico (0 : ℝ) 1) :
    0 < expansionCoeff (erasureChannel m ν ⟨hν.1, hν.2.le⟩) := by
  rw [expansionCoeff_erasureChannel ⟨hν.1, hν.2.le⟩]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hν.2)

/-- Non-vacuity witness: the qubit identity channel has expansion coefficient `1`. -/
theorem expansionCoeff_id_fin_two : expansionCoeff (QuantumChannel.id (Fin 2)) = 1 := by
  rw [show QuantumChannel.id (Fin 2) = QuantumChannel.ofUnitary 1 from by ext X i j; simp]
  exact expansionCoeff_ofUnitary 1

/-- Non-vacuity witness: the maximally mixed qubit replacer channel has expansion coefficient `0`.
-/
theorem expansionCoeff_replacer_fin_two :
    expansionCoeff (QuantumChannel.replacer (m := Fin 2)
      ((1 / 2 : ℝ) • 1) Matrix.isDensityMatrix_maxMixed_fin_two) = 0 :=
  expansionCoeff_replacer _ _

/-- Non-vacuity witness: the qubit depolarizing channel $\mathcal{D}_{1/2}$ is not unitary and
has expansion coefficient `0`. -/
theorem expansionCoeff_depolarizing_fin_two :
    expansionCoeff (depolarizingChannel (Fin 2) (1 / 2) (by norm_num)) = 0 := by
  refine (expansionCoeff_eq_zero_iff_not_exists_ofUnitary _).mpr ?_
  rintro ⟨U, hU⟩
  have hpure : (depolarizingChannel (Fin 2) (1 / 2) (by norm_num)
      (Matrix.single (0 : Fin 2) 0 1)).IsPureState := by
    rw [hU, QuantumChannel.ofUnitary_apply]
    exact Matrix.isPureState_single_fin_two.unitary_conj U.2
  have hsq := congrFun (congrFun hpure.mul_self 0) 0
  simp [depolarizingChannel_apply, Matrix.mul_apply, Fin.sum_univ_two] at hsq
  norm_num at hsq

/-- Non-vacuity witness: the qubit-to-qutrit erasure channel $\mathcal{E}_{1/2}$ strictly
exceeds the input dimension (`Fintype.card (Fin 2) < Fintype.card (Option (Fin 2))`) and has
strictly positive expansion coefficient `ENNReal.ofReal (1 / 2)`. -/
theorem expansionCoeff_erasure_fin_two :
    Fintype.card (Fin 2) < Fintype.card (Option (Fin 2)) ∧
      expansionCoeff (erasureChannel (Fin 2) (1 / 2) (by norm_num)) = ENNReal.ofReal (1 / 2) ∧
      0 < expansionCoeff (erasureChannel (Fin 2) (1 / 2) (by norm_num)) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [expansionCoeff_erasureChannel (m := Fin 2) (ν := 1 / 2) (by norm_num)]; norm_num
  · exact expansionCoeff_erasureChannel_pos (m := Fin 2) (ν := 1 / 2) ⟨by norm_num, by norm_num⟩

end ErasureAndWitnesses

end Papers.arxiv_2411_19890

end
