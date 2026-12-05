module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03633.Assumption

import CslibFrontier.Computability.Circuit.FullArithmetic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1): Full-Row-Rank Product Closeness and CRHF Construction

Formalizes the full-row-rank matrix product statistical distance bound
(`dist_uniform_matrix_mul_le`,
`5-CRHF.tex:76`), the `CRHFParams` parameter bundle, and `crhfConstruction` (`fig:CRHF`,
`5-CRHF.tex:33-51`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix Cslib.Probability.PMF

namespace Papers.arxiv_2402_03633

/-! ### Full-Row-Rank Matrix Product Statistical Closeness (`5-CRHF.tex:76`) -/

/-- When a matrix `H' : Matrix (Fin ℓ) (Fin r) F` over a finite field `F` has trivial left kernel
(`∀ v ≠ 0, v ᵥ* H' ≠ 0`), left multiplication `T ↦ H' * T` pushes forward the uniform distribution
on `r × n` matrices to the exact uniform distribution on `ℓ × n` matrices. -/
theorem map_uniform_matrix_mul_of_left_injective
    {F : Type*} [Field F] [Fintype F] {ℓ r n : ℕ}
    (H' : Matrix (Fin ℓ) (Fin r) F) (hinj : ∀ v : Fin ℓ → F, v ≠ 0 → v ᵥ* H' ≠ 0) :
    (PMF.uniformOfFintype (Matrix (Fin r) (Fin n) F)).map (fun T ↦ H' * T) =
      PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin n) F) := by
  classical
  have hkerT : LinearMap.ker H'ᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    apply hinj v hne
    simpa [Matrix.mulVec_transpose] using LinearMap.mem_ker.mp hv
  have hrank : H'.rank = ℓ := by
    have hnull := LinearMap.finrank_range_add_finrank_ker H'ᵀ.mulVecLin
    rw [hkerT, finrank_bot, add_zero, Module.finrank_fin_fun] at hnull
    change H'ᵀ.rank = ℓ at hnull
    rwa [Matrix.rank_transpose] at hnull
  have hrange_top : LinearMap.range H'.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      change H'.rank = _
      rw [hrank, Module.finrank_fin_fun])
  have hsurj_col : Function.Surjective H'.mulVecLin := LinearMap.range_eq_top.mp hrange_top
  let L : Matrix (Fin r) (Fin n) F →ₗ[F] Matrix (Fin ℓ) (Fin n) F :=
    { toFun := fun T ↦ H' * T
      map_add' := fun T₁ T₂ ↦ Matrix.mul_add H' T₁ T₂
      map_smul' := fun c T ↦ by simp [Matrix.mul_smul] }
  let _ := Fintype.ofFinite (LinearMap.ker L)
  have hsurj_L : Function.Surjective L := by
    intro Y
    choose cols hcols using fun j : Fin n ↦ hsurj_col (fun i ↦ Y i j)
    refine ⟨Matrix.of fun k j ↦ cols j k, ?_⟩
    ext i j
    exact congrFun (hcols j) i
  ext Y
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  obtain ⟨T₀, hT₀⟩ := hsurj_L Y
  have hfiber :
      (Finset.univ.filter fun T : Matrix (Fin r) (Fin n) F ↦ Y = L T).card =
        Fintype.card (LinearMap.ker L) := by
    let fibEquiv : {K // K ∈ LinearMap.ker L} ≃
        {T : Matrix (Fin r) (Fin n) F // T ∈ Finset.univ.filter fun T ↦ Y = L T} :=
      { toFun := fun ⟨K, hK⟩ ↦
          ⟨T₀ + K, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [map_add, LinearMap.mem_ker.mp hK, add_zero, hT₀]⟩
        invFun := fun ⟨T, hT⟩ ↦
          ⟨T - T₀, by
            rw [LinearMap.mem_ker, map_sub, ← (Finset.mem_filter.mp hT).2, hT₀, sub_self]⟩
        left_inv := fun ⟨K, _⟩ ↦ by apply Subtype.ext; simp
        right_inv := fun ⟨T, _⟩ ↦ by apply Subtype.ext; simp }
    exact (Fintype.card_coe _).symm.trans (Fintype.card_congr fibEquiv).symm
  -- And `Fintype.card (Matrix (Fin r) (Fin n) F) = Fintype.card (Matrix (Fin ℓ) (Fin n) F) *
  -- Fintype.card (ker L)`!
  have htot :
      Fintype.card (Matrix (Fin r) (Fin n) F) =
        Fintype.card (Matrix (Fin ℓ) (Fin n) F) * Fintype.card (LinearMap.ker L) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj_L, finrank_top] at hdim
    rw [Module.card_eq_pow_finrank (K := F) (V := Matrix (Fin r) (Fin n) F),
      Module.card_eq_pow_finrank (K := F) (V := Matrix (Fin ℓ) (Fin n) F),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L),
      ← pow_add, hdim]
  rw [← Finset.sum_filter]
  change (∑ _T ∈ Finset.univ.filter (fun T ↦ Y = L T), _) = _
  rw [Finset.sum_const, hfiber, nsmul_eq_mul, htot, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (Fintype.card (Matrix (Fin ℓ) (Fin n) F) : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- **Statistical Closeness of `H' * T` to Uniform `H` (`5-CRHF.tex:76`)**: for uniformly random
$H' \in \mathbb{F}_2^{\ell \times r}$ and $T \in \mathbb{F}_2^{r \times n}$, the product $H' T$ has
statistical distance at most $2^{\ell - r}$ from the uniform distribution on
$\mathbb{F}_2^{\ell \times n}$. -/
theorem dist_uniform_matrix_mul_le (ℓ r n : ℕ) :
    dist
      ((PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin r) (ZMod 2))).bind fun H' ↦
        (PMF.uniformOfFintype (Matrix (Fin r) (Fin n) (ZMod 2))).map fun T ↦ H' * T)
      (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin n) (ZMod 2))) ≤
    (2 : ℝ) ^ ((ℓ : ℝ) - (r : ℝ)) := by
  let P_H' := PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin r) (ZMod 2))
  let P_U := PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin n) (ZMod 2))
  let f (H' : Matrix (Fin ℓ) (Fin r) (ZMod 2)) :=
    (PMF.uniformOfFintype (Matrix (Fin r) (Fin n) (ZMod 2))).map fun T ↦ H' * T
  have hconv := Cslib.Probability.PMF.dist_bind_left_le P_H' f P_U
  -- For full-row-rank `H'`, `dist (f H') P_U = 0`; for rank-deficient `H'`, `dist (f H') P_U ≤ 1`!
  have hdist_le_one : ∀ H', dist (f H') P_U ≤ 1 := by
    intro H'
    have hmin_nonneg : 0 ≤ ∑ Y, min ((f H' Y).toReal) ((P_U Y).toReal) :=
      Finset.sum_nonneg fun Y _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith [Cslib.Probability.PMF.sum_min_toReal (f H') P_U]
  let bad : Set (Matrix (Fin ℓ) (Fin r) (ZMod 2)) :=
    {H' | ∃ v : Fin ℓ → ZMod 2, v ≠ 0 ∧ v ᵥ* H' = 0}
  have hbad_prob : (P_H'.toOuterMeasure bad).toReal ≤ (2 : ℝ) ^ ((ℓ : ℝ) - (r : ℝ)) := by
    have hsingle : ∀ v : Fin ℓ → ZMod 2, v ≠ 0 →
        (P_H'.toOuterMeasure {H' | v ᵥ* H' = 0}).toReal = (2 : ℝ) ^ (-(r : ℝ)) := by
      intro v hv0
      classical
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin ℓ, v i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      let L : Matrix (Fin ℓ) (Fin r) (ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
        { toFun := fun H' ↦ v ᵥ* H'
          map_add' := fun A B ↦ by
            ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c A ↦ by ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum,
            mul_left_comm] }
      let _ := Fintype.ofFinite (LinearMap.ker L)
      have hsurj : Function.Surjective L := by
        intro y
        refine ⟨Matrix.of fun i j ↦ if i = i₀ then y j / v i₀ else 0, ?_⟩
        ext j
        simp [L, Matrix.vecMul, dotProduct, mul_div_cancel₀ _ hi₀]
      have htot :
          Fintype.card (Matrix (Fin ℓ) (Fin r) (ZMod 2)) =
            2 ^ r * Fintype.card (LinearMap.ker L) := by
        have hdim := LinearMap.finrank_range_add_finrank_ker L
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hdim
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Matrix (Fin ℓ) (Fin r) (ZMod 2)),
          Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), ZMod.card,
          ← pow_add, hdim]
      have hfib : ∀ [DecidablePred fun H' : Matrix (Fin ℓ) (Fin r) (ZMod 2) ↦ v ᵥ* H' = 0],
          (Finset.univ.filter fun H' : Matrix (Fin ℓ) (Fin r) (ZMod 2) ↦ v ᵥ* H' = 0).card =
            Fintype.card (LinearMap.ker L) := by
        intro _
        let eKer : {H' // H' ∈ Finset.univ.filter fun H' ↦ v ᵥ* H' = 0} ≃ LinearMap.ker L :=
          { toFun := fun ⟨H', hH'⟩ ↦ ⟨H', LinearMap.mem_ker.mpr (Finset.mem_filter.mp hH').2⟩
            invFun := fun ⟨H', hH'⟩ ↦ ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact (Fintype.card_coe _).symm.trans (Fintype.card_congr eKer)
      rw [PMF.toOuterMeasure_apply_fintype]
      dsimp only [P_H']
      simp only [Set.indicator_apply, Set.mem_ofPred, PMF.uniformOfFintype_apply,
        ← Finset.sum_filter,
        Finset.sum_const, hfib, nsmul_eq_mul]
      rw [htot,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      field_simp [hker_pos.ne']
    let U := (Finset.univ : Finset (Fin ℓ → ZMod 2)).erase 0
    have hsub' : bad ⊆ ⋃ v ∈ U, {H' | v ᵥ* H' = 0} := by
      rintro H' ⟨v, hv0, hvH⟩
      exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩, hvH⟩
    have hunion :
        P_H'.toOuterMeasure bad ≤ ∑ v ∈ U, P_H'.toOuterMeasure {H' | v ᵥ* H' = 0} :=
      (measure_mono hsub').trans (measure_biUnion_finset_le U _)
    have hfin : (∑ v ∈ U, P_H'.toOuterMeasure {H' | v ᵥ* H' = 0}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
    have htoR :
        (P_H'.toOuterMeasure bad).toReal ≤
          ∑ v ∈ U, (P_H'.toOuterMeasure {H' | v ᵥ* H' = 0}).toReal :=
      (ENNReal.toReal_mono hfin hunion).trans_eq
        (ENNReal.toReal_sum fun _ _ ↦
          ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
    rw [Finset.sum_congr rfl (fun v hv ↦ hsingle v (Finset.ne_of_mem_erase hv)),
      Finset.sum_const, nsmul_eq_mul] at htoR
    have hU_le : (U.card : ℝ) ≤ (2 : ℝ) ^ (ℓ : ℝ) := by
      rw [Real.rpow_natCast]
      have : U.card ≤ Fintype.card (Fin ℓ → ZMod 2) := Finset.card_le_univ U
      simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr this
    calc
      (P_H'.toOuterMeasure bad).toReal
          ≤ (U.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := htoR
      _ ≤ (2 : ℝ) ^ (ℓ : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) :=
          mul_le_mul_of_nonneg_right hU_le (by positivity)
      _ = (2 : ℝ) ^ ((ℓ : ℝ) - (r : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
  classical
  have hsum_le :
      (∑ H' : Matrix (Fin ℓ) (Fin r) (ZMod 2), (P_H' H').toReal * dist (f H') P_U) ≤
        (P_H'.toOuterMeasure bad).toReal := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun H' _ ↦ by
        rw [Set.indicator_apply]
        split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_le_sum fun H' _ ↦ ?_
    by_cases hbad : H' ∈ bad
    · simp only [Set.indicator_of_mem hbad]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hdist_le_one H')
    · simp only [Set.indicator_of_notMem hbad, ENNReal.toReal_zero]
      have hinj : ∀ v : Fin ℓ → ZMod 2, v ≠ 0 → v ᵥ* H' ≠ 0 :=
        fun v hv0 hvH ↦ hbad ⟨v, hv0, hvH⟩
      rw [show f H' =
        P_U from map_uniform_matrix_mul_of_left_injective H' hinj, dist_self, mul_zero]
  exact (hconv.trans hsum_le).trans hbad_prob

/-! ### Construction (`fig:CRHF`) and Security Proof (`thm:CRHF-secure`) -/

/-- Parameter bundle for the Dense-Sparse LPN CRHF construction (`fig:CRHF`, `5-CRHF.tex:36-41`). -/
structure CRHFParams where
  /-- Column sparsity $k \ge 3$. -/
  k : ℕ
  /-- Compression factor $D > 2$. -/
  D : ℝ
  /-- Sparsity exponent $\delta \in (\delta_{\mathrm{compress}}(k, D), 1)$. -/
  δ : ℝ
  /-- Sparse-matrix row count $n(\lambda)$. -/
  nDim : ℕ → ℕ
  /-- Dense compression row count $r(\lambda)$ (e.g. $n(\lambda) / 2$). -/
  rDim : ℕ → ℕ
  /-- Sample count $m(\lambda)$. -/
  m : ℕ → ℕ
  /-- Block count $t(\lambda)$ (e.g. $\lfloor n(\lambda)^\delta \rfloor$). -/
  t : ℕ → ℕ
  /-- Log-block-width $s(\lambda) = \lfloor \log_2(m(\lambda) / t(\lambda)) \rfloor$. -/
  sBlock : ℕ → ℕ
  /-- Hash output bit-length
  $\ell_{\mathrm{out}}(\lambda) = \lfloor (1 - \rho) \tilde{t} \rfloor$. -/
  outLen : ℕ → ℕ
  /-- Noise rate $\varepsilon(\lambda) \in (0, 1)$. -/
  ε : ℕ → ℝ
  /-- Good sparse matrix distribution ensemble $\mathcal{M}_{\mathrm{sparse}}$. -/
  M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2))
  /-- $k \ge 3$. -/
  hk : 3 ≤ k
  /-- $D > 2$. -/
  hD : 2 < D
  /-- $\delta_{\mathrm{compress}}(k, D) < \delta$. -/
  hδ_lo : deltaCompress k D < δ
  /-- $\delta < 1$. -/
  hδ_hi : δ < 1
  /-- Block packing bound $t(\lambda) \cdot 2^{s(\lambda)} \le m(\lambda)$. -/
  hw : ∀ sec, t sec * 2 ^ (sBlock sec) ≤ m sec
  /-- Polynomial bounds on dimensions. -/
  hn_poly : Cslib.PolynomiallyBounded nDim
  hr_poly : Cslib.PolynomiallyBounded rDim
  hm_poly : Cslib.PolynomiallyBounded m
  hs_poly : Cslib.PolynomiallyBounded sBlock
  /-- Good sparse matrix distribution (`def:good-dist`). -/
  hGood : IsGoodSparseDist nDim m (fun _ ↦ k) M
  /-- Strict compression $m_{\mathrm{in}}(\lambda) > m_{\mathrm{out}}(\lambda) + 2 \lambda$ for all
  $\lambda \ge 1$ (`5-CRHF.tex:17,58`). -/
  hCompress : ∀ sec, 1 ≤ sec → outLen sec + 2 * sec < t sec * sBlock sec
  /-- Noise range $0 \le \varepsilon(\lambda) \le 1$ and asymptotic sub-quarter bound
  $\varepsilon(\lambda) < 1 / 4$. -/
  hε0 : ∀ sec, 0 ≤ ε sec
  hε1 : ∀ sec, ε sec ≤ 1
  hε_pos : ∀ᶠ sec in Filter.atTop, 0 < ε sec ∧ ε sec < 1 / 4
  /-- Inverse-polynomial piling-up bias (`5-CRHF.tex:86-88`: $\varepsilon = O(\log n / t) \implies
  2^{-8 \varepsilon t - 1} \ge 1 / \mathrm{poly}(\lambda)$). -/
  hBias_poly : ∃ loss : ℕ → ℕ, Cslib.PolynomiallyBounded loss ∧
    ∀ᶠ sec in Filter.atTop, 1 ≤ loss sec ∧
      1 ≤ (loss sec : ℝ) * (2 : ℝ) ^ (-8 * ε sec * (t sec : ℝ) - 1)
  /-- Full-row-rank hybrid condition $\ell_{\mathrm{out}}(\lambda) + 2 \lambda \le r(\lambda)$
  (`5-CRHF.tex:76`). -/
  hRank_gap : ∀ᶠ sec in Filter.atTop, outLen sec + 2 * sec ≤ rDim sec
  /-- Gilbert–Varshamov collision bound
  $|\mathcal{B}_{\le}(n, 2 k t)| \cdot 2^{-\ell_{\mathrm{out}}}
  \le 2^{-2 \lambda}$ (`5-CRHF.tex:65-74`, derived below from `lem:compress` +
    `lem:entropy-approx`). -/
  hGV_gap : ∀ᶠ sec in Filter.atTop,
    ((hammingBallLe (nDim sec) (2 * k * t sec)).card : ℝ) * (2 : ℝ) ^ (-(outLen sec : ℝ)) ≤
      (2 : ℝ) ^ (-2 * (sec : ℝ))

/-- **CRHF Construction (`fig:CRHF`, `5-CRHF.tex:43-48`)**:
- $\mathrm{Gen}(1^\lambda)$: sample $H \leftarrow \mathbb{F}_2^{\ell_{\mathrm{out}} \times n}$,
  $M \leftarrow \mathcal{M}_{\mathrm{sparse}}$, output $\mathsf{hk} = H \cdot M$.
- $\mathrm{Hash}(\mathsf{hk}, x)$: output $\mathsf{hk} \cdot \mathrm{spfy}_{m, t}(x)$. -/
@[expose] noncomputable def crhfConstruction (P : CRHFParams) : CRHFFamily where
  keyLen sec := P.outLen sec * P.m sec
  inputLen sec := P.t sec * P.sBlock sec
  outputLen sec := P.outLen sec
  gen sec :=
    (PMF.uniformOfFintype (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))).bind fun H ↦
      (P.M sec).map fun M_mat ↦
        matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)
  hash sec hk x :=
    (matBitsEquiv (P.outLen sec) (P.m sec)).symm hk *ᵥ
      sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) x

@[simp] theorem crhfConstruction_keyLen (P : CRHFParams) (sec : ℕ) :
    (crhfConstruction P).keyLen sec = P.outLen sec * P.m sec := by rfl

@[simp] theorem crhfConstruction_inputLen (P : CRHFParams) (sec : ℕ) :
    (crhfConstruction P).inputLen sec = P.t sec * P.sBlock sec := by rfl

@[simp] theorem crhfConstruction_outputLen (P : CRHFParams) (sec : ℕ) :
    (crhfConstruction P).outputLen sec = P.outLen sec := by rfl

@[simp] theorem crhfConstruction_gen (P : CRHFParams) (sec : ℕ) :
    (crhfConstruction P).gen sec =
      (PMF.uniformOfFintype (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))).bind fun H ↦
        (P.M sec).map fun M_mat ↦ matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat) := by rfl

@[simp] theorem crhfConstruction_hash (P : CRHFParams) (sec : ℕ)
    (hk : Fin (P.outLen sec * P.m sec) → Bool) (x : Fin (P.t sec * P.sBlock sec) → ZMod 2) :
    (crhfConstruction P).hash sec hk x =
      (matBitsEquiv (P.outLen sec) (P.m sec)).symm hk *ᵥ
        sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) x := by rfl

/-- De Morgan circuit complexity bound for bit-encoded binary matrix multiplication `H * M`. -/
theorem complexity_matMul_bits_le (ℓ n m : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (hmBits : Fin (ℓ * n + n * m) → Bool) ↦
        let p := (appendBitsEquiv (ℓ * n) (n * m)).symm hmBits
        let H := (matBitsEquiv ℓ n).symm p.1
        let M_mat := (matBitsEquiv n m).symm p.2
        matBitsEquiv ℓ m (H * M_mat)) ≤
      25 * ((ℓ * m) * (2 * n + 1)) := by
  let F : Fin (ℓ * m) → (Fin (ℓ * n + n * m) → ZMod 2) → ZMod 2 := fun out inp ↦
    let ij := finProdFinEquiv.symm out
    ∑ t : Fin n,
      inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (ij.1, t)))) *
        inp (finSumFinEquiv (Sum.inr (finProdFinEquiv (t, ij.2))))
  have hsynth :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        (Cslib.Circuits.inputs (ℓ * n + n * m)) (Set.range F) ((ℓ * m) * (2 * n + 1)) := by
    refine (Cslib.Circuits.Synthesis.family F (fun _ ↦ 2 * n + 1) ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
    intro out
    simpa [F] using Cslib.Circuits.Synthesis.full_dot
      (s := Cslib.Circuits.inputs (ℓ * n + n * m)) Finset.univ
      (fun t (inp : Fin (ℓ * n + n * m) → ZMod 2) ↦
        inp (finSumFinEquiv (Sum.inl (finProdFinEquiv ((finProdFinEquiv.symm out).1, t)))))
      (fun t (inp : Fin (ℓ * n + n * m) → ZMod 2) ↦
        inp (finSumFinEquiv (Sum.inr (finProdFinEquiv (t, (finProdFinEquiv.symm out).2)))))
      (fun t _ ↦ ⟨_, rfl⟩) (fun t _ ↦ ⟨_, rfl⟩)
  have hbridge := complexity_boolean_of_fullTwo_zmod2 hsynth
  refine (le_of_eq ?_).trans hbridge
  congr 1
  funext hmBits out
  rcases hout : finProdFinEquiv.symm out with ⟨i, j⟩
  have hout' : out = finProdFinEquiv (i, j) := ((Equiv.eq_symm_apply _).mp hout.symm).symm
  subst hout'
  simp only [F, Equiv.symm_apply_apply]
  simp [Matrix.mul_apply]

/-- De Morgan circuit complexity bound for bit-encoded binary matrix-vector multiplication
`A *ᵥ x`. -/
theorem complexity_matVec_bits_le (ℓ m : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (axBits : Fin (ℓ * m + m) → Bool) ↦
        let p := (appendBitsEquiv (ℓ * m) m).symm axBits
        let A := (matBitsEquiv ℓ m).symm p.1
        let x := (vecBitsEquiv m).symm p.2
        vecBitsEquiv ℓ (A *ᵥ x)) ≤
      25 * (ℓ * (2 * m + 1)) := by
  let F : Fin ℓ → (Fin (ℓ * m + m) → ZMod 2) → ZMod 2 := fun i inp ↦
    ∑ j : Fin m,
      inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j)))) *
        inp (finSumFinEquiv (Sum.inr j))
  have hsynth :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        (Cslib.Circuits.inputs (ℓ * m + m)) (Set.range F) (ℓ * (2 * m + 1)) := by
    refine (Cslib.Circuits.Synthesis.family F (fun _ ↦ 2 * m + 1) ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
    intro i
    simpa [F] using Cslib.Circuits.Synthesis.full_dot
      (s := Cslib.Circuits.inputs (ℓ * m + m)) Finset.univ
      (fun j (inp : Fin (ℓ * m + m) → ZMod 2) ↦
        inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j)))))
      (fun j (inp : Fin (ℓ * m + m) → ZMod 2) ↦ inp (finSumFinEquiv (Sum.inr j)))
      (fun j _ ↦ ⟨_, rfl⟩) (fun j _ ↦ ⟨_, rfl⟩)
  have hbridge := complexity_boolean_of_fullTwo_zmod2 hsynth
  refine (le_of_eq ?_).trans hbridge
  congr 1
  funext axBits i
  simp [F, Matrix.mulVec, dotProduct]

end Papers.arxiv_2402_03633

end
