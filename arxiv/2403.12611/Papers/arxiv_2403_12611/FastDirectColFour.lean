module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v2), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12611.FastDirectSubgrids

/-!
# Algorithm 3.6: Fast $4 \times 4$ Block Decoupling for Every-Fourth-Column Subsampling

Formalization of Algorithm 3.6 (`\label{alg4}`) and Section 4.3 (`\label{sec:ana3}`) for the
every-fourth-column subsampling pattern $\Lambda_{\mathcal{P}_1}$ (`colFourSubgrid N`), together
with the statement discrepancy counterexample on $\Lambda_{\mathcal{P}_1} \cup \Lambda_{M+L-1}$:

1. **Exact $4 \times 4$ block decoupling (Algorithm 3.6)**: `colFourBlockIndex`,
   `colFourBlockEquiv`, `senseNormalMatrix_colFour_apply`, `senseNormalMatrix_colFour_mulVec_apply`,
   `alg4BlockMatrix`, `alg4BlockRHS`, `alg4SolveColFour`, and unique solvability
   `alg4SolveColFour_solves_riesig`.
2. **Statement discrepancy counterexample**: `exists_colFour_union_acs_not_blockDiagonal`,
   showing that adding `acsSubgrid 8 5` to `colFourSubgrid 8` introduces nonzero off-block
   couplings in `senseNormalMatrix` and breaks exact `alg4` block decoupling.

## Main declarations

- `Papers.«arxiv-2403.12611».colFourBlockIndex`,
  `Papers.«arxiv-2403.12611».colFourBlockEquiv`,
  `Papers.«arxiv-2403.12611».conjTranspose_centeredDFT2D_mul_colFour_mul_centeredDFT2D`,
  `Papers.«arxiv-2403.12611».senseNormalMatrix_colFour_apply`,
  `Papers.«arxiv-2403.12611».senseNormalMatrix_colFour_mulVec_apply`.
- `Papers.«arxiv-2403.12611».alg4BlockMatrix`,
  `Papers.«arxiv-2403.12611».alg4BlockRHS`,
  `Papers.«arxiv-2403.12611».alg4SolveColFour`,
  `Papers.«arxiv-2403.12611».isUnit_alg4BlockMatrix_of_pos`,
  `Papers.«arxiv-2403.12611».alg4SolveColFour_solves_riesig`.
- `Papers.«arxiv-2403.12611».exists_colFour_union_acs_not_blockDiagonal`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 3.3.2 (`\label{sec:incompletefast}`): Algorithm 3.6
  (`\label{alg4}`).
- `Parallel-MRItrig_new.tex` Section 4.3 (`\label{sec:ana3}`): Kronecker and $4 \times 4$ block
  decoupling derivation of Algorithm 3.6.
-/

public section

open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2403_12611

/-! ### 1. Algorithm 3.6: Exact $4 \times 4$ Block Decoupling for `colFourSubgrid` -/

section AlgorithmFourColFour

/-- Block pixel index for Algorithm 3.6 (`\label{alg4}`): maps `(k, l₀, t)` with `k ∈ Grid1D N`,
`l₀ ∈ Grid1D (N / 4)`, and `t : Fin 4` to $(k, \ell_0 + (2t - 3) N / 8) \bmod \Lambda_N$. -/
def colFourBlockIndex (N : ℕ) [NeZero N] (k : Grid1D N) (l₀ : Grid1D (N / 4))
    (t : Fin 4) : Grid2D N :=
  (k, toGrid1D N ((l₀ : ℤ) + (t.1 : ℤ) * (N / 4 : ℤ) - 3 * (N / 8 : ℤ)))

lemma colFourBlockIndex_def (N : ℕ) [NeZero N] (k : Grid1D N) (l₀ : Grid1D (N / 4))
    (t : Fin 4) :
    colFourBlockIndex N k l₀ t =
      (k, toGrid1D N ((l₀ : ℤ) + (t.1 : ℤ) * (N / 4 : ℤ) - 3 * (N / 8 : ℤ))) := by rfl

/-- When $8 \mid N$, `colFourBlockIndex` exhibits no modular wrap in the second coordinate:
its second coordinate equals $\ell_0 + (2t - 3) N / 8$. -/
theorem coe_snd_colFourBlockIndex {N : ℕ} [NeZero N] (hN8 : 8 ∣ N) (k : Grid1D N)
    (l₀ : Grid1D (N / 4)) (t : Fin 4) :
    ((colFourBlockIndex N k l₀ t).2 : ℤ) =
      (l₀ : ℤ) + (t.1 : ℤ) * (N / 4 : ℤ) - 3 * (N / 8 : ℤ) := by
  rcases hN8 with ⟨q, rfl⟩
  have hl₀ := mem_centeredGrid1D.mp l₀.2
  have hmem : (l₀ : ℤ) + (t.1 : ℤ) * ((8 * q : ℕ) / 4 : ℤ) - 3 * ((8 * q : ℕ) / 8 : ℤ) ∈
      centeredGrid1D (8 * q) := by
    have h4 : ((8 * q : ℕ) / 4 : ℤ) = 2 * (q : ℤ) := by omega
    have h8 : ((8 * q : ℕ) / 8 : ℤ) = (q : ℤ) := by omega
    rw [mem_centeredGrid1D, h4, h8]
    have ht : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
    rcases ht with h | h | h | h <;> simp [h] <;> omega
  rw [colFourBlockIndex_def, coe_toGrid1D]
  exact modCenteredInt_eq_of_mem hmem

/-- Block-decoupling equivalence `Grid1D N × Grid1D (N / 4) × Fin 4 ≃ Grid2D N` for `8 ∣ N`. -/
def colFourBlockEquiv (N : ℕ) [NeZero N] (hN8 : 8 ∣ N) :
    Grid1D N × Grid1D (N / 4) × Fin 4 ≃ Grid2D N where
  toFun q := colFourBlockIndex N q.1 q.2.1 q.2.2
  invFun p :=
    let q := (N : ℤ) / 8
    let u := (p.2 : ℤ) + 4 * q
    let tNat := (u / (2 * q)).toNat
    have htNat : tNat < 4 := by
      rcases hN8 with ⟨q₀, hq₀⟩
      have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
      have hp2 := mem_centeredGrid1D.mp p.2.2
      have hdiv_lt : u / (2 * q) < 4 := Int.ediv_lt_of_lt_mul (by omega) (by omega)
      have hdiv_nonneg : 0 ≤ u / (2 * q) := Int.ediv_nonneg (by omega) (by omega)
      dsimp only [tNat]; omega
    have hl₀_mem : u % (2 * q) - q ∈ centeredGrid1D (N / 4) := by
      rcases hN8 with ⟨q₀, hq₀⟩
      have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
      have h2q_pos : 0 < 2 * q := by omega
      have hmod0 : 0 ≤ u % (2 * q) := Int.emod_nonneg _ h2q_pos.ne'
      have hmod1 : u % (2 * q) < 2 * q := Int.emod_lt_of_pos _ h2q_pos
      rw [mem_centeredGrid1D]; omega
    (p.1, ⟨u % (2 * q) - q, hl₀_mem⟩, ⟨tNat, htNat⟩)
  left_inv q := by
    rcases q with ⟨k, l₀, t⟩
    apply Prod.ext; · rfl
    have hsnd := coe_snd_colFourBlockIndex hN8 k l₀ t
    rcases hN8 with ⟨q₀, hq₀⟩
    have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
    have hl₀ := mem_centeredGrid1D.mp l₀.2
    have h2q_pos : 0 < 2 * ((N : ℤ) / 8) := by omega
    have hu_eq : ((colFourBlockIndex N k l₀ t).2 : ℤ) + 4 * ((N : ℤ) / 8) =
        ((l₀ : ℤ) + (N : ℤ) / 8) + (t.1 : ℤ) * (2 * ((N : ℤ) / 8)) := by
      have h48 : (N : ℤ) / 4 = 2 * ((N : ℤ) / 8) := by omega
      rw [hsnd, h48]; ring
    have hlo0 : 0 ≤ (l₀ : ℤ) + (N : ℤ) / 8 := by omega
    have hlo1 : (l₀ : ℤ) + (N : ℤ) / 8 < 2 * ((N : ℤ) / 8) := by omega
    have hdiv : (((colFourBlockIndex N k l₀ t).2 : ℤ) + 4 * ((N : ℤ) / 8)) /
        (2 * ((N : ℤ) / 8)) = (t.1 : ℤ) := by
      rw [hu_eq, Int.add_mul_ediv_right _ _ h2q_pos.ne',
        Int.ediv_eq_zero_of_lt hlo0 hlo1, zero_add]
    have hmod : (((colFourBlockIndex N k l₀ t).2 : ℤ) + 4 * ((N : ℤ) / 8)) %
        (2 * ((N : ℤ) / 8)) = (l₀ : ℤ) + (N : ℤ) / 8 := by
      rw [hu_eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hlo0 hlo1]
    apply Prod.ext
    · apply Subtype.ext; dsimp only; rw [hmod]; ring
    · apply Fin.ext; dsimp only; rw [hdiv]; exact Int.toNat_natCast t.1
  right_inv p := by
    apply Prod.ext; · rfl
    apply Subtype.ext; rw [coe_snd_colFourBlockIndex hN8]
    rcases hN8 with ⟨q₀, hq₀⟩
    have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
    have hp2 := mem_centeredGrid1D.mp p.2.2
    have hdiv_nonneg : 0 ≤ ((p.2 : ℤ) + 4 * ((N : ℤ) / 8)) / (2 * ((N : ℤ) / 8)) :=
      Int.ediv_nonneg (by omega) (by omega)
    have h48 : (N : ℤ) / 4 = 2 * ((N : ℤ) / 8) := by omega
    dsimp only; rw [Int.toNat_of_nonneg hdiv_nonneg, h48]
    linear_combination Int.emod_add_mul_ediv ((p.2 : ℤ) + 4 * ((N : ℤ) / 8)) (2 * ((N : ℤ) / 8))

lemma colFourBlockEquiv_apply (N : ℕ) [NeZero N] (hN8 : 8 ∣ N)
    (q : Grid1D N × Grid1D (N / 4) × Fin 4) :
    colFourBlockEquiv N hN8 q = colFourBlockIndex N q.1 q.2.1 q.2.2 := by rfl

private lemma dvd_sub_colFourBlockIndex_iff {N : ℕ} [NeZero N] (hN8 : 8 ∣ N)
    (k k' : Grid1D N) (l₀ l₀' : Grid1D (N / 4)) (t t' : Fin 4) :
    ((N / 4 : ℕ) : ℤ) ∣
        (((colFourBlockIndex N k' l₀' t').2 : ℤ) - ((colFourBlockIndex N k l₀ t).2 : ℤ)) ↔
      l₀' = l₀ := by
  rw [coe_snd_colFourBlockIndex hN8, coe_snd_colFourBlockIndex hN8]
  rcases hN8 with ⟨q₀, hq₀⟩
  have hq₀_pos : 0 < q₀ := by have hN := NeZero.pos N; omega
  have hl₀ := mem_centeredGrid1D.mp l₀.2
  have hl₀' := mem_centeredGrid1D.mp l₀'.2
  have hdiv : ((N / 4 : ℕ) : ℤ) = 2 * (q₀ : ℤ) := by omega
  have hN4 : (N : ℤ) / 4 = 2 * (q₀ : ℤ) := by omega
  rw [hdiv]
  constructor
  · intro hdvd
    have hdvd' : 2 * (q₀ : ℤ) ∣ (l₀' : ℤ) - (l₀ : ℤ) := by
      rcases hdvd with ⟨m, hm⟩
      refine ⟨m - ((t'.1 : ℤ) - (t.1 : ℤ)), ?_⟩
      rw [hN4] at hm; linarith
    have heq := eq_of_dvd_of_abs_lt (by omega) hdvd' (by omega) (by omega)
    exact Subtype.ext (by omega)
  · rintro rfl
    refine ⟨(t'.1 : ℤ) - (t.1 : ℤ), ?_⟩
    rw [hN4]; ring

/-- Entrywise formula for `(centeredDFT2D N)ᴴ * samplingProj (colFourSubgrid N) * centeredDFT2D N`
when $8 \mid N$. -/
theorem conjTranspose_centeredDFT2D_mul_colFour_mul_centeredDFT2D {N : ℕ} (hN8 : 8 ∣ N)
    (hN : 0 < N) (p q : Grid2D N) :
    ((centeredDFT2D N)ᴴ * samplingProj (colFourSubgrid N) * centeredDFT2D N) p q =
      if p.1 = q.1 ∧ ((N / 4 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ)) then (N : ℂ) ^ 2 / 4 else 0 := by
  have hN_ne : NeZero N := ⟨hN.ne'⟩
  rw [centeredDFT2D_eq_kronecker, samplingProj_colFour_eq_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, conjTranspose_centeredDFT1D_mul_self, Matrix.kroneckerMap_apply,
    conjTranspose_centeredDFT1D_mul_colFourProj1D_mul_centeredDFT1D hN8 hN]
  have hdiv' : (N : ℂ) * ((N : ℂ) / 4) = (N : ℂ) ^ 2 / 4 := by ring
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hk : p.1 = q.1 <;> by_cases hl : ((N / 4 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ))
  · simp only [hk, hl, and_self, ↓reduceIte, mul_one, hdiv']
  · simp only [hk, hl, and_false, ↓reduceIte, mul_zero]
  · simp only [hk, hl, false_and, ↓reduceIte, mul_zero, zero_mul]
  · simp only [hk, hl, and_self, ↓reduceIte, mul_zero]

/-- Entrywise formula for `senseNormalMatrix (colFourSubgrid N) sTil` when $8 \mid N$. -/
theorem senseNormalMatrix_colFour_apply {N Nc : ℕ} (hN8 : 8 ∣ N) (hN : 0 < N)
    (sTil : Fin Nc → Grid2D N → ℂ) (p q : Grid2D N) :
    senseNormalMatrix (colFourSubgrid N) sTil p q =
      if p.1 = q.1 ∧ ((N / 4 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ)) then
        ((N : ℂ) ^ 2 / 4) * ∑ j : Fin Nc, star (sTil j p) * sTil j q
      else 0 := by
  rw [senseNormalMatrix_apply_eq, conjTranspose_centeredDFT2D_mul_colFour_mul_centeredDFT2D hN8 hN]
  by_cases hcond : p.1 = q.1 ∧ ((N / 4 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ))
  · simp only [hcond, and_self, ↓reduceIte]
  · simp only [hcond, ↓reduceIte, zero_mul]

/-- Matrix-vector product of `senseNormalMatrix (colFourSubgrid N) sTil` expressed directly in
terms of the $4$ aliased pixels $(k, \ell + t N / 4) \bmod \Lambda_N$ (Section 4.3). -/
theorem senseNormalMatrix_colFour_mulVec_apply {N Nc : ℕ} [NeZero N] (hN8 : 8 ∣ N)
    (sTil : Fin Nc → Grid2D N → ℂ) (m : Grid2D N → ℂ) (k l : Grid1D N) :
    (senseNormalMatrix (colFourSubgrid N) sTil *ᵥ m) (k, l) =
      ((N : ℂ) ^ 2 / 4) * ∑ j : Fin Nc, ∑ t : Fin 4,
        star (sTil j (k, l)) *
          sTil j (k, toGrid1D N ((l : ℤ) + (t.1 : ℤ) * (N / 4 : ℤ))) *
          m (k, toGrid1D N ((l : ℤ) + (t.1 : ℤ) * (N / 4 : ℤ))) := by
  have hN : 0 < N := NeZero.pos N
  obtain ⟨⟨k₀, l₀, t₀⟩, hkl⟩ := (colFourBlockEquiv N hN8).surjective (k, l)
  have hk_eq : k₀ = k := congrArg Prod.fst hkl
  subst k₀
  have hl_eq : l = (colFourBlockIndex N k l₀ t₀).2 := (congrArg Prod.snd hkl).symm
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (colFourBlockEquiv N hN8)]
  simp_rw [colFourBlockEquiv_apply, senseNormalMatrix_colFour_apply hN8 hN]
  have hcond_iff : ∀ q : Grid1D N × Grid1D (N / 4) × Fin 4,
      (k = (colFourBlockIndex N q.1 q.2.1 q.2.2).1 ∧
        ((N / 4 : ℕ) : ℤ) ∣ (((colFourBlockIndex N q.1 q.2.1 q.2.2).2 : ℤ) - (l : ℤ))) ↔
      (q.1 = k ∧ q.2.1 = l₀) := fun q ↦ by
    rw [hl_eq, dvd_sub_colFourBlockIndex_iff hN8, colFourBlockIndex_def]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
  simp_rw [hcond_iff, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
    fun _ _ ↦ by simp only [hk', false_and, ↓reduceIte, zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single l₀ (fun l₀' _ hl₀' ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp only [hl₀', and_false, ↓reduceIte, zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [↓reduceIte, and_self]
  let σ : Fin 4 → Fin 4 := fun t ↦ ⟨(t₀.1 + t.1) % 4, Nat.mod_lt _ (by decide)⟩
  have hσ_inj : Function.Injective σ := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp only [σ] at this; omega)
  let eσ := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hidx : ∀ t : Fin 4, (k, toGrid1D N ((l : ℤ) + (t.1 : ℤ) * (N / 4 : ℤ))) =
      colFourBlockIndex N k l₀ (eσ t) := fun t ↦ by
    apply Prod.ext; · rfl
    rw [colFourBlockIndex_def]; dsimp only
    rw [toGrid1D_eq_iff, hl_eq, coe_snd_colFourBlockIndex hN8]
    rcases hN8 with ⟨q₀, hq₀⟩
    have hmod4 : ((t₀.1 : ℤ) + (t.1 : ℤ)) ≡ (((t₀.1 + t.1) % 4 : ℕ) : ℤ) [ZMOD 4] := by
      have h : ((t₀.1 + t.1 : ℕ) : ℤ) = (t₀.1 : ℤ) + (t.1 : ℤ) := by push_cast; rfl
      rw [← h]; exact (Int.mod_modEq _ 4).symm
    rcases Int.modEq_iff_dvd.mp hmod4 with ⟨c, hc⟩
    rw [Int.modEq_iff_dvd]; refine ⟨c, ?_⟩
    have hlin : ((eσ t).1 : ℤ) = ((t₀.1 + t.1) % 4 : ℕ) := rfl
    have hN4_eq : (N : ℤ) = 4 * ((N : ℤ) / 4) := by omega
    have hdiff : ((eσ t).1 : ℤ) - ((t₀.1 : ℤ) + (t.1 : ℤ)) = 4 * c := by rw [hlin]; linarith [hc]
    calc ((l₀ : ℤ) + ((eσ t).1 : ℤ) * ((N : ℤ) / 4) - 3 * ((N : ℤ) / 8)) -
          (((l₀ : ℤ) + (t₀.1 : ℤ) * ((N : ℤ) / 4) - 3 * ((N : ℤ) / 8)) +
            (t.1 : ℤ) * ((N : ℤ) / 4))
      _ = (((eσ t).1 : ℤ) - ((t₀.1 : ℤ) + (t.1 : ℤ))) * ((N : ℤ) / 4) := by ring
      _ = (4 * ((N : ℤ) / 4)) * c := by rw [hdiff]; ring
      _ = (N : ℤ) * c := by rw [← hN4_eq]
  rw [← Equiv.sum_comp eσ]
  simp_rw [← hidx, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- $4 \times 4$ diagonal block matrix $\mathbf{G}_{k,\ell_0}$ in Algorithm 3.6 (`\label{alg4}`). -/
noncomputable def alg4BlockMatrix (N : ℕ) [NeZero N] {Nc : ℕ} (β : ℝ)
    (sTil : Fin Nc → Grid2D N → ℂ) (k : Grid1D N) (l₀ : Grid1D (N / 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((4 * β / (N : ℝ) ^ 2 : ℝ) : ℂ) • 1 +
    Matrix.of fun a b ↦ ∑ j : Fin Nc,
      star (sTil j (colFourBlockIndex N k l₀ a)) * sTil j (colFourBlockIndex N k l₀ b)

lemma alg4BlockMatrix_def (N : ℕ) [NeZero N] {Nc : ℕ} (β : ℝ)
    (sTil : Fin Nc → Grid2D N → ℂ) (k : Grid1D N) (l₀ : Grid1D (N / 4)) :
    alg4BlockMatrix N β sTil k l₀ =
      ((4 * β / (N : ℝ) ^ 2 : ℝ) : ℂ) • 1 +
        Matrix.of fun a b ↦ ∑ j : Fin Nc,
          star (sTil j (colFourBlockIndex N k l₀ a)) * sTil j (colFourBlockIndex N k l₀ b) := by
  rfl

/-- $4$-component right-hand side vector $\mathbf{b}_{k,\ell_0}$ in Algorithm 3.6
(`\label{alg4}`). -/
noncomputable def alg4BlockRHS (N : ℕ) [NeZero N] {Nc : ℕ}
    (sTil yP : Fin Nc → Grid2D N → ℂ) (k : Grid1D N) (l₀ : Grid1D (N / 4)) : Fin 4 → ℂ :=
  fun t ↦ 4 * (∑ j : Fin Nc,
    star (sTil j) * (centeredIDFT2D N *ᵥ (samplingProj (colFourSubgrid N) *ᵥ yP j)))
      (colFourBlockIndex N k l₀ t)

lemma alg4BlockRHS_def (N : ℕ) [NeZero N] {Nc : ℕ}
    (sTil yP : Fin Nc → Grid2D N → ℂ) (k : Grid1D N) (l₀ : Grid1D (N / 4)) :
    alg4BlockRHS N sTil yP k l₀ = fun t ↦ 4 * (∑ j : Fin Nc,
      star (sTil j) * (centeredIDFT2D N *ᵥ (samplingProj (colFourSubgrid N) *ᵥ yP j)))
        (colFourBlockIndex N k l₀ t) := by rfl

/-- Algorithm 3.6 (`\label{alg4}`): direct fast blockwise solution of `senseRegMatrix` for
`colFourSubgrid N` when $8 \mid N$. -/
noncomputable def alg4SolveColFour (N : ℕ) [NeZero N] {Nc : ℕ} (hN8 : 8 ∣ N) (β : ℝ)
    (sTil yP : Fin Nc → Grid2D N → ℂ) : Grid2D N → ℂ :=
  fun p ↦
    let q := (colFourBlockEquiv N hN8).symm p
    ((alg4BlockMatrix N β sTil q.1 q.2.1)⁻¹ *ᵥ alg4BlockRHS N sTil yP q.1 q.2.1) q.2.2

lemma alg4SolveColFour_def (N : ℕ) [NeZero N] {Nc : ℕ} (hN8 : 8 ∣ N) (β : ℝ)
    (sTil yP : Fin Nc → Grid2D N → ℂ) :
    alg4SolveColFour N hN8 β sTil yP = fun p ↦
      let q := (colFourBlockEquiv N hN8).symm p
      ((alg4BlockMatrix N β sTil q.1 q.2.1)⁻¹ *ᵥ alg4BlockRHS N sTil yP q.1 q.2.1) q.2.2 := by
  rfl

private lemma alg4BlockMatrix_eq_submatrix_senseRegMatrix {N Nc : ℕ} [NeZero N] (hN8 : 8 ∣ N)
    (β : ℝ) (sTil : Fin Nc → Grid2D N → ℂ) (k : Grid1D N) (l₀ : Grid1D (N / 4)) (a b : Fin 4) :
    ((N : ℂ) ^ 2 / 4) * alg4BlockMatrix N β sTil k l₀ a b =
      senseRegMatrix β (colFourSubgrid N) sTil
        (colFourBlockIndex N k l₀ a) (colFourBlockIndex N k l₀ b) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [alg4BlockMatrix_def, senseRegMatrix_def, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    senseNormalMatrix_colFour_apply hN8 (NeZero.pos N)]
  have hcond : (colFourBlockIndex N k l₀ a).1 = (colFourBlockIndex N k l₀ b).1 ∧
      ((N / 4 : ℕ) : ℤ) ∣
        (((colFourBlockIndex N k l₀ b).2 : ℤ) - ((colFourBlockIndex N k l₀ a).2 : ℤ)) :=
    ⟨rfl, (dvd_sub_colFourBlockIndex_iff hN8 k k l₀ l₀ a b).mpr rfl⟩
  have hidx_eq : colFourBlockIndex N k l₀ a = colFourBlockIndex N k l₀ b ↔ a = b := by
    constructor
    · intro h
      have h' := congrArg (colFourBlockEquiv N hN8).symm h
      rw [← colFourBlockEquiv_apply N hN8 (k, l₀, a),
        ← colFourBlockEquiv_apply N hN8 (k, l₀, b), Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at h'
      exact congrArg (fun x ↦ x.2.2) h'
    · rintro rfl; rfl
  simp only [hcond, Matrix.of_apply, and_self, ↓reduceIte]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.one_apply_eq, mul_one, mul_add]
    congr 1; push_cast; field_simp [hN_ne]
  · have hij : colFourBlockIndex N k l₀ a ≠ colFourBlockIndex N k l₀ b := mt hidx_eq.mp hab
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne hij]

private lemma senseRegMatrix_colFour_off_block {N Nc : ℕ} [NeZero N] (hN8 : 8 ∣ N)
    (β : ℝ) (sTil : Fin Nc → Grid2D N → ℂ) {k k' : Grid1D N} {l₀ l₀' : Grid1D (N / 4)}
    (hne : (k, l₀) ≠ (k', l₀')) (a b : Fin 4) :
    senseRegMatrix β (colFourSubgrid N) sTil
      (colFourBlockIndex N k l₀ a) (colFourBlockIndex N k' l₀' b) = 0 := by
  have hpq : colFourBlockIndex N k l₀ a ≠ colFourBlockIndex N k' l₀' b := by
    intro heq
    have h' := congrArg (colFourBlockEquiv N hN8).symm heq
    rw [← colFourBlockEquiv_apply N hN8 (k, l₀, a),
      ← colFourBlockEquiv_apply N hN8 (k', l₀', b), Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at h'
    exact hne (Prod.ext (congrArg (fun x ↦ x.1) h') (congrArg (fun x ↦ x.2.1) h'))
  rw [senseRegMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne hpq, mul_zero, zero_add,
    senseNormalMatrix_colFour_apply hN8 (NeZero.pos N)]
  have hcond : ¬ ((colFourBlockIndex N k l₀ a).1 = (colFourBlockIndex N k' l₀' b).1 ∧
      ((N / 4 : ℕ) : ℤ) ∣
        (((colFourBlockIndex N k' l₀' b).2 : ℤ) - ((colFourBlockIndex N k l₀ a).2 : ℤ))) := by
    rintro ⟨hk, hl⟩
    rw [colFourBlockIndex_def, colFourBlockIndex_def] at hk
    dsimp only at hk
    rw [dvd_sub_colFourBlockIndex_iff hN8] at hl
    exact hne (Prod.ext hk hl.symm)
  simp only [hcond, ↓reduceIte]

private lemma mul_alg4BlockRHS_eq_senseRHS {N Nc : ℕ} [NeZero N] (sTil yP : Fin Nc → Grid2D N → ℂ)
    (k : Grid1D N) (l₀ : Grid1D (N / 4)) (t : Fin 4) :
    ((N : ℂ) ^ 2 / 4) * alg4BlockRHS N sTil yP k l₀ t =
      senseRHS (colFourSubgrid N) sTil yP (colFourBlockIndex N k l₀ t) := by
  rw [alg4BlockRHS_def, senseRHS_eq_smul_sum_idft, Pi.smul_apply, smul_eq_mul]
  dsimp only; ring

/-- For $\beta > 0$, every $4 \times 4$ block matrix $\mathbf{G}_{k,\ell_0}$ in Algorithm 3.6 is
positive definite and hence invertible. -/
theorem isUnit_alg4BlockMatrix_of_pos {N Nc : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β)
    (sTil : Fin Nc → Grid2D N → ℂ) (k : Grid1D N) (l₀ : Grid1D (N / 4)) :
    IsUnit (alg4BlockMatrix N β sTil k l₀) := by
  let G : Matrix (Fin Nc) (Fin 4) ℂ :=
    Matrix.of fun j t ↦ sTil j (colFourBlockIndex N k l₀ t)
  have hEq : alg4BlockMatrix N β sTil k l₀ =
      ((4 * β / (N : ℝ) ^ 2 : ℝ) : ℂ) • 1 + Gᴴ * G := by
    ext a b
    rw [alg4BlockMatrix_def, Matrix.add_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply]
    congr 1
  have hcoeff : (0 : ℝ) < 4 * β / (N : ℝ) ^ 2 :=
    div_pos (mul_pos (by norm_num) hβ) (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N)))
  rw [hEq]
  exact (((Matrix.PosDef.one).smul (Complex.zero_lt_real.mpr hcoeff)).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self G)).isUnit

/-- Section 4.3 (`\label{sec:ana3}`): Algorithm 3.6 (`alg4SolveColFour`) yields the unique
solution to the regularized SENSE normal system `senseRegMatrix β (colFourSubgrid N) sTil *ᵥ m =
senseRHS (colFourSubgrid N) sTil yP` whenever $8 \mid N$ and every $4 \times 4$ block matrix is
invertible. -/
theorem alg4SolveColFour_solves_riesig {N Nc : ℕ} [NeZero N] (hN8 : 8 ∣ N) (β : ℝ)
    (sTil yP : Fin Nc → Grid2D N → ℂ)
    (hunit : ∀ k : Grid1D N, ∀ l₀ : Grid1D (N / 4), IsUnit (alg4BlockMatrix N β sTil k l₀)) :
    IsUnit (senseRegMatrix β (colFourSubgrid N) sTil) ∧
      senseRegMatrix β (colFourSubgrid N) sTil *ᵥ alg4SolveColFour N hN8 β sTil yP =
        senseRHS (colFourSubgrid N) sTil yP ∧
      ∀ w : Grid2D N → ℂ,
        senseRegMatrix β (colFourSubgrid N) sTil *ᵥ w = senseRHS (colFourSubgrid N) sTil yP →
          w = alg4SolveColFour N hN8 β sTil yP := by
  have hN2_ne : (N : ℂ) ^ 2 / 4 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))) (by norm_num)
  have hblock_mul : ∀ (w : Grid2D N → ℂ) (k : Grid1D N) (l₀ : Grid1D (N / 4)) (a : Fin 4),
      (senseRegMatrix β (colFourSubgrid N) sTil *ᵥ w) (colFourBlockIndex N k l₀ a) =
        ((N : ℂ) ^ 2 / 4) *
          (alg4BlockMatrix N β sTil k l₀ *ᵥ (fun b ↦ w (colFourBlockIndex N k l₀ b))) a := by
    intro w k l₀ a
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (colFourBlockEquiv N hN8)]
    simp_rw [colFourBlockEquiv_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by rw [senseRegMatrix_colFour_off_block hN8 β sTil
        (fun h ↦ hk' (congrArg Prod.fst h).symm), zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single l₀ (fun l₀' _ hl₀' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [senseRegMatrix_colFour_off_block hN8 β sTil
        (fun h ↦ hl₀' (congrArg Prod.snd h).symm), zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, alg4BlockMatrix_eq_submatrix_senseRegMatrix hN8]
  have hA_unit : IsUnit (senseRegMatrix β (colFourSubgrid N) sTil) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have hdiff : senseRegMatrix β (colFourSubgrid N) sTil *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    funext p
    obtain ⟨⟨k, l₀, a⟩, rfl⟩ := (colFourBlockEquiv N hN8).surjective p
    have hrow : (alg4BlockMatrix N β sTil k l₀ *ᵥ
        fun b ↦ (u - v) (colFourBlockIndex N k l₀ b)) = 0 := by
      funext a'
      have h0 := congrFun hdiff (colFourBlockIndex N k l₀ a')
      rw [Pi.zero_apply, hblock_mul] at h0
      exact mul_left_cancel₀ hN2_ne (h0.trans (mul_zero _).symm)
    have hker := (Matrix.mulVec_injective_iff_isUnit.mpr (hunit k l₀))
      (hrow.trans (Matrix.mulVec_zero _).symm)
    exact sub_eq_zero.mp (congrFun hker a)
  have hsol : senseRegMatrix β (colFourSubgrid N) sTil *ᵥ alg4SolveColFour N hN8 β sTil yP =
      senseRHS (colFourSubgrid N) sTil yP := by
    funext p
    obtain ⟨⟨k, l₀, a⟩, rfl⟩ := (colFourBlockEquiv N hN8).surjective p
    rw [colFourBlockEquiv_apply, hblock_mul]
    have hblk : (fun b ↦ alg4SolveColFour N hN8 β sTil yP (colFourBlockIndex N k l₀ b)) =
        (alg4BlockMatrix N β sTil k l₀)⁻¹ *ᵥ alg4BlockRHS N sTil yP k l₀ := by
      funext b; rw [alg4SolveColFour_def]; dsimp only
      rw [← colFourBlockEquiv_apply N hN8 (k, l₀, b), Equiv.symm_apply_apply]
    have hdet : IsUnit (alg4BlockMatrix N β sTil k l₀).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hunit k l₀)
    rw [hblk, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      mul_alg4BlockRHS_eq_senseRHS]
  refine ⟨hA_unit, hsol, fun w hw ↦ ?_⟩
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hA_unit) (hw.trans hsol.symm)

end AlgorithmFourColFour

/-! ### 2. Statement Discrepancy Counterexample (`colFourSubgrid 8 ∪ acsSubgrid 8 5`) -/

section ColFourCounterexample

/-- Statement discrepancy counterexample (`Parallel-MRItrig_new.tex:663-692`, `955-961`):
on $N = 8$, $N_c = 2$, $M = 3$, $L = 3$ ($M \ge L$, $2L < N$, $\Lambda_{M+L-1} = \Lambda_5$),
$\beta = 1$, distinct normalized trigonometric coil sensitivities $\tilde{s}^{(0)}_n = 2^{-1/2}$
and $\tilde{s}^{(1)}_n = 2^{-1/2} \omega_8^{-n_1}$ ($\sum_j |\tilde{s}_n^{(j)}|^2 = 1$), and
$k$-space data $\mathbf{y}^{(j)} = \mathcal{F}(m \circ \mathbf{s}^{(j)})$ nonzero on both
$\Lambda_{\mathcal{P}_1}$ and $\Lambda_{\mathcal P} \setminus \Lambda_{\mathcal{P}_1}$, every
$4 \times 4$ block matrix is invertible (`IsUnit`), pixels $p = (0, 0)$ and $q = (0, 1)$ lie in
distinct $4$-blocks (`senseNormalMatrix (colFourSubgrid 8) sTil p q = 0`), yet adding the ACS
region `acsSubgrid 8 5` gives `senseNormalMatrix (colFourSubgrid 8 ∪ acsSubgrid 8 5) sTil p q ≠ 0`
and causes `alg4SolveColFour` (which solves `colFourSubgrid 8`) to fail on the union system. -/
theorem exists_colFour_union_acs_not_blockDiagonal :
    let ΛP : Finset (Grid2D 8) := colFourSubgrid 8 ∪ acsSubgrid 8 (3 + 3 - 1)
    let x0 : Grid1D 3 := ⟨0, zero_mem_centeredGrid1D (by decide)⟩
    let x1 : Grid1D 3 := ⟨1, by rw [mem_centeredGrid1D]; omega⟩
    let c : Fin 2 → Grid2D 3 → ℂ :=
      ![fun r ↦ if r = (x0, x0) then 1 else 0,
        fun r ↦ if r = (x1, x0) then 1 else 0]
    let s : Fin 2 → Grid2D 8 → ℂ := fun j ↦ coilSensitivity (N := 8) (c j)
    let sTil : Fin 2 → Grid2D 8 → ℂ := normCoilSensitivity 0 s
    let m : Grid2D 8 → ℂ :=
      fun n ↦ (1 + (dftOmega 8) ^ (-(n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹
    let y : Fin 2 → Grid2D 8 → ℂ := fun j ↦ kSpaceData m (s j)
    let yP : Fin 2 → Grid2D 8 → ℂ := fun j ↦ samplingProj ΛP *ᵥ y j
    let p : Grid2D 8 :=
      (⟨0, zero_mem_centeredGrid1D (by decide)⟩, ⟨0, zero_mem_centeredGrid1D (by decide)⟩)
    let q : Grid2D 8 :=
      (⟨0, zero_mem_centeredGrid1D (by decide)⟩, ⟨1, by rw [mem_centeredGrid1D]; omega⟩)
    (3 : ℕ) ≤ 3 ∧ acsSubgrid 8 (3 + 3 - 1) ⊂ ΛP ∧ ΛP ≠ Finset.univ ∧
      c 0 ≠ c 1 ∧ (∀ n : Grid2D 8, coilSumSq sTil n = 1) ∧
      (∀ k : Grid1D 8, ∀ l₀ : Grid1D (8 / 4),
        IsUnit (alg4BlockMatrix 8 1 sTil k l₀)) ∧
      IsUnit (senseRegMatrix 1 ΛP sTil) ∧
      p.1 = q.1 ∧ ¬ (((8 / 4 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ))) ∧
      senseNormalMatrix (colFourSubgrid 8) sTil p q = 0 ∧
      senseNormalMatrix ΛP sTil p q ≠ 0 ∧
      alg4SolveColFour 8 (by decide) 1 sTil yP ≠ 0 ∧
      senseRegMatrix 1 (colFourSubgrid 8) sTil *ᵥ
          alg4SolveColFour 8 (by decide) 1 sTil yP =
        senseRHS (colFourSubgrid 8) sTil yP ∧
      senseRegMatrix 1 ΛP sTil *ᵥ alg4SolveColFour 8 (by decide) 1 sTil yP ≠
        senseRHS ΛP sTil yP := by
  have : NeZero 8 := ⟨by decide⟩
  intro ΛP x0 x1 c s sTil m y yP p q
  have hacs_sub : acsSubgrid 8 (3 + 3 - 1) ⊂ ΛP := by
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_right]
    let pt : Grid2D 8 :=
      (⟨0, zero_mem_centeredGrid1D (by decide)⟩, ⟨-4, by rw [mem_centeredGrid1D]; omega⟩)
    refine ⟨pt, Finset.mem_union_left _ (by simp [pt, mem_colFourSubgrid]), ?_⟩
    simp only [show 3 + 3 - 1 = 5 by decide, mem_acsSubgrid, mem_centeredGrid2D,
      mem_centeredGrid1D, pt]
    omega
  have hne_univ : ΛP ≠ Finset.univ := by
    let out : Grid2D 8 :=
      (⟨0, zero_mem_centeredGrid1D (by decide)⟩, ⟨3, by rw [mem_centeredGrid1D]; omega⟩)
    intro h
    have hout : out ∈ ΛP := h ▸ Finset.mem_univ out
    simp only [ΛP, show 3 + 3 - 1 = 5 by decide, Finset.mem_union, mem_colFourSubgrid,
      mem_acsSubgrid, mem_centeredGrid2D, mem_centeredGrid1D, out] at hout
    omega
  have hc_ne : c 0 ≠ c 1 := fun h ↦ by
    have h0 := congrFun h (x0, x0)
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at h0
    have heq : (x0, x0) ≠ (x1, x0) := fun hp ↦ by
      have hx := congrArg (fun u : Grid2D 3 ↦ (u.1 : ℤ)) hp
      simp [x0, x1] at hx
    simp only [heq, ↓reduceIte] at h0
    exact one_ne_zero h0
  have hs0 : ∀ n : Grid2D 8, s 0 n = 1 := fun n ↦ by
    simp only [s, coilSensitivity_apply]
    rw [Finset.sum_eq_single (x0, x0) (fun r _ hr ↦ by simp [c, hr])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [c, x0]
  have hs1 : ∀ n : Grid2D 8, s 1 n = (dftOmega 8) ^ (-(n.1 : ℤ)) := fun n ↦ by
    simp only [s, coilSensitivity_apply]
    rw [Finset.sum_eq_single (x1, x0) (fun r _ hr ↦ by simp [c, hr])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [c, x0, x1]
  have hnorm_s : ∀ (j : Fin 2) (n : Grid2D 8), ‖s j n‖ = 1 := fun j n ↦ by
    fin_cases j
    · simp [hs0 n]
    · simp [hs1 n, norm_dftOmega]
  have hcs_two : ∀ n : Grid2D 8, coilSumSq s n = 2 := fun n ↦ by
    simp [coilSumSq_def, hnorm_s]
  have hsTil_norm : ∀ n : Grid2D 8, coilSumSq sTil n = 1 := fun n ↦
    coilSumSq_normCoilSensitivity_of_lt le_rfl (by rw [hcs_two n]; norm_num)
  have hsTil_eq : ∀ (j : Fin 2) (n : Grid2D 8), sTil j n = (Real.sqrt 2 : ℂ)⁻¹ * s j n :=
    fun j n ↦ by simp [sTil, hcs_two n]
  have hsTil_fst_zero : ∀ (j : Fin 2) {n : Grid2D 8}, (n.1 : ℤ) = 0 →
      sTil j n = (Real.sqrt 2 : ℂ)⁻¹ := fun j n hn ↦ by
    rw [hsTil_eq]
    fin_cases j
    · simp [hs0 n]
    · simp [hs1 n, hn]
  have hinner_pq : (∑ j : Fin 2, star (sTil j p) * sTil j q) = 1 := by
    have hp1 : (p.1 : ℤ) = 0 := rfl
    have hq1 : (q.1 : ℤ) = 0 := rfl
    simp only [hsTil_fst_zero _ hp1, hsTil_fst_zero _ hq1, Fin.sum_univ_two, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    rw [hsq]; norm_num
  have hblock_unit : ∀ (k : Grid1D 8) (l₀ : Grid1D (8 / 4)),
      IsUnit (alg4BlockMatrix 8 1 sTil k l₀) := fun k l₀ ↦
    isUnit_alg4BlockMatrix_of_pos (by norm_num) sTil k l₀
  have hreg_unit : IsUnit (senseRegMatrix 1 ΛP sTil) :=
    isUnit_senseRegMatrix (by norm_num) ΛP sTil
  have hnotdvd : ¬ (((8 / 4 : ℕ) : ℤ) ∣ ((q.2 : ℤ) - (p.2 : ℤ))) := by dsimp only [p, q]; norm_num
  have hcol0 : senseNormalMatrix (colFourSubgrid 8) sTil p q = 0 := by
    rw [senseNormalMatrix_colFour_apply (by decide) (by decide)]
    simp only [hnotdvd, and_false, ↓reduceIte]
  have hsum_entry : ∀ S : Finset (Grid2D 8),
      senseNormalMatrix S sTil p q = ∑ ν ∈ S, (dftOmega 8) ^ (ν.2 : ℤ) := by
    intro S
    rw [senseNormalMatrix_apply_eq, hinner_pq, mul_one, Matrix.mul_apply]
    have hsub_term : ∀ ν : Grid2D 8,
        ((centeredDFT2D 8)ᴴ * samplingProj S) p ν * centeredDFT2D 8 ν q =
          if ν ∈ S then (dftOmega 8) ^ (ν.2 : ℤ) else 0 := fun ν ↦ by
      rw [samplingProj_def, Matrix.mul_diagonal, Matrix.conjTranspose_apply, centeredDFT2D_apply,
        centeredDFT2D_apply]
      by_cases hν : ν ∈ S
      · simp only [hν, ↓reduceIte, mul_one, star_dftOmega_zpow,
          ← zpow_add₀ (dftOmega_ne_zero 8)]
        congr 1; dsimp only [p, q]; ring
      · simp [hν]
    simp_rw [hsub_term, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcol_sum : (∑ ν ∈ colFourSubgrid 8, (dftOmega 8) ^ (ν.2 : ℤ)) = 0 :=
    (hsum_entry (colFourSubgrid 8)).symm.trans hcol0
  have hsdiff : ΛP = colFourSubgrid 8 ∪ (acsSubgrid 8 5 \ colFourSubgrid 8) := by
    dsimp only [ΛP]; rw [show 3 + 3 - 1 = 5 by decide, Finset.union_sdiff_self_eq_union]
  have hdisj : Disjoint (colFourSubgrid 8) (acsSubgrid 8 5 \ colFourSubgrid 8) :=
    disjoint_sdiff_self_right
  let gN2 : Grid1D 8 := ⟨-2, by rw [mem_centeredGrid1D]; omega⟩
  let gN1 : Grid1D 8 := ⟨-1, by rw [mem_centeredGrid1D]; omega⟩
  let g0 : Grid1D 8 := ⟨0, zero_mem_centeredGrid1D (by decide)⟩
  let g1 : Grid1D 8 := ⟨1, by rw [mem_centeredGrid1D]; omega⟩
  let g2 : Grid1D 8 := ⟨2, by rw [mem_centeredGrid1D]; omega⟩
  let row5 : Finset (Grid1D 8) := {gN2, gN1, g0, g1, g2}
  let col4 : Finset (Grid1D 8) := {gN2, gN1, g1, g2}
  have hdiff_set : acsSubgrid 8 5 \ colFourSubgrid 8 = row5 ×ˢ col4 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_sdiff, mem_acsSubgrid, mem_centeredGrid2D, mem_centeredGrid1D,
      mem_colFourSubgrid, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff, row5, col4, gN2, gN1, g0, g1, g2]
    constructor
    · rintro ⟨⟨ha, hb⟩, h4⟩
      have hb0 : (b : ℤ) ≠ 0 := fun hz ↦ h4 (hz ▸ dvd_zero _)
      exact ⟨by omega, by omega⟩
    · rintro ⟨ha, hb⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hb with h | h | h | h <;> rw [h] <;> norm_num
  have hcos_sum1 : (dftOmega 8) ^ (-1 : ℤ) + (dftOmega 8) ^ (1 : ℤ) = (Real.sqrt 2 : ℂ) := by
    have h1 : (dftOmega 8) ^ (1 : ℤ) =
        (Real.cos (Real.pi / 4) : ℂ) - (Real.sin (Real.pi / 4) : ℂ) * Complex.I := by
      have harg : (-2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ)) =
          ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [zpow_one, dftOmega_def, harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hneg1 : (dftOmega 8) ^ (-1 : ℤ) =
        (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I := by
      have harg : -(-2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ)) =
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [zpow_neg_one, dftOmega_def, ← Complex.exp_neg, harg, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hneg1, h1]
    have hadd : ((Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I) +
        ((Real.cos (Real.pi / 4) : ℂ) - (Real.sin (Real.pi / 4) : ℂ) * Complex.I) =
        (2 : ℂ) * (Real.cos (Real.pi / 4) : ℂ) := by ring
    rw [hadd, Real.cos_pi_div_four]; push_cast; ring
  have hcos_sum2 : (dftOmega 8) ^ (-2 : ℤ) + (dftOmega 8) ^ (2 : ℤ) = 0 := by
    have h2 : (dftOmega 8) ^ (2 : ℤ) = -Complex.I := by
      rw [dftOmega_def, ← Complex.exp_int_mul]
      have harg : (2 : ℤ) * (-2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ)) =
          -(Real.pi / 2 * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]; norm_num
    have hneg2 : (dftOmega 8) ^ (-2 : ℤ) = Complex.I := by
      rw [zpow_neg, h2]; norm_num
    rw [hneg2, h2]; ring
  have hdiff_sum : (∑ ν ∈ acsSubgrid 8 5 \ colFourSubgrid 8, (dftOmega 8) ^ (ν.2 : ℤ)) =
      5 * (Real.sqrt 2 : ℂ) := by
    rw [hdiff_set, Finset.sum_product]; dsimp only
    have hn2_n1 : gN2 ≠ gN1 := Subtype.ext_iff.ne.mpr (by decide)
    have hn2_0 : gN2 ≠ g0 := Subtype.ext_iff.ne.mpr (by decide)
    have hn2_1 : gN2 ≠ g1 := Subtype.ext_iff.ne.mpr (by decide)
    have hn2_2 : gN2 ≠ g2 := Subtype.ext_iff.ne.mpr (by decide)
    have hn1_0 : gN1 ≠ g0 := Subtype.ext_iff.ne.mpr (by decide)
    have hn1_1 : gN1 ≠ g1 := Subtype.ext_iff.ne.mpr (by decide)
    have hn1_2 : gN1 ≠ g2 := Subtype.ext_iff.ne.mpr (by decide)
    have h0_1 : g0 ≠ g1 := Subtype.ext_iff.ne.mpr (by decide)
    have h0_2 : g0 ≠ g2 := Subtype.ext_iff.ne.mpr (by decide)
    have h1_2 : g1 ≠ g2 := Subtype.ext_iff.ne.mpr (by decide)
    have hinner : (∑ b ∈ col4, (dftOmega 8) ^ (b : ℤ)) = (Real.sqrt 2 : ℂ) := by
      simp only [col4]
      rw [Finset.sum_insert (by simp [hn2_n1, hn2_1, hn2_2]),
        Finset.sum_insert (by simp [hn1_1, hn1_2]), Finset.sum_pair h1_2]
      calc (dftOmega 8) ^ (gN2 : ℤ) + ((dftOmega 8) ^ (gN1 : ℤ) +
            ((dftOmega 8) ^ (g1 : ℤ) + (dftOmega 8) ^ (g2 : ℤ)))
        _ = ((dftOmega 8) ^ (-2 : ℤ) + (dftOmega 8) ^ (2 : ℤ)) +
            ((dftOmega 8) ^ (-1 : ℤ) + (dftOmega 8) ^ (1 : ℤ)) := by
            simp only [gN2, gN1, g1, g2]; ring
        _ = (Real.sqrt 2 : ℂ) := by rw [hcos_sum2, hcos_sum1, zero_add]
    simp_rw [hinner, Finset.sum_const]
    have hcard : row5.card = 5 := by
      simp only [row5]
      rw [Finset.card_insert_of_notMem (by simp [hn2_n1, hn2_0, hn2_1, hn2_2]),
        Finset.card_insert_of_notMem (by simp [hn1_0, hn1_1, hn1_2]),
        Finset.card_insert_of_notMem (by simp [h0_1, h0_2]), Finset.card_pair h1_2]
    rw [hcard, nsmul_eq_mul]; norm_num
  have hunion_ne : senseNormalMatrix ΛP sTil p q ≠ 0 := by
    rw [hsum_entry ΛP, hsdiff, Finset.sum_union hdisj, hcol_sum, zero_add, hdiff_sum]
    exact mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  let q10 : Grid2D 8 := (g1, g0)
  let q11 : Grid2D 8 := (g1, g1)
  have hmode : ∀ (a b : ℤ), 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 → ∀ ν : Grid2D 8,
      (∑ n : Grid2D 8, centeredDFT2D 8 ν n *
        ((dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)) =
        if (ν.1 : ℤ) = a ∧ (ν.2 : ℤ) = b then 1 else 0 := by
    intro a b ha0 ha2 hb0 hb2 ν
    have hterm : ∀ n : Grid2D 8, centeredDFT2D 8 ν n *
        ((dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹) =
        ((8 : ℂ) ^ 2)⁻¹ * ((dftOmega 8) ^ (((ν.1 : ℤ) - a) * (n.1 : ℤ)) *
          (dftOmega 8) ^ (((ν.2 : ℤ) - b) * (n.2 : ℤ))) := fun n ↦ by
      rw [centeredDFT2D_apply]
      have hz : (dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
          (dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ))) =
          (dftOmega 8) ^ (((ν.1 : ℤ) - a) * (n.1 : ℤ)) *
            (dftOmega 8) ^ (((ν.2 : ℤ) - b) * (n.2 : ℤ)) := by
        rw [← zpow_add₀ (dftOmega_ne_zero 8), ← zpow_add₀ (dftOmega_ne_zero 8)]
        congr 1; ring
      calc (dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
            ((dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)
        _ = ((8 : ℂ) ^ 2)⁻¹ *
              ((dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
                (dftOmega 8) ^ (-(a * (n.1 : ℤ) + b * (n.2 : ℤ)))) := by ring
        _ = ((8 : ℂ) ^ 2)⁻¹ * ((dftOmega 8) ^ (((ν.1 : ℤ) - a) * (n.1 : ℤ)) *
              (dftOmega 8) ^ (((ν.2 : ℤ) - b) * (n.2 : ℤ))) := by rw [hz]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_dftOmega_zpow_mul, sum_dftOmega_zpow_mul]
    have hν1 := mem_centeredGrid1D.mp ν.1.2
    have hν2 := mem_centeredGrid1D.mp ν.2.2
    have hd1 : (8 : ℤ) ∣ ((ν.1 : ℤ) - a) ↔ (ν.1 : ℤ) = a :=
      ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ by rw [h, sub_self]; exact dvd_zero _⟩
    have hd2 : (8 : ℤ) ∣ ((ν.2 : ℤ) - b) ↔ (ν.2 : ℤ) = b :=
      ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ by rw [h, sub_self]; exact dvd_zero _⟩
    by_cases h1 : (ν.1 : ℤ) = a <;> by_cases h2 : (ν.2 : ℤ) = b
    · simp [h1, h2]; norm_num
    · have hnd2 : ¬ (8 : ℤ) ∣ ((ν.2 : ℤ) - b) := fun h ↦ h2 (hd2.mp h)
      simp [h1, h2, hnd2]
    · have hnd1 : ¬ (8 : ℤ) ∣ ((ν.1 : ℤ) - a) := fun h ↦ h1 (hd1.mp h)
      simp [h1, h2, hnd1]
    · have hnd1 : ¬ (8 : ℤ) ∣ ((ν.1 : ℤ) - a) := fun h ↦ h1 (hd1.mp h)
      simp [h1, h2, hnd1]
  have hy0_val : ∀ ν : Grid2D 8,
      y 0 ν = (if ν = p then 1 else 0) + (if ν = q then 1 else 0) := fun ν ↦ by
    dsimp only [y]; rw [kSpaceData_apply, Matrix.mulVec, dotProduct]
    have hsplit : (∑ n : Grid2D 8, centeredDFT2D 8 ν n * (m * s 0) n) =
        (∑ n : Grid2D 8, centeredDFT2D 8 ν n *
          ((dftOmega 8) ^ (-((0 : ℤ) * (n.1 : ℤ) + (0 : ℤ) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)) +
        (∑ n : Grid2D 8, centeredDFT2D 8 ν n *
          ((dftOmega 8) ^ (-((0 : ℤ) * (n.1 : ℤ) + (1 : ℤ) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Pi.mul_apply, hs0 n, mul_one, m]
      calc centeredDFT2D 8 ν n * ((1 + (dftOmega 8) ^ (-(n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)
        _ = centeredDFT2D 8 ν n * (1 * ((8 : ℂ) ^ 2)⁻¹) +
            centeredDFT2D 8 ν n * ((dftOmega 8) ^ (-(n.2 : ℤ)) * ((8 : ℂ) ^ 2)⁻¹) := by ring
        _ = centeredDFT2D 8 ν n * ((dftOmega 8) ^ (-((0 : ℤ) * (n.1 : ℤ) + (0 : ℤ) * (n.2 : ℤ))) *
              ((8 : ℂ) ^ 2)⁻¹) +
            centeredDFT2D 8 ν n * ((dftOmega 8) ^ (-((0 : ℤ) * (n.1 : ℤ) + (1 : ℤ) * (n.2 : ℤ))) *
              ((8 : ℂ) ^ 2)⁻¹) := by simp
    rw [hsplit, hmode 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hmode 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hp_iff : ((ν.1 : ℤ) = 0 ∧ (ν.2 : ℤ) = 0) ↔ ν = p := by
      rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
    have hq_iff : ((ν.1 : ℤ) = 0 ∧ (ν.2 : ℤ) = 1) ↔ ν = q := by
      rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
    simp [hp_iff, hq_iff]
  have hy1_val : ∀ ν : Grid2D 8,
      y 1 ν = (if ν = q10 then 1 else 0) + (if ν = q11 then 1 else 0) := fun ν ↦ by
    dsimp only [y]; rw [kSpaceData_apply, Matrix.mulVec, dotProduct]
    have hsplit : (∑ n : Grid2D 8, centeredDFT2D 8 ν n * (m * s 1) n) =
        (∑ n : Grid2D 8, centeredDFT2D 8 ν n *
          ((dftOmega 8) ^ (-((1 : ℤ) * (n.1 : ℤ) + (0 : ℤ) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)) +
        (∑ n : Grid2D 8, centeredDFT2D 8 ν n *
          ((dftOmega 8) ^ (-((1 : ℤ) * (n.1 : ℤ) + (1 : ℤ) * (n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Pi.mul_apply, hs1 n, m]
      have hz : (dftOmega 8) ^ (-(n.2 : ℤ)) * (dftOmega 8) ^ (-(n.1 : ℤ)) =
          (dftOmega 8) ^ (-((1 : ℤ) * (n.1 : ℤ) + (1 : ℤ) * (n.2 : ℤ))) := by
        rw [← zpow_add₀ (dftOmega_ne_zero 8)]; congr 1; ring
      calc centeredDFT2D 8 ν n * ((1 + (dftOmega 8) ^ (-(n.2 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹ *
            (dftOmega 8) ^ (-(n.1 : ℤ)))
        _ = centeredDFT2D 8 ν n * ((dftOmega 8) ^ (-(n.1 : ℤ)) * ((8 : ℂ) ^ 2)⁻¹) +
            centeredDFT2D 8 ν n * (((dftOmega 8) ^ (-(n.2 : ℤ)) *
              (dftOmega 8) ^ (-(n.1 : ℤ))) * ((8 : ℂ) ^ 2)⁻¹) := by ring
        _ = centeredDFT2D 8 ν n * ((dftOmega 8) ^ (-((1 : ℤ) * (n.1 : ℤ) + (0 : ℤ) * (n.2 : ℤ))) *
              ((8 : ℂ) ^ 2)⁻¹) +
            centeredDFT2D 8 ν n * ((dftOmega 8) ^ (-((1 : ℤ) * (n.1 : ℤ) + (1 : ℤ) * (n.2 : ℤ))) *
              ((8 : ℂ) ^ 2)⁻¹) := by rw [hz]; simp
    rw [hsplit, hmode 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hmode 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have h10_iff : ((ν.1 : ℤ) = 1 ∧ (ν.2 : ℤ) = 0) ↔ ν = q10 := by
      rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
    have h11_iff : ((ν.1 : ℤ) = 1 ∧ (ν.2 : ℤ) = 1) ↔ ν = q11 := by
      rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
    simp [h10_iff, h11_iff]
  have hp_mem : p ∈ ΛP := Finset.mem_union_right _ (by
    rw [show 3 + 3 - 1 = 5 by decide, mem_acsSubgrid, mem_centeredGrid2D]
    simp [p, mem_centeredGrid1D])
  have hq_mem : q ∈ ΛP := Finset.mem_union_right _ (by
    rw [show 3 + 3 - 1 = 5 by decide, mem_acsSubgrid, mem_centeredGrid2D]
    simp [q, mem_centeredGrid1D])
  have hq10_mem : q10 ∈ ΛP := Finset.mem_union_right _ (by
    rw [show 3 + 3 - 1 = 5 by decide, mem_acsSubgrid, mem_centeredGrid2D]
    simp [q10, g1, g0, mem_centeredGrid1D])
  have hq11_mem : q11 ∈ ΛP := Finset.mem_union_right _ (by
    rw [show 3 + 3 - 1 = 5 by decide, mem_acsSubgrid, mem_centeredGrid2D]
    simp [q11, g1, mem_centeredGrid1D])
  have hp_col : p ∈ colFourSubgrid 8 := by rw [mem_colFourSubgrid]; simp [p]
  have hq_ncol : q ∉ colFourSubgrid 8 := by rw [mem_colFourSubgrid]; dsimp only [q]; norm_num
  have hq10_col : q10 ∈ colFourSubgrid 8 := by rw [mem_colFourSubgrid]; simp [q10, g0]
  have hq11_ncol : q11 ∉ colFourSubgrid 8 := by
    rw [mem_colFourSubgrid]; dsimp only [q11, g1]; norm_num
  have hqp : q ≠ p := fun h ↦ hq_ncol (h ▸ hp_col)
  have h11_10 : q11 ≠ q10 := fun h ↦ hq11_ncol (h ▸ hq10_col)
  have hpy0 : samplingProj (colFourSubgrid 8) *ᵥ yP 0 = fun ν ↦ if ν = p then 1 else 0 := by
    funext ν; dsimp only [yP]
    rw [samplingProj_mulVec_apply, samplingProj_mulVec_apply]
    by_cases hν : ν = p
    · subst hν; simp [hp_col, hp_mem, hy0_val, hqp.symm]
    · by_cases hνc : ν ∈ colFourSubgrid 8
      · have hnq : ν ≠ q := fun h ↦ hq_ncol (h ▸ hνc)
        by_cases hνP : ν ∈ ΛP <;> simp [hνc, hνP, hy0_val ν, hν, hnq]
      · simp [hνc, hν]
  have hpy1 : samplingProj (colFourSubgrid 8) *ᵥ yP 1 = fun ν ↦ if ν = q10 then 1 else 0 := by
    funext ν; dsimp only [yP]
    rw [samplingProj_mulVec_apply, samplingProj_mulVec_apply]
    by_cases hν : ν = q10
    · subst hν; simp [hq10_col, hq10_mem, hy1_val, h11_10.symm]
    · by_cases hνc : ν ∈ colFourSubgrid 8
      · have hnq : ν ≠ q11 := fun h ↦ hq11_ncol (h ▸ hνc)
        by_cases hνP : ν ∈ ΛP <;> simp [hνc, hνP, hy1_val ν, hν, hnq]
      · simp [hνc, hν]
  have hrhs_col : ∀ (k : Grid1D 8) (l₀ : Grid1D (8 / 4)) (t : Fin 4),
      alg4BlockRHS 8 sTil yP k l₀ t = (8 * (Real.sqrt 2 : ℂ))⁻¹ := fun k l₀ t ↦ by
    rw [alg4BlockRHS_def]; dsimp only
    let r := colFourBlockIndex 8 k l₀ t
    have hi0 : (centeredIDFT2D 8 *ᵥ (samplingProj (colFourSubgrid 8) *ᵥ yP 0)) r =
        ((8 : ℂ) ^ 2)⁻¹ := by
      rw [hpy0, Matrix.mulVec, dotProduct, Finset.sum_eq_single p
        (fun ν _ hν ↦ by simp [hν]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [centeredIDFT2D_apply, p]
    have hi1 : (centeredIDFT2D 8 *ᵥ (samplingProj (colFourSubgrid 8) *ᵥ yP 1)) r =
        ((8 : ℂ) ^ 2)⁻¹ * (dftOmega 8) ^ (-(r.1 : ℤ)) := by
      rw [hpy1, Matrix.mulVec, dotProduct, Finset.sum_eq_single q10
        (fun ν _ hν ↦ by simp [hν]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [centeredIDFT2D_apply, q10, g1, g0]
    have ht0 : star (sTil 0 r) *
        (centeredIDFT2D 8 *ᵥ (samplingProj (colFourSubgrid 8) *ᵥ yP 0)) r =
        (Real.sqrt 2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ := by
      rw [hi0, hsTil_eq, hs0 r, mul_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have ht1 : star (sTil 1 r) *
        (centeredIDFT2D 8 *ᵥ (samplingProj (colFourSubgrid 8) *ᵥ yP 1)) r =
        (Real.sqrt 2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ := by
      rw [hi1, hsTil_eq, hs1 r, star_mul, star_dftOmega_zpow, neg_neg, star_inv₀,
        Complex.star_def, Complex.conj_ofReal]
      have hmul : (dftOmega 8) ^ (r.1 : ℤ) * (dftOmega 8) ^ (-(r.1 : ℤ)) = 1 := by
        rw [← zpow_add₀ (dftOmega_ne_zero 8), add_neg_cancel, zpow_zero]
      calc (dftOmega 8) ^ (r.1 : ℤ) * (Real.sqrt 2 : ℂ)⁻¹ *
            (((8 : ℂ) ^ 2)⁻¹ * (dftOmega 8) ^ (-(r.1 : ℤ)))
        _ = (Real.sqrt 2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ *
              ((dftOmega 8) ^ (r.1 : ℤ) * (dftOmega 8) ^ (-(r.1 : ℤ))) := by ring
        _ = (Real.sqrt 2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ := by rw [hmul, mul_one]
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.star_apply, Fin.sum_univ_two]
    change 4 * (star (sTil 0 r) *
        (centeredIDFT2D 8 *ᵥ (samplingProj (colFourSubgrid 8) *ᵥ yP 0)) r +
      star (sTil 1 r) *
        (centeredIDFT2D 8 *ᵥ (samplingProj (colFourSubgrid 8) *ᵥ yP 1)) r) =
      (8 * (Real.sqrt 2 : ℂ))⁻¹
    rw [ht0, ht1]
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt_ne]
    norm_num
  let κ : ℂ := (2 : ℂ) / (65 * (Real.sqrt 2 : ℂ))
  have halg_const : ∀ r : Grid2D 8, alg4SolveColFour 8 (by decide) 1 sTil yP r = κ := by
    intro r
    rw [alg4SolveColFour_def]; dsimp only
    let k := ((colFourBlockEquiv 8 (by decide)).symm r).1
    let l₀ := ((colFourBlockEquiv 8 (by decide)).symm r).2.1
    let t := ((colFourBlockEquiv 8 (by decide)).symm r).2.2
    have hblk_eq : (alg4BlockMatrix 8 1 sTil k l₀ *ᵥ fun _ : Fin 4 ↦ κ) =
        alg4BlockRHS 8 sTil yP k l₀ := by
      funext a
      rw [hrhs_col k l₀ a, Matrix.mulVec, dotProduct]
      have hdiag : ∀ b : Fin 4, alg4BlockMatrix 8 1 sTil k l₀ a b =
          (if a = b then (4 * 1 / (8 : ℝ) ^ 2 : ℂ) else 0) + 1 := fun b ↦ by
        rw [alg4BlockMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.of_apply]
        have hcol_inner : (∑ j : Fin 2,
            star (sTil j (colFourBlockIndex 8 k l₀ a)) *
              sTil j (colFourBlockIndex 8 k l₀ b)) = 1 := by
          have hk_eq : ∀ u : Fin 4, (colFourBlockIndex 8 k l₀ u).1 = k := fun _ ↦ rfl
          simp only [hsTil_eq, hk_eq, hs0, hs1, Fin.sum_univ_two, mul_one, star_mul,
            star_dftOmega_zpow, neg_neg, star_inv₀]
          simp only [Complex.star_def, Complex.conj_ofReal, map_one, one_mul]
          have hmul : (dftOmega 8) ^ (k : ℤ) * (dftOmega 8) ^ (-(k : ℤ)) = 1 := by
            rw [← zpow_add₀ (dftOmega_ne_zero 8), add_neg_cancel, zpow_zero]
          have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
            push_cast; rfl
          calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
                (dftOmega 8) ^ (k : ℤ) * (Real.sqrt 2 : ℂ)⁻¹ *
                  ((Real.sqrt 2 : ℂ)⁻¹ * (dftOmega 8) ^ (-(k : ℤ)))
            _ = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * (1 +
                  (dftOmega 8) ^ (k : ℤ) * (dftOmega 8) ^ (-(k : ℤ))) := by ring
            _ = (2 : ℂ)⁻¹ * (1 + 1) := by rw [hsq, hmul]
            _ = 1 := by norm_num
        rw [hcol_inner]
        by_cases hab : a = b <;> simp [hab]
      simp_rw [hdiag, add_mul, one_mul, Finset.sum_add_distrib]
      have hite : (∑ b : Fin 4, (if a = b then (4 * 1 / (8 : ℝ) ^ 2 : ℂ) else 0) * κ) =
          (4 * 1 / (8 : ℝ) ^ 2 : ℂ) * κ := by
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      rw [hite, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      dsimp only [κ]; field_simp [hsqrt_ne]; norm_num
    have hdet : IsUnit (alg4BlockMatrix 8 1 sTil k l₀).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hblock_unit k l₀)
    have hinv : (alg4BlockMatrix 8 1 sTil k l₀)⁻¹ *ᵥ alg4BlockRHS 8 sTil yP k l₀ =
        fun _ : Fin 4 ↦ κ := by
      rw [← hblk_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    exact congrFun hinv t
  have halg_ne : alg4SolveColFour 8 (by decide) 1 sTil yP ≠ 0 := by
    intro h0
    have hp0 := congrFun h0 p
    rw [halg_const p, Pi.zero_apply] at hp0
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact absurd hp0 (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hsqrt_ne))
  have hsolves : senseRegMatrix 1 (colFourSubgrid 8) sTil *ᵥ
      alg4SolveColFour 8 (by decide) 1 sTil yP = senseRHS (colFourSubgrid 8) sTil yP :=
    (alg4SolveColFour_solves_riesig (by decide : 8 ∣ 8) 1 sTil yP hblock_unit).2.1
  have hfail : senseRegMatrix 1 ΛP sTil *ᵥ alg4SolveColFour 8 (by decide) 1 sTil yP ≠
      senseRHS ΛP sTil yP := by
    let Δ : Finset (Grid2D 8) := acsSubgrid 8 5 \ colFourSubgrid 8
    have hdft_Δ : ∀ (j : Fin 2) (ν : Grid2D 8), ν ∈ Δ →
        (centeredDFT2D 8 *ᵥ (sTil j * alg4SolveColFour 8 (by decide) 1 sTil yP)) ν = 0 := by
      intro j ν hν
      have hν2_nz : (ν.2 : ℤ) ≠ 0 := fun h0 ↦
        (Finset.mem_sdiff.mp hν).2 (by rw [mem_colFourSubgrid, h0]; exact dvd_zero _)
      have hν2_ndvd : ¬ (8 : ℤ) ∣ (ν.2 : ℤ) := by
        have hbd := mem_centeredGrid1D.mp ν.2.2
        rintro ⟨t, ht⟩; omega
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ n : Grid2D 8, centeredDFT2D 8 ν n *
          (sTil j * alg4SolveColFour 8 (by decide) 1 sTil yP) n =
          ((Real.sqrt 2 : ℂ)⁻¹ * κ) *
            ((dftOmega 8) ^ (((ν.1 : ℤ) - if j = 0 then 0 else 1) * (n.1 : ℤ)) *
              (dftOmega 8) ^ ((ν.2 : ℤ) * (n.2 : ℤ))) := fun n ↦ by
        rw [Pi.mul_apply, halg_const n, hsTil_eq, centeredDFT2D_apply]
        by_cases hj : j = 0
        · subst hj
          simp only [hs0 n, mul_one, ↓reduceIte, sub_zero]
          rw [zpow_add₀ (dftOmega_ne_zero 8)]; ring
        · have hj1 : j = 1 := by omega
          subst hj1
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [hs1 n, h10, ↓reduceIte]
          have hz : (dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
              (dftOmega 8) ^ (-(n.1 : ℤ)) =
              (dftOmega 8) ^ (((ν.1 : ℤ) - 1) * (n.1 : ℤ)) *
                (dftOmega 8) ^ ((ν.2 : ℤ) * (n.2 : ℤ)) := by
            rw [← zpow_add₀ (dftOmega_ne_zero 8), ← zpow_add₀ (dftOmega_ne_zero 8)]
            congr 1; ring
          calc (dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
                ((Real.sqrt 2 : ℂ)⁻¹ * (dftOmega 8) ^ (-(n.1 : ℤ)) * κ)
            _ = ((Real.sqrt 2 : ℂ)⁻¹ * κ) *
                  ((dftOmega 8) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) *
                    (dftOmega 8) ^ (-(n.1 : ℤ))) := by ring
            _ = ((Real.sqrt 2 : ℂ)⁻¹ * κ) *
                  ((dftOmega 8) ^ (((ν.1 : ℤ) - 1) * (n.1 : ℤ)) *
                    (dftOmega 8) ^ ((ν.2 : ℤ) * (n.2 : ℤ))) := by rw [hz]
      simp_rw [hterm]
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sum_dftOmega_zpow_mul (N := 8) (ν.2 : ℤ)]
      simp [hν2_ndvd]
    have hΔ_zero : senseNormalMatrix Δ sTil *ᵥ alg4SolveColFour 8 (by decide) 1 sTil yP = 0 := by
      rw [senseNormalMatrix_mulVec_eq_zero_iff]
      intro j; funext ν
      rw [senseCoilMatrix_mulVec, samplingProj_mulVec_apply]
      by_cases hν : ν ∈ Δ
      · simp [hν, hdft_Δ j ν hν]
      · simp [hν]
    have hsplit_mat : senseRegMatrix 1 ΛP sTil =
        senseRegMatrix 1 (colFourSubgrid 8) sTil + senseNormalMatrix Δ sTil := by
      ext a b
      rw [Matrix.add_apply, senseRegMatrix_def, senseRegMatrix_def, Matrix.add_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        senseNormalMatrix_apply_eq, senseNormalMatrix_apply_eq, senseNormalMatrix_apply_eq]
      have hkernel : ((centeredDFT2D 8)ᴴ * samplingProj ΛP * centeredDFT2D 8) a b =
          ((centeredDFT2D 8)ᴴ * samplingProj (colFourSubgrid 8) * centeredDFT2D 8) a b +
            ((centeredDFT2D 8)ᴴ * samplingProj Δ * centeredDFT2D 8) a b := by
        have hproj : samplingProj ΛP = samplingProj (colFourSubgrid 8) + samplingProj Δ := by
          ext u v
          by_cases huv : u = v
          · subst huv
            by_cases h1 : u ∈ colFourSubgrid 8 <;> by_cases h2 : u ∈ Δ
            · exact absurd h2 (fun hm ↦ (Finset.mem_sdiff.mp hm).2 h1)
            · have hΛ : u ∈ ΛP := hsdiff ▸ Finset.mem_union_left _ h1
              simp [h1, h2, hΛ]
            · have hΛ : u ∈ ΛP := hsdiff ▸ Finset.mem_union_right _ h2
              simp [h1, h2, hΛ]
            · have hΛ : u ∉ ΛP := by rw [hsdiff, Finset.mem_union]; exact fun h ↦ h.elim h1 h2
              simp [h1, h2, hΛ]
          · simp [samplingProj_def, huv]
        rw [hproj, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      rw [hkernel]; ring
    have hsplit_rhs : senseRHS ΛP sTil yP =
        senseRHS (colFourSubgrid 8) sTil yP + senseRHS Δ sTil yP := by
      rw [senseRHS_def, senseRHS_def, senseRHS_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hproj_y : samplingProj ΛP *ᵥ yP j =
          samplingProj (colFourSubgrid 8) *ᵥ yP j + samplingProj Δ *ᵥ yP j := by
        funext ν
        rw [Pi.add_apply, samplingProj_mulVec_apply, samplingProj_mulVec_apply,
          samplingProj_mulVec_apply]
        by_cases h1 : ν ∈ colFourSubgrid 8 <;> by_cases h2 : ν ∈ Δ
        · exact absurd h2 (fun hm ↦ (Finset.mem_sdiff.mp hm).2 h1)
        · have hΛ : ν ∈ ΛP := hsdiff ▸ Finset.mem_union_left _ h1
          simp [h1, h2, hΛ]
        · have hΛ : ν ∈ ΛP := hsdiff ▸ Finset.mem_union_right _ h2
          simp [h1, h2, hΛ]
        · have hΛ : ν ∉ ΛP := by rw [hsdiff, Finset.mem_union]; exact fun h ↦ h.elim h1 h2
          simp [h1, h2, hΛ]
      ext a
      rw [Pi.add_apply, conjTranspose_senseCoilMatrix_mulVec, conjTranspose_senseCoilMatrix_mulVec,
        conjTranspose_senseCoilMatrix_mulVec]
      simp_rw [samplingProj_mulVec_idem]
      have hmul : centeredIDFT2D 8 *ᵥ (samplingProj ΛP *ᵥ yP j) =
          centeredIDFT2D 8 *ᵥ (samplingProj (colFourSubgrid 8) *ᵥ yP j) +
            centeredIDFT2D 8 *ᵥ (samplingProj Δ *ᵥ yP j) := by
        rw [hproj_y, Matrix.mulVec_add]
      rw [hmul]; simp [Pi.add_apply, mul_add]
    have hrhs_Δ : senseRHS Δ sTil yP p ≠ 0 := by
      have hqp : q ≠ p := fun h ↦ hq_ncol (h ▸ hp_col)
      have h11_10 : q11 ≠ q10 := fun h ↦ hq11_ncol (h ▸ hq10_col)
      have hΔy0 : samplingProj Δ *ᵥ yP 0 = fun ν ↦ if ν = q then 1 else 0 := by
        funext ν; dsimp only [yP]
        rw [samplingProj_mulVec_apply, samplingProj_mulVec_apply]
        have hqΔ : q ∈ Δ := Finset.mem_sdiff.mpr ⟨by
          rw [mem_acsSubgrid, mem_centeredGrid2D]; simp [q, mem_centeredGrid1D], hq_ncol⟩
        by_cases hν : ν = q
        · subst hν; simp [hqΔ, hq_mem, hy0_val, hqp]
        · by_cases hνΔ : ν ∈ Δ
          · have hnp : ν ≠ p := fun h ↦ (Finset.mem_sdiff.mp hνΔ).2 (h ▸ hp_col)
            by_cases hνP : ν ∈ ΛP <;> simp [hνΔ, hνP, hy0_val ν, hν, hnp]
          · simp [hνΔ, hν]
      have hΔy1 : samplingProj Δ *ᵥ yP 1 = fun ν ↦ if ν = q11 then 1 else 0 := by
        funext ν; dsimp only [yP]
        rw [samplingProj_mulVec_apply, samplingProj_mulVec_apply]
        have h11Δ : q11 ∈ Δ := Finset.mem_sdiff.mpr ⟨by
          rw [mem_acsSubgrid, mem_centeredGrid2D]; simp [q11, g1, mem_centeredGrid1D], hq11_ncol⟩
        by_cases hν : ν = q11
        · subst hν; simp [h11Δ, hq11_mem, hy1_val, h11_10]
        · by_cases hνΔ : ν ∈ Δ
          · have hn10 : ν ≠ q10 := fun h ↦ (Finset.mem_sdiff.mp hνΔ).2 (h ▸ hq10_col)
            by_cases hνP : ν ∈ ΛP <;> simp [hνΔ, hνP, hy1_val ν, hν, hn10]
          · simp [hνΔ, hν]
      rw [senseRHS_eq_smul_sum_idft, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Fin.sum_univ_two]
      have hid0 : (centeredIDFT2D 8 *ᵥ (samplingProj Δ *ᵥ yP 0)) p = ((8 : ℂ) ^ 2)⁻¹ := by
        rw [hΔy0, Matrix.mulVec, dotProduct, Finset.sum_eq_single q
          (fun ν _ hν ↦ by simp [hν]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [centeredIDFT2D_apply, p]
      have hid1 : (centeredIDFT2D 8 *ᵥ (samplingProj Δ *ᵥ yP 1)) p = ((8 : ℂ) ^ 2)⁻¹ := by
        rw [hΔy1, Matrix.mulVec, dotProduct, Finset.sum_eq_single q11
          (fun ν _ hν ↦ by simp [hν]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [centeredIDFT2D_apply, p]
      have hp1 : (p.1 : ℤ) = 0 := rfl
      simp only [Pi.mul_apply, Pi.star_apply, hid0, hid1, hsTil_fst_zero _ hp1, star_inv₀,
        Complex.star_def, Complex.conj_ofReal]
      have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      intro h0
      rw [Nat.cast_ofNat] at h0
      have h8ne : ((8 : ℂ) ^ 2) ≠ 0 := by norm_num
      have hval : ((8 : ℂ) ^ 2) *
          ((Real.sqrt 2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * ((8 : ℂ) ^ 2)⁻¹) = 2 * (Real.sqrt 2 : ℂ)⁻¹ := by
        field_simp [h8ne, hsqrt_ne]; ring
      rw [h0] at hval
      exact absurd hval.symm (mul_ne_zero (by norm_num) (inv_ne_zero hsqrt_ne))
    intro heq
    rw [hsplit_mat, Matrix.add_mulVec, hsolves, hΔ_zero, add_zero, hsplit_rhs] at heq
    have h0 := congrFun heq p
    simp only [Pi.add_apply] at h0
    exact hrhs_Δ
      (add_left_cancel ((add_zero (senseRHS (colFourSubgrid 8) sTil yP p)).trans h0)).symm
  exact ⟨le_rfl, hacs_sub, hne_univ, hc_ne, hsTil_norm, hblock_unit, hreg_unit, rfl, hnotdvd,
    hcol0, hunion_ne, halg_ne, hsolves, hfail⟩

end ColFourCounterexample

end Papers.arxiv_2403_12611
