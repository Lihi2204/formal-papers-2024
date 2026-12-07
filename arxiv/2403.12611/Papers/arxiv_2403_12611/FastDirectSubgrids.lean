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

public import Papers.arxiv_2403_12611.MoccaAndSense

/-!
# Structured Subgrids, Kronecker Projections, and 1D Partial-DFT Aliasing Identities

Subsampling subgrids and 1D/2D partial-DFT aliasing identities underlying the fast direct
SENSE block solvers (`Algorithm 3.6` and `Remark 3.7(1)`):

1. **Structured subgrids and diagonal projections**: `colFourSubgrid` ($\Lambda_{\mathcal{P}_1}$),
   `colFourProj1D` ($\mathbf{P}_1$), `twoGridSubgrid` ($2\Lambda_{N/2}$), `colTwoProj1D`
   ($\mathbf{P}_2$), cardinalities $N^2 / 4$, and Kronecker decompositions of `samplingProj`.
2. **Exact 1D partial-DFT aliasing identities**:
   `conjTranspose_centeredDFT1D_mul_colFourProj1D_mul_centeredDFT1D` and
   `conjTranspose_centeredDFT1D_mul_colTwoProj1D_mul_centeredDFT1D`, plus the general entrywise
   normal-matrix identity `senseNormalMatrix_apply_eq`.

## Main declarations

- `Papers.«arxiv-2403.12611».eq_of_dvd_of_abs_lt`,
  `Papers.«arxiv-2403.12611».senseNormalMatrix_apply_eq`.
- `Papers.«arxiv-2403.12611».colFourSubgrid`,
  `Papers.«arxiv-2403.12611».colFourProj1D`,
  `Papers.«arxiv-2403.12611».twoGridSubgrid`,
  `Papers.«arxiv-2403.12611».colTwoProj1D`.
- `Papers.«arxiv-2403.12611».samplingProj_colFour_eq_kronecker`,
  `Papers.«arxiv-2403.12611».samplingProj_twoGrid_eq_kronecker`,
  `Papers.«arxiv-2403.12611».card_colFourSubgrid`,
  `Papers.«arxiv-2403.12611».card_twoGridSubgrid`,
  `Papers.«arxiv-2403.12611».conjTranspose_centeredDFT1D_mul_colFourProj1D_mul_centeredDFT1D`,
  `Papers.«arxiv-2403.12611».conjTranspose_centeredDFT1D_mul_colTwoProj1D_mul_centeredDFT1D`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 3.3.2 (`\label{sec:incompletefast}`) and Section 4.3
  (`\label{sec:ana3}`): structured subgrids $\Lambda_{\mathcal{P}_1}$ and $2\Lambda_{N/2}$,
  Kronecker factorizations of $\mathrm{diag}(\mathrm{vec}(\mathcal{P}_1))$ and
  $\mathrm{diag}(\mathrm{vec}(\mathcal{P}_2))$, and 1D partial-DFT identities.
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_12611

lemma eq_of_dvd_of_abs_lt {d x : ℤ} (hd : 0 < d) (hdvd : d ∣ x)
    (hlo : -d < x) (hhi : x < d) : x = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have hk0 : k = 0 := by nlinarith
  simp [hk0]

/-- Entrywise expansion of `senseNormalMatrix ΛP sTil p q` as the inner product of coil
sensitivities weighted by the partial-Fourier kernel $\mathcal{F}^* \mathcal{P} \mathcal{F}$. -/
theorem senseNormalMatrix_apply_eq {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (p q : Grid2D N) :
    senseNormalMatrix ΛP sTil p q =
      ((centeredDFT2D N)ᴴ * samplingProj ΛP * centeredDFT2D N) p q *
        ∑ j : Fin Nc, star (sTil j p) * sTil j q := by
  rw [senseNormalMatrix_def, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_senseCoilMatrix, senseCoilMatrix_def]
  have hassoc :
      (Matrix.diagonal (star (sTil j)) * (centeredDFT2D N)ᴴ * samplingProj ΛP) *
        (samplingProj ΛP * centeredDFT2D N * Matrix.diagonal (sTil j)) =
        Matrix.diagonal (star (sTil j)) *
          ((centeredDFT2D N)ᴴ * samplingProj ΛP * centeredDFT2D N) *
          Matrix.diagonal (sTil j) := by
    calc (Matrix.diagonal (star (sTil j)) * (centeredDFT2D N)ᴴ * samplingProj ΛP) *
          (samplingProj ΛP * centeredDFT2D N * Matrix.diagonal (sTil j))
      _ = Matrix.diagonal (star (sTil j)) *
            ((centeredDFT2D N)ᴴ * (samplingProj ΛP * samplingProj ΛP) * centeredDFT2D N) *
            Matrix.diagonal (sTil j) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (star (sTil j)) *
            ((centeredDFT2D N)ᴴ * samplingProj ΛP * centeredDFT2D N) *
            Matrix.diagonal (sTil j) := by rw [samplingProj_mul_self]
  rw [hassoc, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  ring

/-! ### 1. Structured Subgrids and Partial 1D DFT Aliasing Identities -/

section StructuredSubgrids

/-- Every-fourth-column subsampling pattern
$\Lambda_{\mathcal{P}_1} = \{(k, \ell) \in \Lambda_N : 4 \mid \ell\}$. -/
def colFourSubgrid (N : ℕ) : Finset (Grid2D N) :=
  Finset.univ.filter fun ν ↦ (4 : ℤ) ∣ (ν.2 : ℤ)

lemma colFourSubgrid_def (N : ℕ) :
    colFourSubgrid N = Finset.univ.filter fun ν : Grid2D N ↦ (4 : ℤ) ∣ (ν.2 : ℤ) := by rfl

@[simp, grind =] lemma mem_colFourSubgrid {N : ℕ} {ν : Grid2D N} :
    ν ∈ colFourSubgrid N ↔ (4 : ℤ) ∣ (ν.2 : ℤ) := by simp [colFourSubgrid]

/-- Diagonal 1D projection matrix $\mathbf{P}_1$ onto indices divisible by $4$. -/
def colFourProj1D (N : ℕ) : Matrix (Grid1D N) (Grid1D N) ℂ :=
  Matrix.diagonal fun l ↦ if (4 : ℤ) ∣ (l : ℤ) then 1 else 0

lemma colFourProj1D_def (N : ℕ) :
    colFourProj1D N = Matrix.diagonal fun l : Grid1D N ↦ if (4 : ℤ) ∣ (l : ℤ) then 1 else 0 := by
  rfl

@[simp, grind =] lemma colFourProj1D_apply_diag (N : ℕ) (l : Grid1D N) :
    colFourProj1D N l l = if (4 : ℤ) ∣ (l : ℤ) then 1 else 0 := by simp [colFourProj1D]

/-- Every-second-row/every-second-column subsampling pattern
$2\Lambda_{N/2} = \{(k, \ell) \in \Lambda_N : 2 \mid k \land 2 \mid \ell\}$. -/
def twoGridSubgrid (N : ℕ) : Finset (Grid2D N) :=
  Finset.univ.filter fun ν ↦ (2 : ℤ) ∣ (ν.1 : ℤ) ∧ (2 : ℤ) ∣ (ν.2 : ℤ)

lemma twoGridSubgrid_def (N : ℕ) :
    twoGridSubgrid N =
      Finset.univ.filter fun ν : Grid2D N ↦ (2 : ℤ) ∣ (ν.1 : ℤ) ∧ (2 : ℤ) ∣ (ν.2 : ℤ) := by
  rfl

@[simp, grind =] lemma mem_twoGridSubgrid {N : ℕ} {ν : Grid2D N} :
    ν ∈ twoGridSubgrid N ↔ (2 : ℤ) ∣ (ν.1 : ℤ) ∧ (2 : ℤ) ∣ (ν.2 : ℤ) := by
  simp [twoGridSubgrid]

/-- Diagonal 1D projection matrix onto even indices. -/
def colTwoProj1D (N : ℕ) : Matrix (Grid1D N) (Grid1D N) ℂ :=
  Matrix.diagonal fun l ↦ if (2 : ℤ) ∣ (l : ℤ) then 1 else 0

lemma colTwoProj1D_def (N : ℕ) :
    colTwoProj1D N = Matrix.diagonal fun l : Grid1D N ↦ if (2 : ℤ) ∣ (l : ℤ) then 1 else 0 := by
  rfl

@[simp, grind =] lemma colTwoProj1D_apply_diag (N : ℕ) (l : Grid1D N) :
    colTwoProj1D N l l = if (2 : ℤ) ∣ (l : ℤ) then 1 else 0 := by simp [colTwoProj1D]

/-- Kronecker decomposition of `samplingProj (colFourSubgrid N)` as
$\mathbf{I}_N \otimes \mathbf{P}_1$. -/
theorem samplingProj_colFour_eq_kronecker (N : ℕ) :
    samplingProj (colFourSubgrid N) = (1 : Matrix (Grid1D N) (Grid1D N) ℂ) ⊗ₖ colFourProj1D N := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  rw [Matrix.kroneckerMap_apply]
  by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂
  · subst hk; subst hl
    by_cases h4 : (4 : ℤ) ∣ (l₁ : ℤ) <;> simp [h4]
  · have hne : (k₁, l₁) ≠ (k₂, l₂) := fun h ↦ hl (congrArg Prod.snd h)
    rw [samplingProj_def, colFourProj1D_def]
    simp [Matrix.diagonal_apply_ne _ hl, Matrix.diagonal_apply_ne _ hne]
  · have hne : (k₁, l₁) ≠ (k₂, l₂) := fun h ↦ hk (congrArg Prod.fst h)
    rw [samplingProj_def]
    simp [Matrix.one_apply_ne hk, Matrix.diagonal_apply_ne _ hne]
  · have hne : (k₁, l₁) ≠ (k₂, l₂) := fun h ↦ hk (congrArg Prod.fst h)
    rw [samplingProj_def]
    simp [Matrix.one_apply_ne hk, Matrix.diagonal_apply_ne _ hne]

/-- Kronecker decomposition of `samplingProj (twoGridSubgrid N)` as
$\mathbf{P}_2 \otimes \mathbf{P}_2$. -/
theorem samplingProj_twoGrid_eq_kronecker (N : ℕ) :
    samplingProj (twoGridSubgrid N) = colTwoProj1D N ⊗ₖ colTwoProj1D N := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  rw [Matrix.kroneckerMap_apply]
  by_cases hk : k₁ = k₂ <;> by_cases hl : l₁ = l₂
  · subst hk; subst hl
    by_cases h1 : (2 : ℤ) ∣ (k₁ : ℤ) <;> by_cases h2 : (2 : ℤ) ∣ (l₁ : ℤ) <;>
      simp [h1, h2]
  · have hne : (k₁, l₁) ≠ (k₂, l₂) := fun h ↦ hl (congrArg Prod.snd h)
    rw [samplingProj_def, colTwoProj1D_def]
    simp [Matrix.diagonal_apply_ne _ hl, Matrix.diagonal_apply_ne _ hne]
  · have hne : (k₁, l₁) ≠ (k₂, l₂) := fun h ↦ hk (congrArg Prod.fst h)
    rw [samplingProj_def, colTwoProj1D_def]
    simp [Matrix.diagonal_apply_ne _ hk, Matrix.diagonal_apply_ne _ hne]
  · have hne : (k₁, l₁) ≠ (k₂, l₂) := fun h ↦ hk (congrArg Prod.fst h)
    rw [samplingProj_def, colTwoProj1D_def]
    simp [Matrix.diagonal_apply_ne _ hk, Matrix.diagonal_apply_ne _ hne]

private lemma mul_mem_centeredGrid1D_of_two_mul_dvd {N d : ℕ} (hd : 0 < d) (h2d : 2 * d ∣ N)
    {m : ℤ} (hm : m ∈ centeredGrid1D (N / d)) :
    (d : ℤ) * m ∈ centeredGrid1D N := by
  rcases h2d with ⟨q, rfl⟩
  rw [show 2 * d * q = d * (2 * q) by ring, Nat.mul_div_cancel_left (2 * q) hd,
    centeredGrid1D_two_mul, Finset.mem_Ico] at hm
  rw [mem_centeredGrid1D]
  have hd_nonneg : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hN_cast : ((2 * d * q : ℕ) : ℤ) = 2 * ((d : ℤ) * (q : ℤ)) := by push_cast; ring
  have hlo : -(((2 * d * q : ℕ) : ℤ) / 2) = -((d : ℤ) * (q : ℤ)) := by rw [hN_cast]; omega
  have hhi : (((2 * d * q : ℕ) : ℤ) + 1) / 2 = (d : ℤ) * (q : ℤ) := by rw [hN_cast]; omega
  rw [hlo, hhi]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma mem_centeredGrid1D_div_of_mul_mem {N d : ℕ} (hd : 0 < d) (h2d : 2 * d ∣ N)
    {t : ℤ} (ht : (d : ℤ) * t ∈ centeredGrid1D N) :
    t ∈ centeredGrid1D (N / d) := by
  rcases h2d with ⟨q, rfl⟩
  rw [show 2 * d * q = d * (2 * q) by ring, Nat.mul_div_cancel_left (2 * q) hd,
    centeredGrid1D_two_mul, Finset.mem_Ico]
  rw [mem_centeredGrid1D] at ht
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hN_cast : ((2 * d * q : ℕ) : ℤ) = 2 * ((d : ℤ) * (q : ℤ)) := by push_cast; ring
  have hlo : -(((2 * d * q : ℕ) : ℤ) / 2) = -((d : ℤ) * (q : ℤ)) := by rw [hN_cast]; omega
  have hhi : (((2 * d * q : ℕ) : ℤ) + 1) / 2 = (d : ℤ) * (q : ℤ) := by rw [hN_cast]; omega
  rw [hlo, hhi] at ht
  exact ⟨by nlinarith, by nlinarith⟩

private def stridedGrid1DEquiv {N d : ℕ} (hd : 0 < d) (h2d : 2 * d ∣ N) :
    Grid1D (N / d) ≃ {l : Grid1D N // (d : ℤ) ∣ (l : ℤ)} where
  toFun m := ⟨⟨(d : ℤ) * (m : ℤ), mul_mem_centeredGrid1D_of_two_mul_dvd hd h2d m.2⟩,
    dvd_mul_right _ _⟩
  invFun l := ⟨(l.1 : ℤ) / (d : ℤ), mem_centeredGrid1D_div_of_mul_mem hd h2d (by
    rcases l.2 with ⟨t, ht⟩
    rw [ht, Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr hd).ne', ← ht]
    exact l.1.2)⟩
  left_inv m := Subtype.ext (Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr hd).ne')
  right_inv l := by
    apply Subtype.ext; apply Subtype.ext
    rcases l.2 with ⟨t, ht⟩
    dsimp only; rw [ht, Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr hd).ne']

private lemma dftOmega_zpow_dvd {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N) (hN : 0 < N) :
    (dftOmega N) ^ (d : ℤ) = dftOmega (N / d) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcast : ((N / d : ℕ) : ℂ) = (N : ℂ) / (d : ℂ) := by
    rcases hdN with ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left k hd]; push_cast; field_simp [hd_ne]
  rw [dftOmega_def, dftOmega_def, ← Complex.exp_int_mul, hcast]
  congr 1; push_cast; field_simp [hd_ne, hN_ne]

private lemma conjTranspose_centeredDFT1D_mul_stridedDiag_mul_centeredDFT1D
    {N d : ℕ} (hd : 0 < d) (h2d : 2 * d ∣ N) (hN : 0 < N) (k l : Grid1D N) :
    ((centeredDFT1D N)ᴴ *
        (Matrix.diagonal fun r : Grid1D N ↦ if (d : ℤ) ∣ (r : ℤ) then (1 : ℂ) else 0) *
        centeredDFT1D N) k l =
      if ((N / d : ℕ) : ℤ) ∣ ((l : ℤ) - (k : ℤ)) then (N : ℂ) / (d : ℂ) else 0 := by
  have hN_ne : NeZero N := ⟨hN.ne'⟩
  have hNd_pos : 0 < N / d := by
    rcases h2d with ⟨q, rfl⟩
    have hq : 0 < q := by
      by_contra hq0
      have hq' : q = 0 := by omega
      simp [hq'] at hN
    rw [show 2 * d * q = d * (2 * q) by ring, Nat.mul_div_cancel_left (2 * q) hd]
    exact mul_pos (by decide) hq
  have hNd_ne : NeZero (N / d) := ⟨hNd_pos.ne'⟩
  have hdN : d ∣ N := dvd_trans (dvd_mul_left d 2) h2d
  have hcast : ((N / d : ℕ) : ℂ) = (N : ℂ) / (d : ℂ) := by
    rcases hdN with ⟨k', rfl⟩
    rw [Nat.mul_div_cancel_left k' hd]; push_cast; field_simp [Nat.cast_ne_zero.mpr hd.ne']
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hterm : ∀ r : Grid1D N,
      ((centeredDFT1D N)ᴴ k r *
        ((Matrix.diagonal fun r' : Grid1D N ↦ if (d : ℤ) ∣ (r' : ℤ) then (1 : ℂ) else 0) *
          centeredDFT1D N) r l) =
        if (d : ℤ) ∣ (r : ℤ) then (dftOmega N) ^ (((l : ℤ) - (k : ℤ)) * (r : ℤ)) else 0 := by
    intro r
    rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply, centeredDFT1D_apply, centeredDFT1D_apply]
    by_cases hdr : (d : ℤ) ∣ (r : ℤ)
    · simp only [hdr, ↓reduceIte, one_mul, star_dftOmega_zpow, ← zpow_add₀ (dftOmega_ne_zero N)]
      congr 1; ring
    · simp [hdr]
  simp_rw [hterm, ← Finset.sum_filter]
  have hsub : (∑ r ∈ Finset.univ.filter fun r : Grid1D N ↦ (d : ℤ) ∣ (r : ℤ),
      (dftOmega N) ^ (((l : ℤ) - (k : ℤ)) * (r : ℤ))) =
      ∑ r : {r : Grid1D N // (d : ℤ) ∣ (r : ℤ)},
        (dftOmega N) ^ (((l : ℤ) - (k : ℤ)) * (r.1 : ℤ)) :=
    Finset.sum_subtype (Finset.univ.filter fun r : Grid1D N ↦ (d : ℤ) ∣ (r : ℤ))
      (fun _ ↦ by simp) (fun r ↦ (dftOmega N) ^ (((l : ℤ) - (k : ℤ)) * (r : ℤ)))
  rw [hsub, ← Equiv.sum_comp (stridedGrid1DEquiv hd h2d)]
  have hpow : ∀ m : Grid1D (N / d),
      (dftOmega N) ^ (((l : ℤ) - (k : ℤ)) * ((stridedGrid1DEquiv hd h2d m).1 : ℤ)) =
        (dftOmega (N / d)) ^ (((l : ℤ) - (k : ℤ)) * (m : ℤ)) := fun m ↦ by
    dsimp only [stridedGrid1DEquiv, Equiv.coe_fn_mk]
    have hexp : ((l : ℤ) - (k : ℤ)) * ((d : ℤ) * (m : ℤ)) =
        (d : ℤ) * (((l : ℤ) - (k : ℤ)) * (m : ℤ)) := by ring
    rw [hexp, _root_.zpow_mul, dftOmega_zpow_dvd hd hdN hN]
  simp_rw [hpow, sum_dftOmega_zpow_mul (N / d) ((l : ℤ) - (k : ℤ)), hcast]

/-- Membership characterization for `colFourSubgrid N` when $8 \mid N$. -/
theorem mem_colFourSubgrid_iff_exists {N : ℕ} (hN8 : 8 ∣ N) {ν : Grid2D N} :
    ν ∈ colFourSubgrid N ↔
      ∃ t : ℤ, -(N : ℤ) / 8 ≤ t ∧ t < (N : ℤ) / 8 ∧ (ν.2 : ℤ) = 4 * t := by
  rcases hN8 with ⟨q, rfl⟩
  have hlo : (-((8 * q : ℕ) : ℤ)) / 8 = -(q : ℤ) := by omega
  have hhi : ((8 * q : ℕ) : ℤ) / 8 = (q : ℤ) := by omega
  rw [mem_colFourSubgrid, hlo, hhi]
  constructor
  · rintro ⟨t, ht⟩; have h2 := mem_centeredGrid1D.mp ν.2.2; exact ⟨t, by omega, by omega, ht⟩
  · rintro ⟨t, _, _, ht⟩; exact ⟨t, ht⟩

/-- Cardinality of `colFourSubgrid N` is $N^2 / 4$ whenever $8 \mid N$. -/
theorem card_colFourSubgrid {N : ℕ} (hN8 : 8 ∣ N) : (colFourSubgrid N).card = N ^ 2 / 4 := by
  have h4 : (colFourSubgrid N).card = Fintype.card (Grid1D N × Grid1D (N / 4)) := by
    rw [← Fintype.card_coe]
    have e1 : {ν : Grid2D N // ν ∈ colFourSubgrid N} ≃
        Grid1D N × {l : Grid1D N // (4 : ℤ) ∣ (l : ℤ)} :=
      { toFun := fun ⟨ν, hν⟩ ↦ ⟨ν.1, ⟨ν.2, mem_colFourSubgrid.mp hν⟩⟩
        invFun := fun ⟨k, ⟨l, hl⟩⟩ ↦ ⟨(k, l), mem_colFourSubgrid.mpr hl⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    exact Fintype.card_congr (e1.trans (Equiv.prodCongr (Equiv.refl (Grid1D N))
      (stridedGrid1DEquiv (N := N) (d := 4) (by decide) hN8).symm))
  rw [h4, Fintype.card_prod, card_grid1D, card_grid1D]
  rcases hN8 with ⟨q, rfl⟩
  rw [show 8 * q = 4 * (2 * q) by ring, Nat.mul_div_right _ (by decide)]
  ring_nf; omega

/-- Cardinality of `twoGridSubgrid N` is $N^2 / 4$ whenever $4 \mid N$. -/
theorem card_twoGridSubgrid {N : ℕ} (hN4 : 4 ∣ N) : (twoGridSubgrid N).card = N ^ 2 / 4 := by
  have h2 : (twoGridSubgrid N).card = Fintype.card (Grid1D (N / 2) × Grid1D (N / 2)) := by
    rw [← Fintype.card_coe]
    have e1 : {ν : Grid2D N // ν ∈ twoGridSubgrid N} ≃
        {k : Grid1D N // (2 : ℤ) ∣ (k : ℤ)} × {l : Grid1D N // (2 : ℤ) ∣ (l : ℤ)} :=
      { toFun := fun ⟨ν, hν⟩ ↦
          ⟨⟨ν.1, (mem_twoGridSubgrid.mp hν).1⟩, ⟨ν.2, (mem_twoGridSubgrid.mp hν).2⟩⟩
        invFun := fun ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ ↦ ⟨(k, l), mem_twoGridSubgrid.mpr ⟨hk, hl⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    have eS := (stridedGrid1DEquiv (N := N) (d := 2) (by decide) hN4).symm
    exact Fintype.card_congr (e1.trans (Equiv.prodCongr eS eS))
  rw [h2, Fintype.card_prod, card_grid1D]
  rcases hN4 with ⟨q, rfl⟩
  rw [show 4 * q = 2 * (2 * q) by ring, Nat.mul_div_right _ (by decide)]
  ring_nf; omega

/-- Exact 1D partial DFT aliasing identity for every-fourth-column projection (`8 ∣ N`):
$\mathbf{F}_N^* \mathbf{P}_1 \mathbf{F}_N = \frac{N}{4} (\delta_{k \equiv \ell \pmod{N/4}})$. -/
theorem conjTranspose_centeredDFT1D_mul_colFourProj1D_mul_centeredDFT1D {N : ℕ}
    (hN8 : 8 ∣ N) (hN : 0 < N) (k l : Grid1D N) :
    ((centeredDFT1D N)ᴴ * colFourProj1D N * centeredDFT1D N) k l =
      if ((N / 4 : ℕ) : ℤ) ∣ ((l : ℤ) - (k : ℤ)) then (N : ℂ) / 4 else 0 := by
  rw [colFourProj1D_def]
  simpa using conjTranspose_centeredDFT1D_mul_stridedDiag_mul_centeredDFT1D
    (N := N) (d := 4) (by decide) hN8 hN k l

/-- Exact 1D partial DFT aliasing identity for every-second-index projection (`4 ∣ N`):
$\mathbf{F}_N^* \mathbf{P}_2 \mathbf{F}_N = \frac{N}{2} (\delta_{k \equiv \ell \pmod{N/2}})$. -/
theorem conjTranspose_centeredDFT1D_mul_colTwoProj1D_mul_centeredDFT1D {N : ℕ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (k l : Grid1D N) :
    ((centeredDFT1D N)ᴴ * colTwoProj1D N * centeredDFT1D N) k l =
      if ((N / 2 : ℕ) : ℤ) ∣ ((l : ℤ) - (k : ℤ)) then (N : ℂ) / 2 else 0 := by
  rw [colTwoProj1D_def]
  simpa using conjTranspose_centeredDFT1D_mul_stridedDiag_mul_centeredDFT1D
    (N := N) (d := 2) (by decide) hN4 hN k l

end StructuredSubgrids

end Papers.arxiv_2403_12611
