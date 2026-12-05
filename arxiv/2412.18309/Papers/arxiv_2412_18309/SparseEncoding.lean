module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18309.BlockEncoding

/-!
# Sparse Matrix Block Encoding (`lemma: As` of arXiv:2412.18309)

Formalizes Lemma `lemma: As` (`main.tex:785-788`, Gilyén et al. 2019 Lemma 48):
block encoding of an `s`-sparse matrix `A` (with entry magnitudes `≤ 1`) as `A / s` given sparse
row/column index oracles and an exact or `ε`-approximate entry-loading oracle, together with
Schur's test bounding the `ℓ²` operator norm of an `s`-sparse error matrix.
-/

public section

namespace Papers.arxiv_2412_18309

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

section SparseMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Oracle access to an `s`-sparse matrix `A` with entries bounded by `1` in magnitude
(`lemma: As`, `main.tex:785-788`, Gilyén et al. 2019 Lemma 48). -/
structure SparseAccess (s : ℕ) (A : Matrix ι ι ℂ) where
  /-- Positive sparsity bound. -/
  hs : 0 < s
  /-- Row-sparsity index oracle `k ↦ r_{i, k}` listing nonzero column indices of row `i`. -/
  rowIdx : ι → Fin s → ι
  /-- Column-sparsity index oracle `ℓ ↦ c_{j, ℓ}` listing nonzero row indices of column `j`. -/
  colIdx : ι → Fin s → ι
  /-- For each row `i`, `rowIdx i` is injective on `Fin s`. -/
  rowIdx_inj : ∀ i, Function.Injective (rowIdx i)
  /-- For each column `j`, `colIdx j` is injective on `Fin s`. -/
  colIdx_inj : ∀ j, Function.Injective (colIdx j)
  /-- Every nonzero entry `(i, j)` appears in `rowIdx i`. -/
  row_cover : ∀ i j, A i j ≠ 0 → ∃ k, rowIdx i k = j
  /-- Every nonzero entry `(i, j)` appears in `colIdx j`. -/
  col_cover : ∀ i j, A i j ≠ 0 → ∃ l, colIdx j l = i
  /-- Entry magnitudes are bounded by `1`. -/
  entry_bound : ∀ i j, ‖A i j‖ ≤ 1

/-- Single-qubit amplitude-loading unitary `V(z)` whose `(false, false)` entry equals `z`
for any `z : ℂ` with `‖z‖ ≤ 1`. -/
noncomputable def entryRotation (z : ℂ) : Matrix Bool Bool ℂ :=
  let r : ℂ := (Real.sqrt (1 - ‖z‖ ^ 2) : ℝ)
  Matrix.of fun b c ↦
    match b, c with
    | false, false => z
    | false, true  => -r
    | true,  false => r
    | true,  true  => star z

theorem entryRotation_mem_unitaryGroup {z : ℂ} (hz : ‖z‖ ≤ 1) :
    entryRotation z ∈ unitaryGroup Bool ℂ := by
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) ^ 2 = (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    norm_cast
    exact Real.sq_sqrt h1
  have hzmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, entryRotation, Matrix.of_apply, Matrix.one_apply,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, map_neg, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false]
  · calc
      -((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * -((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) +
          z * (starRingEnd ℂ) z
        = ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) ^ 2 + z * star z := by rw [Complex.star_def]; ring
      _ = 1 := by rw [hzmul, hsq]; ring
  · ring
  · ring
  · calc
      (starRingEnd ℂ) z * z +
          ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)
        = z * star z + ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) ^ 2 := by rw [Complex.star_def]; ring
      _ = 1 := by rw [hzmul, hsq]; ring

/-- Extending an injection `f : Fin s → ι` to a permutation of `ι` mapping `e k ↦ f k`. -/
private noncomputable def extendInjToPerm {s : ℕ} (e : Fin s ↪ ι) (f : Fin s → ι)
    (hf : Function.Injective f) : Equiv.Perm ι := by
  classical
  let s1 : Finset ι := Finset.univ.image e
  let s2 : Finset ι := Finset.univ.image f
  have hcard : s1.card = s2.card := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_image_of_injective _ hf]
  have hcompl : (Finset.univ \ s1).card = (Finset.univ \ s2).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hcard]
  let g_compl : {x // x ∈ Finset.univ \ s1} ≃ {y // y ∈ Finset.univ \ s2} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcompl)
  let eq1 : Fin s ≃ {x // x ∈ s1} :=
    { toFun := fun k ↦ ⟨e k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
      invFun := fun x ↦ (Finset.mem_image.mp x.2).choose
      left_inv := fun k ↦
        e.injective
          (Finset.mem_image.mp (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
  let eq2 : Fin s ≃ {y // y ∈ s2} :=
    { toFun := fun k ↦ ⟨f k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun k ↦
        hf
          (Finset.mem_image.mp (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  let g_img : {x // x ∈ s1} ≃ {y // y ∈ s2} := eq1.symm.trans eq2
  exact
    { toFun := fun x ↦
        if hx : x ∈ s1 then (g_img ⟨x, hx⟩).1
        else (g_compl ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
      invFun := fun y ↦
        if hy : y ∈ s2 then (g_img.symm ⟨y, hy⟩).1
        else (g_compl.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ s1
        · simp [hx]
        · have hy : (g_compl ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 ∉ s2 :=
            (Finset.mem_sdiff.mp (g_compl ⟨x, _⟩).2).2
          simp [hx, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ s2
        · simp [hy]
        · have hx : (g_compl.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ s1 :=
            (Finset.mem_sdiff.mp (g_compl.symm ⟨y, _⟩).2).2
          simp [hy, hx] }

private theorem extendInjToPerm_apply {s : ℕ} (e : Fin s ↪ ι) (f : Fin s → ι)
    (hf : Function.Injective f) (k : Fin s) :
    extendInjToPerm e f hf (e k) = f k := by
  classical
  have hmem : e k ∈ Finset.univ.image e := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  simp only [extendInjToPerm, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_mk, hmem, ↓reduceDIte]
  have hkeq : (Finset.mem_image.mp hmem).choose = k :=
    e.injective (Finset.mem_image.mp hmem).choose_spec.2
  rw [hkeq]

/-- Helper embedding `dftMatrix s` onto the image of `e : Fin s ↪ ι` and identity outside. -/
private noncomputable def paddedDft {s : ℕ} (e : Fin s ↪ ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y ↦
    if hx : x ∈ Finset.univ.image e then
      if hy : y ∈ Finset.univ.image e then
        dftMatrix s (Finset.mem_image.mp hx).choose (Finset.mem_image.mp hy).choose
      else 0
    else if x = y then 1 else 0

omit [Fintype ι] in
private theorem paddedDft_apply_emb {s : ℕ} (e : Fin s ↪ ι) (k l : Fin s) :
    paddedDft e (e k) (e l) = dftMatrix s k l := by
  have hk : e k ∈ Finset.univ.image e := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hl : e l ∈ Finset.univ.image e := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
  have hkeq : (Finset.mem_image.mp hk).choose = k :=
    e.injective (Finset.mem_image.mp hk).choose_spec.2
  have hleq : (Finset.mem_image.mp hl).choose = l :=
    e.injective (Finset.mem_image.mp hl).choose_spec.2
  simp only [paddedDft, Matrix.of_apply, hk, hl, ↓reduceDIte]
  rw [hkeq, hleq]

omit [Fintype ι] in
private theorem paddedDft_apply_of_mem_not_mem {s : ℕ} (e : Fin s ↪ ι) {x y : ι}
    (hx : x ∈ Finset.univ.image e) (hy : y ∉ Finset.univ.image e) :
    paddedDft e x y = 0 := by
  simp only [paddedDft, Matrix.of_apply, hx, hy, ↓reduceDIte]

omit [Fintype ι] in
private theorem paddedDft_apply_of_not_mem {s : ℕ} (e : Fin s ↪ ι) {x : ι}
    (hx : x ∉ Finset.univ.image e) (y : ι) :
    paddedDft e x y = if x = y then 1 else 0 := by
  simp only [paddedDft, Matrix.of_apply, hx, ↓reduceDIte]

private theorem paddedDft_mem_unitaryGroup {s : ℕ} (hs : 0 < s) (e : Fin s ↪ ι) :
    paddedDft e ∈ unitaryGroup ι ℂ := by
  have hU := Matrix.mem_unitaryGroup_iff.mp (dftMatrix_mem_unitaryGroup hs)
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  by_cases hx : x ∈ Finset.univ.image e
  · rcases Finset.mem_image.mp hx with ⟨kx, _, rfl⟩
    by_cases hy : y ∈ Finset.univ.image e
    · rcases Finset.mem_image.mp hy with ⟨ky, _, rfl⟩
      have hsum :
          ∑ z : ι, paddedDft e (e kx) z * star (paddedDft e (e ky) z) =
          ∑ l : Fin s, dftMatrix s kx l * star (dftMatrix s ky l) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image e) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [paddedDft_apply_emb, paddedDft_apply_emb]
        · intro z _ hz
          rw [paddedDft_apply_of_mem_not_mem e hx hz, zero_mul]
      rw [hsum]
      have hentry := congr_fun (congr_fun hU kx) ky
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hentry
      rw [hentry]
      by_cases hkk : kx = ky
      · simp [hkk]
      · have hne : e kx ≠ e ky := fun h ↦ hkk (e.injective h)
        simp [hkk, hne]
    · have hne : e kx ≠ y := fun h ↦ hy (h ▸ hx)
      simp only [hne, ite_false]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z ∈ Finset.univ.image e
      · have hyz : y ≠ z := fun h ↦ hy (h ▸ hz)
        rw [paddedDft_apply_of_not_mem e hy z, ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim),
          star_zero, mul_zero]
      · rw [paddedDft_apply_of_mem_not_mem e hx hz, zero_mul]
  · by_cases hy : y ∈ Finset.univ.image e
    · have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
      simp only [hne, ite_false]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z ∈ Finset.univ.image e
      · have hxz : x ≠ z := fun h ↦ hx (h ▸ hz)
        rw [paddedDft_apply_of_not_mem e hx z, ite_eq_right_iff.mpr (fun h ↦ (hxz h).elim),
          zero_mul]
      · rw [paddedDft_apply_of_mem_not_mem e hy hz, star_zero, mul_zero]
    · rw [Finset.sum_eq_single x]
      · rw [paddedDft_apply_of_not_mem e hx x, paddedDft_apply_of_not_mem e hy x]
        by_cases hxy : x = y
        · subst hxy
          simp
        · simp [hxy, Ne.symm hxy]
      · intro z _ hzx
        rw [paddedDft_apply_of_not_mem e hx z,
          ite_eq_right_iff.mpr (fun (h : x = z) ↦ (hzx h.symm).elim), zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ x)).elim

/-- Row-index reversible permutation oracle `O_r` for `sparseBlockEncoding`. -/
private noncomputable def sparseOrPerm {s : ℕ} {A : Matrix ι ι ℂ}
    (acc : SparseAccess s A) (e : Fin s ↪ ι) : Equiv.Perm ((Bool × ι) × ι) where
  toFun p := ((p.1.1, extendInjToPerm e (acc.rowIdx p.2) (acc.rowIdx_inj p.2) p.1.2), p.2)
  invFun p :=
    ((p.1.1, (extendInjToPerm e (acc.rowIdx p.2) (acc.rowIdx_inj p.2)).symm p.1.2), p.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp

/-- Column-index reversible permutation oracle `O_c` for `sparseBlockEncoding`. -/
private noncomputable def sparseOcPerm {s : ℕ} {A : Matrix ι ι ℂ}
    (acc : SparseAccess s A) (e : Fin s ↪ ι) : Equiv.Perm ((Bool × ι) × ι) where
  toFun p := ((p.1.1, extendInjToPerm e (acc.colIdx p.2) (acc.colIdx_inj p.2) p.1.2), p.2)
  invFun p :=
    ((p.1.1, (extendInjToPerm e (acc.colIdx p.2) (acc.colIdx_inj p.2)).symm p.1.2), p.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp

/-- Register swap permutation `((b, u), v) ↔ ((b, v), u)` for `sparseBlockEncoding`. -/
private def sparseSwapPerm (ι : Type*) : Equiv.Perm ((Bool × ι) × ι) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unitary implementing GSLW19 Lemma 48 (`lemma: As`, `main.tex:785-788`) on ancilla space
`Bool × ι` (using an embedding `Fin s ↪ ι`), loading entries from `B` at positions returned by
`acc.rowIdx` and `acc.colIdx`. -/
noncomputable def sparseBlockEncoding {s : ℕ} {A : Matrix ι ι ℂ}
    (acc : SparseAccess s A) (e : Fin s ↪ ι) (B : Matrix ι ι ℂ) :
    Matrix ((Bool × ι) × ι) ((Bool × ι) × ι) ℂ :=
  let P := paddedDft e
  let OA : Matrix ((Bool × ι) × ι) ((Bool × ι) × ι) ℂ :=
    Matrix.of fun p q ↦
      if p.1.2 = q.1.2 ∧ p.2 = q.2 then entryRotation (B p.1.2 p.2) p.1.1 q.1.1 else 0
  let liftP (Q : Matrix ι ι ℂ) : Matrix ((Bool × ι) × ι) ((Bool × ι) × ι) ℂ :=
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ Q) ⊗ₖ (1 : Matrix ι ι ℂ)
  liftP Pᴴ * (permMat (sparseOrPerm acc e))ᴴ * permMat (sparseSwapPerm ι) * OA *
    permMat (sparseOcPerm acc e) * liftP P

theorem sparseBlockEncoding_mem_unitaryGroup {s : ℕ} {A B : Matrix ι ι ℂ}
    (acc : SparseAccess s A) (e : Fin s ↪ ι) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    sparseBlockEncoding acc e B ∈ unitaryGroup ((Bool × ι) × ι) ℂ := by
  have hP := paddedDft_mem_unitaryGroup acc.hs e
  have h1B : (1 : Matrix Bool Bool ℂ) ∈ unitaryGroup Bool ℂ := one_mem _
  have h1I : (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := one_mem _
  have hliftP := kronecker_mem_unitaryGroup (kronecker_mem_unitaryGroup h1B hP) h1I
  have hliftPh := kronecker_mem_unitaryGroup
    (kronecker_mem_unitaryGroup h1B (Unitary.star_mem hP)) h1I
  have hOA : Matrix.of (fun p q : (Bool × ι) × ι ↦
      if p.1.2 = q.1.2 ∧ p.2 = q.2 then entryRotation (B p.1.2 p.2) p.1.1 q.1.1 else 0) ∈
      unitaryGroup ((Bool × ι) × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    by_cases hcoord : p.1.2 = q.1.2 ∧ p.2 = q.2
    · rcases hcoord with ⟨h12, h2⟩
      have hsum :
          ∑ b : Bool, ∑ x : ι, ∑ y : ι,
            (if p.1.2 = x ∧ p.2 = y then entryRotation (B p.1.2 p.2) p.1.1 b else 0) *
            star (if q.1.2 = x ∧ q.2 = y then entryRotation (B q.1.2 q.2) q.1.1 b else 0) =
          ∑ b : Bool, entryRotation (B p.1.2 p.2) p.1.1 b *
            star (entryRotation (B p.1.2 p.2) q.1.1 b) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single p.1.2]
        · rw [Finset.sum_eq_single p.2]
          · simp [h12, h2]
          · intro y _ hy
            simp [Ne.symm hy]
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          simp [Ne.symm hx]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hsum]
      have hU := congr_fun (congr_fun
        (Matrix.mem_unitaryGroup_iff.mp (entryRotation_mem_unitaryGroup (hB p.1.2 p.2)))
        p.1.1) q.1.1
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hU
      rw [hU]
      by_cases hb : p.1.1 = q.1.1
      · have hpq : p = q := by
          rcases p with ⟨⟨p1, p2⟩, p3⟩
          rcases q with ⟨⟨q1, q2⟩, q3⟩
          simp only at hb h12 h2
          simp [hb, h12, h2]
        simp [hpq]
      · have hpq : p ≠ q := fun h ↦ hb (by simp [h])
        simp [hb, hpq]
    · have hpq : p ≠ q := fun h ↦ hcoord ⟨by simp [h], by simp [h]⟩
      simp only [hpq, ite_false]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hp : p.1.2 = x ∧ p.2 = y
      · have hq : ¬ (q.1.2 = x ∧ q.2 = y) := fun h ↦
          hcoord ⟨hp.1.trans h.1.symm, hp.2.trans h.2.symm⟩
        simp [hq]
      · simp [hp]
  have hOrH : (permMat (sparseOrPerm acc e))ᴴ ∈ unitaryGroup ((Bool × ι) × ι) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (permMat_mem_unitaryGroup (sparseOrPerm acc e))
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hliftPh hOrH)
    (permMat_mem_unitaryGroup (sparseSwapPerm ι))) hOA)
    (permMat_mem_unitaryGroup (sparseOcPerm acc e))) hliftP

/-- Top-left block of `sparseBlockEncoding`: equals `(1/s) * B i j` on entries covered by both
`rowIdx i` and `colIdx j`, and `0` elsewhere. -/
theorem topLeftBlock_sparseBlockEncoding {s : ℕ} {A B : Matrix ι ι ℂ}
    (acc : SparseAccess s A) (e : Fin s ↪ ι) (i j : ι) :
    topLeftBlock (false, e ⟨0, acc.hs⟩) (sparseBlockEncoding acc e B) i j =
      if (∃ l, acc.rowIdx i l = j) ∧ (∃ k, acc.colIdx j k = i) then
        ((s : ℂ)⁻¹) * B i j
      else 0 := by
  let P := paddedDft e
  let OA : Matrix ((Bool × ι) × ι) ((Bool × ι) × ι) ℂ :=
    Matrix.of fun p q ↦
      if p.1.2 = q.1.2 ∧ p.2 = q.2 then entryRotation (B p.1.2 p.2) p.1.1 q.1.1 else 0
  let liftP (Q : Matrix ι ι ℂ) : Matrix ((Bool × ι) × ι) ((Bool × ι) × ι) ℂ :=
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ Q) ⊗ₖ (1 : Matrix ι ι ℂ)
  let VL : Matrix ((Bool × ι) × ι) ((Bool × ι) × ι) ℂ :=
    permMat (sparseSwapPerm ι) * permMat (sparseOrPerm acc e) * liftP P
  let VR : Matrix ((Bool × ι) × ι) ((Bool × ι) × ι) ℂ :=
    OA * permMat (sparseOcPerm acc e) * liftP P
  have hfactor : sparseBlockEncoding acc e B = VLᴴ * VR := by
    have hswapH : (permMat (sparseSwapPerm ι))ᴴ = permMat (sparseSwapPerm ι) := by
      ext ⟨⟨b1, u1⟩, v1⟩ ⟨⟨b2, u2⟩, v2⟩
      simp only [Matrix.conjTranspose_apply, permMat_apply, sparseSwapPerm, Equiv.coe_fn_mk]
      by_cases h : b1 = b2 ∧ u1 = v2 ∧ v1 = u2
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp
      · have h1 : ((b2, u2), v2) ≠ ((b1, v1), u1) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨h1', rfl⟩
          rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
          exact h ⟨rfl, rfl, rfl⟩
        have h2 : ((b1, u1), v1) ≠ ((b2, v2), u2) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨h1', rfl⟩
          rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
          exact h ⟨rfl, rfl, rfl⟩
        simp [h1, h2]
    have hliftH : (liftP P)ᴴ = liftP Pᴴ := by
      simp [liftP, kronecker_conjTranspose]
    simp only [sparseBlockEncoding, VL, VR, Matrix.conjTranspose_mul, hswapH, hliftH,
      Matrix.mul_assoc, P, OA, liftP]
  have hPcol : ∀ x : ι, P x (e ⟨0, acc.hs⟩) =
      if x ∈ Finset.univ.image e then ((Real.sqrt s)⁻¹ : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ Finset.univ.image e
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      simp only [P, paddedDft_apply_emb, dftMatrix_apply_zero s acc.hs k, hx, ite_true]
    · have h0mem : e ⟨0, acc.hs⟩ ∈ Finset.univ.image e :=
        Finset.mem_image.mpr ⟨⟨0, acc.hs⟩, Finset.mem_univ _, rfl⟩
      have hne : x ≠ e ⟨0, acc.hs⟩ := fun h ↦ hx (h ▸ h0mem)
      rw [show P x (e ⟨0, acc.hs⟩) = paddedDft e x (e ⟨0, acc.hs⟩) from rfl,
        paddedDft_apply_of_not_mem e hx, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
      simp
  have hVL : ∀ p : (Bool × ι) × ι,
      VL p ((false, e ⟨0, acc.hs⟩), i) =
        if p.1.1 = false ∧ p.1.2 = i ∧ ∃ l, acc.rowIdx i l = p.2 then
          ((Real.sqrt s)⁻¹ : ℝ)
        else 0 := by
    intro ⟨⟨b, u⟩, v⟩
    simp only [VL, Matrix.mul_apply, permMat_apply, sparseSwapPerm, sparseOrPerm, liftP,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk]
    have hstep :
        ∑ x : (Bool × ι) × ι,
          (∑ y : (Bool × ι) × ι,
            (if ((b, u), v) = ((y.1.1, y.2), y.1.2) then (1 : ℂ) else 0) *
            if y = ((x.1.1, extendInjToPerm e (acc.rowIdx x.2) (acc.rowIdx_inj x.2) x.1.2), x.2)
              then 1 else 0) *
          ((if x.1.1 = false then 1 else 0) * P x.1.2 (e ⟨0, acc.hs⟩) *
            if x.2 = i then 1 else 0) =
        (if b = false ∧ u = i then 1 else 0) *
          P ((extendInjToPerm e (acc.rowIdx i) (acc.rowIdx_inj i)).symm v) (e ⟨0, acc.hs⟩) := by
      have h1 : ∀ x : (Bool × ι) × ι,
          ∑ y : (Bool × ι) × ι,
            (if ((b, u), v) = ((y.1.1, y.2), y.1.2) then (1 : ℂ) else 0) *
            (if y = ((x.1.1, extendInjToPerm e (acc.rowIdx x.2) (acc.rowIdx_inj x.2) x.1.2), x.2)
              then 1 else 0) =
          if ((b, u), v) =
            ((x.1.1, x.2), extendInjToPerm e (acc.rowIdx x.2) (acc.rowIdx_inj x.2) x.1.2)
            then 1 else 0 := by
        intro x
        rw [Finset.sum_eq_single
          ((x.1.1, extendInjToPerm e (acc.rowIdx x.2) (acc.rowIdx_inj x.2) x.1.2), x.2)]
        · simp
        · intro y _ hy
          simp [hy]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      simp_rw [h1]
      rw [Finset.sum_eq_single
        ((b, (extendInjToPerm e (acc.rowIdx u) (acc.rowIdx_inj u)).symm v), u)]
      · by_cases hbu : b = false ∧ u = i
        · rcases hbu with ⟨rfl, rfl⟩
          simp
        · simp only [hbu, ite_false, zero_mul, Equiv.apply_symm_apply, ite_true, one_mul]
          by_cases hb : b = false
          · have hui : u ≠ i := fun h ↦ hbu ⟨hb, h⟩
            simp [hui]
          · simp [hb]
      · intro x _ hx
        have hne : ((b, u), v) ≠
            ((x.1.1, x.2), extendInjToPerm e (acc.rowIdx x.2) (acc.rowIdx_inj x.2) x.1.2) := by
          intro heq
          apply hx
          rcases x with ⟨⟨xb, xu⟩, xv⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, hv⟩
          simp [hv]
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hstep, hPcol]
    have hmem_iff :
        (extendInjToPerm e (acc.rowIdx i) (acc.rowIdx_inj i)).symm v ∈ Finset.univ.image e ↔
        ∃ l, acc.rowIdx i l = v := by
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨l, _, hl⟩
        refine ⟨l, ?_⟩
        rw [← extendInjToPerm_apply e (acc.rowIdx i) (acc.rowIdx_inj i) l, hl,
          Equiv.apply_symm_apply]
      · rintro ⟨l, rfl⟩
        refine Finset.mem_image.mpr ⟨l, Finset.mem_univ l, ?_⟩
        rw [← extendInjToPerm_apply e (acc.rowIdx i) (acc.rowIdx_inj i) l,
          Equiv.symm_apply_apply]
    by_cases hbu : b = false ∧ u = i
    · rcases hbu with ⟨rfl, rfl⟩
      simp [hmem_iff]
    · have hnot : ¬ (b = false ∧ u = i ∧ ∃ l, acc.rowIdx i l = v) :=
        fun h ↦ hbu ⟨h.1, h.2.1⟩
      simp [hbu, hnot]
  have hVR : ∀ p : (Bool × ι) × ι,
      VR p ((false, e ⟨0, acc.hs⟩), j) =
        if p.2 = j ∧ ∃ k, acc.colIdx j k = p.1.2 then
          entryRotation (B p.1.2 j) p.1.1 false * ((Real.sqrt s)⁻¹ : ℝ)
        else 0 := by
    intro ⟨⟨b, u⟩, v⟩
    simp only [VR, Matrix.mul_apply, OA, sparseOcPerm, permMat_apply, liftP,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Equiv.coe_fn_mk]
    have hstep :
        ∑ x : (Bool × ι) × ι,
          (∑ y : (Bool × ι) × ι,
            (if u = y.1.2 ∧ v = y.2 then entryRotation (B u v) b y.1.1 else 0) *
            if y = ((x.1.1, extendInjToPerm e (acc.colIdx x.2) (acc.colIdx_inj x.2) x.1.2), x.2)
              then 1 else 0) *
          ((if x.1.1 = false then 1 else 0) * P x.1.2 (e ⟨0, acc.hs⟩) *
            if x.2 = j then 1 else 0) =
        (if v = j then entryRotation (B u j) b false else 0) *
          P ((extendInjToPerm e (acc.colIdx j) (acc.colIdx_inj j)).symm u) (e ⟨0, acc.hs⟩) := by
      have h1 : ∀ x : (Bool × ι) × ι,
          ∑ y : (Bool × ι) × ι,
            (if u = y.1.2 ∧ v = y.2 then entryRotation (B u v) b y.1.1 else 0) *
            (if y = ((x.1.1, extendInjToPerm e (acc.colIdx x.2) (acc.colIdx_inj x.2) x.1.2), x.2)
              then 1 else 0) =
          if u = extendInjToPerm e (acc.colIdx x.2) (acc.colIdx_inj x.2) x.1.2 ∧ v = x.2 then
            entryRotation (B u v) b x.1.1
          else 0 := by
        intro x
        rw [Finset.sum_eq_single
          ((x.1.1, extendInjToPerm e (acc.colIdx x.2) (acc.colIdx_inj x.2) x.1.2), x.2)]
        · simp
        · intro y _ hy
          simp [hy]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      simp_rw [h1]
      rw [Finset.sum_eq_single
        ((false, (extendInjToPerm e (acc.colIdx v) (acc.colIdx_inj v)).symm u), v)]
      · by_cases hvj : v = j
        · subst hvj
          simp
        · simp [hvj]
      · intro x _ hx
        by_cases hxf : x.1.1 = false
        · have hne : ¬ (u = extendInjToPerm e (acc.colIdx x.2) (acc.colIdx_inj x.2) x.1.2 ∧
              v = x.2) := by
            rintro ⟨hu, hv⟩
            apply hx
            rcases x with ⟨⟨xb, xu⟩, xv⟩
            simp only at hxf hu hv
            subst hxf hv
            simp [hu]
          simp [hne]
        · simp [hxf]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hstep, hPcol]
    have hmem_iff :
        (extendInjToPerm e (acc.colIdx j) (acc.colIdx_inj j)).symm u ∈ Finset.univ.image e ↔
        ∃ k, acc.colIdx j k = u := by
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
        refine ⟨k, ?_⟩
        rw [← extendInjToPerm_apply e (acc.colIdx j) (acc.colIdx_inj j) k, hk,
          Equiv.apply_symm_apply]
      · rintro ⟨k, rfl⟩
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        rw [← extendInjToPerm_apply e (acc.colIdx j) (acc.colIdx_inj j) k,
          Equiv.symm_apply_apply]
    by_cases hvj : v = j
    · subst hvj
      by_cases hk : ∃ k, acc.colIdx v k = u
      · simp [hk, hmem_iff.mpr hk]
      · have hnot : (extendInjToPerm e (acc.colIdx v) (acc.colIdx_inj v)).symm u ∉
            Finset.univ.image e := fun h ↦ hk (hmem_iff.mp h)
        simp [hk, hnot]
    · simp [hvj]
  rw [topLeftBlock_apply, hfactor, Matrix.mul_apply]
  have hsum :
      ∑ p : (Bool × ι) × ι,
        VLᴴ ((false, e ⟨0, acc.hs⟩), i) p * VR p ((false, e ⟨0, acc.hs⟩), j) =
      star (VL ((false, i), j) ((false, e ⟨0, acc.hs⟩), i)) *
        VR ((false, i), j) ((false, e ⟨0, acc.hs⟩), j) := by
    rw [Finset.sum_eq_single ((false, i), j)]
    · rfl
    · intro p _ hp
      rw [Matrix.conjTranspose_apply, hVL p, hVR p]
      by_cases hp1 : p.1.1 = false ∧ p.1.2 = i
      · have hp2 : p.2 ≠ j := by
          intro h
          apply hp
          rcases p with ⟨⟨pb, pu⟩, pv⟩
          simp only at hp1 h
          simp [hp1.1, hp1.2, h]
        simp [hp2]
      · have : ¬ (p.1.1 = false ∧ p.1.2 = i ∧ ∃ l, acc.rowIdx i l = p.2) :=
          fun h ↦ hp1 ⟨h.1, h.2.1⟩
        simp [this]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hsum, hVL, hVR]
  have hsq : (((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (((Real.sqrt s)⁻¹ : ℝ) : ℂ) = ((s : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg s),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases hcov : (∃ l, acc.rowIdx i l = j) ∧ (∃ k, acc.colIdx j k = i)
  · simp only [hcov, and_self, ite_true, Complex.star_def,
      Complex.conj_ofReal, entryRotation, Matrix.of_apply]
    calc
      (((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (B i j * (((Real.sqrt s)⁻¹ : ℝ) : ℂ))
        = (((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (((Real.sqrt s)⁻¹ : ℝ) : ℂ) * B i j := by ring
      _ = (s : ℂ)⁻¹ * B i j := by rw [hsq]
  · simp only [hcov, ite_false]
    by_cases hl : ∃ l, acc.rowIdx i l = j
    · have hk : ¬ ∃ k, acc.colIdx j k = i := fun h ↦ hcov ⟨hl, h⟩
      simp [hl, hk]
    · simp [hl]

/-- Lemma (`lemma: As`, `main.tex:785-788`, exact case): given sparse oracle access to an
`s`-sparse matrix `A` with `‖A i j‖ ≤ 1`, `sparseBlockEncoding acc e A` is an exact block
encoding of `A / s`. -/
theorem lemma_As_exact {s : ℕ} {A : Matrix ι ι ℂ} (acc : SparseAccess s A) (e : Fin s ↪ ι) :
    IsExactBlockEncoding (false, e ⟨0, acc.hs⟩) (((s : ℂ)⁻¹) • A)
      (sparseBlockEncoding acc e A) where
  unitary := sparseBlockEncoding_mem_unitaryGroup acc e acc.entry_bound
  block_eq := by
    ext i j
    rw [topLeftBlock_sparseBlockEncoding]
    simp only [Matrix.smul_apply, smul_eq_mul]
    by_cases h0 : A i j = 0
    · simp [h0]
    · simp [acc.row_cover i j h0, acc.col_cover i j h0]

/-- Elementary Cauchy–Schwarz inequality `(∑_{l : Fin s} f l)^2 ≤ s * ∑_{l : Fin s} (f l)^2`. -/
private theorem sq_sum_fin_le_mul_sum_sq {s : ℕ} (f : Fin s → ℝ) :
    (∑ l : Fin s, f l) ^ 2 ≤ (s : ℝ) * ∑ l : Fin s, (f l) ^ 2 := by
  have hnonneg : 0 ≤ ∑ a : Fin s, ∑ b : Fin s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      ∑ a : Fin s, ∑ b : Fin s, (f a - f b) ^ 2 =
      2 * ((s : ℝ) * ∑ a : Fin s, (f a) ^ 2 - (∑ a : Fin s, f a) ^ 2) := by
    have h1 : ∀ a : Fin s,
        ∑ b : Fin s, (f a - f b) ^ 2 =
        (s : ℝ) * (f a) ^ 2 - 2 * f a * (∑ b : Fin s, f b) + ∑ b : Fin s, (f b) ^ 2 := by
      intro a
      calc
        ∑ b : Fin s, (f a - f b) ^ 2
          = ∑ b : Fin s, ((f a) ^ 2 - 2 * f a * f b + (f b) ^ 2) :=
            Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (∑ _b : Fin s, (f a) ^ 2) - (∑ b : Fin s, 2 * f a * f b) +
              ∑ b : Fin s, (f b) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s : ℝ) * (f a) ^ 2 - 2 * f a * (∑ b : Fin s, f b) + ∑ b : Fin s, (f b) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmid : ∑ a : Fin s, 2 * f a * ∑ b : Fin s, f b =
        2 * (∑ a : Fin s, f a) * ∑ b : Fin s, f b := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmid]
    ring
  linarith

/-- Schur's test for an `s`-sparse matrix `E` supported inside `rowIdx`/`colIdx`: if every entry
satisfies `‖E i j‖ ≤ η`, then `‖E‖ ≤ s * η`. -/
theorem l2_opNorm_le_of_sparse {s : ℕ} {A E : Matrix ι ι ℂ} (acc : SparseAccess s A)
    {η : ℝ} (hη : 0 ≤ η)
    (hsupp : ∀ i j, E i j ≠ 0 → (∃ l, acc.rowIdx i l = j) ∧ (∃ k, acc.colIdx j k = i))
    (hbound : ∀ i j, ‖E i j‖ ≤ η) :
    ‖E‖ ≤ (s : ℝ) * η := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : ι,
      ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) E v).ofLp i‖ ^ 2 ≤
        (s : ℝ) * ∑ j : ι, ‖E i j‖ ^ 2 * ‖v.ofLp j‖ ^ 2 := by
    intro i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have hsum_eq : ∑ j : ι, E i j * v.ofLp j =
        ∑ l : Fin s, E i (acc.rowIdx i l) * v.ofLp (acc.rowIdx i l) := by
      symm
      rw [← Finset.sum_image (f := fun j ↦ E i j * v.ofLp j)
        (fun a _ b _ h ↦ acc.rowIdx_inj i h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hE0 : E i j = 0 := by
        by_contra hne
        rcases (hsupp i j hne).1 with ⟨l, hl⟩
        exact hj (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩)
      simp [hE0]
    rw [hsum_eq]
    calc
      ‖∑ l : Fin s, E i (acc.rowIdx i l) * v.ofLp (acc.rowIdx i l)‖ ^ 2
        ≤ (∑ l : Fin s, ‖E i (acc.rowIdx i l) * v.ofLp (acc.rowIdx i l)‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (s : ℝ) * ∑ l : Fin s, ‖E i (acc.rowIdx i l) * v.ofLp (acc.rowIdx i l)‖ ^ 2 :=
          sq_sum_fin_le_mul_sum_sq _
      _ = (s : ℝ) * ∑ l : Fin s, ‖E i (acc.rowIdx i l)‖ ^ 2 * ‖v.ofLp (acc.rowIdx i l)‖ ^ 2 := by
          simp [mul_pow]
      _ ≤ (s : ℝ) * ∑ j : ι, ‖E i j‖ ^ 2 * ‖v.ofLp j‖ ^ 2 := by
          gcongr
          rw [← Finset.sum_image (f := fun j ↦ ‖E i j‖ ^ 2 * ‖v.ofLp j‖ ^ 2)
            (fun a _ b _ h ↦ acc.rowIdx_inj i h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ ↦ by positivity)
  calc
    ∑ i : ι, ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) E v).ofLp i‖ ^ 2
      ≤ ∑ i : ι, (s : ℝ) * ∑ j : ι, ‖E i j‖ ^ 2 * ‖v.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (s : ℝ) * ∑ j : ι, (∑ i : ι, ‖E i j‖ ^ 2) * ‖v.ofLp j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ ≤ (s : ℝ) * ∑ j : ι, ((s : ℝ) * η ^ 2) * ‖v.ofLp j‖ ^ 2 := by
        gcongr with j _
        have hcol : ∑ i : ι, ‖E i j‖ ^ 2 =
            ∑ k : Fin s, ‖E (acc.colIdx j k) j‖ ^ 2 := by
          symm
          rw [← Finset.sum_image (f := fun i ↦ ‖E i j‖ ^ 2)
            (fun a _ b _ h ↦ acc.colIdx_inj j h)]
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hE0 : E i j = 0 := by
            by_contra hne
            rcases (hsupp i j hne).2 with ⟨k, hk⟩
            exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
          simp [hE0]
        rw [hcol]
        calc
          ∑ k : Fin s, ‖E (acc.colIdx j k) j‖ ^ 2 ≤ ∑ _k : Fin s, η ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ by
              gcongr
              exact hbound _ _
          _ = (s : ℝ) * η ^ 2 := by simp
    _ = (s : ℝ) ^ 2 * η ^ 2 * ∑ j : ι, ‖v.ofLp j‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

/-- Lemma (`lemma: As`, `main.tex:785-788`, approximate case, Gilyén et al. 2019 Lemma 48):
if the entry oracle loads approximations `B i j` satisfying `‖B i j‖ ≤ 1` and
`‖A i j - B i j‖ ≤ ε`, then `sparseBlockEncoding acc e B` is an `ε`-approximated block
encoding of `A / s`. -/
theorem lemma_As_approx {s : ℕ} {A B : Matrix ι ι ℂ} (acc : SparseAccess s A) (e : Fin s ↪ ι)
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ i j, ‖B i j‖ ≤ 1) (happrox : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    IsBlockEncoding (false, e ⟨0, acc.hs⟩) 1 ε (((s : ℂ)⁻¹) • A)
      (sparseBlockEncoding acc e B) where
  unitary := sparseBlockEncoding_mem_unitaryGroup acc e hB
  approx := by
    rw [Complex.ofReal_one, one_smul]
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr acc.hs
    let E := ((s : ℂ)⁻¹) • A - topLeftBlock (false, e ⟨0, acc.hs⟩)
      (sparseBlockEncoding acc e B)
    have hsupp : ∀ i j, E i j ≠ 0 →
        (∃ l, acc.rowIdx i l = j) ∧ (∃ k, acc.colIdx j k = i) := by
      intro i j hne
      by_contra hnot
      apply hne
      simp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        topLeftBlock_sparseBlockEncoding, hnot, ite_false, sub_zero]
      have hA0 : A i j = 0 := by
        by_contra hA
        exact hnot ⟨acc.row_cover i j hA, acc.col_cover i j hA⟩
      simp [hA0]
    have hbound : ∀ i j, ‖E i j‖ ≤ ε / (s : ℝ) := by
      intro i j
      simp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        topLeftBlock_sparseBlockEncoding]
      by_cases hcov : (∃ l, acc.rowIdx i l = j) ∧ (∃ k, acc.colIdx j k = i)
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcov).elim), ← mul_sub, norm_mul, norm_inv,
          Complex.norm_natCast, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (happrox i j) (inv_nonneg.mpr (le_of_lt hspos))
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hcov h).elim), sub_zero]
        have hA0 : A i j = 0 := by
          by_contra hA
          exact hcov ⟨acc.row_cover i j hA, acc.col_cover i j hA⟩
        simp only [hA0, mul_zero, norm_zero]
        exact div_nonneg hε (le_of_lt hspos)
    have hschur := l2_opNorm_le_of_sparse acc (div_nonneg hε (le_of_lt hspos)) hsupp hbound
    have hcancel : (s : ℝ) * (ε / (s : ℝ)) = ε := mul_div_cancel₀ ε (ne_of_gt hspos)
    exact hschur.trans_eq hcancel

end SparseMatrix

end Papers.arxiv_2412_18309
