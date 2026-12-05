module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu,
   Ya-Feng Liu, Wing-Kin Ma, "One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to
   Amplitude Retrieval Approach", arXiv:2407.11079 (v1), https://arxiv.org/abs/2407.11079.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_11079/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block

/-!
# One-Bit MIMO Signal Models, QPSK Real Embedding, and Partition Preliminaries

This module formalizes Section II-A and the shared combinatorial partition preliminaries of
Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and Wing-Kin Ma, *"One-Bit MIMO Detection:
From Global Maximum-Likelihood Detector to Amplitude Retrieval Approach"* (`arXiv:2407.11079v1`),
under standard Lean axioms:

* Real probit signal model $\bm r = \mathrm{sgn}(\bm y)$ with $\bm y = \bm H \bm x + \bm v$ over
  the binary hypercube $\{-1, 1\}^N$ and continuous unit box $[-1, 1]^N$, together with Euclidean
  $\ell_2$ norm characterizations on `EuclideanSpace ℝ (Fin N)`.
* Complex QPSK uplink MIMO model $\tilde{\bm r} = \mathcal{Q}(\tilde{\bm y})$ with
  $\tilde{\bm y} = \tilde{\bm H} \tilde{\bm x} + \tilde{\bm v}$ over $\{\pm 1 \pm \mathfrak{j}\}$
  and its real block-matrix embedding with noise scale $\sigma = \tilde{\sigma} / \sqrt{2}$.
* Signed channel rows $\bm b_i = r_i \bm h_i$, signed matrix $\bm B = \mathrm{Diag}(\bm r)\bm H$,
  and equal-sum partition preliminaries with the two-antenna reduction instance.

## Main declarations

* **One-bit quantization and hypercubes**: `Papers.arxiv_2407_11079.signQuantize`,
  `Papers.arxiv_2407_11079.vecSign`, `Papers.arxiv_2407_11079.IsBinaryVec`,
  `Papers.arxiv_2407_11079.IsBoxVec`,
  `Papers.arxiv_2407_11079.isBinaryVec_iff_isBoxVec_and_norm_sq_toLp_eq`,
  `Papers.arxiv_2407_11079.binaryChoice`, `Papers.arxiv_2407_11079.binaryVecFinset`,
  `Papers.arxiv_2407_11079.card_binaryVecFinset`, `Papers.arxiv_2407_11079.unquantizedSignal`,
  `Papers.arxiv_2407_11079.probitObs`, `Papers.arxiv_2407_11079.signedRow`,
  `Papers.arxiv_2407_11079.signedMatrix`.
* **Complex QPSK transformation**: `Papers.arxiv_2407_11079.complexQuantize`,
  `Papers.arxiv_2407_11079.vecComplexQuantize`, `Papers.arxiv_2407_11079.IsQpskVec`,
  `Papers.arxiv_2407_11079.complexToRealVec`, `Papers.arxiv_2407_11079.complexToRealMatrix`,
  `Papers.arxiv_2407_11079.complexToRealVec_signal`,
  `Papers.arxiv_2407_11079.complexToRealVec_vecComplexQuantize`,
  `Papers.arxiv_2407_11079.isQpskVec_iff_isBinaryVec_complexToRealVec`,
  `Papers.arxiv_2407_11079.realNoiseStd`, `Papers.arxiv_2407_11079.realNoiseStd_sq`.
* **Equal-sum partition preliminaries**: `Papers.arxiv_2407_11079.HasEqualPartition`,
  `Papers.arxiv_2407_11079.hasEqualPartition_iff_sum_eq_half`,
  `Papers.arxiv_2407_11079.hasEqualPartition_iff_exists_isBinaryVec_dotProduct_eq_zero`,
  `Papers.arxiv_2407_11079.mlPartitionH`, `Papers.arxiv_2407_11079.mlPartitionR`,
  `Papers.arxiv_2407_11079.dotProduct_signedRow_mlPartition_zero`,
  `Papers.arxiv_2407_11079.dotProduct_signedRow_mlPartition_one`.

## Source correspondence

`arXiv:2407.11079v1` (`maindraftarxiv.tex`):

* Section II-A: probit signal model, binary/box sets,
  and complex QPSK real-block embedding.
* Section II-B and Section IV-A: signed channel rows and
  signed channel matrix $\bm B = \mathrm{Diag}(\bm r)\bm H$.
* Section III-A and Section IV-A: equal-sum partition
  characterization and two-row reduction matrix.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11079

/-! ### 1. One-bit sign quantization and binary/box hypercubes -/

/-- One-bit sign quantizer returning `1` on nonnegative inputs and `-1` on negative inputs. -/
noncomputable def signQuantize (u : ℝ) : ℝ :=
  if 0 ≤ u then 1 else -1

theorem signQuantize_def (u : ℝ) : signQuantize u = if 0 ≤ u then 1 else -1 := by rfl

@[simp]
theorem signQuantize_of_nonneg {u : ℝ} (hu : 0 ≤ u) : signQuantize u = 1 := by
  rw [signQuantize_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd hu hnot

@[simp]
theorem signQuantize_of_neg {u : ℝ} (hu : u < 0) : signQuantize u = -1 := by
  rw [signQuantize_def, ite_eq_right_iff]
  exact fun hle ↦ absurd hle (not_le_of_gt hu)

/-- Every value of `signQuantize` belongs to `{-1, 1}`. -/
theorem signQuantize_eq_one_or_neg_one (u : ℝ) :
    signQuantize u = 1 ∨ signQuantize u = -1 := by
  by_cases hu : 0 ≤ u
  · exact Or.inl (signQuantize_of_nonneg hu)
  · exact Or.inr (signQuantize_of_neg (lt_of_not_ge hu))

@[simp]
theorem signQuantize_eq_one_iff (u : ℝ) : signQuantize u = 1 ↔ 0 ≤ u := by
  constructor
  · intro h
    by_contra hnot
    have hneg := signQuantize_of_neg (lt_of_not_ge hnot)
    linarith
  · exact signQuantize_of_nonneg

@[simp]
theorem signQuantize_eq_neg_one_iff (u : ℝ) : signQuantize u = -1 ↔ u < 0 := by
  constructor
  · intro h
    by_contra hnot
    have hpos := signQuantize_of_nonneg (le_of_not_gt hnot)
    linarith
  · exact signQuantize_of_neg

@[simp]
theorem abs_signQuantize (u : ℝ) : |signQuantize u| = 1 := by
  rcases signQuantize_eq_one_or_neg_one u with h | h <;> simp [h]

@[simp]
theorem signQuantize_sq (u : ℝ) : (signQuantize u) ^ 2 = 1 := by
  rcases signQuantize_eq_one_or_neg_one u with h | h <;> simp [h]

/-- Coordinatewise one-bit sign quantizer on `ι → ℝ`. -/
noncomputable def vecSign {ι : Type*} (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ signQuantize (y i)

theorem vecSign_def {ι : Type*} (y : ι → ℝ) : vecSign y = fun i ↦ signQuantize (y i) := by rfl

@[simp]
theorem vecSign_apply {ι : Type*} (y : ι → ℝ) (i : ι) : vecSign y i = signQuantize (y i) := by rfl

/-- Predicate stating that `x : ι → ℝ` has all entries in `{-1, 1}`. -/
def IsBinaryVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ j : ι, x j = -1 ∨ x j = 1

theorem isBinaryVec_iff {ι : Type*} {x : ι → ℝ} :
    IsBinaryVec x ↔ ∀ j : ι, x j = -1 ∨ x j = 1 := by rfl

/-- Every coordinate of a binary vector squares to `1`. -/
theorem IsBinaryVec.sq_eq_one {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) (j : ι) :
    (x j) ^ 2 = 1 := by
  rcases isBinaryVec_iff.mp hx j with h | h <;> simp [h]

/-- Every coordinate of a binary vector has absolute value `1`. -/
theorem IsBinaryVec.abs_eq_one {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) (j : ι) :
    |x j| = 1 := by
  rcases isBinaryVec_iff.mp hx j with h | h <;> simp [h]

/-- Sum of squared coordinates of any binary vector in `{-1, 1}^N` equals `N`. -/
theorem IsBinaryVec.sum_sq_eq {N : ℕ} {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    (∑ j : Fin N, (x j) ^ 2) = N := by
  have hsum : (∑ j : Fin N, (x j) ^ 2) = ∑ _j : Fin N, (1 : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ hx.sq_eq_one j
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Squared Euclidean $\ell_2$ norm of any binary vector in `{-1, 1}^N` equals `N`. -/
theorem IsBinaryVec.norm_sq_toLp_eq {N : ℕ} {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    ‖WithLp.toLp 2 x‖ ^ 2 = N := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs] using hx.sum_sq_eq

@[simp]
theorem isBinaryVec_vecSign {ι : Type*} (y : ι → ℝ) : IsBinaryVec (vecSign y) := by
  rw [isBinaryVec_iff]
  intro i
  rcases signQuantize_eq_one_or_neg_one (y i) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Predicate stating that `x : ι → ℝ` lies in the unit box `[-1, 1]^ι`. -/
def IsBoxVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ j : ι, x j ∈ Set.Icc (-1 : ℝ) 1

theorem isBoxVec_iff {ι : Type*} {x : ι → ℝ} :
    IsBoxVec x ↔ ∀ j : ι, x j ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Every binary vector lies in the unit box `[-1, 1]^ι`. -/
theorem IsBinaryVec.isBoxVec {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) : IsBoxVec x := by
  rw [isBoxVec_iff]
  intro j
  rcases isBinaryVec_iff.mp hx j with h | h
  · rw [h]; exact ⟨le_rfl, by norm_num⟩
  · rw [h]; exact ⟨by norm_num, le_rfl⟩

/-- Every coordinate of a box vector has square at most `1`. -/
theorem IsBoxVec.sq_le_one {ι : Type*} {x : ι → ℝ} (hx : IsBoxVec x) (j : ι) :
    (x j) ^ 2 ≤ 1 := by
  have hmem := isBoxVec_iff.mp hx j
  nlinarith [hmem.1, hmem.2]

/-- Squared Euclidean $\ell_2$ norm of any box vector in `[-1, 1]^N` is at most `N`. -/
theorem IsBoxVec.norm_sq_toLp_le {N : ℕ} {x : Fin N → ℝ} (hx : IsBoxVec x) :
    ‖WithLp.toLp 2 x‖ ^ 2 ≤ N := by
  rw [EuclideanSpace.norm_sq_eq]
  have hle : (∑ j : Fin N, ‖x j‖ ^ 2) ≤ ∑ _j : Fin N, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs, sq_abs] using hx.sq_le_one j
  simpa using hle

/-- A vector in `ℝ^N` is binary iff it lies in `[-1, 1]^N` and attains squared Euclidean norm
`N` (i.e., is an extreme point of the unit box). -/
theorem isBinaryVec_iff_isBoxVec_and_norm_sq_toLp_eq {N : ℕ} {x : Fin N → ℝ} :
    IsBinaryVec x ↔ IsBoxVec x ∧ ‖WithLp.toLp 2 x‖ ^ 2 = N := by
  constructor
  · exact fun hx ↦ ⟨hx.isBoxVec, hx.norm_sq_toLp_eq⟩
  · rintro ⟨hbox, hnorm⟩
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    have hsum : (∑ j : Fin N, (x j) ^ 2) = N := by
      simpa [Real.norm_eq_abs, sq_abs] using hnorm
    have hdiff : (∑ j : Fin N, (1 - (x j) ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum, sub_self]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ 1 - (x j) ^ 2 :=
      fun j _ ↦ sub_nonneg.mpr (hbox.sq_le_one j)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    rw [isBinaryVec_iff]
    intro j
    have hj : (x j) ^ 2 = 1 := by
      have hj0 := hzero j (Finset.mem_univ j)
      linarith
    exact (sq_eq_one_iff.mp hj).symm

/-- Encodes a Boolean assignment `b : ι → Bool` as a binary vector in `{-1, 1}^ι`. -/
def binaryChoice {ι : Type*} (b : ι → Bool) : ι → ℝ :=
  fun j ↦ if b j then 1 else -1

theorem binaryChoice_def {ι : Type*} (b : ι → Bool) :
    binaryChoice b = fun j ↦ if b j then 1 else -1 := by rfl

@[simp]
theorem binaryChoice_apply {ι : Type*} (b : ι → Bool) (j : ι) :
    binaryChoice b j = if b j then 1 else -1 := by rfl

@[simp]
theorem isBinaryVec_binaryChoice {ι : Type*} (b : ι → Bool) :
    IsBinaryVec (binaryChoice b) := by
  rw [isBinaryVec_iff]
  intro j
  cases h : b j <;> simp [binaryChoice, h]

/-- `binaryChoice` is injective on `ι → Bool`. -/
theorem binaryChoice_injective (ι : Type*) : Function.Injective (binaryChoice (ι := ι)) := by
  intro b₁ b₂ hb
  funext j
  have hj : binaryChoice b₁ j = binaryChoice b₂ j := congrFun hb j
  cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp [binaryChoice_apply, h1, h2] at hj
  · rfl
  · norm_num at hj
  · norm_num at hj
  · rfl

/-- The finite set of all binary vectors in `{-1, 1}^N`. -/
noncomputable def binaryVecFinset (N : ℕ) : Finset (Fin N → ℝ) := by
  classical
  exact Finset.univ.image binaryChoice

theorem binaryVecFinset_eq_image (N : ℕ) [DecidableEq (Fin N → ℝ)] :
    binaryVecFinset N = Finset.univ.image binaryChoice := by
  classical
  rw [binaryVecFinset]
  convert rfl

@[simp]
theorem mem_binaryVecFinset_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ binaryVecFinset N ↔ IsBinaryVec x := by
  classical
  rw [binaryVecFinset, Finset.mem_image]
  constructor
  · rintro ⟨b, -, rfl⟩
    exact isBinaryVec_binaryChoice b
  · intro hx
    refine ⟨fun j ↦ decide (x j = 1), Finset.mem_univ _, ?_⟩
    funext j
    rw [binaryChoice_apply]
    split_ifs with hd
    · exact (of_decide_eq_true hd).symm
    · rcases isBinaryVec_iff.mp hx j with h | h
      · exact h.symm
      · exact absurd (decide_eq_true h) hd

/-- `binaryVecFinset N` is always nonempty. -/
theorem binaryVecFinset_nonempty (N : ℕ) : (binaryVecFinset N).Nonempty :=
  ⟨binaryChoice (fun _ ↦ true), mem_binaryVecFinset_iff.mpr (isBinaryVec_binaryChoice _)⟩

/-- The cardinality of `{-1, 1}^N` is `2 ^ N`. -/
theorem card_binaryVecFinset (N : ℕ) : (binaryVecFinset N).card = 2 ^ N := by
  classical
  rw [binaryVecFinset, Finset.card_image_of_injective _ (binaryChoice_injective (Fin N)),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Unquantized received signal `y = H x + v` in the real probit model. -/
def unquantizedSignal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x : Fin N → ℝ) (v : Fin M → ℝ) : Fin M → ℝ :=
  H.mulVec x + v

theorem unquantizedSignal_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x : Fin N → ℝ) (v : Fin M → ℝ) :
    unquantizedSignal H x v = H.mulVec x + v := by rfl

@[simp]
theorem unquantizedSignal_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin M) :
    unquantizedSignal H x v i = H.mulVec x i + v i := by rfl

/-- One-bit quantized observation `r = vecSign (H x + v)` in the probit model. -/
noncomputable def probitObs {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x : Fin N → ℝ) (v : Fin M → ℝ) : Fin M → ℝ :=
  vecSign (unquantizedSignal H x v)

theorem probitObs_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x : Fin N → ℝ) (v : Fin M → ℝ) :
    probitObs H x v = vecSign (unquantizedSignal H x v) := by rfl

@[simp]
theorem probitObs_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin M) :
    probitObs H x v i = signQuantize (H.mulVec x i + v i) := by rfl

@[simp]
theorem isBinaryVec_probitObs {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x : Fin N → ℝ) (v : Fin M → ℝ) : IsBinaryVec (probitObs H x v) := by
  rw [probitObs_def]
  exact isBinaryVec_vecSign _

/-- Signed channel row vector `b_i = r_i • h_i`, where `h_i` is the `i`-th row of `H`. -/
def signedRow {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (i : Fin M) :
    Fin N → ℝ :=
  fun j ↦ r i * H i j

theorem signedRow_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (i : Fin M) :
    signedRow H r i = fun j ↦ r i * H i j := by rfl

@[simp]
theorem signedRow_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (i : Fin M) (j : Fin N) :
    signedRow H r i j = r i * H i j := by rfl

/-- Signed channel matrix `B = Diag(r) * H`. -/
def signedMatrix {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.diagonal r * H

theorem signedMatrix_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) :
    signedMatrix H r = Matrix.diagonal r * H := by rfl

@[simp]
theorem signedMatrix_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (i : Fin M) (j : Fin N) :
    signedMatrix H r i j = r i * H i j := by
  rw [signedMatrix_def, Matrix.diagonal_mul]

/-- Evaluating `(signedMatrix H r).mulVec x` at coordinate `i` gives the signed inner product. -/
theorem signedMatrix_mulVec_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin M) :
    (signedMatrix H r).mulVec x i = dotProduct (signedRow H r i) x := by
  simp only [Matrix.mulVec, dotProduct, signedMatrix_apply, signedRow_apply]

/-- Factoring the signed row inner product as `r i * (H.mulVec x) i`. -/
theorem dotProduct_signedRow {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin M) :
    dotProduct (signedRow H r i) x = r i * (H.mulVec x) i := by
  simp only [dotProduct, Matrix.mulVec, signedRow_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 2. Complex QPSK MIMO signal model and real block embedding -/

/-- Complex one-bit quantizer applying `signQuantize` to real and imaginary parts. -/
noncomputable def complexQuantize (z : ℂ) : ℂ :=
  ⟨signQuantize z.re, signQuantize z.im⟩

theorem complexQuantize_def (z : ℂ) :
    complexQuantize z = ⟨signQuantize z.re, signQuantize z.im⟩ := by rfl

@[simp]
theorem complexQuantize_re (z : ℂ) : (complexQuantize z).re = signQuantize z.re := by rfl

@[simp]
theorem complexQuantize_im (z : ℂ) : (complexQuantize z).im = signQuantize z.im := by rfl

/-- Coordinatewise complex one-bit quantizer on `Fin M → ℂ`. -/
noncomputable def vecComplexQuantize {M : ℕ} (y : Fin M → ℂ) : Fin M → ℂ :=
  fun i ↦ complexQuantize (y i)

theorem vecComplexQuantize_def {M : ℕ} (y : Fin M → ℂ) :
    vecComplexQuantize y = fun i ↦ complexQuantize (y i) := by rfl

@[simp]
theorem vecComplexQuantize_apply {M : ℕ} (y : Fin M → ℂ) (i : Fin M) :
    vecComplexQuantize y i = complexQuantize (y i) := by rfl

/-- QPSK constellation predicate stating that each entry lies in `{±1 ± j}`. -/
def IsQpskVec {N : ℕ} (x : Fin N → ℂ) : Prop :=
  ∀ j : Fin N, ((x j).re = -1 ∨ (x j).re = 1) ∧ ((x j).im = -1 ∨ (x j).im = 1)

theorem isQpskVec_iff {N : ℕ} {x : Fin N → ℂ} :
    IsQpskVec x ↔
      ∀ j : Fin N, ((x j).re = -1 ∨ (x j).re = 1) ∧ ((x j).im = -1 ∨ (x j).im = 1) := by
  rfl

/-- Real-valued vector representation stacking real and imaginary parts on `Fin K ⊕ Fin K`. -/
def complexToRealVec {K : ℕ} (z : Fin K → ℂ) : Fin K ⊕ Fin K → ℝ :=
  Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)

theorem complexToRealVec_def {K : ℕ} (z : Fin K → ℂ) :
    complexToRealVec z = Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) := by rfl

@[simp]
theorem complexToRealVec_inl {K : ℕ} (z : Fin K → ℂ) (i : Fin K) :
    complexToRealVec z (Sum.inl i) = (z i).re := by rfl

@[simp]
theorem complexToRealVec_inr {K : ℕ} (z : Fin K → ℂ) (i : Fin K) :
    complexToRealVec z (Sum.inr i) = (z i).im := by rfl

/-- Real block matrix representation of a complex channel matrix `H : Matrix (Fin M) (Fin N) ℂ`. -/
def complexToRealMatrix {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M ⊕ Fin M) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (H.map Complex.re) (-H.map Complex.im)
    (H.map Complex.im) (H.map Complex.re)

theorem complexToRealMatrix_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) :
    complexToRealMatrix H =
      Matrix.fromBlocks (H.map Complex.re) (-H.map Complex.im)
        (H.map Complex.im) (H.map Complex.re) := by rfl

@[simp]
theorem complexToRealMatrix_apply_inl_inl {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    complexToRealMatrix H (Sum.inl i) (Sum.inl j) = (H i j).re := by rfl

@[simp]
theorem complexToRealMatrix_apply_inl_inr {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    complexToRealMatrix H (Sum.inl i) (Sum.inr j) = -(H i j).im := by rfl

@[simp]
theorem complexToRealMatrix_apply_inr_inl {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    complexToRealMatrix H (Sum.inr i) (Sum.inl j) = (H i j).im := by rfl

@[simp]
theorem complexToRealMatrix_apply_inr_inr {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    complexToRealMatrix H (Sum.inr i) (Sum.inr j) = (H i j).re := by rfl

/-- Complex matrix-vector multiplication corresponds to block real matrix-vector multiplication. -/
theorem complexToRealVec_mulVec {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) (x : Fin N → ℂ) :
    complexToRealVec (H.mulVec x) =
      (complexToRealMatrix H).mulVec (complexToRealVec x) := by
  rw [complexToRealMatrix_def, Matrix.fromBlocks_mulVec]
  ext i
  cases i with
  | inl k =>
    simp only [complexToRealVec_inl, Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.neg_apply, Function.comp_apply, complexToRealVec_inr,
      Complex.re_sum, Complex.mul_re, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | inr k =>
    simp only [complexToRealVec_inr, Sum.elim_inr, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Function.comp_apply, complexToRealVec_inl,
      Complex.im_sum, Complex.mul_im, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The real block embedding is additive on complex vectors. -/
theorem complexToRealVec_add {M : ℕ} (y v : Fin M → ℂ) :
    complexToRealVec (y + v) = complexToRealVec y + complexToRealVec v := by
  ext i
  cases i <;> simp

/-- Real-valued transformation of the linear complex MIMO signal `H x + v`. -/
theorem complexToRealVec_signal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (x : Fin N → ℂ) (v : Fin M → ℂ) :
    complexToRealVec (H.mulVec x + v) =
      (complexToRealMatrix H).mulVec (complexToRealVec x) + complexToRealVec v := by
  rw [complexToRealVec_add, complexToRealVec_mulVec]

/-- Real-valued embedding commutes with coordinatewise one-bit quantization. -/
theorem complexToRealVec_vecComplexQuantize {M : ℕ} (y : Fin M → ℂ) :
    complexToRealVec (vecComplexQuantize y) = vecSign (complexToRealVec y) := by
  ext i
  cases i <;> simp

/-- A complex vector lies in the QPSK constellation iff its real embedding is binary. -/
theorem isQpskVec_iff_isBinaryVec_complexToRealVec {N : ℕ} (x : Fin N → ℂ) :
    IsQpskVec x ↔ IsBinaryVec (complexToRealVec x) := by
  rw [isQpskVec_iff, isBinaryVec_iff]
  constructor
  · intro hx j
    cases j with
    | inl k => exact (hx k).1
    | inr k => exact (hx k).2
  · exact fun hx k ↦ ⟨hx (Sum.inl k), hx (Sum.inr k)⟩

/-- Real noise standard deviation `σ = σ̃ / √2` corresponding to circular complex Gaussian noise
with variance `σ̃²`. -/
noncomputable def realNoiseStd (σTilde : ℝ) : ℝ :=
  σTilde / Real.sqrt 2

theorem realNoiseStd_def (σTilde : ℝ) : realNoiseStd σTilde = σTilde / Real.sqrt 2 := by rfl

/-- When `0 < σTilde`, the equivalent real noise standard deviation `realNoiseStd σTilde` is
strictly positive. -/
theorem realNoiseStd_pos {σTilde : ℝ} (hσ : 0 < σTilde) : 0 < realNoiseStd σTilde := by
  rw [realNoiseStd_def]
  exact div_pos hσ (Real.sqrt_pos.mpr (by norm_num))

/-- The squared real noise standard deviation equals half the complex noise variance. -/
theorem realNoiseStd_sq (σTilde : ℝ) : (realNoiseStd σTilde) ^ 2 = σTilde ^ 2 / 2 := by
  rw [realNoiseStd_def, div_pow, Real.sq_sqrt (by norm_num)]

/-! ### 3. Equal-sum partition preliminaries -/

/-- Equal-sum partition predicate on a finite weight family `w : Fin n → ℝ`. -/
def HasEqualPartition {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃ S₁ S₂ : Finset (Fin n),
    S₁ ∪ S₂ = Finset.univ ∧ Disjoint S₁ S₂ ∧ (∑ i ∈ S₁, w i) = (∑ i ∈ S₂, w i)

theorem hasEqualPartition_iff {n : ℕ} {w : Fin n → ℝ} :
    HasEqualPartition w ↔
      ∃ S₁ S₂ : Finset (Fin n),
        S₁ ∪ S₂ = Finset.univ ∧ Disjoint S₁ S₂ ∧ (∑ i ∈ S₁, w i) = (∑ i ∈ S₂, w i) := by
  rfl

/-- When the total weight equals `2 * W`, an equal partition is equivalent to both parts summing
to `W`. -/
theorem hasEqualPartition_iff_sum_eq_half {n : ℕ} (w : Fin n → ℝ) (W : ℝ)
    (hW : (∑ i : Fin n, w i) = 2 * W) :
    HasEqualPartition w ↔
      ∃ S₁ S₂ : Finset (Fin n),
        S₁ ∪ S₂ = Finset.univ ∧ Disjoint S₁ S₂ ∧
          (∑ i ∈ S₁, w i) = W ∧ (∑ i ∈ S₂, w i) = W := by
  rw [hasEqualPartition_iff]
  constructor
  · rintro ⟨S₁, S₂, hunion, hdisj, heq⟩
    have htotal : (∑ i ∈ S₁, w i) + (∑ i ∈ S₂, w i) = 2 * W := by
      rw [← Finset.sum_union hdisj, hunion, hW]
    exact ⟨S₁, S₂, hunion, hdisj, by linarith, by linarith⟩
  · rintro ⟨S₁, S₂, hunion, hdisj, h1, h2⟩
    exact ⟨S₁, S₂, hunion, hdisj, h1.trans h2.symm⟩

/-- An equal partition exists iff there is a binary vector in `{-1, 1}^n` orthogonal to `w`. -/
theorem hasEqualPartition_iff_exists_isBinaryVec_dotProduct_eq_zero {n : ℕ} (w : Fin n → ℝ) :
    HasEqualPartition w ↔ ∃ x : Fin n → ℝ, IsBinaryVec x ∧ dotProduct w x = 0 := by
  classical
  rw [hasEqualPartition_iff]
  constructor
  · rintro ⟨S₁, S₂, hunion, hdisj, heq⟩
    let x : Fin n → ℝ := fun i ↦ if i ∈ S₁ then 1 else -1
    have hx : IsBinaryVec x := isBinaryVec_iff.mpr fun i ↦ by
      dsimp [x]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hdot : dotProduct w x = 0 := by
      have hsplit : dotProduct w x =
          (∑ i ∈ S₁, w i * x i) + (∑ i ∈ S₂, w i * x i) := by
        rw [dotProduct, ← hunion, Finset.sum_union hdisj]
      have h1 : (∑ i ∈ S₁, w i * x i) = ∑ i ∈ S₁, w i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [x, hi]
      have h2 : (∑ i ∈ S₂, w i * x i) = -∑ i ∈ S₂, w i := by
        have hneg : (∑ i ∈ S₂, w i * x i) = ∑ i ∈ S₂, -w i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hnot : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
          simp [x, hnot]
        rw [hneg, Finset.sum_neg_distrib]
      rw [hsplit, h1, h2, heq, add_neg_cancel]
    exact ⟨x, hx, hdot⟩
  · rintro ⟨x, hx, hdot⟩
    let S₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
    let S₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = -1
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : x i = 1 := (Finset.mem_filter.mp hi1).2
      have h2 : x i = -1 := (Finset.mem_filter.mp hi2).2
      linarith
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
      exact (isBinaryVec_iff.mp hx i).symm
    have hsplit : dotProduct w x =
        (∑ i ∈ S₁, w i * x i) + (∑ i ∈ S₂, w i * x i) := by
      rw [dotProduct, ← hunion, Finset.sum_union hdisj]
    have h1 : (∑ i ∈ S₁, w i * x i) = ∑ i ∈ S₁, w i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_one]
    have h2 : (∑ i ∈ S₂, w i * x i) = -∑ i ∈ S₂, w i := by
      have hneg : (∑ i ∈ S₂, w i * x i) = ∑ i ∈ S₂, -w i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_neg_one]
      rw [hneg, Finset.sum_neg_distrib]
    have heq : (∑ i ∈ S₁, w i) = ∑ i ∈ S₂, w i := by
      rw [h1, h2] at hsplit
      linarith
    exact ⟨S₁, S₂, hunion, hdisj, heq⟩

/-- Two-row reduction matrix `[wᵀ; -wᵀ]` for the partition hardness reductions. -/
def mlPartitionH {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then w j else -w j

theorem mlPartitionH_def {n : ℕ} (w : Fin n → ℝ) :
    mlPartitionH w = Matrix.of fun i j ↦ if i = 0 then w j else -w j := by rfl

@[simp]
theorem mlPartitionH_apply {n : ℕ} (w : Fin n → ℝ) (i : Fin 2) (j : Fin n) :
    mlPartitionH w i j = if i = 0 then w j else -w j := by rfl

/-- All-ones observation vector in `{-1, 1}^2` for the partition hardness reductions. -/
def mlPartitionR : Fin 2 → ℝ :=
  fun _ ↦ 1

theorem mlPartitionR_def : mlPartitionR = fun _ ↦ 1 := by rfl

@[simp]
theorem mlPartitionR_apply (i : Fin 2) : mlPartitionR i = 1 := by rfl

@[simp]
theorem isBinaryVec_mlPartitionR : IsBinaryVec mlPartitionR := by
  rw [isBinaryVec_iff]
  exact fun i ↦ Or.inr (mlPartitionR_apply i)

/-- Row `0` of the signed partition reduction matrix yields `+dotProduct w x`. -/
theorem dotProduct_signedRow_mlPartition_zero {n : ℕ} (w : Fin n → ℝ) (x : Fin n → ℝ) :
    dotProduct (signedRow (mlPartitionH w) mlPartitionR 0) x = dotProduct w x := by
  simp only [dotProduct, signedRow_apply, mlPartitionR_apply, mlPartitionH_apply,
    ↓reduceIte, one_mul]

/-- Row `1` of the signed partition reduction matrix yields `-dotProduct w x`. -/
theorem dotProduct_signedRow_mlPartition_one {n : ℕ} (w : Fin n → ℝ) (x : Fin n → ℝ) :
    dotProduct (signedRow (mlPartitionH w) mlPartitionR 1) x = -dotProduct w x := by
  simp only [dotProduct, signedRow_apply, mlPartitionR_apply, mlPartitionH_apply,
    one_ne_zero, ↓reduceIte, one_mul, neg_mul, Finset.sum_neg_distrib]

end Papers.arxiv_2407_11079
