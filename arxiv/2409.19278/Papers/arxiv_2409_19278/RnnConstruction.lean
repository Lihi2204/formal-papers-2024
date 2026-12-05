module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Explicit construction of recurrent neural networks effectively approximating discrete
   dynamical systems", arXiv:2409.19278 (v1), https://arxiv.org/abs/2409.19278. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2409_19278.Dictionary

/-!
# Explicit Algebraic RNN Construction and Main Approximation Theorem

Formalizes Section 2 (lines 323–457) and Theorem 1 (`\label{L fixed case}`, lines 149–163) of
Nakayama--Yoneda (`arXiv:2409.19278v1`):

- Adjoint key operators $\sigma^*_n(\ell - 1) := 1 / \sigma_n(\ell)$ (`\eqref{adjoint sigma}`),
  inner-product set $G$ (with $L \in G$), and Gram matrix
  $X(h) = [h(\sum_{\ell=1}^L \sigma^*_i(\ell-1)\sigma_j(\ell))]_{i,j}$.
- **Lemma 1** (`\label{l:regular}` / `\label{key lemma}`, lines 346–367): $X(h)$ is invertible
  outside a closed Lebesgue-null zero locus $Z \subseteq \mathbb{R}^G$, and in particular for
  some activation function $h : \mathbb{R} \to [-1, 1]$.
- Explicit algebraic construction (`\eqref{key-formula}`, lines 368–403) of $W = Y X^{-1}$,
  $W^{in} = \sigma^*(0)$, $W^{out} = (a_{k(1)}, \dots, a_{k(N)}) X^{-1}$, $r(0)$, and
  $\hat{y}(0) = \bar{y}_K(0)$, together with **Remark 1** (`W.rank ≤ L - 1`, lines 376–379).
- Exact trajectory equivalence (`constructedRnn_output_eq_symbolicSeries`, lines 404–442):
  $r(t) = X e_{n_t}$ and $\hat{y}(t) = y^*(t)$ for all $t \ge 0$.
- **Theorem 1** (`\label{L fixed case}`, lines 149–163): explicit RNN constructed solely from the
  non-positive history $\{y(t) : t \le 0\}$ (`explicitRnnFromPast`,
  `explicit_rnn_approximation_from_past`, `explicit_rnn_approximation`) with
  $1 \le N \le K^L$, `P.IsValid`, `P.W.rank ≤ L - 1`, and the exact bound
  $|\hat{y}(t) - y(t)| \le (2t + 1) e^{\lambda t} \frac{\sqrt{L} C}{K}$ for every $L \ge 1$,
  $K \ge 1$, $C > 1$, and $t \ge 0$, together with a nontrivial standing-hypothesis non-vacuity
  witness (`theorem_hypotheses_nonvacuous`).

## Source correspondence

- `main.tex` Section 2, eq. `\eqref{adjoint sigma}` (lines 325–343):
  `ValidGrid.adjointKey`, `ValidGrid.keyInnerProd`, `ValidGrid.innerProdSet`,
  `ValidGrid.cast_mem_innerProdSet`, `ValidGrid.rnnGramMatrix`.
- `main.tex` Section 2, Lemma 1 (`\label{l:regular}` /
  `\label{key lemma}`, lines 346–367): `ValidGrid.gramPolyMatrix`, `ValidGrid.gramDetPoly`,
  `ValidGrid.exists_closed_null_gram_singular`, `ValidGrid.exists_activation_invertible`.
- `main.tex` Section 2, eq. `\eqref{key-formula}` & Remark 1
  (lines 368–403): `ValidGrid.rnnTargetMatrix`, `ValidGrid.rnnRecurrentMatrix`,
  `ValidGrid.rnnInputWeights`, `ValidGrid.rnnOutputWeights`, `ValidGrid.rnnInitState`,
  `ValidGrid.rnnInitOutput`, `ValidGrid.constructedRnn`, `ValidGrid.rank_rnnRecurrentMatrix_le`.
- `main.tex` Section 2 (lines 404–442):
  `ValidGrid.constructedRnn_state_and_output_eq`,
  `ValidGrid.constructedRnn_output_eq_symbolicSeries`.
- `main.tex` Section 1, Theorem 1 (`\label{L fixed case}`,
  lines 149–163): `explicitRnnFromPast`, `explicit_rnn_approximation_from_past`,
  `explicit_rnn_approximation`, `theorem_hypotheses_nonvacuous`.

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the Section 2 Voronoi cell-width
spacing discrepancy (lines 186–187, bypassed via the sharp covering-radius bound so Theorem 1
holds verbatim for all $K \ge 1$ and $C > 1$) and the Remark 1 non-strict rank inequality
(`W.rank ≤ L - 1` vs. `W.rank < L - 1`).
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2409_19278

section AdjointAndGram

/-- Adjoint key operator $\sigma^*_n(\ell - 1) := 1 / \sigma_n(\ell)$ (`eq. \eqref{adjoint sigma}`,
line 327), indexed by `l : Fin L` corresponding to $\ell - 1 \in \{0, \dots, L - 1\}$. -/
noncomputable def ValidGrid.adjointKey {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) (l : Fin L) : ℝ :=
  1 / G.keyReal hK n l

/-- Definitional formula for `ValidGrid.adjointKey`. -/
lemma ValidGrid.adjointKey_def {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) (l : Fin L) :
    G.adjointKey hK n l = 1 / G.keyReal hK n l := by
  rfl

/-- Product identity $\sigma^*_n(\ell - 1) \sigma_n(\ell) = 1$. -/
lemma ValidGrid.adjointKey_mul_keyReal {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (n : Fin (G.dictSize hK)) (l : Fin L) :
    G.adjointKey hK n l * G.keyReal hK n l = 1 :=
  one_div_mul_cancel (G.keyReal_ne_zero hK n l)

/-- Adjoint-key inner product $\sum_{\ell=1}^L \sigma^*_i(\ell - 1) \sigma_j(\ell)$. -/
noncomputable def ValidGrid.keyInnerProd {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (i j : Fin (G.dictSize hK)) : ℝ :=
  ∑ l : Fin L, G.adjointKey hK i l * G.keyReal hK j l

/-- Diagonal entries of the inner-product table equal $L$. -/
lemma ValidGrid.keyInnerProd_self {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (i : Fin (G.dictSize hK)) :
    G.keyInnerProd hK i i = (L : ℝ) := by
  simp [ValidGrid.keyInnerProd, G.adjointKey_mul_keyReal]

/-- Off-diagonal entries of the inner-product table never equal $L$ (line 343). -/
lemma ValidGrid.keyInnerProd_ne_of_ne {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {i j : Fin (G.dictSize hK)} (hij : i ≠ j) :
    G.keyInnerProd hK i j ≠ (L : ℝ) := by
  have hsum :
      G.keyInnerProd hK i j = ∑ l : Fin L, G.keyReal hK j l / G.keyReal hK i l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [ValidGrid.adjointKey, div_eq_inv_mul, mul_comm]
  rw [hsum]
  exact G.keyReal_sum_div_ne hK hij

/-- The finite set
$G = \{\sum_{\ell=1}^L \sigma^*_i(\ell - 1) \sigma_j(\ell) : i, j \in \{1, \dots, N\}\}$
(line 341). -/
noncomputable def ValidGrid.innerProdSet {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) : Finset ℝ :=
  (Finset.univ ×ˢ Finset.univ).image
    (fun p : Fin (G.dictSize hK) × Fin (G.dictSize hK) ↦ G.keyInnerProd hK p.1 p.2)

/-- Every entry `G.keyInnerProd hK i j` belongs to `G.innerProdSet hK`. -/
lemma ValidGrid.keyInnerProd_mem_innerProdSet {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (i j : Fin (G.dictSize hK)) :
    G.keyInnerProd hK i j ∈ G.innerProdSet hK :=
  Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))

/-- Since the dictionary is nonempty (`1 ≤ G.dictSize hK`), the diagonal value $L$ belongs to
the inner-product set $G$ (line 343). -/
lemma ValidGrid.cast_mem_innerProdSet {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    (L : ℝ) ∈ G.innerProdSet hK := by
  let i0 : Fin (G.dictSize hK) := ⟨0, G.dictSize_pos hK⟩
  rw [← G.keyInnerProd_self hK i0]
  exact G.keyInnerProd_mem_innerProdSet hK i0 i0

/-- The $N \times N$ Gram matrix
$X(h) = [h(\sum_{\ell=1}^L \sigma^*_i(\ell - 1)\sigma_j(\ell))]_{i,j}$ (line 334). -/
noncomputable def ValidGrid.rnnGramMatrix {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (h : ℝ → ℝ) :
    Matrix (Fin (G.dictSize hK)) (Fin (G.dictSize hK)) ℝ :=
  fun i j ↦ h (G.keyInnerProd hK i j)

end AdjointAndGram

section RegularityLemma

/-- Symbolic $N \times N$ matrix over `MvPolynomial (G.innerProdSet hK) ℝ` placing indeterminate
$x(\gamma)$ at entry $(i, j)$ where
$\gamma = \sum_{\ell=1}^L \sigma^*_i(\ell - 1)\sigma_j(\ell)$. -/
noncomputable def ValidGrid.gramPolyMatrix {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    Matrix (Fin (G.dictSize hK)) (Fin (G.dictSize hK))
      (MvPolynomial (G.innerProdSet hK) ℝ) :=
  fun i j ↦ MvPolynomial.X ⟨G.keyInnerProd hK i j, G.keyInnerProd_mem_innerProdSet hK i j⟩

/-- Determinant polynomial $D \in \mathbb{R}[x_\gamma : \gamma \in G]$ of `gramPolyMatrix`
(line 357). -/
noncomputable def ValidGrid.gramDetPoly {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    MvPolynomial (G.innerProdSet hK) ℝ :=
  (G.gramPolyMatrix hK).det

/-- The determinant polynomial $D$ is nonzero because specializing $x(L) \mapsto T$ and
$x(\gamma) \mapsto 0$ ($\gamma \ne L$) yields $T^N \ne 0$ (lines 360–362). -/
theorem ValidGrid.gramDetPoly_ne_zero {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    G.gramDetPoly hK ≠ 0 := by
  intro hzero
  let f : G.innerProdSet hK → Polynomial ℝ :=
    fun γ ↦ if γ.1 = (L : ℝ) then Polynomial.X else 0
  let ev : MvPolynomial (G.innerProdSet hK) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C f
  have hev_mat :
      ev.mapMatrix (G.gramPolyMatrix hK) =
        Matrix.diagonal (fun _ : Fin (G.dictSize hK) ↦ (Polynomial.X : Polynomial ℝ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ValidGrid.gramPolyMatrix, ev,
      MvPolynomial.eval₂Hom_X', f, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [G.keyInnerProd_self]
    · simp [hij, G.keyInnerProd_ne_of_ne hK hij]
  have hev_det : ev (G.gramDetPoly hK) = (Polynomial.X : Polynomial ℝ) ^ (G.dictSize hK) := by
    rw [ValidGrid.gramDetPoly, RingHom.map_det, hev_mat, Matrix.det_diagonal]
    simp
  rw [hzero, map_zero] at hev_det
  exact pow_ne_zero (G.dictSize hK) Polynomial.X_ne_zero hev_det.symm

/-- **Lemma 1** (`\label{l:regular}` / `\label{key lemma}`, lines 346–367): there exists a closed
set $Z \subseteq \mathbb{R}^G$ of Lebesgue measure zero such that $X(h)$ is invertible (`IsUnit`)
whenever $(h(\gamma))_{\gamma \in G} \notin Z$. -/
theorem ValidGrid.exists_closed_null_gram_singular {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    ∃ Z : Set (G.innerProdSet hK → ℝ),
      IsClosed Z ∧ volume Z = 0 ∧
      ∀ h : ℝ → ℝ, (fun γ : G.innerProdSet hK ↦ h γ.1) ∉ Z →
        IsUnit (G.rnnGramMatrix hK h) := by
  refine ⟨{v : G.innerProdSet hK → ℝ | MvPolynomial.eval v (G.gramDetPoly hK) = 0},
    MvPolynomial.isClosed_zeroLocus_real (G.gramDetPoly hK),
    MvPolynomial.volume_zeroLocus_eq_zero (G.gramDetPoly_ne_zero hK), ?_⟩
  intro h hnotZ
  let v : G.innerProdSet hK → ℝ := fun γ ↦ h γ.1
  have hv_ne : MvPolynomial.eval v (G.gramDetPoly hK) ≠ 0 := hnotZ
  have hmap :
      (MvPolynomial.eval v).mapMatrix (G.gramPolyMatrix hK) = G.rnnGramMatrix hK h := by
    ext i j
    simp [RingHom.mapMatrix_apply, ValidGrid.gramPolyMatrix, ValidGrid.rnnGramMatrix, v]
  have hdet_eq : (G.rnnGramMatrix hK h).det = MvPolynomial.eval v (G.gramDetPoly hK) := by
    rw [← hmap, ← RingHom.map_det, ValidGrid.gramDetPoly]
  rw [Matrix.isUnit_iff_isUnit_det, hdet_eq]
  exact Ne.isUnit hv_ne

/-- Existence of an activation function $h : \mathbb{R} \to [-1, 1]$ for which the Gram matrix
$X(h)$ is invertible. -/
theorem ValidGrid.exists_activation_invertible {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    ∃ h : ℝ → ℝ,
      (∀ x : ℝ, h x ∈ Icc (-1 : ℝ) 1) ∧ IsUnit (G.rnnGramMatrix hK h) := by
  classical
  obtain ⟨v, hv_box, hv_ne⟩ :=
    MvPolynomial.exists_mem_Ioo_eval_ne_zero (G.gramDetPoly_ne_zero hK)
      (a := fun _ ↦ (-1 : ℝ)) (b := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
  let h : ℝ → ℝ := fun x ↦ if hx : x ∈ G.innerProdSet hK then v ⟨x, hx⟩ else 0
  have hrange : ∀ x : ℝ, h x ∈ Icc (-1 : ℝ) 1 := by
    intro x
    dsimp [h]
    split_ifs with hx
    · exact ⟨le_of_lt (hv_box ⟨x, hx⟩).1, le_of_lt (hv_box ⟨x, hx⟩).2⟩
    · exact ⟨by norm_num, by norm_num⟩
  have hmap :
      (MvPolynomial.eval v).mapMatrix (G.gramPolyMatrix hK) = G.rnnGramMatrix hK h := by
    ext i j
    have hmem := G.keyInnerProd_mem_innerProdSet hK i j
    simp [RingHom.mapMatrix_apply, ValidGrid.gramPolyMatrix, ValidGrid.rnnGramMatrix, h, hmem]
  have hdet_eq : (G.rnnGramMatrix hK h).det = MvPolynomial.eval v (G.gramDetPoly hK) := by
    rw [← hmap, ← RingHom.map_det, ValidGrid.gramDetPoly]
  refine ⟨h, hrange, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hdet_eq]
  exact Ne.isUnit hv_ne

end RegularityLemma

section ExplicitRnn

/-- Target shift matrix $Y := [\sum_{\ell=1}^{L-1} \sigma^*_i(\ell) \sigma_j(\ell)]_{i,j}$
(`eq. \eqref{key-formula}`, line 373). -/
noncomputable def ValidGrid.rnnTargetMatrix {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    Matrix (Fin (G.dictSize hK)) (Fin (G.dictSize hK)) ℝ :=
  fun i j ↦ ∑ l : Fin (L - 1),
    G.adjointKey hK i ⟨l.1 + 1, by omega⟩ * G.keyReal hK j ⟨l.1, by omega⟩

/-- Entrywise formula for `ValidGrid.rnnTargetMatrix`. -/
lemma ValidGrid.rnnTargetMatrix_apply {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (i j : Fin (G.dictSize hK)) :
    G.rnnTargetMatrix hK i j =
      ∑ l : Fin (L - 1),
        G.adjointKey hK i ⟨l.1 + 1, by omega⟩ * G.keyReal hK j ⟨l.1, by omega⟩ := by
  rfl

/-- Left factor $A \in \mathbb{R}^{N \times (L - 1)}$ of $Y$ with entries
$A_{i, \ell} = \sigma^*_i(\ell)$ (`Remark 1`, line 377). -/
noncomputable def ValidGrid.rnnFactorLeft {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    Matrix (Fin (G.dictSize hK)) (Fin (L - 1)) ℝ :=
  fun i l ↦ G.adjointKey hK i ⟨l.1 + 1, by omega⟩

/-- Right factor $B \in \mathbb{R}^{(L - 1) \times N}$ of $Y$ with entries
$B_{\ell, j} = \sigma_j(\ell)$ (`Remark 1`, line 377). -/
noncomputable def ValidGrid.rnnFactorRight {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    Matrix (Fin (L - 1)) (Fin (G.dictSize hK)) ℝ :=
  fun l j ↦ G.keyReal hK j ⟨l.1, by omega⟩

/-- Factorization $Y = A B$ (`Remark 1`, line 377). -/
lemma ValidGrid.rnnTargetMatrix_eq_mul {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) :
    G.rnnTargetMatrix hK = G.rnnFactorLeft hK * G.rnnFactorRight hK := by
  ext i j
  simp [ValidGrid.rnnTargetMatrix, ValidGrid.rnnFactorLeft, ValidGrid.rnnFactorRight,
    Matrix.mul_apply]

/-- Explicit recurrent weight matrix $W := Y X(h)^{-1}$ (`eq. \eqref{key-formula}`, line 371). -/
noncomputable def ValidGrid.rnnRecurrentMatrix {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (h : ℝ → ℝ) :
    Matrix (Fin (G.dictSize hK)) (Fin (G.dictSize hK)) ℝ :=
  G.rnnTargetMatrix hK * (G.rnnGramMatrix hK h)⁻¹

/-- Definitional formula $W = Y X(h)^{-1}$ for `ValidGrid.rnnRecurrentMatrix`. -/
lemma ValidGrid.rnnRecurrentMatrix_def {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (h : ℝ → ℝ) :
    G.rnnRecurrentMatrix hK h = G.rnnTargetMatrix hK * (G.rnnGramMatrix hK h)⁻¹ := by
  rfl

/-- **Remark 1** (lines 376–379): the rank of $W = Y X^{-1}$ satisfies `W.rank ≤ L - 1`. -/
theorem ValidGrid.rank_rnnRecurrentMatrix_le {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (h : ℝ → ℝ) :
    (G.rnnRecurrentMatrix hK h).rank ≤ L - 1 := by
  calc
    (G.rnnRecurrentMatrix hK h).rank
      ≤ (G.rnnTargetMatrix hK).rank := Matrix.rank_mul_le_left _ _
    _ = (G.rnnFactorLeft hK * G.rnnFactorRight hK).rank := by
          rw [G.rnnTargetMatrix_eq_mul]
    _ ≤ (G.rnnFactorLeft hK).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin (L - 1)) := Matrix.rank_le_card_width _
    _ = L - 1 := Fintype.card_fin (L - 1)

/-- Explicit input weight vector $W^{in} := \sigma^*(0)$ (line 387). -/
noncomputable def ValidGrid.rnnInputWeights {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    Fin (G.dictSize hK) → ℝ :=
  fun i ↦ G.adjointKey hK i ⟨0, hL⟩

/-- Explicit output weight vector $W^{out} := (a_{k(1)}^K, \dots, a_{k(N)}^K) X(h)^{-1}$
(line 391). -/
noncomputable def ValidGrid.rnnOutputWeights {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (h : ℝ → ℝ) :
    Fin (G.dictSize hK) → ℝ :=
  (G.rnnGramMatrix hK h)⁻¹.transpose.mulVec (fun n ↦ G.valReal hK n)

/-- Explicit initial hidden state
$r(0)_i := h(\sum_{\ell=1}^L \sigma^*_i(\ell - 1)\bar{y}_K(-\ell))$ (line 399). -/
noncomputable def ValidGrid.rnnInitState {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) (h : ℝ → ℝ) :
    Fin (G.dictSize hK) → ℝ :=
  fun i ↦ h (∑ l : Fin L, G.adjointKey hK i l * G.quantizeSeries hK (-(l.1 + 1 : ℕ)))

/-- Explicit initial scalar output $\hat{y}(0) := \bar{y}_K(0)$ (line 400). -/
noncomputable def ValidGrid.rnnInitOutput {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) : ℝ :=
  G.quantizeSeries hK 0

/-- Complete explicitly constructed RNN parameter tuple (`\eqref{key-formula}`, lines 368–403). -/
noncomputable def ValidGrid.constructedRnn {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (h : ℝ → ℝ) :
    RnnParams (G.dictSize hK) where
  W := G.rnnRecurrentMatrix hK h
  wIn := G.rnnInputWeights hK hL
  wOut := G.rnnOutputWeights hK h
  h := h
  r0 := G.rnnInitState hK h
  yHat0 := G.rnnInitOutput hK

/-- When $h(\mathbb{R}) \subseteq [-1, 1]$, `G.constructedRnn hL hK h` satisfies
`RnnParams.IsValid`. -/
theorem ValidGrid.constructedRnn_isValid {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) {h : ℝ → ℝ}
    (hrange : ∀ x : ℝ, h x ∈ Icc (-1 : ℝ) 1) :
    (G.constructedRnn hL hK h).IsValid :=
  (G.constructedRnn hL hK h).isValid_iff.mpr ⟨hrange, G.quantize_mem_Icc hK (y 0)⟩

end ExplicitRnn

section ExactRollout

/-- Matrix-vector product $X e_n$ equals column $n$ of $X$. -/
private lemma mulVec_single_one {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    M.mulVec (Pi.single n (1 : ℝ)) = fun i ↦ M i n := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- For invertible $X$, $W (X e_n) = Y e_n$. -/
lemma ValidGrid.rnnRecurrentMatrix_mulVec_gram {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {h : ℝ → ℝ}
    (hX : IsUnit (G.rnnGramMatrix hK h)) (n : Fin (G.dictSize hK)) :
    (G.rnnRecurrentMatrix hK h).mulVec
        ((G.rnnGramMatrix hK h).mulVec (Pi.single n 1)) =
      (G.rnnTargetMatrix hK).mulVec (Pi.single n 1) := by
  have hdet : IsUnit (G.rnnGramMatrix hK h).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX
  rw [Matrix.mulVec_mulVec, ValidGrid.rnnRecurrentMatrix, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- For invertible $X$, $W^{out} \cdot (X e_n) = a_{k(n)}^K$. -/
lemma ValidGrid.dotProduct_rnnOutputWeights_gram {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hK : 1 ≤ K) {h : ℝ → ℝ}
    (hX : IsUnit (G.rnnGramMatrix hK h)) (n : Fin (G.dictSize hK)) :
    dotProduct (G.rnnOutputWeights hK h)
        ((G.rnnGramMatrix hK h).mulVec (Pi.single n 1)) =
      G.valReal hK n := by
  have hdet : IsUnit (G.rnnGramMatrix hK h).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX
  rw [mulVec_single_one]
  simp only [ValidGrid.rnnOutputWeights, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  calc
    ∑ i : Fin (G.dictSize hK),
        (∑ k : Fin (G.dictSize hK), (G.rnnGramMatrix hK h)⁻¹ k i * G.valReal hK k) *
          G.rnnGramMatrix hK h i n
      = ∑ i : Fin (G.dictSize hK), ∑ k : Fin (G.dictSize hK),
          G.valReal hK k * ((G.rnnGramMatrix hK h)⁻¹ k i * G.rnnGramMatrix hK h i n) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ k : Fin (G.dictSize hK), G.valReal hK k *
          (∑ i : Fin (G.dictSize hK), (G.rnnGramMatrix hK h)⁻¹ k i * G.rnnGramMatrix hK h i n) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ k : Fin (G.dictSize hK),
          G.valReal hK k * (((G.rnnGramMatrix hK h)⁻¹ * G.rnnGramMatrix hK h) k n) := by
          simp [Matrix.mul_apply]
    _ = ∑ k : Fin (G.dictSize hK), G.valReal hK k * (if k = n then 1 else 0) := by
          rw [Matrix.nonsing_inv_mul _ hdet]
          simp [Matrix.one_apply]
    _ = G.valReal hK n := by simp

/-- Pre-activation step identity (line 437): for every $t \in \mathbb{N}$,
$(W (X e_{n_t}) + W^{in} y^*(t))_i = \langle \sigma^*_i, \sigma_{n_{t+1}} \rangle$. -/
lemma ValidGrid.preActivation_step_eq {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    {h : ℝ → ℝ} (hX : IsUnit (G.rnnGramMatrix hK h)) (t : ℕ)
    (i : Fin (G.dictSize hK)) :
    ((G.rnnRecurrentMatrix hK h).mulVec
        ((G.rnnGramMatrix hK h).mulVec
          (Pi.single (G.symbolicDictIdx hL hK hrec t) 1))) i +
      G.rnnInputWeights hK hL i * G.symbolicSeries hL hK hrec (t : ℤ) =
      G.keyInnerProd hK i (G.symbolicDictIdx hL hK hrec (t + 1)) := by
  rw [G.rnnRecurrentMatrix_mulVec_gram hK hX, mulVec_single_one]
  dsimp [ValidGrid.rnnTargetMatrix, ValidGrid.rnnInputWeights, ValidGrid.keyInnerProd]
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [Fin.sum_univ_succ, add_comm]
  congr 1
  · have hlook := G.symbolicSeries_lookback_eq hL hK hrec (t + 1) ⟨0, hL⟩
    have harg : ((t + 1 : ℕ) : ℤ) - ((0 : ℕ) + 1 : ℕ) = (t : ℤ) := by omega
    rw [harg] at hlook
    rw [hlook]
    rfl
  · refine Finset.sum_congr rfl fun (l : Fin L') _ ↦ ?_
    congr 1
    have hlook_t := G.symbolicSeries_lookback_eq hL hK hrec t ⟨l.1, by omega⟩
    have hlook_succ := G.symbolicSeries_lookback_eq hL hK hrec (t + 1) l.succ
    have harg :
        ((t + 1 : ℕ) : ℤ) - (l.succ.1 + 1 : ℕ) = (t : ℤ) - (l.1 + 1 : ℕ) := by
      simp [Fin.val_succ]
    rw [harg] at hlook_succ
    rw [← hlook_t, ← hlook_succ]

/-- Joint inductive rollout identity (lines 414–442): when $X(h)$ is invertible, for every
$t \in \mathbb{N}$, $r(t) = X e_{n_t}$ and $\hat{y}(t) = y^*(t)$. -/
theorem ValidGrid.constructedRnn_state_and_output_eq {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    {h : ℝ → ℝ} (hX : IsUnit (G.rnnGramMatrix hK h)) (t : ℕ) :
    (G.constructedRnn hL hK h).state t =
      (G.rnnGramMatrix hK h).mulVec
        (Pi.single (G.symbolicDictIdx hL hK hrec t) 1) ∧
    (G.constructedRnn hL hK h).output t =
      G.symbolicSeries hL hK hrec (t : ℤ) := by
  induction t with
  | zero =>
      refine ⟨?_, ?_⟩
      · ext i
        rw [RnnParams.state_zero, mulVec_single_one]
        simp only [ValidGrid.constructedRnn, ValidGrid.rnnInitState, ValidGrid.rnnGramMatrix,
          ValidGrid.keyInnerProd]
        congr 1
        refine Finset.sum_congr rfl fun (l : Fin L) _ ↦ ?_
        congr 1
        have hlook := G.symbolicSeries_lookback_eq hL hK hrec 0 l
        have hnonpos : ((0 : ℕ) : ℤ) - (l.1 + 1 : ℕ) ≤ 0 := by omega
        rw [G.symbolicSeries_eq_quantizeSeries_of_nonpos hL hK hrec hnonpos] at hlook
        have harg : ((0 : ℕ) : ℤ) - (l.1 + 1 : ℕ) = -(l.1 + 1 : ℕ) := by omega
        rw [harg] at hlook
        exact hlook
      · rw [RnnParams.output_zero]
        dsimp [ValidGrid.constructedRnn, ValidGrid.rnnInitOutput]
        exact (G.symbolicSeries_eq_quantizeSeries_of_nonpos hL hK hrec le_rfl).symm
  | succ t ih =>
      obtain ⟨ih_state, ih_out⟩ := ih
      have hstate_succ :
          (G.constructedRnn hL hK h).state (t + 1) =
            (G.rnnGramMatrix hK h).mulVec
              (Pi.single (G.symbolicDictIdx hL hK hrec (t + 1)) 1) := by
        ext i
        rw [RnnParams.state_succ, ih_state, ih_out]
        dsimp [ValidGrid.constructedRnn]
        rw [G.preActivation_step_eq hL hK hrec hX t i, mulVec_single_one]
        rfl
      refine ⟨hstate_succ, ?_⟩
      rw [RnnParams.output_succ, hstate_succ]
      dsimp [ValidGrid.constructedRnn]
      rw [G.dotProduct_rnnOutputWeights_gram hK hX]
      exact (G.symbolicSeries_nonneg_eq hL hK hrec (t + 1)).symm

/-- Exact scalar trajectory match $\hat{y}(t) = y^*(t)$ for all $t \in \mathbb{N}$ (line 405). -/
theorem ValidGrid.constructedRnn_output_eq_symbolicSeries {L K : ℕ} {y : ℤ → ℝ} {δ : ℝ}
    (G : ValidGrid L y K δ) (hL : 1 ≤ L) (hK : 1 ≤ K) (hrec : IsRecursiveTimeSeries L y)
    {h : ℝ → ℝ} (hX : IsUnit (G.rnnGramMatrix hK h)) (t : ℕ) :
    (G.constructedRnn hL hK h).output t =
      G.symbolicSeries hL hK hrec (t : ℤ) :=
  (G.constructedRnn_state_and_output_eq hL hK hrec hX t).2

end ExactRollout

section MainTheorem

/-- Explicit RNN construction depending solely on the non-positive-time history
$\{y(t) : t \in \mathbb{Z}_{\le 0}\}$ (Theorem 1, line 154: "composed of $y(t)$
($t \in \mathbb{Z}_{\le 0}$)"). Given $L \ge 1$, $K \ge 1$, $C > 1$, and `yPast`, it selects a
valid covering-radius grid for `extendNonpos yPast` with $\delta = C / K > 1 / K$ and an
invertible activation $h : \mathbb{R} \to [-1, 1]$, returning `⟨N, P⟩`. -/
noncomputable def explicitRnnFromPast {L K : ℕ} {C : ℝ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hC : 1 < C)
    (yPast : {t : ℤ // t ≤ 0} → ℝ) :
    (N : ℕ) × RnnParams N :=
  let hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let hδ_gt : 1 / (K : ℝ) < C / (K : ℝ) := div_lt_div_of_pos_right hC hKpos
  let G : ValidGrid L (extendNonpos yPast) K (C / (K : ℝ)) :=
    (exists_validGrid L (extendNonpos yPast) hK hδ_gt).some
  let h : ℝ → ℝ := (G.exists_activation_invertible hK).choose
  ⟨G.dictSize hK, G.constructedRnn hL hK h⟩

/-- **Theorem 1** (`\label{L fixed case}`, lines 149–163, explicit past-only form):
the RNN `explicitRnnFromPast hL hK hC (fun t ↦ y t.1)`—constructed purely from the non-positive
history $\{y(t) : t \le 0\}$ with no access to $\Phi$, $\lambda$, or $\{y(t) : t > 0\}$—has hidden
dimension $1 \le N \le K^L$, valid parameters `P.IsValid`, recurrent rank `P.W.rank ≤ L - 1`, and
satisfies the exact approximation bound
$$|P.\mathrm{output}\ t - y(t)| \le (2t + 1) e^{\lambda t} \frac{\sqrt{L}\, C}{K}$$
for every $L \ge 1$, $K \ge 1$, $C > 1$, and $t \in \mathbb{N}$. -/
theorem explicit_rnn_approximation_from_past {L : ℕ} (hL : 1 ≤ L)
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y : ℤ → ℝ} {lam : ℝ}
    (hy : GeneratesTimeSeries L Φ y)
    (hrec : IsRecursiveTimeSeries L y)
    (hlam : HasMaxLyapunovExp L Φ lam)
    (hlam_nonneg : 0 ≤ lam)
    {K : ℕ} (hK : 1 ≤ K)
    {C : ℝ} (hC : 1 < C) :
    let res := explicitRnnFromPast hL hK hC (fun t : {t : ℤ // t ≤ 0} ↦ y t.1)
    1 ≤ res.1 ∧ res.1 ≤ K ^ L ∧ res.2.IsValid ∧ res.2.W.rank ≤ L - 1 ∧
      ∀ t : ℕ, |res.2.output t - y (t : ℤ)| ≤
        (2 * (t : ℝ) + 1) * Real.exp (lam * (t : ℝ)) * (Real.sqrt L * C / (K : ℝ)) := by
  let yPast : {t : ℤ // t ≤ 0} → ℝ := fun t ↦ y t.1
  let y₀ : ℤ → ℝ := extendNonpos yPast
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hδ_gt : 1 / (K : ℝ) < C / (K : ℝ) := div_lt_div_of_pos_right hC hKpos
  have hδ_nonneg : 0 ≤ C / (K : ℝ) := by positivity
  let G : ValidGrid L y₀ K (C / (K : ℝ)) :=
    (exists_validGrid L y₀ hK hδ_gt).some
  let h : ℝ → ℝ := (G.exists_activation_invertible hK).choose
  have hspec := (G.exists_activation_invertible hK).choose_spec
  have hrange : ∀ x : ℝ, h x ∈ Icc (-1 : ℝ) 1 := hspec.1
  have hX : IsUnit (G.rnnGramMatrix hK h) := hspec.2
  have hy_eq : ∀ s : ℤ, s ≤ 0 → y₀ s = y s := fun s hs ↦ extendNonpos_of_nonpos yPast hs
  have hy₀_mem : ∀ s : ℤ, y₀ s ∈ Icc (-1 : ℝ) 1 :=
    extendNonpos_mem_Icc (fun t ↦ hy.mem_Icc t.1)
  have hrec₀ : IsRecursiveTimeSeries L y₀ :=
    hrec.of_eq_nonpos (fun s hs ↦ (hy_eq s hs).symm)
  dsimp only [explicitRnnFromPast]
  refine ⟨G.dictSize_pos hK, G.dictSize_le hK,
    G.constructedRnn_isValid hL hK hrange,
    G.rank_rnnRecurrentMatrix_le hK h, ?_⟩
  intro t
  rw [G.constructedRnn_output_eq_symbolicSeries hL hK hrec₀ hX t]
  have herr :=
    G.abs_symbolicSeries_sub_le_of_eq_nonpos hL hK hδ_nonneg hy₀_mem hy_eq hy hlam hlam_nonneg
      hrec₀ t
  have hfactor : Real.sqrt L * (C / (K : ℝ)) = Real.sqrt L * C / (K : ℝ) := by ring
  rw [hfactor] at herr
  exact herr

/-- **Theorem 1** (`\label{L fixed case}`, lines 149–163, verbatim):
for any $L \ge 1$, any discrete dynamical system $\Phi : [-1, 1]^L \to [-1, 1]^L$ generating a
recursive time series $y : \mathbb{Z} \to [-1, 1]$ with finite maximum Lyapunov exponent
$\lambda \ge 0$, any grid size $K \ge 1$, and any constant $C > 1$, there exist $N$ with
$1 \le N \le K^L$ and explicit RNN parameters `P : RnnParams N` (composed solely of
$\{y(t) : t \le 0\}$, valid in the sense `P.IsValid`, and satisfying `P.W.rank ≤ L - 1`) such that
for every $t \in \mathbb{N}$,
$$|P.\mathrm{output}\ t - y(t)| \le (2t + 1) e^{\lambda t} \frac{\sqrt{L}\, C}{K}.$$ -/
theorem explicit_rnn_approximation {L : ℕ} (hL : 1 ≤ L)
    {Φ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L)} {y : ℤ → ℝ} {lam : ℝ}
    (hy : GeneratesTimeSeries L Φ y)
    (hrec : IsRecursiveTimeSeries L y)
    (hlam : HasMaxLyapunovExp L Φ lam)
    (hlam_nonneg : 0 ≤ lam)
    {K : ℕ} (hK : 1 ≤ K)
    {C : ℝ} (hC : 1 < C) :
    ∃ (N : ℕ) (P : RnnParams N),
      1 ≤ N ∧ N ≤ K ^ L ∧ P.IsValid ∧ P.W.rank ≤ L - 1 ∧
      ∀ t : ℕ, |P.output t - y (t : ℤ)| ≤
        (2 * (t : ℝ) + 1) * Real.exp (lam * (t : ℝ)) * (Real.sqrt L * C / (K : ℝ)) := by
  let res := explicitRnnFromPast hL hK hC (fun t : {t : ℤ // t ≤ 0} ↦ y t.1)
  exact ⟨res.1, res.2,
    explicit_rnn_approximation_from_past hL hy hrec hlam hlam_nonneg hK hC⟩

/-- Standing-hypothesis non-vacuity witness for Theorem 1: for $L = 2$, the delay-coordinate map
$\Phi(w_1, w_2) = (-w_1, w_1)$ on $[-1, 1]^2$ generates the non-constant period-$2$ recursive time
series $y(t) = (-1)^t / 2$ with strictly positive finite maximum Lyapunov exponent
$\lambda = \log \sqrt{2} > 0$. -/
theorem theorem_hypotheses_nonvacuous :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (y : ℤ → ℝ) (lam : ℝ),
      IsDelayCoordMap 2 Φ ∧
      GeneratesTimeSeries 2 Φ y ∧
      IsRecursiveTimeSeries 2 y ∧
      HasMaxLyapunovExp 2 Φ lam ∧
      0 < lam ∧
      y 0 ≠ y 1 := by
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then -(w 0) else w 0)
  let y : ℤ → ℝ := fun t ↦ if Even t then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  let lam : ℝ := Real.log (Real.sqrt 2)
  have hΦ_delay : IsDelayCoordMap 2 Φ := by
    rw [isDelayCoordMap_def]
    refine ⟨?_, ?_⟩
    · intro w hw i
      have hw0 := hw 0
      fin_cases i
      · simp only [Φ, Fin.zero_eta, ↓reduceIte, mem_Icc] at hw0 ⊢
        constructor <;> linarith
      · simp only [Φ, Fin.mk_one, one_ne_zero, ↓reduceIte, mem_Icc] at hw0 ⊢
        exact hw0
    · intro w _ i
      fin_cases i
      simp [Φ]
  have hy_gen : GeneratesTimeSeries 2 Φ y := by
    rw [generatesTimeSeries_def]
    refine ⟨?_, ?_⟩
    · intro t
      dsimp [y]
      split_ifs <;> constructor <;> norm_num
    · intro t
      ext i
      fin_cases i
      · simp only [delayVec_apply, Fin.zero_eta, Fin.val_zero, Nat.cast_zero, sub_zero, Φ,
          ↓reduceIte, y]
        by_cases ht : Even t
        · have ht1 : ¬ Even (t + 1) := by
            intro h
            have h1 : Even (1 : ℤ) := (Int.even_add.mp h).mp ht
            exact (by decide : ¬ Even (1 : ℤ)) h1
          simp [ht, ht1]
          ring
        · have ht1 : Even (t + 1) := by
            rw [Int.even_add]
            exact iff_of_false ht (by decide)
          simp [ht, ht1]
          ring
      · simp [delayVec_apply, Φ]
  have hy_rec : IsRecursiveTimeSeries 2 y := by
    rw [isRecursiveTimeSeries_def]
    intro ε hε
    refine ⟨fun j : ℕ ↦ -(2 * (j : ℤ)), ?_, ?_⟩
    · rw [Filter.tendsto_atBot]
      intro b
      refine Filter.eventually_atTop.mpr ⟨Int.toNat (-b), fun j hj ↦ ?_⟩
      omega
    · intro j
      have hvec : delayVec 2 y (-(2 * (j : ℤ))) = delayVec 2 y 0 := by
        ext i
        fin_cases i
        · have hev : Even (-(2 * (j : ℤ))) := ⟨-(j : ℤ), by ring⟩
          simp [delayVec_apply, y, hev]
        · have hodd : ¬ Even (-(2 * (j : ℤ)) - 1) := by
            rintro ⟨k, hk⟩
            omega
          have hodd0 : ¬ Even ((-1 : ℤ)) := by decide
          simp [delayVec_apply, y, hodd, hodd0]
      rw [hvec, sub_self, norm_zero]
      exact hε
  have hnorm_le : ∀ w w' : EuclideanSpace ℝ (Fin 2),
      ‖Φ w - Φ w'‖ ≤ Real.sqrt 2 * ‖w - w'‖ := by
    intro w w'
    have hrhs : 0 ≤ Real.sqrt 2 * ‖w - w'‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) hrhs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Φ, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w 1 - w' 1)]
  have hbdd : BddAbove (lyapunovQuotientSet 2 Φ) := by
    refine ⟨Real.sqrt 2, ?_⟩
    intro q hq
    rcases mem_lyapunovQuotientSet_iff.mp hq with ⟨w, _, w', _, hne, rfl⟩
    have hpos : 0 < ‖w - w'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (div_le_iff₀ hpos).mpr (hnorm_le w w')
  have hmem_sqrt2 : Real.sqrt 2 ∈ lyapunovQuotientSet 2 Φ := by
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then 1 else 0)
    let w' : EuclideanSpace ℝ (Fin 2) := 0
    have hw : w ∈ DelayCube 2 := by
      intro i
      fin_cases i <;> simp [w]
    have hw' : w' ∈ DelayCube 2 := by
      intro i
      simp [w']
    have hne : w ≠ w' := by
      intro heq
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      simp [w, w'] at h0
    have hnorm_w : ‖w - w'‖ = 1 := by
      have hsq : ‖w - w'‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [w, w']
      have hnn : 0 ≤ ‖w - w'‖ := norm_nonneg _
      nlinarith
    have hnorm_Φ : ‖Φ w - Φ w'‖ = Real.sqrt 2 := by
      have hsq : ‖Φ w - Φ w'‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        simp [Φ, w, w']
      have hnn1 : 0 ≤ ‖Φ w - Φ w'‖ := norm_nonneg _
      have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    rw [mem_lyapunovQuotientSet_iff]
    refine ⟨w, hw, w', hw', hne, ?_⟩
    rw [hnorm_Φ, hnorm_w, div_one]
  have hsup : sSup (lyapunovQuotientSet 2 Φ) = Real.sqrt 2 := by
    refine le_antisymm ?_ (le_csSup hbdd hmem_sqrt2)
    refine csSup_le ⟨Real.sqrt 2, hmem_sqrt2⟩ ?_
    intro q hq
    rcases mem_lyapunovQuotientSet_iff.mp hq with ⟨w, _, w', _, hne, rfl⟩
    have hpos : 0 < ‖w - w'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (div_le_iff₀ hpos).mpr (hnorm_le w w')
  have hsqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlam : HasMaxLyapunovExp 2 Φ lam := by
    rw [hasMaxLyapunovExp_def]
    refine ⟨hbdd, ?_⟩
    rw [hsup]
    exact Real.exp_log (by linarith)
  have hlam_pos : 0 < lam := Real.log_pos hsqrt2_gt_one
  have hy_ne : y 0 ≠ y 1 := by
    have h0 : Even (0 : ℤ) := ⟨0, by ring⟩
    have h1 : ¬ Even (1 : ℤ) := by decide
    simp only [y, h0, ↓reduceIte, h1]
    norm_num
  exact ⟨Φ, y, lam, hΦ_delay, hy_gen, hy_rec, hlam, hlam_pos, hy_ne⟩

end MainTheorem

end Papers.arxiv_2409_19278
