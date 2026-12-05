module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff
public import Papers.arxiv_2406_05512.Defs
public import Papers.arxiv_2406_05512.PathSpectrum

import Mathlib.Data.Finset.Sort

/-!
# Grounded Stochastic Path-Graph Centrality and Super-Stochastic Eigenvalue Bounds

Extremal spectral bounds for super-stochastic port perturbations on finite graphs, the grounded
Laplacian submatrix carrier (bridged to `SimpleGraph.groundedLapMatrix` from
`PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff`) and its affine bridge to
`groundedSubmatrix`, unique `k`-port `IsMSubLEOptimal` optimality of `pathOptimalCenters n k` on
`SimpleGraph.pathGraph n` (`k ∣ n`, `Odd (n / k)`), and the `pathGraph 3` step-size
counterexample from `arXiv:2406.05512v1`, proved under standard Lean axioms.

## Main declarations

- `superStochasticMatrix_bounds`, `one_lt_maxEigenvalue_superStochasticMatrix`.
- `groundedLaplacian`, `groundedLaplacian_def`, `groundedLaplacian_eq_submatrix`,
  `groundedLaplacian_apply`, `isHermitian_groundedLaplacian`, `posSemidef_groundedLaplacian`,
  `groundedSubmatrix_eq_one_sub_smul`, `maxEigenvalue_groundedSubmatrix`.
- `minEigenvalue_groundedLaplacian_pathOptimalCenters`,
  `minEigenvalue_groundedLaplacian_lt_of_ne`.
- `maxEigenvalue_groundedSubmatrix_pathOptimalCenters`,
  `maxEigenvalue_groundedSubmatrix_pathOptimalCenters_half`,
  `groundedSubmatrix_pathGraph_strictMin`, `isMSubLEOptimal_pathOptimalCenters`,
  `isMSubLEOptimal_pathGraph_iff`, `pathGraph_kports_msub_and_nodal_iff`,
  `not_maxEigenvalue_groundedSubmatrix_eq_cos_pathGraph_three`.

## Source correspondence

Corresponds to `arXiv:2406.05512v1`:
- `\label{rem:interpretation:Submat}` -> `groundedLaplacian`, `groundedLaplacian_eq_submatrix`,
  `isHermitian_groundedLaplacian`, `posSemidef_groundedLaplacian`,
  `groundedSubmatrix_eq_one_sub_smul`, `maxEigenvalue_groundedSubmatrix`.
- `\label{rem:interpretation:Supmat}` -> `superStochasticMatrix_bounds`,
  `one_lt_maxEigenvalue_superStochasticMatrix`.
- `\label{thm:kports_path}` -> `minEigenvalue_groundedLaplacian_pathOptimalCenters`,
  `minEigenvalue_groundedLaplacian_lt_of_ne`, `maxEigenvalue_groundedSubmatrix_pathOptimalCenters`,
  `maxEigenvalue_groundedSubmatrix_pathOptimalCenters_half`,
  `groundedSubmatrix_pathGraph_strictMin`, `isMSubLEOptimal_pathOptimalCenters`,
  `isMSubLEOptimal_pathGraph_iff`, `pathGraph_kports_msub_and_nodal_iff`.

## Formalization notes

- In `\label{thm:kports_path}` (`main.tex`, lines 216--224, and `appendix.tex`, line 168, of
  `arXiv:2406.05512v1`), item 1 writes `λ_max(^{S*} \hat{Z}) = cos(k π / n)` by evaluating the
  Toeplitz formula at `a = c = 1 / 2`, `b = 0` (`τ = 1 / 2`). Under `\label{eq:tau:inequality}`
  (`0 < τ < 1 / Δ = 1 / 2` for `n ≥ 3`), the exact value is `1 - 2 τ (1 - cos(k π / n))`
  (`maxEigenvalue_groundedSubmatrix_pathOptimalCenters`), refuted for `P_3`, `k = 1`, `τ = 1 / 4`
  in `not_maxEigenvalue_groundedSubmatrix_eq_cos_pathGraph_three` (`3 / 4 ≠ 1 / 2`).
-/

public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2406_05512

open Matrix SimpleGraph

/-! ### 1. Super-Stochastic Eigenvalue Bounds -/

section SuperStochasticBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma one_dotProduct_superStochasticMatrix_mulVec (G : SimpleGraph V)
    [DecidableRel G.Adj] (τ ε : ℝ) (S : Finset V) :
    (1 : V → ℝ) ⬝ᵥ (superStochasticMatrix G τ ε S *ᵥ (1 : V → ℝ)) =
      (Fintype.card V : ℝ) + ε * (S.card : ℝ) := by
  have hZ : stochasticLaplacian G τ *ᵥ (1 : V → ℝ) = 1 := by
    rw [stochasticLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      G.lapMatrix_mulVec_one_eq_zero (R := ℝ), smul_zero, sub_zero]
  have h1 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  have hP : (1 : V → ℝ) ⬝ᵥ (portProj S *ᵥ (1 : V → ℝ)) = (S.card : ℝ) := by
    rw [dotProduct_portProj_mulVec]; simp
  rw [superStochasticMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hZ, h1, hP]

/-- Adding a nonnegative diagonal port perturbation `ε • portProj S` to a doubly stochastic graph
matrix `stochasticLaplacian G τ` keeps its largest eigenvalue in `[1, 1 + ε]`. -/
theorem superStochasticMatrix_bounds [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ ε : ℝ} (hτ0 : 0 ≤ τ) (hτd : ∀ v : V, τ * (G.degree v : ℝ) ≤ 1) (hε : 0 ≤ ε)
    (S : Finset V) :
    1 ≤ (isHermitian_superStochasticMatrix G τ ε S).maxEigenvalue ∧
      (isHermitian_superStochasticMatrix G τ ε S).maxEigenvalue ≤ 1 + ε := by
  have hH := isHermitian_superStochasticMatrix G τ ε S
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  have hlow : 1 ≤ hH.maxEigenvalue := by
    have hray := hH.dotProduct_le_maxEigenvalue_mul (1 : V → ℝ)
    rw [one_dotProduct_superStochasticMatrix_mulVec, h1] at hray
    have : 0 ≤ ε * (S.card : ℝ) := by positivity
    exact le_of_mul_le_mul_right (by linarith) hcard
  refine ⟨hlow, ?_⟩
  have hds := stochasticLaplacian_mem_doublyStochastic G hτ0 hτd
  obtain ⟨v, hv1, hvEig⟩ := exists_unit_eigenvector_maxEigenvalue hH
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i : V ↦ |v i|) Finset.univ_nonempty
  have hvpos : 0 < |v i₀| := by
    by_contra hle; push Not at hle
    have hv0 : v = 0 := funext fun i ↦
      abs_eq_zero.mp (le_antisymm ((hi₀ i (Finset.mem_univ i)).trans hle) (abs_nonneg _))
    simp [hv0] at hv1
  set μ := hH.maxEigenvalue
  have hi := congrFun hvEig i₀
  rw [superStochasticMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at hi
  have hZabs : |(stochasticLaplacian G τ *ᵥ v) i₀| ≤ |v i₀| := by
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : V, stochasticLaplacian G τ i₀ j * v j|
        ≤ ∑ j : V, |stochasticLaplacian G τ i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, stochasticLaplacian G τ i₀ j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hds)]
      _ ≤ ∑ j : V, stochasticLaplacian G τ i₀ j * |v i₀| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j))
              (nonneg_of_mem_doublyStochastic hds)
      _ = |v i₀| := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hds i₀, one_mul]
  have hPabs : |ε * (portProj S *ᵥ v) i₀| ≤ ε * |v i₀| := by
    rw [abs_mul, abs_of_nonneg hε, portProj_mulVec_apply]
    exact mul_le_mul_of_nonneg_left (by split_ifs <;> simp) hε
  have habs : μ * |v i₀| ≤ (1 + ε) * |v i₀| := calc
    μ * |v i₀| = |(stochasticLaplacian G τ *ᵥ v) i₀ + ε * (portProj S *ᵥ v) i₀| := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ μ), ← abs_mul, hi]
    _ ≤ |v i₀| + ε * |v i₀| := (abs_add_le _ _).trans (add_le_add hZabs hPabs)
    _ = (1 + ε) * |v i₀| := by ring
  exact le_of_mul_le_mul_right habs hvpos

/-- Whenever `0 < ε` and `S` is nonempty, `superStochasticMatrix G τ ε S` has largest eigenvalue
strictly greater than `1`. -/
theorem one_lt_maxEigenvalue_superStochasticMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℝ) {ε : ℝ} (hε : 0 < ε) {S : Finset V} (hS : S.Nonempty) :
    let _ : Nonempty V := ⟨hS.choose⟩
    1 < (isHermitian_superStochasticMatrix G τ ε S).maxEigenvalue := by
  intro _
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hray := (isHermitian_superStochasticMatrix G τ ε S).dotProduct_le_maxEigenvalue_mul
    (1 : V → ℝ)
  have h1 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  rw [one_dotProduct_superStochasticMatrix_mulVec, h1] at hray
  exact lt_of_mul_lt_mul_right (a := (Fintype.card V : ℝ)) (by nlinarith) hcard.le

end SuperStochasticBounds

/-! ### 2. Grounded Graph Laplacian Carrier and Affine Bridge -/

section GroundedLaplacian

variable {V : Type*} [Fintype V]

/-- Principal grounded Laplacian submatrix obtained by deleting rows and columns in `S` from
the unit-weight graph Laplacian (`SimpleGraph.groundedLapMatrix G (fun _ ↦ 1) (S : Set V)`). -/
noncomputable def groundedLaplacian (G : SimpleGraph V) (S : Finset V) :
    Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ :=
  G.groundedLapMatrix (fun _ ↦ 1) (S : Set V)

/-- Definitional unfolding of `groundedLaplacian`. -/
theorem groundedLaplacian_def (G : SimpleGraph V) (S : Finset V) :
    groundedLaplacian G S = G.groundedLapMatrix (fun _ ↦ 1) (S : Set V) := by rfl

/-- Equivalence between `groundedLaplacian G S` and the principal submatrix of `G.lapMatrix ℝ`.
-/
theorem groundedLaplacian_eq_submatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    groundedLaplacian G S = (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val := by
  ext u v
  rw [groundedLaplacian_def, groundedLapMatrix_apply, Matrix.submatrix_apply,
    SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases huv : u.1 = v.1
  · rw [weightedLapMatrix_def]
    simp only [huv, ↓reduceIte, SimpleGraph.irrefl, sub_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, G.card_neighborFinset_eq_degree]
  · rw [weightedLapMatrix_apply_of_ne G (fun _ ↦ 1) huv]
    simp only [huv, ↓reduceIte, zero_sub]
    split_ifs <;> norm_num

/-- Entrywise evaluation of `groundedLaplacian G S`. -/
@[simp, grind =]
theorem groundedLaplacian_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : {v : V // v ∉ S}) :
    groundedLaplacian G S u v = G.lapMatrix ℝ u.1 v.1 := by
  rw [groundedLaplacian_eq_submatrix, Matrix.submatrix_apply]

/-- `groundedLaplacian G S` is real symmetric (`IsHermitian`). -/
theorem isHermitian_groundedLaplacian (G : SimpleGraph V) (S : Finset V) :
    (groundedLaplacian G S).IsHermitian := by
  classical
  rw [groundedLaplacian_eq_submatrix]
  exact (G.isHermitian_lapMatrix ℝ).submatrix Subtype.val

/-- `groundedLaplacian G S` is positive semidefinite. -/
theorem posSemidef_groundedLaplacian (G : SimpleGraph V) (S : Finset V) :
    (groundedLaplacian G S).PosSemidef := by
  classical
  rw [groundedLaplacian_eq_submatrix]
  exact (G.posSemidef_lapMatrix ℝ).submatrix Subtype.val

/-- If `G` is connected and `S` is nonempty, then `groundedLaplacian G S` is positive definite. -/
theorem posDef_groundedLaplacian_of_connected (G : SimpleGraph V) (hconn : G.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    (groundedLaplacian G S).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_groundedLaplacian G S) fun x hx ↦ ?_
  refine lt_of_le_of_ne' ((posSemidef_groundedLaplacian G S).dotProduct_mulVec_nonneg x) fun h0 ↦ ?_
  simp only [star_trivial] at h0
  let y : V → ℝ := fun v ↦ if h : v ∉ S then x ⟨v, h⟩ else 0
  have hy_mem : ∀ v ∈ S, y v = 0 := fun v hv ↦ by simp [y, hv]
  have hy_notMem : ∀ (v : {v : V // v ∉ S}), y v.1 = x v := fun v ↦ by simp [y, v.2]
  have hsum_compl : ∀ f : V → ℝ, (∀ v ∈ S, f v = 0) →
      ∑ v : V, f v = ∑ v : {v : V // v ∉ S}, f v.1 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.filter_subset (· ∉ S) Finset.univ)
      (fun v _ hv ↦ hf v (by simpa using hv)),
      Finset.sum_subtype (Finset.univ.filter (· ∉ S)) (p := fun v ↦ v ∉ S) (fun _ ↦ by simp) f]
  have hquad : x ⬝ᵥ (groundedLaplacian G S *ᵥ x) = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [hsum_compl _ (fun u hu ↦ by simp [hy_mem u hu])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hsum_compl _ (fun v hv ↦ by simp [hy_mem v hv])]
    simp only [hy_notMem, groundedLaplacian_apply]
  have hlin := G.lapMatrix_toLinearMap₂' ℝ y
  rw [Matrix.toLinearMap₂'_apply'] at hlin
  have hsum_zero : ∑ u : V, ∑ v : V, (if G.Adj u v then (y u - y v) ^ 2 else 0) = 0 := by
    linarith
  have hadj_eq : ∀ u v : V, G.Adj u v → y u = y v := by
    intro u v hadj
    have hu : ∑ w : V, (if G.Adj u w then (y u - y w) ^ 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity).mp hsum_zero
        u (Finset.mem_univ u)
    have huv : (if G.Adj u v then (y u - y v) ^ 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by split_ifs <;> positivity).mp hu
        v (Finset.mem_univ v)
    simp only [hadj, ↓reduceIte] at huv
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp huv)
  have hreach : ∀ {u v : V}, G.Reachable u v → y u = y v := by
    intro u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj_eq _ _ h).trans ih
  obtain ⟨s₀, hs₀⟩ := hS
  apply hx
  ext u
  have hyu : y u.1 = 0 := (hreach (hconn.preconnected u.1 s₀)).trans (hy_mem s₀ hs₀)
  simpa [y, u.2] using hyu

variable [DecidableEq V]

/-- Affine identity `groundedSubmatrix G τ S = I - τ • groundedLaplacian G S`. -/
theorem groundedSubmatrix_eq_one_sub_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℝ) (S : Finset V) :
    groundedSubmatrix G τ S =
      (1 : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ) - τ • groundedLaplacian G S := by
  ext u v
  simp [groundedSubmatrix_def, stochasticLaplacian_def, groundedLaplacian_apply,
    Matrix.one_apply, Subtype.ext_iff]

/-- Whenever `S.card < Fintype.card V` and `0 < τ`,
`(isHermitian_groundedSubmatrix G τ S).maxEigenvalue` equals
`1 - τ * (isHermitian_groundedLaplacian G S).minEigenvalue`. -/
theorem maxEigenvalue_groundedSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ : ℝ} (hτ : 0 < τ) {S : Finset V} (hS : S.card < Fintype.card V) :
    let _ : Nonempty {v : V // v ∉ S} := complNonempty_of_card_lt hS
    (isHermitian_groundedSubmatrix G τ S).maxEigenvalue =
      1 - τ * (isHermitian_groundedLaplacian G S).minEigenvalue := by
  intro _
  rw [isHermitian_maxEigenvalue_congr (groundedSubmatrix_eq_one_sub_smul G τ S)
      (isHermitian_groundedSubmatrix G τ S)
      (isHermitian_one_sub_smul (isHermitian_groundedLaplacian G S) τ),
    maxEigenvalue_one_sub_pos_smul (isHermitian_groundedLaplacian G S) hτ]

end GroundedLaplacian

/-! ### 3. Isolated Contiguous Path Gaps and Optimal Grounded Spectrum -/

section PathGroundedSpectrum

private def gapEmb {n : ℕ} {S : Finset (Fin n)} {a m : ℕ} (ham : a + m ≤ n)
    (hdisj : ∀ i : Fin m, (⟨a + i.1, by omega⟩ : Fin n) ∉ S) (i : Fin m) :
    {v : Fin n // v ∉ S} := ⟨⟨a + i.1, by omega⟩, hdisj i⟩

private lemma gapEmb_injective {n : ℕ} {S : Finset (Fin n)} {a m : ℕ} (ham : a + m ≤ n)
    (hdisj : ∀ i : Fin m, (⟨a + i.1, by omega⟩ : Fin n) ∉ S) :
    Function.Injective (gapEmb ham hdisj) := fun i j hij ↦ by
  have hval := congrArg (fun u : {v : Fin n // v ∉ S} ↦ u.1.1) hij
  dsimp [gapEmb] at hval; ext; omega

private def gapZeroPad {n : ℕ} {S : Finset (Fin n)} (a m : ℕ) (z : Fin m → ℝ)
    (u : {v : Fin n // v ∉ S}) : ℝ :=
  if h : a ≤ u.1.1 ∧ u.1.1 < a + m then z ⟨u.1.1 - a, by omega⟩ else 0

@[simp] private lemma gapZeroPad_gapEmb {n : ℕ} {S : Finset (Fin n)} {a m : ℕ} (ham : a + m ≤ n)
    (hdisj : ∀ i : Fin m, (⟨a + i.1, by omega⟩ : Fin n) ∉ S) (z : Fin m → ℝ) (i : Fin m) :
    gapZeroPad a m z (gapEmb ham hdisj i) = z i := by
  have hi : a ≤ a + i.1 ∧ a + i.1 < a + m := ⟨by omega, by omega⟩
  simp only [gapZeroPad, gapEmb, hi, and_self, ↓reduceDIte]; congr 1; ext; dsimp; omega

private lemma sum_mul_gapZeroPad {n : ℕ} {S : Finset (Fin n)} {a m : ℕ} (ham : a + m ≤ n)
    (hdisj : ∀ i : Fin m, (⟨a + i.1, by omega⟩ : Fin n) ∉ S)
    (f : {v : Fin n // v ∉ S} → ℝ) (z : Fin m → ℝ) :
    ∑ u : {v : Fin n // v ∉ S}, f u * gapZeroPad a m z u =
      ∑ i : Fin m, f (gapEmb ham hdisj i) * z i := by
  let s : Finset {v : Fin n // v ∉ S} := Finset.univ.image (gapEmb ham hdisj)
  have hsub : ∑ u ∈ s, f u * gapZeroPad a m z u =
      ∑ u : {v : Fin n // v ∉ S}, f u * gapZeroPad a m z u := by
    refine Finset.sum_subset (Finset.subset_univ s) fun u _ hnot ↦ ?_
    have hrange : ¬ (a ≤ u.1.1 ∧ u.1.1 < a + m) := fun ⟨h1, h2⟩ ↦ hnot <| by
      rw [Finset.mem_image]
      exact ⟨⟨u.1.1 - a, by omega⟩, Finset.mem_univ _, by ext; dsimp [gapEmb]; omega⟩
    simp [gapZeroPad, hrange]
  rw [← hsub, Finset.sum_image fun _ _ _ _ hij ↦ gapEmb_injective ham hdisj hij]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [gapZeroPad_gapEmb]

private lemma groundedLaplacian_outside_gap_eq_zero {n : ℕ} {S : Finset (Fin n)} {a m : ℕ}
    (ham : a + m ≤ n) (hdisj : ∀ i : Fin m, (⟨a + i.1, by omega⟩ : Fin n) ∉ S)
    (hleft : ∀ h0 : 0 < a, (⟨a - 1, by omega⟩ : Fin n) ∈ S)
    (hright : ∀ hlt : a + m < n, (⟨a + m, hlt⟩ : Fin n) ∈ S)
    {u : {v : Fin n // v ∉ S}} (hu : ¬ (a ≤ u.1.1 ∧ u.1.1 < a + m)) (i : Fin m) :
    groundedLaplacian (pathGraph n) S u (gapEmb ham hdisj i) = 0 := by
  rw [groundedLaplacian_eq_submatrix, Matrix.submatrix_apply, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  have hne : u.1 ≠ (gapEmb ham hdisj i).1 := fun heq ↦ by
    have hval := congrArg Fin.val heq; dsimp [gapEmb] at hval; exact hu ⟨by omega, by omega⟩
  have hnotadj : ¬ (pathGraph n).Adj u.1 (gapEmb ham hdisj i).1 := by
    rw [pathGraph_adj]; dsimp [gapEmb]; rintro (h1 | h2)
    · exact u.2 ((show u.1 = ⟨a - 1, by omega⟩ by ext; dsimp; omega) ▸ hleft (by omega))
    · have hlt : a + m < n := by have := u.1.isLt; omega
      exact u.2 ((show u.1 = ⟨a + m, hlt⟩ by ext; dsimp; omega) ▸ hright hlt)
  simp [hne, hnotadj]

private lemma groundedLaplacian_mulVec_gapZeroPad {n : ℕ} {S : Finset (Fin n)} {a m : ℕ}
    (ham : a + m ≤ n) (hdisj : ∀ i : Fin m, (⟨a + i.1, by omega⟩ : Fin n) ∉ S)
    (hleft : ∀ h0 : 0 < a, (⟨a - 1, by omega⟩ : Fin n) ∈ S)
    (hright : ∀ hlt : a + m < n, (⟨a + m, hlt⟩ : Fin n) ∈ S) (z : Fin m → ℝ) :
    groundedLaplacian (pathGraph n) S *ᵥ gapZeroPad a m z =
      gapZeroPad a m
        (((pathGraph n).lapMatrix ℝ).submatrix (fun i : Fin m ↦ ⟨a + i.1, by omega⟩)
          (fun i : Fin m ↦ ⟨a + i.1, by omega⟩) *ᵥ z) := by
  ext u; rw [Matrix.mulVec, dotProduct, sum_mul_gapZeroPad ham hdisj]
  by_cases hu : a ≤ u.1.1 ∧ u.1.1 < a + m
  · simp only [gapZeroPad, hu, and_self, ↓reduceDIte, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [groundedLaplacian_eq_submatrix, Matrix.submatrix_apply]
    congr 2; ext; dsimp [gapEmb]; omega
  · simp only [gapZeroPad, hu, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [groundedLaplacian_outside_gap_eq_zero ham hdisj hleft hright hu i, zero_mul]

private lemma minEigenvalue_groundedLaplacian_le_gap {n : ℕ} {S : Finset (Fin n)} {a m : ℕ}
    [Nonempty {v : Fin n // v ∉ S}] [Nonempty (Fin m)] (ham : a + m ≤ n)
    (hdisj : ∀ i : Fin m, (⟨a + i.1, by omega⟩ : Fin n) ∉ S)
    (hleft : ∀ h0 : 0 < a, (⟨a - 1, by omega⟩ : Fin n) ∈ S)
    (hright : ∀ hlt : a + m < n, (⟨a + m, hlt⟩ : Fin n) ∈ S) :
    (isHermitian_groundedLaplacian (pathGraph n) S).minEigenvalue ≤
      (((pathGraph n).isHermitian_lapMatrix ℝ).submatrix
        (fun i : Fin m ↦ ⟨a + i.1, by omega⟩)).minEigenvalue := by
  have hB : (((pathGraph n).lapMatrix ℝ).submatrix (fun i : Fin m ↦ ⟨a + i.1, by omega⟩)
      (fun i : Fin m ↦ ⟨a + i.1, by omega⟩)).IsHermitian :=
    ((pathGraph n).isHermitian_lapMatrix ℝ).submatrix _
  obtain ⟨x, hx1, hxEig⟩ := exists_unit_eigenvector_minEigenvalue hB
  have hw1 : gapZeroPad (S := S) a m x ⬝ᵥ gapZeroPad (S := S) a m x = 1 := by
    rw [dotProduct, sum_mul_gapZeroPad ham hdisj]; simpa [dotProduct] using hx1
  have hwne : gapZeroPad (S := S) a m x ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  refine minEigenvalue_le_of_eigenvector (isHermitian_groundedLaplacian (pathGraph n) S)
    hwne ?_
  rw [groundedLaplacian_mulVec_gapZeroPad ham hdisj hleft hright x, hxEig]
  ext u; simp only [gapZeroPad, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma exists_pathHalfBlock {n k : ℕ} (hk : 1 ≤ k) (hklt : k < n) (hkn : k ∣ n)
    (hodd : Odd (n / k)) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ 2 * ℓ + 1 ≤ n ∧ n = k * (2 * ℓ + 1) ∧ n - k = 2 * k * ℓ ∧
      n - ℓ = (k - 1) * (2 * ℓ + 1) + ℓ + 1 ∧
      Real.pi / (2 * (ℓ : ℝ) + 1) = (k : ℝ) * Real.pi / (n : ℝ) ∧
      (∀ i : Fin k, pathOptimalCenterIdx n k i = i.1 * (2 * ℓ + 1) + ℓ) ∧
      (∀ p : Fin n, p ∈ pathOptimalCenters n k ↔ p.1 % (2 * ℓ + 1) = ℓ) := by
  have hmul : k * (n / k) = n := Nat.mul_div_cancel' hkn
  obtain ⟨ℓ, hr⟩ := hodd
  have hn : n = k * (2 * ℓ + 1) := by rw [← hr, hmul]
  have hℓ1 : 1 ≤ ℓ := by
    obtain rfl | hpos := Nat.eq_zero_or_pos ℓ
    · simp at hn; omega
    · exact hpos
  have h2ℓ : 2 * ℓ + 1 ≤ n := hn ▸ le_trans (by simp) (Nat.mul_le_mul_right (2 * ℓ + 1) hk)
  have hk_split : (k - 1) * (2 * ℓ + 1) + (2 * ℓ + 1) = n := by
    cases k with | zero => omega | succ k' => simpa [Nat.succ_mul] using hn.symm
  have hnk : n - k = 2 * k * ℓ := by
    have : k * (2 * ℓ + 1) = 2 * k * ℓ + k := by ring
    omega
  have hidx : ∀ i : Fin k, pathOptimalCenterIdx n k i = i.1 * (2 * ℓ + 1) + ℓ := fun i ↦ by
    rw [pathOptimalCenterIdx_def, hr]
    have : (2 * i.1 + 1) * (2 * ℓ + 1) = 2 * (i.1 * (2 * ℓ + 1) + ℓ) + 1 := by ring
    omega
  refine ⟨ℓ, hℓ1, h2ℓ, hn, hnk, by omega, ?_, hidx, fun p ↦ ?_⟩
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hℓ0 : (2 : ℝ) * (ℓ : ℝ) + 1 ≠ 0 := by positivity
    rw [hn]; push_cast; field_simp [hk0, hℓ0]
  · rw [mem_pathOptimalCenters_iff hklt.le]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hmod ↦ ?_⟩
    · rw [hi, hidx i, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    · let q := p.1 / (2 * ℓ + 1)
      have hqk : q < k := Nat.div_lt_of_lt_mul (by linarith [p.isLt])
      refine ⟨⟨q, hqk⟩, ?_⟩
      rw [hidx ⟨q, hqk⟩]; have := Nat.div_add_mod p.1 (2 * ℓ + 1); dsimp [q] at *; linarith

/-- When `1 ≤ k < n`, `k ∣ n`, and `Odd (n / k)`, the minimum eigenvalue of
`groundedLaplacian (pathGraph n) (pathOptimalCenters n k)` equals `2 - 2 * Real.cos (k * π / n)`.
-/
theorem minEigenvalue_groundedLaplacian_pathOptimalCenters {n k : ℕ} (hk : 1 ≤ k)
    (hklt : k < n) (hkn : k ∣ n) (hodd : Odd (n / k)) :
    let _ : Nonempty {v : Fin n // v ∉ pathOptimalCenters n k} :=
      complNonempty_of_card_lt
        (by rw [card_pathOptimalCenters hklt.le, Fintype.card_fin]; exact hklt)
    (isHermitian_groundedLaplacian (pathGraph n) (pathOptimalCenters n k)).minEigenvalue =
      2 - 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by
  intro _
  set Sstar := pathOptimalCenters n k
  obtain ⟨ℓ, hℓ1, h2ℓ, _, _, hn_sub_ℓ, hangle, _, hmod⟩ := exists_pathHalfBlock hk hklt hkn hodd
  have hℓn : ℓ < n := by omega
  have hL_disj : ∀ i : Fin ℓ, (⟨0 + i.1, by omega⟩ : Fin n) ∉ Sstar := fun i hmem ↦ by
    have hm := (hmod _).mp hmem; dsimp at hm
    rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hm; omega
  have hL_right : ∀ hlt : 0 + ℓ < n, (⟨0 + ℓ, hlt⟩ : Fin n) ∈ Sstar := fun _ ↦ by
    rw [hmod]; dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have hub : (isHermitian_groundedLaplacian (pathGraph n) Sstar).minEigenvalue ≤
      2 - 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by
    have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ1⟩⟩
    have hgap := minEigenvalue_groundedLaplacian_le_gap (by omega : 0 + ℓ ≤ n)
      hL_disj (fun h0 ↦ by omega) hL_right
    have hsub : ((pathGraph n).lapMatrix ℝ).submatrix (fun i : Fin ℓ ↦ ⟨0 + i.1, by omega⟩)
        (fun i : Fin ℓ ↦ ⟨0 + i.1, by omega⟩) =
        (pathGraph ℓ).lapMatrix ℝ + Matrix.single ⟨ℓ - 1, by omega⟩ ⟨ℓ - 1, by omega⟩ 1 := by
      rw [← submatrix_left_lapMatrix_pathGraph hℓ1 hℓn]
      ext i j; simp [Fin.castLE]
    have hcongr := Matrix.IsHermitian.minEigenvalue_congr hsub
      (((pathGraph n).isHermitian_lapMatrix ℝ).submatrix _)
      (isHermitian_lapMatrix_add_single (pathGraph ℓ) ⟨ℓ - 1, by omega⟩)
    rwa [hcongr, minEigenvalue_lapMatrix_add_last hℓ1, hangle] at hgap
  have hR_disj : ∀ i : Fin ℓ, (⟨n - ℓ + i.1, by omega⟩ : Fin n) ∉ Sstar := fun i hmem ↦ by
    have hm := (hmod _).mp hmem; dsimp at hm
    rw [show n - ℓ + i.1 = (k - 1) * (2 * ℓ + 1) + (ℓ + 1 + i.1) by omega,
      Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)] at hm; omega
  have hR_left : ∀ _ : 0 < n - ℓ, (⟨n - ℓ - 1, by omega⟩ : Fin n) ∈ Sstar := fun _ ↦ by
    rw [hmod]; dsimp
    rw [show n - ℓ - 1 = (k - 1) * (2 * ℓ + 1) + ℓ by omega,
      Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  let midStart (r : Fin (k - 1)) : ℕ := r.1 * (2 * ℓ + 1) + ℓ + 1
  have hM_lt (r : Fin (k - 1)) : midStart r + 2 * ℓ < n := by
    dsimp [midStart]
    have := Nat.mul_le_mul_right (2 * ℓ + 1) (show r.1 + 1 ≤ k - 1 by omega)
    have : (r.1 + 1) * (2 * ℓ + 1) = r.1 * (2 * ℓ + 1) + 2 * ℓ + 1 := by ring
    omega
  have hM_le (r : Fin (k - 1)) : midStart r + 2 * ℓ ≤ n := (hM_lt r).le
  have hM_disj (r : Fin (k - 1)) :
      ∀ i : Fin (2 * ℓ), (⟨midStart r + i.1, by have := hM_le r; omega⟩ : Fin n) ∉ Sstar := by
    intro i hmem; have hm := (hmod _).mp hmem; dsimp [midStart] at hm
    by_cases hlow : i.1 < ℓ
    · rw [show r.1 * (2 * ℓ + 1) + ℓ + 1 + i.1 = r.1 * (2 * ℓ + 1) + (ℓ + 1 + i.1) by ring,
        Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)] at hm; omega
    · have h1 : (r.1 + 1) * (2 * ℓ + 1) = r.1 * (2 * ℓ + 1) + 2 * ℓ + 1 := by ring
      rw [show r.1 * (2 * ℓ + 1) + ℓ + 1 + i.1 = (r.1 + 1) * (2 * ℓ + 1) + (i.1 - ℓ) by omega,
        Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)] at hm; omega
  have hM_left (r : Fin (k - 1)) : ∀ _ : 0 < midStart r,
      (⟨midStart r - 1, by have := hM_le r; omega⟩ : Fin n) ∈ Sstar := by
    intro _; rw [hmod]; dsimp [midStart]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  have hM_right (r : Fin (k - 1)) :
      ∀ hlt : midStart r + 2 * ℓ < n, (⟨midStart r + 2 * ℓ, hlt⟩ : Fin n) ∈ Sstar := by
    intro _; rw [hmod]; dsimp [midStart]
    rw [show r.1 * (2 * ℓ + 1) + ℓ + 1 + 2 * ℓ = (r.1 + 1) * (2 * ℓ + 1) + ℓ by ring,
      Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  refine le_antisymm hub (le_minEigenvalue_of_forall_dotProduct
    (isHermitian_groundedLaplacian (pathGraph n) Sstar) fun y ↦ ?_)
  let yL : Fin ℓ → ℝ := fun i ↦ y (gapEmb (by omega : 0 + ℓ ≤ n) hL_disj i)
  let yM (r : Fin (k - 1)) : Fin (2 * ℓ) → ℝ := fun i ↦ y (gapEmb (hM_le r) (hM_disj r) i)
  let yR : Fin ℓ → ℝ := fun i ↦ y (gapEmb (by omega : n - ℓ + ℓ ≤ n) hR_disj i)
  have hy_decomp : y = gapZeroPad 0 ℓ yL +
      (∑ r : Fin (k - 1), gapZeroPad (midStart r) (2 * ℓ) (yM r)) +
      gapZeroPad (n - ℓ) ℓ yR := by
    ext u; simp only [Pi.add_apply, Finset.sum_apply]
    have hLa : gapZeroPad 0 ℓ yL u = if u.1.1 < ℓ then y u else 0 := by
      dsimp [gapZeroPad, yL]
      split_ifs <;> [(congr 1; ext; dsimp [gapEmb]; omega); omega; omega; rfl]
    have hRa : gapZeroPad (n - ℓ) ℓ yR u = if n - ℓ ≤ u.1.1 then y u else 0 := by
      dsimp [gapZeroPad, yR]; have := u.1.isLt
      split_ifs <;> [(congr 1; ext; dsimp [gapEmb]; omega); omega; omega; rfl]
    have hMa (r : Fin (k - 1)) : gapZeroPad (midStart r) (2 * ℓ) (yM r) u =
        if midStart r ≤ u.1.1 ∧ u.1.1 < midStart r + 2 * ℓ then y u else 0 := by
      dsimp [gapZeroPad, yM]; split_ifs <;> [(congr 1; ext; dsimp [gapEmb]; omega); rfl]
    rw [hLa, hRa, Finset.sum_congr rfl fun r _ ↦ hMa r]
    have hunot : u.1.1 % (2 * ℓ + 1) ≠ ℓ := fun hm ↦ u.2 ((hmod u.1).mpr hm)
    by_cases huL : u.1.1 < ℓ
    · have hsum0 : (∑ r : Fin (k - 1),
          if midStart r ≤ u.1.1 ∧ u.1.1 < midStart r + 2 * ℓ then y u else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          simp [show ¬ (midStart r ≤ u.1.1 ∧ u.1.1 < midStart r + 2 * ℓ) by
            dsimp [midStart]; omega]
      simp [huL, show ¬ (n - ℓ ≤ u.1.1) by omega, hsum0]
    · by_cases huR : n - ℓ ≤ u.1.1
      · have hsum0 : (∑ r : Fin (k - 1),
            if midStart r ≤ u.1.1 ∧ u.1.1 < midStart r + 2 * ℓ then y u else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            have := Nat.mul_le_mul_right (2 * ℓ + 1) (show r.1 + 1 ≤ k - 1 by omega)
            have : (r.1 + 1) * (2 * ℓ + 1) = r.1 * (2 * ℓ + 1) + 2 * ℓ + 1 := by ring
            simp [show ¬ (midStart r ≤ u.1.1 ∧ u.1.1 < midStart r + 2 * ℓ) by
              dsimp [midStart]; omega]
        simp [huL, huR, hsum0]
      · have hu_gt : ℓ + 1 ≤ u.1.1 := by
          have : u.1.1 ≠ ℓ := fun heq ↦ hunot (by rw [heq, Nat.mod_eq_of_lt (by omega)])
          omega
        set q := (u.1.1 - (ℓ + 1)) / (2 * ℓ + 1)
        set rem := (u.1.1 - (ℓ + 1)) % (2 * ℓ + 1)
        have hdm : q * (2 * ℓ + 1) + rem = u.1.1 - (ℓ + 1) := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        have hrem_lt : rem < 2 * ℓ + 1 := Nat.mod_lt _ (by omega)
        have hqk : q < k - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hrem_ne : rem ≠ 2 * ℓ := fun hrem2 ↦ hunot <| by
          have h1 : (q + 1) * (2 * ℓ + 1) = q * (2 * ℓ + 1) + 2 * ℓ + 1 := by ring
          rw [show u.1.1 = (q + 1) * (2 * ℓ + 1) + ℓ by omega,
            Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
        let r₀ : Fin (k - 1) := ⟨q, hqk⟩
        rw [Finset.sum_eq_single r₀]
        · simp [huL, huR, show midStart r₀ ≤ u.1.1 ∧ u.1.1 < midStart r₀ + 2 * ℓ by
            dsimp [midStart, r₀]; omega]
        · intro r _ hne
          have hnot : ¬ (midStart r ≤ u.1.1 ∧ u.1.1 < midStart r + 2 * ℓ) := by
            dsimp [midStart]
            rcases Nat.lt_or_gt_of_ne (fun h : r.1 = q ↦ hne (Fin.ext h)) with hlt | hgt
            · have := Nat.mul_le_mul_right (2 * ℓ + 1) (show r.1 + 1 ≤ q by omega)
              have : (r.1 + 1) * (2 * ℓ + 1) = r.1 * (2 * ℓ + 1) + 2 * ℓ + 1 := by ring
              omega
            · have := Nat.mul_le_mul_right (2 * ℓ + 1) (show q + 1 ≤ r.1 by omega)
              have : (q + 1) * (2 * ℓ + 1) = q * (2 * ℓ + 1) + 2 * ℓ + 1 := by ring
              omega
          simp [hnot]
        · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  have hnorm_split : y ⬝ᵥ y =
      (yL ⬝ᵥ yL) + (∑ r : Fin (k - 1), yM r ⬝ᵥ yM r) + (yR ⬝ᵥ yR) := by
    conv_lhs => rhs; rw [hy_decomp]
    rw [dotProduct_add, dotProduct_add, dotProduct_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact sum_mul_gapZeroPad (by omega : 0 + ℓ ≤ n) hL_disj y yL
    · exact Finset.sum_congr rfl fun r _ ↦ sum_mul_gapZeroPad (hM_le r) (hM_disj r) y (yM r)
    · exact sum_mul_gapZeroPad (by omega : n - ℓ + ℓ ≤ n) hR_disj y yR
  set fL : Fin ℓ → Fin n := fun i ↦ ⟨0 + i.1, by omega⟩
  let fM (r : Fin (k - 1)) : Fin (2 * ℓ) → Fin n :=
    fun i ↦ ⟨midStart r + i.1, by have := hM_le r; omega⟩
  set fR : Fin ℓ → Fin n := fun i ↦ ⟨n - ℓ + i.1, by omega⟩
  set BL := ((pathGraph n).lapMatrix ℝ).submatrix fL fL
  let BM (r : Fin (k - 1)) := ((pathGraph n).lapMatrix ℝ).submatrix (fM r) (fM r)
  set BR := ((pathGraph n).lapMatrix ℝ).submatrix fR fR
  have hquad_split : y ⬝ᵥ (groundedLaplacian (pathGraph n) Sstar *ᵥ y) =
      (yL ⬝ᵥ (BL *ᵥ yL)) + (∑ r : Fin (k - 1), yM r ⬝ᵥ (BM r *ᵥ yM r)) +
        (yR ⬝ᵥ (BR *ᵥ yR)) := by
    conv_lhs => rhs; rw [hy_decomp]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sum, dotProduct_add, dotProduct_add,
      dotProduct_sum,
      groundedLaplacian_mulVec_gapZeroPad (by omega : 0 + ℓ ≤ n) hL_disj
        (fun h0 ↦ by omega) hL_right yL,
      groundedLaplacian_mulVec_gapZeroPad (by omega : n - ℓ + ℓ ≤ n) hR_disj
        hR_left (fun hlt ↦ by omega) yR]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact sum_mul_gapZeroPad (by omega : 0 + ℓ ≤ n) hL_disj y (BL *ᵥ yL)
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [groundedLaplacian_mulVec_gapZeroPad (hM_le r) (hM_disj r) (hM_left r)
        (hM_right r) (yM r)]
      exact sum_mul_gapZeroPad (hM_le r) (hM_disj r) y (BM r *ᵥ yM r)
    · exact sum_mul_gapZeroPad (by omega : n - ℓ + ℓ ≤ n) hR_disj y (BR *ᵥ yR)
  set μstar : ℝ := 2 - 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ))
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ1⟩⟩
  have : Nonempty (Fin (2 * ℓ)) := ⟨⟨0, by omega⟩⟩
  have hPnH := (pathGraph n).isHermitian_lapMatrix ℝ
  have hBL_eq : (hPnH.submatrix fL).minEigenvalue = μstar := by
    have hsub : BL = (pathGraph ℓ).lapMatrix ℝ +
        Matrix.single (⟨ℓ - 1, by omega⟩ : Fin ℓ) (⟨ℓ - 1, by omega⟩ : Fin ℓ) 1 := by
      rw [← submatrix_left_lapMatrix_pathGraph hℓ1 hℓn]
      ext i j; simp [BL, fL, Fin.castLE]
    rw [Matrix.IsHermitian.minEigenvalue_congr hsub (hPnH.submatrix fL)
        (isHermitian_lapMatrix_add_single (pathGraph ℓ) ⟨ℓ - 1, by omega⟩),
      minEigenvalue_lapMatrix_add_last hℓ1, hangle]
  have hBR_eq : (hPnH.submatrix fR).minEigenvalue = μstar := by
    rw [Matrix.IsHermitian.minEigenvalue_congr (submatrix_right_lapMatrix_pathGraph hℓn)
        (hPnH.submatrix fR) (isHermitian_boundaryPseudoToeplitz ℓ),
      minEigenvalue_boundaryPseudoToeplitz hℓ1, hangle]
  have hBM_eq (r : Fin (k - 1)) : (hPnH.submatrix (fM r)).minEigenvalue = μstar := by
    rw [Matrix.IsHermitian.minEigenvalue_congr
        (submatrix_interior_lapMatrix_pathGraph (by dsimp [midStart]; omega) (hM_lt r))
        (hPnH.submatrix (fM r)) (Matrix.isSymm_poissonTridiag (2 * ℓ)),
      minEigenvalue_isHermitian_poissonTridiag (by omega), Nat.cast_mul, Nat.cast_two, hangle]
  have hL_le : μstar * (yL ⬝ᵥ yL) ≤ yL ⬝ᵥ (BL *ᵥ yL) :=
    hBL_eq ▸ (hPnH.submatrix fL).minEigenvalue_mul_dotProduct_le yL
  have hR_le : μstar * (yR ⬝ᵥ yR) ≤ yR ⬝ᵥ (BR *ᵥ yR) :=
    hBR_eq ▸ (hPnH.submatrix fR).minEigenvalue_mul_dotProduct_le yR
  have hM_le_sum : μstar * (∑ r : Fin (k - 1), yM r ⬝ᵥ yM r) ≤
      ∑ r : Fin (k - 1), yM r ⬝ᵥ (BM r *ᵥ yM r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦
      hBM_eq r ▸ (hPnH.submatrix (fM r)).minEigenvalue_mul_dotProduct_le (yM r)
  rw [hnorm_split, hquad_split, mul_add, mul_add]
  exact add_le_add (add_le_add hL_le hM_le_sum) hR_le

/-! ### 4. Strict Eigenvalue Gap for Non-Optimal `k`-Subsets -/

private lemma sum_gaps_prefix {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) (hs : StrictMono s) :
    ∀ t : ℕ, (ht : t ≤ k - 1) →
      s ⟨0, hk⟩ +
        (∑ r : Fin t, (s ⟨r.1 + 1, by omega⟩ - (s ⟨r.1, by omega⟩ + 1))) + t =
        s ⟨t, by omega⟩ := by
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht; rw [Fin.sum_univ_castSucc]
    have iht := ih (by omega)
    have hlt : s ⟨t, by omega⟩ < s ⟨t + 1, by omega⟩ := hs (Fin.mk_lt_mk.mpr (by omega))
    dsimp at *; omega

/-- Every `k`-element vertex subset `S ≠ pathOptimalCenters n k` of `pathGraph n` (`1 ≤ k < n`,
`k ∣ n`, `Odd (n / k)`) has grounded Laplacian minimum eigenvalue strictly smaller than
`2 - 2 * Real.cos (k * π / n)`. -/
theorem minEigenvalue_groundedLaplacian_lt_of_ne {n k : ℕ} (hk : 1 ≤ k) (hklt : k < n)
    (hkn : k ∣ n) (hodd : Odd (n / k)) {S : Finset (Fin n)} (hcard : S.card = k)
    (hne : S ≠ pathOptimalCenters n k) :
    let _ : Nonempty {v : Fin n // v ∉ S} :=
      complNonempty_of_card_lt (by rw [hcard, Fintype.card_fin]; exact hklt)
    (isHermitian_groundedLaplacian (pathGraph n) S).minEigenvalue <
      2 - 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by
  intro _
  obtain ⟨ℓ, hℓ1, _, _, hnk, _, hangle, hidx, _⟩ := exists_pathHalfBlock hk hklt hkn hodd
  let emb : Fin k ↪o Fin n := S.orderEmbOfFin hcard
  let s : Fin k → ℕ := fun i ↦ (emb i).1
  have hs_mono : StrictMono s := fun _ _ hij ↦ emb.strictMono hij
  have hmem_iff : ∀ p : Fin n, p ∈ S ↔ ∃ i : Fin k, s i = p.1 := fun p ↦
    ⟨fun hp ↦ by
      have hp' : p ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin S hcard]; exact hp
      obtain ⟨i, rfl⟩ := hp'; exact ⟨i, rfl⟩,
     fun ⟨i, hi⟩ ↦ Fin.ext hi ▸ Finset.orderEmbOfFin_mem S hcard i⟩
  let g₀ : ℕ := s ⟨0, hk⟩
  let gMid (r : Fin (k - 1)) : ℕ := s ⟨r.1 + 1, by omega⟩ - (s ⟨r.1, by omega⟩ + 1)
  let gLast : ℕ := n - 1 - s ⟨k - 1, by omega⟩
  have hsum_gaps : g₀ + (∑ r : Fin (k - 1), gMid r) + gLast = 2 * k * ℓ := by
    have hpref := sum_gaps_prefix hk s hs_mono (k - 1) le_rfl
    have hslast_lt : s ⟨k - 1, by omega⟩ < n := (emb ⟨k - 1, by omega⟩).isLt
    dsimp [g₀, gMid, gLast] at hpref ⊢; omega
  have hopt_sum : ℓ + (∑ _ : Fin (k - 1), 2 * ℓ) + ℓ = 2 * k * ℓ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    cases k with | zero => omega | succ k' => simp; ring
  have hnot_all_le : ¬ (g₀ ≤ ℓ ∧ (∀ r : Fin (k - 1), gMid r ≤ 2 * ℓ) ∧ gLast ≤ ℓ) := by
    rintro ⟨hle0, hleM, hleL⟩
    have hsumM_le : (∑ r : Fin (k - 1), gMid r) ≤ ∑ _ : Fin (k - 1), 2 * ℓ :=
      Finset.sum_le_sum fun r _ ↦ hleM r
    have hg0_eq : g₀ = ℓ := by omega
    have hgM_eq : ∀ r : Fin (k - 1), gMid r = 2 * ℓ := fun r ↦
      (Finset.sum_eq_sum_iff_of_le fun r _ ↦ hleM r).mp (by omega) r (Finset.mem_univ r)
    have hs_eq : ∀ j : ℕ, (hj : j < k) → s ⟨j, hj⟩ = pathOptimalCenterIdx n k ⟨j, hj⟩ := by
      intro j; induction j with
      | zero => intro hj; rw [hidx]; simpa [g₀] using hg0_eq
      | succ j ih =>
        intro hj; have ihj := ih (by omega); rw [hidx] at ihj ⊢
        have hstep := hgM_eq ⟨j, by omega⟩
        have hlt : s ⟨j, by omega⟩ < s ⟨j + 1, hj⟩ := hs_mono (Fin.mk_lt_mk.mpr (by omega))
        have h1 : (j + 1) * (2 * ℓ + 1) = j * (2 * ℓ + 1) + 2 * ℓ + 1 := by ring
        dsimp [gMid] at hstep ihj ⊢; omega
    apply hne; ext p; rw [hmem_iff p, mem_pathOptimalCenters_iff hklt.le]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, hs_eq i.1 i.isLt]⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, hs_eq i.1 i.isLt]⟩⟩
  have hex_gt : ℓ < g₀ ∨ (∃ r : Fin (k - 1), 2 * ℓ < gMid r) ∨ ℓ < gLast := by
    by_contra hall; push Not at hall; exact hnot_all_le ⟨hall.1, hall.2.1, hall.2.2⟩
  rcases hex_gt with hgt0 | ⟨r, hgtM⟩ | hgtL
  · have hg0_lt : g₀ < n := (emb ⟨0, hk⟩).isLt
    have hdisj : ∀ i : Fin g₀, (⟨0 + i.1, by omega⟩ : Fin n) ∉ S := fun i hmem ↦ by
      obtain ⟨j, hj⟩ := (hmem_iff _).mp hmem
      have hmin : g₀ ≤ s j := hs_mono.monotone (show (⟨0, hk⟩ : Fin k) ≤ j from Nat.zero_le j.1)
      dsimp at hj; omega
    have : Nonempty (Fin g₀) := ⟨⟨0, by omega⟩⟩
    have hgap := minEigenvalue_groundedLaplacian_le_gap
      (by omega : 0 + g₀ ≤ n) hdisj (fun h0 ↦ by omega)
      (fun _ ↦ (hmem_iff _).mpr ⟨⟨0, hk⟩, by simp [g₀]⟩)
    have hsub : ((pathGraph n).lapMatrix ℝ).submatrix (fun i : Fin g₀ ↦ ⟨0 + i.1, by omega⟩)
        (fun i : Fin g₀ ↦ ⟨0 + i.1, by omega⟩) =
        (pathGraph g₀).lapMatrix ℝ + Matrix.single ⟨g₀ - 1, by omega⟩ ⟨g₀ - 1, by omega⟩ 1 := by
      rw [← submatrix_left_lapMatrix_pathGraph (by omega) hg0_lt]
      ext i j; simp [Fin.castLE]
    have hcongr := Matrix.IsHermitian.minEigenvalue_congr hsub
      (((pathGraph n).isHermitian_lapMatrix ℝ).submatrix _)
      (isHermitian_lapMatrix_add_single (pathGraph g₀) ⟨g₀ - 1, by omega⟩)
    rw [hcongr, minEigenvalue_lapMatrix_add_last (by omega),
      ← minEigenvalue_boundaryPseudoToeplitz (by omega : 1 ≤ g₀)] at hgap
    have hstrict := minEigenvalue_boundaryPseudoToeplitz_strictAnti hℓ1 hgt0
    dsimp only at hstrict
    rw [minEigenvalue_boundaryPseudoToeplitz hℓ1, hangle] at hstrict
    exact hgap.trans_lt hstrict
  · let a := s ⟨r.1, by omega⟩ + 1
    let m := gMid r
    have hstep_lt : s ⟨r.1, by omega⟩ < s ⟨r.1 + 1, by omega⟩ :=
      hs_mono (Fin.mk_lt_mk.mpr (by omega))
    have ham_eq : a + m = s ⟨r.1 + 1, by omega⟩ := by dsimp [a, m, gMid]; omega
    have ham_lt : a + m < n := ham_eq ▸ (emb ⟨r.1 + 1, by omega⟩).isLt
    have hdisj : ∀ i : Fin m, (⟨a + i.1, by omega⟩ : Fin n) ∉ S := fun i hmem ↦ by
      obtain ⟨j, hj⟩ := (hmem_iff _).mp hmem; dsimp at hj
      rcases le_or_gt j.1 r.1 with hjle | hjgt
      · have hle : s j ≤ s ⟨r.1, by omega⟩ := hs_mono.monotone hjle
        dsimp [a] at hj; omega
      · have hge : s ⟨r.1 + 1, by omega⟩ ≤ s j :=
          hs_mono.monotone (show (⟨r.1 + 1, by omega⟩ : Fin k) ≤ j from hjgt)
        omega
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have : NeZero (2 * ℓ) := ⟨by omega⟩
    have : NeZero m := ⟨by omega⟩
    have hgap := minEigenvalue_groundedLaplacian_le_gap ham_lt.le hdisj
      (fun _ ↦ (hmem_iff _).mpr ⟨⟨r.1, by omega⟩, rfl⟩)
      (fun _ ↦ (hmem_iff _).mpr ⟨⟨r.1 + 1, by omega⟩, ham_eq.symm⟩)
    have hcongr := Matrix.IsHermitian.minEigenvalue_congr
      (submatrix_interior_lapMatrix_pathGraph (by dsimp [a]; omega) ham_lt)
      (((pathGraph n).isHermitian_lapMatrix ℝ).submatrix _)
      (Matrix.isSymm_poissonTridiag m)
    rw [hcongr, minEigenvalue_isHermitian_poissonTridiag (by omega),
      ← minEigenvalue_poissonTridiag_eq_two_sub_two_cos m] at hgap
    have hstrict := minEigenvalue_poissonTridiag_strictAnti (show 1 ≤ 2 * ℓ by omega) hgtM
    rw [minEigenvalue_poissonTridiag_eq_two_sub_two_cos (2 * ℓ), Nat.cast_mul, Nat.cast_two,
      hangle] at hstrict
    exact hgap.trans_lt hstrict
  · have hslast_lt : s ⟨k - 1, by omega⟩ < n := (emb ⟨k - 1, by omega⟩).isLt
    have hgL_lt : gLast < n := by dsimp [gLast]; omega
    have ha_eq : n - gLast = s ⟨k - 1, by omega⟩ + 1 := by dsimp [gLast]; omega
    have hdisj : ∀ i : Fin gLast, (⟨n - gLast + i.1, by omega⟩ : Fin n) ∉ S := fun i hmem ↦ by
      obtain ⟨j, hj⟩ := (hmem_iff _).mp hmem
      have hmax : s j ≤ s ⟨k - 1, by omega⟩ :=
        hs_mono.monotone (show j ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt j.isLt)
      dsimp at hj; omega
    have : Nonempty (Fin gLast) := ⟨⟨0, by omega⟩⟩
    have hgap := minEigenvalue_groundedLaplacian_le_gap
      (by omega : n - gLast + gLast ≤ n) hdisj
      (fun _ ↦ (hmem_iff _).mpr ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩) (fun hlt ↦ by omega)
    have hcongr := Matrix.IsHermitian.minEigenvalue_congr
      (submatrix_right_lapMatrix_pathGraph hgL_lt)
      (((pathGraph n).isHermitian_lapMatrix ℝ).submatrix _)
      (isHermitian_boundaryPseudoToeplitz gLast)
    rw [hcongr] at hgap
    have hstrict := minEigenvalue_boundaryPseudoToeplitz_strictAnti hℓ1 hgtL
    dsimp only at hstrict
    rw [minEigenvalue_boundaryPseudoToeplitz hℓ1, hangle] at hstrict
    exact hgap.trans_lt hstrict

/-! ### 5. Unique MSub-LE Optimality and Step-Size Counterexample -/

/-- Exact largest eigenvalue `1 - 2 * τ * (1 - cos(k * π / n))` of
`groundedSubmatrix (pathGraph n) τ (pathOptimalCenters n k)` for `0 < τ`. -/
theorem maxEigenvalue_groundedSubmatrix_pathOptimalCenters {n k : ℕ} (hk : 1 ≤ k)
    (hklt : k < n) (hkn : k ∣ n) (hodd : Odd (n / k)) {τ : ℝ} (hτ : 0 < τ) :
    let _ : Nonempty {v : Fin n // v ∉ pathOptimalCenters n k} :=
      complNonempty_of_card_lt
        (by rw [card_pathOptimalCenters hklt.le, Fintype.card_fin]; exact hklt)
    (isHermitian_groundedSubmatrix (pathGraph n) τ (pathOptimalCenters n k)).maxEigenvalue =
      1 - 2 * τ * (1 - Real.cos ((k : ℝ) * Real.pi / (n : ℝ))) := by
  intro _
  have hcard : (pathOptimalCenters n k).card < Fintype.card (Fin n) := by
    rw [card_pathOptimalCenters hklt.le, Fintype.card_fin]; exact hklt
  rw [maxEigenvalue_groundedSubmatrix (pathGraph n) hτ hcard,
    minEigenvalue_groundedLaplacian_pathOptimalCenters hk hklt hkn hodd]; ring

/-- At step size `τ = 1 / 2`, the largest eigenvalue of
`groundedSubmatrix (pathGraph n) (1 / 2) (pathOptimalCenters n k)` equals `cos(k * π / n)`. -/
theorem maxEigenvalue_groundedSubmatrix_pathOptimalCenters_half {n k : ℕ} (hk : 1 ≤ k)
    (hklt : k < n) (hkn : k ∣ n) (hodd : Odd (n / k)) :
    let _ : Nonempty {v : Fin n // v ∉ pathOptimalCenters n k} :=
      complNonempty_of_card_lt
        (by rw [card_pathOptimalCenters hklt.le, Fintype.card_fin]; exact hklt)
    (isHermitian_groundedSubmatrix
      (pathGraph n) (1 / 2) (pathOptimalCenters n k)).maxEigenvalue =
      Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by
  intro _
  rw [maxEigenvalue_groundedSubmatrix_pathOptimalCenters hk hklt hkn hodd (by norm_num)]; ring

/-- For `0 < τ`, `pathOptimalCenters n k` strictly minimizes
`(isHermitian_groundedSubmatrix (pathGraph n) τ S).maxEigenvalue` over all `k`-subsets `S` of
`Fin n`. -/
theorem groundedSubmatrix_pathGraph_strictMin {n k : ℕ} (hk : 1 ≤ k) (hklt : k < n)
    (hkn : k ∣ n) (hodd : Odd (n / k)) {τ : ℝ} (hτ : 0 < τ) {S : Finset (Fin n)}
    (hcard : S.card = k) (hne : S ≠ pathOptimalCenters n k) :
    let _ : Nonempty {v : Fin n // v ∉ pathOptimalCenters n k} :=
      complNonempty_of_card_lt
        (by rw [card_pathOptimalCenters hklt.le, Fintype.card_fin]; exact hklt)
    let _ : Nonempty {v : Fin n // v ∉ S} :=
      complNonempty_of_card_lt (by rw [hcard, Fintype.card_fin]; exact hklt)
    (isHermitian_groundedSubmatrix (pathGraph n) τ (pathOptimalCenters n k)).maxEigenvalue <
      (isHermitian_groundedSubmatrix (pathGraph n) τ S).maxEigenvalue := by
  intro _ _
  have hcardS : S.card < Fintype.card (Fin n) := by rw [hcard, Fintype.card_fin]; exact hklt
  have hcardOpt : (pathOptimalCenters n k).card < Fintype.card (Fin n) := by
    rw [card_pathOptimalCenters hklt.le, Fintype.card_fin]; exact hklt
  rw [maxEigenvalue_groundedSubmatrix (pathGraph n) hτ hcardOpt,
    maxEigenvalue_groundedSubmatrix (pathGraph n) hτ hcardS,
    minEigenvalue_groundedLaplacian_pathOptimalCenters hk hklt hkn hodd]
  have hlt := minEigenvalue_groundedLaplacian_lt_of_ne hk hklt hkn hodd hcard hne
  nlinarith

/-- `pathOptimalCenters n k` satisfies `IsMSubLEOptimal (pathGraph n) τ k` whenever `1 ≤ k < n`,
`k ∣ n`, `Odd (n / k)`, and `0 < τ`. -/
theorem isMSubLEOptimal_pathOptimalCenters {n k : ℕ} (hk : 1 ≤ k) (hklt : k < n)
    (hkn : k ∣ n) (hodd : Odd (n / k)) {τ : ℝ} (hτ : 0 < τ) :
    IsMSubLEOptimal (pathGraph n) τ k (pathOptimalCenters n k) := by
  rw [isMSubLEOptimal_def]
  refine ⟨card_pathOptimalCenters hklt.le, by rw [Fintype.card_fin]; exact hklt,
    fun S' hS' ↦ ?_⟩
  by_cases h : S' = pathOptimalCenters n k
  · subst h; exact le_rfl
  · exact (groundedSubmatrix_pathGraph_strictMin hk hklt hkn hodd hτ hS' h).le

/-- Unique `IsMSubLEOptimal` characterization on `pathGraph n`: for `1 ≤ k < n`, `k ∣ n`,
`Odd (n / k)`, and `0 < τ`, a subset `S` is MSub-LE optimal if and only if
`S = pathOptimalCenters n k`. -/
theorem isMSubLEOptimal_pathGraph_iff {n k : ℕ} (hk : 1 ≤ k) (hklt : k < n) (hkn : k ∣ n)
    (hodd : Odd (n / k)) {τ : ℝ} (hτ : 0 < τ) (S : Finset (Fin n)) :
    IsMSubLEOptimal (pathGraph n) τ k S ↔ S = pathOptimalCenters n k := by
  refine ⟨fun hopt ↦ ?_, fun h ↦ h ▸ isMSubLEOptimal_pathOptimalCenters hk hklt hkn hodd hτ⟩
  rw [isMSubLEOptimal_def] at hopt; obtain ⟨hcard, _, hmin⟩ := hopt; by_contra hne
  linarith [hmin (pathOptimalCenters n k) (card_pathOptimalCenters hklt.le),
    groundedSubmatrix_pathGraph_strictMin hk hklt hkn hodd hτ hcard hne]

/-- Combined MSub-LE `k`-port optimality, optimal sub-stochastic eigenvalue, and `(k + 1)`-st
Laplacian eigenvector nodal zero-locus characterization on `pathGraph n`. -/
theorem pathGraph_kports_msub_and_nodal_iff {n k : ℕ} (hk : 1 ≤ k) (hklt : k < n)
    (hkn : k ∣ n) (hodd : Odd (n / k)) {τ : ℝ} (hτ : 0 < τ) :
    let _ : Nonempty {v : Fin n // v ∉ pathOptimalCenters n k} :=
      complNonempty_of_card_lt
        (by rw [card_pathOptimalCenters hklt.le, Fintype.card_fin]; exact hklt)
    (∀ S : Finset (Fin n), IsMSubLEOptimal (pathGraph n) τ k S ↔ S = pathOptimalCenters n k) ∧
      (isHermitian_groundedSubmatrix (pathGraph n) τ (pathOptimalCenters n k)).maxEigenvalue =
        1 - 2 * τ * (1 - Real.cos ((k : ℝ) * Real.pi / (n : ℝ))) ∧
      (∀ v : Fin n → ℝ, v ≠ 0 →
        (pathGraph n).lapMatrix ℝ *ᵥ v = SimpleGraph.pathLaplacianEigenvalue n k • v →
        ∀ p : Fin n, v p = 0 ↔ p ∈ pathOptimalCenters n k) := by
  intro _
  exact ⟨isMSubLEOptimal_pathGraph_iff hk hklt hkn hodd hτ,
    maxEigenvalue_groundedSubmatrix_pathOptimalCenters hk hklt hkn hodd hτ,
    fun _ hv0 heig p ↦ eq_zero_iff_mem_pathOptimalCenters_of_mulVec hk hklt hkn hodd hv0 heig p⟩

/-- On `pathGraph 3` (`k = 1`, `τ = 1 / 4`), the graph is connected and satisfies the strict
step-size bound `∀ v, (1 / 4) * degree v < 1`, yet the optimal grounded sub-stochastic eigenvalue
is `3 / 4 ≠ cos(π / 3) = 1 / 2`. -/
theorem not_maxEigenvalue_groundedSubmatrix_eq_cos_pathGraph_three :
    let _ : Nonempty {v : Fin 3 // v ∉ pathOptimalCenters 3 1} :=
      complNonempty_of_card_lt
        (by rw [card_pathOptimalCenters (by omega), Fintype.card_fin]; omega)
    (pathGraph 3).Connected ∧
      (0 : ℝ) < 1 / 4 ∧
      (∀ v : Fin 3, (1 / 4 : ℝ) * ((pathGraph 3).degree v : ℝ) < 1) ∧
      (isHermitian_groundedSubmatrix (pathGraph 3) (1 / 4) (pathOptimalCenters 3 1)).maxEigenvalue =
        3 / 4 ∧
      (isHermitian_groundedSubmatrix (pathGraph 3) (1 / 4) (pathOptimalCenters 3 1)).maxEigenvalue ≠
        Real.cos ((1 : ℝ) * Real.pi / (3 : ℝ)) := by
  intro _
  have hdeg : ∀ v : Fin 3, (1 / 4 : ℝ) * ((pathGraph 3).degree v : ℝ) < 1 := fun v ↦ by
    have hle : (pathGraph 3).degree v ≤ 2 := by fin_cases v <;> decide
    have hleR : ((pathGraph 3).degree v : ℝ) ≤ 2 := Nat.cast_le.mpr hle
    linarith
  have hval : (isHermitian_groundedSubmatrix
      (pathGraph 3) (1 / 4) (pathOptimalCenters 3 1)).maxEigenvalue = 3 / 4 := by
    rw [maxEigenvalue_groundedSubmatrix_pathOptimalCenters le_rfl (by omega) (one_dvd 3)
        (by decide) (by norm_num : (0 : ℝ) < 1 / 4)]
    push_cast; rw [one_mul, Real.cos_pi_div_three]; norm_num
  have hne : (isHermitian_groundedSubmatrix
      (pathGraph 3) (1 / 4) (pathOptimalCenters 3 1)).maxEigenvalue ≠
      Real.cos ((1 : ℝ) * Real.pi / (3 : ℝ)) := by
    rw [hval, one_mul, Real.cos_pi_div_three]; norm_num
  exact ⟨SimpleGraph.connected_pathGraph_add_one 2, by norm_num, hdeg, hval, hne⟩

end PathGroundedSpectrum

end Papers.arxiv_2406_05512
