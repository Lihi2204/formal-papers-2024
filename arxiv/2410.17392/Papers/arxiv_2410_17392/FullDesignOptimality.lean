module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Rios, Jie Xu, "Experimental
   Designs for Optimizing Last-Mile Delivery", arXiv:2410.17392 (v1),
   https://arxiv.org/abs/2410.17392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17392.Defs
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Full-Design Moment Matrix, Permutation Equivariance, and Universal Optimality

Formalization of Section 3.1 (Corollary 1 and Theorem 2), Section 4.2 (overparameterization and
rank deficiency of unregularized Hamiltonian circuit designs, plus the frequentist ridge estimator
Eq. (6)), and Section 6.1 (Lemma 1, the proof of Corollary 1, and the proof of Theorem 2) of
Nicholas Rios and Jie Xu, *Experimental Designs for Optimizing Last-Mile Delivery*
(`arXiv:2410.17392v1`):

1. **Section 4.2 Overparameterization and Rank Deficiency**:
   The frequentist ridge estimator `ridgeEstimator` (Eq. (6)), vertex-incidence indicators
   `incIndicatorVec` and difference vectors `incDiffVec`, and the proof that for every design `D`
   of Hamiltonian circuits on `m ≥ 3` vertices, `incDiffVec v₁ v₂` lies in the nullspace of
   `designMatrix` and `designGramMatrix`, so `(designGramMatrix D).det = 0`.
2. **Section 6.1 Lemma 1 and Position-Indexing Counterexample**:
   The vertex-relabeling action `permActTour π a = π ∘ a`, the induced edge permutation
   `edgePerm π : Equiv.Perm (EdgePair m)` and permutation matrix `edgePermMatrix π`, the tour-
   independent linear transformation identity `codeVec a ᵥ* edgePermMatrix π = codeVec (π ∘ a)`,
   and the counterexample `not_exists_tour_independent_matrix_posPerm_fin4` demonstrating that
   right composition `a ∘ π` does not admit a tour-independent matrix representation on
   `EdgePair 4`.
3. **Corollary 1 and Theorem 2**:
   The full-design moment matrix `fullDesignMomentMatrix m`, its realization as the moment matrix
   of `fullDesign m`, its permutation equivariance and group-averaging identity, universal
   optimality of the full design under any concave edge-permutation-invariant criterion
   (`cor_fulloptimal`), and the closed-form formula
   $M_f = \frac{2}{m-1} I + \frac{2}{(m-1)(m-2)} Q$ (`thm_fullmomentmat`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_17392

/-! ### 1. Section 4.2 Overparameterization and Rank Deficiency of Unregularized Designs -/

/-- Frequentist ridge estimator
$\hat{\boldsymbol{\beta}}_{\mathrm{ridge}} = (X^{\mathsf{T}} X + \lambda I)^{-1} X^{\mathsf{T}}
\mathbf{Y}$ from Section 4.2, Eq. (6) (`\label{eqn:ridgemodel}`, L354), obtained as the special
case of `bayesEstimator` with prior precision `R = lam • 1` and prior mean `μ = 0`. -/
noncomputable def ridgeEstimator {n m : ℕ}
    (X : Matrix (Fin n) (EdgePair m) ℝ) (lam : ℝ) (Y : Fin n → ℝ) : EdgePair m → ℝ :=
  bayesEstimator X (lam • 1) 0 Y

theorem ridgeEstimator_def {n m : ℕ}
    (X : Matrix (Fin n) (EdgePair m) ℝ) (lam : ℝ) (Y : Fin n → ℝ) :
    ridgeEstimator X lam Y = bayesEstimator X (lam • 1) 0 Y := by
  rfl

@[simp]
theorem ridgeEstimator_apply {n m : ℕ}
    (X : Matrix (Fin n) (EdgePair m) ℝ) (lam : ℝ) (Y : Fin n → ℝ) (e : EdgePair m) :
    ridgeEstimator X lam Y e = ((Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ Y)) e := by
  rw [ridgeEstimator_def, bayesEstimator_apply]
  simp

/-- Vertex-incidence indicator vector on `EdgePair m`, equal to `1` on edges incident to `v` and
`0` otherwise (Section 4.2, L349). -/
def incIndicatorVec {m : ℕ} (v : Fin m) : EdgePair m → ℝ :=
  fun e ↦ if e.Inc v then 1 else 0

theorem incIndicatorVec_def {m : ℕ} (v : Fin m) :
    incIndicatorVec v = fun e ↦ if e.Inc v then 1 else 0 := by
  rfl

@[simp]
theorem incIndicatorVec_apply {m : ℕ} (v : Fin m) (e : EdgePair m) :
    incIndicatorVec v e = if e.Inc v then 1 else 0 := by
  rfl

/-- Difference of vertex-incidence indicator vectors `incIndicatorVec v₁ - incIndicatorVec v₂`
for two vertices `v₁, v₂ : Fin m` (Section 4.2, L349–351). -/
def incDiffVec {m : ℕ} (v₁ v₂ : Fin m) : EdgePair m → ℝ :=
  incIndicatorVec v₁ - incIndicatorVec v₂

theorem incDiffVec_def {m : ℕ} (v₁ v₂ : Fin m) :
    incDiffVec v₁ v₂ = incIndicatorVec v₁ - incIndicatorVec v₂ := by
  rfl

@[simp]
theorem incDiffVec_apply {m : ℕ} (v₁ v₂ : Fin m) (e : EdgePair m) :
    incDiffVec v₁ v₂ e = incIndicatorVec v₁ e - incIndicatorVec v₂ e := by
  rfl

/-- When `m ≥ 3` and `v₁ ≠ v₂`, the incidence difference vector `incDiffVec v₁ v₂` is nonzero. -/
theorem incDiffVec_ne_zero {m : ℕ} (hm : 3 ≤ m) {v₁ v₂ : Fin m} (hne : v₁ ≠ v₂) :
    incDiffVec v₁ v₂ ≠ 0 := by
  have hv₂_mem : v₂ ∈ (Finset.univ : Finset (Fin m)).erase v₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v₂⟩
  have hcard : 0 < (((Finset.univ : Finset (Fin m)).erase v₁).erase v₂).card := by
    rw [Finset.card_erase_of_mem hv₂_mem, Finset.card_erase_of_mem (Finset.mem_univ v₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_erase, Finset.mem_erase] at hv₃
  have hv₃₂ : v₃ ≠ v₂ := hv₃.1
  have hv₁₃ : v₁ ≠ v₃ := hv₃.2.1.symm
  intro hzero
  have heval :
      incIndicatorVec v₁ (mkEdgePair hv₁₃) - incIndicatorVec v₂ (mkEdgePair hv₁₃) = 0 :=
    congrFun hzero (mkEdgePair hv₁₃)
  have hinc₁ : (mkEdgePair hv₁₃).Inc v₁ :=
    (EdgePair.inc_mkEdgePair_iff hv₁₃ v₁).mpr (Or.inl rfl)
  have hinc₂ : ¬ (mkEdgePair hv₁₃).Inc v₂ := by
    rw [EdgePair.inc_mkEdgePair_iff hv₁₃]
    rintro (h | h)
    · exact hne h.symm
    · exact hv₃₂ h.symm
  rw [incIndicatorVec_apply, incIndicatorVec_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd hinc₁ h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hinc₂)] at heval
  norm_num at heval

/-- In any design `D : Fin n → Equiv.Perm (Fin m)` of Hamiltonian circuits on `m ≥ 3` vertices,
multiplying `designMatrix` by `incIndicatorVec v` yields the constant vector `2`
(Section 4.2, L349–350). -/
theorem designMatrix_mulVec_incIndicatorVec {n m : ℕ} (hm : 3 ≤ m)
    (D : Fin n → Equiv.Perm (Fin m)) (v : Fin m) (i : Fin n) :
    (designMatrix (fun j ↦ (D j : Fin m → Fin m)) *ᵥ incIndicatorVec v) i = 2 := by
  rw [designMatrix_mulVec_apply, trueRouteCost_apply]
  simp_rw [incIndicatorVec_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  exact sum_inc_edgeIndicator_eq_two hm (D i) v

/-- For any design `D : Fin n → Equiv.Perm (Fin m)` of Hamiltonian circuits on `m ≥ 3` vertices,
every vertex-incidence difference vector `incDiffVec v₁ v₂` lies in the nullspace of `designMatrix`
(Section 4.2, L350–351). -/
theorem designMatrix_mulVec_incDiffVec_eq_zero {n m : ℕ} (hm : 3 ≤ m)
    (D : Fin n → Equiv.Perm (Fin m)) (v₁ v₂ : Fin m) :
    designMatrix (fun j ↦ (D j : Fin m → Fin m)) *ᵥ incDiffVec v₁ v₂ = 0 := by
  rw [incDiffVec_def, Matrix.mulVec_sub]
  ext i
  simp [designMatrix_mulVec_incIndicatorVec hm D]

/-- For any design `D : Fin n → Equiv.Perm (Fin m)` of Hamiltonian circuits on `m ≥ 3` vertices,
every vertex-incidence difference vector `incDiffVec v₁ v₂` lies in the nullspace of
`designGramMatrix`. -/
theorem designGramMatrix_mulVec_incDiffVec_eq_zero {n m : ℕ} (hm : 3 ≤ m)
    (D : Fin n → Equiv.Perm (Fin m)) (v₁ v₂ : Fin m) :
    designGramMatrix (fun j ↦ (D j : Fin m → Fin m)) *ᵥ incDiffVec v₁ v₂ = 0 := by
  rw [designGramMatrix_eq_transpose_mul, ← Matrix.mulVec_mulVec,
    designMatrix_mulVec_incDiffVec_eq_zero hm D, Matrix.mulVec_zero]

/-- Without regularization or a Bayesian prior precision matrix $R$, the Gram matrix
$X_D^{\mathsf{T}} X_D$ is singular for every design `D` of Hamiltonian circuits on `m ≥ 3` vertices
(Section 4.2, L347–351). -/
theorem det_designGramMatrix_eq_zero {n m : ℕ} (hm : 3 ≤ m)
    (D : Fin n → Equiv.Perm (Fin m)) :
    (designGramMatrix (fun j ↦ (D j : Fin m → Fin m))).det = 0 := by
  let v₁ : Fin m := ⟨0, by omega⟩
  let v₂ : Fin m := ⟨1, by omega⟩
  have hne : v₁ ≠ v₂ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨incDiffVec v₁ v₂, incDiffVec_ne_zero hm hne,
      designGramMatrix_mulVec_incDiffVec_eq_zero hm D v₁ v₂⟩

/-! ### 2. Section 6.1 Lemma 1 and Position-Indexing Counterexample -/

/-- Left vertex-relabeling action `π ∘ a` of a vertex permutation `π : Equiv.Perm (Fin m)` on a tour
`a : Fin m → Fin m` (Section 6.1, Lemma 1, L404–411). -/
def permActTour {m : ℕ} (π : Equiv.Perm (Fin m)) (a : Fin m → Fin m) : Fin m → Fin m :=
  π ∘ a

theorem permActTour_def {m : ℕ} (π : Equiv.Perm (Fin m)) (a : Fin m → Fin m) :
    permActTour π a = π ∘ a := by
  rfl

@[simp]
theorem permActTour_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (a : Fin m → Fin m) (r : Fin m) :
    permActTour π a r = π (a r) := by
  rfl

@[simp]
theorem permActTour_one {m : ℕ} (a : Fin m → Fin m) :
    permActTour (1 : Equiv.Perm (Fin m)) a = a := by
  rfl

theorem permActTour_mul {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) (a : Fin m → Fin m) :
    permActTour (π₁ * π₂) a = permActTour π₁ (permActTour π₂ a) := by
  rfl

theorem permActTour_coe_perm {m : ℕ} (π a : Equiv.Perm (Fin m)) :
    permActTour π (a : Fin m → Fin m) = ((π * a : Equiv.Perm (Fin m)) : Fin m → Fin m) := by
  rfl

private lemma mkEdgePair_congr {m : ℕ} {i₁ j₁ i₂ j₂ : Fin m}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (hi : i₁ = i₂) (hj : j₁ = j₂) :
    mkEdgePair h₁ = mkEdgePair h₂ := by
  subst hi; subst hj; rfl

private def edgePermFun {m : ℕ} (π : Equiv.Perm (Fin m)) (e : EdgePair m) : EdgePair m :=
  mkEdgePair (π.injective.ne (ne_of_lt e.2))

private lemma edgePermFun_mkEdgePair {m : ℕ} (π : Equiv.Perm (Fin m)) {i j : Fin m} (h : i ≠ j) :
    edgePermFun π (mkEdgePair h) = mkEdgePair (π.injective.ne h) := by
  rcases lt_or_gt_of_ne h with hij | hji
  · simp [edgePermFun, mkEdgePair_of_lt hij]
  · simp only [edgePermFun, mkEdgePair_of_gt hji]
    exact (mkEdgePair_comm (π.injective.ne (ne_of_lt hji))).trans (mkEdgePair_congr _ _ rfl rfl)

/-- Induced permutation of undirected edges `EdgePair m` under a vertex permutation
`π : Equiv.Perm (Fin m)` (Section 6.1, Lemma 1, L407). -/
def edgePerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (EdgePair m) where
  toFun := edgePermFun π
  invFun := edgePermFun π.symm
  left_inv e := by
    change edgePermFun π.symm (mkEdgePair (π.injective.ne (ne_of_lt e.2))) = e
    rw [edgePermFun_mkEdgePair,
      mkEdgePair_congr _ (ne_of_lt e.2) (π.symm_apply_apply _) (π.symm_apply_apply _),
      mkEdgePair_eta]
  right_inv e := by
    change edgePermFun π (mkEdgePair (π.symm.injective.ne (ne_of_lt e.2))) = e
    rw [edgePermFun_mkEdgePair,
      mkEdgePair_congr _ (ne_of_lt e.2) (π.apply_symm_apply _) (π.apply_symm_apply _),
      mkEdgePair_eta]

@[simp]
theorem edgePerm_mkEdgePair {m : ℕ} (π : Equiv.Perm (Fin m)) {i j : Fin m} (h : i ≠ j) :
    edgePerm π (mkEdgePair h) = mkEdgePair (π.injective.ne h) :=
  edgePermFun_mkEdgePair π h

@[simp]
theorem edgePerm_refl {m : ℕ} :
    edgePerm (1 : Equiv.Perm (Fin m)) = 1 := by
  ext e : 1
  exact mkEdgePair_eta e

@[simp]
theorem edgePerm_symm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (edgePerm π).symm = edgePerm π.symm := by
  rfl

theorem edgePerm_trans {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) :
    edgePerm (π₁ * π₂) = edgePerm π₁ * edgePerm π₂ := by
  ext e : 1
  change edgePermFun (π₁ * π₂) e = edgePermFun π₁ (mkEdgePair (π₂.injective.ne (ne_of_lt e.2)))
  rw [edgePermFun_mkEdgePair]
  exact mkEdgePair_congr _ _ rfl rfl

theorem edgePerm_inc_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (e : EdgePair m) (v : Fin m) :
    (edgePerm π e).Inc (π v) ↔ e.Inc v := by
  change (mkEdgePair (π.injective.ne (ne_of_lt e.2))).Inc (π v) ↔ e.Inc v
  rw [EdgePair.inc_mkEdgePair_iff, EdgePair.inc_iff, π.injective.eq_iff, π.injective.eq_iff]

theorem EdgePair.disjoint_iff_forall_not_inc {m : ℕ} (e₁ e₂ : EdgePair m) :
    e₁.Disjoint e₂ ↔ ∀ v : Fin m, ¬ (e₁.Inc v ∧ e₂.Inc v) := by
  rw [EdgePair.disjoint_iff]
  simp only [EdgePair.inc_iff]
  refine ⟨fun ⟨h11, h12, h21, h22⟩ v ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact h11 h2
    · exact h12 h2
    · exact h21 h2
    · exact h22 h2
  · exact fun heq ↦ h e₁.1.1 ⟨Or.inl rfl, Or.inl heq⟩
  · exact fun heq ↦ h e₁.1.1 ⟨Or.inl rfl, Or.inr heq⟩
  · exact fun heq ↦ h e₁.1.2 ⟨Or.inr rfl, Or.inl heq⟩
  · exact fun heq ↦ h e₁.1.2 ⟨Or.inr rfl, Or.inr heq⟩

@[simp]
theorem edgePerm_disjoint_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (e₁ e₂ : EdgePair m) :
    (edgePerm π e₁).Disjoint (edgePerm π e₂) ↔ e₁.Disjoint e₂ := by
  rw [EdgePair.disjoint_iff_forall_not_inc, EdgePair.disjoint_iff_forall_not_inc]
  refine ⟨fun h v hv ↦ h (π v) ?_, fun h v hv ↦ ?_⟩
  · rwa [edgePerm_inc_iff, edgePerm_inc_iff]
  · obtain ⟨u, rfl⟩ := π.surjective v
    rw [edgePerm_inc_iff, edgePerm_inc_iff] at hv
    exact h u hv

/-- The $\binom{m}{2} \times \binom{m}{2}$ permutation matrix $R_\pi$ on `EdgePair m` associated
with a vertex permutation `π : Equiv.Perm (Fin m)` (Section 6.1, Lemma 1, L407). -/
def edgePermMatrix {m : ℕ} (π : Equiv.Perm (Fin m)) : Matrix (EdgePair m) (EdgePair m) ℝ :=
  Matrix.of fun e₁ e₂ ↦ if edgePerm π e₁ = e₂ then 1 else 0

theorem edgePermMatrix_def {m : ℕ} (π : Equiv.Perm (Fin m)) :
    edgePermMatrix π = Matrix.of fun e₁ e₂ ↦ if edgePerm π e₁ = e₂ then 1 else 0 := by
  rfl

@[simp]
theorem edgePermMatrix_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (e₁ e₂ : EdgePair m) :
    edgePermMatrix π e₁ e₂ = if edgePerm π e₁ = e₂ then 1 else 0 := by
  rfl

theorem edgePermMatrix_transpose {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (edgePermMatrix π)ᵀ = edgePermMatrix π.symm := by
  ext e₁ e₂
  rw [Matrix.transpose_apply, edgePermMatrix_apply, edgePermMatrix_apply]
  simp_rw [← edgePerm_symm, Equiv.symm_apply_eq, eq_comm]

@[simp]
theorem vecMul_edgePermMatrix_apply {m : ℕ} (π : Equiv.Perm (Fin m))
    (v : EdgePair m → ℝ) (e : EdgePair m) :
    (v ᵥ* edgePermMatrix π) e = v (edgePerm π.symm e) := by
  rw [Matrix.vecMul, dotProduct]
  have hiff : ∀ d : EdgePair m, edgePerm π d = e ↔ d = edgePerm π.symm e := by
    intro d
    rw [← edgePerm_symm, Equiv.eq_symm_apply]
  simp_rw [edgePermMatrix_apply, hiff, mul_ite, mul_one, mul_zero]
  simp

theorem conj_edgePermMatrix_apply {m : ℕ} (π : Equiv.Perm (Fin m))
    (A : Matrix (EdgePair m) (EdgePair m) ℝ) (e₁ e₂ : EdgePair m) :
    ((edgePermMatrix π)ᵀ * A * edgePermMatrix π) e₁ e₂ =
      A (edgePerm π.symm e₁) (edgePerm π.symm e₂) := by
  have hiff : ∀ d d' : EdgePair m, edgePerm π d = d' ↔ d = edgePerm π.symm d' := by
    intro d d'
    rw [← edgePerm_symm, Equiv.eq_symm_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgePermMatrix_apply, hiff]
  simp

@[simp]
theorem tourHasEdge_permActTour {m : ℕ} (π : Equiv.Perm (Fin m))
    (a : Fin m → Fin m) (e : EdgePair m) :
    tourHasEdge (permActTour π a) (edgePerm π e) ↔ tourHasEdge a e := by
  have he : edgePerm π e = mkEdgePair (π.injective.ne (ne_of_lt e.2)) := rfl
  rw [he, tourHasEdge_mkEdgePair_iff, tourHasEdge_iff]
  simp only [permActTour_apply, π.injective.eq_iff]

theorem edgeIndicator_permActTour {m : ℕ} (π : Equiv.Perm (Fin m))
    (a : Fin m → Fin m) (e : EdgePair m) :
    edgeIndicator (permActTour π a) (edgePerm π e) = edgeIndicator a e := by
  simp

theorem edgeIndicator_permActTour_apply {m : ℕ} (π : Equiv.Perm (Fin m))
    (a : Fin m → Fin m) (e : EdgePair m) :
    edgeIndicator (permActTour π a) e = edgeIndicator a (edgePerm π.symm e) := by
  have h := edgeIndicator_permActTour π a (edgePerm π.symm e)
  rwa [← edgePerm_symm, Equiv.apply_symm_apply] at h

/-- **Lemma 1** (`\label{lemma:permmatrix}`, Section 6.1, L404–411):
For every vertex permutation `π : Equiv.Perm (Fin m)` and tour `a : Fin m → Fin m`, the edge-
indicator code vector of the vertex-relabeled tour `permActTour π a` is obtained from `codeVec a` by
the tour-independent permutation matrix `edgePermMatrix π`:
$\mathbf{x}(\pi(\mathbf{a}))^{\mathsf{T}} = \mathbf{x}(\mathbf{a})^{\mathsf{T}} R_\pi$. -/
theorem lemma_permmatrix {m : ℕ} (π : Equiv.Perm (Fin m)) (a : Fin m → Fin m) :
    codeVec a ᵥ* edgePermMatrix π = codeVec (permActTour π a) := by
  ext e
  rw [vecMul_edgePermMatrix_apply, codeVec_apply, codeVec_apply, edgeIndicator_permActTour_apply]

/-- Elementary information matrix equivariance under vertex relabeling:
$\mathbf{x}(\pi(\mathbf{a})) \mathbf{x}(\pi(\mathbf{a}))^{\mathsf{T}} =
R_\pi^{\mathsf{T}} \mathbf{x}(\mathbf{a}) \mathbf{x}(\mathbf{a})^{\mathsf{T}} R_\pi$
(Section 6.1, L424). -/
theorem elemInfoMatrix_permActTour {m : ℕ} (π : Equiv.Perm (Fin m)) (a : Fin m → Fin m) :
    ProbabilityTheory.elemInfoMatrix (codeVec (permActTour π a)) =
      (edgePermMatrix π)ᵀ * ProbabilityTheory.elemInfoMatrix (codeVec a) * edgePermMatrix π := by
  ext e₁ e₂
  rw [conj_edgePermMatrix_apply, ProbabilityTheory.elemInfoMatrix_apply,
    ProbabilityTheory.elemInfoMatrix_apply, codeVec_apply, codeVec_apply,
    edgeIndicator_permActTour_apply, edgeIndicator_permActTour_apply, codeVec_apply, codeVec_apply]

/-- **Position-indexing counterexample** (Section 6.1, Lemma 1, L407):
Under right composition `a ∘ π` (permuting tour positions rather than vertex labels), there does not
exist any tour-independent matrix `R : Matrix (EdgePair 4) (EdgePair 4) ℝ` satisfying
`codeVec a ᵥ* R = codeVec (a ∘ Equiv.swap 1 2)` for all depot-rooted tours `a : Equiv.Perm (Fin 4)`
with `a 0 = 0`. -/
theorem not_exists_tour_independent_matrix_posPerm_fin4 :
    ¬ ∃ R : Matrix (EdgePair 4) (EdgePair 4) ℝ,
      ∀ a : Equiv.Perm (Fin 4), a 0 = 0 →
        codeVec (a : Fin 4 → Fin 4) ᵥ* R = codeVec ((a : Fin 4 → Fin 4) ∘ Equiv.swap 1 2) := by
  rintro ⟨R, hR⟩
  let a₁ : Equiv.Perm (Fin 4) := 1
  let a₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  have ha₁ : a₁ 0 = 0 := rfl
  have ha₂ : a₂ 0 = 0 := by decide
  have hrev : (a₂ : Fin 4 → Fin 4) = tourReverse (a₁ : Fin 4 → Fin 4) := by
    ext x
    rw [tourReverse_apply]
    fin_cases x <;> decide
  have hcode : codeVec (a₁ : Fin 4 → Fin 4) = codeVec (a₂ : Fin 4 → Fin 4) := by
    rw [hrev, codeVec_tourReverse]
  have heq :
      codeVec ((a₁ : Fin 4 → Fin 4) ∘ Equiv.swap 1 2) =
        codeVec ((a₂ : Fin 4 → Fin 4) ∘ Equiv.swap 1 2) := by
    rw [← hR a₁ ha₁, ← hR a₂ ha₂, hcode]
  let e₀₁ : EdgePair 4 := ⟨(0, 1), by decide⟩
  have heval := congrFun heq e₀₁
  have hnot : ¬ tourHasEdge ((a₁ : Fin 4 → Fin 4) ∘ Equiv.swap 1 2) e₀₁ := by
    rw [tourHasEdge_iff]
    simp_rw [cyclicNext_def]
    decide
  have hhas : tourHasEdge ((a₂ : Fin 4 → Fin 4) ∘ Equiv.swap 1 2) e₀₁ := by
    rw [tourHasEdge_iff]
    simp_rw [cyclicNext_def]
    decide
  rw [codeVec_apply, codeVec_apply, edgeIndicator_apply, edgeIndicator_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    ite_eq_left_iff.mpr (fun h ↦ absurd hhas h)] at heval
  norm_num at heval

/-! ### 3. Full-Design Moment Matrix, Corollary 1, and
Theorem 2 -/

/-- The full-design moment matrix
$M_f = \frac{1}{m!} \sum_{\mathbf{a} \in S_m}
\mathbf{x}(\mathbf{a}) \mathbf{x}(\mathbf{a})^{\mathsf{T}}$
over all Hamiltonian permutations `a : Equiv.Perm (Fin m)`
(Section 3.1, Corollary 1 & Theorem 2). -/
noncomputable def fullDesignMomentMatrix (m : ℕ) : Matrix (EdgePair m) (EdgePair m) ℝ :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ •
    ∑ a : Equiv.Perm (Fin m), ProbabilityTheory.elemInfoMatrix (codeVec (a : Fin m → Fin m))

theorem fullDesignMomentMatrix_def (m : ℕ) :
    fullDesignMomentMatrix m =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ •
        ∑ a : Equiv.Perm (Fin m),
          ProbabilityTheory.elemInfoMatrix (codeVec (a : Fin m → Fin m)) := by
  rfl

@[simp]
theorem fullDesignMomentMatrix_apply (m : ℕ) (e₁ e₂ : EdgePair m) :
    fullDesignMomentMatrix m e₁ e₂ =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ a : Equiv.Perm (Fin m),
          edgeIndicator (a : Fin m → Fin m) e₁ * edgeIndicator (a : Fin m → Fin m) e₂ := by
  simp [fullDesignMomentMatrix, Matrix.sum_apply, ProbabilityTheory.elemInfoMatrix_apply]

/-- Canonical enumeration of all Hamiltonian permutations `Equiv.Perm (Fin m)` indexed by
`Fin (Fintype.card (Equiv.Perm (Fin m)))`. -/
noncomputable def fullDesign (m : ℕ) :
    Fin (Fintype.card (Equiv.Perm (Fin m))) → (Fin m → Fin m) :=
  fun i ↦ ((Fintype.equivFin (Equiv.Perm (Fin m))).symm i : Fin m → Fin m)

theorem designMomentMatrix_fullDesign (m : ℕ) :
    designMomentMatrix (fullDesign m) = fullDesignMomentMatrix m := by
  rw [designMomentMatrix_def, designGramMatrix_eq_sum_elemInfoMatrix, fullDesignMomentMatrix_def]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin (Equiv.Perm (Fin m))).symm
    (fun a : Equiv.Perm (Fin m) ↦ ProbabilityTheory.elemInfoMatrix (codeVec (a : Fin m → Fin m)))

theorem fullDesignMomentMatrix_isSymm (m : ℕ) : (fullDesignMomentMatrix m).IsSymm := by
  rw [← designMomentMatrix_fullDesign]
  exact designMomentMatrix_isSymm (fullDesign m)

@[simp]
theorem fullDesignMomentMatrix_transpose (m : ℕ) :
    (fullDesignMomentMatrix m)ᵀ = fullDesignMomentMatrix m :=
  fullDesignMomentMatrix_isSymm m

theorem fullDesignMomentMatrix_posSemidef (m : ℕ) : (fullDesignMomentMatrix m).PosSemidef := by
  rw [← designMomentMatrix_fullDesign]
  exact designMomentMatrix_posSemidef (fullDesign m)

/-- Group-averaging identity (Section 6.1, L423–425): averaging the edge-permuted elementary
information matrices of any single Hamiltonian circuit `a : Equiv.Perm (Fin m)` over all vertex
permutations `π : Equiv.Perm (Fin m)` yields `fullDesignMomentMatrix m`. -/
theorem avg_conj_edgePermMatrix_elemInfoMatrix {m : ℕ} (a : Equiv.Perm (Fin m)) :
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ •
      ∑ π : Equiv.Perm (Fin m),
        (edgePermMatrix π)ᵀ *
          ProbabilityTheory.elemInfoMatrix (codeVec (a : Fin m → Fin m)) *
          edgePermMatrix π =
      fullDesignMomentMatrix m := by
  rw [fullDesignMomentMatrix_def]
  congr 1
  simp_rw [← elemInfoMatrix_permActTour, permActTour_coe_perm]
  exact Equiv.sum_comp (Equiv.mulRight a)
    (fun b : Equiv.Perm (Fin m) ↦ ProbabilityTheory.elemInfoMatrix (codeVec (b : Fin m → Fin m)))

/-- Permutation equivariance of `fullDesignMomentMatrix m` under conjugation by `edgePermMatrix π`
(Section 6.1, L424). -/
theorem fullDesignMomentMatrix_conj_edgePermMatrix {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (edgePermMatrix π)ᵀ * fullDesignMomentMatrix m * edgePermMatrix π =
      fullDesignMomentMatrix m := by
  rw [fullDesignMomentMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  simp_rw [← elemInfoMatrix_permActTour, permActTour_coe_perm]
  exact Equiv.sum_comp (Equiv.mulLeft π)
    (fun b : Equiv.Perm (Fin m) ↦ ProbabilityTheory.elemInfoMatrix (codeVec (b : Fin m → Fin m)))

/-- Entrywise invariance of `fullDesignMomentMatrix m` under `edgePerm π`. -/
theorem fullDesignMomentMatrix_edgePerm {m : ℕ} (π : Equiv.Perm (Fin m)) (e₁ e₂ : EdgePair m) :
    fullDesignMomentMatrix m (edgePerm π e₁) (edgePerm π e₂) =
      fullDesignMomentMatrix m e₁ e₂ := by
  have h := congrFun (congrFun (fullDesignMomentMatrix_conj_edgePermMatrix π.symm) e₁) e₂
  rwa [conj_edgePermMatrix_apply, Equiv.symm_symm] at h

/-- Group-averaging identity for any $n$-run Hamiltonian circuit design
`D : Fin n → Equiv.Perm (Fin m)` (`0 < n`, Section 6.1, L426–427): averaging the conjugated moment
matrices `(edgePermMatrix π)ᵀ * M(D) * edgePermMatrix π` over all `π : Equiv.Perm (Fin m)` yields
`fullDesignMomentMatrix m`. -/
theorem avg_conj_edgePermMatrix_designMomentMatrix {n m : ℕ} (hn : 0 < n)
    (D : Fin n → Equiv.Perm (Fin m)) :
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ •
      ∑ π : Equiv.Perm (Fin m),
        (edgePermMatrix π)ᵀ *
          designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) *
          edgePermMatrix π =
      fullDesignMomentMatrix m := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  rw [designMomentMatrix_def, designGramMatrix_eq_sum_elemInfoMatrix]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum]
  rw [smul_comm, Finset.sum_comm, Finset.smul_sum]
  simp_rw [avg_conj_edgePermMatrix_elemInfoMatrix]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

/-- Edge-permutation invariance of a moment-matrix design criterion
$\phi((R_\pi)^{\mathsf{T}} M R_\pi) = \phi(M)$ for all vertex permutations `π : Equiv.Perm (Fin m)`
(Section 3.1, Corollary 1 & Section 6.1, L429). -/
def IsEdgePermInvariant {m : ℕ} (ϕ : Matrix (EdgePair m) (EdgePair m) ℝ → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (M : Matrix (EdgePair m) (EdgePair m) ℝ),
    ϕ ((edgePermMatrix π)ᵀ * M * edgePermMatrix π) = ϕ M

theorem isEdgePermInvariant_def {m : ℕ} (ϕ : Matrix (EdgePair m) (EdgePair m) ℝ → ℝ) :
    IsEdgePermInvariant ϕ =
      (∀ (π : Equiv.Perm (Fin m)) (M : Matrix (EdgePair m) (EdgePair m) ℝ),
        ϕ ((edgePermMatrix π)ᵀ * M * edgePermMatrix π) = ϕ M) := by
  rfl

@[simp]
theorem isEdgePermInvariant_iff {m : ℕ} (ϕ : Matrix (EdgePair m) (EdgePair m) ℝ → ℝ) :
    IsEdgePermInvariant ϕ ↔
      ∀ (π : Equiv.Perm (Fin m)) (M : Matrix (EdgePair m) (EdgePair m) ℝ),
        ϕ ((edgePermMatrix π)ᵀ * M * edgePermMatrix π) = ϕ M := by
  rfl

/-- **Corollary 1** (`\label{cor:fulloptimal}`, Section 3.1, L132–135 & Section 6.1, L414–436):
For any convex set `S` of moment matrices closed under edge-permutation conjugation and any concave,
edge-permutation-invariant criterion `ϕ` on `S`, the full-design moment matrix
`fullDesignMomentMatrix m` maximizes `ϕ` over all $n$-run Hamiltonian circuit designs `D` whose
moment matrix lies in `S`. -/
theorem cor_fulloptimal {n m : ℕ} (hn : 0 < n)
    (S : Set (Matrix (EdgePair m) (EdgePair m) ℝ))
    (ϕ : Matrix (EdgePair m) (EdgePair m) ℝ → ℝ)
    (hconv : ConcaveOn ℝ S ϕ)
    (hinv : IsEdgePermInvariant ϕ)
    (hS : ∀ (π : Equiv.Perm (Fin m)) {M : Matrix (EdgePair m) (EdgePair m) ℝ},
      M ∈ S → (edgePermMatrix π)ᵀ * M * edgePermMatrix π ∈ S)
    (D : Fin n → Equiv.Perm (Fin m))
    (hD : designMomentMatrix (fun i ↦ (D i : Fin m → Fin m)) ∈ S) :
    ϕ (designMomentMatrix (fun i ↦ (D i : Fin m → Fin m))) ≤ ϕ (fullDesignMomentMatrix m) := by
  let M := designMomentMatrix (fun i ↦ (D i : Fin m → Fin m))
  let w : Equiv.Perm (Fin m) → ℝ := fun _ ↦ (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹
  let p : Equiv.Perm (Fin m) → Matrix (EdgePair m) (EdgePair m) ℝ :=
    fun π ↦ (edgePermMatrix π)ᵀ * M * edgePermMatrix π
  have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw₀ : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), 0 ≤ w π :=
    fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw₁ : (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), w π) = 1 := by
    simp [w, hcard]
  have hp : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), p π ∈ S :=
    fun π _ ↦ hS π hD
  have hjensen := hconv.le_map_sum hw₀ hw₁ hp
  have hlhs : (∑ π : Equiv.Perm (Fin m), w π • ϕ (p π)) = ϕ M := by
    simp_rw [p, hinv _ M, smul_eq_mul, ← Finset.sum_mul, hw₁, one_mul]
  have hrhs : (∑ π : Equiv.Perm (Fin m), w π • p π) = fullDesignMomentMatrix m := by
    rw [← Finset.smul_sum]
    exact avg_conj_edgePermMatrix_designMomentMatrix hn D
  rwa [hlhs, hrhs] at hjensen

/-! ### 4. Proof of Theorem 2 -/

private lemma edgePerm_swap_mkEdgePair {m : ℕ} {u v₁ v₂ : Fin m}
    (hu₁ : u ≠ v₁) (hu₂ : u ≠ v₂) :
    edgePerm (Equiv.swap v₁ v₂) (mkEdgePair hu₁) = mkEdgePair hu₂ := by
  rw [edgePerm_mkEdgePair]
  exact mkEdgePair_congr _ hu₂ (Equiv.swap_apply_of_ne_of_ne hu₁ hu₂)
    (Equiv.swap_apply_left v₁ v₂)

private lemma edgePerm_eq_self_of_fix {m : ℕ} (π : Equiv.Perm (Fin m))
    (e : EdgePair m) (h₁ : π e.1.1 = e.1.1) (h₂ : π e.1.2 = e.1.2) :
    edgePerm π e = e := by
  conv_lhs => rw [← mkEdgePair_eta e]
  rw [edgePerm_mkEdgePair, mkEdgePair_congr _ (ne_of_lt e.2) h₁ h₂, mkEdgePair_eta]

private lemma fullDesignMomentMatrix_diag_mkEdgePair_eq {m : ℕ} {u v₁ v₂ : Fin m}
    (hu₁ : u ≠ v₁) (hu₂ : u ≠ v₂) :
    fullDesignMomentMatrix m (mkEdgePair hu₁) (mkEdgePair hu₁) =
      fullDesignMomentMatrix m (mkEdgePair hu₂) (mkEdgePair hu₂) := by
  rw [← fullDesignMomentMatrix_edgePerm (Equiv.swap v₁ v₂) (mkEdgePair hu₁) (mkEdgePair hu₁),
    edgePerm_swap_mkEdgePair hu₁ hu₂]

private lemma fullDesignMomentMatrix_diag_eq {m : ℕ} (e₁ e₂ : EdgePair m) :
    fullDesignMomentMatrix m e₁ e₁ = fullDesignMomentMatrix m e₂ e₂ := by
  rcases e₁ with ⟨⟨u₁, v₁⟩, h₁⟩
  rcases e₂ with ⟨⟨u₂, v₂⟩, h₂⟩
  rw [← mkEdgePair_of_lt h₁, ← mkEdgePair_of_lt h₂]
  by_cases h12 : u₁ = u₂
  · subst h12
    exact fullDesignMomentMatrix_diag_mkEdgePair_eq (ne_of_lt h₁) (ne_of_lt h₂)
  · calc
      fullDesignMomentMatrix m (mkEdgePair (ne_of_lt h₁)) (mkEdgePair (ne_of_lt h₁)) =
          fullDesignMomentMatrix m (mkEdgePair h12) (mkEdgePair h12) :=
        fullDesignMomentMatrix_diag_mkEdgePair_eq (ne_of_lt h₁) h12
      _ = fullDesignMomentMatrix m (mkEdgePair (Ne.symm h12)) (mkEdgePair (Ne.symm h12)) := by
        rw [← mkEdgePair_comm h12]
      _ = fullDesignMomentMatrix m (mkEdgePair (ne_of_lt h₂)) (mkEdgePair (ne_of_lt h₂)) :=
        fullDesignMomentMatrix_diag_mkEdgePair_eq (Ne.symm h12) (ne_of_lt h₂)

private lemma two_mul_choose_two_cast (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ, mul_add]
    linarith

/-- Diagonal entry of `fullDesignMomentMatrix m`: every edge `e : EdgePair m` appears in a uniformly
random Hamiltonian circuit with probability $2 / (m - 1)$ (Theorem 2, L146 & Section 6.1, L441). -/
theorem fullDesignMomentMatrix_self {m : ℕ} (hm : 3 ≤ m) (e : EdgePair m) :
    fullDesignMomentMatrix m e e = 2 / ((m : ℝ) - 1) := by
  have hsum : (∑ d : EdgePair m, fullDesignMomentMatrix m d d) = m := by
    simp_rw [fullDesignMomentMatrix_apply, edgeIndicator_mul_self, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [sum_edgeIndicator_eq_card hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact inv_mul_cancel_left₀ hcard (m : ℝ)
  have hconst :
      (∑ d : EdgePair m, fullDesignMomentMatrix m d d) =
        (m.choose 2 : ℝ) * fullDesignMomentMatrix m e e := by
    simp_rw [fullDesignMomentMatrix_diag_eq _ e, Finset.sum_const, Finset.card_univ,
      card_edgePair, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmul : (m : ℝ) * ((m : ℝ) - 1) * fullDesignMomentMatrix m e e = 2 * (m : ℝ) := by
    calc
      (m : ℝ) * ((m : ℝ) - 1) * fullDesignMomentMatrix m e e =
          2 * ((m.choose 2 : ℝ) * fullDesignMomentMatrix m e e) := by
        rw [← two_mul_choose_two_cast, mul_assoc]
      _ = 2 * (m : ℝ) := by rw [← hconst, hsum]
  rw [eq_div_iff hm1_ne]
  apply mul_left_cancel₀ hm_ne
  linarith

private lemma sum_inc_fullDesignMomentMatrix {m : ℕ} (hm : 3 ≤ m)
    (e₁ : EdgePair m) (v : Fin m) :
    (∑ e : EdgePair m with e.Inc v, fullDesignMomentMatrix m e₁ e) =
      2 * fullDesignMomentMatrix m e₁ e₁ := by
  simp_rw [fullDesignMomentMatrix_apply, edgeIndicator_mul_self, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Equiv.Perm (Fin m),
      (∑ e : EdgePair m with e.Inc v,
        edgeIndicator (a : Fin m → Fin m) e₁ * edgeIndicator (a : Fin m → Fin m) e) =
        2 * edgeIndicator (a : Fin m → Fin m) e₁ := by
    intro a
    rw [← Finset.mul_sum, sum_inc_edgeIndicator_eq_two hm a v, mul_comm]
  simp_rw [hinner, ← Finset.mul_sum]
  ring

private def otherEndpoint {m : ℕ} (v : Fin m) (e : EdgePair m) : Fin m :=
  if v = e.1.1 then e.1.2 else e.1.1

private lemma otherEndpoint_ne {m : ℕ} {v : Fin m} {e : EdgePair m} (he : e.Inc v) :
    otherEndpoint v e ≠ v := by
  rw [EdgePair.inc_iff] at he
  rw [otherEndpoint]
  rcases he with hv | hv
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
    exact (hv ▸ ne_of_lt e.2).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h.symm.trans hv) (ne_of_lt e.2))]
    exact hv ▸ ne_of_lt e.2

private lemma mkEdgePair_otherEndpoint {m : ℕ} {v : Fin m} {e : EdgePair m} (he : e.Inc v) :
    mkEdgePair (otherEndpoint_ne he) = e := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  rcases (EdgePair.inc_iff _ v).mp he with rfl | rfl
  · have h : otherEndpoint v ⟨(v, b), hab⟩ = b := by simp [otherEndpoint]
    rw [mkEdgePair_congr _ (ne_of_lt hab).symm h rfl,
      ← mkEdgePair_comm (ne_of_lt hab), mkEdgePair_of_lt hab]
  · have h : otherEndpoint v ⟨(a, v), hab⟩ = a := by
      simp [otherEndpoint, (ne_of_lt hab).symm]
    rw [mkEdgePair_congr _ (ne_of_lt hab) h rfl, mkEdgePair_of_lt hab]

private lemma otherEndpoint_mkEdgePair_left {m : ℕ} {u v : Fin m} (huv : u ≠ v) :
    otherEndpoint v (mkEdgePair huv) = u := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [mkEdgePair_of_lt hlt, otherEndpoint]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm huv
  · rw [mkEdgePair_of_gt hgt, otherEndpoint]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma otherEndpoint_eq_iff {m : ℕ} {v : Fin m} {e₁ e₂ : EdgePair m}
    (he₁ : e₁.Inc v) (he₂ : e₂.Inc v) :
    otherEndpoint v e₁ = otherEndpoint v e₂ ↔ e₁ = e₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← mkEdgePair_otherEndpoint he₁, ← mkEdgePair_otherEndpoint he₂]
  exact mkEdgePair_congr _ _ h rfl

/-- Adjacent off-diagonal entry of `fullDesignMomentMatrix m`: any two distinct edges `e₁ ≠ e₂`
sharing an endpoint appear together in a uniformly random Hamiltonian circuit with probability
$2 / ((m - 1)(m - 2))$ (Theorem 2, case $Q = 1$, L148 & Section 6.1, L450). -/
theorem fullDesignMomentMatrix_of_adj {m : ℕ} (hm : 3 ≤ m) {e₁ e₂ : EdgePair m}
    (hne : e₁ ≠ e₂) (hnd : ¬ e₁.Disjoint e₂) :
    fullDesignMomentMatrix m e₁ e₂ = 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
  rw [EdgePair.disjoint_iff_forall_not_inc] at hnd
  push Not at hnd
  obtain ⟨v, hv₁, hv₂⟩ := hnd
  let I_v : Finset (EdgePair m) := Finset.univ.filter (fun e : EdgePair m ↦ e.Inc v)
  let S : Finset (EdgePair m) := I_v.erase e₁
  have he₁_mem : e₁ ∈ I_v := Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, hv₁⟩
  have hcardS : S.card = m - 2 := by
    rw [Finset.card_erase_of_mem he₁_mem, card_edgePair_inc v]
    omega
  have hS_const : ∀ e ∈ S, fullDesignMomentMatrix m e₁ e = fullDesignMomentMatrix m e₁ e₂ := by
    intro e heS
    rw [Finset.mem_erase, Finset.mem_filter] at heS
    have he_ne : e ≠ e₁ := heS.1
    have hv_e : e.Inc v := heS.2.2
    let u₁ := otherEndpoint v e₁
    let u₂ := otherEndpoint v e₂
    let u := otherEndpoint v e
    have hu₁v : u₁ ≠ v := otherEndpoint_ne hv₁
    have hu₂v : u₂ ≠ v := otherEndpoint_ne hv₂
    have huv : u ≠ v := otherEndpoint_ne hv_e
    have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hne ((otherEndpoint_eq_iff hv₁ hv₂).mp h)
    have hu₁u : u₁ ≠ u := fun h ↦ he_ne.symm ((otherEndpoint_eq_iff hv₁ hv_e).mp h)
    let π : Equiv.Perm (Fin m) := Equiv.swap u₂ u
    have hπe₁ : edgePerm π e₁ = e₁ := by
      rw [← mkEdgePair_otherEndpoint hv₁, edgePerm_mkEdgePair]
      exact mkEdgePair_congr _ hu₁v (Equiv.swap_apply_of_ne_of_ne hu₁₂ hu₁u)
        (Equiv.swap_apply_of_ne_of_ne hu₂v.symm huv.symm)
    have hπe₂ : edgePerm π e₂ = e := by
      rw [← mkEdgePair_otherEndpoint hv₂, ← mkEdgePair_otherEndpoint hv_e, edgePerm_mkEdgePair]
      exact mkEdgePair_congr _ huv (Equiv.swap_apply_left u₂ u)
        (Equiv.swap_apply_of_ne_of_ne hu₂v.symm huv.symm)
    rw [← fullDesignMomentMatrix_edgePerm π e₁ e₂, hπe₁, hπe₂]
  have hsumS :
      (∑ e ∈ S, fullDesignMomentMatrix m e₁ e) + fullDesignMomentMatrix m e₁ e₁ =
        2 * fullDesignMomentMatrix m e₁ e₁ := by
    rw [Finset.sum_erase_add _ _ he₁_mem]
    exact sum_inc_fullDesignMomentMatrix hm e₁ v
  have hsumS' :
      ((m : ℝ) - 2) * fullDesignMomentMatrix m e₁ e₂ = 2 / ((m : ℝ) - 1) := by
    have hcast : (S.card : ℝ) = (m : ℝ) - 2 := by
      rw [hcardS, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
    have h1 : (∑ e ∈ S, fullDesignMomentMatrix m e₁ e) =
        ((m : ℝ) - 2) * fullDesignMomentMatrix m e₁ e₂ := by
      rw [Finset.sum_congr rfl hS_const, Finset.sum_const, nsmul_eq_mul, hcast]
    linarith [fullDesignMomentMatrix_self hm e₁]
  have hm2_ne : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [div_mul_eq_div_div, eq_div_iff hm2_ne, mul_comm]
  exact hsumS'

/-- Disjoint off-diagonal entry of `fullDesignMomentMatrix m`: any two vertex-disjoint edges
`e₁.Disjoint e₂` appear together in a uniformly random Hamiltonian circuit with probability
$4 / ((m - 1)(m - 2))$ (Theorem 2, case $Q = 2$, L148 & Section 6.1, L457). -/
theorem fullDesignMomentMatrix_of_disjoint {m : ℕ} (hm : 3 ≤ m) {e₁ e₂ : EdgePair m}
    (hd : e₁.Disjoint e₂) :
    fullDesignMomentMatrix m e₁ e₂ = 4 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
  let u := e₁.1.1
  let v := e₁.1.2
  let w := e₂.1.1
  let z := e₂.1.2
  have huv : u ≠ v := ne_of_lt e₁.2
  have hwz : z ≠ w := (ne_of_lt e₂.2).symm
  rcases (EdgePair.disjoint_iff e₁ e₂).mp hd with ⟨huw, huz, hvw, hvz⟩
  let I_w : Finset (EdgePair m) := Finset.univ.filter (fun e : EdgePair m ↦ e.Inc w)
  let e_wu : EdgePair m := mkEdgePair huw
  let e_wv : EdgePair m := mkEdgePair hvw
  have hwu_inc : e_wu.Inc w := (EdgePair.inc_mkEdgePair_iff huw w).mpr (Or.inr rfl)
  have hwv_inc : e_wv.Inc w := (EdgePair.inc_mkEdgePair_iff hvw w).mpr (Or.inr rfl)
  have hwu_mem : e_wu ∈ I_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu_inc⟩
  have hwv_ne_wu : e_wv ≠ e_wu := by
    intro h
    have := congrArg (otherEndpoint w) h
    rw [otherEndpoint_mkEdgePair_left hvw, otherEndpoint_mkEdgePair_left huw] at this
    exact huv.symm this
  have hwv_mem : e_wv ∈ I_w.erase e_wu :=
    Finset.mem_erase.mpr ⟨hwv_ne_wu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv_inc⟩⟩
  let T : Finset (EdgePair m) := (I_w.erase e_wu).erase e_wv
  have he₂_inc_w : e₂.Inc w := EdgePair.inc_fst e₂
  have he₂_eq : e₂ = mkEdgePair hwz := by
    rw [← mkEdgePair_eta e₂, mkEdgePair_comm (ne_of_lt e₂.2)]
  have he₂_other : otherEndpoint w e₂ = z := by
    rw [he₂_eq, otherEndpoint_mkEdgePair_left hwz]
  have he₂_ne_wu : e₂ ≠ e_wu := by
    intro h
    have := congrArg (otherEndpoint w) h
    rw [he₂_other, otherEndpoint_mkEdgePair_left huw] at this
    exact huz this.symm
  have he₂_ne_wv : e₂ ≠ e_wv := by
    intro h
    have := congrArg (otherEndpoint w) h
    rw [he₂_other, otherEndpoint_mkEdgePair_left hvw] at this
    exact hvz this.symm
  have he₂_mem : e₂ ∈ T :=
    Finset.mem_erase.mpr ⟨he₂_ne_wv,
      Finset.mem_erase.mpr ⟨he₂_ne_wu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂_inc_w⟩⟩⟩
  have hcardT : T.card = m - 3 := by
    rw [Finset.card_erase_of_mem hwv_mem, Finset.card_erase_of_mem hwu_mem, card_edgePair_inc w]
    omega
  have hm4 : 4 ≤ m := by
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨e₂, he₂_mem⟩
    omega
  have hT_const : ∀ e ∈ T, fullDesignMomentMatrix m e₁ e = fullDesignMomentMatrix m e₁ e₂ := by
    intro e heT
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter] at heT
    rcases heT with ⟨he_ne_wv, he_ne_wu, _, he_inc_w⟩
    let z' := otherEndpoint w e
    have hz'w : z' ≠ w := otherEndpoint_ne he_inc_w
    have hz'u : u ≠ z' := by
      intro h
      apply he_ne_wu
      rw [← mkEdgePair_otherEndpoint he_inc_w]
      exact mkEdgePair_congr _ _ h.symm rfl
    have hz'v : v ≠ z' := by
      intro h
      apply he_ne_wv
      rw [← mkEdgePair_otherEndpoint he_inc_w]
      exact mkEdgePair_congr _ _ h.symm rfl
    let π : Equiv.Perm (Fin m) := Equiv.swap z z'
    have hπe₁ : edgePerm π e₁ = e₁ :=
      edgePerm_eq_self_of_fix π e₁ (Equiv.swap_apply_of_ne_of_ne huz hz'u)
        (Equiv.swap_apply_of_ne_of_ne hvz hz'v)
    have hπe₂ : edgePerm π e₂ = e := by
      rw [he₂_eq, ← mkEdgePair_otherEndpoint he_inc_w, edgePerm_mkEdgePair]
      exact mkEdgePair_congr _ hz'w (Equiv.swap_apply_left z z')
        (Equiv.swap_apply_of_ne_of_ne hwz.symm hz'w.symm)
    rw [← fullDesignMomentMatrix_edgePerm π e₁ e₂, hπe₁, hπe₂]
  have he₁_not_inc_w : ¬ e₁.Inc w := by
    rw [EdgePair.inc_iff]
    rintro (h | h)
    · exact huw h.symm
    · exact hvw h.symm
  have hM_wu : fullDesignMomentMatrix m e₁ e_wu = 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
    refine fullDesignMomentMatrix_of_adj hm (fun h ↦ he₁_not_inc_w (h ▸ hwu_inc)) ?_
    rw [EdgePair.disjoint_iff_forall_not_inc]
    intro hall
    exact hall u ⟨EdgePair.inc_fst e₁, (EdgePair.inc_mkEdgePair_iff huw u).mpr (Or.inl rfl)⟩
  have hM_wv : fullDesignMomentMatrix m e₁ e_wv = 2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
    refine fullDesignMomentMatrix_of_adj hm (fun h ↦ he₁_not_inc_w (h ▸ hwv_inc)) ?_
    rw [EdgePair.disjoint_iff_forall_not_inc]
    intro hall
    exact hall v ⟨EdgePair.inc_snd e₁, (EdgePair.inc_mkEdgePair_iff hvw v).mpr (Or.inl rfl)⟩
  have hsumT :
      (∑ e ∈ T, fullDesignMomentMatrix m e₁ e) +
        fullDesignMomentMatrix m e₁ e_wv + fullDesignMomentMatrix m e₁ e_wu =
        2 * fullDesignMomentMatrix m e₁ e₁ := by
    rw [Finset.sum_erase_add _ _ hwv_mem, Finset.sum_erase_add _ _ hwu_mem]
    exact sum_inc_fullDesignMomentMatrix hm e₁ w
  have hcastT : (T.card : ℝ) = (m : ℝ) - 3 := by
    rw [hcardT, Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_ofNat]
  have hsumT' :
      (∑ e ∈ T, fullDesignMomentMatrix m e₁ e) =
        ((m : ℝ) - 3) * fullDesignMomentMatrix m e₁ e₂ := by
    rw [Finset.sum_congr rfl hT_const, Finset.sum_const, nsmul_eq_mul, hcastT]
  rw [hsumT', hM_wu, hM_wv, fullDesignMomentMatrix_self hm e₁] at hsumT
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    linarith
  have hm2_ne : (m : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    linarith
  have hm3_ne : (m : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    linarith
  rw [eq_div_iff (mul_ne_zero hm1_ne hm2_ne)]
  apply mul_left_cancel₀ hm3_ne
  have hclear :
      (((m : ℝ) - 3) * fullDesignMomentMatrix m e₁ e₂ +
        2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) +
        2 / (((m : ℝ) - 1) * ((m : ℝ) - 2))) *
          (((m : ℝ) - 1) * ((m : ℝ) - 2)) =
        2 * (2 / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
    rw [hsumT]
  have h1 :
      2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (((m : ℝ) - 1) * ((m : ℝ) - 2)) = 2 :=
    div_mul_cancel₀ 2 (mul_ne_zero hm1_ne hm2_ne)
  have h2 :
      2 * (2 / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * ((m : ℝ) - 2)) = 4 * ((m : ℝ) - 2) := by
    calc
      2 * (2 / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * ((m : ℝ) - 2)) =
          2 * (2 / ((m : ℝ) - 1) * ((m : ℝ) - 1)) * ((m : ℝ) - 2) := by ring
      _ = 4 * ((m : ℝ) - 2) := by
        rw [div_mul_cancel₀ 2 hm1_ne]
        ring
  linarith

/-- **Theorem 2** (`\label{thm:fullmomentmat}`, Section 3.1, L139–150 & Section 6.1, L438–459):
For `m ≥ 3`, the full-design moment matrix over all Hamiltonian circuits equals
$M_f = \frac{2}{m - 1} I + \frac{2}{(m - 1)(m - 2)} Q$, where $I$ is the
$\binom{m}{2} \times \binom{m}{2}$ identity matrix and $Q$ is the overlap matrix
`edgeOverlapMatrix m`. -/
theorem thm_fullmomentmat {m : ℕ} (hm : 3 ≤ m) :
    fullDesignMomentMatrix m = fullMomentFormula m := by
  ext e₁ e₂
  rw [fullMomentFormula_apply, edgeOverlapMatrix_apply]
  by_cases h : e₁ = e₂
  · subst h
    rw [fullDesignMomentMatrix_self hm]
    simp
  · by_cases hd : e₁.Disjoint e₂
    · simp only [h, ↓reduceIte, hd, mul_zero, zero_add]
      rw [fullDesignMomentMatrix_of_disjoint hm hd]
      ring
    · simp only [h, ↓reduceIte, hd, mul_zero, zero_add, mul_one]
      exact fullDesignMomentMatrix_of_adj hm h hd

end Papers.arxiv_2410_17392
