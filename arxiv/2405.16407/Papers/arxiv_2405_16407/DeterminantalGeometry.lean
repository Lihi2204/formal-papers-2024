module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16407.PowerSumSystem
public import Papers.arxiv_2405_16407.Birationality
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Determinantal Varieties, Quotient Orbits, and Birationality of `g`

This file formalizes the geometric constructions of Section 2.1 (`\label{2.1}`) of
Hao Liang, Jingyu Lu, Manolis C. Tsakiris, and Lihong Zhi, *Unlabeled Sensing Using Rank-One Moment
Matrix Completion* (arXiv:2405.16407v1), under standard Lean axioms:

1. **Determinantal variety `D_{n+1}(A|y)` and equivariant union `X`**:
   `augMatrix A y` (`(A | y)`), `detVariety m n K` (`D_{n+1}(A | y)` bridged to Mathlib's
   `MvPolynomial.determinantalIdeal` and `MvPolynomial.zeroLocus`), `permDetVariety σ`,
   `unionDetVariety` (`⋃ σ, σ(D_{n+1}(A | y))`), Zariski closedness via
   `MvPolynomial.zariskiClosure`, `sampleS0` (`S₀ = {rank(A) = n}`), `sampleS1` (`S₁`), and
   `sampleS` (`S = ⋃ σ, σ(S₁)`).
2. **Lemma 1 (`\label{lem:1}`) — Birationality of `α`**:
   `alphaMap (A, ξ) = (A, A *ᵥ ξ)` induces a bijection `sampleS0 ≃ sampleS1` with explicit
   rational/linear inverse via any nonsingular `n × n` minor (`alphaMap_bijOn_S0_S1`), and `α`
   is dominant onto `D_{n+1}(A | y)` (already in `GenericAlgebra.lean` via field equality).
3. **Lemma 2 (`\label{lem:2}`) & Remark (`\label{rmk3}`) — Permutation separation and `β`**:
   for `W₁ := D_{n+1}(A | y) \ ⋃_{τ ≠ 1} D_{n+1}(A | τ(y))`, any `(A, η) ∈ W₁` has unique fiber
   `β⁻¹(β(A, η)) ∩ D_{n+1}(A | y) = {(A, η)}` (`betaMap_fiber_singleton_of_mem_W1`,
   `preimage_image_betaMap_inter_detVariety`, `betaMap_bijOn_W1`), `W₁` is nonempty
   (`exists_mem_openLocusW1_inter_sampleS1`), `unionDetVariety` has `m!` distinct components
   (`permDetVariety_subset_iff`), and on `W := ⋃ σ, σ(W₁)` each sample point `(A, y) ∈ W` lies
   in a unique component (`unique_component_of_mem_openLocusW`), yielding a unique permutation `π`
   and unique vector `ξ` solving both `A *ᵥ ξ = π(y)` (`unique_perm_and_vec_of_mem_W`) and `Q_m`
   (`isPowerSumSolution_m_iff_of_mem_openLocusW`).
4. **Theorem 2 (`\label{thm:2}`)**:
   pointwise and open-locus birationality of `g(A, ξ) = (A, p₁(Aξ), ..., pₘ(Aξ))`
   (`gMap_birational_open_locus`, `gMap_bijOn_open_locus`, complementing `fieldKAp_m_eq_top`).

## Source correspondence

* Section 2.1 (`\label{2.1}`), `\label{thm:2}`, `\label{alpha}`, `\label{lem:1}`,
  `\label{solution_set}`, `\label{sorted_samples}`, `\label{beta}`, `\label{permute_Cm}`,
  `\label{permute_fiberwise}`, `\label{lem:2}`, `\label{W_1}`, `\label{rmk3}`, `\label{sample_set}`,
  `\label{variety:X}`, `\label{W}` of `arxiv.tex`
  (`arXiv:2405.16407v1`).
-/

namespace Papers.arxiv_2405_16407

open Matrix
open scoped Matrix

@[expose] public section DeterminantalGeometry

/-- Augmented `m × (n + 1)` matrix `(A | y)` with first `n` columns from `A` and last column
`y`. -/
def augMatrix {m n : ℕ} {K : Type*} (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K) :
    Matrix (Fin m) (Fin (n + 1)) K :=
  fun i c ↦ Fin.lastCases (y i) (fun j ↦ A i j) c

@[simp] lemma augMatrix_castSucc {m n : ℕ} {K : Type*} (A : Matrix (Fin m) (Fin n) K)
    (y : Fin m → K) (i : Fin m) (j : Fin n) :
    augMatrix A y i (Fin.castSucc j) = A i j :=
  Fin.lastCases_castSucc j

@[simp] lemma augMatrix_last {m n : ℕ} {K : Type*} (A : Matrix (Fin m) (Fin n) K)
    (y : Fin m → K) (i : Fin m) :
    augMatrix A y i (Fin.last n) = y i :=
  Fin.lastCases_last

/-- The determinantal variety `D_{n+1}(A | y) ⊆ K^{m×n} × K^m`, cut out by all `(n + 1)`-minors
of `(A | y)`. -/
def detVariety (m n : ℕ) (K : Type*) [CommRing K] :
    Set (Matrix (Fin m) (Fin n) K × (Fin m → K)) :=
  {p | ∀ r : Fin (n + 1) → Fin m, ((augMatrix p.1 p.2).submatrix r id).det = 0}

lemma mem_detVariety_iff {m n : ℕ} {K : Type*} [CommRing K]
    {p : Matrix (Fin m) (Fin n) K × (Fin m → K)} :
    p ∈ detVariety m n K ↔
      ∀ r : Fin (n + 1) → Fin m, ((augMatrix p.1 p.2).submatrix r id).det = 0 :=
  Iff.rfl

/-- Fiberwise action of `Equiv.Perm (Fin m)` on `K^{m×n} × K^m`:
`σ • (A, y) = (A, permuteVec σ y)`. -/
def permFiber {m n : ℕ} {K : Type*} (σ : Equiv.Perm (Fin m))
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    Matrix (Fin m) (Fin n) K × (Fin m → K) :=
  (p.1, permuteVec σ p.2)

@[simp] lemma permFiber_apply {m n : ℕ} {K : Type*} (σ : Equiv.Perm (Fin m))
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    permFiber σ p = (p.1, permuteVec σ p.2) := rfl

lemma permFiber_one {m n : ℕ} {K : Type*}
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    permFiber (1 : Equiv.Perm (Fin m)) p = p := by
  ext <;> simp [permFiber]

lemma permFiber_mul {m n : ℕ} {K : Type*} (σ τ : Equiv.Perm (Fin m))
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    permFiber (σ * τ) p = permFiber σ (permFiber τ p) := by
  simp [permFiber, permuteVec_mul]

/-- The permuted determinantal variety `D_{n+1}(A | σ(y)) = σ(D_{n+1}(A | y))`, consisting of
pairs `(A, y)` whose `(n + 1)`-minors of `(A | σ⁻¹(y))` vanish, i.e., `(A, permuteVec σ⁻¹ y) ∈
D_{n+1}(A | y)`. -/
def permDetVariety {m n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin m)) :
    Set (Matrix (Fin m) (Fin n) K × (Fin m → K)) :=
  permFiber σ '' detVariety m n K

lemma permDetVariety_def {m n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin m)) :
    permDetVariety (m := m) (n := n) K σ = permFiber σ '' detVariety m n K := rfl

lemma mem_permDetVariety_iff {m n : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin m))
    {A : Matrix (Fin m) (Fin n) K} {y : Fin m → K} :
    (A, y) ∈ permDetVariety K σ ↔ (A, permuteVec σ⁻¹ y) ∈ detVariety m n K := by
  constructor
  · rintro ⟨⟨A', y'⟩, hy', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa [permFiber, ← permuteVec_mul] using hy'
  · intro h
    refine ⟨(A, permuteVec σ⁻¹ y), h, ?_⟩
    simp [permFiber, ← permuteVec_mul]

/-- Permuted-minor characterization of `permDetVariety K σ`: `(A, y) ∈ D_{n+1}(A | σ(y))` iff
all `(n + 1)`-minors of `(A | fun i ↦ y (σ i))` vanish. -/
lemma mem_permDetVariety_iff_minor {m n : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin m))
    {A : Matrix (Fin m) (Fin n) K} {y : Fin m → K} :
    (A, y) ∈ permDetVariety K σ ↔
      ∀ r : Fin (n + 1) → Fin m,
        ((augMatrix A (fun i ↦ y (σ i))).submatrix r id).det = 0 := by
  rw [mem_permDetVariety_iff, mem_detVariety_iff]
  have hp : permuteVec σ⁻¹ y = fun i ↦ y (σ i) := by
    ext i; rw [permuteVec_apply, inv_inv]
  rw [hp]

/-- The `Σ_m`-equivariant union `X = ⋃ σ : Perm (Fin m), σ(D_{n+1}(A | y))`. -/
def unionDetVariety (m n : ℕ) (K : Type*) [CommRing K] :
    Set (Matrix (Fin m) (Fin n) K × (Fin m → K)) :=
  ⋃ σ : Equiv.Perm (Fin m), permDetVariety K σ

lemma mem_unionDetVariety_iff {m n : ℕ} {K : Type*} [CommRing K]
    {p : Matrix (Fin m) (Fin n) K × (Fin m → K)} :
    p ∈ unionDetVariety m n K ↔ ∃ σ : Equiv.Perm (Fin m), p ∈ permDetVariety K σ :=
  Set.mem_iUnion

/-- Solution locus `S₀ = {(A*, ξ*) : rank(A*) = n}`. -/
def sampleS0 (m n : ℕ) (K : Type*) [Field K] :
    Set (Matrix (Fin m) (Fin n) K × (Fin n → K)) :=
  {p | Matrix.rank p.1 = n}

lemma mem_sampleS0_iff {m n : ℕ} {K : Type*} [Field K]
    {p : Matrix (Fin m) (Fin n) K × (Fin n → K)} :
    p ∈ sampleS0 m n K ↔ Matrix.rank p.1 = n :=
  Iff.rfl

/-- Correctly sorted sample points `S₁ = {(A*, η*) ∈ D_{n+1}(A | y) : rank(A*) = n}`. -/
def sampleS1 (m n : ℕ) (K : Type*) [Field K] :
    Set (Matrix (Fin m) (Fin n) K × (Fin m → K)) :=
  {p ∈ detVariety m n K | Matrix.rank p.1 = n}

lemma mem_sampleS1_iff {m n : ℕ} {K : Type*} [Field K]
    {p : Matrix (Fin m) (Fin n) K × (Fin m → K)} :
    p ∈ sampleS1 m n K ↔ p ∈ detVariety m n K ∧ Matrix.rank p.1 = n :=
  Iff.rfl

/-- All USP sample points `S = ⋃ σ, σ(S₁)`. -/
def sampleS (m n : ℕ) (K : Type*) [Field K] :
    Set (Matrix (Fin m) (Fin n) K × (Fin m → K)) :=
  ⋃ σ : Equiv.Perm (Fin m), permFiber σ '' sampleS1 m n K

lemma mem_sampleS_iff {m n : ℕ} {K : Type*} [Field K]
    {p : Matrix (Fin m) (Fin n) K × (Fin m → K)} :
    p ∈ sampleS m n K ↔
      ∃ σ : Equiv.Perm (Fin m), (p.1, permuteVec σ⁻¹ p.2) ∈ sampleS1 m n K := by
  simp only [sampleS, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨σ, q, hq, rfl⟩
    refine ⟨σ, ?_⟩
    simpa [permFiber, ← permuteVec_mul] using hq
  · rintro ⟨σ, hq⟩
    exact ⟨σ, (p.1, permuteVec σ⁻¹ p.2), hq, by simp [permFiber, ← permuteVec_mul]⟩

/-- The morphism `α(A*, ξ*) = (A*, A* ξ*)`. -/
def alphaMap {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin n → K)) :
    Matrix (Fin m) (Fin n) K × (Fin m → K) :=
  (p.1, p.1 *ᵥ p.2)

@[simp] lemma alphaMap_apply {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin n → K)) :
    alphaMap p = (p.1, p.1 *ᵥ p.2) := rfl

/-- The morphism `β(A*, η*) = (A*, p₁(η*), ..., pₘ(η*))`. -/
def betaMap {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    Matrix (Fin m) (Fin n) K × (Fin m → K) :=
  (p.1, fun k ↦ ∑ i : Fin m, p.2 i ^ (k.1 + 1))

@[simp] lemma betaMap_apply {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    betaMap p = (p.1, fun k ↦ ∑ i : Fin m, p.2 i ^ (k.1 + 1)) := rfl

/-- The morphism `g(A*, ξ*) = (A*, p₁(A* ξ*), ..., pₘ(A* ξ*)) = β(α(A*, ξ*))`. -/
def gMap {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin n → K)) :
    Matrix (Fin m) (Fin n) K × (Fin m → K) :=
  betaMap (alphaMap p)

@[simp] lemma gMap_apply {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin n → K)) :
    gMap p = betaMap (alphaMap p) := rfl

lemma gMap_eq_beta_comp_alpha {m n : ℕ} {K : Type*} [CommRing K] :
    (gMap : Matrix (Fin m) (Fin n) K × (Fin n → K) → _) = betaMap ∘ alphaMap := rfl

private lemma det_updateCol_sub_sum {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (ξ : Fin n → K) :
    (M.updateCol (Fin.last n)
      (fun a ↦ M a (Fin.last n) - ∑ j : Fin n, ξ j * M a (Fin.castSucc j))).det = M.det := by
  have hsub : ∀ s : Finset (Fin n),
      (M.updateCol (Fin.last n)
        (fun a ↦ M a (Fin.last n) - ∑ j ∈ s, ξ j * M a (Fin.castSucc j))).det = M.det := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, sub_zero]
      have heq : M.updateCol (Fin.last n) (fun a ↦ M a (Fin.last n)) = M := by
        ext a b
        rw [Matrix.updateCol_apply]
        split_ifs with h
        · rw [h]
        · rfl
      rw [heq]
    | insert j s hj ih =>
      have hsum : (fun a ↦ M a (Fin.last n) -
            ∑ k ∈ insert j s, ξ k * M a (Fin.castSucc k)) =
          (fun a ↦ M a (Fin.last n) - ∑ k ∈ s, ξ k * M a (Fin.castSucc k)) +
            (-ξ j) • (fun a ↦ M a (Fin.castSucc j)) := by
        ext a
        rw [Finset.sum_insert hj]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
      have hdup : (M.updateCol (Fin.last n) fun a ↦ M a (Fin.castSucc j)).det = 0 :=
        Matrix.det_zero_of_column_eq (Fin.castSucc_lt_last j).ne fun a ↦ by
          simp [(Fin.castSucc_lt_last j).ne]
      rw [hdup, mul_zero, add_zero, ih]
  exact hsub Finset.univ

lemma augMatrix_mulVec_det_zero {m n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K) (r : Fin (n + 1) → Fin m) :
    ((augMatrix A (A *ᵥ ξ)).submatrix r id).det = 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (augMatrix A (A *ᵥ ξ)).submatrix r id
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    M.updateCol (Fin.last n)
      (fun a ↦ M a (Fin.last n) - ∑ j : Fin n, ξ j * M a (Fin.castSucc j))
  have hM'_zero : ∀ a : Fin (n + 1), M' a (Fin.last n) = 0 := fun a ↦ by
    simp only [M', Matrix.updateCol_self, M, Matrix.submatrix_apply, id_eq, augMatrix_last,
      augMatrix_castSucc]
    have hmul : (A *ᵥ ξ) (r a) = ∑ j : Fin n, A (r a) j * ξ j := rfl
    rw [hmul]
    simp only [mul_comm (ξ _)]
    exact sub_self _
  have hdet0 : M'.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) hM'_zero
  exact (det_updateCol_sub_sum M ξ).symm.trans hdet0

lemma alphaMap_mem_detVariety {m n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K) :
    alphaMap (A, ξ) ∈ detVariety m n K :=
  fun r ↦ augMatrix_mulVec_det_zero A ξ r

lemma alphaMap_mapsTo_S0_S1 {m n : ℕ} {K : Type*} [Field K] :
    Set.MapsTo alphaMap (sampleS0 m n K) (sampleS1 m n K) := by
  rintro ⟨A, ξ⟩ hA
  exact ⟨alphaMap_mem_detVariety A ξ, hA⟩

private lemma exists_submatrix_det_ne_zero_of_rank_eq {m n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin m) (Fin n) K} (hA : Matrix.rank A = n) :
    ∃ r : Fin n → Fin m, (A.submatrix r id).det ≠ 0 := by
  classical
  have hsurj : A.vecMul.Surjective := Matrix.vecMul_surjective_iff_rank_eq_card.mpr
    (hA.trans (Fintype.card_fin n).symm)
  let B : Matrix (Fin n) (Fin m) K :=
    Matrix.of fun j ↦ Classical.choose (hsurj (Pi.single j 1))
  have hBA : B * A = 1 := by
    ext j k
    have hspec := Classical.choose_spec (hsurj (Pi.single j (1 : K)))
    have hk := congrFun hspec k
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, B, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hk
  have hsp : Submodule.span K (Set.range A.row) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmul : Aᵀ.mulVec (Bᵀ *ᵥ x) = x := by
      have hx : Aᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
      rw [Matrix.mulVec_mulVec, hx, Matrix.one_mulVec]
    have hx' : vecMul (Bᵀ *ᵥ x) A = x := by
      simpa [← Matrix.mulVec_transpose] using hmul
    have hsum_vec : vecMul (Bᵀ *ᵥ x) A = ∑ i : Fin m, (Bᵀ *ᵥ x) i • A.row i := by
      ext k; simp [Matrix.vecMul, dotProduct, Matrix.row]
    rw [← hx', hsum_vec]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, r₀, hr₀_inj, hr₀_sp, hr₀_li⟩ := exists_linearIndependent' K A.row
  have hsp_top : Submodule.span K (Set.range (A.row ∘ r₀)) = ⊤ := hr₀_sp.trans hsp
  let _ : Fintype κ := Fintype.ofInjective r₀ hr₀_inj
  have hcard_κ : Fintype.card κ = n := by
    have hfin := linearIndependent_iff_card_eq_finrank_span.mp hr₀_li
    rw [Set.finrank, hsp_top, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfin
    exact hfin
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard_κ).symm
  refine ⟨r₀ ∘ e, ?_⟩
  have hli : LinearIndependent K (A.submatrix (r₀ ∘ e) id).row := by
    change LinearIndependent K ((A.row ∘ r₀) ∘ e)
    exact hr₀_li.comp e e.injective
  have hunit : IsUnit (A.submatrix (r₀ ∘ e) id) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hli
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- Induced bijection `α(A, ξ) = (A, A *ᵥ ξ)` from `sampleS0 m n K` to `sampleS1 m n K`. For
every `(A, η) ∈ sampleS1 m n K`, any nonsingular `n × n` row selection `r` gives the unique
preimage `(A.submatrix r id)⁻¹ *ᵥ (η ∘ r)`. -/
theorem alphaMap_bijOn_S0_S1 {m n : ℕ} {K : Type*} [Field K] :
    Set.BijOn alphaMap (sampleS0 m n K) (sampleS1 m n K) := by
  refine ⟨alphaMap_mapsTo_S0_S1, ?_, ?_⟩
  · rintro ⟨A₁, ξ₁⟩ hA₁ ⟨A₂, ξ₂⟩ hA₂ h_eq
    have hA : A₁ = A₂ := congrArg Prod.fst h_eq
    subst hA
    have hmul : A₁ *ᵥ ξ₁ = A₁ *ᵥ ξ₂ := congrArg Prod.snd h_eq
    obtain ⟨r, hr⟩ := exists_submatrix_det_ne_zero_of_rank_eq hA₁
    have hsub : (A₁.submatrix r id) *ᵥ ξ₁ = (A₁.submatrix r id) *ᵥ ξ₂ := by
      ext j; exact congrFun hmul (r j)
    have hinv := congrArg (Matrix.mulVec (A₁.submatrix r id)⁻¹) hsub
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr),
      Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    exact Prod.ext rfl hinv
  · rintro ⟨A, η⟩ ⟨hdet, hrank⟩
    obtain ⟨r, hr⟩ := exists_submatrix_det_ne_zero_of_rank_eq hrank
    let ξ : Fin n → K := (A.submatrix r id)⁻¹ *ᵥ (η ∘ r)
    refine ⟨(A, ξ), hrank, ?_⟩
    refine Prod.ext rfl (funext fun i ↦ ?_)
    let r' : Fin (n + 1) → Fin m := Fin.lastCases i r
    have hminor : ((augMatrix A η).submatrix r' id).det = 0 := hdet r'
    have h_row : ∀ j : Fin n, (A *ᵥ ξ) (r j) = η (r j) := by
      have hmul : (A.submatrix r id) *ᵥ ξ = η ∘ r := by
        dsimp only [ξ]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr),
          Matrix.one_mulVec]
      intro j
      exact congrFun hmul j
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (augMatrix A η).submatrix r' id
    let colSub : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun a b ↦
        Fin.lastCases (η (r' a) - (A *ᵥ ξ) (r' a)) (fun j ↦ A (r' a) j) b
    have hcolSub_det : colSub.det = M.det := by
      have hstep : colSub =
          M.updateCol (Fin.last n)
            (fun a ↦ M a (Fin.last n) - ∑ j : Fin n, ξ j * M a (Fin.castSucc j)) := by
        ext a b
        refine Fin.lastCases ?_ ?_ b
        · simp [colSub, M, augMatrix, Matrix.mulVec, dotProduct, mul_comm]
        · intro j
          have hne : (Fin.castSucc j : Fin (n + 1)) ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
          simp [colSub, M, augMatrix, hne]
      rw [hstep]
      exact det_updateCol_sub_sum M ξ
    rw [hminor] at hcolSub_det
    rw [Matrix.det_succ_column colSub (Fin.last n)] at hcolSub_det
    have hcol_last : ∀ a : Fin (n + 1),
        colSub a (Fin.last n) = if a = Fin.last n then η i - (A *ᵥ ξ) i else 0 := by
      intro a
      refine Fin.lastCases ?_ ?_ a
      · simp [colSub, r']
      · intro j
        have hne : (Fin.castSucc j : Fin (n + 1)) ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
        simp only [colSub, Matrix.of_apply, Fin.lastCases_last, r', Fin.lastCases_castSucc,
          hne, ite_false]
        rw [h_row j, sub_self]
    rw [Finset.sum_eq_single (Fin.last n)] at hcolSub_det
    · simp only [Fin.val_last, hcol_last (Fin.last n), ite_true] at hcolSub_det
      have hsub_eq : colSub.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
          A.submatrix r id := by
        ext a b
        have ha : (Fin.last n).succAbove a = Fin.castSucc a :=
          Fin.succAbove_of_castSucc_lt (Fin.last n) a (Fin.castSucc_lt_last a)
        have hb : (Fin.last n).succAbove b = Fin.castSucc b :=
          Fin.succAbove_of_castSucc_lt (Fin.last n) b (Fin.castSucc_lt_last b)
        rw [Matrix.submatrix_apply, ha, hb]
        simp [colSub, r']
      rw [hsub_eq] at hcolSub_det
      have hpow_ne : (-1 : K) ^ (n + n) ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hsub0 : η i - (A *ᵥ ξ) i = 0 := by
        rcases mul_eq_zero.mp hcolSub_det with h1 | hdet0
        · rcases mul_eq_zero.mp h1 with hpow | hdiff
          · exact absurd hpow hpow_ne
          · exact hdiff
        · exact absurd hdet0 hr
      exact (sub_eq_zero.mp hsub0).symm
    · intro a _ ha; simp [hcol_last a, ha]
    · simp

/-- Open locus `W₁ = D_{n+1}(A | y) \ ⋃_{τ ≠ 1} D_{n+1}(A | τ(y))`. -/
def openLocusW1 (m n : ℕ) (K : Type*) [CommRing K] :
    Set (Matrix (Fin m) (Fin n) K × (Fin m → K)) :=
  detVariety m n K \ ⋃ τ ∈ ({τ : Equiv.Perm (Fin m) | τ ≠ 1}), permDetVariety K τ

lemma mem_openLocusW1_iff {m n : ℕ} {K : Type*} [CommRing K]
    {p : Matrix (Fin m) (Fin n) K × (Fin m → K)} :
    p ∈ openLocusW1 m n K ↔
      p ∈ detVariety m n K ∧ ∀ τ : Equiv.Perm (Fin m), τ ≠ 1 → p ∉ permDetVariety K τ := by
  simp [openLocusW1]

/-- Open locus `W = ⋃_{σ ∈ Σₘ} σ(W₁)`. -/
def openLocusW (m n : ℕ) (K : Type*) [CommRing K] :
    Set (Matrix (Fin m) (Fin n) K × (Fin m → K)) :=
  ⋃ σ : Equiv.Perm (Fin m), permFiber σ '' openLocusW1 m n K

lemma mem_openLocusW_iff {m n : ℕ} {K : Type*} [CommRing K]
    {p : Matrix (Fin m) (Fin n) K × (Fin m → K)} :
    p ∈ openLocusW m n K ↔
      ∃ σ : Equiv.Perm (Fin m), (p.1, permuteVec σ⁻¹ p.2) ∈ openLocusW1 m n K := by
  simp only [openLocusW, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨σ, q, hq, rfl⟩
    refine ⟨σ, ?_⟩
    simpa [permFiber, ← permuteVec_mul] using hq
  · rintro ⟨σ, hq⟩
    exact ⟨σ, (p.1, permuteVec σ⁻¹ p.2), hq, by simp [permFiber, ← permuteVec_mul]⟩

/-- Fiberwise injectivity of `β`: for any `(A, η) ∈ openLocusW1 m n K` over a characteristic-zero
field `K`, every `(A', ζ) ∈ detVariety m n K` with `betaMap (A', ζ) = betaMap (A, η)` satisfies
`(A', ζ) = (A, η)`. -/
theorem betaMap_fiber_singleton_of_mem_W1 {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin m) (Fin n) K} {η : Fin m → K}
    (hW1 : (A, η) ∈ openLocusW1 m n K)
    {A' : Matrix (Fin m) (Fin n) K} {ζ : Fin m → K}
    (hdet : (A', ζ) ∈ detVariety m n K)
    (hbeta : betaMap (A', ζ) = betaMap (A, η)) :
    (A', ζ) = (A, η) := by
  have hA : A' = A := congrArg Prod.fst hbeta
  subst hA
  have hpsum : ∀ k ≤ m, ∑ i : Fin m, ζ i ^ k = ∑ i : Fin m, η i ^ k := by
    intro k hk
    rcases k with _ | k
    · simp
    · have hfk := congrFun (congrArg Prod.snd hbeta) ⟨k, hk⟩
      simpa [betaMap] using hfk
  obtain ⟨π, hπ⟩ := exists_perm_of_psum_eq hpsum
  have hzeta_eq : ζ = permuteVec π η := by
    ext i
    rw [permuteVec_apply]
    simpa using (hπ (π⁻¹ i)).symm
  have hmem_perm : (A', η) ∈ permDetVariety K π⁻¹ := by
    rw [mem_permDetVariety_iff, inv_inv, ← hzeta_eq]
    exact hdet
  have hpi : π⁻¹ = 1 := by
    by_contra hne
    exact hW1.2 (Set.mem_biUnion hne hmem_perm)
  have hpi1 : π = 1 := inv_eq_one.mp hpi
  subst hpi1
  have hzeta : ζ = η := by rw [hzeta_eq, permuteVec_one]
  exact Prod.ext rfl hzeta

/-- Every point `(A, y) ∈ openLocusW m n K` with `Matrix.rank A = n` admits a unique permutation
`π` and unique vector `ξ` solving `A *ᵥ ξ = permuteVec π y`. -/
theorem unique_perm_and_vec_of_mem_W {m n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin m) (Fin n) K} {y : Fin m → K}
    (hW : (A, y) ∈ openLocusW m n K) (hrank : Matrix.rank A = n) :
    ∃! π : Equiv.Perm (Fin m), ∃! ξ : Fin n → K, A *ᵥ ξ = permuteVec π y := by
  classical
  rcases hW with ⟨_, ⟨σ, rfl⟩, ⟨⟨A', η⟩, ⟨hdet, hnot⟩, hfib⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfib
  have hS1 : (A', η) ∈ sampleS1 m n K := ⟨hdet, hrank⟩
  obtain ⟨⟨A₀, ξ₀⟩, hS0, hα⟩ := alphaMap_bijOn_S0_S1.surjOn hS1
  obtain ⟨rfl, hmul₀⟩ := Prod.mk.inj hα
  have hξ₀ : A₀ *ᵥ ξ₀ = permuteVec σ⁻¹ (permuteVec σ η) := by
    rw [← permuteVec_mul, inv_mul_cancel, permuteVec_one]
    exact hmul₀
  have hinj_A : ∀ {ξ₁ ξ₂ : Fin n → K}, A₀ *ᵥ ξ₁ = A₀ *ᵥ ξ₂ → ξ₁ = ξ₂ := by
    intro ξ₁ ξ₂ hmul
    have heq : alphaMap (A₀, ξ₁) = alphaMap (A₀, ξ₂) := Prod.ext rfl hmul
    have h01 : (A₀, ξ₁) ∈ sampleS0 m n K := hrank
    have h02 : (A₀, ξ₂) ∈ sampleS0 m n K := hrank
    exact congrArg Prod.snd (alphaMap_bijOn_S0_S1.injOn h01 h02 heq)
  refine ⟨σ⁻¹, ⟨ξ₀, hξ₀, fun ξ hξ ↦ hinj_A (hξ.trans hξ₀.symm)⟩, fun τ hτ ↦ ?_⟩
  obtain ⟨ξ', hξ', _⟩ := hτ
  have hmem_τ : (A₀, η) ∈ permDetVariety K (σ⁻¹ * τ⁻¹) := by
    rw [mem_permDetVariety_iff, _root_.mul_inv_rev, inv_inv, inv_inv, permuteVec_mul]
    have hperm_eq : permuteVec τ (permuteVec σ η) = A₀ *ᵥ ξ' := hξ'.symm
    rw [hperm_eq]
    exact alphaMap_mem_detVariety A₀ ξ'
  have h_eq : σ⁻¹ * τ⁻¹ = 1 := by
    by_contra hne
    exact hnot (Set.mem_biUnion hne hmem_τ)
  have hinv : τ⁻¹ = σ := by
    have := congrArg (σ * ·) h_eq
    simpa [mul_assoc] using this
  exact (inv_inv τ).symm.trans (congrArg Inv.inv hinv)

/-- Open-locus injectivity of `g(A, ξ) = (A, p₁(Aξ), ..., pₘ(Aξ))` on `α⁻¹(W₁ ∩ S₁)`: for any
`(A, ξ)` with `Matrix.rank A = n` and `alphaMap (A, ξ) ∈ openLocusW1 m n K` over a
characteristic-zero field `K`, every `(A', ξ')` with `gMap (A', ξ') = gMap (A, ξ)` equals
`(A, ξ)`. -/
theorem gMap_injective_on_preimage_W1 {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin m) (Fin n) K} {ξ : Fin n → K}
    (hrank : Matrix.rank A = n) (hW1 : alphaMap (A, ξ) ∈ openLocusW1 m n K)
    {A' : Matrix (Fin m) (Fin n) K} {ξ' : Fin n → K}
    (hg : gMap (A', ξ') = gMap (A, ξ)) :
    (A', ξ') = (A, ξ) := by
  have hbeta := betaMap_fiber_singleton_of_mem_W1 hW1 (alphaMap_mem_detVariety A' ξ') hg
  have hA : A' = A := congrArg Prod.fst hbeta
  subst hA
  have h01 : (A', ξ') ∈ sampleS0 m n K := hrank
  have h02 : (A', ξ) ∈ sampleS0 m n K := hrank
  exact alphaMap_bijOn_S0_S1.injOn h01 h02 hbeta

/-- Explicit nonemptiness witness for `openLocusW1 m n K ∩ sampleS1 m n K` (`0 < n`, `n + 1 ≤ m`)
over any field `K` of characteristic zero: taking `M = n + 2`, the matrix `A₀` with top `n × n`
block `Iₙ` and bottom entries `A₀ i j = M ^ ((i - n + 1) * (2 * n + 2) + j)` (`i ≥ n`), paired
with `ξ₀ j = M ^ j`, has `rank(A₀) = n` and `(A₀, A₀ *ᵥ ξ₀) ∈ openLocusW1 m n K ∩ sampleS1 m n K`.
-/
theorem exists_mem_openLocusW1_inter_sampleS1 {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    ∃ p ∈ openLocusW1 m n K ∩ sampleS1 m n K,
      ∀ q ∈ detVariety m n K, betaMap q = betaMap p → q = p := by
  classical
  let M : ℕ := n + 2
  have hM_gt : n < M := by omega
  have hM_pos : 0 < M := by omega
  have hM_gt_one : 1 < M := by omega
  let B : ℕ → ℕ := fun i ↦ (i - n + 1) * (2 * n + 2)
  let A₀Nat : Fin m → Fin n → ℕ := fun i j ↦
    if i.1 < n then (if i.1 = j.1 then 1 else 0) else M ^ (B i.1 + j.1)
  let ξ₀Nat : Fin n → ℕ := fun j ↦ M ^ j.1
  let y₀Nat : Fin m → ℕ := fun i ↦ ∑ j : Fin n, A₀Nat i j * ξ₀Nat j
  let A₀ : Matrix (Fin m) (Fin n) K := fun i j ↦ (A₀Nat i j : K)
  let ξ₀ : Fin n → K := fun j ↦ (ξ₀Nat j : K)
  let y₀ : Fin m → K := fun i ↦ (y₀Nat i : K)
  have hy₀_mul : A₀ *ᵥ ξ₀ = y₀ := by
    ext i
    simp [Matrix.mulVec, dotProduct, A₀, ξ₀, y₀, y₀Nat]
  have hrank : Matrix.rank A₀ = n := by
    let r : Fin n → Fin m := fun j ↦ ⟨j.1, by omega⟩
    have hsub : A₀.submatrix r id = 1 := by
      ext a b
      rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [A₀, A₀Nat, r]
      · have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
        simp [A₀, A₀Nat, r, hab, hne]
    have hdet : (A₀.submatrix r id).det ≠ 0 := by rw [hsub, Matrix.det_one]; exact one_ne_zero
    have hle1 : n ≤ Matrix.rank A₀ := by
      calc n = Matrix.rank (A₀.submatrix r id) := by
            rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
        _ ≤ Matrix.rank A₀ := Matrix.rank_submatrix_le A₀ r id
    exact le_antisymm (Matrix.rank_le_width A₀) hle1
  have hy₀_pos : ∀ i : Fin m, 1 ≤ y₀Nat i := by
    intro i
    by_cases hi : i.1 < n
    · have hj : (⟨i.1, hi⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (A₀Nat i j * ξ₀Nat j)) hj
      have hterm : A₀Nat i ⟨i.1, hi⟩ * ξ₀Nat ⟨i.1, hi⟩ = M ^ i.1 := by
        simp [A₀Nat, ξ₀Nat, hi]
      have h1 : 1 ≤ M ^ i.1 := Nat.one_le_pow _ _ hM_pos
      exact h1.trans (hterm ▸ hle)
    · have hj0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (A₀Nat i j * ξ₀Nat j)) hj0
      have hterm : A₀Nat i ⟨0, hn⟩ * ξ₀Nat ⟨0, hn⟩ = M ^ (B i.1) := by
        simp [A₀Nat, ξ₀Nat, hi]
      have h1 : 1 ≤ M ^ (B i.1) := Nat.one_le_pow _ _ hM_pos
      exact h1.trans (hterm ▸ hle)
  have hy₀_lt_of_lt : ∀ i : Fin m, (hi : i.1 < n) → y₀Nat i = M ^ i.1 := by
    intro i hi
    dsimp only [y₀Nat]
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp [A₀Nat, ξ₀Nat, hi]
    · intro j _ hj
      have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [A₀Nat, hi, hne]
    · simp
  have hy₀_ge_bounds : ∀ i : Fin m, ¬ i.1 < n →
      M ^ (B i.1) ≤ y₀Nat i ∧ y₀Nat i < M ^ (B i.1 + 2 * n) := by
    intro i hi
    refine ⟨?_, ?_⟩
    · have hj0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (A₀Nat i j * ξ₀Nat j)) hj0
      have hterm : A₀Nat i ⟨0, hn⟩ * ξ₀Nat ⟨0, hn⟩ = M ^ B i.1 := by
        simp [A₀Nat, ξ₀Nat, hi]
      exact hterm ▸ hle
    · have hsum_le : y₀Nat i ≤ ∑ _j : Fin n, M ^ (B i.1 + 2 * n - 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [A₀Nat, hi, ite_false, ξ₀Nat, ← pow_add]
        exact Nat.pow_le_pow_right hM_pos (by omega)
      have hconst : ∑ _j : Fin n, M ^ (B i.1 + 2 * n - 2) = n * M ^ (B i.1 + 2 * n - 2) := by
        simp [Finset.sum_const]
      calc y₀Nat i ≤ n * M ^ (B i.1 + 2 * n - 2) := hsum_le.trans_eq hconst
        _ < M * M ^ (B i.1 + 2 * n - 2) :=
            Nat.mul_lt_mul_of_pos_right hM_gt (Nat.pow_pos hM_pos)
        _ = M ^ (B i.1 + 2 * n - 2 + 1) := by rw [← pow_succ']
        _ ≤ M ^ (B i.1 + 2 * n) := Nat.pow_le_pow_right hM_pos (by omega)
  have hnot : (A₀, y₀) ∉ ⋃ τ ∈ ({τ : Equiv.Perm (Fin m) | τ ≠ 1}), permDetVariety K τ := by
    rw [Set.mem_iUnion₂]
    rintro ⟨τ, hτ_ne, hmem⟩
    rw [mem_permDetVariety_iff] at hmem
    have hS1 : (A₀, permuteVec τ⁻¹ y₀) ∈ sampleS1 m n K := ⟨hmem, hrank⟩
    obtain ⟨⟨A', z⟩, hS0, hα⟩ := alphaMap_bijOn_S0_S1.surjOn hS1
    obtain ⟨rfl, hmul_z⟩ := Prod.mk.inj hα
    let σ : Equiv.Perm (Fin m) := τ
    have h_eq : ∀ i : Fin m, (A₀ *ᵥ z) i = y₀ (σ i) := fun i ↦ by
      rw [hmul_z, permuteVec_apply, inv_inv]
    have hz_eq : ∀ j : Fin n, z j = y₀ (σ ⟨j.1, by omega⟩) := fun j ↦ by
      have hrow := h_eq ⟨j.1, by omega⟩
      have hA_row : (A₀ *ᵥ z) ⟨j.1, by omega⟩ = z j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp [A₀, A₀Nat, j.2]
        · intro k _ hk
          have hne : j.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
          simp [A₀, A₀Nat, j.2, hne]
        · simp
      rw [← hA_row, hrow]
    by_cases hfix : ∀ j : Fin n, (σ ⟨j.1, by omega⟩).1 < n
    · have hperm_top : ∀ r : Fin m, n ≤ r.1 → n ≤ (σ r).1 := by
        intro r hr
        by_contra hlt
        have hlt' : (σ r).1 < n := not_le.mp hlt
        let f : Fin n → Fin n := fun j ↦ ⟨(σ ⟨j.1, by omega⟩).1, hfix j⟩
        have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦ by
          have hval : (f j₁).1 = (f j₂).1 := congrArg Fin.val hj
          have hs : σ ⟨j₁.1, by omega⟩ = σ ⟨j₂.1, by omega⟩ := Fin.ext hval
          have hsub : (⟨j₁.1, by omega⟩ : Fin m) = ⟨j₂.1, by omega⟩ := σ.injective hs
          have hval2 : (⟨j₁.1, by omega⟩ : Fin m).1 = (⟨j₂.1, by omega⟩ : Fin m).1 :=
            congrArg Fin.val hsub
          exact Fin.ext hval2
        have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
        obtain ⟨j₀, hj₀⟩ := hf_surj ⟨(σ r).1, hlt'⟩
        have hval : (f j₀).1 = (⟨(σ r).1, hlt'⟩ : Fin n).1 := congrArg Fin.val hj₀
        have hs : σ ⟨j₀.1, by omega⟩ = σ r := Fin.ext hval
        have heq := σ.injective hs
        have : j₀.1 = r.1 := congrArg Fin.val heq
        omega
      by_cases hbot_fix : ∀ r : Fin m, n ≤ r.1 → σ r = r
      · let r₀ : Fin m := ⟨n, hmn⟩
        have hr₀_ge : n ≤ r₀.1 := le_rfl
        have hσr₀ : σ r₀ = r₀ := hbot_fix r₀ hr₀_ge
        have hrow_r₀ := h_eq r₀
        rw [hσr₀] at hrow_r₀
        have hsum_nat : ∑ j : Fin n, A₀Nat r₀ j * y₀Nat (σ ⟨j.1, by omega⟩) = y₀Nat r₀ := by
          apply Nat.cast_injective (R := K)
          push_cast
          simpa only [Matrix.mulVec, dotProduct, A₀, y₀, hz_eq] using hrow_r₀
        have hdiv_pow : ∀ j : Fin n,
            A₀Nat r₀ j * y₀Nat (σ ⟨j.1, by omega⟩) =
              M ^ B r₀.1 * M ^ (j.1 + (σ ⟨j.1, by omega⟩).1) := fun j ↦ by
          have hnot_lt : ¬ r₀.1 < n := not_lt.mpr hr₀_ge
          rw [hy₀_lt_of_lt _ (hfix j)]
          simp only [A₀Nat, hnot_lt, ite_false]
          rw [pow_add, pow_add, mul_assoc]
        have hrhs_pow : y₀Nat r₀ = M ^ B r₀.1 * ∑ j : Fin n, M ^ (2 * j.1) := by
          dsimp only [y₀Nat]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnot_lt : ¬ r₀.1 < n := not_lt.mpr hr₀_ge
          simp only [A₀Nat, hnot_lt, ite_false, ξ₀Nat]
          rw [← pow_add, ← pow_add]
          ring_nf
        have hsum_eq' : M ^ B r₀.1 * ∑ j : Fin n, M ^ (j.1 + (σ ⟨j.1, by omega⟩).1) =
            M ^ B r₀.1 * ∑ j : Fin n, M ^ (2 * j.1) := by
          rw [Finset.mul_sum, ← hrhs_pow, ← hsum_nat]
          refine Finset.sum_congr rfl fun j _ ↦ (hdiv_pow j).symm
        have hsum_red : ∑ j : Fin n, M ^ (j.1 + (σ ⟨j.1, by omega⟩).1) =
            ∑ j : Fin n, M ^ (2 * j.1) :=
          Nat.mul_left_cancel (Nat.pow_pos hM_pos) hsum_eq'
        let fMap₀ : Fin n → Fin n := fun j ↦ ⟨(σ ⟨j.1, by omega⟩).1, hfix j⟩
        let f : Equiv.Perm (Fin n) :=
          Equiv.ofBijective fMap₀
            (Finite.injective_iff_bijective.mp fun j₁ j₂ hj ↦ by
              have hval : (fMap₀ j₁).1 = (fMap₀ j₂).1 := congrArg Fin.val hj
              have hs : σ ⟨j₁.1, by omega⟩ = σ ⟨j₂.1, by omega⟩ := Fin.ext hval
              have hsub : (⟨j₁.1, by omega⟩ : Fin m) = ⟨j₂.1, by omega⟩ := σ.injective hs
              have hval2 : (⟨j₁.1, by omega⟩ : Fin m).1 = (⟨j₂.1, by omega⟩ : Fin m).1 :=
                congrArg Fin.val hsub
              exact Fin.ext hval2)
        have hf_ne : f ≠ 1 := by
          intro hf1
          apply hτ_ne
          ext i
          by_cases hi : i.1 < n
          · have hfi : f ⟨i.1, hi⟩ = (1 : Equiv.Perm (Fin n)) ⟨i.1, hi⟩ :=
              congrFun (congrArg DFunLike.coe hf1) ⟨i.1, hi⟩
            have hval : (f ⟨i.1, hi⟩).1 = ((1 : Equiv.Perm (Fin n)) ⟨i.1, hi⟩).1 :=
              congrArg Fin.val hfi
            simpa [f, fMap₀] using hval
          · have hri := hbot_fix i (not_lt.mp hi)
            exact congrArg Fin.val hri
        have hsum_f : ∑ j : Fin n, M ^ (j.1 + (f j).1) = ∑ j : Fin n, M ^ (2 * j.1) := by
          simpa [f, fMap₀] using hsum_red
        have hfix_down : ∀ k : ℕ, (hk : k < n) →
            (∀ j : Fin n, k < j.1 → f j = j) → f ⟨k, hk⟩ = ⟨k, hk⟩ := by
          intro k hk hgt
          by_contra hfk_ne
          have hlt_fk : (f ⟨k, hk⟩).1 < k := by
            have hle_k : (f ⟨k, hk⟩).1 ≤ k := by
              by_contra hgt_k
              have hgt' : k < (f ⟨k, hk⟩).1 := not_le.mp hgt_k
              have hfix_img := hgt (f ⟨k, hk⟩) hgt'
              have : (⟨k, hk⟩ : Fin n) = f ⟨k, hk⟩ := f.injective hfix_img.symm
              exact hfk_ne this.symm
            exact lt_of_le_of_ne hle_k fun h ↦ hfk_ne (Fin.ext h)
          have hmaps : ∀ j : Fin n, j.1 ≤ k → (f j).1 ≤ k := fun j hj ↦ by
            by_contra hgt_k
            have hgt' : k < (f j).1 := not_le.mp hgt_k
            have hfix_img := hgt (f j) hgt'
            have : j = f j := f.injective hfix_img.symm
            have : (f j).1 = j.1 := congrArg Fin.val this.symm
            omega
          have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j.1),
              M ^ (j.1 + (f j).1) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j.1), M ^ (2 * j.1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hgt j (Finset.mem_filter.mp hj).2, two_mul]
          have hhead : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k),
              M ^ (j.1 + (f j).1) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k), M ^ (2 * j.1) := by
            have hsplit : ∀ g : Fin n → ℕ,
                ∑ j : Fin n, g j =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k), g j +
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j.1), g j := fun g ↦ by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 ≤ k)]
              congr 2; ext j; simp [not_le]
            have h1 := hsum_f
            rw [hsplit (fun j ↦ M ^ (j.1 + (f j).1)), hsplit (fun j ↦ M ^ (2 * j.1)),
              htail] at h1
            exact Nat.add_right_cancel h1
          have hle_exp : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k),
              j.1 + (f j).1 ≤ 2 * k - 1 := by
            intro j hj
            have hjk : j.1 ≤ k := (Finset.mem_filter.mp hj).2
            rcases eq_or_lt_of_le hjk with hjk_eq | hjk_lt
            · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk_eq
              rw [hjeq]; omega
            · have := hmaps j hjk; omega
          have hlhs_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k),
              M ^ (j.1 + (f j).1) ≤ (k + 1) * M ^ (2 * k - 1) := by
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k), M ^ (j.1 + (f j).1)
                ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k), M ^ (2 * k - 1) :=
                  Finset.sum_le_sum fun j hj ↦ Nat.pow_le_pow_right hM_pos (hle_exp j hj)
              _ = (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)).card * M ^ (2 * k - 1) :=
                  Finset.sum_const _
              _ ≤ (k + 1) * M ^ (2 * k - 1) := by
                  refine Nat.mul_le_mul_right _ ?_
                  have hsub : (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)).image Fin.val ⊆
                      Finset.range (k + 1) := by
                    intro x hx
                    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
                  calc (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)).card
                      = ((Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)).image Fin.val).card :=
                        (Finset.card_image_of_injective _ Fin.val_injective).symm
                    _ ≤ (Finset.range (k + 1)).card := Finset.card_le_card hsub
                    _ = k + 1 := Finset.card_range (k + 1)
          have hrhs_ge : M ^ (2 * k) ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k), M ^ (2 * j.1) := by
            have hk_mem : (⟨k, hk⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
            exact Finset.single_le_sum (f := fun j : Fin n ↦ M ^ (2 * j.1))
              (fun j _ ↦ Nat.zero_le _) hk_mem
          have hk_pos : 1 ≤ k := by omega
          have hlt_pow : (k + 1) * M ^ (2 * k - 1) < M ^ (2 * k) := by
            have hpow_eq : M ^ (2 * k) = M * M ^ (2 * k - 1) := by
              rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
            rw [hpow_eq]
            exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hM_pos)
          omega
        have hall_fix : ∀ d : ℕ, ∀ j : Fin n, n ≤ j.1 + d → f j = j := by
          intro d
          induction d with
          | zero => intro j hj; omega
          | succ d ih =>
            intro j hj
            by_cases hgt : n ≤ j.1 + d
            · exact ih j hgt
            · have hjeq : j.1 + d + 1 = n := by omega
              have hj_eq : j = ⟨j.1, j.2⟩ := rfl
              rw [hj_eq]
              refine hfix_down j.1 j.2 fun j' hj' ↦ ih j' (by omega)
        apply hf_ne
        ext j
        exact congrArg Fin.val (hall_fix n j (by omega))
      · push Not at hbot_fix
        obtain ⟨r, hr_ge, hr_ne⟩ := hbot_fix
        have hσr_ge : n ≤ (σ r).1 := hperm_top r hr_ge
        have hrow_r := h_eq r
        have hsum_nat : ∑ j : Fin n, A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩) = y₀Nat (σ r) := by
          apply Nat.cast_injective (R := K)
          push_cast
          simpa only [Matrix.mulVec, dotProduct, A₀, y₀, hz_eq] using hrow_r
        have hnot_lt_r : ¬ r.1 < n := not_lt.mpr hr_ge
        have hnot_lt_σr : ¬ (σ r).1 < n := not_lt.mpr hσr_ge
        have hlhs_ge : M ^ B r.1 ≤ ∑ j : Fin n, A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩) := by
          have hj0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
          have hle := Finset.single_le_sum
            (fun j _ ↦ Nat.zero_le (A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩))) hj0
          have hpos := hy₀_pos (σ ⟨0, by omega⟩)
          have h1 : M ^ B r.1 ≤ A₀Nat r ⟨0, hn⟩ * y₀Nat (σ ⟨0, by omega⟩) := by
            simp only [A₀Nat, hnot_lt_r, ite_false, add_zero]
            exact Nat.le_mul_of_pos_right _ hpos
          exact h1.trans hle
        have hlhs_lt : ∑ j : Fin n, A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩) <
            M ^ (B r.1 + 2 * n) := by
          have hsum_le : ∑ j : Fin n, A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩) ≤
              ∑ _j : Fin n, M ^ (B r.1 + 2 * n - 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [hy₀_lt_of_lt _ (hfix j)]
            simp only [A₀Nat, hnot_lt_r, ite_false, ← pow_add]
            exact Nat.pow_le_pow_right hM_pos (by have := (hfix j); omega)
          have hconst : ∑ _j : Fin n, M ^ (B r.1 + 2 * n - 2) =
              n * M ^ (B r.1 + 2 * n - 2) := by simp [Finset.sum_const]
          calc ∑ j : Fin n, A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩)
              ≤ n * M ^ (B r.1 + 2 * n - 2) := hsum_le.trans_eq hconst
            _ < M * M ^ (B r.1 + 2 * n - 2) :=
                Nat.mul_lt_mul_of_pos_right hM_gt (Nat.pow_pos hM_pos)
            _ = M ^ (B r.1 + 2 * n - 2 + 1) := by rw [← pow_succ']
            _ ≤ M ^ (B r.1 + 2 * n) := Nat.pow_le_pow_right hM_pos (by omega)
        obtain ⟨hrhs_ge, hrhs_lt⟩ := hy₀_ge_bounds (σ r) hnot_lt_σr
        have hval_ne : r.1 ≠ (σ r).1 := fun h ↦ hr_ne (Fin.ext h).symm
        rcases lt_or_gt_of_ne hval_ne with hlt_r | hgt_r
        · have hB_le : B r.1 + 2 * n ≤ B (σ r).1 := by
            have hdiff : 1 ≤ (σ r).1 - r.1 := by omega
            have hstep : (σ r).1 - n + 1 = (r.1 - n + 1) + ((σ r).1 - r.1) := by omega
            dsimp only [B]
            rw [hstep, add_mul]
            nlinarith
          have : M ^ (B r.1 + 2 * n) ≤ M ^ B (σ r).1 := Nat.pow_le_pow_right hM_pos hB_le
          omega
        · have hB_le : B (σ r).1 + 2 * n ≤ B r.1 := by
            have hdiff : 1 ≤ r.1 - (σ r).1 := by omega
            have hstep : r.1 - n + 1 = ((σ r).1 - n + 1) + (r.1 - (σ r).1) := by omega
            dsimp only [B]
            rw [hstep, add_mul]
            nlinarith
          have : M ^ (B (σ r).1 + 2 * n) ≤ M ^ B r.1 := Nat.pow_le_pow_right hM_pos hB_le
          omega
    · push Not at hfix
      obtain ⟨j₀, hj₀⟩ := hfix
      have hbot : ∃ r : Fin m, n ≤ r.1 ∧ (σ r).1 < n := by
        by_contra hall
        push Not at hall
        let g_bot : {r : Fin m // n ≤ r.1} → {r : Fin m // n ≤ r.1} :=
          fun r ↦ ⟨σ r.1, hall r.1 r.2⟩
        have hg_inj : Function.Injective g_bot := fun r₁ r₂ h ↦
          Subtype.ext (σ.injective (congrArg Subtype.val h))
        have hg_surj : Function.Surjective g_bot := Finite.injective_iff_surjective.mp hg_inj
        obtain ⟨r, hr⟩ := hg_surj ⟨σ ⟨j₀.1, by omega⟩, hj₀⟩
        have heq : σ r.1 = σ ⟨j₀.1, by omega⟩ := congrArg Subtype.val hr
        have hval_eq : r.1.1 = j₀.1 := congrArg Fin.val (σ.injective heq)
        have hr2 := r.2
        have hj2 := j₀.2
        omega
      obtain ⟨r, hr_ge, hr_lt⟩ := hbot
      have hrow_r := h_eq r
      have hsum_nat : ∑ j : Fin n, A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩) = y₀Nat (σ r) := by
        apply Nat.cast_injective (R := K)
        push_cast
        simpa only [Matrix.mulVec, dotProduct, A₀, y₀, hz_eq] using hrow_r
      have hnot_lt_r : ¬ r.1 < n := not_lt.mpr hr_ge
      have hlhs_ge : M ^ (2 * n + 2) ≤ ∑ j : Fin n, A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩) := by
        have hj0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
        have hle := Finset.single_le_sum
          (fun j _ ↦ Nat.zero_le (A₀Nat r j * y₀Nat (σ ⟨j.1, by omega⟩))) hj0
        have hpos := hy₀_pos (σ ⟨0, by omega⟩)
        have hB_ge : 2 * n + 2 ≤ B r.1 := by
          dsimp only [B]
          exact Nat.le_mul_of_pos_left _ (by omega)
        have h1 : M ^ (2 * n + 2) ≤ M ^ B r.1 := Nat.pow_le_pow_right hM_pos hB_ge
        have h2 : M ^ B r.1 ≤ A₀Nat r ⟨0, hn⟩ * y₀Nat (σ ⟨0, by omega⟩) := by
          simp only [A₀Nat, hnot_lt_r, ite_false, add_zero]
          exact Nat.le_mul_of_pos_right _ hpos
        exact h1.trans (h2.trans hle)
      rw [hy₀_lt_of_lt _ hr_lt] at hsum_nat
      have hrhs_lt : M ^ (σ r).1 < M ^ (2 * n + 2) :=
        Nat.pow_lt_pow_right hM_gt_one (by omega)
      omega
  have hW1 : (A₀, y₀) ∈ openLocusW1 m n K :=
    ⟨hy₀_mul ▸ alphaMap_mem_detVariety A₀ ξ₀, hnot⟩
  have hS1 : (A₀, y₀) ∈ sampleS1 m n K := ⟨hW1.1, hrank⟩
  refine ⟨(A₀, y₀), ⟨hW1, hS1⟩, fun q hdet hbeta ↦
    betaMap_fiber_singleton_of_mem_W1 hW1 hdet hbeta⟩

/-- Open-locus birationality of `g(A, ξ) = (A, p₁(Aξ), ..., pₘ(Aξ))` for `m > n > 0` over a
characteristic-zero field `K`: the open locus `α⁻¹(W₁ ∩ S₁)` is nonempty, and on it
`gMap (A', ξ') = gMap (A, ξ)` forces `(A', ξ') = (A, ξ)`. -/
theorem gMap_birational_open_locus {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    (∃ (A₀ : Matrix (Fin m) (Fin n) K) (ξ₀ : Fin n → K),
      Matrix.rank A₀ = n ∧ alphaMap (A₀, ξ₀) ∈ openLocusW1 m n K) ∧
      ∀ (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K),
        Matrix.rank A = n → alphaMap (A, ξ) ∈ openLocusW1 m n K →
        ∀ (A' : Matrix (Fin m) (Fin n) K) (ξ' : Fin n → K),
          gMap (A', ξ') = gMap (A, ξ) → (A', ξ') = (A, ξ) := by
  obtain ⟨⟨A₀, η₀⟩, ⟨hW1, hdet, hrank⟩, _⟩ :=
    exists_mem_openLocusW1_inter_sampleS1 hn hmn K
  obtain ⟨⟨A₁, ξ₁⟩, hS0, hα⟩ := alphaMap_bijOn_S0_S1.surjOn ⟨hdet, hrank⟩
  refine ⟨⟨A₁, ξ₁, hS0, hα.symm ▸ hW1⟩, fun A ξ hr hW A' ξ' hg ↦
    gMap_injective_on_preimage_W1 hr hW hg⟩

/-- Bijection of `gMap` from `{p ∈ sampleS0 m n K | alphaMap p ∈ openLocusW1 m n K}` onto its
image over any characteristic-zero field `K`. -/
theorem gMap_bijOn_open_locus {m n : ℕ} (K : Type*) [Field K] [CharZero K] :
    let U : Set (Matrix (Fin m) (Fin n) K × (Fin n → K)) :=
      {p ∈ sampleS0 m n K | alphaMap p ∈ openLocusW1 m n K}
    Set.BijOn gMap U (gMap '' U) := by
  intro U
  refine ⟨Set.mapsTo_image gMap U, ?_, Set.surjOn_image gMap U⟩
  rintro ⟨A₁, ξ₁⟩ ⟨hS0₁, hW₁⟩ ⟨A₂, ξ₂⟩ _ h_eq
  exact (gMap_injective_on_preimage_W1 hS0₁ hW₁ h_eq.symm).symm

/-- Determinantal ideal characterization: `(A, y) ∈ detVariety m n K` if and only if the
augmented matrix `(A | y)` lies in the zero locus of Mathlib's `(n + 1) × (n + 1)`
`MvPolynomial.determinantalIdeal`. -/
theorem mem_detVariety_iff_zeroLocus_determinantalIdeal {m n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin m) (Fin n) K} {y : Fin m → K} :
    (A, y) ∈ detVariety m n K ↔
      (fun ij : Fin m × Fin (n + 1) ↦ augMatrix A y ij.1 ij.2) ∈
        MvPolynomial.zeroLocus K
          (MvPolynomial.determinantalIdeal K (Fin m) (Fin (n + 1)) (Fin (n + 1))) := by
  rw [mem_detVariety_iff, MvPolynomial.mem_zeroLocus_iff]
  let x : Fin m × Fin (n + 1) → K := fun ij ↦ augMatrix A y ij.1 ij.2
  have hle : (∀ p ∈ MvPolynomial.determinantalIdeal K (Fin m) (Fin (n + 1)) (Fin (n + 1)),
        MvPolynomial.aeval x p = 0) ↔
      MvPolynomial.determinantalIdeal K (Fin m) (Fin (n + 1)) (Fin (n + 1)) ≤
        RingHom.ker (MvPolynomial.aeval x).toRingHom := Iff.rfl
  rw [hle, MvPolynomial.determinantalIdeal_le_iff]
  constructor
  · intro h row col
    change MvPolynomial.aeval x (Matrix.mvPolynomialMinor K row col) = 0
    rw [Matrix.aeval_mvPolynomialMinor (R := K) (A := augMatrix A y)]
    by_cases hinj : Function.Injective col
    · let e : Equiv.Perm (Fin (n + 1)) :=
        Equiv.ofBijective col (Finite.injective_iff_bijective.mp hinj)
      have hsub : (augMatrix A y).submatrix row col =
          (((augMatrix A y).submatrix row id)ᵀ.submatrix e id)ᵀ := by
        ext a b; rfl
      rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose, h row, mul_zero]
    · have hex : ∃ a b : Fin (n + 1), col a = col b ∧ a ≠ b := by
        by_contra hno
        apply hinj
        intro a b hab
        by_contra hne
        exact hno ⟨a, b, hab, hne⟩
      obtain ⟨a, b, hab, hne⟩ := hex
      exact Matrix.det_zero_of_column_eq hne fun i ↦ by simp [Matrix.submatrix_apply, hab]
  · intro h r
    have hr := h r id
    change MvPolynomial.aeval x (Matrix.mvPolynomialMinor K r id) = 0 at hr
    rwa [Matrix.aeval_mvPolynomialMinor (R := K) (A := augMatrix A y)] at hr

/-- Flattening equivalence
`(Matrix (Fin m) (Fin n) K × (Fin m → K)) ≃ ((Fin m × Fin n) ⊕ Fin m → K)`
identifying pairs `(A, y)` with coordinate tuples for Zariski-closure statements. -/
def prodArrowEquiv (m n : ℕ) (K : Type*) :
    (Matrix (Fin m) (Fin n) K × (Fin m → K)) ≃ ((Fin m × Fin n) ⊕ Fin m → K) where
  toFun p := Sum.elim (fun ij : Fin m × Fin n ↦ p.1 ij.1 ij.2) p.2
  invFun v := (Matrix.of fun i j ↦ v (.inl (i, j)), fun i ↦ v (.inr i))
  left_inv p := by ext <;> simp
  right_inv v := by
    ext x
    rcases x with ⟨i, j⟩ | i <;> rfl

@[simp] lemma prodArrowEquiv_apply_inl {m n : ℕ} {K : Type*}
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) (ij : Fin m × Fin n) :
    prodArrowEquiv m n K p (.inl ij) = p.1 ij.1 ij.2 := rfl

@[simp] lemma prodArrowEquiv_apply_inr {m n : ℕ} {K : Type*}
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) (i : Fin m) :
    prodArrowEquiv m n K p (.inr i) = p.2 i := rfl

private lemma zeroLocus_mul_eq_union {σ : Type*} {K : Type*} [Field K]
    (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.zeroLocus K (I * J) = MvPolynomial.zeroLocus K I ∪ MvPolynomial.zeroLocus K J := by
  ext x
  simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_union]
  constructor
  · intro hx
    by_cases hI : ∀ p ∈ I, MvPolynomial.aeval x p = 0
    · exact Or.inl hI
    · right
      push Not at hI
      obtain ⟨p, hpI, hp0⟩ := hI
      intro q hqJ
      have hmul := hx (p * q) (Ideal.mul_mem_mul hpI hqJ)
      rw [map_mul] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hp0
  · rintro (hI | hJ) r hr
    · exact hI r (Ideal.mul_le_left hr)
    · exact hJ r (Ideal.mul_le_right hr)

private lemma zariskiClosure_isClosed_permDetVariety_set {m n : ℕ} (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin m)) :
    ∃ I : Ideal (MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K),
      prodArrowEquiv m n K '' permDetVariety K σ = MvPolynomial.zeroLocus K I := by
  let gen : (Fin (n + 1) → Fin m) → MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K := fun r ↦
    (Matrix.of fun (a c : Fin (n + 1)) ↦
      Fin.lastCases (MvPolynomial.X (.inr (σ (r a))))
        (fun j ↦ MvPolynomial.X (.inl (r a, j))) c).det
  refine ⟨Ideal.span (Set.range gen), Set.ext fun v ↦ ?_⟩
  have hz : v ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range gen)) ↔
      ∀ r : Fin (n + 1) → Fin m, MvPolynomial.aeval v (gen r) = 0 := by
    rw [MvPolynomial.zeroLocus_span]
    exact Set.forall_mem_range
  rw [hz]
  have heq : v ∈ prodArrowEquiv m n K '' permDetVariety K σ ↔
      (prodArrowEquiv m n K).symm v ∈ permDetVariety K σ := by
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa using hp
    · intro hp; exact ⟨(prodArrowEquiv m n K).symm v, hp, (prodArrowEquiv m n K).apply_symm_apply v⟩
  rw [heq]
  rcases hv : (prodArrowEquiv m n K).symm v with ⟨A, y⟩
  have hv' : v = prodArrowEquiv m n K (A, y) := by
    rw [← hv, (prodArrowEquiv m n K).apply_symm_apply]
  subst hv'
  rw [mem_permDetVariety_iff_minor]
  refine forall_congr' fun r ↦ ?_
  have hdet : MvPolynomial.aeval (prodArrowEquiv m n K (A, y)) (gen r) =
      ((augMatrix A (fun i ↦ y (σ i))).submatrix r id).det := by
    dsimp only [gen]
    rw [AlgHom.map_det]
    congr 1
    ext a c
    refine Fin.lastCases ?_ ?_ c <;> simp [augMatrix]
  rw [hdet]

/-- `detVariety m n K` is Zariski-closed in `K^{m×n} × K^m`. -/
theorem zariskiClosure_isClosed_detVariety {m n : ℕ} (K : Type*) [Field K] :
    (MvPolynomial.zariskiClosure K).IsClosed (prodArrowEquiv m n K '' detVariety m n K) := by
  obtain ⟨I, hI⟩ := zariskiClosure_isClosed_permDetVariety_set (m := m) (n := n) K 1
  have h1 : permDetVariety (m := m) (n := n) K 1 = detVariety m n K := by
    ext ⟨A, y⟩
    simp [mem_permDetVariety_iff]
  rw [h1] at hI
  rw [MvPolynomial.zariskiClosure_isClosed_iff]
  exact ⟨I, hI.symm⟩

/-- Every permuted component `permDetVariety K σ` is Zariski-closed. -/
theorem zariskiClosure_isClosed_permDetVariety {m n : ℕ} (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin m)) :
    (MvPolynomial.zariskiClosure K).IsClosed (prodArrowEquiv m n K '' permDetVariety K σ) := by
  obtain ⟨I, hI⟩ := zariskiClosure_isClosed_permDetVariety_set (m := m) (n := n) K σ
  rw [MvPolynomial.zariskiClosure_isClosed_iff]
  exact ⟨I, hI.symm⟩

/-- The `Σ_m`-equivariant union `unionDetVariety m n K` is Zariski-closed. -/
theorem zariskiClosure_isClosed_unionDetVariety {m n : ℕ} (K : Type*) [Field K] :
    (MvPolynomial.zariskiClosure K).IsClosed
      (prodArrowEquiv m n K '' unionDetVariety m n K) := by
  classical
  have hfin : ∀ s : Finset (Equiv.Perm (Fin m)),
      ∃ I : Ideal (MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K),
        prodArrowEquiv m n K '' (⋃ σ ∈ s, permDetVariety K σ) = MvPolynomial.zeroLocus K I := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊤, ?_⟩
      simp [MvPolynomial.zeroLocus_top]
    | @insert σ s _ ih =>
      obtain ⟨Iσ, hIσ⟩ := zariskiClosure_isClosed_permDetVariety_set (m := m) (n := n) K σ
      obtain ⟨Is, hIs⟩ := ih
      refine ⟨Iσ * Is, ?_⟩
      rw [zeroLocus_mul_eq_union, ← hIσ, ← hIs, ← Set.image_union]
      congr 1
      ext p
      simp [Finset.mem_insert]
  obtain ⟨I, hI⟩ := hfin Finset.univ
  have hunion : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), permDetVariety K σ) =
      unionDetVariety m n K := by
    ext p; simp [unionDetVariety]
  rw [hunion] at hI
  rw [MvPolynomial.zariskiClosure_isClosed_iff]
  exact ⟨I, hI.symm⟩

/-- Over a characteristic-zero field `K`, two pairs have equal `betaMap` images if and only if
they lie in the same `Equiv.Perm (Fin m)` fiber orbit. -/
theorem betaMap_eq_iff_exists_permFiber {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A A' : Matrix (Fin m) (Fin n) K} {η ζ : Fin m → K} :
    betaMap (A', ζ) = betaMap (A, η) ↔
      ∃ π : Equiv.Perm (Fin m), (A', ζ) = permFiber π (A, η) := by
  constructor
  · intro hbeta
    have hA : A' = A := congrArg Prod.fst hbeta
    subst hA
    have hpsum : ∀ k ≤ m, ∑ i : Fin m, ζ i ^ k = ∑ i : Fin m, η i ^ k := by
      intro k hk
      rcases k with _ | k
      · simp
      · have hfk := congrFun (congrArg Prod.snd hbeta) ⟨k, hk⟩
        simpa [betaMap] using hfk
    obtain ⟨π, hπ⟩ := exists_perm_of_psum_eq hpsum
    refine ⟨π, Prod.ext rfl (funext fun i ↦ ?_)⟩
    simp only [permFiber, permuteVec_apply]
    simpa using (hπ (π⁻¹ i)).symm
  · rintro ⟨π, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    ext1
    · rfl
    · funext k
      simp only [betaMap_apply, permuteVec_apply]
      exact Equiv.sum_comp π⁻¹ (fun i ↦ η i ^ (k.1 + 1))

/-- Exact fiber preimage identity `β⁻¹(β(W₁)) ∩ D_{n+1}(A | y) = W₁`. -/
theorem preimage_image_betaMap_inter_detVariety {m n : ℕ} (K : Type*) [Field K] [CharZero K] :
    (betaMap ⁻¹' (betaMap '' openLocusW1 m n K)) ∩ detVariety m n K = openLocusW1 m n K := by
  ext ⟨A', ζ⟩
  constructor
  · rintro ⟨⟨⟨A, η⟩, hW1, hbeta⟩, hdet⟩
    rw [betaMap_fiber_singleton_of_mem_W1 hW1 hdet hbeta.symm]
    exact hW1
  · intro hW1
    exact ⟨⟨(A', ζ), hW1, rfl⟩, hW1.1⟩

/-- Bijection `β|_{W₁} : W₁ → β(W₁)` over any characteristic-zero field `K`. -/
theorem betaMap_bijOn_W1 {m n : ℕ} (K : Type*) [Field K] [CharZero K] :
    Set.BijOn betaMap (openLocusW1 m n K) (betaMap '' openLocusW1 m n K) := by
  refine ⟨Set.mapsTo_image betaMap _, ?_, Set.surjOn_image betaMap _⟩
  rintro ⟨A₁, η₁⟩ h₁ ⟨A₂, η₂⟩ h₂ h_eq
  exact betaMap_fiber_singleton_of_mem_W1 h₂ h₁.1 h_eq

/-- Equivariant description `σ(W₁) = σ(D_{n+1}(A | y)) \ ⋃_{τ ≠ σ} τ(D_{n+1}(A | y))`. -/
theorem permFiber_image_openLocusW1_eq {m n : ℕ} (K : Type*) [CommRing K]
    (σ : Equiv.Perm (Fin m)) :
    permFiber σ '' openLocusW1 m n K =
      permDetVariety K σ \ ⋃ τ ∈ ({τ : Equiv.Perm (Fin m) | τ ≠ σ}), permDetVariety K τ := by
  ext ⟨A, y⟩
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_iUnion, mem_openLocusW1_iff,
    mem_permDetVariety_iff, not_exists]
  constructor
  · rintro ⟨⟨A', η'⟩, ⟨hdet, hnot⟩, hfib⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfib
    refine ⟨by simpa [← permuteVec_mul] using hdet, fun τ hτ hmem ↦ ?_⟩
    have hτ' : σ⁻¹ * τ ≠ 1 := fun h1 ↦ hτ (by
      have := congrArg (σ * ·) h1
      simpa [mul_assoc] using this)
    have hmem' : (A', η') ∈ permDetVariety K (σ⁻¹ * τ) := by
      rw [mem_permDetVariety_iff, _root_.mul_inv_rev, inv_inv, permuteVec_mul]
      simpa [← permuteVec_mul] using hmem
    exact hnot (σ⁻¹ * τ) hτ' hmem'
  · rintro ⟨hdet, hnot⟩
    refine ⟨(A, permuteVec σ⁻¹ y), ⟨hdet, fun τ hτ hmem ↦ ?_⟩, ?_⟩
    · have hτ' : σ * τ ≠ σ := fun h1 ↦ hτ (by
        have := congrArg (σ⁻¹ * ·) h1
        simpa [mul_assoc] using this)
      apply hnot (σ * τ) hτ'
      rw [_root_.mul_inv_rev, permuteVec_mul]
      exact (mem_permDetVariety_iff τ).mp hmem
    · simp [permFiber, ← permuteVec_mul]

/-- `sampleS m n K` is contained in `unionDetVariety m n K`. -/
theorem sampleS_subset_unionDetVariety {m n : ℕ} (K : Type*) [Field K] :
    sampleS m n K ⊆ unionDetVariety m n K := by
  intro p hp
  rw [mem_sampleS_iff] at hp
  obtain ⟨σ, hq⟩ := hp
  exact mem_unionDetVariety_iff.mpr ⟨σ, (mem_permDetVariety_iff σ).mpr hq.1⟩

/-- `openLocusW m n K` is contained in `unionDetVariety m n K`. -/
theorem openLocusW_subset_unionDetVariety {m n : ℕ} (K : Type*) [CommRing K] :
    openLocusW m n K ⊆ unionDetVariety m n K := by
  intro p hp
  rw [mem_openLocusW_iff] at hp
  obtain ⟨σ, hq⟩ := hp
  exact mem_unionDetVariety_iff.mpr ⟨σ, (mem_permDetVariety_iff σ).mpr hq.1⟩

/-- `sampleS m n K ∩ openLocusW m n K` is nonempty whenever `0 < n`, `n + 1 ≤ m`, and
`CharZero K`. -/
theorem exists_mem_sampleS_inter_openLocusW {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    (sampleS m n K ∩ openLocusW m n K).Nonempty := by
  obtain ⟨p, ⟨hW1, hS1⟩, _⟩ := exists_mem_openLocusW1_inter_sampleS1 hn hmn K
  refine ⟨p, ?_, ?_⟩
  · exact mem_sampleS_iff.mpr ⟨1, by simpa using hS1⟩
  · exact mem_openLocusW_iff.mpr ⟨1, by simpa using hW1⟩

/-- The `m!` permuted determinantal components `permDetVariety K σ` are pairwise incomparable for
`0 < n`, `n + 1 ≤ m`, and `CharZero K`. -/
theorem permDetVariety_subset_iff {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] {σ τ : Equiv.Perm (Fin m)} :
    permDetVariety (m := m) (n := n) K σ ⊆ permDetVariety K τ ↔ σ = τ := by
  refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ Set.Subset.rfl⟩
  by_contra hne
  obtain ⟨⟨A₀, y₀⟩, ⟨hW1, _⟩, _⟩ := exists_mem_openLocusW1_inter_sampleS1 hn hmn K
  have hmem_σ : permFiber σ (A₀, y₀) ∈ permFiber σ '' openLocusW1 m n K := ⟨(A₀, y₀), hW1, rfl⟩
  rw [permFiber_image_openLocusW1_eq] at hmem_σ
  exact hmem_σ.2 (Set.mem_biUnion (Ne.symm hne) (hsub hmem_σ.1))

/-- Every point `p ∈ openLocusW m n K` belongs to a unique component `permDetVariety K σ`. -/
theorem unique_component_of_mem_openLocusW {m n : ℕ} {K : Type*} [CommRing K]
    {p : Matrix (Fin m) (Fin n) K × (Fin m → K)} (hp : p ∈ openLocusW m n K) :
    ∃! σ : Equiv.Perm (Fin m), p ∈ permDetVariety K σ := by
  rcases hp with ⟨_, ⟨σ, rfl⟩, ⟨q, hq, rfl⟩⟩
  have hmem : permFiber σ q ∈ permFiber σ '' openLocusW1 m n K := ⟨q, hq, rfl⟩
  rw [permFiber_image_openLocusW1_eq] at hmem
  refine ⟨σ, hmem.1, fun τ hτ ↦ ?_⟩
  by_contra hne
  exact hmem.2 (Set.mem_biUnion hne hτ)

/-- On `openLocusW m n K ∩ {Matrix.rank A = n}` over a characteristic-zero field `K`, there
exists a unique vector `ξ` solving both the unlabeled sensing problem `IsUSPSolution A y ξ` and
the `m`-equation power-sum system `IsPowerSumSolution A y m`. -/
theorem isPowerSumSolution_m_iff_of_mem_openLocusW {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin m) (Fin n) K} {y : Fin m → K}
    (hW : (A, y) ∈ openLocusW m n K) (hrank : Matrix.rank A = n) :
    ∃! ξ : Fin n → K, IsUSPSolution A y ξ ∧
      ∀ x : Fin n → K, IsPowerSumSolution A y m x ↔ x = ξ := by
  rcases mem_openLocusW_iff.mp hW with ⟨σ, hW1⟩
  dsimp only at hW1
  have hS1 : (A, permuteVec σ⁻¹ y) ∈ sampleS1 m n K := ⟨hW1.1, hrank⟩
  obtain ⟨⟨A₀, ξ⟩, hS0, hα⟩ := alphaMap_bijOn_S0_S1.surjOn hS1
  obtain ⟨rfl, hmul⟩ := Prod.mk.inj hα
  have husp : IsUSPSolution A₀ y ξ := ⟨σ⁻¹, hmul⟩
  have hQ : ∀ x : Fin n → K, IsPowerSumSolution A₀ y m x ↔ x = ξ := by
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ isPowerSumSolution_of_isUSPSolution husp m⟩
    have hbeta : betaMap (A₀, A₀ *ᵥ x) = betaMap (A₀, permuteVec σ⁻¹ y) := by
      ext1
      · rfl
      · funext k
        simp only [betaMap_apply]
        have hkx := (isPowerSumSolution_iff A₀ y m x).mp hx (k.1 + 1) (Nat.succ_pos k.1) k.2
        rw [hkx]
        simpa [eval_powerSumPoly] using
          (eval_powerSumPoly_permuteVec (R := K) σ⁻¹ y (k.1 + 1)).symm
    have hpair := betaMap_fiber_singleton_of_mem_W1 hW1 (alphaMap_mem_detVariety A₀ x) hbeta
    have hmul_eq : alphaMap (A₀, x) = alphaMap (A₀, ξ) :=
      Prod.ext rfl ((congrArg Prod.snd hpair).trans hmul.symm)
    exact congrArg Prod.snd (alphaMap_bijOn_S0_S1.injOn (by exact hrank) hS0 hmul_eq)
  refine ⟨ξ, ⟨husp, hQ⟩, fun ξ' ⟨_, hQ'⟩ ↦ ?_⟩
  exact (hQ ξ').mp ((hQ' ξ').mpr rfl)

end DeterminantalGeometry

end Papers.arxiv_2405_16407
