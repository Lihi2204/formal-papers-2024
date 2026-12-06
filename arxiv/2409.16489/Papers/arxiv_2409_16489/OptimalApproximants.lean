module

/-
Source paper attribution (adapted work):
This file is an AI-generated Lean 4 formalization adapted from "Forward Operator Monoids"
by Christopher Felder, arXiv:2409.16489 (v1), https://arxiv.org/abs/2409.16489.
Copyright (c) 2024 Christopher Felder. Source paper licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/; legal code:
https://creativecommons.org/licenses/by/4.0/legalcode, including the Section 5 disclaimer of
warranties). Modifications: translated and adapted into Lean 4 definitions and machine-checked
proofs; no endorsement by the author is implied. See README.md.
-/

public import Papers.arxiv_2409_16489.ForwardMonoid

/-!
# Least Squares and Optimal Approximants for Forward Operator Monoids

Least-squares approximation theory, normal equations, and aleph-vector characterizations of
cyclicity and innerness for forward operator monoids on complex Hilbert spaces, formalizing
Section 4 (`\label{least-squares}`) of C. Felder, *Forward Operator Monoids*
(`arXiv:2409.16489v1`).

Note on inner-product conventions: the source paper's inner product
$\langle x, y \rangle_{\mathcal{H}}$ is linear in the first slot and conjugate-linear in the second
slot, corresponding to `⟪y, x⟫_ℂ` in Mathlib's conjugate-first, linear-second convention.
Accordingly, $c_{n_0}^{(N)} \langle h, u \rangle$ translates directly to `c N n₀ * ⟪u, h⟫_ℂ`.

## Main declarations

All declarations live in the namespace `Papers.arxiv_2409_16489`:

- `IsForwardEnumeration`, `extendFromOne`: enumerations `T : ℕ → (H →L[ℂ] H)` of a forward
  operator monoid `F` on `Set.Ici n₀` with `T n₀ = 1`, together with existence for any nontrivial
  forward operator monoid (`IsForwardOperatorMonoid.exists_isForwardEnumeration`) and canonical
  constructors for additive and `ℕ+`-multiplicative monoids.
- `approxSubspace`, `optimalApproximant`: finite-truncation subspaces
  $V_N = \mathrm{span}\{T_j h : n_0 \le j \le N\}$ and $N$-th optimal approximants $P_N \sigma$,
  with least-squares optimality (`norm_optimalApproximant_sub_sq_le`), normal equations
  (`sum_mul_inner_eq_iff_eq_optimalApproximant`), Pythagorean distance identity
  (`infDist_approxSubspace_sq`), and norm-convergence cyclicity
  (`IsForwardOperatorMonoid.isCyclicFor_iff_tendsto_norm_optimalApproximant`).
- `inv_mulVec_zero_eq_transpose_of_isHermitian`: invariance of the initial coordinate
  `(G⁻¹ *ᵥ b) 0` under transposition when `G` is an invertible Hermitian matrix and `b` is
  supported on coordinate `0`.
- `IsForwardOperatorMonoid.isCyclicFor_tfae`: three-way equivalence characterizing cyclic vectors
  via cyclic elements in `[h]_F` and triangular-array polynomial approximations.
- `IsForwardOperatorMonoid.isCyclicFor_iff_tendsto_coeff_mul_inner`: characterization of
  `F`-cyclicity of `h` via `c N n₀ * ⟪u, h⟫_ℂ → 1` for a normalized aleph vector `u`.
- `IsForwardOperatorMonoid.optimalApproximant_eq_base_of_isInnerFor`,
  `IsForwardOperatorMonoid.forall_optimalApproximant_eq_base_iff`,
  `IsForwardOperatorMonoid.isInnerFor_iff_forall_optimalApproximant_eq_base`: stabilization of
  optimal approximants `P_N u = P_{n_0} u` for inner vectors.

## Source correspondence

- `arXiv:2409.16489v1`, Section 4 (`\label{least-squares}`, lines 441–617):
  - Remark 4.1 (lines 446–448): `IsForwardEnumeration`,
    `IsForwardOperatorMonoid.exists_isForwardEnumeration`, `isForwardEnumeration_iterateSet`,
    `extendFromOne`, `isForwardEnumeration_range_pnat`.
  - Proposition 4.2 (lines 450–465): `IsForwardOperatorMonoid.isCyclicFor_tfae`,
    `IsForwardEnumeration.isCyclicFor_of_forall_exists_seq_tendsto`,
    `isCyclicFor_and_not_exists_seq_tendsto_hardyShiftMonoid`.
  - Problem 4.3, Equation (4.1) (`\label{opt-sys}`), and distance identities (lines 469–536):
    `approxSubspace`, `optimalApproximant`, `norm_optimalApproximant_sub_sq_le`,
    `eq_optimalApproximant_iff_forall_norm_sub_sq_le`,
    `sum_mul_inner_eq_iff_eq_optimalApproximant`, `inv_mulVec_zero_eq_transpose_of_isHermitian`,
    `printedGramMatrix_ne_normalRhs_hardyShift`, `norm_optimalApproximant_sub_sq`,
    `infDist_approxSubspace_sq`,
    `IsForwardEnumeration.mem_invariantSubspace_iff_tendsto_norm_optimalApproximant`,
    `IsForwardOperatorMonoid.isCyclicFor_iff_tendsto_norm_optimalApproximant`.
  - Theorem 4.5 (`\label{al-approx}`, lines 542–561):
    `IsForwardOperatorMonoid.norm_optimalApproximant_aleph_sq`,
    `IsForwardOperatorMonoid.infDist_approxSubspace_aleph_sq`,
    `IsForwardOperatorMonoid.isCyclicFor_iff_tendsto_coeff_mul_inner`.
  - Theorem 4.7 (`\label{opa}`, lines 586–616):
    `IsForwardOperatorMonoid.optimalApproximant_eq_base_of_isInnerFor`,
    `IsForwardOperatorMonoid.forall_optimalApproximant_eq_base_iff`,
    `IsForwardOperatorMonoid.isInnerFor_iff_forall_optimalApproximant_eq_base`,
    `not_isInnerFor_and_forall_optimalApproximant_eq_base_hardyShiftMonoid`.

## Formalization notes

Three formalization notes and statement discrepancies in Section 4 of `arXiv:2409.16489v1`:

1. **Theorem 4.7 (`\label{opa}`, lines 586–615)**: The forward implication ($h$ inner implies
   $P_N u = P_{n_0} u$ for all $N \ge n_0$) holds unconditionally
   (`IsForwardOperatorMonoid.optimalApproximant_eq_base_of_isInnerFor`). For the converse, when
   $\langle u, h \rangle = 0$, Lemma 3.2 implies $u \perp V_N$ for every $N \ge n_0$, so
   $P_N u = 0 = P_{n_0} u$ holds automatically even for non-inner nonzero vectors $h$ (witnessed on
   $H^2(\mathbb{T})$ by $u = e_0$ and $h = e_1 + e_2$ in
   `not_isInnerFor_and_forall_optimalApproximant_eq_base_hardyShiftMonoid`). The exact
   unconditional characterization is `⟪u, h⟫_ℂ = 0 ∨ IsInnerFor F h`
   (`IsForwardOperatorMonoid.forall_optimalApproximant_eq_base_iff`), and adding the
   non-orthogonality condition `⟪u, h⟫_ℂ ≠ 0` yields the biconditional
   `IsForwardOperatorMonoid.isInnerFor_iff_forall_optimalApproximant_eq_base`.
2. **Proposition 4.2(iii) (lines 455–458)**: Written as $\sum_{j=n_0}^\infty c_j T_j h \to v$ with
   a single fixed scalar sequence $(c_j)_{j \ge n_0}$, condition (iii) requires convergent series
   representations rather than density of finite linear combinations; on $H^2(\mathbb{T})$, the
   cyclic outer vector $h = e_0 - e_1$ ($1 - z$) admits no fixed sequence $(c_j)$ whose partial
   sums converge to $v = e_0$ (`isCyclicFor_and_not_exists_seq_tendsto_hardyShiftMonoid`). Allowing
   truncation-dependent triangular arrays $(c_j^{(N)})_{n_0 \le j \le N}$ restores the full
   three-way equivalence (`IsForwardOperatorMonoid.isCyclicFor_tfae`), while the fixed-sequence
   condition remains sufficient for cyclicity
   (`IsForwardEnumeration.isCyclicFor_of_forall_exists_seq_tendsto`).
3. **Equation (4.1) (`\label{opt-sys}`, lines 495–518)**: Line 495 derives the normal equations
   $\sum_{j=n_0}^N c_j^{(N)} \langle T_j h, T_k h \rangle_{\mathcal{H}} =
   \langle \sigma, T_k h \rangle_{\mathcal{H}}$ (`⟪T k h, T j h⟫_ℂ`), whereas the matrix display
   (4.1) places $\langle T_k h, T_j h \rangle_{\mathcal{H}}$ (`⟪T j h, T k h⟫_ℂ`, the transpose of
   the Gram matrix) in row $k$, column $j$ (contrasted on $H^2(\mathbb{T})$ in
   `printedGramMatrix_ne_normalRhs_hardyShift`). As recorded in
   `inv_mulVec_zero_eq_transpose_of_isHermitian`, when $\sigma = u$ is an aleph vector so the
   right-hand side vanishes past index $n_0$, the initial solution entry $c_{n_0}^{(N)}$ is
   unchanged under transposition because $(G_N^{-1})_{n_0, n_0}$ is real.
-/

public section
noncomputable section

open Filter Metric Set Submodule Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_16489

/-! ### Hermitian matrix inverse invariance on the initial coordinate -/

section HermitianMatrix

/-- For an invertible Hermitian complex matrix `G` of size `(m + 1) × (m + 1)` and any vector `b`
supported on index `0`, `(G⁻¹ *ᵥ b) 0` agrees with `((G.transpose)⁻¹ *ᵥ b) 0` because `(G⁻¹) 0 0`
is real. -/
theorem inv_mulVec_zero_eq_transpose_of_isHermitian {m : ℕ}
    {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hH : G.IsHermitian) (hu : IsUnit G)
    {b : Fin (m + 1) → ℂ} (hb : ∀ i : Fin (m + 1), i ≠ 0 → b i = 0) :
    (G⁻¹ *ᵥ b) 0 = ((G.transpose)⁻¹ *ᵥ b) 0 := by
  have hmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ (G.isUnit_iff_isUnit_det.mp hu)
  have htr : G.transpose = G.map (starRingEnd ℂ) := by
    ext i j
    have hij := congrArg (starRingEnd ℂ) (congrFun (congrFun hH i) j)
    simpa [Matrix.conjTranspose_apply] using hij
  have htr_right : G.transpose * G⁻¹.map (starRingEnd ℂ) = 1 := by
    rw [htr]
    ext i j
    have hij := congrArg (starRingEnd ℂ) (congrFun (congrFun hmul i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, Matrix.one_apply,
      apply_ite (starRingEnd ℂ), map_one, map_zero] at hij ⊢
    exact hij
  have htr_inv : (G.transpose)⁻¹ = G⁻¹.map (starRingEnd ℂ) :=
    Matrix.inv_eq_right_inv htr_right
  have hdiag : starRingEnd ℂ (G⁻¹ 0 0) = G⁻¹ 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.inv 0) 0
  have hsum (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : (A *ᵥ b) 0 = A 0 0 * b 0 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · intro j _ hj; rw [hb j hj, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [hsum, hsum, htr_inv, Matrix.map_apply, hdiag]

end HermitianMatrix

/-! ### Forward enumerations of operator monoids -/

section Enumeration

/-- Extend a `ℕ+`-indexed family `W` to `ℕ` by assigning `1` at `0`. -/
def extendFromOne {α : Type*} [One α] (W : ℕ+ → α) (j : ℕ) : α :=
  if hj : 1 ≤ j then W ⟨j, hj⟩ else 1

/-- Explicit conditional formula for `extendFromOne`. -/
theorem extendFromOne_def {α : Type*} [One α] (W : ℕ+ → α) (j : ℕ) :
    extendFromOne W j = if hj : 1 ≤ j then W ⟨j, hj⟩ else 1 := (rfl)

/-- Value of `extendFromOne` on positive indices `1 ≤ j`. -/
theorem extendFromOne_of_one_le {α : Type*} [One α] (W : ℕ+ → α) {j : ℕ} (hj : 1 ≤ j) :
    extendFromOne W j = W ⟨j, hj⟩ := by
  unfold extendFromOne; split_ifs; rfl

@[simp] theorem extendFromOne_zero {α : Type*} [One α] (W : ℕ+ → α) :
    extendFromOne W 0 = 1 := by simp [extendFromOne]

@[simp] theorem extendFromOne_pnat {α : Type*} [One α] (W : ℕ+ → α) (j : ℕ+) :
    extendFromOne W (j : ℕ) = W j := extendFromOne_of_one_le W j.2

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- An enumeration `T : ℕ → (H →L[ℂ] H)` is a *forward enumeration* of `F` starting at `n₀` if
`T n₀ = 1` and `T` maps `Set.Ici n₀` bijectively onto `F`. -/
def IsForwardEnumeration (F : Set (H →L[ℂ] H)) (n₀ : ℕ) (T : ℕ → (H →L[ℂ] H)) : Prop :=
  T n₀ = 1 ∧ Set.BijOn T (Set.Ici n₀) F

/-- Explicit propositional formula for `IsForwardEnumeration`. -/
theorem isForwardEnumeration_def (F : Set (H →L[ℂ] H)) (n₀ : ℕ) (T : ℕ → (H →L[ℂ] H)) :
    IsForwardEnumeration F n₀ T = (T n₀ = 1 ∧ Set.BijOn T (Set.Ici n₀) F) := (rfl)

@[simp, grind =]
theorem isForwardEnumeration_iff {F : Set (H →L[ℂ] H)} {n₀ : ℕ} {T : ℕ → (H →L[ℂ] H)} :
    IsForwardEnumeration F n₀ T ↔ T n₀ = 1 ∧ Set.BijOn T (Set.Ici n₀) F := Iff.rfl

section EnumerationProps
variable {F : Set (H →L[ℂ] H)} {n₀ : ℕ} {T : ℕ → (H →L[ℂ] H)}

/-- At the base index `n₀`, a forward enumeration takes value `1`. -/
theorem IsForwardEnumeration.apply_base (hT : IsForwardEnumeration F n₀ T) : T n₀ = 1 := hT.1

/-- Bijection property of a forward enumeration on `Set.Ici n₀`. -/
theorem IsForwardEnumeration.bijOn (hT : IsForwardEnumeration F n₀ T) :
    Set.BijOn T (Set.Ici n₀) F := hT.2

/-- Injectivity of a forward enumeration on `Set.Ici n₀`. -/
theorem IsForwardEnumeration.injOn (hT : IsForwardEnumeration F n₀ T) :
    Set.InjOn T (Set.Ici n₀) := hT.2.injOn

/-- Surjectivity of a forward enumeration from `Set.Ici n₀` onto `F`. -/
theorem IsForwardEnumeration.surjOn (hT : IsForwardEnumeration F n₀ T) :
    Set.SurjOn T (Set.Ici n₀) F := hT.2.surjOn

/-- The image of `Set.Ici n₀` under a forward enumeration of `F` equals `F`. -/
theorem IsForwardEnumeration.image_Ici (hT : IsForwardEnumeration F n₀ T) :
    T '' Set.Ici n₀ = F := hT.2.image_eq

/-- Every operator `T j` with `n₀ ≤ j` belongs to `F`. -/
theorem IsForwardEnumeration.mem_of_le {j : ℕ} (hT : IsForwardEnumeration F n₀ T) (hj : n₀ ≤ j) :
    T j ∈ F := hT.2.mapsTo hj

/-- Every operator `T j` with `n₀ < j` is distinct from the identity operator `1`. -/
theorem IsForwardEnumeration.ne_one_of_lt {j : ℕ} (hT : IsForwardEnumeration F n₀ T)
    (hj : n₀ < j) : T j ≠ 1 :=
  fun heq ↦ hj.ne' (hT.injOn (Set.mem_Ici.mpr hj.le) (Set.mem_Ici.mpr le_rfl)
    (heq.trans hT.1.symm))

end EnumerationProps

/-- Every forward operator monoid containing at least one non-identity operator admits a forward
enumeration starting at any prescribed base index `n₀ : ℕ`. -/
theorem IsForwardOperatorMonoid.exists_isForwardEnumeration {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) (hnt : ∃ S ∈ F, S ≠ 1) (n₀ : ℕ) :
    ∃ T : ℕ → (H →L[ℂ] H), IsForwardEnumeration F n₀ T := by
  have hinf : (F \ {1}).Infinite :=
    (hF.infinite_of_exists_ne_one hnt).sdiff (Set.finite_singleton 1)
  have hcnt_sub : Countable ↥(F \ {1}) := (hF.countable.mono Set.sdiff_subset).to_subtype
  have hinf_sub : Infinite ↥(F \ {1}) := hinf.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ↥(F \ {1}))
  let T : ℕ → H →L[ℂ] H := fun j ↦ if n₀ < j then (e (j - (n₀ + 1))).1 else 1
  refine ⟨T, by simp [T], ?_, ?_, ?_⟩
  · intro j _
    dsimp only [T]
    split_ifs with hlt
    · exact (e (j - (n₀ + 1))).2.1
    · exact hF.one_mem
  · intro j hj k hk hjk
    have hj' : n₀ ≤ j := hj; have hk' : n₀ ≤ k := hk
    dsimp only [T] at hjk
    split_ifs at hjk with hltj hltk hltk
    · have heq : j - (n₀ + 1) = k - (n₀ + 1) := e.injective (Subtype.ext hjk)
      omega
    · exact absurd hjk (e (j - (n₀ + 1))).2.2
    · exact absurd hjk.symm (e (k - (n₀ + 1))).2.2
    · omega
  · intro S hS
    by_cases hS1 : S = 1
    · subst hS1
      exact ⟨n₀, Set.mem_Ici.mpr le_rfl, by simp [T]⟩
    · let m : ℕ := e.symm ⟨S, hS, hS1⟩
      have hlt : n₀ < n₀ + 1 + m := by omega
      refine ⟨n₀ + 1 + m, Set.mem_Ici.mpr hlt.le, ?_⟩
      simp only [T, hlt, ↓reduceIte, show n₀ + 1 + m - (n₀ + 1) = m by omega, m,
        Equiv.apply_symm_apply]

/-- If the power map `j ↦ A ^ j` is injective, it forms a forward enumeration of `iterateSet A`
with base index `0`. -/
theorem isForwardEnumeration_iterateSet {A : H →L[ℂ] H}
    (hinj : Function.Injective (fun j : ℕ ↦ A ^ j)) :
    IsForwardEnumeration (iterateSet A) 0 (fun j : ℕ ↦ A ^ j) := by
  rw [iterateSet_def]
  exact ⟨pow_zero A, fun j _ ↦ ⟨j, rfl⟩, hinj.injOn,
    fun _ ⟨j, hj⟩ ↦ ⟨j, Set.mem_Ici.mpr (Nat.zero_le j), hj⟩⟩

/-- Any injective family `W : ℕ+ → (H →L[ℂ] H)` with `W 1 = 1` extends via `extendFromOne W` to a
forward enumeration of `Set.range W` with base index `1`. -/
theorem isForwardEnumeration_range_pnat {W : ℕ+ → (H →L[ℂ] H)}
    (h1 : W 1 = 1) (hinj : Function.Injective W) :
    IsForwardEnumeration (Set.range W) 1 (extendFromOne W) := by
  refine ⟨(extendFromOne_pnat W 1).trans h1, ?_, ?_, ?_⟩
  · intro j hj
    rw [extendFromOne_of_one_le W hj]
    exact ⟨⟨j, hj⟩, rfl⟩
  · intro j hj k hk hjk
    rw [extendFromOne_of_one_le W hj, extendFromOne_of_one_le W hk] at hjk
    exact congrArg Subtype.val (hinj hjk)
  · rintro _ ⟨p, rfl⟩
    exact ⟨(p : ℕ), p.2, extendFromOne_pnat W p⟩

end Enumeration

/-! ### Finite-truncation approximation subspaces and cyclicity equivalences -/

section ApproxSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The finite-dimensional subspace $V_N = \mathrm{span}\{T_j h : n_0 \le j \le N\}$ spanned by
truncating an enumeration `T` at `N`. -/
def approxSubspace (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h : H) : Submodule ℂ H :=
  Submodule.span ℂ ((fun j ↦ T j h) '' (Finset.Icc n₀ N : Set ℕ))

/-- Explicit span formula for `approxSubspace`. -/
theorem approxSubspace_def (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h : H) :
    approxSubspace T n₀ N h =
      Submodule.span ℂ ((fun j ↦ T j h) '' (Finset.Icc n₀ N : Set ℕ)) := (rfl)

/-- Every finite-truncation subspace `approxSubspace T n₀ N h` is finite-dimensional over `ℂ`. -/
scoped instance instFiniteDimensionalApproxSubspace (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h : H) :
    FiniteDimensional ℂ (approxSubspace T n₀ N h) :=
  FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet (Finset.Icc n₀ N)).image _)

/-- Every finite-truncation subspace `approxSubspace T n₀ N h` is closed in `H`. -/
theorem isClosed_approxSubspace (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h : H) :
    IsClosed (approxSubspace T n₀ N h : Set H) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Monotonicity of `approxSubspace` in the truncation parameter `N`. -/
theorem approxSubspace_mono {T : ℕ → (H →L[ℂ] H)} {n₀ N M : ℕ} (hNM : N ≤ M) (h : H) :
    approxSubspace T n₀ N h ≤ approxSubspace T n₀ M h :=
  Submodule.span_mono <| Set.image_mono fun j hj ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans hNM⟩

/-- For `j ∈ Finset.Icc n₀ N`, the vector `T j h` belongs to `approxSubspace T n₀ N h`. -/
theorem mem_approxSubspace_of_mem_Icc {T : ℕ → (H →L[ℂ] H)} {n₀ N j : ℕ}
    (hj : j ∈ Finset.Icc n₀ N) (h : H) : T j h ∈ approxSubspace T n₀ N h :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- Explicit representation of elements of `approxSubspace T n₀ N h` as linear combinations over
`Finset.Icc n₀ N`. -/
theorem mem_approxSubspace_iff_exists_sum {T : ℕ → (H →L[ℂ] H)} {n₀ N : ℕ} {h x : H} :
    x ∈ approxSubspace T n₀ N h ↔
      ∃ c : ℕ → ℂ, x = ∑ j ∈ Finset.Icc n₀ N, c j • T j h := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      classical
      exact ⟨fun k ↦ if k = j then 1 else 0, by simp [Finset.mem_coe.mp hj]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨c₁, rfl⟩ := hx; obtain ⟨c₂, rfl⟩ := hy
      exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul a _ _ hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨fun j ↦ a * c j, by simp [Finset.smul_sum, mul_smul]⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ (c j) (mem_approxSubspace_of_mem_Icc hj h)

/-- At `N = n₀`, `approxSubspace T n₀ n₀ h` is the one-dimensional span `ℂ ∙ (T n₀ h)`. -/
theorem approxSubspace_base (T : ℕ → (H →L[ℂ] H)) (n₀ : ℕ) (h : H) :
    approxSubspace T n₀ n₀ h = ℂ ∙ (T n₀ h) := by simp [approxSubspace]

/-- For a forward enumeration `T` of `F`, the closure of `⨆ N, approxSubspace T n₀ N h` equals
`invariantSubspace F h`. -/
theorem IsForwardEnumeration.topologicalClosure_iSup_approxSubspace
    {F : Set (H →L[ℂ] H)} {n₀ : ℕ} {T : ℕ → (H →L[ℂ] H)}
    (hT : IsForwardEnumeration F n₀ T) (h : H) :
    (⨆ N : ℕ, approxSubspace T n₀ N h).topologicalClosure = invariantSubspace F h := by
  have hiSup : (⨆ N : ℕ, approxSubspace T n₀ N h) =
      Submodule.span ℂ ((fun S : H →L[ℂ] H ↦ S h) '' F) := by
    simp only [approxSubspace, ← Submodule.span_iUnion]
    congr 1
    rw [← hT.image_Ici, ← Set.image_comp]
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Function.comp_apply,
      Set.mem_Ici]
    exact ⟨fun ⟨N, j, ⟨hn, _⟩, hx⟩ ↦ ⟨j, hn, hx⟩, fun ⟨j, hn, hx⟩ ↦ ⟨j, j, ⟨hn, le_rfl⟩, hx⟩⟩
  rw [hiSup, invariantSubspace_def]

/-- Three-way characterization of cyclicity for a forward operator monoid `F` enumerated by `T`:
`h` is `F`-cyclic iff `[h]_F` contains an `F`-cyclic vector iff every vector `v : H` is the limit
of finite linear combinations `∑ j ∈ Finset.Icc n₀ N, c N j • T j h` as `N → ∞`. -/
theorem IsForwardOperatorMonoid.isCyclicFor_tfae [Nontrivial H]
    {F : Set (H →L[ℂ] H)} {n₀ : ℕ} {T : ℕ → (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) (hT : IsForwardEnumeration F n₀ T) (h : H) :
    List.TFAE
      [IsCyclicFor F h,
       ∃ σ ∈ invariantSubspace F h, IsCyclicFor F σ,
       ∀ v : H, ∃ c : ℕ → ℕ → ℂ,
         Filter.Tendsto (fun N ↦ ∑ j ∈ Finset.Icc n₀ N, c N j • T j h) Filter.atTop (𝓝 v)] := by
  have hdir : Directed (· ≤ ·) (fun N : ℕ ↦ approxSubspace T n₀ N h) :=
    Monotone.directed_le fun _ _ hNM ↦ approxSubspace_mono hNM h
  tfae_have 1 → 2 := fun hh ↦ ⟨h, mem_invariantSubspace_self hF.one_mem h, hh⟩
  tfae_have 2 → 3 := by
    rintro ⟨σ, hσ_mem, hσ_cyc⟩ v
    have htop : invariantSubspace F h = ⊤ :=
      top_unique (hσ_cyc.invariantSubspace_eq_top ▸ invariantSubspace_le_of_mem hF hσ_mem)
    have hv_cl : v ∈ (⨆ M : ℕ, approxSubspace T n₀ M h).topologicalClosure := by
      rw [hT.topologicalClosure_iSup_approxSubspace, htop]
      trivial
    have hinf_tend : Tendsto (fun N ↦ infDist v (approxSubspace T n₀ N h : Set H)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hv_cl ε hε
      obtain ⟨M, hM⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hy
      refine ⟨M, fun N hMN ↦ ?_⟩
      rw [Real.dist_0_eq_abs, abs_of_nonneg infDist_nonneg]
      exact (infDist_le_dist_of_mem (approxSubspace_mono hMN h hM)).trans_lt hdist
    have hex (N : ℕ) : ∃ c : ℕ → ℂ,
        dist v (∑ j ∈ Finset.Icc n₀ N, c j • T j h) <
          infDist v (approxSubspace T n₀ N h : Set H) + 1 / ((N : ℝ) + 1) := by
      have hne : (approxSubspace T n₀ N h : Set H).Nonempty := ⟨0, Submodule.zero_mem _⟩
      have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) :=
        div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) N])
      obtain ⟨x, hx, hlt⟩ := (Metric.infDist_lt_iff hne).mp
        (lt_add_of_pos_right (infDist v (approxSubspace T n₀ N h : Set H)) hpos)
      obtain ⟨c, rfl⟩ := mem_approxSubspace_iff_exists_sum.mp hx
      exact ⟨c, hlt⟩
    choose c hc using hex
    refine ⟨c, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have hsum := hinf_tend.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hsum
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ by rw [dist_comm]; exact (hc N).le) hsum
  tfae_have 3 → 1 := by
    intro hall
    rw [isCyclicFor_iff_invariantSubspace_eq_top, eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := hall v
    refine (isClosed_invariantSubspace F h).mem_of_tendsto hc (Eventually.of_forall fun N ↦ ?_)
    rw [← hT.topologicalClosure_iSup_approxSubspace]
    exact Submodule.le_topologicalClosure _
      (le_iSup (fun M ↦ approxSubspace T n₀ M h) N
        (mem_approxSubspace_iff_exists_sum.mpr ⟨c N, rfl⟩))
  tfae_finish

/-- Sufficient fixed-sequence criterion for cyclicity: if every `v : H` is the limit of partial
sums `∑ j ∈ Finset.Icc n₀ N, c j • T j h` for a single sequence `c : ℕ → ℂ`, then `h` is
`F`-cyclic. -/
theorem IsForwardEnumeration.isCyclicFor_of_forall_exists_seq_tendsto [Nontrivial H]
    {F : Set (H →L[ℂ] H)} {n₀ : ℕ} {T : ℕ → (H →L[ℂ] H)}
    (hT : IsForwardEnumeration F n₀ T) {h : H}
    (hseq : ∀ v : H, ∃ c : ℕ → ℂ,
      Filter.Tendsto (fun N ↦ ∑ j ∈ Finset.Icc n₀ N, c j • T j h) Filter.atTop (𝓝 v)) :
    IsCyclicFor F h := by
  rw [isCyclicFor_iff_invariantSubspace_eq_top, eq_top_iff]
  intro v _
  obtain ⟨c, hc⟩ := hseq v
  refine (isClosed_invariantSubspace F h).mem_of_tendsto hc (Eventually.of_forall fun N ↦ ?_)
  rw [← hT.topologicalClosure_iSup_approxSubspace]
  exact Submodule.le_topologicalClosure _
    (le_iSup (fun M ↦ approxSubspace T n₀ M h) N
      (mem_approxSubspace_iff_exists_sum.mpr ⟨c, rfl⟩))

private lemma norm_add_sq_of_inner_eq_zero {x y : H} (hxy : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : ⟪y, x⟫_ℂ = 0 := inner_eq_zero_symm.mp hxy
  have h1 : ⟪x + y, x + y⟫_ℂ = (‖x + y‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [inner_add_left, inner_add_right, inner_add_right, hxy, hyx, add_zero, zero_add,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖x + y‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact h1.symm
  exact Complex.ofReal_injective h2

end ApproxSubspace

/-! ### Optimal approximants, normal equations, and aleph characterizations -/

section OptimalApproximants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complete-space instance on `approxSubspace T n₀ N h` inside a Hilbert space `H`. -/
scoped instance instCompleteSpaceApproxSubspace (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h : H) :
    CompleteSpace (approxSubspace T n₀ N h) :=
  (isClosed_approxSubspace T n₀ N h).completeSpace_coe

/-- The `N`-th *optimal approximant* $P_N \sigma$ to `σ` in `approxSubspace T n₀ N h`, defined as
the orthogonal projection of `σ` onto `approxSubspace T n₀ N h`. -/
def optimalApproximant (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) : H :=
  (approxSubspace T n₀ N h).starProjection σ

/-- Explicit orthogonal-projection formula for `optimalApproximant`. -/
theorem optimalApproximant_def (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) :
    optimalApproximant T n₀ N h σ = (approxSubspace T n₀ N h).starProjection σ := (rfl)

/-- Every optimal approximant belongs to `approxSubspace T n₀ N h`. -/
theorem optimalApproximant_mem_approxSubspace (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) :
    optimalApproximant T n₀ N h σ ∈ approxSubspace T n₀ N h :=
  Submodule.starProjection_apply_mem _ _

/-- Existence of scalar coefficients `(c j)_{n₀ ≤ j ≤ N}` representing `optimalApproximant`. -/
theorem exists_sum_Icc_eq_optimalApproximant (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) :
    ∃ c : ℕ → ℂ, optimalApproximant T n₀ N h σ = ∑ j ∈ Finset.Icc n₀ N, c j • T j h :=
  mem_approxSubspace_iff_exists_sum.mp (optimalApproximant_mem_approxSubspace T n₀ N h σ)

/-- At the base index `n₀` of a forward enumeration `T`, `optimalApproximant T n₀ n₀ h σ` is the
orthogonal projection `(⟪h, σ⟫_ℂ / ‖h‖ ^ 2) • h` onto `ℂ ∙ h`. -/
theorem optimalApproximant_base {F : Set (H →L[ℂ] H)} {n₀ : ℕ} {T : ℕ → (H →L[ℂ] H)}
    (hT : IsForwardEnumeration F n₀ T) (h σ : H) :
    optimalApproximant T n₀ n₀ h σ = (⟪h, σ⟫_ℂ / (‖h‖ ^ 2 : ℂ)) • h := by
  have hsub : approxSubspace T n₀ n₀ h = ℂ ∙ h := by
    rw [approxSubspace_base, hT.apply_base, one_apply_eq_self]
  have hmem : (ℂ ∙ h).starProjection σ ∈ approxSubspace T n₀ n₀ h := by
    rw [hsub]; exact Submodule.starProjection_apply_mem (ℂ ∙ h) σ
  have hproj : (approxSubspace T n₀ n₀ h).starProjection σ = (ℂ ∙ h).starProjection σ := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
    rw [hsub] at hw
    exact Submodule.starProjection_inner_eq_zero σ w hw
  rw [optimalApproximant_def, hproj, Submodule.starProjection_singleton ℂ σ]
  simp [Complex.ofReal_pow]

private lemma norm_sub_sq_eq_add_optimalApproximant
    {T : ℕ → (H →L[ℂ] H)} {n₀ N : ℕ} {h σ v : H} (hv : v ∈ approxSubspace T n₀ N h) :
    ‖v - σ‖ ^ 2 = ‖v - optimalApproximant T n₀ N h σ‖ ^ 2 +
      ‖optimalApproximant T n₀ N h σ - σ‖ ^ 2 := by
  set p := optimalApproximant T n₀ N h σ
  have hvp : v - p ∈ approxSubspace T n₀ N h :=
    (approxSubspace T n₀ N h).sub_mem hv (optimalApproximant_mem_approxSubspace T n₀ N h σ)
  have horth : ⟪v - p, p - σ⟫_ℂ = 0 := by
    rw [← neg_sub σ p, inner_neg_right, neg_eq_zero]
    exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero σ (v - p) hvp)
  rw [show v - σ = (v - p) + (p - σ) by abel, norm_add_sq_of_inner_eq_zero horth]

/-- Least-squares optimality: `optimalApproximant T n₀ N h σ` minimizes the squared residual norm
`‖∑ j ∈ Finset.Icc n₀ N, c j • T j h - σ‖ ^ 2` over all coefficient families `c : ℕ → ℂ`. -/
theorem norm_optimalApproximant_sub_sq_le (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H)
    (c : ℕ → ℂ) :
    ‖optimalApproximant T n₀ N h σ - σ‖ ^ 2 ≤
      ‖(∑ j ∈ Finset.Icc n₀ N, c j • T j h) - σ‖ ^ 2 := by
  rw [norm_sub_sq_eq_add_optimalApproximant (mem_approxSubspace_iff_exists_sum.mpr ⟨c, rfl⟩)]
  linarith [sq_nonneg ‖(∑ j ∈ Finset.Icc n₀ N, c j • T j h) - optimalApproximant T n₀ N h σ‖]

/-- Uniqueness of the least-squares minimizer inside `approxSubspace T n₀ N h`. -/
theorem eq_optimalApproximant_iff_forall_norm_sub_sq_le
    {T : ℕ → (H →L[ℂ] H)} {n₀ N : ℕ} {h σ v : H} (hv : v ∈ approxSubspace T n₀ N h) :
    v = optimalApproximant T n₀ N h σ ↔
      ∀ c : ℕ → ℂ, ‖v - σ‖ ^ 2 ≤ ‖(∑ j ∈ Finset.Icc n₀ N, c j • T j h) - σ‖ ^ 2 := by
  refine ⟨fun heq ↦ heq ▸ norm_optimalApproximant_sub_sq_le T n₀ N h σ, fun hmin ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ := exists_sum_Icc_eq_optimalApproximant T n₀ N h σ
  have hle : ‖v - σ‖ ^ 2 ≤ ‖optimalApproximant T n₀ N h σ - σ‖ ^ 2 := hc₀.symm ▸ hmin c₀
  rw [norm_sub_sq_eq_add_optimalApproximant hv] at hle
  have h0 : ‖v - optimalApproximant T n₀ N h σ‖ = 0 := by
    nlinarith [sq_nonneg ‖v - optimalApproximant T n₀ N h σ‖,
      norm_nonneg (v - optimalApproximant T n₀ N h σ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Normal equations characterizing the coefficients `c` of `optimalApproximant T n₀ N h σ`:
`∑ j ∈ Finset.Icc n₀ N, c j • T j h = optimalApproximant T n₀ N h σ` iff
`∑ j ∈ Finset.Icc n₀ N, c j * ⟪T k h, T j h⟫_ℂ = ⟪T k h, σ⟫_ℂ` for all `k ∈ Finset.Icc n₀ N`. -/
theorem sum_mul_inner_eq_iff_eq_optimalApproximant
    (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) (c : ℕ → ℂ) :
    ∑ j ∈ Finset.Icc n₀ N, c j • T j h = optimalApproximant T n₀ N h σ ↔
      ∀ k ∈ Finset.Icc n₀ N,
        ∑ j ∈ Finset.Icc n₀ N, c j * ⟪T k h, T j h⟫_ℂ = ⟪T k h, σ⟫_ℂ := by
  set v := ∑ j ∈ Finset.Icc n₀ N, c j • T j h
  have hv_mem : v ∈ approxSubspace T n₀ N h := mem_approxSubspace_iff_exists_sum.mpr ⟨c, rfl⟩
  have hrow (k : ℕ) : (∑ j ∈ Finset.Icc n₀ N, c j * ⟪T k h, T j h⟫_ℂ = ⟪T k h, σ⟫_ℂ) ↔
      ⟪σ - v, T k h⟫_ℂ = 0 := by
    have hsum : ∑ j ∈ Finset.Icc n₀ N, c j * ⟪T k h, T j h⟫_ℂ = ⟪T k h, v⟫_ℂ := by
      dsimp only [v]; rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (inner_smul_right _ _ _).symm
    rw [hsum, ← sub_eq_zero, ← inner_sub_right, inner_eq_zero_symm, ← neg_sub σ v,
      inner_neg_left, neg_eq_zero]
  refine ⟨fun hv k hk ↦ (hrow k).mpr (hv ▸ Submodule.starProjection_inner_eq_zero σ (T k h)
    (mem_approxSubspace_of_mem_Icc hk h)), fun hall ↦ ?_⟩
  symm; rw [optimalApproximant_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem fun w hw ↦ ?_
  obtain ⟨b, rfl⟩ := mem_approxSubspace_iff_exists_sum.mp hw
  rw [inner_sum]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [inner_smul_right, (hrow k).mp (hall k hk), mul_zero]

/-- Right-slot inner product identity `⟪σ, P_N σ⟫_ℂ = ‖P_N σ‖ ^ 2`. -/
theorem inner_optimalApproximant_right (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) :
    ⟪σ, optimalApproximant T n₀ N h σ⟫_ℂ =
      ((‖optimalApproximant T n₀ N h σ‖ ^ 2 : ℝ) : ℂ) := by
  set p := optimalApproximant T n₀ N h σ
  have horth : ⟪σ - p, p⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero σ p (optimalApproximant_mem_approxSubspace T n₀ N h σ)
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [horth, inner_self_eq_norm_sq_to_K]
  simp [Complex.ofReal_pow]

/-- Left-slot inner product identity `⟪P_N σ, σ⟫_ℂ = ‖P_N σ‖ ^ 2`. -/
theorem inner_optimalApproximant_left (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) :
    ⟪optimalApproximant T n₀ N h σ, σ⟫_ℂ =
      ((‖optimalApproximant T n₀ N h σ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm, inner_optimalApproximant_right, Complex.conj_ofReal]

/-- Pythagorean residual identity `‖P_N σ - σ‖ ^ 2 = ‖σ‖ ^ 2 - ‖P_N σ‖ ^ 2`. -/
theorem norm_optimalApproximant_sub_sq (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) :
    ‖optimalApproximant T n₀ N h σ - σ‖ ^ 2 =
      ‖σ‖ ^ 2 - ‖optimalApproximant T n₀ N h σ‖ ^ 2 := by
  set p := optimalApproximant T n₀ N h σ
  have horth : ⟪p, σ - p⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp
      (Submodule.starProjection_inner_eq_zero σ p
        (optimalApproximant_mem_approxSubspace T n₀ N h σ))
  have hsplit : σ = p + (σ - p) := by abel
  have hpyth : ‖σ‖ ^ 2 = ‖p‖ ^ 2 + ‖σ - p‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    exact norm_add_sq_of_inner_eq_zero horth
  rw [norm_sub_rev]
  linarith

/-- Squared distance identity `infDist σ V_N ^ 2 = ‖σ‖ ^ 2 - ‖P_N σ‖ ^ 2`. -/
theorem infDist_approxSubspace_sq (T : ℕ → (H →L[ℂ] H)) (n₀ N : ℕ) (h σ : H) :
    Metric.infDist σ (approxSubspace T n₀ N h : Set H) ^ 2 =
      ‖σ‖ ^ 2 - ‖optimalApproximant T n₀ N h σ‖ ^ 2 := by
  rw [← Submodule.dist_starProjection_eq_infDist, dist_comm, dist_eq_norm]
  exact norm_optimalApproximant_sub_sq T n₀ N h σ

section AlephApproximants
variable {F : Set (H →L[ℂ] H)} {n₀ : ℕ} {T : ℕ → (H →L[ℂ] H)}

/-- For a forward enumeration `T` of `F`, a vector `σ` belongs to `invariantSubspace F h` if and
only if `‖optimalApproximant T n₀ N h σ‖ → ‖σ‖` as `N → ∞`. -/
theorem IsForwardEnumeration.mem_invariantSubspace_iff_tendsto_norm_optimalApproximant
    (hT : IsForwardEnumeration F n₀ T) {h σ : H} :
    σ ∈ invariantSubspace F h ↔
      Filter.Tendsto (fun N ↦ ‖optimalApproximant T n₀ N h σ‖) Filter.atTop (𝓝 ‖σ‖) := by
  have hdir : Directed (· ≤ ·) (fun N : ℕ ↦ approxSubspace T n₀ N h) :=
    Monotone.directed_le fun _ _ hNM ↦ approxSubspace_mono hNM h
  constructor
  · intro hσ
    rw [← hT.topologicalClosure_iSup_approxSubspace] at hσ
    have hres : Tendsto (fun N ↦ ‖optimalApproximant T n₀ N h σ - σ‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hσ ε hε
      obtain ⟨M, hM⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hy
      refine ⟨M, fun N hMN ↦ ?_⟩
      obtain ⟨c, rfl⟩ := mem_approxSubspace_iff_exists_sum.mp (approxSubspace_mono hMN h hM)
      rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hsq := norm_optimalApproximant_sub_sq_le T n₀ N h σ c
      have hle : ‖optimalApproximant T n₀ N h σ - σ‖ ≤
          ‖(∑ j ∈ Finset.Icc n₀ N, c j • T j h) - σ‖ :=
        by nlinarith [norm_nonneg (optimalApproximant T n₀ N h σ - σ),
          norm_nonneg ((∑ j ∈ Finset.Icc n₀ N, c j • T j h) - σ)]
      exact hle.trans_lt (by rwa [dist_comm, dist_eq_norm] at hdist)
    exact (continuous_norm.tendsto σ).comp (tendsto_iff_norm_sub_tendsto_zero.mpr hres)
  · intro hnorm
    have hsq : Tendsto (fun N ↦ ‖optimalApproximant T n₀ N h σ - σ‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [norm_optimalApproximant_sub_sq]
      have hsub := (tendsto_const_nhds (x := ‖σ‖ ^ 2)).sub (hnorm.pow 2); rwa [sub_self] at hsub
    have hsqrt : Tendsto (fun N ↦ √(‖optimalApproximant T n₀ N h σ - σ‖ ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    have htend : Tendsto (fun N ↦ optimalApproximant T n₀ N h σ) atTop (𝓝 σ) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))
    refine (isClosed_invariantSubspace F h).mem_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    rw [← hT.topologicalClosure_iSup_approxSubspace]
    exact Submodule.le_topologicalClosure _
      (le_iSup (fun M ↦ approxSubspace T n₀ M h) N
        (optimalApproximant_mem_approxSubspace T n₀ N h σ))

/-- Given any known `F`-cyclic vector `σ`, a vector `h` is `F`-cyclic if and only if
`‖optimalApproximant T n₀ N h σ‖ → ‖σ‖` as `N → ∞`. -/
theorem IsForwardOperatorMonoid.isCyclicFor_iff_tendsto_norm_optimalApproximant [Nontrivial H]
    (hF : IsForwardOperatorMonoid F) (hT : IsForwardEnumeration F n₀ T)
    {h σ : H} (hσ : IsCyclicFor F σ) :
    IsCyclicFor F h ↔
      Filter.Tendsto (fun N ↦ ‖optimalApproximant T n₀ N h σ‖) Filter.atTop (𝓝 ‖σ‖) := by
  rw [← hT.mem_invariantSubspace_iff_tendsto_norm_optimalApproximant]
  refine ⟨fun hh ↦ by rw [hh.invariantSubspace_eq_top]; trivial, fun hmem ↦ ?_⟩
  rw [isCyclicFor_iff_invariantSubspace_eq_top]
  exact top_unique (hσ.invariantSubspace_eq_top ▸ invariantSubspace_le_of_mem hF hmem)

/-- For an aleph vector `u` and `N ≥ n₀`, if `P_N u = ∑ j ∈ Finset.Icc n₀ N, c j • T j h`, then
`‖P_N u‖ ^ 2 = c n₀ * ⟪u, h⟫_ℂ`. -/
theorem IsForwardOperatorMonoid.norm_optimalApproximant_aleph_sq
    (hF : IsForwardOperatorMonoid F) (hT : IsForwardEnumeration F n₀ T)
    {u h : H} (hu : IsAlephFor F u) {N : ℕ} (hN : n₀ ≤ N)
    {c : ℕ → ℂ} (hc : optimalApproximant T n₀ N h u = ∑ j ∈ Finset.Icc n₀ N, c j • T j h) :
    ((‖optimalApproximant T n₀ N h u‖ ^ 2 : ℝ) : ℂ) = c n₀ * ⟪u, h⟫_ℂ := by
  rw [← inner_optimalApproximant_right, hc, inner_sum, Finset.sum_eq_single n₀]
  · rw [inner_smul_right, hT.apply_base, one_apply_eq_self]
  · intro j hj hjn
    have hlt : n₀ < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 hjn.symm
    rw [inner_smul_right,
      hF.inner_apply_eq_zero_of_isAlephFor hu h (hT.mem_of_le hlt.le) (hT.ne_one_of_lt hlt),
      mul_zero]
  · intro hn₀; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) hn₀

/-- For a unit-norm aleph vector `u` and `N ≥ n₀`, if `P_N u = ∑ j ∈ Finset.Icc n₀ N, c j • T j h`,
then `infDist u V_N ^ 2 = 1 - c n₀ * ⟪u, h⟫_ℂ`. -/
theorem IsForwardOperatorMonoid.infDist_approxSubspace_aleph_sq
    (hF : IsForwardOperatorMonoid F) (hT : IsForwardEnumeration F n₀ T)
    {u h : H} (hu : IsAlephFor F u) (hunorm : ‖u‖ = 1) {N : ℕ} (hN : n₀ ≤ N)
    {c : ℕ → ℂ} (hc : optimalApproximant T n₀ N h u = ∑ j ∈ Finset.Icc n₀ N, c j • T j h) :
    ((Metric.infDist u (approxSubspace T n₀ N h : Set H) ^ 2 : ℝ) : ℂ) =
      1 - c n₀ * ⟪u, h⟫_ℂ := by
  rw [infDist_approxSubspace_sq, hunorm, one_pow, Complex.ofReal_sub, Complex.ofReal_one,
    hF.norm_optimalApproximant_aleph_sq hT hu hN hc]

/-- Aleph characterization of cyclicity: given a unit-norm aleph vector `u` for `F` and optimal
approximant representations `P_N u = ∑ j ∈ Finset.Icc n₀ N, c N j • T j h` (`N ≥ n₀`), `h` is
`F`-cyclic if and only if `c N n₀ * ⟪u, h⟫_ℂ → 1` as `N → ∞`. -/
theorem IsForwardOperatorMonoid.isCyclicFor_iff_tendsto_coeff_mul_inner
    (hF : IsForwardOperatorMonoid F) (hT : IsForwardEnumeration F n₀ T)
    {u h : H} (hu : IsAlephFor F u) (hunorm : ‖u‖ = 1) {c : ℕ → ℕ → ℂ}
    (hc : ∀ N, n₀ ≤ N → optimalApproximant T n₀ N h u = ∑ j ∈ Finset.Icc n₀ N, c N j • T j h) :
    IsCyclicFor F h ↔
      Filter.Tendsto (fun N ↦ c N n₀ * ⟪u, h⟫_ℂ) Filter.atTop (𝓝 (1 : ℂ)) := by
  have hnontriv : Nontrivial H := ⟨⟨u, 0, hu.ne_zero⟩⟩
  rw [hF.isCyclicFor_iff_tendsto_norm_optimalApproximant hT hu.isCyclicFor, hunorm]
  have hev : (fun N ↦ ((‖optimalApproximant T n₀ N h u‖ ^ 2 : ℝ) : ℂ)) =ᶠ[atTop]
      (fun N ↦ c N n₀ * ⟪u, h⟫_ℂ) := by
    filter_upwards [eventually_ge_atTop n₀] with N hN
    exact hF.norm_optimalApproximant_aleph_sq hT hu hN (hc N hN)
  rw [← tendsto_congr' hev]
  constructor
  · intro htend
    have hp2 : Tendsto (fun N ↦ ‖optimalApproximant T n₀ N h u‖ ^ 2) atTop (𝓝 1) := by
      have hp := htend.pow 2; rwa [one_pow] at hp
    exact (Complex.continuous_ofReal.tendsto 1).comp hp2
  · intro htend
    have hre0 : Tendsto (fun N ↦ (((‖optimalApproximant T n₀ N h u‖ ^ 2 : ℝ) : ℂ)).re)
        atTop (𝓝 (1 : ℂ).re) := (Complex.continuous_re.tendsto 1).comp htend
    have hre : Tendsto (fun N ↦ ‖optimalApproximant T n₀ N h u‖ ^ 2) atTop (𝓝 1) := by
      simpa only [Complex.ofReal_re, Complex.one_re] using hre0
    have hsqrt : Tendsto (fun N ↦ √(‖optimalApproximant T n₀ N h u‖ ^ 2)) atTop (𝓝 √1) :=
      (Real.continuous_sqrt.tendsto 1).comp hre
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

/-- Stabilization of optimal approximants for inner vectors: if `u` is an aleph vector for `F`
and `h` is inner for `F`, then `optimalApproximant T n₀ N h u = optimalApproximant T n₀ n₀ h u`
for every `N ≥ n₀`. -/
theorem IsForwardOperatorMonoid.optimalApproximant_eq_base_of_isInnerFor
    (hF : IsForwardOperatorMonoid F) (hT : IsForwardEnumeration F n₀ T)
    {u h : H} (hu : IsAlephFor F u) (hh : IsInnerFor F h) {N : ℕ} (hN : n₀ ≤ N) :
    optimalApproximant T n₀ N h u = optimalApproximant T n₀ n₀ h u := by
  nth_rw 1 [optimalApproximant_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (approxSubspace_mono hN h (optimalApproximant_mem_approxSubspace T n₀ n₀ h u)) fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := mem_approxSubspace_iff_exists_sum.mp hw
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [inner_smul_right, mul_eq_zero]
  right
  by_cases hjn : j = n₀
  · rw [hjn]
    exact Submodule.starProjection_inner_eq_zero u (T n₀ h)
      (mem_approxSubspace_of_mem_Icc (by simp) h)
  · have hlt : n₀ < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 (Ne.symm hjn)
    change ⟪u - optimalApproximant T n₀ n₀ h u, T j h⟫_ℂ = 0
    rw [optimalApproximant_base hT h u, inner_sub_left, inner_smul_left,
      hF.inner_apply_eq_zero_of_isAlephFor hu h (hT.mem_of_le hlt.le) (hT.ne_one_of_lt hlt),
      hh.inner_right_eq_zero (hT.mem_of_le hlt.le) (hT.ne_one_of_lt hlt), mul_zero, sub_zero]

/-- Complete unconditional characterization of stabilization of optimal approximants to an aleph
vector `u`: `optimalApproximant T n₀ N h u = optimalApproximant T n₀ n₀ h u` holds for all
`N ≥ n₀` if and only if either `⟪u, h⟫_ℂ = 0` or `h` is `F`-inner. -/
theorem IsForwardOperatorMonoid.forall_optimalApproximant_eq_base_iff
    (hF : IsForwardOperatorMonoid F) (hT : IsForwardEnumeration F n₀ T)
    {u h : H} (hu : IsAlephFor F u) :
    (∀ N, n₀ ≤ N → optimalApproximant T n₀ N h u = optimalApproximant T n₀ n₀ h u) ↔
      (⟪u, h⟫_ℂ = 0 ∨ IsInnerFor F h) := by
  constructor
  · intro hstab
    by_cases huh : ⟪u, h⟫_ℂ = 0
    · exact Or.inl huh
    · refine Or.inr (isInnerFor_iff.mpr ⟨?_, fun S hS hS1 ↦ ?_⟩)
      · rintro rfl; exact huh (inner_zero_right u)
      · have hh0 : h ≠ 0 := by rintro rfl; exact huh (inner_zero_right u)
        obtain ⟨k, hk, rfl⟩ := hT.surjOn hS
        have hk_mem : k ∈ Finset.Icc n₀ k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
        have horth := Submodule.starProjection_inner_eq_zero u (T k h)
          (mem_approxSubspace_of_mem_Icc hk_mem h)
        change ⟪u - optimalApproximant T n₀ k h u, T k h⟫_ℂ = 0 at horth
        rw [hstab k hk, optimalApproximant_base hT h u, inner_sub_left, inner_smul_left,
          hF.inner_apply_eq_zero_of_isAlephFor hu h hS hS1, zero_sub, neg_eq_zero,
          mul_eq_zero] at horth
        have hc_ne : starRingEnd ℂ (⟪h, u⟫_ℂ / (‖h‖ ^ 2 : ℂ)) ≠ 0 := by
          intro hc0
          have hdiv0 : ⟪h, u⟫_ℂ / (‖h‖ ^ 2 : ℂ) = 0 :=
            (starRingEnd ℂ).injective (hc0.trans (map_zero _).symm)
          have hhu0 : ⟪h, u⟫_ℂ = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right
            (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh0)))
          exact huh (by rw [← inner_conj_symm, hhu0, map_zero])
        exact inner_eq_zero_symm.mp (horth.resolve_left hc_ne)
  · rintro (huh | hh) N hN
    · have hzero (M : ℕ) : optimalApproximant T n₀ M h u = 0 := by
        refine (Submodule.starProjection_apply_eq_zero_iff (approxSubspace T n₀ M h)).mpr ?_
        refine (Submodule.mem_orthogonal _ u).mpr fun w hw ↦ inner_eq_zero_symm.mp ?_
        obtain ⟨c, rfl⟩ := mem_approxSubspace_iff_exists_sum.mp hw
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [inner_smul_right, mul_eq_zero]
        right
        by_cases hjn : j = n₀
        · rw [hjn, hT.apply_base, one_apply_eq_self]; exact huh
        · have hlt : n₀ < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 (Ne.symm hjn)
          exact hF.inner_apply_eq_zero_of_isAlephFor hu h
            (hT.mem_of_le hlt.le) (hT.ne_one_of_lt hlt)
      rw [hzero N, hzero n₀]
    · exact hF.optimalApproximant_eq_base_of_isInnerFor hT hu hh hN

/-- Stabilization characterization of inner vectors when `⟪u, h⟫_ℂ ≠ 0`: `h` is `F`-inner if and
only if `optimalApproximant T n₀ N h u = optimalApproximant T n₀ n₀ h u` for all `N ≥ n₀`. -/
theorem IsForwardOperatorMonoid.isInnerFor_iff_forall_optimalApproximant_eq_base
    (hF : IsForwardOperatorMonoid F) (hT : IsForwardEnumeration F n₀ T)
    {u h : H} (hu : IsAlephFor F u) (huh : ⟪u, h⟫_ℂ ≠ 0) :
    IsInnerFor F h ↔
      ∀ N, n₀ ≤ N → optimalApproximant T n₀ N h u = optimalApproximant T n₀ n₀ h u := by
  rw [hF.forall_optimalApproximant_eq_base_iff hT hu, or_iff_right huh]

end AlephApproximants

end OptimalApproximants

/-! ### Hardy space counterexamples and normal-system witness -/

section HardyCounterexamples

open TauCeti TauCeti.HardySpace

private lemma inner_hardyBasis (m n : ℕ) :
    ⟪hardyBasis m, hardyBasis n⟫_ℂ = if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp hardyBasis.orthonormal m n

private lemma isForwardEnumeration_hardyShiftMonoid :
    IsForwardEnumeration hardyShiftMonoid 0 (fun j : ℕ ↦ hardyShift ^ j) := by
  rw [hardyShiftMonoid_def]
  refine isForwardEnumeration_iterateSet fun j k hpow ↦ ?_
  have h0 := DFunLike.congr_fun hpow (hardyBasis 0)
  rw [hardyShift_pow_hardyBasis, hardyShift_pow_hardyBasis, add_zero, add_zero] at h0
  exact hardyBasis.orthonormal.linearIndependent.injective h0

/-- The outer vector `hardyBasis 0 - hardyBasis 1` ($1 - z$) is cyclic for `hardyShiftMonoid`,
yet no single fixed scalar sequence `c : ℕ → ℂ` has partial sums
`∑ j ∈ Finset.Icc 0 N, c j • S^j (e_0 - e_1)` converging to `hardyBasis 0`. -/
theorem isCyclicFor_and_not_exists_seq_tendsto_hardyShiftMonoid :
    IsCyclicFor hardyShiftMonoid (hardyBasis 0 - hardyBasis 1) ∧
      ¬ ∃ c : ℕ → ℂ, Filter.Tendsto
        (fun N ↦ ∑ j ∈ Finset.Icc 0 N, c j • (hardyShift ^ j) (hardyBasis 0 - hardyBasis 1))
        Filter.atTop (𝓝 (hardyBasis 0)) := by
  refine ⟨isCyclicFor_hardyShiftMonoid_sub_hardyBasis_zero_one, ?_⟩
  rintro ⟨c, hc⟩
  let s : ℕ → HardySpace :=
    fun N ↦ ∑ j ∈ Finset.Icc 0 N, c j • (hardyShift ^ j) (hardyBasis 0 - hardyBasis 1)
  have hs_range (N : ℕ) :
      s N = ∑ j ∈ Finset.range (N + 1), c j • (hardyBasis j - hardyBasis (j + 1)) := by
    have hset : Finset.Icc 0 N = Finset.range (N + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    dsimp only [s]; rw [hset]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub, hardyShift_pow_hardyBasis, hardyShift_pow_hardyBasis, add_zero]
  have hc0 : c 0 = 1 := by
    have hev : (fun N ↦ ⟪hardyBasis 0, s N⟫_ℂ) =ᶠ[atTop] fun _ ↦ c 0 := by
      refine Eventually.of_forall fun N ↦ ?_
      dsimp only
      rw [hs_range N, inner_sum, Finset.sum_eq_single 0]
      · simp only [inner_smul_right, inner_sub_right, inner_hardyBasis, ↓reduceIte]
        norm_num
      · intro j _ hj0
        simp only [inner_smul_right, inner_sub_right, inner_hardyBasis, hj0.symm, ↓reduceIte,
          Nat.zero_ne_add_one, sub_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0
    have ht0 : Tendsto (fun N ↦ ⟪hardyBasis 0, s N⟫_ℂ)
        atTop (𝓝 ⟪hardyBasis 0, hardyBasis 0⟫_ℂ) :=
      ((innerSL ℂ (hardyBasis 0)).continuous.tendsto (hardyBasis 0)).comp hc
    simp only [inner_hardyBasis, ↓reduceIte] at ht0
    exact tendsto_nhds_unique tendsto_const_nhds (ht0.congr' hev)
  have hstep (k : ℕ) : c (k + 1) = c k := by
    have hev : (fun N ↦ ⟪hardyBasis (k + 1), s N⟫_ℂ) =ᶠ[atTop] fun _ ↦ c (k + 1) - c k := by
      filter_upwards [eventually_ge_atTop (k + 1)] with N hN
      rw [hs_range N, inner_sum]
      simp_rw [inner_smul_right, inner_sub_right, mul_sub, Finset.sum_sub_distrib, inner_hardyBasis]
      have h1 : ∑ j ∈ Finset.range (N + 1), c j * (if k + 1 = j then (1 : ℂ) else 0) =
          c (k + 1) := by
        rw [Finset.sum_eq_single (k + 1)]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hk1; exact absurd (Finset.mem_range.mpr (by omega)) hk1
      have h2 : ∑ j ∈ Finset.range (N + 1), c j * (if k + 1 = j + 1 then (1 : ℂ) else 0) =
          c k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hk0; exact absurd (Finset.mem_range.mpr (by omega)) hk0
      rw [h1, h2]
    have htk : Tendsto (fun N ↦ ⟪hardyBasis (k + 1), s N⟫_ℂ)
        atTop (𝓝 ⟪hardyBasis (k + 1), hardyBasis 0⟫_ℂ) :=
      ((innerSL ℂ (hardyBasis (k + 1))).continuous.tendsto (hardyBasis 0)).comp hc
    simp only [inner_hardyBasis, Nat.add_one_ne_zero, ↓reduceIte] at htk
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (htk.congr' hev))
  have hcall : ∀ j : ℕ, c j = 1 := Nat.rec hc0 fun k ih ↦ (hstep k).trans ih
  have hnorm_one (N : ℕ) : ‖s N - hardyBasis 0‖ = 1 := by
    have htel : s N = hardyBasis 0 - hardyBasis (N + 1) := by
      rw [hs_range N]; simp_rw [hcall, one_smul]
      exact Finset.sum_range_sub' hardyBasis (N + 1)
    rw [htel, sub_sub_cancel_left, norm_neg, hardyBasis.orthonormal.1 (N + 1)]
  have hnorm_zero : Tendsto (fun N ↦ ‖s N - hardyBasis 0‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hc
  simp_rw [hnorm_one] at hnorm_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm_zero)

/-- For `h = hardyBasis 1 + hardyBasis 2` and the aleph vector `u = hardyBasis 0`, `h ≠ 0` and
`optimalApproximant (fun j ↦ hardyShift ^ j) 0 N h u` equals
`optimalApproximant (fun j ↦ hardyShift ^ j) 0 0 h u` for all `N ≥ 0` (since `⟪u, h⟫_ℂ = 0`),
yet `h` is not inner for `hardyShiftMonoid`. -/
theorem not_isInnerFor_and_forall_optimalApproximant_eq_base_hardyShiftMonoid :
    hardyBasis 1 + hardyBasis 2 ≠ 0 ∧
    (∀ N, 0 ≤ N →
      optimalApproximant (fun j ↦ hardyShift ^ j) 0 N
        (hardyBasis 1 + hardyBasis 2) (hardyBasis 0) =
      optimalApproximant (fun j ↦ hardyShift ^ j) 0 0
        (hardyBasis 1 + hardyBasis 2) (hardyBasis 0)) ∧
    ¬ IsInnerFor hardyShiftMonoid (hardyBasis 1 + hardyBasis 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 : ⟪hardyBasis 1, hardyBasis 1 + hardyBasis 2⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    simp only [inner_add_right, inner_hardyBasis] at h1
    norm_num at h1
  · refine (isForwardOperatorMonoid_hardyShiftMonoid.forall_optimalApproximant_eq_base_iff
      isForwardEnumeration_hardyShiftMonoid isAlephFor_hardyShiftMonoid_hardyBasis_zero).mpr
      (Or.inl ?_)
    simp only [inner_add_right, inner_hardyBasis]
    norm_num
  · intro hinner
    have hS_ne : hardyShift ≠ 1 :=
      isForwardEnumeration_hardyShiftMonoid.ne_one_of_lt (j := 1) zero_lt_one
    have horth := hinner.inner_left_eq_zero
      (isForwardEnumeration_hardyShiftMonoid.mem_of_le (j := 1) (Nat.zero_le 1)) hS_ne
    rw [pow_one, map_add, hardyShift_hardyBasis, hardyShift_hardyBasis] at horth
    simp only [inner_add_left, inner_add_right, inner_hardyBasis] at horth
    norm_num at horth

/-- For `h = hardyBasis 0 + Complex.I • hardyBasis 1` and `σ = hardyBasis 1` at `n₀ = 0, N = 1`,
the unique coefficient pair `(c 0, c 1)` representing
`optimalApproximant (fun j ↦ hardyShift ^ j) 0 1 h σ` satisfies the normal equations with Gram
entries `⟪(hardyShift ^ k) h, (hardyShift ^ j) h⟫_ℂ`, whereas the transposed entries
`⟪(hardyShift ^ j) h, (hardyShift ^ k) h⟫_ℂ` fail at `k = 0`. -/
theorem printedGramMatrix_ne_normalRhs_hardyShift :
    let h : HardySpace := hardyBasis 0 + Complex.I • hardyBasis 1
    let σ : HardySpace := hardyBasis 1
    ∃ c : ℕ → ℂ,
      optimalApproximant (fun j ↦ hardyShift ^ j) 0 1 h σ =
        ∑ j ∈ Finset.Icc 0 1, c j • (hardyShift ^ j) h ∧
      (∀ c' : ℕ → ℂ,
        optimalApproximant (fun j ↦ hardyShift ^ j) 0 1 h σ =
          ∑ j ∈ Finset.Icc 0 1, c' j • (hardyShift ^ j) h →
        c' 0 = c 0 ∧ c' 1 = c 1) ∧
      (∀ k ∈ Finset.Icc 0 1,
        ∑ j ∈ Finset.Icc 0 1, c j * ⟪(hardyShift ^ k) h, (hardyShift ^ j) h⟫_ℂ =
          ⟪(hardyShift ^ k) h, σ⟫_ℂ) ∧
      ∑ j ∈ Finset.Icc 0 1, c j * ⟪(hardyShift ^ j) h, (hardyShift ^ 0) h⟫_ℂ ≠
        ⟪(hardyShift ^ 0) h, σ⟫_ℂ := by
  intro h σ
  have hIcc : Finset.Icc (0 : ℕ) 1 = {0, 1} := by decide
  have hSh_eq : hardyShift h = hardyBasis 1 + Complex.I • hardyBasis 2 := by
    simp [h, map_add, map_smul]
  have hh_norm : ⟪h, h⟫_ℂ = 2 := by
    simp only [h, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_hardyBasis]; simp; norm_num
  have hSh_norm : ⟪hardyShift h, hardyShift h⟫_ℂ = 2 := by
    simp only [hSh_eq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_hardyBasis]; simp; norm_num
  have hh_Sh : ⟪h, hardyShift h⟫_ℂ = -Complex.I := by
    simp only [h, hSh_eq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_hardyBasis]; simp
  have hSh_h : ⟪hardyShift h, h⟫_ℂ = Complex.I := by rw [← inner_conj_symm, hh_Sh]; simp
  have hh_σ : ⟪h, σ⟫_ℂ = -Complex.I := by
    simp only [h, σ, inner_add_left, inner_smul_left, inner_hardyBasis]; simp
  have hSh_σ : ⟪hardyShift h, σ⟫_ℂ = 1 := by
    simp only [hSh_eq, σ, inner_add_left, inner_smul_left, inner_hardyBasis]; simp
  let c : ℕ → ℂ := fun j ↦ if j = 0 then -Complex.I / 3 else 1 / 3
  have hnorm_eq : ∀ k ∈ Finset.Icc 0 1,
      ∑ j ∈ Finset.Icc 0 1, c j * ⟪(hardyShift ^ k) h, (hardyShift ^ j) h⟫_ℂ =
        ⟪(hardyShift ^ k) h, σ⟫_ℂ := by
    intro k hk; rw [hIcc] at hk ⊢; rw [Finset.sum_pair zero_ne_one]
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · simp only [c, ↓reduceIte, one_ne_zero, pow_zero, pow_one, one_apply_eq_self,
        hh_norm, hh_Sh, hh_σ]; ring
    · rw [Finset.mem_singleton.mp hk1]
      simp only [c, ↓reduceIte, one_ne_zero, pow_zero, pow_one, one_apply_eq_self,
        hSh_h, hSh_norm, hSh_σ]
      ring_nf; rw [Complex.I_sq]; ring
  have hopt : optimalApproximant (fun j ↦ hardyShift ^ j) 0 1 h σ =
      ∑ j ∈ Finset.Icc 0 1, c j • (hardyShift ^ j) h :=
    ((sum_mul_inner_eq_iff_eq_optimalApproximant
      (fun j ↦ hardyShift ^ j) 0 1 h σ c).mpr hnorm_eq).symm
  refine ⟨c, hopt, ?_, hnorm_eq, ?_⟩
  · intro c' hc'
    have hdiff : (c' 0 - c 0) • h + (c' 1 - c 1) • hardyShift h = 0 := by
      have heq := hc'.symm.trans hopt
      rw [hIcc, Finset.sum_pair zero_ne_one, Finset.sum_pair zero_ne_one, pow_zero, pow_one,
        one_apply_eq_self] at heq
      rw [sub_smul, sub_smul, sub_add_sub_comm, heq, sub_self]
    have h0 : ⟪hardyBasis 0, (c' 0 - c 0) • h + (c' 1 - c 1) • hardyShift h⟫_ℂ = 0 := by
      rw [hdiff, inner_zero_right]
    have h2 : ⟪hardyBasis 2, (c' 0 - c 0) • h + (c' 1 - c 1) • hardyShift h⟫_ℂ = 0 := by
      rw [hdiff, inner_zero_right]
    simp only [h, hSh_eq, inner_add_right, inner_smul_right, inner_hardyBasis] at h0 h2
    have h0' : c' 0 - c 0 = 0 := by norm_num at h0; exact h0
    have h2' : c' 1 - c 1 = 0 := by norm_num at h2; exact h2
    exact ⟨sub_eq_zero.mp h0', sub_eq_zero.mp h2'⟩
  · rw [hIcc, Finset.sum_pair zero_ne_one]
    simp only [c, ↓reduceIte, one_ne_zero, pow_zero, pow_one, one_apply_eq_self,
      hh_norm, hSh_h, hh_σ]
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him

end HardyCounterexamples

end Papers.arxiv_2409_16489
