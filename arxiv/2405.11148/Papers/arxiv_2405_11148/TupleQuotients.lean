module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Papers.arxiv_2405_11148.RenormingConstruction

import PaperLib.Topology.ContinuousMap.Cocompact.Density

/-!
# Section 4 (Part 2a): Tuple Quotient Spaces, `ζ`-Matrix Rows, and Exceptional Tuples

Formalizes the quotient-space framework, upper-triangular row functionals `z_k^*`, almost
equivalence, and `\label{l:pq-exceptional}` from Section 4 of Timur Oikhberg and Mary Angelica
Tursi, *Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`.

## Main declarations

- `vanishSubmodule`, `isClosed_vanishSubmodule`, `TupleQuotient`, `tupleQuotientToPi`,
  `IsNTildeTuple.injective`, `IsNTuple.injective`, `tupleQuotientEquivPi`, `evalQuotient`,
  `quotientLinearComb`, `dual_norm_quotient_eq_evalRenormed`, `norm_quotientLinearComb_eq`
- `zetaMatrixOfTuple`, `zetaMatrixOfTuple_bounds`, `quotientRowFunctional`, `zStarRow`,
  `norm_zStarRow_le_one`
- `IsAlmostEquiv`, `IsPQExceptional`, `IsPQEExceptional`, `finite_orbitClosure_pqExceptional`,
  `finite_orbitClosure_pqeExceptional`, `exists_disjoint_nbhd_avoiding_pqExceptional`,
  `exists_disjoint_nbhd_avoiding_pqeExceptional`

## Source correspondence

- `\label{eq:z-k-*}` (`arXiv:2405.11148v1`, Sec. 4, L1239–1246): `vanishSubmodule`,
  `TupleQuotient`, `tupleQuotientEquivPi`, `zetaMatrixOfTuple`, `zStarRow`.
- `\label{l:pq-exceptional}` (`arXiv:2405.11148v1`, Sec. 4, L1251–1289): `IsAlmostEquiv`,
  `IsPQExceptional`, `IsPQEExceptional`, `exists_disjoint_nbhd_avoiding_pqExceptional`,
  `exists_disjoint_nbhd_avoiding_pqeExceptional`.

## Formalization Notes

- In `\label{l:pq-exceptional}` (`arXiv:2405.11148v1`, L1267), the statement assumes $s \in N$
  rather than $s \in \widetilde{N}$ and excludes only tuples of the form
  $(t_i^{\gamma_0}, \ldots, t_{i+n-1}^{\gamma_{n-1}}, t_{i+n}^\gamma)$ rather than all
  $t' \in N$ with $\iota(t') = (i, \ldots, i+n)$. Requiring $s \in \widetilde{N}$ and
  `¬ ∃ t', IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t'` repairs the statement.
-/

public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace
open scoped Topology ZeroAtInfty

/-! ### 1. Quotient spaces `Z_s`, linear equivalence, and dual-norm bridge -/

section QuotientSpace

variable {X : Type*} [TopologicalSpace X]

section

variable (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N)

/-- Closed submodule `I_s` of `RenormedLattice N hN` of functions vanishing on `s`. -/
@[expose] def vanishSubmodule {m : ℕ} (s : Fin m → X) : Submodule ℝ (RenormedLattice N hN) where
  carrier := {y : RenormedLattice N hN | ∀ k : Fin m, y.val (s k) = 0}
  add_mem' hx hy k := by simp [hx k, hy k]
  zero_mem' _ := by simp
  smul_mem' c x hx k := by simp [hx k]

theorem vanishSubmodule_def {m : ℕ} (s : Fin m → X) :
    (vanishSubmodule N hN s : Set (RenormedLattice N hN)) =
      {y : RenormedLattice N hN | ∀ k : Fin m, y.val (s k) = 0} := rfl

@[simp, grind =] theorem mem_vanishSubmodule_iff {m : ℕ} (s : Fin m → X)
    (y : RenormedLattice N hN) : y ∈ vanishSubmodule N hN s ↔ ∀ k : Fin m, y.val (s k) = 0 :=
  Iff.rfl

/-- `vanishSubmodule N hN s` is closed in `RenormedLattice N hN`. -/
theorem isClosed_vanishSubmodule {m : ℕ} (s : Fin m → X) :
    IsClosed (vanishSubmodule N hN s : Set (RenormedLattice N hN)) := by
  have h_eq : (vanishSubmodule N hN s : Set (RenormedLattice N hN)) =
      ⋂ k : Fin m, ((evalRenormed N hN (s k)).ker : Set (RenormedLattice N hN)) := by
    ext y; simp [SetLike.mem_coe]
  exact h_eq ▸ isClosed_iInter fun k ↦ (evalRenormed N hN (s k)).isClosed_ker

/-- Quotient normed space `Z_s = RenormedLattice N hN ⧸ vanishSubmodule N hN s`. -/
abbrev TupleQuotient {m : ℕ} (s : Fin m → X) : Type _ :=
  RenormedLattice N hN ⧸ vanishSubmodule N hN s

/-- Canonical continuous linear map `TupleQuotient N hN s →L[ℝ] (Fin m → ℝ)`. -/
@[expose] noncomputable def tupleQuotientToPi {m : ℕ} (s : Fin m → X) :
    TupleQuotient N hN s →L[ℝ] (Fin m → ℝ) :=
  (vanishSubmodule N hN s).liftQL (ContinuousLinearMap.pi fun k ↦ evalRenormed N hN (s k))
    fun _ hy ↦ by ext k; simpa using hy k

theorem tupleQuotientToPi_def {m : ℕ} (s : Fin m → X) : tupleQuotientToPi N hN s =
    (vanishSubmodule N hN s).liftQL (ContinuousLinearMap.pi fun k ↦ evalRenormed N hN (s k))
      fun _ hy ↦ by ext k; simpa using hy k := rfl

@[simp, grind =] theorem tupleQuotientToPi_mk {m : ℕ} (s : Fin m → X)
    (y : RenormedLattice N hN) :
    tupleQuotientToPi N hN s (Submodule.Quotient.mk y) = fun k ↦ y.val (s k) := by
  ext k; simp [tupleQuotientToPi]

/-- `tupleQuotientToPi N hN s` is injective for every tuple `s : Fin m → X`. -/
theorem tupleQuotientToPi_injective {m : ℕ} (s : Fin m → X) :
    Function.Injective (tupleQuotientToPi N hN s) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (Submodule.Quotient.mk_eq_zero _).mpr fun k ↦ congrFun (by simpa using hq) k

/-- Coordinate point-evaluation functional on `TupleQuotient N hN s` at `s k`. -/
@[expose] noncomputable def evalQuotient {m : ℕ} (s : Fin m → X) (k : Fin m) :
    StrongDual ℝ (TupleQuotient N hN s) :=
  (vanishSubmodule N hN s).liftQL (evalRenormed N hN (s k)) fun _ hy ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, evalRenormed_apply]; exact hy k

theorem evalQuotient_def {m : ℕ} (s : Fin m → X) (k : Fin m) : evalQuotient N hN s k =
    (vanishSubmodule N hN s).liftQL (evalRenormed N hN (s k)) fun _ hy ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, evalRenormed_apply]; exact hy k := rfl

@[simp, grind =] theorem evalQuotient_mk {m : ℕ} (s : Fin m → X) (k : Fin m)
    (y : RenormedLattice N hN) : evalQuotient N hN s k (Submodule.Quotient.mk y) = y.val (s k) := by
  simp [evalQuotient]

/-- Finite linear combination `∑ k, β k • evalQuotient N hN s k` in `(TupleQuotient N hN s)*`. -/
@[expose] noncomputable def quotientLinearComb {m : ℕ} (s : Fin m → X) (β : Fin m → ℝ) :
    StrongDual ℝ (TupleQuotient N hN s) := ∑ k : Fin m, β k • evalQuotient N hN s k

theorem quotientLinearComb_def {m : ℕ} (s : Fin m → X) (β : Fin m → ℝ) :
    quotientLinearComb N hN s β = ∑ k : Fin m, β k • evalQuotient N hN s k := rfl

/-- Dual-norm equality between `φ` on `TupleQuotient N hN s` and `φ.comp mkQL`. -/
theorem dual_norm_quotient_comp_mkQL {m : ℕ} (s : Fin m → X)
    (φ : StrongDual ℝ (TupleQuotient N hN s)) : ‖φ‖ = ‖φ.comp (vanishSubmodule N hN s).mkQL‖ := by
  let ψ : StrongDual ℝ (RenormedLattice N hN) := φ.comp (vanishSubmodule N hN s).mkQL
  refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound ψ (norm_nonneg φ) fun y ↦
    (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (Submodule.Quotient.norm_mk_le _ y) (norm_nonneg φ)))
  refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg ψ) fun q ↦
    le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (‖ψ‖ + 1)
  obtain ⟨y, rfl, hy_lt⟩ :=
    Submodule.Quotient.norm_mk_lt q (div_pos hε (by linarith [norm_nonneg ψ]) : 0 < δ)
  have h1 : ‖φ (Submodule.Quotient.mk y)‖ ≤ ‖ψ‖ * ‖y‖ := ψ.le_opNorm y
  have h2 : ‖ψ‖ * ‖y‖ ≤ ‖ψ‖ * (‖(Submodule.Quotient.mk y : TupleQuotient N hN s)‖ + δ) :=
    mul_le_mul_of_nonneg_left hy_lt.le (norm_nonneg ψ)
  have h3 : ‖ψ‖ * δ < ε := by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by linarith [norm_nonneg ψ])]
    nlinarith [norm_nonneg ψ, hε]
  linarith

end

section

variable [LocallyCompactSpace X] [T2Space X]

/-- Any tuple in `\widetilde{N}` is injective when point orbit closures are pairwise disjoint. -/
theorem IsNTildeTuple.injective {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {t₀ : ℕ → X}
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {s : Fin (n + 1) → X} (hs : IsNTildeTuple G t₀ i n s) :
    Function.Injective s := fun j k hjk ↦ by
  by_contra hne
  exact (Set.disjoint_left.mp (hdisj fun h ↦ hne (Fin.ext (by omega)))) (hs.2 j) (hjk ▸ hs.2 k)

/-- Any tuple in `N` is injective when point orbit closures are pairwise disjoint. -/
theorem IsNTuple.injective {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X}
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) :
    Function.Injective t := ht.isNTildeTuple.injective hdisj

section

variable (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N)

/-- Canonical `ℝ`-linear equivalence `TupleQuotient N hN s ≃ₗ[ℝ] (Fin m → ℝ)` for an injective
tuple `s : Fin m → X` on a locally compact Hausdorff space. -/
@[expose] noncomputable def tupleQuotientEquivPi {m : ℕ} {s : Fin m → X}
    (hs : Function.Injective s) : TupleQuotient N hN s ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofBijective (tupleQuotientToPi N hN s).toLinearMap
    ⟨tupleQuotientToPi_injective N hN s, fun v ↦ by
      classical
      choose e he1 he0 _ using fun k : Fin m ↦
        ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen
          ((Finset.univ.erase k).image s).finite_toSet.isClosed.isOpen_compl (by
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_erase,
              ne_eq, not_exists, not_and]; exact fun j hj hjs ↦ hj.1 (hs hjs))
      refine ⟨Submodule.Quotient.mk (RenormedLattice.ofVal (∑ k, v k • e k)), ?_⟩
      change tupleQuotientToPi N hN s _ = v; rw [tupleQuotientToPi_mk]; ext j
      simp only [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [he0 k (s j) (by simpa using ⟨j, hkj.symm, rfl⟩), mul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), he1 j, mul_one]⟩

@[simp, grind =] theorem tupleQuotientEquivPi_mk {m : ℕ} {s : Fin m → X}
    (hs : Function.Injective s) (y : RenormedLattice N hN) :
    tupleQuotientEquivPi N hN hs (Submodule.Quotient.mk y) = fun k ↦ y.val (s k) :=
  tupleQuotientToPi_mk N hN s y

theorem tupleQuotientEquivPi_symm_eq_mk_iff {m : ℕ} {s : Fin m → X} (hs : Function.Injective s)
    (v : Fin m → ℝ) (y : RenormedLattice N hN) :
    (tupleQuotientEquivPi N hN hs).symm v = Submodule.Quotient.mk y ↔
      ∀ k : Fin m, y.val (s k) = v k := by
  rw [(tupleQuotientEquivPi N hN hs).symm_apply_eq, tupleQuotientEquivPi_mk]
  exact ⟨fun h k ↦ congrFun h.symm k, fun h ↦ funext fun k ↦ (h k).symm⟩

@[simp, grind =] theorem evalQuotient_symm_apply {m : ℕ} {s : Fin m → X}
    (hs : Function.Injective s) (k : Fin m) (v : Fin m → ℝ) :
    evalQuotient N hN s k ((tupleQuotientEquivPi N hN hs).symm v) = v k := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ ((tupleQuotientEquivPi N hN hs).symm v)
  rw [← hy, evalQuotient_mk]; exact ((tupleQuotientEquivPi_symm_eq_mk_iff N hN hs v y).mp hy.symm) k

@[simp, grind =] theorem quotientLinearComb_symm_apply {m : ℕ} {s : Fin m → X}
    (hs : Function.Injective s) (β v : Fin m → ℝ) :
    quotientLinearComb N hN s β ((tupleQuotientEquivPi N hN hs).symm v) =
      ∑ k : Fin m, β k * v k := by simp [quotientLinearComb]

/-- Quotient-dual norm bridge: any `φ : StrongDual ℝ (TupleQuotient N hN s)` with coordinates
`β` has the same dual norm as `∑ k, β k • evalRenormed N hN (s k)`. -/
theorem dual_norm_quotient_eq_evalRenormed {m : ℕ} {s : Fin m → X} (hs : Function.Injective s)
    (β : Fin m → ℝ) (φ : StrongDual ℝ (TupleQuotient N hN s))
    (hφ : ∀ v : Fin m → ℝ, φ ((tupleQuotientEquivPi N hN hs).symm v) = ∑ k : Fin m, β k * v k) :
    ‖φ‖ = ‖∑ k : Fin m, β k • evalRenormed N hN (s k)‖ := by
  rw [dual_norm_quotient_comp_mkQL N hN s φ]; congr 1; ext y
  have hy : (vanishSubmodule N hN s).mkQL y =
      (tupleQuotientEquivPi N hN hs).symm (fun k ↦ y.val (s k)) := by
    apply (tupleQuotientEquivPi N hN hs).injective; simp
  change φ ((vanishSubmodule N hN s).mkQL y) = (∑ k : Fin m, β k • evalRenormed N hN (s k)) y
  rw [hy, hφ]; simp [smul_eq_mul]

end

/-- Norm of `quotientLinearComb N hN s β` equals `‖∑ k, β k • evalRenormed N hN (s k)‖`. -/
theorem norm_quotientLinearComb_eq (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N) {m : ℕ}
    {s : Fin m → X} (hs : Function.Injective s) (β : Fin m → ℝ) :
    ‖quotientLinearComb N hN s β‖ = ‖∑ k : Fin m, β k • evalRenormed N hN (s k)‖ :=
  dual_norm_quotient_eq_evalRenormed N hN hs β (quotientLinearComb N hN s β)
    (quotientLinearComb_symm_apply N hN hs β)

end

end QuotientSpace

/-! ### 2. Upper-triangular `ζ`-matrix, shifted row functionals `z_k^*`, and bounds -/

section ZetaMatrix

theorem abs_add_sum_mul_le {ι : Type*} (S : Finset ι) {a : ℝ} (ha : 0 ≤ a)
    {c : ι → ℝ} (hc : ∀ j ∈ S, 0 ≤ c j) (x : ℝ) (y : ι → ℝ) :
    |a * x + ∑ j ∈ S, c j * y j| ≤ a * |x| + ∑ j ∈ S, c j * |y j| :=
  (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg ha])
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj ↦ by rw [abs_mul, abs_of_nonneg (hc j hj)])))

section

variable {X : Type*} (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)

theorem b_cast_eq {n₁ n₂ : ℕ} (h : n₁ = n₂) (p : ℕ) (s₁ : Fin (n₁ + 1) → X)
    (s₂ : Fin (n₂ + 1) → X) (hs : ∀ k : Fin (n₁ + 1), s₁ k = s₂ (k.cast (congrArg (· + 1) h))) :
    b p s₁ = b p s₂ := by subst h; congr 1; ext k; exact hs k

/-- Strictly upper-triangular matrix entries `ζ_{jk}(t) = b(t|_j^k)⁻¹` for `j < k` (`0` else). -/
@[expose] noncomputable def zetaMatrixOfTuple {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X)
    (j k : Fin (n + 1)) : ℝ :=
  if h : j < k then (b (i + j.1) (tupleSlice t j.1 k.1 h.le (Fin.is_le k)))⁻¹ else 0

theorem zetaMatrixOfTuple_def {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (j k : Fin (n + 1)) :
    zetaMatrixOfTuple b i t j k =
      if h : j < k then (b (i + j.1) (tupleSlice t j.1 k.1 h.le (Fin.is_le k)))⁻¹ else 0 := rfl

theorem zetaMatrixOfTuple_of_lt {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) {j k : Fin (n + 1)}
    (h : j < k) : zetaMatrixOfTuple b i t j k =
      (b (i + j.1) (tupleSlice t j.1 k.1 h.le (Fin.is_le k)))⁻¹ := by simp [zetaMatrixOfTuple, h]

theorem zetaMatrixOfTuple_of_not_lt {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) {j k : Fin (n + 1)}
    (h : ¬ j < k) : zetaMatrixOfTuple b i t j k = 0 := by simp [zetaMatrixOfTuple, h]

theorem zetaMatrixOfTuple_zero_last {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (t : Fin (n + 1) → X) :
    zetaMatrixOfTuple b i t 0 (Fin.last n) = (b i t)⁻¹ := by
  have h0n : (0 : Fin (n + 1)) < Fin.last n :=
    Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by simp; omega))
  rw [zetaMatrixOfTuple_of_lt b i t h0n]
  exact congrArg Inv.inv
    (b_cast_eq b (Nat.sub_zero n) i _ _ fun _ ↦ congrArg t (Fin.ext (Nat.zero_add _)))

end

/-- Uniform superdiagonal decay bound `0 ≤ zetaMatrixOfTuple b i t j k ≤ 9 ^ (4 - 3 * (k + 1))`. -/
theorem zetaMatrixOfTuple_bounds {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
    {C : ℝ} {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ}
    {c : ℕ → ℕ → ℕ} (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {j k : Fin (n + 1)}
    (hjk : j < k) : 0 ≤ zetaMatrixOfTuple b i t j k ∧
      zetaMatrixOfTuple b i t j k ≤ (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1)) := by
  rw [zetaMatrixOfTuple_of_lt b i t hjk]; have hslice := ht.slice hjk (Fin.is_le k)
  refine ⟨inv_nonneg.mpr (hcomb.b_pos hslice).le, ?_⟩
  have hpow := (zpow_le_zpow_right₀ hcomb.one_le_L
    (by have : j.1 < k.1 := hjk; omega :
      3 * ((k : ℤ) + 1) - 4 ≤ 3 * ((i + j.1 + (k.1 - j.1) : ℕ) : ℤ) - 1)).trans
    (hcomb.pow_le_b hslice)
  have h9_le : (9 : ℝ) ^ (3 * ((k : ℤ) + 1) - 4) ≤ L ^ (3 * ((k : ℤ) + 1) - 4) := by
    have : j.1 < k.1 := hjk; lift (3 * ((k : ℤ) + 1) - 4) to ℕ using (by omega) with m hm
    rw [zpow_natCast, zpow_natCast]; exact pow_le_pow_left₀ (by norm_num) hcomb.nine_lt_L.le m
  calc (b (i + j.1) (tupleSlice t j.1 k.1 hjk.le (Fin.is_le k)))⁻¹
      ≤ ((9 : ℝ) ^ (3 * ((k : ℤ) + 1) - 4))⁻¹ :=
        inv_anti₀ (zpow_pos (by norm_num) _) (h9_le.trans hpow)
    _ = (9 : ℝ) ^ (4 - 3 * ((k : ℤ) + 1)) := by rw [← zpow_neg]; congr 1; ring

section

variable {X : Type*} [TopologicalSpace X] (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N)

/-- Row functional `z_k^*` on `TupleQuotient N hN s` built from `lam` and `zeta`. -/
@[expose] noncomputable def quotientRowFunctional {n : ℕ} (s : Fin (n + 1) → X)
    (lam : Fin (n + 1) → ℝ) (zeta : Fin (n + 1) → Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    StrongDual ℝ (TupleQuotient N hN s) :=
  lam k • evalQuotient N hN s k + ∑ j ∈ Finset.univ.filter (k < ·), zeta k j • evalQuotient N hN s j

theorem quotientRowFunctional_def {n : ℕ} (s : Fin (n + 1) → X) (lam : Fin (n + 1) → ℝ)
    (zeta : Fin (n + 1) → Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    quotientRowFunctional N hN s lam zeta k = lam k • evalQuotient N hN s k +
      ∑ j ∈ Finset.univ.filter (k < ·), zeta k j • evalQuotient N hN s j := rfl

@[simp, grind =] theorem quotientRowFunctional_mk {n : ℕ} (s : Fin (n + 1) → X)
    (lam : Fin (n + 1) → ℝ) (zeta : Fin (n + 1) → Fin (n + 1) → ℝ) (k : Fin (n + 1))
    (y : RenormedLattice N hN) :
    quotientRowFunctional N hN s lam zeta k (Submodule.Quotient.mk y) =
      lam k * y.val (s k) + ∑ j ∈ Finset.univ.filter (k < ·), zeta k j * y.val (s j) := by
  simp [quotientRowFunctional]

/-- Row functional `z_k^*` on `TupleQuotient N hN t` associated with `t : Fin (n + 1) → X`. -/
@[expose] noncomputable def zStarRow (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (k : Fin (n + 1)) :
    StrongDual ℝ (TupleQuotient N hN t) :=
  quotientRowFunctional N hN t (fun m ↦ lam (i + m.1)) (zetaMatrixOfTuple b i t) k

theorem zStarRow_def (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) {n : ℕ} (i : ℕ)
    (t : Fin (n + 1) → X) (k : Fin (n + 1)) : zStarRow N hN lam b i t k =
      quotientRowFunctional N hN t (fun m ↦ lam (i + m.1)) (zetaMatrixOfTuple b i t) k := rfl

@[simp, grind =] theorem zStarRow_mk (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (k : Fin (n + 1)) (y : RenormedLattice N hN) :
    zStarRow N hN lam b i t k (Submodule.Quotient.mk y) = lam (i + k.1) * y.val (t k) +
      ∑ j ∈ Finset.univ.filter (k < ·), zetaMatrixOfTuple b i t k j * y.val (t j) :=
  quotientRowFunctional_mk N hN t _ _ k y

theorem opNorm_le_one_of_forall_mk {m : ℕ} (s : Fin m → X)
    (φ : StrongDual ℝ (TupleQuotient N hN s))
    (hmk : ∀ y : RenormedLattice N hN, |φ (Submodule.Quotient.mk y)| ≤ ‖y‖) : ‖φ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound φ zero_le_one fun q ↦ ?_
  rw [one_mul, Real.norm_eq_abs]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, rfl, hy⟩ := Submodule.Quotient.norm_mk_lt q hε; exact (hmk y).trans hy.le

end

section

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N)

@[simp, grind =] theorem quotientRowFunctional_symm_apply {n : ℕ} {s : Fin (n + 1) → X}
    (hs : Function.Injective s) (lam : Fin (n + 1) → ℝ) (zeta : Fin (n + 1) → Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (v : Fin (n + 1) → ℝ) :
    quotientRowFunctional N hN s lam zeta k ((tupleQuotientEquivPi N hN hs).symm v) =
      lam k * v k + ∑ j ∈ Finset.univ.filter (k < ·), zeta k j * v j := by
  simp [quotientRowFunctional]

@[simp, grind =] theorem zStarRow_symm_apply (lam : ℕ → ℝ)
    (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) {n : ℕ} (i : ℕ) {t : Fin (n + 1) → X}
    (ht : Function.Injective t) (k : Fin (n + 1)) (v : Fin (n + 1) → ℝ) :
    zStarRow N hN lam b i t k ((tupleQuotientEquivPi N hN ht).symm v) = lam (i + k.1) * v k +
      ∑ j ∈ Finset.univ.filter (k < ·), zetaMatrixOfTuple b i t k j * v j :=
  quotientRowFunctional_symm_apply N hN ht _ _ k v

end

/-- Every row functional `zStarRow ... i t k` on `TupleQuotient _ _ t` has dual norm `≤ 1`
when `IsNTuple G' t₀ i n t`. -/
theorem norm_zStarRow_le_one {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ}
    {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hG' : Dense (G' : Set G))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (k : Fin (n + 1)) :
    ‖zStarRow (tripleNorm hcomb hlam_nn) hN lam b i t k‖ ≤ 1 := by
  refine opNorm_le_one_of_forall_mk _ hN t _ fun y ↦ ?_; rw [zStarRow_mk]
  refine (abs_add_sum_mul_le _ (hlam_nn _)
    (fun j hj ↦ (zetaMatrixOfTuple_bounds hcomb ht (Finset.mem_filter.mp hj).2).1) _ _).trans ?_
  rcases eq_or_lt_of_le (Fin.is_le k) with hk_last | hk_lt
  · have hempty : Finset.univ.filter (k < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun j _ ↦ by
      rw [Fin.lt_def, not_lt]; exact (Fin.is_le j).trans hk_last.symm.le
    rw [hempty, Finset.sum_empty, add_zero]
    exact lam_mul_abs_le_tripleNorm hcomb hlam_nn hG'
      (gPrimeOrbit_subset_ptOrbitClosure G' _ (ht.2 k)) y.val
  · let t_tail : Fin (n - k.1 + 1) → X := tupleSlice t k.1 n hk_lt.le le_rfl
    have hrho_eq : lam (i + k.1) * |y.val (t k)| +
          ∑ j ∈ Finset.univ.filter (k < ·), zetaMatrixOfTuple b i t k j * |y.val (t j)| =
        rhoTupleFun lam b (i + k.1) t_tail y.val := by
      rw [rhoTupleFun_def, show t_tail 0 = t k by simp [t_tail]]; congr 1
      refine Finset.sum_bij' (fun (j : Fin (n + 1)) hj ↦
          (⟨j.1 - k.1 - 1, by have : k.1 < j.1 := (Finset.mem_filter.mp hj).2; omega⟩ :
            Fin (n - k.1)))
        (fun (r : Fin (n - k.1)) _ ↦ (⟨k.1 + r.1 + 1, by omega⟩ : Fin (n + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k.1 < k.1 + r.1 + 1; omega⟩)
        (fun j hj ↦ Fin.ext (by have : k.1 < j.1 := (Finset.mem_filter.mp hj).2; dsimp; omega))
        (fun r _ ↦ Fin.ext (by dsimp; omega)) fun (j : Fin (n + 1)) hj ↦ ?_
      have hj_lt : k < j := (Finset.mem_filter.mp hj).2
      have hb_eq : b (i + k.1) (tupleSlice t_tail 0
            (⟨j.1 - k.1 - 1, by change k.1 < j.1 at hj_lt; omega⟩ : Fin (n - k.1)).succ.1
            (Nat.zero_le _) (Fin.is_le _)) =
          b (i + k.1) (tupleSlice t k.1 j.1 hj_lt.le (Fin.is_le j)) :=
        b_cast_eq b (by change k.1 < j.1 at hj_lt; dsimp; omega) (i + k.1) _ _ fun r ↦ by
          simp only [t_tail, tupleSlice_apply, Fin.val_cast]; congr 1; ext; dsimp; omega
      have hcoord : t_tail (⟨j.1 - k.1 - 1, by change k.1 < j.1 at hj_lt; omega⟩ :
          Fin (n - k.1)).succ = t j := by
        simp only [t_tail, tupleSlice_apply, Fin.val_succ]; congr 1; ext
        change k.1 < j.1 at hj_lt; dsimp; omega
      rw [zetaMatrixOfTuple_of_lt b i t hj_lt, div_eq_mul_inv, mul_comm, hcoord, hb_eq]
    exact hrho_eq ▸ rhoTupleFun_le_tripleNorm hcomb hlam_nn (ht.slice hk_lt le_rfl) y.val

end ZetaMatrix

/-! ### 3. Almost-equivalence, exceptional tuples, and `\label{l:pq-exceptional}` -/

section ExceptionalTuples

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- Two tuples `t, s : Fin (n + 1) → X` (`1 ≤ n`) are *almost equivalent* if their initial and
terminal proper slices of length `n` have equal `G`-orbit closures. -/
@[expose] def IsAlmostEquiv (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ}
    (t s : Fin (n + 1) → X) : Prop :=
  ∃ hn : 1 ≤ n,
    orbitClosure G (tupleSlice t 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)) =
      orbitClosure G (tupleSlice s 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)) ∧
    orbitClosure G (tupleSlice t 1 n hn le_rfl) = orbitClosure G (tupleSlice s 1 n hn le_rfl)

theorem isAlmostEquiv_def (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ}
    (t s : Fin (n + 1) → X) : IsAlmostEquiv G t s = (∃ hn : 1 ≤ n,
      orbitClosure G (tupleSlice t 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)) =
        orbitClosure G (tupleSlice s 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)) ∧
      orbitClosure G (tupleSlice t 1 n hn le_rfl) =
        orbitClosure G (tupleSlice s 1 n hn le_rfl)) := rfl

@[simp, grind =] theorem isAlmostEquiv_iff (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ}
    (hn : 1 ≤ n) (t s : Fin (n + 1) → X) : IsAlmostEquiv G t s ↔
      orbitClosure G (tupleSlice t 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)) =
        orbitClosure G (tupleSlice s 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1)) ∧
      orbitClosure G (tupleSlice t 1 n hn le_rfl) = orbitClosure G (tupleSlice s 1 n hn le_rfl) :=
  ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hn, h1, h2⟩⟩

theorem IsAlmostEquiv.symm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {n : ℕ}
    {t s : Fin (n + 1) → X} (h : IsAlmostEquiv G t s) : IsAlmostEquiv G s t :=
  ⟨h.1, h.2.1.symm, h.2.2.symm⟩

theorem IsAlmostEquiv.trans {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {n : ℕ}
    {t s u : Fin (n + 1) → X} (hts : IsAlmostEquiv G t s) (hsu : IsAlmostEquiv G s u) :
    IsAlmostEquiv G t u := ⟨hts.1, hts.2.1.trans hsu.2.1, hts.2.2.trans hsu.2.2⟩

private lemma orbitClosure_comp_cast_eq {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (u₁ u₂ : Fin (m₁ + 1) → X) (heq : orbitClosure G u₁ = orbitClosure G u₂) :
    orbitClosure G (u₁ ∘ Fin.cast (congrArg (· + 1) hm.symm)) =
      orbitClosure G (u₂ ∘ Fin.cast (congrArg (· + 1) hm.symm)) := by subst hm; exact heq

/-- Almost-equivalent tuples have equal `orbitClosure G` on every proper slice `(j, k)`. -/
theorem IsAlmostEquiv.orbitClosure_tupleSlice_eq {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {n : ℕ} {t s : Fin (n + 1) → X} (h : IsAlmostEquiv G t s) {j k : Fin (n + 1)}
    (hjk : j < k) (hne : (j, k) ≠ (0, Fin.last n)) :
    orbitClosure G (tupleSlice t j.1 k.1 hjk.le (Fin.is_le k)) =
      orbitClosure G (tupleSlice s j.1 k.1 hjk.le (Fin.is_le k)) := by
  obtain ⟨hn, hleft, hright⟩ := h
  have hcase : k.1 ≤ n - 1 ∨ 1 ≤ j.1 := by
    by_contra hnot; push Not at hnot
    exact hne (Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega))
      (Fin.ext (by simp only [Fin.val_last]; have := k.isLt; omega)))
  rcases hcase with hk_le | hj_ge
  · have hsl : ∀ u : Fin (n + 1) → X, tupleSlice u j.1 k.1 hjk.le (Fin.is_le k) =
        tupleSlice (tupleSlice u 0 (n - 1) (Nat.zero_le _) (Nat.sub_le n 1))
          j.1 k.1 hjk.le hk_le := fun _ ↦ by ext r; simp
    rw [hsl t, hsl s]
    exact Papers.arxiv_2405_11148.orbitClosure_tupleSlice_eq hleft j.1 k.1 hjk.le hk_le
  · have hcast_eq : (k.1 - 1) - (j.1 - 1) = k.1 - j.1 := by omega
    have hsl : ∀ u : Fin (n + 1) → X, tupleSlice u j.1 k.1 hjk.le (Fin.is_le k) =
        (tupleSlice (tupleSlice u 1 n hn le_rfl) (j.1 - 1) (k.1 - 1) (by omega) (by omega)) ∘
          Fin.cast (congrArg (· + 1) hcast_eq.symm) := fun _ ↦ by
      ext r; have hk_lt := k.isLt; have := r.isLt
      simp only [Function.comp_apply, tupleSlice_apply, Fin.val_cast]; congr 1; ext; dsimp; omega
    rw [hsl t, hsl s]
    exact orbitClosure_comp_cast_eq hcast_eq _ _
      (Papers.arxiv_2405_11148.orbitClosure_tupleSlice_eq hright _ _ (by omega) (by omega))

section

variable {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G) (t₀ : ℕ → X)
  (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)

/-- `(p, q)`-exceptional tuple predicate with respect to `t` starting at `i`. -/
@[expose] def IsPQExceptional {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (p q : ℕ)
    (t' : Fin (q + 1) → X) : Prop :=
  ∃ (hip : i ≤ p) (_ : p < i + n) (_ : 1 ≤ q) (hpq : p + q ≤ i + n), IsNTuple G' t₀ p q t' ∧
    b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega))

theorem isPQExceptional_def {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (p q : ℕ)
    (t' : Fin (q + 1) → X) : IsPQExceptional G' t₀ b i t p q t' =
      (∃ (hip : i ≤ p) (_ : p < i + n) (_ : 1 ≤ q) (hpq : p + q ≤ i + n),
        IsNTuple G' t₀ p q t' ∧
          b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega))) := rfl

@[simp, grind =] theorem isPQExceptional_iff {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) {p q : ℕ}
    (hip : i ≤ p) (hp : p < i + n) (hq : 1 ≤ q) (hpq : p + q ≤ i + n) (t' : Fin (q + 1) → X) :
    IsPQExceptional G' t₀ b i t p q t' ↔ IsNTuple G' t₀ p q t' ∧
      b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega)) :=
  ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨hip, hp, hq, hpq, h⟩⟩

end

section

variable {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G) (t₀ : ℕ → X) (L : ℝ)
  (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (c : ℕ → ℕ → ℕ)

/-- `(p, q, ε)`-exceptional tuple predicate with respect to `t` starting at `i`. -/
@[expose] def IsPQEExceptional {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (ε : ℝ) (p q : ℕ)
    (t' : Fin (q + 1) → X) : Prop :=
  ∃ (hip : i ≤ p) (_ : p < i + n) (_ : 1 ≤ q) (hpq : p + q ≤ i + n), IsNTuple G' t₀ p q t' ∧
    if p = i ∧ q = n then b i t' < (1 + ε)⁻¹ * L ^ (c i n : ℕ)
    else b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega))

theorem isPQEExceptional_def {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (ε : ℝ) (p q : ℕ)
    (t' : Fin (q + 1) → X) : IsPQEExceptional G' t₀ L b c i t ε p q t' =
      (∃ (hip : i ≤ p) (_ : p < i + n) (_ : 1 ≤ q) (hpq : p + q ≤ i + n),
        IsNTuple G' t₀ p q t' ∧
          if p = i ∧ q = n then b i t' < (1 + ε)⁻¹ * L ^ (c i n : ℕ)
          else b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega))) :=
  rfl

@[simp, grind =] theorem isPQEExceptional_iff {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (ε : ℝ)
    {p q : ℕ} (hip : i ≤ p) (hp : p < i + n) (hq : 1 ≤ q) (hpq : p + q ≤ i + n)
    (t' : Fin (q + 1) → X) : IsPQEExceptional G' t₀ L b c i t ε p q t' ↔ IsNTuple G' t₀ p q t' ∧
      if p = i ∧ q = n then b i t' < (1 + ε)⁻¹ * L ^ (c i n : ℕ)
      else b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega)) :=
  ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨hip, hp, hq, hpq, h⟩⟩

end

theorem shiftedSlice_isNTuple {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) {i n p q : ℕ}
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (hip : i ≤ p) (hq : 1 ≤ q)
    (hpq : p + q ≤ i + n) :
    IsNTuple G' t₀ p q (fun r : Fin (q + 1) ↦ t ⟨p - i + r.1, by omega⟩) ∧
      b p (fun r : Fin (q + 1) ↦ t ⟨p - i + r.1, by omega⟩) =
        b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega)) :=
  ⟨⟨hq, fun r ↦ by
      rw [← show i + (p - i + r.1) = p + r.1 by omega]; exact ht.2 ⟨p - i + r.1, by omega⟩⟩,
    b_cast_eq b (Nat.add_sub_cancel_left (p - i) q).symm p _ _ fun _ ↦ rfl⟩

section ExceptionalComb

variable {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
  {C : ℝ} {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
  (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)

include hcomb

private lemma finite_orbitClosure_of_b_finite {p q : ℕ} (S : Set (Fin (q + 1) → X))
    (hS : ∀ u ∈ S, IsNTuple G' t₀ p q u) (hb_fin : (b p '' S).Finite) :
    (orbitClosure G '' S).Finite := by
  classical
  let f : (b p '' S) → (orbitClosure G '' S) := fun y ↦
    ⟨orbitClosure G y.2.choose, y.2.choose, y.2.choose_spec.1, rfl⟩
  have hsurj : Function.Surjective f := fun ⟨_, u, hu, rfl⟩ ↦ ⟨⟨b p u, u, hu, rfl⟩, Subtype.ext
    (by have hsp := (⟨u, hu, rfl⟩ : b p u ∈ b p '' S).choose_spec
        exact (hcomb.b_eq_iff_orbitClosure (hS _ hsp.1) (hS _ hu)).mp hsp.2)⟩
  have : Finite (b p '' S) := hb_fin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_surjective f hsurj)

private lemma finite_orbitClosure_lt_bound {p q : ℕ} (hq : 1 ≤ q) {B : ℝ}
    (hB : B < L ^ (c p q : ℕ)) :
    (orbitClosure G '' {t' : Fin (q + 1) → X | IsNTuple G' t₀ p q t' ∧ b p t' ≤ B}).Finite := by
  refine finite_orbitClosure_of_b_finite hcomb _ (fun _ h ↦ h.1) ?_
  rcases hcomb.b_enum hq with ⟨_, k, _, hrange, _⟩ | ⟨k, _, hrange, hk_tend⟩
  · exact (Set.finite_range k).subset fun y ⟨u, hu, hy⟩ ↦ by rw [hrange]; exact ⟨u, hu.1, hy⟩
  · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hk_tend.eventually (lt_mem_nhds hB))
    refine ((Finset.range M).finite_toSet.image k).subset fun y ⟨u, hu, hy⟩ ↦ ?_
    obtain ⟨m, rfl⟩ : y ∈ Set.range k := by rw [hrange]; exact ⟨u, hu.1, hy⟩
    refine ⟨m, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hge; exact not_lt_of_ge (hy ▸ hu.2) (hM m (not_lt.mp hge))

private lemma finite_orbitClosure_lt_val {p q : ℕ} (hq : 1 ≤ q) {B : ℝ}
    (hB_in : ∃ u : Fin (q + 1) → X, IsNTuple G' t₀ p q u ∧ b p u = B) :
    (orbitClosure G '' {t' : Fin (q + 1) → X | IsNTuple G' t₀ p q t' ∧ b p t' < B}).Finite := by
  refine finite_orbitClosure_of_b_finite hcomb _ (fun _ h ↦ h.1) ?_
  rcases hcomb.b_enum hq with ⟨_, k, _, hrange, _⟩ | ⟨k, hk_mono, hrange, _⟩
  · exact (Set.finite_range k).subset fun y ⟨u, hu, hy⟩ ↦ by rw [hrange]; exact ⟨u, hu.1, hy⟩
  · obtain ⟨u₀, hu₀, rfl⟩ := hB_in
    obtain ⟨m₀, hm₀⟩ : b p u₀ ∈ Set.range k := by rw [hrange]; exact ⟨u₀, hu₀, rfl⟩
    refine ((Finset.range m₀).finite_toSet.image k).subset fun y ⟨u, hu, hy⟩ ↦ ?_
    obtain ⟨m, rfl⟩ : y ∈ Set.range k := by rw [hrange]; exact ⟨u, hu.1, hy⟩
    exact ⟨m, Finset.mem_range.mpr (hk_mono.lt_iff_lt.mp (by rw [hm₀, ← hy]; exact hu.2)), rfl⟩

/-- For each `(p, q)`, there are finitely many `orbitClosure G` classes of `(p, q)`-exceptional
tuples with respect to `t : IsNTuple G' t₀ i n t`. -/
theorem finite_orbitClosure_pqExceptional {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t) (p q : ℕ) :
    (orbitClosure G '' {t' : Fin (q + 1) → X | IsPQExceptional G' t₀ b i t p q t'}).Finite := by
  by_cases hb : i ≤ p ∧ p < i + n ∧ 1 ≤ q ∧ p + q ≤ i + n
  · rcases hb with ⟨hip, hp, hq, hpq⟩
    obtain ⟨hu₀, hb_eq⟩ := shiftedSlice_isNTuple b ht hip hq hpq
    rw [show {t' | IsPQExceptional G' t₀ b i t p q t'} = {t' | IsNTuple G' t₀ p q t' ∧
        b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega))} from
      Set.ext (isPQExceptional_iff G' t₀ b i t hip hp hq hpq)]
    exact finite_orbitClosure_lt_val hcomb hq ⟨_, hu₀, hb_eq⟩
  · rw [show {t' | IsPQExceptional G' t₀ b i t p q t'} = ∅ from Set.eq_empty_of_forall_notMem
      fun _ ⟨hip, hp, hq, hpq, _⟩ ↦ hb ⟨hip, hp, hq, hpq⟩]; simp

/-- For each `(p, q)` and `ε > 0`, there are finitely many `orbitClosure G` classes of
`(p, q, ε)`-exceptional tuples with respect to `t : IsNTuple G' t₀ i n t`. -/
theorem finite_orbitClosure_pqeExceptional {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t) {ε : ℝ} (hε : 0 < ε) (p q : ℕ) :
    (orbitClosure G ''
      {t' : Fin (q + 1) → X | IsPQEExceptional G' t₀ L b c i t ε p q t'}).Finite := by
  by_cases hb : i ≤ p ∧ p < i + n ∧ 1 ≤ q ∧ p + q ≤ i + n
  · rcases hb with ⟨hip, hp, hq, hpq⟩
    rw [show {t' | IsPQEExceptional G' t₀ L b c i t ε p q t'} = {t' | IsNTuple G' t₀ p q t' ∧
        if p = i ∧ q = n then b i t' < (1 + ε)⁻¹ * L ^ (c i n : ℕ)
        else b p t' < b p (tupleSlice t (p - i) (p - i + q) (Nat.le_add_right _ _) (by omega))}
      from Set.ext (isPQEExceptional_iff G' t₀ L b c i t ε hip hp hq hpq)]
    by_cases hpin : p = i ∧ q = n
    · rcases hpin with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
      have hB : (1 + ε)⁻¹ * L ^ (c p q : ℕ) < L ^ (c p q : ℕ) := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right
          (inv_lt_one_of_one_lt₀ (by linarith)) (pow_pos hcomb.pos_L (c p q))
      exact (finite_orbitClosure_lt_bound hcomb hq hB).subset
        fun _ ⟨u, ⟨h1, h2⟩, hu⟩ ↦ ⟨u, ⟨h1, h2.le⟩, hu⟩
    · simp only [hpin, ↓reduceIte]
      obtain ⟨hu₀, hb_eq⟩ := shiftedSlice_isNTuple b ht hip hq hpq
      exact finite_orbitClosure_lt_val hcomb hq ⟨_, hu₀, hb_eq⟩
  · rw [show {t' | IsPQEExceptional G' t₀ L b c i t ε p q t'} = ∅ from Set.eq_empty_of_forall_notMem
      fun _ ⟨hip, hp, hq, hpq, _⟩ ↦ hb ⟨hip, hp, hq, hpq⟩]; simp

end ExceptionalComb

end ExceptionalTuples

section PQSeparation

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

private lemma exists_disjoint_balls_avoiding_closed_classes
    {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {t₀ : ℕ → X}
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {s : Fin (n + 1) → X} (hs : IsNTildeTuple G t₀ i n s)
    (P : ∀ p q : ℕ, (Fin (q + 1) → X) → Prop)
    (hfin : ∀ p q, (orbitClosure G '' {t' : Fin (q + 1) → X | P p q t'}).Finite)
    (hdisj_s : ∀ (p q : ℕ) (hip : i ≤ p), p < i + n → 1 ≤ q → ∀ (hpq : p + q ≤ i + n)
      (t' : Fin (q + 1) → X), P p q t' →
      (fun r : Fin (q + 1) ↦ s ⟨p - i + r.1, by omega⟩) ∉ orbitClosure G t') :
    ∃ U : Fin (n + 1) → Set X,
      (∀ k, IsOpen (U k)) ∧ (∀ k, s k ∈ U k) ∧ (Pairwise fun k₁ k₂ ↦ Disjoint (U k₁) (U k₂)) ∧
      (∀ (p q : ℕ) (hip : i ≤ p), p < i + n → 1 ≤ q → ∀ (hpq : p + q ≤ i + n)
        (t' : Fin (q + 1) → X), P p q t' →
        ∃ j : Fin (q + 1), t' j ∉ U ⟨p - i + j.1, by omega⟩) := by
  classical
  have hs_inj : Function.Injective s := hs.injective hdisj
  have hball_pq : ∀ (p q : ℕ) (hip : i ≤ p), p < i + n → 1 ≤ q → ∀ (hpq : p + q ≤ i + n),
      ∃ δ > 0, ∀ (t' : Fin (q + 1) → X), P p q t' →
        ∃ j : Fin (q + 1), δ ≤ dist (t' j) (s ⟨p - i + j.1, by omega⟩) := fun p q hip hp hq hpq ↦ by
    let F : Set (Fin (q + 1) → X) := ⋃ C ∈ (orbitClosure G '' {t' | P p q t'}), C
    have hcl : IsClosed F :=
      (by ext u; simp [F, (hfin p q).mem_toFinset] : F = ⋃ C ∈ (hfin p q).toFinset, C) ▸
        isClosed_biUnion_finset fun C hC ↦ by
          obtain ⟨t', _, rfl⟩ := (hfin p q).mem_toFinset.mp hC; exact isClosed_orbitClosure G t'
    have hspq_not : (fun r : Fin (q + 1) ↦ s ⟨p - i + r.1, by omega⟩) ∉ F := by
      simp only [F, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
      rintro ⟨_, ⟨t', ht', rfl⟩, hmem⟩; exact hdisj_s p q hip hp hq hpq t' ht' hmem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl _ hspq_not
    refine ⟨δ, hδ_pos, fun t' ht' ↦ ?_⟩; by_contra hnot; push Not at hnot
    exact hball ((dist_pi_lt_iff hδ_pos).mpr hnot)
      (Set.mem_biUnion ⟨t', ht', rfl⟩ (self_mem_orbitClosure G t'))
  let δ_fn : ℕ × ℕ → ℝ := fun x ↦
    if h : i ≤ x.1 ∧ x.1 < i + n ∧ 1 ≤ x.2 ∧ x.1 + x.2 ≤ i + n then
      (hball_pq x.1 x.2 h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 1
  let idxSet : Finset (ℕ × ℕ) :=
    (Finset.Ico i (i + n)).biUnion fun p ↦ (Finset.Icc 1 (i + n - p)).image (p, ·)
  let pairSet : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter fun ab ↦ ab.1 ≠ ab.2
  have hδ₁ : ∃ δ₁ > 0, ∀ ab ∈ pairSet, δ₁ ≤ dist (s ab.1) (s ab.2) / 2 := by
    by_cases hp : pairSet.Nonempty
    · obtain ⟨a, ha, hmin⟩ := pairSet.exists_min_image (fun ab ↦ dist (s ab.1) (s ab.2) / 2) hp
      exact ⟨_, half_pos (dist_pos.mpr (hs_inj.ne (Finset.mem_filter.mp ha).2)), hmin⟩
    · exact ⟨1, zero_lt_one, fun ab hab ↦ absurd ⟨ab, hab⟩ hp⟩
  have hδ₂ : ∃ δ₂ > 0, ∀ x ∈ idxSet, δ₂ ≤ δ_fn x := by
    by_cases hi : idxSet.Nonempty
    · obtain ⟨x, _, hmin⟩ := idxSet.exists_min_image δ_fn hi
      refine ⟨δ_fn x, ?_, hmin⟩; dsimp only [δ_fn]; split_ifs with hx
      exacts [(hball_pq x.1 x.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).choose_spec.1, zero_lt_one]
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hi⟩
  obtain ⟨δ₁, hδ₁_pos, hsep⟩ := hδ₁; obtain ⟨δ₂, hδ₂_pos, hpq_le⟩ := hδ₂
  let δ : ℝ := min δ₁ δ₂; have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  refine ⟨fun k ↦ Metric.ball (s k) δ, fun _ ↦ Metric.isOpen_ball,
    fun k ↦ Metric.mem_ball_self hδ_pos, fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_,
    fun p q hip hp hq hpq t' ht' ↦ ?_⟩
  · have hle := (min_le_left δ₁ δ₂).trans
      (hsep (k₁, k₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    rw [Metric.mem_ball, dist_comm] at hz₁; rw [Metric.mem_ball] at hz₂
    linarith [dist_triangle (s k₁) z (s k₂)]
  · have hmem : (p, q) ∈ idxSet := Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ico.mpr ⟨hip, hp⟩,
      Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq, by omega⟩, rfl⟩⟩
    obtain ⟨j, hj⟩ := (hball_pq p q hip hp hq hpq).choose_spec.2 t' ht'
    have hfn_eq : δ_fn (p, q) = (hball_pq p q hip hp hq hpq).choose := by
      dsimp only [δ_fn]; exact dite_eq_left_of_eq_true (eq_true ⟨hip, hp, hq, hpq⟩)
    refine ⟨j, ?_⟩
    rw [Metric.mem_ball, not_lt]
    exact (min_le_right δ₁ δ₂).trans ((hpq_le (p, q) hmem).trans (hfn_eq ▸ hj))

section PQSepComb

variable {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
  {C : ℝ} {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
  (hcomb : IsCombinatorialMap G G' t₀ C lam L b c)
  (hG : IsLocallyEquicontinuous
    (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
  (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))

include hcomb hG hdisj

/-- Existence of pairwise disjoint open neighbourhoods of `t k` avoiding all `(p, q)`-exceptional
tuples with respect to `t`. -/
theorem exists_disjoint_nbhd_avoiding_pqExceptional {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t) :
    ∃ U : Fin (n + 1) → Set X,
      (∀ k, IsOpen (U k)) ∧ (∀ k, t k ∈ U k) ∧ (Pairwise fun k₁ k₂ ↦ Disjoint (U k₁) (U k₂)) ∧
      (∀ (p q : ℕ) (hip : i ≤ p), p < i + n → 1 ≤ q → ∀ (hpq : p + q ≤ i + n)
        (t' : Fin (q + 1) → X), IsPQExceptional G' t₀ b i t p q t' →
        ∃ j : Fin (q + 1), t' j ∉ U ⟨p - i + j.1, by omega⟩) := by
  refine exists_disjoint_balls_avoiding_closed_classes hdisj ht.isNTildeTuple
    (fun p q t' ↦ IsPQExceptional G' t₀ b i t p q t')
    (finite_orbitClosure_pqExceptional hcomb ht) fun p q hip hp hq hpq t' ht' hmem ↦ ?_
  obtain ⟨ht'_nt, _⟩ := (isPQExceptional_iff G' t₀ b i t hip hp hq hpq t').mp ht'
  obtain ⟨hu, _⟩ := shiftedSlice_isNTuple b ht hip hq hpq
  have hb_eq : b p (fun r : Fin (q + 1) ↦ t ⟨p - i + r.1, by omega⟩) = b p t' :=
    (hcomb.b_eq_iff_orbitClosure hu ht'_nt).mpr ((mem_orbitClosure_iff_orbitClosure_eq hG).mp hmem)
  linarith

/-- Existence of pairwise disjoint open neighbourhoods of `s k` (`s : IsNTildeTuple`) avoiding all
`(p, q, ε)`-exceptional tuples with respect to `t` when `IsAlmostEquiv G t s` and no
`t' : IsNTuple G' t₀ i n t'` satisfies `[s] = [t']`. -/
theorem exists_disjoint_nbhd_avoiding_pqeExceptional {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t) {s : Fin (n + 1) → X} (hs : IsNTildeTuple G t₀ i n s)
    (halm : IsAlmostEquiv G t s)
    (hno : ¬ ∃ t' : Fin (n + 1) → X, IsNTuple G' t₀ i n t' ∧ orbitClosure G s = orbitClosure G t')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Fin (n + 1) → Set X,
      (∀ k, IsOpen (U k)) ∧ (∀ k, s k ∈ U k) ∧ (Pairwise fun k₁ k₂ ↦ Disjoint (U k₁) (U k₂)) ∧
      (∀ (p q : ℕ) (hip : i ≤ p), p < i + n → 1 ≤ q → ∀ (hpq : p + q ≤ i + n)
        (t' : Fin (q + 1) → X), IsPQEExceptional G' t₀ L b c i t ε p q t' →
        ∃ j : Fin (q + 1), t' j ∉ U ⟨p - i + j.1, by omega⟩) := by
  refine exists_disjoint_balls_avoiding_closed_classes hdisj hs
    (fun p q t' ↦ IsPQEExceptional G' t₀ L b c i t ε p q t')
    (finite_orbitClosure_pqeExceptional hcomb ht hε) fun p q hip hp hq hpq t' ht' hmem ↦ ?_
  obtain ⟨ht'_nt, hcond⟩ := (isPQEExceptional_iff G' t₀ L b c i t ε hip hp hq hpq t').mp ht'
  let spq : Fin (q + 1) → X := fun r ↦ s ⟨p - i + r.1, by omega⟩
  have heq_oc : orbitClosure G spq = orbitClosure G t' :=
    (mem_orbitClosure_iff_orbitClosure_eq hG).mp hmem
  by_cases hpin : p = i ∧ q = n
  · rcases hpin with ⟨rfl, rfl⟩
    exact hno ⟨t', ht'_nt, (by ext r; simp [spq] : spq = s) ▸ heq_oc⟩
  · simp only [hpin, ↓reduceIte] at hcond
    let jIdx : Fin (n + 1) := ⟨p - i, by omega⟩; let kIdx : Fin (n + 1) := ⟨p - i + q, by omega⟩
    have hjk : jIdx < kIdx := by change p - i < p - i + q; omega
    have hne : (jIdx, kIdx) ≠ (0, Fin.last n) := fun hp ↦ by
      simp [Prod.ext_iff, Fin.ext_iff, jIdx, kIdx] at hp; exact hpin ⟨by omega, by omega⟩
    have hsl_cast := orbitClosure_comp_cast_eq (Nat.add_sub_cancel_left (p - i) q) _ _
      (halm.orbitClosure_tupleSlice_eq hjk hne)
    let tpq : Fin (q + 1) → X := fun r ↦ t ⟨p - i + r.1, by omega⟩
    have htpq_eq : tpq = tupleSlice t jIdx.1 kIdx.1 hjk.le (Fin.is_le kIdx) ∘
        Fin.cast (congrArg (· + 1) (Nat.add_sub_cancel_left (p - i) q).symm) := by
      ext r; simp [tpq, jIdx]
    have hspq_eq : spq = tupleSlice s jIdx.1 kIdx.1 hjk.le (Fin.is_le kIdx) ∘
        Fin.cast (congrArg (· + 1) (Nat.add_sub_cancel_left (p - i) q).symm) := by
      ext r; simp [spq, jIdx]
    rw [← htpq_eq, ← hspq_eq] at hsl_cast
    obtain ⟨htpq_nt, _⟩ := shiftedSlice_isNTuple b ht hip hq hpq
    have hb_eq : b p tpq = b p t' :=
      (hcomb.b_eq_iff_orbitClosure htpq_nt ht'_nt).mpr (hsl_cast.trans heq_oc)
    linarith

end PQSepComb

end PQSeparation

end Papers.arxiv_2405_11148

end
