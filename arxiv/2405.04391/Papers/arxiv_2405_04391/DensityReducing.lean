module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CubeLinearForm

/-!
# Finitely Supported Linear Forms and Density-Reducing Condition Families

This module formalizes the infinitary framework of Section 4.2 (`lines 362–374`) of Thomas Karam,
*On small densities defined without pseudorandomness* (`arXiv:2405.04391v1`), under standard Lean
axioms:

1. **Finitely supported linear forms on `ℕ → ZMod p`**: Canonical evaluation `finsuppFormEval`,
   finite-dimensional coordinate projections `finsuppFormProj N`, and the equivalence
   `linearMapFiniteSupportEquiv` between `ℕ →₀ ZMod p` and linear forms on `ℕ → ZMod p` depending
   on finitely many coordinates.
2. **Satisfying-set cube density (`satisfyingSetDensity`)**: Uniform cube density on `S ^ N` at
   `N = finsuppSupportBound φ I'`, together with ambient-dimension invariance for all larger `N`
   when `S` is nonempty and monotonicity under finite index-set inclusion.
3. **Density-reducing families (`IsDensityReducing`)**: Existence of a decay bound `F : ℕ → ℝ`
   tending to `0` at infinity bounding `satisfyingSetDensity S φ E I'` by `F I'.card`, its `ε-K`
   characterization, the Boolean coordinate-zeroing example (`F(k) = 2⁻¹ ^ k`), the Boolean
   pairwise-sum non-example, and the open characterization predicate
   `IsDensityReducingCharacterization`.

## Main declarations

* `Papers.arxiv_2405_04391.finsuppFormEval`, `Papers.arxiv_2405_04391.finsuppFormProj`,
  `Papers.arxiv_2405_04391.linearMapFiniteSupportEquiv`: evaluation, finite-coordinate
  projection, and finite-support characterization for linear forms on `ℕ → ZMod p`.
* `Papers.arxiv_2405_04391.finsuppSupportBound`,
  `Papers.arxiv_2405_04391.satisfyingSetDensity`,
  `Papers.arxiv_2405_04391.satisfyingSetDensity_eq_cubeDensity_of_le`,
  `Papers.arxiv_2405_04391.satisfyingSetDensity_mono_subset`: finite support bounds,
  satisfying-set cube density, ambient-dimension invariance, and subset monotonicity.
* `Papers.arxiv_2405_04391.IsDensityReducing`,
  `Papers.arxiv_2405_04391.isDensityReducing_iff_forall_pos`,
  `Papers.arxiv_2405_04391.isDensityReducing_coordZero_bool`,
  `Papers.arxiv_2405_04391.not_isDensityReducing_pairSum_bool`,
  `Papers.arxiv_2405_04391.pairSum_bool_strict_counterexample`,
  `Papers.arxiv_2405_04391.IsDensityReducingCharacterization`: density-reducing condition
  families, Boolean cube examples, and the open characterization predicate.

## Source correspondence

* Section 4.2 (`line 364` of `arXiv:2405.04391v1`): `finsuppFormEval`, `finsuppFormProj`,
  `linearMapFiniteSupportEquiv`, `finsuppSupportBound`, `satisfyingSetDensity`,
  `satisfyingSetDensity_eq_cubeDensity_of_le`, `IsDensityReducing`.
* Section 4.2 (`line 366` of `arXiv:2405.04391v1`): `isDensityReducing_coordZero_bool`,
  `not_isDensityReducing_pairSum_bool`, `pairSum_bool_strict_counterexample`.
* Section 4.2, Question 4.4 (`lines 370–374` of `arXiv:2405.04391v1`):
  `IsDensityReducingCharacterization`.

## Formalization Notes

* Section 4.2 (`line 364` of `arXiv:2405.04391v1`) writes $F : \mathbb{N} \to \mathbb{N}$ tending
  to $0$ at infinity, which would force $F(k) = 0$ eventually and exclude the immediately
  following example $F(k) = 2^{-k}$ (`line 366`); `IsDensityReducing` types the decay bound as
  `F : ℕ → ℝ`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_04391

open Function
open scoped BigOperators Topology

/-! ### Finitely Supported Linear Forms on `ℕ → ZMod p` -/

/-- Canonical evaluation of `a : ℕ →₀ ZMod p` as a `ZMod p`-linear form on `ℕ → ZMod p`. -/
def finsuppFormEval {p : ℕ} : (ℕ →₀ ZMod p) →ₗ[ZMod p] ((ℕ → ZMod p) →ₗ[ZMod p] ZMod p) where
  toFun a :=
    { toFun := fun x ↦ a.sum fun j c ↦ c * x j
      map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finsupp.sum_add]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finsupp.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  map_add' a b := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _
  map_smul' c a := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul, mul_assoc]

/-- Pointwise evaluation formula for `finsuppFormEval`. -/
@[simp, grind =]
theorem finsuppFormEval_apply {p : ℕ} (a : ℕ →₀ ZMod p) (x : ℕ → ZMod p) :
    finsuppFormEval a x = a.sum fun j c ↦ c * x j := by rfl

/-- Evaluation of `finsuppFormEval` on a single-coordinate `Finsupp.single j c`. -/
theorem finsuppFormEval_single {p : ℕ} (j : ℕ) (c : ZMod p) (x : ℕ → ZMod p) :
    finsuppFormEval (Finsupp.single j c) x = c * x j := by
  simp [finsuppFormEval_apply]

private lemma finsuppFormEval_pi_single {p : ℕ} (a : ℕ →₀ ZMod p) (j : ℕ) :
    finsuppFormEval a (Pi.single j 1) = a j := by
  classical
  rw [finsuppFormEval_apply, Finsupp.sum]
  by_cases hj : j ∈ a.support
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [Pi.single_eq_of_ne hkj, mul_zero])
      (fun hnot ↦ absurd hj hnot), Pi.single_eq_same, mul_one]
  · rw [Finsupp.notMem_support_iff.mp hj]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hk hj), mul_zero]

/-- Distinct finitely supported coefficient sequences define distinct linear forms on
`ℕ → ZMod p`. -/
theorem finsuppFormEval_injective {p : ℕ} : Function.Injective (finsuppFormEval (p := p)) := by
  intro a b hab
  ext j
  have h := LinearMap.congr_fun hab (Pi.single j 1)
  rwa [finsuppFormEval_pi_single, finsuppFormEval_pi_single] at h

/-- Finite-dimensional coordinate projection of `a : ℕ →₀ ZMod p` onto `(Fin N → ZMod p)`. -/
def finsuppFormProj {p : ℕ} (N : ℕ) :
    (ℕ →₀ ZMod p) →ₗ[ZMod p] ((Fin N → ZMod p) →ₗ[ZMod p] ZMod p) where
  toFun a := ∑ j : Fin N, a j.1 • LinearMap.proj (R := ZMod p) (φ := fun _ : Fin N ↦ ZMod p) j
  map_add' a b := by
    refine LinearMap.ext fun x ↦ ?_
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      smul_eq_mul, Finsupp.coe_smul, Pi.smul_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Definitional expansion of `finsuppFormProj N a` as a linear combination of coordinate
projections. -/
theorem finsuppFormProj_def {p : ℕ} (N : ℕ) (a : ℕ →₀ ZMod p) :
    finsuppFormProj N a =
      ∑ j : Fin N, a j.1 • LinearMap.proj (R := ZMod p) (φ := fun _ : Fin N ↦ ZMod p) j := by rfl

/-- Pointwise evaluation formula for `finsuppFormProj`. -/
@[simp, grind =]
theorem finsuppFormProj_apply {p : ℕ} (N : ℕ) (a : ℕ →₀ ZMod p) (x : Fin N → ZMod p) :
    finsuppFormProj N a x = ∑ j : Fin N, a j.1 * x j := by
  simp [finsuppFormProj_def, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Restriction of `finsuppFormEval a` to the first `N` coordinates agrees with
`finsuppFormProj N a` whenever `∀ j ∈ a.support, j < N`. -/
theorem finsuppFormProj_eq_finsuppFormEval {p : ℕ} {N : ℕ} {a : ℕ →₀ ZMod p}
    (ha : ∀ j ∈ a.support, j < N) (x : ℕ → ZMod p) :
    finsuppFormProj N a (fun j : Fin N ↦ x j.1) = finsuppFormEval a x := by
  rw [finsuppFormProj_apply, finsuppFormEval_apply, Finsupp.sum,
    show (∑ j : Fin N, a j.1 * x j.1) = ∑ j ∈ Finset.range N, a j * x j from
      Fin.sum_univ_eq_sum_range (fun j ↦ a j * x j) N]
  symm
  exact Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (ha j hj))
    (fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj])

/-- Evaluation of `finsuppFormProj N a` on the standard basis vector `Pi.single j 1`. -/
theorem finsuppFormProj_single {p : ℕ} (N : ℕ) (a : ℕ →₀ ZMod p) (j : Fin N) :
    finsuppFormProj N a (Pi.single j 1) = a j.1 := by
  rw [finsuppFormProj_apply, Finset.sum_eq_single j
    (fun k _ hkj ↦ by rw [Pi.single_eq_of_ne hkj, mul_zero])
    (fun hnot ↦ absurd (Finset.mem_univ j) hnot), Pi.single_eq_same, mul_one]

/-- Equivalence between `ℕ →₀ ZMod p` and `ZMod p`-linear forms on `ℕ → ZMod p` depending on
finitely many coordinates. -/
noncomputable def linearMapFiniteSupportEquiv {p : ℕ} :
    (ℕ →₀ ZMod p) ≃
      {φ : (ℕ → ZMod p) →ₗ[ZMod p] ZMod p // ∃ N, ∀ x, (∀ j < N, x j = 0) → φ x = 0} where
  toFun a := ⟨finsuppFormEval a, ⟨a.support.sup Nat.succ, fun x hx ↦ by
    rw [finsuppFormEval_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [hx j (Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hj)), mul_zero]⟩⟩
  invFun φ := by
    classical
    refine Finsupp.onFinset (Finset.range φ.2.choose) (fun j ↦ φ.1 (Pi.single j 1)) fun j hj ↦ ?_
    rw [Finset.mem_range]
    by_contra hnot
    exact hj (φ.2.choose_spec (Pi.single j 1) fun k hk ↦ Pi.single_eq_of_ne (by omega) 1)
  left_inv a := by
    classical
    ext j
    change (Finsupp.onFinset _ _ _) j = a j
    rw [Finsupp.onFinset_apply, finsuppFormEval_pi_single]
  right_inv φ := by
    classical
    apply Subtype.ext
    refine LinearMap.ext fun x ↦ ?_
    let N : ℕ := φ.2.choose
    let head : ℕ → ZMod p := ∑ j ∈ Finset.range N, x j • Pi.single j (1 : ZMod p)
    let tail : ℕ → ZMod p := fun k ↦ if k < N then 0 else x k
    have hx_split : x = head + tail := by
      ext k
      simp only [Pi.add_apply, head, tail, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      by_cases hk : k < N
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]
        simp [hk]
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          simp [show k ≠ j by have := Finset.mem_range.mp hj; omega]]
        simp [hk]
    have htail : φ.1 tail = 0 :=
      φ.2.choose_spec tail fun j hj ↦ by simp [tail, N, hj]
    have hφx : φ.1 x = ∑ j ∈ Finset.range N, x j * φ.1 (Pi.single j 1) := by
      calc
        φ.1 x = φ.1 (head + tail) := by rw [← hx_split]
        _ = φ.1 head + φ.1 tail := map_add φ.1 head tail
        _ = ∑ j ∈ Finset.range N, x j * φ.1 (Pi.single j 1) := by
          rw [htail, add_zero]
          simp [head, map_sum, map_smul, smul_eq_mul]
    rw [finsuppFormEval_apply, Finsupp.sum, hφx]
    let fInv : ℕ →₀ ZMod p := Finsupp.onFinset (Finset.range N) (fun j ↦ φ.1 (Pi.single j 1))
      fun j hj ↦ by
        rw [Finset.mem_range]
        by_contra hnot
        exact hj (φ.2.choose_spec (Pi.single j 1) fun k hk ↦ Pi.single_eq_of_ne (by omega) 1)
    change (∑ j ∈ fInv.support, fInv j * x j) = ∑ j ∈ Finset.range N, x j * φ.1 (Pi.single j 1)
    have hcongr : (∑ j ∈ fInv.support, fInv j * x j) =
        ∑ j ∈ fInv.support, x j * φ.1 (Pi.single j 1) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [fInv, Finsupp.onFinset_apply, mul_comm]
    rw [hcongr]
    refine Finset.sum_subset Finsupp.support_onFinset_subset fun j _ hj ↦ ?_
    have hj0 := Finsupp.notMem_support_iff.mp hj
    dsimp [fInv] at hj0
    rw [hj0, mul_zero]

/-- Forward direction of `linearMapFiniteSupportEquiv` coincides with `finsuppFormEval`. -/
@[simp]
theorem linearMapFiniteSupportEquiv_apply {p : ℕ} (a : ℕ →₀ ZMod p) :
    (linearMapFiniteSupportEquiv a).1 = finsuppFormEval a := by rfl

/-- Inverse of `linearMapFiniteSupportEquiv` evaluates on standard basis vectors `Pi.single j 1`. -/
@[simp]
theorem linearMapFiniteSupportEquiv_symm_apply {p : ℕ}
    (φ : {φ : (ℕ → ZMod p) →ₗ[ZMod p] ZMod p // ∃ N, ∀ x, (∀ j < N, x j = 0) → φ x = 0})
    (j : ℕ) : (linearMapFiniteSupportEquiv.symm φ) j = φ.1 (Pi.single j 1) := by
  have h := congrArg Subtype.val (linearMapFiniteSupportEquiv.apply_symm_apply φ)
  rw [linearMapFiniteSupportEquiv_apply] at h
  have h1 := LinearMap.congr_fun h (Pi.single j 1)
  rwa [finsuppFormEval_pi_single] at h1

/-! ### Satisfying-Set Cube Density and Density-Reducing Condition Families -/

/-- Strict upper bound on all coordinate indices appearing in the supports of `φ i` (`i ∈ I'`). -/
def finsuppSupportBound {p : ℕ} {ι : Type*} (φ : ι → ℕ →₀ ZMod p) (I' : Finset ι) : ℕ :=
  I'.sup fun i ↦ (φ i).support.sup Nat.succ

/-- Definitional unfolding of `finsuppSupportBound`. -/
theorem finsuppSupportBound_def {p : ℕ} {ι : Type*} (φ : ι → ℕ →₀ ZMod p) (I' : Finset ι) :
    finsuppSupportBound φ I' = I'.sup fun i ↦ (φ i).support.sup Nat.succ := by rfl

/-- The support bound over the empty index finset is `0`. -/
@[simp]
theorem finsuppSupportBound_empty {p : ℕ} {ι : Type*} (φ : ι → ℕ →₀ ZMod p) :
    finsuppSupportBound φ (∅ : Finset ι) = 0 := by
  simp [finsuppSupportBound_def]

/-- Monotonicity of `finsuppSupportBound` under finset inclusion. -/
theorem finsuppSupportBound_mono {p : ℕ} {ι : Type*} (φ : ι → ℕ →₀ ZMod p) {I₁ I₂ : Finset ι}
    (hsub : I₁ ⊆ I₂) : finsuppSupportBound φ I₁ ≤ finsuppSupportBound φ I₂ := by
  rw [finsuppSupportBound_def, finsuppSupportBound_def]
  exact Finset.sup_mono hsub

/-- Characterization of upper bounds on `finsuppSupportBound φ I'`. -/
theorem finsuppSupportBound_le_iff {p : ℕ} {ι : Type*} (φ : ι → ℕ →₀ ZMod p) (I' : Finset ι)
    (N : ℕ) : finsuppSupportBound φ I' ≤ N ↔ ∀ i ∈ I', ∀ j ∈ (φ i).support, j < N := by
  rw [finsuppSupportBound_def]
  exact ⟨fun h i hi j hj ↦ ((Finset.le_sup (f := Nat.succ) hj).trans
      (Finset.le_sup (f := fun i ↦ (φ i).support.sup Nat.succ) hi)).trans h,
    fun h ↦ Finset.sup_le fun i hi ↦ Finset.sup_le fun j hj ↦ Nat.succ_le_of_lt (h i hi j hj)⟩

/-- Uniform cube density on `S ^ N` (at `N = finsuppSupportBound φ I'`) of the satisfying set of
finitely many finitely supported conditions `(φ i, E i)` for `i ∈ I'`. -/
noncomputable def satisfyingSetDensity {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) (I' : Finset ι) : ℝ :=
  let N := finsuppSupportBound φ I'
  Finset.cubeDensity S (fun x : Fin N → ZMod p ↦ ∀ i ∈ I', finsuppFormProj N (φ i) x ∈ E i)

/-- Definitional unfolding of `satisfyingSetDensity`. -/
theorem satisfyingSetDensity_def {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) (I' : Finset ι) :
    satisfyingSetDensity S φ E I' =
      Finset.cubeDensity S (fun x : Fin (finsuppSupportBound φ I') → ZMod p ↦
        ∀ i ∈ I', finsuppFormProj (finsuppSupportBound φ I') (φ i) x ∈ E i) := by rfl

/-- The satisfying-set density of the empty condition finset is `1`. -/
@[simp]
theorem satisfyingSetDensity_empty {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) :
    satisfyingSetDensity S φ E ∅ = 1 := by
  classical
  rw [satisfyingSetDensity_def]
  simp only [finsuppSupportBound_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    Finset.cubeDensity_def, Finset.filter_true_of_mem, Fintype.card_piFinset_const, pow_zero,
    Nat.cast_one, div_one]

/-- `satisfyingSetDensity` is nonnegative. -/
theorem satisfyingSetDensity_nonneg {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) (I' : Finset ι) :
    0 ≤ satisfyingSetDensity S φ E I' := by
  rw [satisfyingSetDensity_def]
  exact Finset.cubeDensity_nonneg S _

/-- `satisfyingSetDensity` is at most `1`. -/
theorem satisfyingSetDensity_le_one {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) (I' : Finset ι) :
    satisfyingSetDensity S φ E I' ≤ 1 := by
  rw [satisfyingSetDensity_def]
  exact Finset.cubeDensity_le_one S _

private lemma finsuppFormProj_cast {p M N : ℕ} (hMN : M ≤ N) {a : ℕ →₀ ZMod p}
    (ha : ∀ j ∈ a.support, j < M) (x : Fin N → ZMod p) :
    finsuppFormProj N a x =
      finsuppFormProj M a (fun j : Fin M ↦ x ⟨j.1, lt_of_lt_of_le j.2 hMN⟩) := by
  rw [finsuppFormProj_apply, finsuppFormProj_apply]
  have hsub : (Finset.univ.filter fun j : Fin N ↦ j.1 < M) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub fun j _ hj ↦ by
    rw [Finset.mem_filter, not_and] at hj
    have hnot : ¬ j.1 < M := fun hlt ↦ hj (Finset.mem_univ j) hlt
    simp [Finsupp.notMem_support_iff.mp (fun hs ↦ hnot (ha j.1 hs))]]
  exact Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
    (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hMN⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Independence of `satisfyingSetDensity` from the ambient dimension `N` whenever
`finsuppSupportBound φ I' ≤ N` and `S` is nonempty. -/
theorem satisfyingSetDensity_eq_cubeDensity_of_le {p : ℕ} {ι : Type*} {S : Finset (ZMod p)}
    (hS : S.Nonempty) (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) (I' : Finset ι)
    {N : ℕ} (hN : finsuppSupportBound φ I' ≤ N) :
    satisfyingSetDensity S φ E I' =
      Finset.cubeDensity S (fun x : Fin N → ZMod p ↦
        ∀ i ∈ I', finsuppFormProj N (φ i) x ∈ E i) := by
  classical
  let N₀ := finsuppSupportBound φ I'
  have hlt := (finsuppSupportBound_le_iff φ I' N₀).mp le_rfl
  let P₀ : (Fin N₀ → ZMod p) → Prop := fun x ↦ ∀ i ∈ I', finsuppFormProj N₀ (φ i) x ∈ E i
  let P : (Fin N → ZMod p) → Prop := fun x ↦ ∀ i ∈ I', finsuppFormProj N (φ i) x ∈ E i
  let join : (Fin N₀ → ZMod p) → (Fin (N - N₀) → ZMod p) → (Fin N → ZMod p) :=
    fun x₀ x₁ k ↦ if hk : k.1 < N₀ then x₀ ⟨k.1, hk⟩ else x₁ ⟨k.1 - N₀, by omega⟩
  have hP_join : ∀ x₀ x₁, P (join x₀ x₁) ↔ P₀ x₀ := fun x₀ x₁ ↦ forall₂_congr fun i hi ↦ by
    rw [finsuppFormProj_cast hN (hlt i hi)]
    rw [(funext fun j ↦ by simp [join, j.2] :
      (fun j : Fin N₀ ↦ join x₀ x₁ ⟨j.1, lt_of_lt_of_le j.2 hN⟩) = x₀)]
  have hcard : ((Fintype.piFinset fun _ : Fin N ↦ S).filter P).card =
      ((Fintype.piFinset fun _ : Fin N₀ ↦ S).filter P₀).card * S.card ^ (N - N₀) := by
    rw [← Fintype.card_piFinset_const S (N - N₀), ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ ↦ join p.1 p.2) ?_ ?_ ?_
    · rintro ⟨x₀, x₁⟩ hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun k ↦ ?_, (hP_join x₀ x₁).mpr hp.1.2⟩
      dsimp [join]
      split_ifs with hk
      · exact Fintype.mem_piFinset.mp hp.1.1 ⟨k.1, hk⟩
      · exact Fintype.mem_piFinset.mp hp.2 ⟨k.1 - N₀, by omega⟩
    · rintro ⟨x₀, x₁⟩ _ ⟨y₀, y₁⟩ _ h
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · simpa [join, j.2] using congrFun h ⟨j.1, lt_of_lt_of_le j.2 hN⟩
      · have hnot : ¬ N₀ + j.1 < N₀ := by omega
        simpa [join, hnot] using congrFun h ⟨N₀ + j.1, by omega⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      let x₀ : Fin N₀ → ZMod p := fun j ↦ x ⟨j.1, lt_of_lt_of_le j.2 hN⟩
      let x₁ : Fin (N - N₀) → ZMod p := fun j ↦ x ⟨N₀ + j.1, by omega⟩
      have hx_eq : join x₀ x₁ = x := funext fun k ↦ by
        dsimp [join, x₀, x₁]
        split_ifs with hk
        · rfl
        · congr 1
          exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hk))
      refine ⟨(x₀, x₁), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hx.1 _,
          (hP_join x₀ x₁).mp (hx_eq.symm ▸ hx.2)⟩,
        Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hx.1 _⟩, hx_eq⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [satisfyingSetDensity_def, Finset.cubeDensity_def, Finset.cubeDensity_def]
  change (((Fintype.piFinset fun _ : Fin N₀ ↦ S).filter P₀).card : ℝ) / (S.card : ℝ) ^ N₀ =
    (((Fintype.piFinset fun _ : Fin N ↦ S).filter P).card : ℝ) / (S.card : ℝ) ^ N
  rw [hcard, Nat.cast_mul, Nat.cast_pow, show (S.card : ℝ) ^ N =
      (S.card : ℝ) ^ N₀ * (S.card : ℝ) ^ (N - N₀) by rw [← pow_add, Nat.add_sub_of_le hN],
    mul_div_mul_right _ _ (pow_ne_zero _ hS_pos.ne')]

/-- Independence of `satisfyingSetDensity` from `N` under coordinatewise strict support bounds. -/
theorem satisfyingSetDensity_eq_cubeDensity_of_forall_lt {p : ℕ} {ι : Type*}
    {S : Finset (ZMod p)} (hS : S.Nonempty) (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p))
    (I' : Finset ι) {N : ℕ} (hN : ∀ i ∈ I', ∀ j ∈ (φ i).support, j < N) :
    satisfyingSetDensity S φ E I' = Finset.cubeDensity S
      (fun x : Fin N → ZMod p ↦ ∀ i ∈ I', finsuppFormProj N (φ i) x ∈ E i) :=
  satisfyingSetDensity_eq_cubeDensity_of_le hS φ E I' ((finsuppSupportBound_le_iff φ I' N).mpr hN)

/-- Adding conditions decreases `satisfyingSetDensity`: if `I₁ ⊆ I₂`, then
`satisfyingSetDensity S φ E I₂ ≤ satisfyingSetDensity S φ E I₁`. -/
theorem satisfyingSetDensity_mono_subset {p : ℕ} {ι : Type*} {S : Finset (ZMod p)}
    {φ : ι → ℕ →₀ ZMod p} {E : ι → Finset (ZMod p)} {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) :
    satisfyingSetDensity S φ E I₂ ≤ satisfyingSetDensity S φ E I₁ := by
  by_cases hS : S.Nonempty
  · rw [satisfyingSetDensity_eq_cubeDensity_of_le hS φ E I₁ (finsuppSupportBound_mono φ hsub),
      satisfyingSetDensity_def]
    exact Finset.cubeDensity_mono fun x _ hx i hi ↦ hx i (hsub hi)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    by_cases hN₂ : finsuppSupportBound φ I₂ = 0
    · have hN₁ : finsuppSupportBound φ I₁ = 0 :=
        Nat.eq_zero_of_le_zero ((finsuppSupportBound_mono φ hsub).trans hN₂.le)
      rw [satisfyingSetDensity_def, satisfyingSetDensity_def]
      revert hN₁ hN₂
      generalize finsuppSupportBound φ I₁ = N₁, finsuppSupportBound φ I₂ = N₂
      rintro rfl rfl
      exact Finset.cubeDensity_mono fun x _ hx i hi ↦ hx i (hsub hi)
    · have hzero : satisfyingSetDensity ∅ φ E I₂ = 0 := by
        classical
        rw [satisfyingSetDensity_def, Finset.cubeDensity_def, Finset.card_empty, Nat.cast_zero,
          zero_pow hN₂, div_zero]
      rw [hzero]
      exact satisfyingSetDensity_nonneg ∅ φ E I₁

/-- Reindexing `satisfyingSetDensity` along an embedding `e : ι' ↪ ι`. -/
theorem satisfyingSetDensity_map {p : ℕ} {ι ι' : Type*} (e : ι' ↪ ι) (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) (I' : Finset ι') :
    satisfyingSetDensity S φ E (I'.map e) = satisfyingSetDensity S (φ ∘ e) (E ∘ e) I' := by
  have hN : finsuppSupportBound φ (I'.map e) = finsuppSupportBound (φ ∘ e) I' := by
    simp [finsuppSupportBound_def, Finset.sup_map, Function.comp_def]
  rw [satisfyingSetDensity_def, satisfyingSetDensity_def]
  revert hN
  generalize finsuppSupportBound φ (I'.map e) = N₁, finsuppSupportBound (φ ∘ e) I' = N₂
  rintro rfl
  exact Finset.cubeDensity_congr fun x _ ↦ by simp

/-- A family of finitely supported conditions `(φ i, E i)` is density-reducing on `S` if there
exists `F : ℕ → ℝ` tending to `0` at infinity such that `satisfyingSetDensity S φ E I' ≤ F I'.card`
for every finite index subset `I' : Finset ι`. -/
def IsDensityReducing {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) : Prop :=
  ∃ F : ℕ → ℝ, Filter.Tendsto F Filter.atTop (𝓝 0) ∧
    ∀ I' : Finset ι, satisfyingSetDensity S φ E I' ≤ F I'.card

/-- Definitional unfolding of `IsDensityReducing`. -/
theorem isDensityReducing_def {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) :
    IsDensityReducing S φ E = (∃ F : ℕ → ℝ, Filter.Tendsto F Filter.atTop (𝓝 0) ∧
      ∀ I' : Finset ι, satisfyingSetDensity S φ E I' ≤ F I'.card) := by rfl

/-- Characterization of `IsDensityReducing`. -/
@[simp, grind =]
theorem isDensityReducing_iff {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) :
    IsDensityReducing S φ E ↔ (∃ F : ℕ → ℝ, Filter.Tendsto F Filter.atTop (𝓝 0) ∧
      ∀ I' : Finset ι, satisfyingSetDensity S φ E I' ≤ F I'.card) := by rfl

/-- `ε-K` characterization of `IsDensityReducing`. -/
theorem isDensityReducing_iff_forall_pos {p : ℕ} {ι : Type*} (S : Finset (ZMod p))
    (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) :
    IsDensityReducing S φ E ↔ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ I' : Finset ι, K ≤ I'.card →
      satisfyingSetDensity S φ E I' ≤ ε := by
  rw [isDensityReducing_iff]
  constructor
  · rintro ⟨F, hF, hbound⟩ ε hε
    rw [Metric.tendsto_atTop] at hF
    obtain ⟨K, hK⟩ := hF ε hε
    refine ⟨K, fun I' hI' ↦ (hbound I').trans ?_⟩
    have hdist := hK I'.card hI'
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  · intro hall
    let F : ℕ → ℝ := fun k ↦ sSup (satisfyingSetDensity S φ E '' {I' : Finset ι | I'.card = k})
    have hbdd : ∀ k, BddAbove (satisfyingSetDensity S φ E '' {I' : Finset ι | I'.card = k}) :=
      fun _ ↦ ⟨1, by rintro _ ⟨J, _, rfl⟩; exact satisfyingSetDensity_le_one S φ E J⟩
    refine ⟨F, ?_, fun I' ↦ le_csSup (hbdd I'.card) ⟨I', Set.mem_ofPred_eq.mpr rfl, rfl⟩⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hall (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hnonneg : 0 ≤ F k := by
      dsimp [F]
      by_cases hne : (satisfyingSetDensity S φ E '' {I' : Finset ι | I'.card = k}).Nonempty
      · obtain ⟨d, ⟨I', hI'k, rfl⟩⟩ := hne
        exact (satisfyingSetDensity_nonneg S φ E I').trans (le_csSup (hbdd k) ⟨I', hI'k, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Real.sSup_empty]
    have hle : F k ≤ ε / 2 := by
      dsimp [F]
      by_cases hne : (satisfyingSetDensity S φ E '' {I' : Finset ι | I'.card = k}).Nonempty
      · refine csSup_le hne ?_
        rintro _ ⟨I', hI'k, rfl⟩
        exact hK I' (by change I'.card = k at hI'k; exact hI'k ▸ hk)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Real.sSup_empty]
        linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith

/-- Precomposing a density-reducing family with an injective map preserves density reduction. -/
theorem IsDensityReducing.comp_injective {p : ℕ} {ι ι' : Type*} {S : Finset (ZMod p)}
    {φ : ι → ℕ →₀ ZMod p} {E : ι → Finset (ZMod p)} (h : IsDensityReducing S φ E)
    {f : ι' → ι} (hf : Function.Injective f) :
    IsDensityReducing S (φ ∘ f) (E ∘ f) := by
  obtain ⟨F, hF, hbound⟩ := h
  refine ⟨F, hF, fun I' ↦ ?_⟩
  have hmap := satisfyingSetDensity_map ⟨f, hf⟩ S φ E I'
  simpa using hmap.symm.trans_le (hbound (I'.map ⟨f, hf⟩))

/-- Invariance of `IsDensityReducing` under reindexing by an equivalence. -/
theorem isDensityReducing_comp_equiv {p : ℕ} {ι ι' : Type*} (e : ι' ≃ ι)
    (S : Finset (ZMod p)) (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)) :
    IsDensityReducing S (φ ∘ e) (E ∘ e) ↔ IsDensityReducing S φ E :=
  ⟨fun h ↦ by
    simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-! ### Boolean Cube Examples and Open Characterization Predicate -/

private lemma not_tendsto_zero_of_ge_pos {F : ℕ → ℝ} {c : ℝ}
    (hF : Filter.Tendsto F Filter.atTop (𝓝 0)) (hc : 0 < c)
    (hge : ∀ k, 1 ≤ k → c ≤ F k) : False := by
  rw [Metric.tendsto_atTop] at hF
  obtain ⟨K, hK⟩ := hF (c / 2) (half_pos hc)
  have h1 := hge (max 1 K) (le_max_left 1 K)
  have h2 := hK (max 1 K) (le_max_right 1 K)
  rw [Real.dist_eq, sub_zero] at h2
  linarith [le_abs_self (F (max 1 K))]

private lemma cubeDensity_bool_zero_subset {p N : ℕ} [Fact p.Prime] (J : Finset (Fin N)) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x : Fin N → ZMod p ↦ ∀ j ∈ J, x j = 0) =
      (2 : ℝ)⁻¹ ^ J.card := by
  rw [Finset.cubeDensity_forall_mem_eq (by simp) J (fun _ ↦ 0) (fun _ _ ↦ by simp),
    Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1), Nat.cast_ofNat, zpow_neg, zpow_natCast,
    inv_pow]

/-- The coordinate-zeroing family `{x_i = 0 : i ∈ ℕ}` is density-reducing on `S = {0, 1}` with
decay bound `F(k) = 2⁻¹ ^ k`. -/
theorem isDensityReducing_coordZero_bool {p : ℕ} [Fact p.Prime] :
    IsDensityReducing ({0, 1} : Finset (ZMod p))
      (fun i : ℕ ↦ Finsupp.single i (1 : ZMod p)) (fun _ ↦ ({0} : Finset (ZMod p))) := by
  classical
  let S : Finset (ZMod p) := {0, 1}
  let φ : ℕ → ℕ →₀ ZMod p := fun i ↦ Finsupp.single i 1
  let E : ℕ → Finset (ZMod p) := fun _ ↦ {0}
  refine ⟨fun k ↦ (2 : ℝ)⁻¹ ^ k,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun I' ↦ ?_⟩
  let N : ℕ := finsuppSupportBound φ I'
  have hN : ∀ i ∈ I', i < N := fun i hi ↦ (finsuppSupportBound_le_iff φ I' N).mp le_rfl i hi i
    (Finsupp.mem_support_iff.mpr (by simp [φ]))
  let J : Finset (Fin N) := I'.attach.image fun i ↦ ⟨i.1, hN i.1 i.2⟩
  have hJ_card : J.card = I'.card :=
    (Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (congrArg Fin.val h)).trans
      Finset.card_attach
  have hproj_single : ∀ i (hi : i < N) (x : Fin N → ZMod p),
      finsuppFormProj N (φ i) x = x ⟨i, hi⟩ := fun i hi x ↦ by
    rw [finsuppFormProj_apply, Finset.sum_eq_single ⟨i, hi⟩
      (fun k _ hki ↦ by simp [φ, Fin.ext_iff.not.mp hki])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp [φ]
  have hcongr : Finset.cubeDensity S (fun x : Fin N → ZMod p ↦
      ∀ i ∈ I', finsuppFormProj N (φ i) x ∈ E i) =
      Finset.cubeDensity S (fun x : Fin N → ZMod p ↦ ∀ j ∈ J, x j = 0) :=
    Finset.cubeDensity_congr fun x _ ↦ ⟨fun hx j hj ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      simpa [E, hproj_single i.1 (hN i.1 i.2) x] using hx i.1 i.2,
      fun hx i hi ↦ by
        have hxj := hx ⟨i, hN i hi⟩ (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
        simp [E, hproj_single i (hN i hi) x, hxj]⟩
  rw [satisfyingSetDensity_def, hcongr, cubeDensity_bool_zero_subset J, hJ_card]

/-- The pairwise coordinate-sum family `{x₀ + x_{i+1} ∈ {0, 1} : i ∈ ℕ}` is not density-reducing
on `S = {0, 1}`. -/
theorem not_isDensityReducing_pairSum_bool {p : ℕ} [Fact p.Prime] :
    ¬ IsDensityReducing ({0, 1} : Finset (ZMod p))
      (fun i : ℕ ↦ Finsupp.single 0 (1 : ZMod p) + Finsupp.single (i + 1) 1)
      (fun _ ↦ ({0, 1} : Finset (ZMod p))) := by
  classical
  let S : Finset (ZMod p) := {0, 1}
  let φ : ℕ → ℕ →₀ ZMod p := fun i ↦ Finsupp.single 0 1 + Finsupp.single (i + 1) 1
  let E : ℕ → Finset (ZMod p) := fun _ ↦ S
  rintro ⟨F, hF, hbound⟩
  refine not_tendsto_zero_of_ge_pos hF (by norm_num : (0 : ℝ) < 1 / 2) fun k _ ↦ ?_
  let I' : Finset ℕ := Finset.range k
  let N : ℕ := k + 1
  have hlt : ∀ i ∈ I', ∀ j ∈ (φ i).support, j < N := fun i hi j hj ↦ by
    have hik : i < k := Finset.mem_range.mp hi
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj0 | hj1
    · obtain rfl : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj0)
      omega
    · obtain rfl : j = i + 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj1)
      omega
  have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have heq := satisfyingSetDensity_eq_cubeDensity_of_forall_lt hSne φ E I' hlt
  have h0_dens : (1 / 2 : ℝ) = Finset.cubeDensity S (fun x : Fin N → ZMod p ↦
      ∀ j ∈ ({⟨0, Nat.succ_pos k⟩} : Finset (Fin N)), x j = 0) := by
    rw [cubeDensity_bool_zero_subset, Finset.card_singleton, pow_one, one_div]
  have hmono : Finset.cubeDensity S (fun x : Fin N → ZMod p ↦
        ∀ j ∈ ({⟨0, Nat.succ_pos k⟩} : Finset (Fin N)), x j = 0) ≤
      Finset.cubeDensity S (fun x : Fin N → ZMod p ↦
        ∀ i ∈ I', finsuppFormProj N (φ i) x ∈ E i) := by
    refine Finset.cubeDensity_mono fun x hx hx0 i hi ↦ ?_
    have hx0' : x ⟨0, Nat.succ_pos k⟩ = 0 := hx0 _ (Finset.mem_singleton_self _)
    have hik : i < k := Finset.mem_range.mp hi
    have hsingle : ∀ (a : ℕ) (ha : a < N),
        (∑ j : Fin N, (Finsupp.single a (1 : ZMod p)) j.1 * x j) = x ⟨a, ha⟩ := fun a ha ↦ by
      rw [Finset.sum_eq_single ⟨a, ha⟩ (fun j _ hj ↦ by simp [Fin.ext_iff.not.mp hj])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp
    have hproj : finsuppFormProj N (φ i) x =
        x ⟨0, Nat.succ_pos k⟩ + x ⟨i + 1, Nat.succ_lt_succ hik⟩ := by
      simp only [φ, map_add, LinearMap.add_apply, finsuppFormProj_apply]
      rw [hsingle 0 (Nat.succ_pos k), hsingle (i + 1) (Nat.succ_lt_succ hik)]
    rw [hproj, hx0', zero_add]
    exact Fintype.mem_piFinset.mp hx ⟨i + 1, Nat.succ_lt_succ hik⟩
  have hle' : satisfyingSetDensity S φ E I' ≤ F I'.card := hbound I'
  exact (h0_dens.trans_le (hmono.trans_eq heq.symm)).trans
    (by simpa [I', Finset.card_range] using hle')

/-- For `3 ≤ p` prime, `{0, 1}` is a strict subset of `ZMod p` and the pairwise coordinate-sum
family is not density-reducing on `{0, 1}`. -/
theorem pairSum_bool_strict_counterexample {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (({0, 1} : Finset (ZMod p)) ≠ Finset.univ) ∧
      ¬ IsDensityReducing ({0, 1} : Finset (ZMod p))
        (fun i : ℕ ↦ Finsupp.single 0 (1 : ZMod p) + Finsupp.single (i + 1) 1)
        (fun _ ↦ ({0, 1} : Finset (ZMod p))) := by
  refine ⟨fun heq ↦ ?_, not_isDensityReducing_pairSum_bool⟩
  have hle : ({0, 1} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
  rw [heq, Finset.card_univ, ZMod.card p] at hle
  omega

/-- Predicate testing whether a candidate property `P` characterizes density-reducing families of
finitely supported strict-subset conditions `(φ, E)` on `S`. -/
def IsDensityReducingCharacterization.{u} (p : ℕ) [NeZero p] (S : Finset (ZMod p))
    (P : ∀ {ι : Type u}, (ι → ℕ →₀ ZMod p) → (ι → Finset (ZMod p)) → Prop) : Prop :=
  ∀ {ι : Type u} (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)),
    (∀ i, E i ≠ Finset.univ) → (IsDensityReducing S φ E ↔ P φ E)

/-- Definitional unfolding of `IsDensityReducingCharacterization`. -/
theorem isDensityReducingCharacterization_def.{u} (p : ℕ) [NeZero p] (S : Finset (ZMod p))
    (P : ∀ {ι : Type u}, (ι → ℕ →₀ ZMod p) → (ι → Finset (ZMod p)) → Prop) :
    IsDensityReducingCharacterization p S P =
      (∀ {ι : Type u} (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)),
        (∀ i, E i ≠ Finset.univ) → (IsDensityReducing S φ E ↔ P φ E)) := by rfl

/-- Characterization of `IsDensityReducingCharacterization`. -/
@[simp, grind =]
theorem isDensityReducingCharacterization_iff.{u} (p : ℕ) [NeZero p] (S : Finset (ZMod p))
    (P : ∀ {ι : Type u}, (ι → ℕ →₀ ZMod p) → (ι → Finset (ZMod p)) → Prop) :
    IsDensityReducingCharacterization p S P ↔
      ∀ {ι : Type u} (φ : ι → ℕ →₀ ZMod p) (E : ι → Finset (ZMod p)),
        (∀ i, E i ≠ Finset.univ) → (IsDensityReducing S φ E ↔ P φ E) := by rfl

end Papers.arxiv_2405_04391
