module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.RepresentationTheory.Pseudoreflection
public import TauCeti.RepresentationTheory.SymmetricAlgebra.RegularRepresentation

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Combinatorics.Young.BoxShuffle

/-!
# Type A Grassmannian Weyl Group, Weyl Vector, and Box-Diagram Shuffles

This module formalizes, in Lean with standard axioms, the Type A Grassmannian Weyl-group data
`(W_g = S_{k+m}, W_k = S_k × S_m)` underlying the Clifford-algebra approach to Grassmannian
Schubert calculus:

- the faithful left permutation representation `permWeightAction K n` of `S_n` on `Fin n → K`,
  its generation by pseudoreflections (transpositions) in characteristic zero, and the Young
  subgroup `youngSubgroup k m` (`≃* Perm (Fin k) × Perm (Fin m)`),
- the Weyl vector `weylVector K n` (`ρ_j = (n - 1 - 2j) / 2`), regularity of `weylDual K n` and
  `Module.Dual.eval K _ ρ`, and the finset `shuffles k m` (`W^1`) of `(k, m)`-shuffles together
  with its `(gl_k ⊕ gl_m)`-dominant-chamber characterization,
- unique coset factorization `existsUnique_youngSubgroup_mul_shuffle` (`W_k × W^1 → W_g`), the
  canonical Maya/box-shuffle bijection `boxDiagramEquivShuffle : BoxDiagram k m ≃ shuffles k m`,
  its explicit shifted-weight formulas on `weylVector K (k + m)`, and `(shuffles k m).card =
  (k + m).choose k`,
- the standard dual basis `stdDualBasis K n` of `Module.Dual K (Fin n → K)` intertwining the
  contragredient `S_n`-action on `SymmetricAlgebra K (Module.Dual K (Fin n → K))` with
  `MvPolynomial.rename` and `MvPolynomial.aeval`.

## Main declarations

- `Papers.arxiv_2411_11663.permWeightAction`,
  `Papers.arxiv_2411_11663.permWeightAction_injective`,
  `Papers.arxiv_2411_11663.pseudoreflectionSubgroup_permWeightAction`.
- `Papers.arxiv_2411_11663.youngSubgroup`,
  `Papers.arxiv_2411_11663.youngSubgroupMulEquiv`,
  `Papers.arxiv_2411_11663.weylVector`, `Papers.arxiv_2411_11663.weylDual`,
  `Papers.arxiv_2411_11663.injective_dual_dual_eval`,
  `Papers.arxiv_2411_11663.injective_dual_weylDual`.
- `Papers.arxiv_2411_11663.shuffles`,
  `Papers.arxiv_2411_11663.mem_shuffles_iff_weylVector_dominant`,
  `Papers.arxiv_2411_11663.existsUnique_youngSubgroup_mul_shuffle`,
  `Papers.arxiv_2411_11663.boxDiagramEquivShuffle`,
  `Papers.arxiv_2411_11663.permWeightAction_boxDiagramEquivShuffle_weylVector_inl`,
  `Papers.arxiv_2411_11663.permWeightAction_boxDiagramEquivShuffle_weylVector_inr`,
  `Papers.arxiv_2411_11663.card_shuffles`.
- `Papers.arxiv_2411_11663.stdDualBasis`,
  `Papers.arxiv_2411_11663.aeval_equivMvPolynomial_stdDualBasis`,
  `Papers.arxiv_2411_11663.equivMvPolynomial_symmetricAlgebra_permWeightAction_dual`.

## Source correspondence

- `arXiv:2411.11663v1`, Section 1 (`(1.3)` / `\eqref{w1}` and Grassmannian Weyl cosets,
  lines 585–590), Section 2 (spin highest weights `σ ρ - ρ_k`, lines 685–688), and Section 3
  (Example 3.1 explicit Weyl vector `ρ` and shuffle orbits, lines 784–788).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11663

/-! ### Type A Weyl Group, Weyl Vector, and Grassmannian Shuffles -/

section TypeAWeylAndShuffles

/-- Left permutation action `(σ • w) i = w (σ⁻¹ i)` of `Equiv.Perm (Fin n)` on weight vectors
`Fin n → K`. -/
def permWeightAction (K : Type*) [CommRing K] (n : ℕ) :
    Representation K (Equiv.Perm (Fin n)) (Fin n → K) where
  toFun σ := LinearMap.funLeft K K (σ⁻¹ : Equiv.Perm (Fin n))
  map_one' := by ext; rfl
  map_mul' σ τ := by ext w i; simp [LinearMap.funLeft_apply, mul_inv_rev]

/-- Unfolds `permWeightAction`. -/
theorem permWeightAction_def (K : Type*) [CommRing K] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permWeightAction K n σ = LinearMap.funLeft K K (σ⁻¹ : Equiv.Perm (Fin n)) := (rfl)

/-- Pointwise formula `(permWeightAction K n σ w) i = w (σ⁻¹ i)`. -/
@[simp, grind =] theorem permWeightAction_apply {K : Type*} [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (w : Fin n → K) (i : Fin n) :
    permWeightAction K n σ w i = w (σ⁻¹ i) := (rfl)

/-- Contragredient action of `permWeightAction` on dual functionals at `Pi.single i 1`. -/
theorem permWeightAction_dual_single {K : Type*} [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (φ : Module.Dual K (Fin n → K)) (i : Fin n) :
    (permWeightAction K n).dual σ φ (Pi.single i 1) = φ (Pi.single (σ⁻¹ i) 1) := by
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
  congr 1; ext j
  change (Pi.single i (1 : K) : Fin n → K) (σ j) = (Pi.single (σ⁻¹ i) (1 : K) : Fin n → K) j
  rcases eq_or_ne j (σ⁻¹ i) with rfl | hne
  · simp
  · rw [Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne (fun h ↦ hne (by rw [← h, Equiv.Perm.inv_def, σ.symm_apply_apply]))]

/-- `permWeightAction K n` is faithful over any nontrivial commutative ring `K`. -/
theorem permWeightAction_injective (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    Function.Injective (permWeightAction K n) := fun σ τ h ↦ by
  refine Equiv.ext fun i ↦ ?_
  by_contra hne
  have heval := congr_fun (LinearMap.congr_fun h (Pi.single i (1 : K))) (σ i)
  have hne' : τ⁻¹ (σ i) ≠ i := fun heq ↦ hne (by
    have hτ := congrArg τ heq; rwa [Equiv.Perm.inv_def, τ.apply_symm_apply] at hτ)
  rw [permWeightAction_apply, permWeightAction_apply, Equiv.Perm.inv_def, σ.symm_apply_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hne'] at heval
  exact one_ne_zero heval

/-- Over any field, `permWeightAction K n` is generated by pseudoreflections (transpositions). -/
theorem pseudoreflectionSubgroup_permWeightAction (K : Type*) [Field K] (n : ℕ) :
    (permWeightAction K n).pseudoreflectionSubgroup = ⊤ := by
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro g ⟨x, y, hxy, rfl⟩
  refine (permWeightAction K n).mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one ?_
  let diff : (Fin n → K) →ₗ[K] K :=
    LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) x -
      LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) y
  have hker : LinearMap.ker diff = (permWeightAction K n (Equiv.swap x y)).fixedSubmodule := by
    ext v; rw [LinearMap.mem_ker, LinearMap.mem_fixedSubmodule_iff]
    dsimp only [diff]; rw [LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.proj_apply,
      sub_eq_zero]
    refine ⟨fun hv ↦ funext fun i ↦ ?_, fun hv ↦ ?_⟩
    · simp only [permWeightAction_apply, Equiv.swap_inv]
      rcases eq_or_ne i x with rfl | hix
      · rw [Equiv.swap_apply_left, hv]
      · rcases eq_or_ne i y with rfl | hiy
        · rw [Equiv.swap_apply_right, hv]
        · rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
    · have hx := congr_fun hv x
      simpa only [permWeightAction_apply, Equiv.swap_inv, Equiv.swap_apply_left] using hx.symm
  have hsurj : Function.Surjective diff := fun c ↦
    ⟨Pi.single x c, by simp [diff, Pi.single_eq_of_ne hxy.symm]⟩
  rw [← hker, (diff.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]

/-- The Young subgroup `S_k × S_m ≤ Equiv.Perm (Fin (k + m))` preserving `{0, …, k - 1}` and
`{k, …, k + m - 1}`. -/
def youngSubgroup (k m : ℕ) : Subgroup (Equiv.Perm (Fin (k + m))) :=
  TauCeti.fiberSubgroup (fun x : Fin (k + m) ↦ decide (x.val < k))

/-- Unfolds `youngSubgroup`. -/
theorem youngSubgroup_def (k m : ℕ) :
    youngSubgroup k m = TauCeti.fiberSubgroup (fun x : Fin (k + m) ↦ decide (x.val < k)) := (rfl)

/-- Membership in `youngSubgroup k m`: `w` preserves `< k` on `Fin (k + m)`. -/
@[simp, grind =] theorem mem_youngSubgroup_iff {k m : ℕ} {w : Equiv.Perm (Fin (k + m))} :
    w ∈ youngSubgroup k m ↔ ∀ x : Fin (k + m), ((w x).val < k ↔ x.val < k) := by
  simp [youngSubgroup, TauCeti.mem_fiberSubgroup, decide_eq_decide]

private theorem permCongr_symm_mem_range_sumCongrHom {k m : ℕ} (w : youngSubgroup k m) :
    finSumFinEquiv.symm.permCongr w.1 ∈ (Equiv.Perm.sumCongrHom (Fin k) (Fin m)).range := by
  rw [← TauCeti.fiberSubgroup_isLeft, TauCeti.mem_fiberSubgroup]; rintro (i | j)
  · have hw := (mem_youngSubgroup_iff.mp w.2 (finSumFinEquiv (.inl i))).mpr (by simp)
    obtain ⟨i' | j', hz⟩ := finSumFinEquiv.surjective (w.1 (finSumFinEquiv (.inl i)))
    · change (finSumFinEquiv.symm (w.1 (finSumFinEquiv (.inl i)))).isLeft = true
      rw [← hz, finSumFinEquiv.symm_apply_apply]; rfl
    · rw [← hz] at hw; simp at hw
  · have hw := mt (mem_youngSubgroup_iff.mp w.2 (finSumFinEquiv (.inr j))).mp (by simp)
    obtain ⟨i' | j', hz⟩ := finSumFinEquiv.surjective (w.1 (finSumFinEquiv (.inr j)))
    · rw [← hz] at hw; simp at hw
    · change (finSumFinEquiv.symm (w.1 (finSumFinEquiv (.inr j)))).isLeft = false
      rw [← hz, finSumFinEquiv.symm_apply_apply]; rfl

/-- Group isomorphism `(Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) ≃* youngSubgroup k m`. -/
noncomputable def youngSubgroupMulEquiv (k m : ℕ) :
    (Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) ≃* youngSubgroup k m where
  toFun pq := ⟨finSumFinEquiv.permCongr (Equiv.Perm.sumCongr pq.1 pq.2), by
    rw [mem_youngSubgroup_iff]; intro x
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x <;> simp [Equiv.permCongr_apply]⟩
  invFun w := (Equiv.Perm.sumCongrHom_injective.mem_range_iff_existsUnique.mp
    (permCongr_symm_mem_range_sumCongrHom w)).choose
  left_inv pq := by
    let w : youngSubgroup k m := ⟨finSumFinEquiv.permCongr (Equiv.Perm.sumCongr pq.1 pq.2), by
      rw [mem_youngSubgroup_iff]; intro x
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x <;> simp [Equiv.permCongr_apply]⟩
    have hspec := (Equiv.Perm.sumCongrHom_injective.mem_range_iff_existsUnique.mp
      (permCongr_symm_mem_range_sumCongrHom w)).choose_spec.1
    refine Equiv.Perm.sumCongrHom_injective (hspec.trans ?_)
    ext (i | j) <;> simp [w, Equiv.permCongr_apply]
  right_inv w := Subtype.ext <| by
    change finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom _ _ _) = w.1
    rw [(Equiv.Perm.sumCongrHom_injective.mem_range_iff_existsUnique.mp
      (permCongr_symm_mem_range_sumCongrHom w)).choose_spec.1]; ext x; simp [Equiv.permCongr_apply]
  map_mul' p q := Subtype.ext <| by
    change finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom _ _ (p * q)) = _
    rw [map_mul, Equiv.permCongr_mul]; rfl

/-- Evaluates `youngSubgroupMulEquiv k m` via `finSumFinEquiv.permCongr`. -/
@[simp, grind =] theorem coe_youngSubgroupMulEquiv_apply (k m : ℕ)
    (pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) :
    ((youngSubgroupMulEquiv k m pq : youngSubgroup k m) : Equiv.Perm (Fin (k + m))) =
      finSumFinEquiv.permCongr (Equiv.Perm.sumCongr pq.1 pq.2) := by
  rw [youngSubgroupMulEquiv]; rfl

/-- The Type A Weyl vector `ρ = ((n - 1)/2, (n - 3)/2, …, -(n - 1)/2) ∈ K^n` (half-sum of positive
roots of `sl_n`). -/
noncomputable def weylVector (K : Type*) [Field K] (n : ℕ) : Fin n → K :=
  fun j ↦ (((n : ℤ) - 1 - 2 * (j : ℤ) : ℤ) : K) / 2

/-- Unfolds `weylVector`. -/
theorem weylVector_def (K : Type*) [Field K] (n : ℕ) :
    weylVector K n = fun j : Fin n ↦ (((n : ℤ) - 1 - 2 * (j : ℤ) : ℤ) : K) / 2 := (rfl)

/-- Pointwise formula for `weylVector`. -/
@[simp, grind =] theorem weylVector_apply (K : Type*) [Field K] (n : ℕ) (j : Fin n) :
    weylVector K n j = (((n : ℤ) - 1 - 2 * (j : ℤ) : ℤ) : K) / 2 := (rfl)

/-- Over an ordered field `K`, `weylVector K n` is strictly decreasing (`StrictAnti`). -/
theorem strictAnti_weylVector (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) : StrictAnti (weylVector K n) := fun i j hij ↦ by
  rw [weylVector_apply, weylVector_apply, div_lt_div_iff_of_pos_right two_pos]
  exact_mod_cast (by have : (i : ℕ) < (j : ℕ) := hij; omega :
    ((n : ℤ) - 1 - 2 * (j : ℤ)) < (n : ℤ) - 1 - 2 * (i : ℤ))

/-- Over any field of characteristic zero, `weylVector K n` has pairwise distinct coordinates. -/
theorem weylVector_injective (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Function.Injective (weylVector K n) := fun i j hij ↦ by
  rw [weylVector_apply, weylVector_apply, div_eq_div_iff two_ne_zero two_ne_zero,
    mul_left_inj' two_ne_zero, Int.cast_inj] at hij; exact Fin.ext (by omega)

/-- Dual functional on `Fin n → K` pairing against `weylVector K n`: `w ↦ ∑ j, ρ_j * w_j`. -/
noncomputable def weylDual (K : Type*) [Field K] (n : ℕ) : Module.Dual K (Fin n → K) :=
  ∑ j : Fin n, weylVector K n j • LinearMap.proj j

/-- Unfolds `weylDual`. -/
theorem weylDual_def (K : Type*) [Field K] (n : ℕ) :
    weylDual K n = ∑ j : Fin n, weylVector K n j • LinearMap.proj j := (rfl)

/-- Evaluating `weylDual K n` on `w` gives `∑ j, weylVector K n j * w j`. -/
@[simp, grind =] theorem weylDual_apply (K : Type*) [Field K] (n : ℕ) (w : Fin n → K) :
    weylDual K n w = ∑ j : Fin n, weylVector K n j * w j := by simp [weylDual, LinearMap.sum_apply]

/-- Converts any coordinate vector `ρ : Fin n → K` to the dual functional
`w ↦ ∑ j, ρ j * w j` in `Module.Dual K (Fin n → K)`. -/
noncomputable def coordDual (K : Type*) [CommRing K] {n : ℕ} (ρ : Fin n → K) :
    Module.Dual K (Fin n → K) :=
  ∑ j : Fin n, ρ j • LinearMap.proj j

/-- Unfolds `coordDual`. -/
theorem coordDual_def (K : Type*) [CommRing K] {n : ℕ} (ρ : Fin n → K) :
    coordDual K ρ = ∑ j : Fin n, ρ j • LinearMap.proj j := (rfl)

/-- Evaluating `coordDual K ρ` on `w` gives `∑ j, ρ j * w j`. -/
@[simp, grind =] theorem coordDual_apply {K : Type*} [CommRing K] {n : ℕ} (ρ w : Fin n → K) :
    coordDual K ρ w = ∑ j : Fin n, ρ j * w j := by simp [coordDual, LinearMap.sum_apply]

/-- `coordDual K (weylVector K n)` equals `weylDual K n`. -/
@[simp] theorem coordDual_weylVector (K : Type*) [Field K] (n : ℕ) :
    coordDual K (weylVector K n) = weylDual K n := by
  ext w; simp [coordDual_apply, weylDual_apply]

/-- Under `(permWeightAction K n).dual`, `σ • coordDual K ρ` evaluates at `Pi.single i 1` to
`ρ (σ⁻¹ i)`. -/
theorem permWeightAction_dual_coordDual_single {K : Type*} [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (ρ : Fin n → K) (i : Fin n) :
    (permWeightAction K n).dual σ (coordDual K ρ) (Pi.single i 1) = ρ (σ⁻¹ i) := by
  rw [permWeightAction_dual_single, coordDual_apply, Finset.sum_eq_single (σ⁻¹ i)]
  · simp
  · intro j _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Double-dual equivariance of `Module.Dual.eval` for `permWeightAction`. -/
@[grind =] theorem permWeightAction_dual_dual_eval {K : Type*} [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (ρ : Fin n → K) :
    (permWeightAction K n).dual.dual σ (Module.Dual.eval K (Fin n → K) ρ) =
      Module.Dual.eval K (Fin n → K) (permWeightAction K n σ ρ) := by
  ext φ
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    Module.Dual.eval_apply, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, Module.Dual.eval_apply]
  congr 1

/-- Under `(permWeightAction K n).dual.dual`, `σ • (Module.Dual.eval K _ ρ)` acts at
`LinearMap.proj i` by `ρ (σ⁻¹ i)`. -/
theorem permWeightAction_dual_dual_eval_single {K : Type*} [Field K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (ρ : Fin n → K) (i : Fin n) :
    (permWeightAction K n).dual.dual σ (Module.Dual.eval K (Fin n → K) ρ)
        (LinearMap.proj i) = ρ (σ⁻¹ i) := by
  rw [permWeightAction_dual_dual_eval, Module.Dual.eval_apply, LinearMap.proj_apply,
    permWeightAction_apply]

/-- Regularity of `Module.Dual.eval K _ ρ`: if `ρ : Fin n → K` has pairwise distinct coordinates,
its `S_n`-orbit map under `(permWeightAction K n).dual.dual` is injective. -/
theorem injective_dual_dual_eval {K : Type*} [Field K] {n : ℕ} {ρ : Fin n → K}
    (hρ : Function.Injective ρ) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      (permWeightAction K n).dual.dual σ (Module.Dual.eval K (Fin n → K) ρ)) := fun _ _ h ↦
  inv_injective <| Equiv.ext fun i ↦ hρ <| by
    simpa only [permWeightAction_dual_dual_eval_single] using
      LinearMap.congr_fun h (LinearMap.proj i)

/-- Regularity of `coordDual K ρ`: if `ρ : Fin n → K` has pairwise distinct coordinates, its
`S_n`-orbit map `σ ↦ σ • coordDual K ρ` is injective. -/
theorem injective_dual_coordDual {K : Type*} [CommRing K] {n : ℕ} {ρ : Fin n → K}
    (hρ : Function.Injective ρ) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      (permWeightAction K n).dual σ (coordDual K ρ)) := fun _ _ h ↦
  inv_injective <| Equiv.ext fun i ↦ hρ <| by
    simpa only [permWeightAction_dual_coordDual_single] using LinearMap.congr_fun h (Pi.single i 1)

/-- Regularity of `weylDual K n`: its `S_n`-orbit map `σ ↦ σ • weylDual K n` is injective in
characteristic zero. -/
theorem injective_dual_weylDual (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦
      (permWeightAction K n).dual σ (weylDual K n)) :=
  injective_dual_coordDual (weylVector_injective K n)

/-- The finset `W^1` of `(k, m)`-shuffles inside `Equiv.Perm (Fin (k + m))`. -/
def shuffles (k m : ℕ) : Finset (Equiv.Perm (Fin (k + m))) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin (k + m)) ↦
    StrictMono (fun i : Fin k ↦ σ⁻¹ (finSumFinEquiv (.inl i))) ∧
      StrictMono (fun j : Fin m ↦ σ⁻¹ (finSumFinEquiv (.inr j)))

/-- Unfolds `shuffles`. -/
theorem shuffles_def (k m : ℕ) :
    shuffles k m = Finset.univ.filter fun σ : Equiv.Perm (Fin (k + m)) ↦
      StrictMono (fun i : Fin k ↦ σ⁻¹ (finSumFinEquiv (.inl i))) ∧
        StrictMono (fun j : Fin m ↦ σ⁻¹ (finSumFinEquiv (.inr j))) := (rfl)

/-- Membership characterization for `shuffles k m`. -/
@[simp, grind =] theorem mem_shuffles_iff {k m : ℕ} {σ : Equiv.Perm (Fin (k + m))} :
    σ ∈ shuffles k m ↔ StrictMono (fun i : Fin k ↦ σ⁻¹ (finSumFinEquiv (.inl i))) ∧
      StrictMono (fun j : Fin m ↦ σ⁻¹ (finSumFinEquiv (.inr j))) := by
  rw [shuffles, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- **Dominant-chamber characterization of `W^1`**: over an ordered field `K`,
`σ ∈ shuffles k m` if and only if the permuted Weyl vector `σ • ρ` is `(gl_k ⊕ gl_m)`-dominant. -/
theorem mem_shuffles_iff_weylVector_dominant (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (k m : ℕ) (σ : Equiv.Perm (Fin (k + m))) :
    σ ∈ shuffles k m ↔
      StrictAnti (fun i : Fin k ↦
        permWeightAction K (k + m) σ (weylVector K (k + m)) (finSumFinEquiv (.inl i))) ∧
      StrictAnti (fun j : Fin m ↦
        permWeightAction K (k + m) σ (weylVector K (k + m)) (finSumFinEquiv (.inr j))) := by
  rw [mem_shuffles_iff]
  have hanti := strictAnti_weylVector K (k + m)
  refine and_congr ⟨fun h ↦ hanti.comp_strictMono h, fun h a b hab ↦ ?_⟩
    ⟨fun h ↦ hanti.comp_strictMono h, fun h a b hab ↦ ?_⟩
  · by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hab.ne (Sum.inl_injective (finSumFinEquiv.injective (σ⁻¹.injective heq.symm)))
    · exact (h hab).not_gt (hanti hlt)
  · by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hab.ne (Sum.inr_injective (finSumFinEquiv.injective (σ⁻¹.injective heq.symm)))
    · exact (h hab).not_gt (hanti hlt)

private theorem eq_of_shuffle_inl_eq {k m : ℕ} {σ τ : Equiv.Perm (Fin (k + m))}
    (hσ : σ ∈ shuffles k m) (hτ : τ ∈ shuffles k m)
    (hinl : Finset.univ.image (fun i : Fin k ↦ σ⁻¹ (finSumFinEquiv (.inl i))) =
      Finset.univ.image (fun i : Fin k ↦ τ⁻¹ (finSumFinEquiv (.inl i)))) : σ = τ := by
  set S := Finset.univ.image (fun i : Fin k ↦ τ⁻¹ (finSumFinEquiv (.inl i)))
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ fun a b h ↦
      Sum.inl_injective (finSumFinEquiv.injective (τ⁻¹.injective h)), Finset.card_fin]
  have heq_inl : (fun i : Fin k ↦ σ⁻¹ (finSumFinEquiv (.inl i))) =
      (fun i : Fin k ↦ τ⁻¹ (finSumFinEquiv (.inl i))) := by
    let fσ := OrderEmbedding.ofStrictMono _ (mem_shuffles_iff.mp hσ).1
    let fτ := OrderEmbedding.ofStrictMono _ (mem_shuffles_iff.mp hτ).1
    have h1 := Finset.orderEmbOfFin_unique' hcard (f := fσ) (fun i ↦ by
      rw [← hinl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h2 := Finset.orderEmbOfFin_unique' hcard (f := fτ) (fun i ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact congrArg (fun u : Fin k ↪o Fin (k + m) ↦ (u : Fin k → Fin (k + m))) (h1.trans h2.symm)
  have hcompl (π : Equiv.Perm (Fin (k + m))) :
      Finset.univ.image (fun j : Fin m ↦ π⁻¹ (finSumFinEquiv (.inr j))) =
        (Finset.univ.image (fun i : Fin k ↦ π⁻¹ (finSumFinEquiv (.inl i))))ᶜ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨j, rfl⟩ ⟨i, hi⟩
      exact Sum.inl_ne_inr (finSumFinEquiv.injective (π⁻¹.injective hi))
    · obtain ⟨i | j, hy⟩ := finSumFinEquiv.surjective (π x)
      · exact False.elim (hx ⟨i, by rw [hy, Equiv.Perm.inv_def, π.symm_apply_apply]⟩)
      · exact ⟨j, by rw [hy, Equiv.Perm.inv_def, π.symm_apply_apply]⟩
  have hcard_c : (Sᶜ).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hcard, Nat.add_sub_cancel_left]
  have heq_inr : (fun j : Fin m ↦ σ⁻¹ (finSumFinEquiv (.inr j))) =
      (fun j : Fin m ↦ τ⁻¹ (finSumFinEquiv (.inr j))) := by
    let gσ := OrderEmbedding.ofStrictMono _ (mem_shuffles_iff.mp hσ).2
    let gτ := OrderEmbedding.ofStrictMono _ (mem_shuffles_iff.mp hτ).2
    have h1 := Finset.orderEmbOfFin_unique' hcard_c (f := gσ) (fun j ↦ by
      rw [← hinl, ← hcompl σ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have h2 := Finset.orderEmbOfFin_unique' hcard_c (f := gτ) (fun j ↦ by
      rw [← hcompl τ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact congrArg (fun u : Fin m ↪o Fin (k + m) ↦ (u : Fin m → Fin (k + m))) (h1.trans h2.symm)
  refine inv_injective (Equiv.ext fun x ↦ ?_)
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x
  · exact congr_fun heq_inl i
  · exact congr_fun heq_inr j

/-- Unique coset factorization `(youngSubgroup k m) × (shuffles k m) → Equiv.Perm (Fin (k + m))`. -/
theorem existsUnique_youngSubgroup_mul_shuffle (k m : ℕ) (g : Equiv.Perm (Fin (k + m))) :
    ∃! q : youngSubgroup k m × shuffles k m, q.1.1 * q.2.1 = g := by
  let S₁ := Finset.univ.image (fun i : Fin k ↦ g⁻¹ (finSumFinEquiv (.inl i)))
  let S₂ := Finset.univ.image (fun j : Fin m ↦ g⁻¹ (finSumFinEquiv (.inr j)))
  have hcard₁ : S₁.card = k := by
    rw [Finset.card_image_of_injective _ fun a b h ↦
      Sum.inl_injective (finSumFinEquiv.injective (g⁻¹.injective h)), Finset.card_fin]
  have hcard₂ : S₂.card = m := by
    rw [Finset.card_image_of_injective _ fun a b h ↦
      Sum.inr_injective (finSumFinEquiv.injective (g⁻¹.injective h)), Finset.card_fin]
  let e₁ := S₁.orderEmbOfFin hcard₁; let e₂ := S₂.orderEmbOfFin hcard₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hx₁; obtain ⟨_, -, hj⟩ := Finset.mem_image.mp hx₂
    exact Sum.inl_ne_inr (finSumFinEquiv.injective (g⁻¹.injective hj.symm))
  let σinvFun : Fin (k + m) → Fin (k + m) := fun x ↦ Sum.elim e₁ e₂ (finSumFinEquiv.symm x)
  have hσinv_inj : Function.Injective σinvFun := fun a b h ↦ by
    apply finSumFinEquiv.symm.injective
    rcases hx : finSumFinEquiv.symm a with i₁ | j₁ <;>
      rcases hy : finSumFinEquiv.symm b with i₂ | j₂
    · dsimp only [σinvFun] at h; rw [hx, hy, Sum.elim_inl, Sum.elim_inl] at h
      exact congrArg Sum.inl (e₁.injective h)
    · dsimp only [σinvFun] at h; rw [hx, hy, Sum.elim_inl, Sum.elim_inr] at h
      exact False.elim (Finset.disjoint_left.mp hdisj (S₁.orderEmbOfFin_mem hcard₁ i₁)
        (h ▸ S₂.orderEmbOfFin_mem hcard₂ j₂))
    · dsimp only [σinvFun] at h; rw [hx, hy, Sum.elim_inr, Sum.elim_inl] at h
      exact False.elim (Finset.disjoint_left.mp hdisj (h ▸ S₁.orderEmbOfFin_mem hcard₁ i₂)
        (S₂.orderEmbOfFin_mem hcard₂ j₁))
    · dsimp only [σinvFun] at h; rw [hx, hy, Sum.elim_inr, Sum.elim_inr] at h
      exact congrArg Sum.inr (e₂.injective h)
  let σinv : Equiv.Perm (Fin (k + m)) :=
    Equiv.ofBijective σinvFun (Finite.injective_iff_bijective.mp hσinv_inj)
  let σ : Equiv.Perm (Fin (k + m)) := σinv⁻¹
  have hσ_mem : σ ∈ shuffles k m := by
    rw [mem_shuffles_iff, inv_inv]
    exact ⟨fun a b hab ↦ by change σinvFun _ < σinvFun _; simp [σinvFun, e₁.strictMono hab],
      fun a b hab ↦ by change σinvFun _ < σinvFun _; simp [σinvFun, e₂.strictMono hab]⟩
  have hw_mem : g * σ⁻¹ ∈ youngSubgroup k m := by
    rw [mem_youngSubgroup_iff, inv_inv]; intro x
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x
    · obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp (S₁.orderEmbOfFin_mem hcard₁ i)
      have happly : (g * σinv) (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inl i') := by
        change g (Sum.elim e₁ e₂ (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))) = _
        rw [finSumFinEquiv.symm_apply_apply, Sum.elim_inl, ← hi', Equiv.Perm.inv_def,
          g.apply_symm_apply]
      rw [happly]; simp
    · obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp (S₂.orderEmbOfFin_mem hcard₂ j)
      have happly : (g * σinv) (finSumFinEquiv (.inr j)) = finSumFinEquiv (.inr j') := by
        change g (Sum.elim e₁ e₂ (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) = _
        rw [finSumFinEquiv.symm_apply_apply, Sum.elim_inr, ← hj', Equiv.Perm.inv_def,
          g.apply_symm_apply]
      rw [happly]; simp
  refine ⟨(⟨g * σ⁻¹, hw_mem⟩, ⟨σ, hσ_mem⟩), inv_mul_cancel_right g σ, ?_⟩
  rintro ⟨⟨w', hw'⟩, ⟨τ, hτ⟩⟩ hmul
  dsimp only at hmul
  have hτ_eq : τ = σ := eq_of_shuffle_inl_eq hτ hσ_mem <| by
    have hσ_img : Finset.univ.image (fun i : Fin k ↦ σ⁻¹ (finSumFinEquiv (.inl i))) = S₁ := by
      rw [inv_inv]
      have hfn : (fun i : Fin k ↦ σinv (finSumFinEquiv (.inl i))) = e₁ := funext fun i ↦ by
        change Sum.elim e₁ e₂ (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = e₁ i
        rw [finSumFinEquiv.symm_apply_apply, Sum.elim_inl]
      rw [hfn]; exact Finset.image_orderEmbOfFin_univ S₁ hcard₁
    rw [hσ_img]; ext z; simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      have hlt := (mem_youngSubgroup_iff.mp hw' (finSumFinEquiv (.inl i))).mpr (by simp)
      obtain ⟨i' | j', hu⟩ := finSumFinEquiv.surjective (w' (finSumFinEquiv (.inl i)))
      · refine ⟨i', ?_⟩
        have hw'inv : w'⁻¹ (finSumFinEquiv (.inl i')) = finSumFinEquiv (.inl i) := by
          rw [hu, Equiv.Perm.inv_def, w'.symm_apply_apply]
        rw [← hmul, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, hw'inv]
      · rw [← hu] at hlt; simp at hlt
    · rintro ⟨i, rfl⟩
      have hlt := (mem_youngSubgroup_iff.mp (Subgroup.inv_mem _ hw')
        (finSumFinEquiv (.inl i))).mpr (by simp)
      obtain ⟨i' | j', hu⟩ := finSumFinEquiv.surjective (w'⁻¹ (finSumFinEquiv (.inl i)))
      · exact ⟨i', by rw [← hmul, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, hu]⟩
      · rw [← hu] at hlt; simp at hlt
  have hw'_eq : w' = g * σ⁻¹ := by rw [← hτ_eq, ← hmul, mul_inv_cancel_right]
  exact Prod.ext (Subtype.ext hw'_eq) (Subtype.ext hτ_eq)

private theorem boxShufflePerm_dual_inv_mem_shuffles {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) :
    (YoungDiagram.boxShufflePerm lam.dual.colLen_zero_le (lam.dual.rowLen_le 0))⁻¹ ∈
      shuffles k m := by
  set π := YoungDiagram.boxShufflePerm lam.dual.colLen_zero_le (lam.dual.rowLen_le 0)
  rw [mem_shuffles_iff, inv_inv]; refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [Fin.lt_def]; by_contra! hle
    have hab' : (finSumFinEquiv (.inl a) : Fin (k + m)) < finSumFinEquiv (.inl b) := by
      rw [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, Fin.val_castAdd,
        Fin.val_castAdd]; exact hab
    have hlt := lt_of_le_of_ne hle fun heq ↦ hab'.ne' (π.injective (Fin.ext heq))
    rw [YoungDiagram.boxShufflePerm_apply_val, YoungDiagram.boxShufflePerm_apply_val] at hlt
    have hinv := (YoungDiagram.boxShuffle_lt_boxShuffle_iff lam.dual.1 k lam.dual.colLen_zero_le
      hab').mp hlt
    have hb : ((finSumFinEquiv (.inl b) : Fin (k + m)) : ℕ) = b.val := by simp
    have hb_lt := b.isLt; omega
  · rw [Fin.lt_def]; by_contra! hle
    have hab' : (finSumFinEquiv (.inr a) : Fin (k + m)) < finSumFinEquiv (.inr b) := by
      rw [Fin.lt_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd,
        Fin.val_natAdd]; omega
    have hlt := lt_of_le_of_ne hle fun heq ↦ hab'.ne' (π.injective (Fin.ext heq))
    rw [YoungDiagram.boxShufflePerm_apply_val, YoungDiagram.boxShufflePerm_apply_val] at hlt
    have hinv := (YoungDiagram.boxShuffle_lt_boxShuffle_iff lam.dual.1 k lam.dual.colLen_zero_le
      hab').mp hlt
    have ha : ((finSumFinEquiv (.inr a) : Fin (k + m)) : ℕ) = k + a.val := by simp
    omega

private theorem image_boxShufflePerm_dual_inl {k m : ℕ} (lam : YoungDiagram.BoxDiagram k m) :
    Finset.univ.image (fun i : Fin k ↦
        YoungDiagram.boxShufflePerm lam.dual.colLen_zero_le (lam.dual.rowLen_le 0)
          (finSumFinEquiv (.inl i))) = lam.pivotFinset := by
  have hstep : (fun i : Fin k ↦
      YoungDiagram.boxShufflePerm lam.dual.colLen_zero_le (lam.dual.rowLen_le 0)
        (finSumFinEquiv (.inl i))) = lam.pivotEmb := funext fun i ↦ Fin.ext <| by
    have hinl : ((finSumFinEquiv (m := k) (n := m) (.inl i) : Fin (k + m)) : ℕ) = i.val := by simp
    rw [YoungDiagram.BoxDiagram.coe_pivotEmb_apply, YoungDiagram.boxShufflePerm_apply_val,
      YoungDiagram.boxShuffle_def, hinl, ite_eq_left i.isLt]
    have hsub : k - (i.val + 1) = k - 1 - i.val := by omega
    rw [hsub, YoungDiagram.BoxDiagram.rowLen_dual_of_lt lam (by omega)]
    have hsub2 : k - 1 - (k - 1 - i.val) = i.val := by omega
    rw [hsub2]
    have hle := lam.rowLen_le i.val; omega
  rw [hstep, YoungDiagram.BoxDiagram.pivotFinset_eq_image]

private def shufflePowersetCard {k m : ℕ} (σ : shuffles k m) :
    Set.powersetCard (Fin (k + m)) k :=
  ⟨Finset.univ.image (fun i : Fin k ↦ σ.1⁻¹ (finSumFinEquiv (.inl i))),
    Set.powersetCard.mem_iff.mpr <| by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦
        Sum.inl_injective (finSumFinEquiv.injective (σ.1⁻¹.injective h)), Finset.card_fin]⟩

/-- Canonical bijection `BoxDiagram k m ≃ shuffles k m` sending `λ ∈ ℬ(k, m)` to the inverse of
its complementary box shuffle `(boxShufflePerm λ.dual.colLen_zero_le (λ.dual.rowLen_le 0))⁻¹`. -/
noncomputable def boxDiagramEquivShuffle (k m : ℕ) :
    YoungDiagram.BoxDiagram k m ≃ shuffles k m where
  toFun lam := ⟨(YoungDiagram.boxShufflePerm lam.dual.colLen_zero_le (lam.dual.rowLen_le 0))⁻¹,
    boxShufflePerm_dual_inv_mem_shuffles lam⟩
  invFun σ := (YoungDiagram.BoxDiagram.equivPowersetCard k m).symm (shufflePowersetCard σ)
  left_inv lam := (YoungDiagram.BoxDiagram.equivPowersetCard k m).injective <| by
    rw [Equiv.apply_symm_apply]; apply Subtype.ext
    rw [YoungDiagram.BoxDiagram.coe_equivPowersetCard_apply]
    simpa only [shufflePowersetCard, inv_inv] using image_boxShufflePerm_dual_inl lam
  right_inv σ := Subtype.ext <| eq_of_shuffle_inl_eq (boxShufflePerm_dual_inv_mem_shuffles _) σ.2 <|
    by
      have hpiv := YoungDiagram.BoxDiagram.pivotFinset_equivPowersetCard_symm
        (shufflePowersetCard σ)
      have himg := image_boxShufflePerm_dual_inl
        ((YoungDiagram.BoxDiagram.equivPowersetCard k m).symm (shufflePowersetCard σ))
      simpa only [shufflePowersetCard, inv_inv] using himg.trans hpiv

private theorem colLen_dual_of_lt {k m : ℕ} (lam : YoungDiagram.BoxDiagram k m) {j : ℕ}
    (hj : j < m) :
    lam.dual.1.colLen j = k - lam.1.colLen (m - 1 - j) := by
  have hmem_iff (r : ℕ) : (r, j) ∈ lam.dual.1 ↔ r < k - lam.1.colLen (m - 1 - j) := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    by_cases hr : r < k
    · rw [YoungDiagram.BoxDiagram.rowLen_dual_of_lt lam hr]
      have hcol_le := lam.colLen_le (m - 1 - j)
      have hcell : (k - 1 - r, m - 1 - j) ∈ lam.1 ↔ m - 1 - j < lam.1.rowLen (k - 1 - r) :=
        YoungDiagram.mem_iff_lt_rowLen
      have hcell' : (k - 1 - r, m - 1 - j) ∈ lam.1 ↔ k - 1 - r < lam.1.colLen (m - 1 - j) :=
        YoungDiagram.mem_iff_lt_colLen
      have hiff := hcell.symm.trans hcell'
      omega
    · rw [YoungDiagram.BoxDiagram.rowLen_dual_of_le lam (not_lt.mp hr)]
      omega
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    exact ((hmem_iff (k - lam.1.colLen (m - 1 - j))).mp
      (YoungDiagram.mem_iff_lt_colLen.mpr hlt)).false
  · rcases Nat.eq_zero_or_pos (k - lam.1.colLen (m - 1 - j)) with h0 | hpos
    · omega
    · have hmem := (hmem_iff (k - lam.1.colLen (m - 1 - j) - 1)).mpr (by omega)
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega

/-- Explicit `ℕ` value `m + i - λ_i` of `(boxDiagramEquivShuffle k m lam).1⁻¹` on `.inl i`. -/
@[grind =] theorem coe_boxDiagramEquivShuffle_inv_inl {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) (i : Fin k) :
    (((boxDiagramEquivShuffle k m lam).1⁻¹ (finSumFinEquiv (.inl i))) : ℕ) =
      m + i.val - lam.1.rowLen i.val := by
  change (YoungDiagram.boxShufflePerm lam.dual.colLen_zero_le (lam.dual.rowLen_le 0)
    (finSumFinEquiv (.inl i)) : ℕ) = _
  have hinl : ((finSumFinEquiv (m := k) (n := m) (.inl i) : Fin (k + m)) : ℕ) = i.val := by simp
  rw [YoungDiagram.boxShufflePerm_apply_val, YoungDiagram.boxShuffle_def, hinl, ite_eq_left i.isLt]
  have hsub : k - (i.val + 1) = k - 1 - i.val := by omega
  rw [hsub, YoungDiagram.BoxDiagram.rowLen_dual_of_lt lam (by omega)]
  have hsub2 : k - 1 - (k - 1 - i.val) = i.val := by omega
  rw [hsub2]
  have hle := lam.rowLen_le i.val; omega

/-- Explicit `ℕ` value `j + λ'_{m - 1 - j}` of `(boxDiagramEquivShuffle k m lam).1⁻¹` on
`.inr j`. -/
@[grind =] theorem coe_boxDiagramEquivShuffle_inv_inr {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) (j : Fin m) :
    (((boxDiagramEquivShuffle k m lam).1⁻¹ (finSumFinEquiv (.inr j))) : ℕ) =
      j.val + lam.1.colLen (m - 1 - j.val) := by
  change (YoungDiagram.boxShufflePerm lam.dual.colLen_zero_le (lam.dual.rowLen_le 0)
    (finSumFinEquiv (.inr j)) : ℕ) = _
  have hinr : ((finSumFinEquiv (m := k) (n := m) (.inr j) : Fin (k + m)) : ℕ) = k + j.val := by
    simp
  have hnot : ¬ (k + j.val < k) := by omega
  rw [YoungDiagram.boxShufflePerm_apply_val, YoungDiagram.boxShuffle_def, hinr, ite_eq_right hnot,
    Nat.add_sub_cancel_left, colLen_dual_of_lt lam j.isLt]
  have hle := lam.colLen_le (m - 1 - j.val); omega

/-- Permuting `weylVector K (k + m)` by `boxDiagramEquivShuffle k m lam` on the first `k`
coordinates yields `λ_i + k - 1 - i - (k + m - 1) / 2` (matching `spinRowWeight + glHalfSum`). -/
@[grind =] theorem permWeightAction_boxDiagramEquivShuffle_weylVector_inl
    (K : Type*) [Field K] [CharZero K] (k m : ℕ) (lam : YoungDiagram.BoxDiagram k m)
    (i : Fin k) :
    permWeightAction K (k + m) (boxDiagramEquivShuffle k m lam).1 (weylVector K (k + m))
        (finSumFinEquiv (.inl i)) =
      (lam.1.rowLen i.val : K) + (k : K) - 1 - (i.val : K) - (((k + m : ℕ) : K) - 1) / 2 := by
  rw [permWeightAction_apply, weylVector_apply, coe_boxDiagramEquivShuffle_inv_inl]
  have hle := lam.rowLen_le i.val
  have hcast : ((m + i.val - lam.1.rowLen i.val : ℕ) : ℤ) =
      (m : ℤ) + (i.val : ℤ) - (lam.1.rowLen i.val : ℤ) := by omega
  rw [hcast]
  push_cast
  ring

/-- Permuting `weylVector K (k + m)` by `boxDiagramEquivShuffle k m lam` on the last `m`
coordinates yields `(k + m - 1) / 2 - j - λ'_{m - 1 - j}` (matching `spinColWeight + glHalfSum`). -/
@[grind =] theorem permWeightAction_boxDiagramEquivShuffle_weylVector_inr
    (K : Type*) [Field K] [CharZero K] (k m : ℕ) (lam : YoungDiagram.BoxDiagram k m)
    (j : Fin m) :
    permWeightAction K (k + m) (boxDiagramEquivShuffle k m lam).1 (weylVector K (k + m))
        (finSumFinEquiv (.inr j)) =
      (((k + m : ℕ) : K) - 1) / 2 - (j.val : K) - (lam.1.colLen (m - 1 - j.val) : K) := by
  rw [permWeightAction_apply, weylVector_apply, coe_boxDiagramEquivShuffle_inv_inr]
  push_cast
  ring

/-- The number of `(k, m)`-shuffles is `(k + m).choose k`. -/
@[simp] theorem card_shuffles (k m : ℕ) : (shuffles k m).card = (k + m).choose k := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (boxDiagramEquivShuffle k m),
    YoungDiagram.BoxDiagram.card_boxDiagram]

/-- Standard dual basis `i ↦ LinearMap.proj i` of `Module.Dual K (Fin n → K)`. -/
noncomputable def stdDualBasis (K : Type*) [Field K] (n : ℕ) :
    Module.Basis (Fin n) K (Module.Dual K (Fin n → K)) :=
  (Pi.basisFun K (Fin n)).dualBasis

/-- Unfolds `stdDualBasis`. -/
theorem stdDualBasis_def (K : Type*) [Field K] (n : ℕ) :
    stdDualBasis K n = (Pi.basisFun K (Fin n)).dualBasis := (rfl)

/-- Evaluates `stdDualBasis K n` at `i` as `LinearMap.proj i`. -/
@[simp, grind =] theorem coe_stdDualBasis_apply (K : Type*) [Field K] (n : ℕ) (i : Fin n) :
    (stdDualBasis K n i : Module.Dual K (Fin n → K)) = LinearMap.proj i :=
  (Pi.basisFun K (Fin n)).ext fun w ↦ by
    rw [stdDualBasis, Module.Basis.dualBasis_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      LinearMap.proj_apply]

/-- Evaluating a symmetric algebra element along `equivMvPolynomial (stdDualBasis K n)` agrees with
`SymmetricAlgebra.lift (Module.Dual.eval K (Fin n → K) ρ)` and `MvPolynomial.aeval ρ`. -/
theorem aeval_equivMvPolynomial_stdDualBasis {K : Type*} [Field K] (n : ℕ) (ρ : Fin n → K)
    (p : SymmetricAlgebra K (Module.Dual K (Fin n → K))) :
    MvPolynomial.aeval ρ (SymmetricAlgebra.equivMvPolynomial (stdDualBasis K n) p) =
      SymmetricAlgebra.lift (Module.Dual.eval K (Fin n → K) ρ) p := by
  have hom_eq :
      (MvPolynomial.aeval ρ).comp
          (SymmetricAlgebra.equivMvPolynomial (stdDualBasis K n)).toAlgHom =
        SymmetricAlgebra.lift (Module.Dual.eval K (Fin n → K) ρ) := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun (φ : Module.Dual K (Fin n → K)) ↦ ?_)
    change MvPolynomial.aeval ρ
        (SymmetricAlgebra.equivMvPolynomial (stdDualBasis K n) (SymmetricAlgebra.ι K _ φ)) =
      SymmetricAlgebra.lift (Module.Dual.eval K (Fin n → K) ρ) (SymmetricAlgebra.ι K _ φ)
    rw [SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply]
    have hsum : φ = ∑ i : Fin n, φ (Pi.single i 1) • (stdDualBasis K n i : Module.Dual K _) := by
      refine (Pi.basisFun K (Fin n)).ext fun w ↦ ?_
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, coe_stdDualBasis_apply, LinearMap.proj_apply,
        Pi.basisFun_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single w]
      · simp
      · intro b _ hb
        split_ifs with hwb
        · exact False.elim (hb hwb)
        · simp
      · intro hw; exact False.elim (hw (Finset.mem_univ w))
    conv_lhs => rw [hsum, map_sum, map_sum, map_sum]
    conv_rhs => rw [hsum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul, LinearMap.smul_apply,
      smul_eq_mul, SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.aeval_X,
      coe_stdDualBasis_apply, LinearMap.proj_apply]
  exact AlgHom.congr_fun hom_eq p

/-- Contragredient action of `(permWeightAction K n).dual` permutes `stdDualBasis K n`. -/
theorem permWeightAction_dual_stdDualBasis {K : Type*} [Field K] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (permWeightAction K n).dual σ (stdDualBasis K n i) = stdDualBasis K n (σ i) := by
  ext w; simp [Representation.dual_apply, Module.Dual.transpose_apply, permWeightAction_apply]

/-- Under `equivMvPolynomial (stdDualBasis K n)`, the contragredient symmetric-algebra action of
`permWeightAction K n` becomes `MvPolynomial.rename σ`. -/
theorem equivMvPolynomial_symmetricAlgebra_permWeightAction_dual {K : Type*} [Field K] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (p : SymmetricAlgebra K (Module.Dual K (Fin n → K))) :
    SymmetricAlgebra.equivMvPolynomial (stdDualBasis K n)
        ((permWeightAction K n).dual.symmetricAlgebra σ p) =
      MvPolynomial.rename σ (SymmetricAlgebra.equivMvPolynomial (stdDualBasis K n) p) := by
  rw [Representation.symmetricAlgebra_apply]
  exact SymmetricAlgebra.equivMvPolynomial_map (stdDualBasis K n) (stdDualBasis K n)
    ((permWeightAction K n).dual σ) σ (permWeightAction_dual_stdDualBasis (K := K) n σ) p

end TypeAWeylAndShuffles

end Papers.arxiv_2411_11663
