module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Dmitrii Zakharov, "On skew corner-free sets", arXiv:2401.17507v1,
https://arxiv.org/abs/2401.17507v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_17507/README.md. -/

public import Papers.arxiv_2401_17507.CrootLevPach
public import Papers.arxiv_2401_17507.SkewCorner

import Papers.arxiv_2401_17507.HermitianUnital

/-!
# Exponential Upper Bound for Skew Corner-Free Sets over Finite Fields

This module formalizes the polynomial-method proof of the finite-field upper bound for skew
corner-free subsets of `(Fin n → ZMod q) × (Fin n → ZMod q)` for any prime `q`, following
Cosmin Pohoata and Dmitrii Zakharov, *On skew corner-free sets* (`arXiv:2401.17507v1`).

Given `S ⊆ 𝔽_q^n × 𝔽_q^n` without nontrivial skew corners `(x, y), (x, y + d), (x + d, y')`
(`d ≠ 0`), we decompose `S` into its first-coordinate projection `X = fstProj S` and column fibers
`C_x = columnFiber S x`, construct the subspace `vanishingPolySubspace q n d X` of degree-`≤ d`
`q`-power-free polynomial functions vanishing outside `X`, choose a polynomial `P` in this subspace
with maximum-rank support `Σ`, bound each column fiber `C_x` for `x ∈ Σ` via the Croot–Lev–Pach
rank bound on `(y, z) ↦ P (x + y - z)`, bound `|X \ Σ| ≤ q ^ n - m_d(q, n)`, specialize to
`d = 2 * ((q - 1) * n) / 3`, and conclude `|S| ≤ 3 * q ^ ((2 - c_q) * n)` where
`c_q = skewCornerExp q`.

We also establish intended-domain non-vacuity and sharpness witnesses: the diagonal construction of
size `q ^ n` in every dimension `n`, the transported Hermitian unital incidence construction in
`(Fin 4 → ZMod q) × (Fin 4 → ZMod q)` of super-diagonal size `(q ^ 3 - q) * q ^ 2 > q ^ 4` for
every prime `q`, and the asymptotic strictness `3 * q ^ ((2 - c_q) * n) < q ^ (2 * n)` showing that
the bound beats the ambient product cardinality for all sufficiently large `n`.

## Main declarations

* `fstProj`, `fstProj_def`, `mem_fstProj`, `columnFiber`, `columnFiber_def`, `mem_columnFiber`,
  `columnFiber_nonempty_iff`, `card_eq_sum_card_columnFiber`: first projection `X = π(S)`, column
  fibers `C_x`, and fiberwise cardinality decomposition `|S| = ∑ x ∈ X, |C_x|`.
* `add_sub_notMem_fstProj_of_isSkewCornerFree`: for skew corner-free `S ⊆ G × G` and distinct
  `y, z ∈ C_x`, `x + z - y ∉ π(S)`.
* `vanishingPolySubspace`, `vanishingPolySubspace_def`, `mem_vanishingPolySubspace`,
  `vanishingPolySubspace_le_polyFunSubspace`,
  `monomialCount_add_card_le_finrank_vanishingPolySubspace`,
  `exists_vanishingPoly_support_bound`: vanishing polynomial subspace `V ⊆ 𝒱_d(q, n)`, its
  dimension lower bound `m_d(q, n) + |X| ≤ dim V + q ^ n`, and existence of `P ∈ V` whose support
  `Σ ⊆ X` satisfies `|X \ Σ| ≤ q ^ n - m_d(q, n)`.
* `Matrix.card_le_rank_of_diag_ne_zero`, `card_columnFiber_le_rank_translateSubMatrix`,
  `card_columnFiber_le_two_mul_monomialCount`: diagonal submatrix rank lower bound and the column
  bound `|C_x| ≤ 2 * m_{d / 2}(q, n)` whenever `P x ≠ 0`.
* `card_le_pow_mul_of_isSkewCornerFree`, `card_le_pow_mul_monomialCount_of_isSkewCornerFree`,
  `card_le_three_mul_pow_mul_monomialCount_of_isSkewCornerFree`: combinatorial degree-`d` bound and
  its `d = 2 * ((q - 1) * n) / 3` specialization `|S| ≤ 3 * q ^ n * m_{((q - 1) * n) / 3}(q, n)`.
* `card_le_three_mul_rpow_of_isSkewCornerFree`, `card_le_three_mul_rpow_of_no_skew_corners`,
  `exists_pos_exp_skewCornerFree_bound`, `natCard_le_three_mul_rpow_of_isSkewCornerFree`: main
  exponential upper bound `|S| ≤ 3 * q ^ ((2 - c_q) * n)` in `IsSkewCornerFree`, explicit
  triple-free, existential-constant, and `Set` / `Nat.card` formulations.
* `diagFinset`, `isSkewCornerFree_diagFinset`, `exists_isSkewCornerFree_card_eq_pow`,
  `exists_isSkewCornerFree_fin_two_zmod_three`,
  `exists_superdiag_isSkewCornerFree_fin_four`,
  `exists_superdiag_isSkewCornerFree_fin_four_zmod_three`,
  `exists_dim_three_mul_rpow_lt_card_univ`: intended-domain non-vacuity and asymptotic sharpness
  witnesses.

## Source correspondence

Corresponds to `arXiv:2401.17507v1`, Section 1 (`\label{skewCLP}`, lines 147–153) and Section 3
(lines 185–220):

* Section 3 projection `X = \pi(S)`, column fibers `C_x`, and `|S| = \sum_{x \in X} |C_x|`
  (line 187): `fstProj`, `columnFiber`, `card_eq_sum_card_columnFiber`.
* Section 3 column difference exclusion `x + z - y \notin X` (line 204):
  `add_sub_notMem_fstProj_of_isSkewCornerFree`.
* Section 3 vanishing subspace `V \subset \mathcal{V}_d(q, n)`, `\eqref{support}`, and
  `|X| - |\Sigma| \le q^n - m_d(q, n)` (lines 197–203, 209–212): `vanishingPolySubspace`,
  `monomialCount_add_card_le_finrank_vanishingPolySubspace`, `exists_vanishingPoly_support_bound`.
* Section 3 diagonal restriction and `\eqref{C_x}` (lines 205–208):
  `Matrix.card_le_rank_of_diag_ne_zero`, `card_columnFiber_le_rank_translateSubMatrix`,
  `card_columnFiber_le_two_mul_monomialCount`.
* Section 3 degree-`d` bound and `d = 2(q - 1)n / 3` specialization (lines 214–219):
  `card_le_pow_mul_of_isSkewCornerFree`, `card_le_pow_mul_monomialCount_of_isSkewCornerFree`,
  `card_le_three_mul_pow_mul_monomialCount_of_isSkewCornerFree`.
* `\label{skewCLP}` main finite-field bound (lines 147–153, 218–220):
  `card_le_three_mul_rpow_of_isSkewCornerFree`, `card_le_three_mul_rpow_of_no_skew_corners`,
  `exists_pos_exp_skewCornerFree_bound`, `natCard_le_three_mul_rpow_of_isSkewCornerFree`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17507

/-! ### 1. First Projection, Column Fibers, and Column Difference Exclusion -/

section ProjectionsAndColumns

/-- First-coordinate projection `{x : α | ∃ y : β, (x, y) ∈ S}` of a finite subset
`S : Finset (α × β)`. -/
noncomputable def fstProj {α β : Type*} (S : Finset (α × β)) : Finset α :=
  (S.finite_toSet.image Prod.fst).toFinset

/-- Unfolding identity for `fstProj`. -/
theorem fstProj_def {α β : Type*} (S : Finset (α × β)) :
    fstProj S = (S.finite_toSet.image Prod.fst).toFinset :=
  rfl

@[simp, grind =]
theorem mem_fstProj {α β : Type*} {S : Finset (α × β)} {x : α} :
    x ∈ fstProj S ↔ ∃ y : β, (x, y) ∈ S := by
  simp [fstProj_def]

@[simp]
theorem fstProj_empty (α β : Type*) : fstProj (∅ : Finset (α × β)) = ∅ := by
  ext x
  simp

/-- Column fiber `{y : β | (x, y) ∈ S}` of a finite subset `S : Finset (α × β)` above a first
coordinate `x : α`. -/
noncomputable def columnFiber {α β : Type*} (S : Finset (α × β)) (x : α) : Finset β :=
  S.preimage (Prod.mk x) (Prod.mk_right_injective x).injOn

/-- Unfolding identity for `columnFiber`. -/
theorem columnFiber_def {α β : Type*} (S : Finset (α × β)) (x : α) :
    columnFiber S x = S.preimage (Prod.mk x) (Prod.mk_right_injective x).injOn :=
  rfl

@[simp, grind =]
theorem mem_columnFiber {α β : Type*} {S : Finset (α × β)} {x : α} {y : β} :
    y ∈ columnFiber S x ↔ (x, y) ∈ S := by
  simp [columnFiber_def]

/-- The column fiber `columnFiber S x` is nonempty if and only if `x` belongs to `fstProj S`. -/
theorem columnFiber_nonempty_iff {α β : Type*} {S : Finset (α × β)} {x : α} :
    (columnFiber S x).Nonempty ↔ x ∈ fstProj S := by
  simp [Finset.Nonempty]

/-- Fiberwise cardinality decomposition `S.card = ∑ x ∈ fstProj S, (columnFiber S x).card`. -/
theorem card_eq_sum_card_columnFiber {α β : Type*} (S : Finset (α × β)) :
    S.card = ∑ x ∈ fstProj S, (columnFiber S x).card := by
  classical
  have hfst : fstProj S = S.image Prod.fst := by
    ext x
    simp
  rw [hfst, Finset.card_eq_sum_card_image Prod.fst S]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨x', y⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hS, rfl⟩
    exact mem_columnFiber.mpr hS
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    have hx₁ : x₁ = x := (Finset.mem_filter.mp hp₁).2
    have hx₂ : x₂ = x := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (hx₁.trans hx₂.symm) heq
  · intro y hy
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨mem_columnFiber.mp hy, rfl⟩, rfl⟩

/-- For any skew corner-free finite subset `S ⊆ G × G` of an additive commutative group, if `y` and
`z` are distinct elements of `columnFiber S x`, then `x + z - y ∉ fstProj S`. -/
theorem add_sub_notMem_fstProj_of_isSkewCornerFree {G : Type*} [AddCommGroup G]
    {S : Finset (G × G)} (hS : IsSkewCornerFree (S : Set (G × G))) {x y z : G}
    (hy : y ∈ columnFiber S x) (hz : z ∈ columnFiber S x) (hne : y ≠ z) :
    x + z - y ∉ fstProj S := by
  intro hx'
  obtain ⟨y', hy'⟩ := mem_fstProj.mp hx'
  have hyS : (x, y) ∈ S := mem_columnFiber.mp hy
  have hzS : (x, y + (z - y)) ∈ S := by
    simpa only [add_sub_cancel] using mem_columnFiber.mp hz
  have hx'S : (x + (z - y), y') ∈ S := by
    simpa only [add_sub_assoc] using hy'
  have hd : z - y = 0 := isSkewCornerFree_coe_iff_add.mp hS x y y' (z - y) hyS hzS hx'S
  exact hne (sub_eq_zero.mp hd).symm

end ProjectionsAndColumns

/-! ### 2. Vanishing Polynomial Subspace and Maximum-Support Bound -/

section VanishingSubspace

private lemma card_univ_fun_zmod (q n : ℕ) [NeZero q] :
    (Finset.univ : Finset (Fin n → ZMod q)).card = q ^ n := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- The `ZMod q`-subspace of `polyFunSubspace q n d` consisting of polynomial functions on
`Fin n → ZMod q` of degree at most `d` that vanish outside `X`. -/
def vanishingPolySubspace (q n d : ℕ) (X : Finset (Fin n → ZMod q)) :
    Submodule (ZMod q) ((Fin n → ZMod q) → ZMod q) where
  carrier := {P ∈ polyFunSubspace q n d | ∀ x : Fin n → ZMod q, x ∉ X → P x = 0}
  add_mem' {P Q} hP hQ :=
    ⟨(polyFunSubspace q n d).add_mem hP.1 hQ.1, fun x hx ↦ by
      simp [hP.2 x hx, hQ.2 x hx]⟩
  zero_mem' := ⟨(polyFunSubspace q n d).zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c {P} hP :=
    ⟨(polyFunSubspace q n d).smul_mem c hP.1, fun x hx ↦ by
      simp [hP.2 x hx]⟩

/-- Underlying set characterization of `vanishingPolySubspace`. -/
theorem vanishingPolySubspace_def (q n d : ℕ) (X : Finset (Fin n → ZMod q)) :
    (vanishingPolySubspace q n d X : Set ((Fin n → ZMod q) → ZMod q)) =
      {P ∈ polyFunSubspace q n d | ∀ x : Fin n → ZMod q, x ∉ X → P x = 0} :=
  rfl

@[simp, grind =]
theorem mem_vanishingPolySubspace {q n d : ℕ} {X : Finset (Fin n → ZMod q)}
    {P : (Fin n → ZMod q) → ZMod q} :
    P ∈ vanishingPolySubspace q n d X ↔
      P ∈ polyFunSubspace q n d ∧ ∀ x : Fin n → ZMod q, x ∉ X → P x = 0 :=
  Iff.rfl

/-- Inclusion of `vanishingPolySubspace q n d X` into `polyFunSubspace q n d`. -/
theorem vanishingPolySubspace_le_polyFunSubspace (q n d : ℕ) (X : Finset (Fin n → ZMod q)) :
    vanishingPolySubspace q n d X ≤ polyFunSubspace q n d :=
  fun _ h ↦ h.1

/-- Rank-nullity lower bound on the dimension of `vanishingPolySubspace q n d X`: over a prime field
`ZMod q`,
`monomialCount q n d + X.card ≤ Module.finrank (ZMod q) (vanishingPolySubspace q n d X) + q ^ n`. -/
theorem monomialCount_add_card_le_finrank_vanishingPolySubspace (q n d : ℕ) [Fact q.Prime]
    (X : Finset (Fin n → ZMod q)) :
    monomialCount q n d + X.card ≤
      Module.finrank (ZMod q) (vanishingPolySubspace q n d X) + q ^ n := by
  let Xc : Finset (Fin n → ZMod q) := Finset.univ \ X
  let res :
      polyFunSubspace q n d →ₗ[ZMod q] ({x : Fin n → ZMod q // x ∈ Xc} → ZMod q) :=
    { toFun := fun P x ↦ P.1 x.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : LinearMap.ker res ≃ₗ[ZMod q] vanishingPolySubspace q n d X :=
    { toFun := fun P ↦
        ⟨P.1.1, P.1.2, fun x hx ↦
          congrFun P.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩⟩
      invFun := fun Q ↦
        ⟨⟨Q.1, Q.2.1⟩, funext fun x ↦ Q.2.2 x.1 (Finset.mem_sdiff.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker :
      Module.finrank (ZMod q) (LinearMap.ker res) =
        Module.finrank (ZMod q) (vanishingPolySubspace q n d X) :=
    e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  have hW : Module.finrank (ZMod q) (polyFunSubspace q n d) = monomialCount q n d :=
    finrank_polyFunSubspace q n d
  have hrange : Module.finrank (ZMod q) (LinearMap.range res) ≤ Xc.card :=
    (Submodule.finrank_le _).trans_eq <|
      (Module.finrank_fintype_fun_eq_card (ZMod q)).trans (Fintype.card_coe Xc)
  have hXc : Xc.card + X.card = q ^ n := by
    have hsub : X ⊆ Finset.univ := Finset.subset_univ X
    simpa only [Xc, card_univ_fun_zmod] using Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Over a prime field `ZMod q`, `vanishingPolySubspace q n d X` contains a polynomial function `P`
whose support `Σ = {x | P x ≠ 0}` is contained in `X`, has cardinality at least
`Module.finrank (ZMod q) (vanishingPolySubspace q n d X)`, satisfies
`monomialCount q n d + X.card ≤ Σ.card + q ^ n`, and bounds the zero locus in `X` by
`(X \ Σ).card ≤ q ^ n - monomialCount q n d`. -/
theorem exists_vanishingPoly_support_bound (q n d : ℕ) [Fact q.Prime]
    (X : Finset (Fin n → ZMod q)) :
    ∃ P ∈ vanishingPolySubspace q n d X,
      let supp := Finset.univ.filter fun x : Fin n → ZMod q ↦ P x ≠ 0
      supp ⊆ X ∧
        Module.finrank (ZMod q) (vanishingPolySubspace q n d X) ≤ supp.card ∧
        monomialCount q n d + X.card ≤ supp.card + q ^ n ∧
        (X \ supp).card ≤ q ^ n - monomialCount q n d := by
  obtain ⟨P, hPV, hfin_le⟩ :=
    Submodule.exists_mem_finrank_le_card_support (vanishingPolySubspace q n d X)
  refine ⟨P, hPV, ?_⟩
  dsimp only
  have hsub : (Finset.univ.filter fun x : Fin n → ZMod q ↦ P x ≠ 0) ⊆ X := by
    intro x hx
    by_contra hxX
    exact (Finset.mem_filter.mp hx).2 ((mem_vanishingPolySubspace.mp hPV).2 x hxX)
  have hdim := monomialCount_add_card_le_finrank_vanishingPolySubspace q n d X
  have hsdiff_add := Finset.card_sdiff_add_card_eq_card hsub
  have hm_le : monomialCount q n d ≤ q ^ n := monomialCount_le_pow q n d
  exact ⟨hsub, hfin_le, by omega, by omega⟩

end VanishingSubspace

/-! ### 3. Diagonal Submatrix Rank Bound and Column Fiber Bound -/

section DiagonalSubmatrixRank

/-- If the principal submatrix of `A : Matrix I I K` on `C : Finset I` has nonzero diagonal entries
and zero off-diagonal entries, then `C.card ≤ A.rank`. -/
theorem Matrix.card_le_rank_of_diag_ne_zero {I K : Type*} [Field K] [Fintype I]
    (A : Matrix I I K) {C : Finset I}
    (hdiag : ∀ y ∈ C, A y y ≠ 0)
    (hoff : ∀ y ∈ C, ∀ z ∈ C, y ≠ z → A y z = 0) :
    C.card ≤ A.rank := by
  classical
  let v : C → LinearMap.range A.mulVecLin := fun z ↦
    ⟨A.mulVecLin (Pi.single z.1 1), ⟨Pi.single z.1 1, rfl⟩⟩
  have hcol : ∀ (z : C) (y : I), (v z).1 y = A y z.1 := by
    intro z y
    change (A.mulVec (Pi.single z.1 1)) y = A y z.1
    rw [Matrix.mulVec_single_one]
    rfl
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg z₀
    have heval : ((LinearMap.range A.mulVecLin).subtype (∑ z : C, g z • v z)) z₀.1 = 0 := by
      rw [hg]
      rfl
    have hsum : (∑ z : C, g z * A z₀.1 z.1) = 0 := by
      simpa only [map_sum, map_smul, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hcol] using heval
    rw [Finset.sum_eq_single z₀] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_right (hdiag z₀.1 z₀.2)
    · intro z _ hne
      have hval_ne : z₀.1 ≠ z.1 := fun h ↦ hne (Subtype.ext h.symm)
      rw [hoff z₀.1 z₀.2 z.1 z.2 hval_ne, mul_zero]
    · intro hz₀
      exact absurd (Finset.mem_univ z₀) hz₀
  rw [Matrix.rank, ← Fintype.card_coe C]
  exact hli.fintype_card_le_finrank

/-- For skew corner-free `S`, any `P ∈ vanishingPolySubspace q n d (fstProj S)`, and any `x` with
`P x ≠ 0`, the column fiber `columnFiber S x` has cardinality bounded by the rank of the
shift-difference matrix `(y, z) ↦ P (x + y - z)`. -/
theorem card_columnFiber_le_rank_translateSubMatrix {q n d : ℕ} [Fact q.Prime]
    {S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))}
    (hS : IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q))))
    {P : (Fin n → ZMod q) → ZMod q}
    (hP : P ∈ vanishingPolySubspace q n d (fstProj S))
    {x : Fin n → ZMod q} (hx : P x ≠ 0) :
    (columnFiber S x).card ≤
      (Matrix.of fun y z : Fin n → ZMod q ↦ P (x + y - z)).rank := by
  refine Matrix.card_le_rank_of_diag_ne_zero _ ?_ ?_
  · intro y _
    simpa only [Matrix.of_apply, add_sub_cancel_right] using hx
  · intro y hy z hz hne
    have hnotMem : x + y - z ∉ fstProj S :=
      add_sub_notMem_fstProj_of_isSkewCornerFree hS hz hy hne.symm
    simpa only [Matrix.of_apply] using (mem_vanishingPolySubspace.mp hP).2 (x + y - z) hnotMem

/-- Over a prime field `ZMod q`, for skew corner-free `S`, any
`P ∈ vanishingPolySubspace q n d (fstProj S)`, and any `x` with `P x ≠ 0`, the column fiber above
`x` has size at most `2 * monomialCount q n (d / 2)`. -/
theorem card_columnFiber_le_two_mul_monomialCount {q n d : ℕ} [Fact q.Prime]
    {S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))}
    (hS : IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q))))
    {P : (Fin n → ZMod q) → ZMod q}
    (hP : P ∈ vanishingPolySubspace q n d (fstProj S))
    {x : Fin n → ZMod q} (hx : P x ≠ 0) :
    (columnFiber S x).card ≤ 2 * monomialCount q n (d / 2) :=
  (card_columnFiber_le_rank_translateSubMatrix hS hP hx).trans
    (rank_translateSubMatrix_le (mem_vanishingPolySubspace.mp hP).1 x)

end DiagonalSubmatrixRank

/-! ### 4. Combinatorial Bounds and Exponential Finite-Field Upper Bound -/

section FiniteFieldBounds

/-- For any prime `q`, skew corner-free `S ⊆ (Fin n → ZMod q) × (Fin n → ZMod q)`, and degree
parameter `d : ℕ`,
`S.card ≤ q ^ n * (2 * monomialCount q n (d / 2) + (q ^ n - monomialCount q n d))`. -/
theorem card_le_pow_mul_of_isSkewCornerFree {q n : ℕ} [Fact q.Prime]
    {S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))}
    (hS : IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q)))) (d : ℕ) :
    S.card ≤ q ^ n * (2 * monomialCount q n (d / 2) + (q ^ n - monomialCount q n d)) := by
  let X := fstProj S
  obtain ⟨P, hPV, hsub, -, -, hsdiff_le⟩ := exists_vanishingPoly_support_bound q n d X
  let supp : Finset (Fin n → ZMod q) := Finset.univ.filter fun x ↦ P x ≠ 0
  have hsupp_card : supp.card ≤ q ^ n :=
    (Finset.card_le_univ supp).trans_eq (card_univ_fun_zmod q n)
  have hsum_supp :
      (∑ x ∈ supp, (columnFiber S x).card) ≤ q ^ n * (2 * monomialCount q n (d / 2)) := by
    calc
      (∑ x ∈ supp, (columnFiber S x).card)
          ≤ ∑ _x ∈ supp, 2 * monomialCount q n (d / 2) :=
            Finset.sum_le_sum fun x hx ↦
              card_columnFiber_le_two_mul_monomialCount hS hPV (Finset.mem_filter.mp hx).2
      _ = supp.card * (2 * monomialCount q n (d / 2)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ q ^ n * (2 * monomialCount q n (d / 2)) :=
            Nat.mul_le_mul_right _ hsupp_card
  have hsum_sdiff :
      (∑ x ∈ X \ supp, (columnFiber S x).card) ≤ q ^ n * (q ^ n - monomialCount q n d) := by
    calc
      (∑ x ∈ X \ supp, (columnFiber S x).card)
          ≤ ∑ _x ∈ X \ supp, q ^ n :=
            Finset.sum_le_sum fun x _ ↦
              (Finset.card_le_univ (columnFiber S x)).trans_eq (card_univ_fun_zmod q n)
      _ = (X \ supp).card * q ^ n := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (q ^ n - monomialCount q n d) * q ^ n :=
            Nat.mul_le_mul_right _ hsdiff_le
      _ = q ^ n * (q ^ n - monomialCount q n d) := mul_comm _ _
  calc
    S.card = ∑ x ∈ X, (columnFiber S x).card := card_eq_sum_card_columnFiber S
    _ = (∑ x ∈ X \ supp, (columnFiber S x).card) + ∑ x ∈ supp, (columnFiber S x).card :=
          (Finset.sum_sdiff hsub).symm
    _ ≤ q ^ n * (q ^ n - monomialCount q n d) + q ^ n * (2 * monomialCount q n (d / 2)) :=
          Nat.add_le_add hsum_sdiff hsum_supp
    _ = q ^ n * (2 * monomialCount q n (d / 2) + (q ^ n - monomialCount q n d)) := by
          ring

/-- Degree-complement form of the degree-`d` upper bound: for any prime `q`, skew corner-free `S`,
and `d : ℕ`,
`S.card ≤ q ^ n * (2 * monomialCount q n (d / 2) + monomialCount q n ((q - 1) * n - d))`. -/
theorem card_le_pow_mul_monomialCount_of_isSkewCornerFree {q n : ℕ} [Fact q.Prime]
    {S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))}
    (hS : IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q)))) (d : ℕ) :
    S.card ≤
      q ^ n * (2 * monomialCount q n (d / 2) + monomialCount q n ((q - 1) * n - d)) := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  exact (card_le_pow_mul_of_isSkewCornerFree hS d).trans <|
    Nat.mul_le_mul_left (q ^ n) (Nat.add_le_add_left (pow_sub_monomialCount_le hq) _)

/-- Specializing `d = 2 * ((q - 1) * n) / 3` bounds every skew corner-free subset `S` of
`(Fin n → ZMod q) × (Fin n → ZMod q)` by `3 * q ^ n * monomialCount q n (((q - 1) * n) / 3)`. -/
theorem card_le_three_mul_pow_mul_monomialCount_of_isSkewCornerFree {q n : ℕ} [Fact q.Prime]
    {S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))}
    (hS : IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q)))) :
    S.card ≤ 3 * q ^ n * monomialCount q n (((q - 1) * n) / 3) := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  calc
    S.card ≤
        q ^ n *
          (2 * monomialCount q n ((2 * ((q - 1) * n) / 3) / 2) +
            (q ^ n - monomialCount q n (2 * ((q - 1) * n) / 3))) :=
          card_le_pow_mul_of_isSkewCornerFree hS (2 * ((q - 1) * n) / 3)
    _ ≤ q ^ n * (3 * monomialCount q n (((q - 1) * n) / 3)) :=
          Nat.mul_le_mul_left (q ^ n) (two_mul_monomialCount_add_pow_sub_le hq)
    _ = 3 * q ^ n * monomialCount q n (((q - 1) * n) / 3) := by ring

/-- **Exponential Upper Bound for Skew Corner-Free Sets over `𝔽_q^n`**: for any prime `q`,
dimension `n : ℕ`, and skew corner-free finite subset `S ⊆ (Fin n → ZMod q) × (Fin n → ZMod q)`,
`(S.card : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ))`. -/
theorem card_le_three_mul_rpow_of_isSkewCornerFree {q n : ℕ} [Fact q.Prime]
    {S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))}
    (hS : IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q)))) :
    (S.card : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ)) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hcomb : (S.card : ℝ) ≤ 3 * (q : ℝ) ^ n * (monomialCount q n (((q - 1) * n) / 3) : ℝ) := by
    exact_mod_cast card_le_three_mul_pow_mul_monomialCount_of_isSkewCornerFree hS
  have hchern := monomialCount_le_rpow_one_sub_skewCornerExp hq2 n
  calc
    (S.card : ℝ)
        ≤ 3 * (q : ℝ) ^ n * (monomialCount q n (((q - 1) * n) / 3) : ℝ) := hcomb
    _ ≤ 3 * (q : ℝ) ^ n * (q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hchern (by positivity)
    _ = 3 * ((q : ℝ) ^ (n : ℝ) * (q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ))) := by
          rw [Real.rpow_natCast, mul_assoc]
    _ = 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ)) := by
          rw [← Real.rpow_add hq_pos]
          congr 2
          ring

/-- Direct triple-free formulation of the finite-field skew corner-free bound: for any prime `q`,
dimension `n : ℕ`, and `S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))` containing no triple
`(x, y), (x, y + d), (x + d, y')` with `d ≠ 0`,
`(S.card : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ))`. -/
theorem card_le_three_mul_rpow_of_no_skew_corners {q n : ℕ} [Fact q.Prime]
    (S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q)))
    (hS : ∀ x y y' d : Fin n → ZMod q, d ≠ 0 →
      ¬ ((x, y) ∈ S ∧ (x, y + d) ∈ S ∧ (x + d, y') ∈ S)) :
    (S.card : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ)) :=
  card_le_three_mul_rpow_of_isSkewCornerFree (isSkewCornerFree_coe_iff_no_triple.mpr hS)

/-- Bundled existential-constant formulation of the finite-field skew corner-free bound: for every
prime `q`, there exists `c > 0` defined by
`q ^ (1 - c) = inf_{0 < x < 1} x ^ (-(q - 1) / 3) * ∑ j < q, x ^ j` such that every skew
corner-free subset `S` of `(Fin n → ZMod q) × (Fin n → ZMod q)` has size at most
`3 * q ^ ((2 - c) * n)`. -/
theorem exists_pos_exp_skewCornerFree_bound (q : ℕ) [Fact q.Prime] :
    ∃ c : ℝ, 0 < c ∧
      (q : ℝ) ^ (1 - c) =
        sInf ((fun x : ℝ ↦ x ^ (-(((q : ℝ) - 1) / 3)) * ∑ j ∈ Finset.range q, x ^ j) ''
          Set.Ioo 0 1) ∧
      ∀ (n : ℕ) (S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))),
        IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q))) →
        (S.card : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - c) * (n : ℝ)) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  exact ⟨skewCornerExp q, skewCornerExp_pos hq2, rpow_one_sub_skewCornerExp hq2,
    fun _ _ hS ↦ card_le_three_mul_rpow_of_isSkewCornerFree hS⟩

/-- `Set` / `Nat.card` formulation of the finite-field skew corner-free bound: for any prime `q`,
dimension `n : ℕ`, and skew corner-free `S : Set ((Fin n → ZMod q) × (Fin n → ZMod q))`,
`(Nat.card S : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ))`. -/
theorem natCard_le_three_mul_rpow_of_isSkewCornerFree {q n : ℕ} [Fact q.Prime]
    {S : Set ((Fin n → ZMod q) × (Fin n → ZMod q))}
    (hS : IsSkewCornerFree S) :
    (Nat.card S : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ)) := by
  classical
  have hcard : Nat.card S = S.toFinset.card := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  have hS_fin : IsSkewCornerFree (S.toFinset : Set ((Fin n → ZMod q) × (Fin n → ZMod q))) := by
    simpa only [Set.coe_toFinset] using hS
  rw [hcard]
  exact card_le_three_mul_rpow_of_isSkewCornerFree hS_fin

end FiniteFieldBounds

/-! ### 5. Intended-Domain Non-Vacuity and Asymptotic Sharpness Witnesses -/

section BenchmarksAndSharpness

/-- Diagonal subset `{(x, x) : x ∈ α}` of a finite type `α × α`. -/
def diagFinset (α : Type*) [Fintype α] : Finset (α × α) :=
  Finset.univ.map ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Unfolding identity for `diagFinset`. -/
theorem diagFinset_def (α : Type*) [Fintype α] :
    diagFinset α = Finset.univ.map ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩ :=
  rfl

@[simp, grind =]
theorem mem_diagFinset {α : Type*} [Fintype α] {p : α × α} :
    p ∈ diagFinset α ↔ p.1 = p.2 := by
  rcases p with ⟨x, y⟩
  rw [diagFinset_def, Finset.mem_map]
  exact ⟨fun ⟨a, _, h⟩ ↦ (Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2,
    fun h ↦ ⟨x, Finset.mem_univ x, Prod.ext rfl h⟩⟩

@[simp]
theorem card_diagFinset (α : Type*) [Fintype α] :
    (diagFinset α).card = Fintype.card α := by
  rw [diagFinset_def, Finset.card_map, Finset.card_univ]

/-- In any finite additive commutative group `G`, the diagonal `diagFinset G` of cardinality `|G|`
is skew corner-free. -/
theorem isSkewCornerFree_diagFinset (G : Type*) [AddCommGroup G] [Fintype G] :
    IsSkewCornerFree ((diagFinset G : Finset (G × G)) : Set (G × G)) := by
  rw [isSkewCornerFree_coe_iff_add]
  intro x y _ d hxy hxyd _
  have h1 : x = y := mem_diagFinset.mp hxy
  have h2 : x = y + d := mem_diagFinset.mp hxyd
  exact left_eq_add.mp (h1.symm.trans h2)

/-- For every prime `q` and dimension `n : ℕ`, `(Fin n → ZMod q) × (Fin n → ZMod q)` admits a skew
corner-free subset of cardinality `q ^ n` satisfying the upper bound
`(q ^ n : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ))`. -/
theorem exists_isSkewCornerFree_card_eq_pow (q n : ℕ) [Fact q.Prime] :
    ∃ S : Finset ((Fin n → ZMod q) × (Fin n → ZMod q)),
      IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q))) ∧
        S.card = q ^ n ∧
        (S.card : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ)) := by
  let S := diagFinset (Fin n → ZMod q)
  have hS : IsSkewCornerFree (S : Set ((Fin n → ZMod q) × (Fin n → ZMod q))) :=
    isSkewCornerFree_diagFinset (Fin n → ZMod q)
  have hcard : S.card = q ^ n := by
    rw [card_diagFinset, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact ⟨S, hS, hcard, card_le_three_mul_rpow_of_isSkewCornerFree hS⟩

/-- Concrete planar benchmark over `ZMod 3`: `(Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)` contains a skew
corner-free subset of cardinality `9`, bounded above by `3 * 3 ^ ((2 - skewCornerExp 3) * 2)`. -/
theorem exists_isSkewCornerFree_fin_two_zmod_three :
    ∃ S : Finset ((Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)),
      IsSkewCornerFree (S : Set ((Fin 2 → ZMod 3) × (Fin 2 → ZMod 3))) ∧
        S.card = 9 ∧
        (S.card : ℝ) ≤ 3 * (3 : ℝ) ^ ((2 - skewCornerExp 3) * 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨S, hS, hcard, hbound⟩ := exists_isSkewCornerFree_card_eq_pow 3 2
  exact ⟨S, hS, by norm_num at hcard; exact hcard, by simpa using hbound⟩

/-- Super-diagonal intended-domain witness in dimension `4`: for every prime `q`, the transported
Hermitian unital incidence set in `(Fin 4 → ZMod q) × (Fin 4 → ZMod q)` is skew corner-free, has
exact cardinality `(q ^ 3 - q) * q ^ 2` strictly exceeding the diagonal size `q ^ 4`, and satisfies
the finite-field upper bound `3 * q ^ ((2 - skewCornerExp q) * 4)`. -/
theorem exists_superdiag_isSkewCornerFree_fin_four (q : ℕ) [Fact q.Prime] :
    ∃ S : Finset ((Fin 4 → ZMod q) × (Fin 4 → ZMod q)),
      IsSkewCornerFree (S : Set ((Fin 4 → ZMod q) × (Fin 4 → ZMod q))) ∧
        S.card = (q ^ 3 - q) * q ^ 2 ∧
        q ^ 4 < S.card ∧
        (S.card : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * 4) := by
  let S := GaloisField.unitalFpFourSet q
  have hS : IsSkewCornerFree (S : Set ((Fin 4 → ZMod q) × (Fin 4 → ZMod q))) :=
    isSkewCornerFree_coe_iff_add.mpr fun _ _ _ _ h1 h2 h3 ↦
      GaloisField.eq_zero_of_skew_corner_unitalFpFourSet h1 h2 h3
  have hcard : S.card = (q ^ 3 - q) * q ^ 2 := GaloisField.card_unitalFpFourSet q
  have hgt : q ^ 4 < S.card := by
    rw [hcard]
    have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
    have hq_lt : q ^ 2 < q ^ 3 - q := by
      have hsub : q + q ^ 2 < q ^ 3 := by
        calc
          q + q ^ 2 < q ^ 2 + q ^ 2 := Nat.add_lt_add_right (by nlinarith) _
          _ = 2 * q ^ 2 := (two_mul _).symm
          _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq2
          _ = q ^ 3 := by ring
      omega
    calc
      q ^ 4 = q ^ 2 * q ^ 2 := by ring
      _ < (q ^ 3 - q) * q ^ 2 := Nat.mul_lt_mul_of_pos_right hq_lt (by positivity)
  have hbound : (S.card : ℝ) ≤ 3 * (q : ℝ) ^ ((2 - skewCornerExp q) * 4) := by
    simpa using card_le_three_mul_rpow_of_isSkewCornerFree hS
  exact ⟨S, hS, hcard, hgt, hbound⟩

/-- Concrete benchmark over `ZMod 3` in dimension `4`: there exists a skew corner-free subset of
`(Fin 4 → ZMod 3) × (Fin 4 → ZMod 3)` of cardinality `216 > 81 = 3 ^ 4`, bounded above by
`3 * 3 ^ ((2 - skewCornerExp 3) * 4)`. -/
theorem exists_superdiag_isSkewCornerFree_fin_four_zmod_three :
    ∃ S : Finset ((Fin 4 → ZMod 3) × (Fin 4 → ZMod 3)),
      IsSkewCornerFree (S : Set ((Fin 4 → ZMod 3) × (Fin 4 → ZMod 3))) ∧
        S.card = 216 ∧
        (S.card : ℝ) ≤ 3 * (3 : ℝ) ^ ((2 - skewCornerExp 3) * 4) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨S, hS, hcard, -, hbound⟩ := exists_superdiag_isSkewCornerFree_fin_four 3
  exact ⟨S, hS, by norm_num at hcard; exact hcard, by simpa using hbound⟩

/-- Asymptotic non-triviality and sharpness of the skew corner-free hypothesis: for every prime `q`,
there exists `N : ℕ` such that for all `n ≥ N`, the skew corner-free upper bound
`3 * q ^ ((2 - skewCornerExp q) * n)` is strictly smaller than the ambient cardinality `q ^ (2 * n)`
of `(Fin n → ZMod q) × (Fin n → ZMod q)`. -/
theorem exists_dim_three_mul_rpow_lt_card_univ (q : ℕ) [Fact q.Prime] :
    ∃ N : ℕ, ∀ n ≥ N,
      3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ)) <
        ((Finset.univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).card : ℝ) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hc : 0 < skewCornerExp q := skewCornerExp_pos hq2
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt_one
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
  have hden_pos : 0 < skewCornerExp q * Real.log (q : ℝ) := mul_pos hc hlog_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 3 / (skewCornerExp q * Real.log (q : ℝ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_gt : Real.log 3 / (skewCornerExp q * Real.log (q : ℝ)) < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hn)
  have hlog_lt : Real.log 3 < Real.log (q : ℝ) * (skewCornerExp q * (n : ℝ)) := by
    have hmul := (div_lt_iff₀ hden_pos).mp hn_gt
    linarith [show (n : ℝ) * (skewCornerExp q * Real.log (q : ℝ)) =
      Real.log (q : ℝ) * (skewCornerExp q * (n : ℝ)) by ring]
  have hthree_lt : (3 : ℝ) < (q : ℝ) ^ (skewCornerExp q * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hq_pos]
    calc
      (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp (Real.log (q : ℝ) * (skewCornerExp q * (n : ℝ))) :=
            Real.exp_lt_exp.mpr hlog_lt
  have huniv :
      ((Finset.univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).card : ℝ) =
        (q : ℝ) ^ (2 * n) := by
    have hnat :
        (Finset.univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).card = q ^ (2 * n) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        ← pow_add, two_mul]
    exact_mod_cast hnat
  rw [huniv]
  calc
    3 * (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ))
        < (q : ℝ) ^ (skewCornerExp q * (n : ℝ)) *
            (q : ℝ) ^ ((2 - skewCornerExp q) * (n : ℝ)) :=
          mul_lt_mul_of_pos_right hthree_lt (Real.rpow_pos_of_pos hq_pos _)
    _ = (q : ℝ) ^ (skewCornerExp q * (n : ℝ) + (2 - skewCornerExp q) * (n : ℝ)) :=
          (Real.rpow_add hq_pos _ _).symm
    _ = (q : ℝ) ^ ((2 * n : ℕ) : ℝ) := by
          congr 1
          push_cast
          ring
    _ = (q : ℝ) ^ (2 * n) := Real.rpow_natCast (q : ℝ) (2 * n)

end BenchmarksAndSharpness

end Papers.arxiv_2401_17507

end
