module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ellison, "Lower bounds and
   integrality gaps in simplicial decomposition", arXiv:2404.01279,
   https://arxiv.org/abs/2404.01279v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2404_01279.Defs

/-!
# Linear Programming Duality and Flux Functions

Formalization of Sections 3, 4, and 5 of Matthew Ellison, *Lower bounds and integrality gaps in
simplicial decomposition* (`arXiv:2404.01279v1`):

1. **Standard-form LP & IP formulation of $V_\mathbb{Q}$ and $V_\mathbb{Z}$**: encoding the
   primal problem $\min \{\sum x_T : A x = b,\; x \ge 0\}$ on oriented $(d + 1)$-simplices
   `OrientedSimplex V (d + 1)` with boundary constraints indexed by oriented $d$-simplices
   `OrientedSimplex V d` using `LinearProgramming.IsPrimalFeasible` and
   `LinearProgramming.IsDualFeasible`, together with the cardinality formula
   `card_orientedSimplex` ($2\binom{n}{d+2}$ variables and $2\binom{n}{d+1}$ constraints).
2. **Strong LP duality and attainment of $V_\mathbb{Q}$**: existence of optimal rational primal
   decompositions and optimal dual solutions via
   `LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow`, together with
   $V_\mathbb{Q}(\mathcal{K}) \le V_\mathbb{Z}(\mathcal{K})$ and
   $V_\mathbb{R}(\mathcal{K}) = V_\mathbb{Q}(\mathcal{K})$.
3. **Flux functions and Lemmas 1–3**:
   - **Lemma 1 (`flux_lb_lemma`)**: weak-duality lower bound
     $\sum \phi(F_i) \le V_\mathbb{Q}(\mathcal{K})$.
   - **Lemma 2 (`exists_optimal_flux`)**: existence of an optimal flux function (`IsOptimalFlux`)
     attaining $V_\mathbb{Q}(\mathcal{K})$.
   - **Lemma 3 (`exists_optimal_flux_centered`)**: existence of an optimal flux function centered
     at any vertex $w \in V$ (`IsOptimalFluxCentered`), satisfying $\phi(T) \in [-1, 1]$ for all
     $T$ and $\phi(T) = 0$ whenever $w \in T$.

## Main declarations

- `OrientedSimplex.sign`, `card_orientedSimplex`, `lpMatrix`, `lpRhs`, `lpCost`,
  `chainOfPrimal`, `primalOfChain`.
- `isPrimalFeasible_lpMatrix_iff`, `exists_isOptimalQDecomp_of_feasible`,
  `AdmissibleComplex.exists_isOptimalQDecomp`, `AdmissibleComplex.volQ_le_volZ`,
  `AdmissibleComplex.volR_eq_volQ`.
- `IsAntisymmetricFlux`, `fluxPairing`, `outwardFlux`, `IsValidFlux`, `IsOptimalFlux`,
  `IsOptimalFluxCentered`.
- `flux_lb_lemma`, `exists_optimal_flux_rat`, `exists_optimal_flux`,
  `exists_optimal_flux_centered_rat`, `exists_optimal_flux_centered`.

## Source correspondence

- Section 3 (`main.tex`, lines 86–95):
  `lpMatrix`, `lpRhs`, `lpCost`, `isPrimalFeasible_lpMatrix_iff`, `AdmissibleComplex.volQ_le_volZ`.
- Section 5 (`main.tex`, lines 179–238):
  - Lemma 1 (, lines 182–195): `flux_lb_lemma`.
  - Lemma 2 (, lines 196–210): `exists_optimal_flux`.
  - Lemma 3 (, lines 212–238): `exists_optimal_flux_centered`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Finsupp
open scoped Matrix

namespace Papers.arxiv_2404_01279

/-! ### Orientation signs and standard-form LP encoding -/

section OrientationSign

variable {V : Type*}

/-- Orientation sign `+1` (`true`) or `-1` (`false`) of an oriented `n`-simplex. -/
def OrientedSimplex.sign (R : Type*) [Ring R] {n : ℕ} (T : OrientedSimplex V n) : R :=
  if T.2 then 1 else -1

@[simp, grind =]
theorem OrientedSimplex.sign_true (R : Type*) [Ring R] {n : ℕ} (c : SimplexCell V n) :
    OrientedSimplex.sign R (c, true) = 1 := rfl

@[simp, grind =]
theorem OrientedSimplex.sign_false (R : Type*) [Ring R] {n : ℕ} (c : SimplexCell V n) :
    OrientedSimplex.sign R (c, false) = -1 := rfl

@[simp]
theorem OrientedSimplex.sign_rev (R : Type*) [Ring R] {n : ℕ} (T : OrientedSimplex V n) :
    T.rev.sign R = -T.sign R := by
  cases hb : T.2 <;> simp [OrientedSimplex.sign, OrientedSimplex.rev_def, hb]

theorem OrientedSimplex.sign_mul_sign (R : Type*) [Ring R] {n : ℕ}
    (T : OrientedSimplex V n) :
    T.sign R * T.sign R = 1 := by
  cases hb : T.2 <;> simp [OrientedSimplex.sign, hb]

theorem OrientedSimplex.toChain_apply_self (R : Type*) [Ring R] {n : ℕ}
    (T : OrientedSimplex V n) :
    T.toChain R T.1 = T.sign R := by
  cases hb : T.2 <;> simp [OrientedSimplex.toChain_def, OrientedSimplex.sign, hb]

/-- **Section 3 (`main.tex` line 90)**: the number of oriented `k`-simplices on a finite vertex
type `V` is `2 * (Fintype.card V).choose (k + 1)` (giving `2 * n.choose (d + 2)` primal variables
and `2 * n.choose (d + 1)` boundary constraints). -/
theorem card_orientedSimplex [Fintype V] (k : ℕ) :
    Fintype.card (OrientedSimplex V k) = 2 * (Fintype.card V).choose (k + 1) := by
  classical
  have hequiv : SimplexCell V k ≃
      { s : Finset V // s ∈ (Finset.univ : Finset V).powersetCard (k + 1) } :=
    { toFun := fun c ↦ ⟨c.1.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.2⟩⟩
      invFun := fun s ↦ ⟨⟨s.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.2).2]; omega))⟩,
        (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun c ↦ by ext1; ext1; rfl
      right_inv := fun s ↦ by ext1; rfl }
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm, Fintype.card_congr hequiv,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

end OrientationSign

section LPEncoding

/-- The constraint matrix `A` of the standard-form LP for simplicial decomposition in dimension
`d`, with rows indexed by oriented `d`-simplices and columns indexed by oriented
`(d + 1)`-simplices. -/
noncomputable def lpMatrix (V : Type*) [LinearOrder V] (R : Type*) [Ring R] (d : ℕ) :
    Matrix (OrientedSimplex V d) (OrientedSimplex V (d + 1)) R :=
  Matrix.of fun S T ↦ S.sign R * (simplexBoundary V R d (T.toChain R)) S.1

/-- The right-hand side vector `b` of the standard-form LP associated with a `d`-chain `κ`. -/
noncomputable def lpRhs (V : Type*) (R : Type*) [Ring R] {d : ℕ}
    (κ : VertexChain V R d) (S : OrientedSimplex V d) : R :=
  S.sign R * κ S.1

theorem lpRhs_def (V : Type*) (R : Type*) [Ring R] {d : ℕ}
    (κ : VertexChain V R d) :
    lpRhs V R κ = fun S ↦ S.sign R * κ S.1 := rfl

/-- The unit objective cost vector `c = 1` counting the total weight of oriented
`(d + 1)`-simplices. -/
def lpCost (V : Type*) (R : Type*) [One R] (d : ℕ) : OrientedSimplex V (d + 1) → R :=
  fun _ ↦ 1

theorem lpCost_def (V : Type*) (R : Type*) [One R] (d : ℕ) :
    lpCost V R d = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem lpCost_apply (V : Type*) (R : Type*) [One R] (d : ℕ) (T : OrientedSimplex V (d + 1)) :
    lpCost V R d T = 1 := rfl

/-- The `(d + 1)`-chain represented by a primal vector `x : OrientedSimplex V (d + 1) → R`. -/
noncomputable def chainOfPrimal (V : Type*) [Fintype V] (R : Type*) [Ring R] {d : ℕ}
    (x : OrientedSimplex V (d + 1) → R) : VertexChain V R (d + 1) :=
  ∑ T : OrientedSimplex V (d + 1), x T • T.toChain R

/-- Canonical nonnegative primal splitting of a `(d + 1)`-chain `α` into positive and negative
orientation coordinates. -/
noncomputable def primalOfChain (V : Type*) (R : Type*) [Ring R] [LinearOrder R] {d : ℕ}
    (α : VertexChain V R (d + 1)) (T : OrientedSimplex V (d + 1)) : R :=
  if T.2 then max (α T.1) 0 else max (-α T.1) 0

theorem primalOfChain_def (V : Type*) (R : Type*) [Ring R] [LinearOrder R] {d : ℕ}
    (α : VertexChain V R (d + 1)) (T : OrientedSimplex V (d + 1)) :
    primalOfChain V R α T = if T.2 then max (α T.1) 0 else max (-α T.1) 0 := rfl

theorem primalOfChain_nonneg {V : Type*} {R : Type*} [Ring R] [LinearOrder R] {d : ℕ}
    (α : VertexChain V R (d + 1)) (T : OrientedSimplex V (d + 1)) :
    0 ≤ primalOfChain V R α T := by
  cases hb : T.2 <;> simp [primalOfChain, hb]

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem simplexBoundary_chainOfPrimal (R : Type*) [Ring R] {d : ℕ}
    (x : OrientedSimplex V (d + 1) → R) :
    simplexBoundary V R d (chainOfPrimal V R x) =
      ∑ T : OrientedSimplex V (d + 1), x T • simplexBoundary V R d (T.toChain R) := by
  simp [chainOfPrimal, map_sum, map_smul]

theorem lpMatrix_mulVec_apply (R : Type*) [CommRing R] {d : ℕ}
    (x : OrientedSimplex V (d + 1) → R) (S : OrientedSimplex V d) :
    (lpMatrix V R d *ᵥ x) S =
      S.sign R * (simplexBoundary V R d (chainOfPrimal V R x)) S.1 := by
  simp only [lpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    simplexBoundary_chainOfPrimal, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  ring

theorem isPrimalFeasible_lpMatrix_iff {K : Type*} [Field K] [LinearOrder K]
    {d : ℕ} {κ : VertexChain V K d} {x : OrientedSimplex V (d + 1) → K} :
    LinearProgramming.IsPrimalFeasible (lpMatrix V K d) (lpRhs V K κ) x ↔
      IsDecomp K κ (chainOfPrimal V K x) ∧ ∀ T, 0 ≤ x T := by
  rw [LinearProgramming.isPrimalFeasible_iff, isDecomp_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hAx
    ext c
    have h0 := congrFun hAx (c, true)
    rw [lpMatrix_mulVec_apply, lpRhs, OrientedSimplex.sign_true, one_mul, one_mul] at h0
    exact h0
  · intro hbd
    ext S
    rw [lpMatrix_mulVec_apply, lpRhs, hbd]

omit [LinearOrder V] in
theorem l1Norm_chainOfPrimal_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {x : OrientedSimplex V (d + 1) → K} (hx : ∀ T, 0 ≤ x T) :
    l1Norm (chainOfPrimal V K x) ≤ lpCost V K d ⬝ᵥ x := by
  classical
  have hsum : l1Norm (chainOfPrimal V K x) =
      ∑ c : SimplexCell V (d + 1), |(chainOfPrimal V K x) c| :=
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) (fun _ r ↦ |r|) (fun _ _ ↦ abs_zero)
  rw [hsum, lpCost_def, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have heval : (chainOfPrimal V K x) c = x (c, true) - x (c, false) := by
    simp only [chainOfPrimal, Finsupp.finsetSum_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      OrientedSimplex.toChain_true, OrientedSimplex.toChain_false]
    rw [Finset.sum_eq_single c]
    · simp [sub_eq_add_neg]
    · intro c' _ hc'; simp [hc'.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [heval, Fintype.sum_bool, one_mul, one_mul]
  calc |x (c, true) - x (c, false)|
      ≤ |x (c, true)| + |x (c, false)| := abs_sub _ _
    _ = x (c, true) + x (c, false) := by
        rw [abs_of_nonneg (hx (c, true)), abs_of_nonneg (hx (c, false))]

theorem chainOfPrimal_primalOfChain {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (α : VertexChain V K (d + 1)) :
    chainOfPrimal V K (primalOfChain V K α) = α := by
  ext c
  simp only [chainOfPrimal, primalOfChain, Finsupp.finsetSum_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, OrientedSimplex.toChain_true, OrientedSimplex.toChain_false]
  rw [Finset.sum_eq_single c]
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply,
      ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, mul_neg]
    rcases le_total 0 (α c) with hpos | hneg
    · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos), neg_zero, add_zero]
    · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg), zero_add, neg_neg]
  · intro c' _ hc'; simp [hc'.symm]
  · intro hc; exact absurd (Finset.mem_univ c) hc

omit [LinearOrder V] in
theorem lpCost_dotProduct_primalOfChain {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (α : VertexChain V K (d + 1)) :
    lpCost V K d ⬝ᵥ primalOfChain V K α = l1Norm α := by
  classical
  have hsum : l1Norm α = ∑ c : SimplexCell V (d + 1), |α c| :=
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) (fun _ r ↦ |r|) (fun _ _ ↦ abs_zero)
  rw [hsum, lpCost_def, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [primalOfChain, Fintype.sum_bool, one_mul, ↓reduceIte, Bool.false_eq_true]
  rcases le_total 0 (α c) with hpos | hneg
  · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos), add_zero, abs_of_nonneg hpos]
  · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg), zero_add, abs_of_nonpos hneg]

theorem primalOfChain_isPrimalFeasible {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {κ : VertexChain V K d} {α : VertexChain V K (d + 1)}
    (hα : IsDecomp K κ α) :
    LinearProgramming.IsPrimalFeasible (lpMatrix V K d) (lpRhs V K κ) (primalOfChain V K α) :=
  isPrimalFeasible_lpMatrix_iff.mpr
    ⟨by rwa [chainOfPrimal_primalOfChain], primalOfChain_nonneg α⟩

/-! ### Strong LP duality and attainment of $V_\mathbb{Q}$ -/

/-- Strong LP duality for rational simplicial decomposition: whenever a rational `d`-chain `κ`
admits at least one rational decomposition, there exist an optimal rational decomposition `α`
and a dual optimal vector `y` attaining `volQ κ = l1Norm α = lpRhs V ℚ κ ⬝ᵥ y`. -/
theorem exists_isOptimalQDecomp_of_feasible {d : ℕ} {κ : VertexChain V ℚ d}
    (hfeas : ∃ α : VertexChain V ℚ (d + 1), IsDecomp ℚ κ α) :
    ∃ (α : VertexChain V ℚ (d + 1)) (y : OrientedSimplex V d → ℚ),
      IsOptimalQDecomp κ α ∧
      LinearProgramming.IsDualOptimal (lpMatrix V ℚ d) (lpRhs V ℚ κ) (lpCost V ℚ d) y ∧
      volQ κ = l1Norm α ∧ l1Norm α = lpRhs V ℚ κ ⬝ᵥ y := by
  obtain ⟨α₀, hα₀⟩ := hfeas
  have hP : ∃ x, LinearProgramming.IsPrimalFeasible (lpMatrix V ℚ d) (lpRhs V ℚ κ) x :=
    ⟨primalOfChain V ℚ α₀, primalOfChain_isPrimalFeasible hα₀⟩
  have hbdd :
      BddBelow ((lpCost V ℚ d ⬝ᵥ ·) ''
        {x | LinearProgramming.IsPrimalFeasible (lpMatrix V ℚ d) (lpRhs V ℚ κ) x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg fun T _ ↦ by simpa [lpCost] using hx.nonneg T
  obtain ⟨x, y, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hP hbdd
  obtain ⟨hxDecomp, hxNonneg⟩ := isPrimalFeasible_lpMatrix_iff.mp hxOpt.isPrimalFeasible
  have hcost_eq : lpCost V ℚ d ⬝ᵥ x = l1Norm (chainOfPrimal V ℚ x) := by
    refine le_antisymm ?_ (l1Norm_chainOfPrimal_le hxNonneg)
    have hle := hxOpt.le_dotProduct (primalOfChain_isPrimalFeasible hxDecomp)
    rwa [lpCost_dotProduct_primalOfChain] at hle
  have hopt : IsOptimalQDecomp κ (chainOfPrimal V ℚ x) := by
    refine ⟨hxDecomp, fun β hβ ↦ ?_⟩
    have hle := hxOpt.le_dotProduct (primalOfChain_isPrimalFeasible hβ)
    rwa [hcost_eq, lpCost_dotProduct_primalOfChain] at hle
  exact ⟨chainOfPrimal V ℚ x, y, hopt, hyOpt, volQ_eq_of_isOptimal hopt, hcost_eq.symm.trans hEq⟩

/-- Existence of an optimal rational dual flux vector for any feasible rational `d`-chain `κ`. -/
theorem exists_optimal_flux_rat_of_feasible {d : ℕ} {κ : VertexChain V ℚ d}
    (hfeas : ∃ α : VertexChain V ℚ (d + 1), IsDecomp ℚ κ α) :
    ∃ y : OrientedSimplex V d → ℚ,
      LinearProgramming.IsDualOptimal (lpMatrix V ℚ d) (lpRhs V ℚ κ) (lpCost V ℚ d) y ∧
      volQ κ = lpRhs V ℚ κ ⬝ᵥ y := by
  obtain ⟨_, y, _, hyOpt, hvol, hEq⟩ := exists_isOptimalQDecomp_of_feasible hfeas
  exact ⟨y, hyOpt, hvol.trans hEq⟩

end LPEncoding

section AdmissibleDual

variable {V : Type*} [Finite V] [LinearOrder V]

omit [Finite V] [LinearOrder V] in
private lemma l1Norm_mapChain_int_rat {n : ℕ} (α : VertexChain V ℤ n) :
    l1Norm (mapChain V (Int.castRingHom ℚ) α) = (l1Norm (R := ℤ) α : ℚ) := by
  rw [l1Norm_def, mapChain_def, Finsupp.sum_mapRange_index (fun _ ↦ abs_zero),
    l1Norm_def, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

omit [Finite V] [LinearOrder V] in
private lemma l1Norm_mapChain_rat_real {n : ℕ} (α : VertexChain V ℚ n) :
    l1Norm (mapChain V (Rat.castHom ℝ) α) = (l1Norm (R := ℚ) α : ℝ) := by
  rw [l1Norm_def, mapChain_def, Finsupp.sum_mapRange_index (fun _ ↦ abs_zero),
    l1Norm_def, Finsupp.sum, Finsupp.sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

omit [Finite V] in
private lemma exists_isDecomp_rat_of_admissible {d : ℕ} (K : AdmissibleComplex V d) :
    ∃ α : VertexChain V ℚ (d + 1), IsDecomp ℚ (mapChain V (Int.castRingHom ℚ) K.chain) α := by
  obtain ⟨αℤ, hαℤ⟩ := K.exists_isDecomp_Z_all
  refine ⟨mapChain V (Int.castRingHom ℚ) αℤ, ?_⟩
  rw [isDecomp_iff, ← mapChain_simplexBoundary, hαℤ]

/-- Every admissible `d`-complex admits an optimal rational decomposition achieving `volQ`. -/
theorem AdmissibleComplex.exists_isOptimalQDecomp {d : ℕ} (K : AdmissibleComplex V d) :
    ∃ α : VertexChain V ℚ (d + 1),
      IsOptimalQDecomp (mapChain V (Int.castRingHom ℚ) K.chain) α ∧
      volQ (mapChain V (Int.castRingHom ℚ) K.chain) = l1Norm α := by
  obtain ⟨α, _, hopt, _, hvol, _⟩ :=
    @exists_isOptimalQDecomp_of_feasible V (Fintype.ofFinite V) _ d _
      (exists_isDecomp_rat_of_admissible K)
  exact ⟨α, hopt, hvol⟩

/-- Rational decomposition volume never exceeds integral decomposition volume:
`V_ℚ(K) ≤ V_ℤ(K)`. -/
theorem AdmissibleComplex.volQ_le_volZ {d : ℕ} (K : AdmissibleComplex V d) :
    volQ (mapChain V (Int.castRingHom ℚ) K.chain) ≤ (volZ K.chain : ℚ) := by
  obtain ⟨αℚ, hoptℚ, hvolℚ⟩ := K.exists_isOptimalQDecomp
  obtain ⟨αℤ, hαℤ, hvolℤ⟩ := exists_isDecomp_volZ K.exists_isDecomp_Z_all
  have hdecomℚ : IsDecomp ℚ (mapChain V (Int.castRingHom ℚ) K.chain)
      (mapChain V (Int.castRingHom ℚ) αℤ) := by
    rw [isDecomp_iff, ← mapChain_simplexBoundary, hαℤ]
  rw [hvolℚ]
  calc l1Norm αℚ ≤ l1Norm (mapChain V (Int.castRingHom ℚ) αℤ) := hoptℚ.2 _ hdecomℚ
    _ = (l1Norm (R := ℤ) αℤ : ℚ) := l1Norm_mapChain_int_rat αℤ
    _ = (volZ K.chain : ℚ) := by exact_mod_cast hvolℤ

end AdmissibleDual

/-! ### Flux functions and Lemmas 1–3 -/

section FluxBasic

variable {V : Type*}

/-- Antisymmetry condition `ϕ(T.rev) = -ϕ(T)` for a flux function on oriented `d`-simplices. -/
def IsAntisymmetricFlux {R : Type*} [Ring R] {d : ℕ}
    (ϕ : OrientedSimplex V d → R) : Prop :=
  ∀ T : OrientedSimplex V d, ϕ T.rev = -ϕ T

/-- Linear pairing of a flux function `ϕ` on oriented `d`-simplices with a `d`-chain `κ`. -/
noncomputable def fluxPairing {R : Type*} [Ring R] {d : ℕ}
    (ϕ : OrientedSimplex V d → R) (κ : VertexChain V R d) : R :=
  κ.sum fun c a ↦ a * ϕ (c, true)

theorem fluxPairing_def {R : Type*} [Ring R] {d : ℕ}
    (ϕ : OrientedSimplex V d → R) (κ : VertexChain V R d) :
    fluxPairing ϕ κ = κ.sum fun c a ↦ a * ϕ (c, true) := rfl

/-- Outward flux of `ϕ` through the boundary of an oriented `(d + 1)`-simplex `T`. -/
noncomputable def outwardFlux [LinearOrder V] {R : Type*} [Ring R] {d : ℕ}
    (ϕ : OrientedSimplex V d → R) (T : OrientedSimplex V (d + 1)) : R :=
  fluxPairing ϕ (simplexBoundary V R d (T.toChain R))

theorem outwardFlux_def [LinearOrder V] {R : Type*} [Ring R] {d : ℕ}
    (ϕ : OrientedSimplex V d → R) (T : OrientedSimplex V (d + 1)) :
    outwardFlux ϕ T = fluxPairing ϕ (simplexBoundary V R d (T.toChain R)) := rfl

/-- A flux function `ϕ` is valid if it is antisymmetric and every candidate `(d + 1)`-simplex
has outward flux at most `1`. -/
def IsValidFlux [LinearOrder V] {R : Type*} [Ring R] [PartialOrder R] {d : ℕ}
    (ϕ : OrientedSimplex V d → R) : Prop :=
  IsAntisymmetricFlux ϕ ∧ ∀ T : OrientedSimplex V (d + 1), outwardFlux ϕ T ≤ 1

theorem fluxPairing_zero {R : Type*} [Ring R] {d : ℕ} (ϕ : OrientedSimplex V d → R) :
    fluxPairing ϕ 0 = 0 :=
  Finsupp.sum_zero_index

theorem fluxPairing_add {R : Type*} [Ring R] {d : ℕ} (ϕ : OrientedSimplex V d → R)
    (κ₁ κ₂ : VertexChain V R d) :
    fluxPairing ϕ (κ₁ + κ₂) = fluxPairing ϕ κ₁ + fluxPairing ϕ κ₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem fluxPairing_smul {R : Type*} [CommRing R] {d : ℕ} (ϕ : OrientedSimplex V d → R)
    (r : R) (κ : VertexChain V R d) :
    fluxPairing ϕ (r • κ) = r * fluxPairing ϕ κ := by
  rw [fluxPairing, Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), fluxPairing, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

theorem fluxPairing_single {R : Type*} [Ring R] {d : ℕ} (ϕ : OrientedSimplex V d → R)
    (c : SimplexCell V d) (a : R) :
    fluxPairing ϕ (single c a) = a * ϕ (c, true) :=
  Finsupp.sum_single_index (zero_mul _)

theorem fluxPairing_neg {R : Type*} [CommRing R] {d : ℕ} (ϕ : OrientedSimplex V d → R)
    (κ : VertexChain V R d) :
    fluxPairing ϕ (-κ) = -fluxPairing ϕ κ := by
  have hneg : -κ = (-1 : R) • κ := by simp
  rw [hneg, fluxPairing_smul, neg_one_mul]

theorem fluxPairing_sub {R : Type*} [CommRing R] {d : ℕ} (ϕ : OrientedSimplex V d → R)
    (κ₁ κ₂ : VertexChain V R d) :
    fluxPairing ϕ (κ₁ - κ₂) = fluxPairing ϕ κ₁ - fluxPairing ϕ κ₂ := by
  rw [sub_eq_add_neg, fluxPairing_add, fluxPairing_neg, sub_eq_add_neg]

theorem outwardFlux_mkCell2 [LinearOrder V] {R : Type*} [CommRing R]
    (ϕ : OrientedSimplex V 1 → R) {a b c : V} (hab : a < b) (hbc : b < c) (sgn : Bool) :
    outwardFlux ϕ (mkCell2 hab hbc, sgn) =
      (if sgn then (1 : R) else -1) *
        (ϕ (mkCell1 hbc, true) - ϕ (mkCell1 (hab.trans hbc), true) + ϕ (mkCell1 hab, true)) := by
  rw [outwardFlux_def, OrientedSimplex.toChain_def, map_smul, fluxPairing_smul,
    simplexBoundary_mkCell2_single, fluxPairing_add, fluxPairing_sub,
    fluxPairing_single, fluxPairing_single, fluxPairing_single]
  ring

theorem outwardFlux_mkCell3 [LinearOrder V] {R : Type*} [CommRing R]
    (ϕ : OrientedSimplex V 2 → R) {a b c d : V}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (sgn : Bool) :
    outwardFlux ϕ (mkCell3 hab hbc hcd, sgn) =
      (if sgn then (1 : R) else -1) *
        (ϕ (mkCell2 hbc hcd, true) - ϕ (mkCell2 (hab.trans hbc) hcd, true) +
          ϕ (mkCell2 hab (hbc.trans hcd), true) - ϕ (mkCell2 hab hbc, true)) := by
  rw [outwardFlux_def, OrientedSimplex.toChain_def, map_smul, fluxPairing_smul,
    simplexBoundary_mkCell3_single, fluxPairing_sub, fluxPairing_add, fluxPairing_sub,
    fluxPairing_single, fluxPairing_single, fluxPairing_single, fluxPairing_single]
  ring

theorem fluxPairing_toChain {R : Type*} [Ring R] {d : ℕ} {ϕ : OrientedSimplex V d → R}
    (hanti : IsAntisymmetricFlux ϕ) (T : OrientedSimplex V d) :
    fluxPairing ϕ (T.toChain R) = ϕ T := by
  rcases T with ⟨c, b⟩
  cases b
  · have hneg : (-single c (1 : R)) = single c (-1 : R) := (single_neg c 1).symm
    rw [OrientedSimplex.toChain_false, hneg, fluxPairing_single, neg_one_mul,
      ← OrientedSimplex.rev_true, hanti]
  · rw [OrientedSimplex.toChain_true, fluxPairing_single, one_mul]

end FluxBasic

section FluxBound

variable {V : Type*} [LinearOrder V]

theorem outwardFlux_rev {R : Type*} [CommRing R] {d : ℕ}
    (ϕ : OrientedSimplex V d → R) (T : OrientedSimplex V (d + 1)) :
    outwardFlux ϕ T.rev = -outwardFlux ϕ T := by
  rw [outwardFlux, OrientedSimplex.toChain_rev, map_neg]
  have hneg : -simplexBoundary V R d (T.toChain R) =
      (-1 : R) • simplexBoundary V R d (T.toChain R) := by simp
  rw [hneg, fluxPairing_smul, outwardFlux]
  ring

theorem IsValidFlux.abs_outwardFlux_le_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {ϕ : OrientedSimplex V d → R}
    (hϕ : IsValidFlux ϕ) (T : OrientedSimplex V (d + 1)) :
    |outwardFlux ϕ T| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, hϕ.2 T⟩
  have hrev := hϕ.2 T.rev
  rw [outwardFlux_rev] at hrev
  linarith

theorem fluxPairing_simplexBoundary_le_l1Norm {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {ϕ : OrientedSimplex V d → R}
    (hϕ : IsValidFlux ϕ) (α : VertexChain V R (d + 1)) :
    fluxPairing ϕ (simplexBoundary V R d α) ≤ l1Norm α := by
  classical
  change fluxPairing ϕ (simplexBoundary V R d α) ≤ ∑ c ∈ α.support, |α c|
  conv_lhs => rw [← Finsupp.sum_single α, Finsupp.sum, map_sum]
  have hlin : ∀ s : Finset (SimplexCell V (d + 1)),
      fluxPairing ϕ (∑ c ∈ s, simplexBoundary V R d (single c (α c))) =
        ∑ c ∈ s, fluxPairing ϕ (simplexBoundary V R d (single c (α c))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [fluxPairing_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, fluxPairing_add, ih, Finset.sum_insert ha]
  rw [hlin]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hsingle : single c (α c) = α c • OrientedSimplex.toChain R (c, true) := by
    rw [OrientedSimplex.toChain_true, smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, fluxPairing_smul]
  have hbound : |outwardFlux ϕ (c, true)| ≤ 1 := hϕ.abs_outwardFlux_le_one (c, true)
  calc α c * outwardFlux ϕ (c, true)
      ≤ |α c * outwardFlux ϕ (c, true)| := le_abs_self _
    _ = |α c| * |outwardFlux ϕ (c, true)| := abs_mul _ _
    _ ≤ |α c| * 1 := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = |α c| := mul_one _

/-- **Lemma 1 (Flux Lower Bound, rational form)**: any valid flux function `ϕ` satisfies
`fluxPairing ϕ κ ≤ V_ℚ(κ)`. -/
theorem flux_lb_lemma_rat [Finite V] {d : ℕ} {κ : VertexChain V ℚ d}
    (hfeas : ∃ α : VertexChain V ℚ (d + 1), IsDecomp ℚ κ α)
    {ϕ : OrientedSimplex V d → ℚ} (hϕ : IsValidFlux ϕ) :
    fluxPairing ϕ κ ≤ volQ κ := by
  obtain ⟨α, _, hopt, _, hvol, _⟩ :=
    @exists_isOptimalQDecomp_of_feasible V (Fintype.ofFinite V) _ d κ hfeas
  rw [hvol, ← hopt.1]
  exact fluxPairing_simplexBoundary_le_l1Norm hϕ α

omit [LinearOrder V] in
private lemma fluxPairing_mapChain_rat_real {d : ℕ} (ϕℚ : OrientedSimplex V d → ℚ)
    (κ : VertexChain V ℚ d) :
    fluxPairing (fun S ↦ (ϕℚ S : ℝ)) (mapChain V (Rat.castHom ℝ) κ) =
      (fluxPairing (R := ℚ) ϕℚ κ : ℝ) := by
  rw [fluxPairing, mapChain_def, Finsupp.sum_mapRange_index (fun _ ↦ zero_mul _),
    fluxPairing, Finsupp.sum, Finsupp.sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

omit [LinearOrder V] in
private lemma fluxPairing_mapChain_int_real {d : ℕ} (ϕℚ : OrientedSimplex V d → ℚ)
    (κ : VertexChain V ℤ d) :
    fluxPairing (fun S ↦ (ϕℚ S : ℝ)) (mapChain V (Int.castRingHom ℝ) κ) =
      (fluxPairing (R := ℚ) ϕℚ (mapChain V (Int.castRingHom ℚ) κ) : ℝ) := by
  rw [fluxPairing, mapChain_def, Finsupp.sum_mapRange_index (fun _ ↦ zero_mul _),
    fluxPairing, mapChain_def, Finsupp.sum_mapRange_index (fun _ ↦ zero_mul _),
    Finsupp.sum, Finsupp.sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

end FluxBound

section FluxLemmas

variable {V : Type*} [Finite V] [LinearOrder V]

/-- **Lemma 1 (Flux Lower Bound, real form, `main.tex` Lemma `flux_lb_lemma`)**: for any
admissible `d`-complex `K` and any valid real-valued flux function `ϕ`, the total outward flux
through the oriented facets of `K` is at most `V_ℚ(K)`. -/
theorem flux_lb_lemma {d : ℕ} (K : AdmissibleComplex V d)
    {ϕ : OrientedSimplex V d → ℝ} (hϕ : IsValidFlux ϕ) :
    fluxPairing ϕ (mapChain V (Int.castRingHom ℝ) K.chain) ≤
      (volQ (mapChain V (Int.castRingHom ℚ) K.chain) : ℝ) := by
  obtain ⟨αℚ, hoptℚ, hvolℚ⟩ := K.exists_isOptimalQDecomp
  have hmap : mapChain V (Int.castRingHom ℝ) K.chain =
      mapChain V (Rat.castHom ℝ) (mapChain V (Int.castRingHom ℚ) K.chain) := by
    ext c
    simp [mapChain_apply]
  have hdecomℝ : IsDecomp ℝ (mapChain V (Int.castRingHom ℝ) K.chain)
      (mapChain V (Rat.castHom ℝ) αℚ) := by
    rw [isDecomp_iff, hmap, ← mapChain_simplexBoundary, hoptℚ.1]
  rw [hvolℚ, ← l1Norm_mapChain_rat_real αℚ, ← hdecomℝ]
  exact fluxPairing_simplexBoundary_le_l1Norm hϕ (mapChain V (Rat.castHom ℝ) αℚ)

/-- **Lemma 2 (Optimal flux function, rational form)**: every admissible `d`-complex admits an
optimal rational flux function attaining `V_ℚ(K)`. -/
theorem exists_optimal_flux_rat {d : ℕ} (K : AdmissibleComplex V d) :
    ∃ ϕ : OrientedSimplex V d → ℚ,
      IsValidFlux ϕ ∧
      fluxPairing ϕ (mapChain V (Int.castRingHom ℚ) K.chain) =
        volQ (mapChain V (Int.castRingHom ℚ) K.chain) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨y, hyOpt, hEq⟩ :=
    @exists_optimal_flux_rat_of_feasible V (Fintype.ofFinite V) _ d _
      (exists_isDecomp_rat_of_admissible K)
  let ϕ : OrientedSimplex V d → ℚ := fun S ↦ y S - y S.rev
  have hanti : IsAntisymmetricFlux ϕ := fun S ↦ by simp [ϕ]
  have hpair : ∀ κ : VertexChain V ℚ d, fluxPairing ϕ κ = lpRhs V ℚ κ ⬝ᵥ y := by
    intro κ
    rw [fluxPairing, lpRhs_def, dotProduct, Fintype.sum_prod_type]
    have hs : κ.sum (fun c a ↦ a * ϕ (c, true)) = ∑ c : SimplexCell V d, κ c * ϕ (c, true) :=
      Finsupp.sum_of_support_subset κ (Finset.subset_univ _) _ (fun _ _ ↦ zero_mul _)
    rw [hs]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [ϕ, Fintype.sum_bool, OrientedSimplex.sign_true, OrientedSimplex.sign_false,
      OrientedSimplex.rev_true, one_mul, neg_mul]
    ring
  refine ⟨ϕ, ⟨hanti, fun T ↦ ?_⟩, ?_⟩
  · rw [outwardFlux, hpair]
    have hle := hyOpt.isDualFeasible.le T
    have hdot : lpRhs V ℚ (simplexBoundary V ℚ d (T.toChain ℚ)) ⬝ᵥ y =
        ((lpMatrix V ℚ d)ᵀ *ᵥ y) T := by
      simp [lpMatrix, lpRhs, Matrix.mulVec, dotProduct, mul_comm]
    rwa [hdot]
  · rw [hpair, ← hEq]

/-- **Lemma 2 (Optimal flux function, real form, `main.tex` Lemma `flux_lemma`)**: every
admissible `d`-complex `K` admits a valid real-valued flux function `ϕ` whose outward flux through
the facets of `K` equals `V_ℚ(K)`. -/
theorem exists_optimal_flux {d : ℕ} (K : AdmissibleComplex V d) :
    ∃ ϕ : OrientedSimplex V d → ℝ,
      IsValidFlux ϕ ∧
      fluxPairing ϕ (mapChain V (Int.castRingHom ℝ) K.chain) =
        (volQ (mapChain V (Int.castRingHom ℚ) K.chain) : ℝ) := by
  obtain ⟨ϕℚ, hvalidℚ, hoptℚ⟩ := exists_optimal_flux_rat K
  let ϕ : OrientedSimplex V d → ℝ := fun S ↦ (ϕℚ S : ℝ)
  refine ⟨ϕ, ⟨fun S ↦ by simp [ϕ, hvalidℚ.1 S], fun T ↦ ?_⟩, ?_⟩
  · have hm : mapChain V (Rat.castHom ℝ) (simplexBoundary V ℚ d (T.toChain ℚ)) =
        simplexBoundary V ℝ d (T.toChain ℝ) := by
      rw [mapChain_simplexBoundary]
      congr 1
      ext c₀
      rcases T with ⟨c', b⟩
      cases b <;> simp [mapChain_apply, Finsupp.single_apply, apply_ite]
    have hout : outwardFlux (R := ℝ) ϕ T = (outwardFlux (R := ℚ) ϕℚ T : ℝ) := by
      rw [outwardFlux, ← hm]
      exact fluxPairing_mapChain_rat_real ϕℚ _
    rw [hout]
    exact_mod_cast hvalidℚ.2 T
  · rw [fluxPairing_mapChain_int_real ϕℚ K.chain, hoptℚ]

/-- **Equality between `V_ℝ(K)` and `V_ℚ(K)`** for every admissible `d`-complex `K`. -/
theorem AdmissibleComplex.volR_eq_volQ {d : ℕ} (K : AdmissibleComplex V d) :
    volR (mapChain V (Int.castRingHom ℝ) K.chain) =
      (volQ (mapChain V (Int.castRingHom ℚ) K.chain) : ℝ) := by
  obtain ⟨αℚ, hoptℚ, hvolℚ⟩ := K.exists_isOptimalQDecomp
  have hmap : mapChain V (Int.castRingHom ℝ) K.chain =
      mapChain V (Rat.castHom ℝ) (mapChain V (Int.castRingHom ℚ) K.chain) := by
    ext c; simp [mapChain_apply]
  have hdecomℝ : IsDecomp ℝ (mapChain V (Int.castRingHom ℝ) K.chain)
      (mapChain V (Rat.castHom ℝ) αℚ) := by
    rw [isDecomp_iff, hmap, ← mapChain_simplexBoundary, hoptℚ.1]
  have hnorm := l1Norm_mapChain_rat_real αℚ
  rw [volR_def, hvolℚ, ← hnorm]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨mapChain V (Rat.castHom ℝ) αℚ, hdecomℝ, rfl⟩
    rintro _ ⟨β, _, rfl⟩
    exact l1Norm_nonneg β
  · refine le_csInf ⟨l1Norm (mapChain V (Rat.castHom ℝ) αℚ), mapChain V (Rat.castHom ℝ) αℚ,
        hdecomℝ, rfl⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    rw [hnorm, ← hvolℚ]
    obtain ⟨ϕ, hϕ, hϕopt⟩ := exists_optimal_flux K
    rw [← hϕopt, ← hβ]
    exact fluxPairing_simplexBoundary_le_l1Norm hϕ β

omit [Finite V] in
private lemma face_pair_lt {a b : V} (hab : a < b) :
    let cw : SimplexCell V 1 :=
      ⟨⟨{a, b}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (insert_nonempty a {b})⟩, Finset.card_pair (ne_of_lt hab)⟩
    cw.face 0 = ⟨⟨{b}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (singleton_nonempty b)⟩, card_singleton b⟩ ∧
      cw.face 1 = ⟨⟨{a}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (singleton_nonempty a)⟩, card_singleton a⟩ := by
  intro cw
  have hmem0 := cw.vertexEmbedding_mem 0
  have hmem1 := cw.vertexEmbedding_mem 1
  have hlt01 := cw.strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide)
  simp only [cw, mem_insert, mem_singleton] at hmem0 hmem1
  have h0 : cw.vertexEmbedding 0 = a := by
    rcases hmem0 with h0a | h0b <;> rcases hmem1 with h1a | h1b
    · exact absurd (h0a.trans h1a.symm) (ne_of_lt hlt01)
    · exact h0a
    · exact absurd hlt01 (not_lt.mpr (h1a ▸ h0b ▸ le_of_lt hab))
    · exact absurd (h0b.trans h1b.symm) (ne_of_lt hlt01)
  have h1 : cw.vertexEmbedding 1 = b := by
    rcases hmem0 with h0a | h0b <;> rcases hmem1 with h1a | h1b
    · exact absurd (h0a.trans h1a.symm) (ne_of_lt hlt01)
    · exact h1b
    · exact absurd hlt01 (not_lt.mpr (h1a ▸ h0b ▸ le_of_lt hab))
    · exact absurd (h0b.trans h1b.symm) (ne_of_lt hlt01)
  refine ⟨?_, ?_⟩
  · apply AbstractSimplicialComplex.RealizationCell.ext
    simp only [cw, AbstractSimplicialComplex.RealizationCell.face_val, h0]
    ext x
    simp only [mem_erase, ne_eq, mem_insert, mem_singleton]
    exact ⟨fun ⟨hxa, h⟩ ↦ h.resolve_left hxa, fun hxb ↦ ⟨hxb ▸ (ne_of_lt hab).symm, Or.inr hxb⟩⟩
  · apply AbstractSimplicialComplex.RealizationCell.ext
    simp only [cw, AbstractSimplicialComplex.RealizationCell.face_val, h1]
    ext x
    simp only [mem_erase, ne_eq, mem_insert, mem_singleton]
    exact ⟨fun ⟨hxb, h⟩ ↦ h.resolve_right hxb, fun hxa ↦ ⟨hxa ▸ ne_of_lt hab, Or.inl hxa⟩⟩

omit [Finite V] in
private lemma boundary_coneChain_boundary_zero (w : V) (T : OrientedSimplex V 1) :
    simplexBoundary V ℚ 0 (coneChain ℚ w 0 (simplexBoundary V ℚ 0 (T.toChain ℚ))) =
      simplexBoundary V ℚ 0 (T.toChain ℚ) := by
  classical
  have hsingle : ∀ c : SimplexCell V 1,
      simplexBoundary V ℚ 0 (coneChain ℚ w 0 (simplexBoundary V ℚ 0 (single c 1))) =
        simplexBoundary V ℚ 0 (single c 1) := by
    intro c
    rw [simplexBoundary_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, map_add, map_neg,
      coneChain_single]
    have hpt : ∀ x : SimplexCell V 0,
        simplexBoundary V ℚ 0 (coneCell ℚ w x) = single x 1 -
          single ⟨⟨{w}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (singleton_nonempty w)⟩,
            card_singleton w⟩ 1 := by
      intro x
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp x.2
      have hx_eq : x = ⟨⟨{v}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
          (singleton_nonempty v)⟩, card_singleton v⟩ := by
        apply AbstractSimplicialComplex.RealizationCell.ext
        exact hv
      subst hx_eq
      by_cases hvw : w = v
      · subst hvw
        have hmem : w ∈ ({w} : Finset V) := mem_singleton_self w
        rw [coneCell_of_mem ℚ w _ hmem, map_zero, sub_self]
      · have hnot : w ∉ ({v} : Finset V) := by simp [hvw]
        rw [coneCell_of_notMem ℚ w _ hnot, map_smul, simplexBoundary_single, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
        by_cases hlt : v < w
        · have hcard : (({v} : Finset V).filter (· < w)).card = 1 := by
            simp [Finset.filter_singleton, hlt]
          rw [hcard, pow_one, neg_one_smul]
          have hpair_eq : insert w ({v} : Finset V) = {v, w} := Finset.pair_comm w v
          have hcell_eq :
              (⟨⟨insert w {v}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
                (insert_nonempty w {v})⟩, by rw [card_insert_of_notMem hnot, card_singleton]⟩ :
                SimplexCell V 1) =
              ⟨⟨{v, w}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
                (insert_nonempty v {w})⟩, Finset.card_pair (ne_of_lt hlt)⟩ := by
            apply AbstractSimplicialComplex.RealizationCell.ext
            exact hpair_eq
          rw [hcell_eq, (face_pair_lt hlt).1, (face_pair_lt hlt).2]
          abel
        · have hwlt : w < v := lt_of_le_of_ne (not_lt.mp hlt) hvw
          have hcard : (({v} : Finset V).filter (· < w)).card = 0 := by
            refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y hy ↦ ?_)
            simp only [mem_singleton] at hy
            subst hy
            exact hlt
          rw [hcard, pow_zero, one_smul]
          have hcell_eq :
              (⟨⟨insert w {v}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
                (insert_nonempty w {v})⟩, by rw [card_insert_of_notMem hnot, card_singleton]⟩ :
                SimplexCell V 1) =
              ⟨⟨{w, v}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
                (insert_nonempty w {v})⟩, Finset.card_pair hvw⟩ := by
            apply AbstractSimplicialComplex.RealizationCell.ext
            rfl
          rw [hcell_eq, (face_pair_lt hwlt).1, (face_pair_lt hwlt).2]
          abel
    rw [hpt (c.face 0), hpt (c.face 1)]
    abel
  rcases T with ⟨c, b⟩
  cases b
  · rw [OrientedSimplex.toChain_false, map_neg, map_neg, map_neg, hsingle]
  · rw [OrientedSimplex.toChain_true, hsingle]

/-- **Lemma 3 (Optimal flux function centered at `w`, rational form)**: for every admissible
`d`-complex `K` and every vertex `w : V`, there exists a valid rational flux function `ϕ`
attaining `V_ℚ(K)` such that `ϕ T ∈ [-1, 1]` for all `T` and `ϕ T = 0` whenever `w ∈ T`. -/
theorem exists_optimal_flux_centered_rat {d : ℕ} (K : AdmissibleComplex V d) (w : V) :
    ∃ ϕ : OrientedSimplex V d → ℚ,
      IsValidFlux ϕ ∧
      fluxPairing ϕ (mapChain V (Int.castRingHom ℚ) K.chain) =
        volQ (mapChain V (Int.castRingHom ℚ) K.chain) ∧
      (∀ T : OrientedSimplex V d, ϕ T ∈ Set.Icc (-1 : ℚ) 1) ∧
      (∀ T : OrientedSimplex V d, w ∈ T.1.1.1 → ϕ T = 0) := by
  classical
  obtain ⟨ϕ₀, hvalid₀, hopt₀⟩ := exists_optimal_flux_rat K
  let ϕ : OrientedSimplex V d → ℚ := fun T ↦
    fluxPairing ϕ₀ (simplexBoundary V ℚ d (coneChain ℚ w d (T.toChain ℚ)))
  have hanti : IsAntisymmetricFlux ϕ := fun T ↦ by
    simp only [ϕ, OrientedSimplex.toChain_rev, map_neg]
    have hneg : -simplexBoundary V ℚ d (coneChain ℚ w d (T.toChain ℚ)) =
        (-1 : ℚ) • simplexBoundary V ℚ d (coneChain ℚ w d (T.toChain ℚ)) := by simp
    rw [hneg, fluxPairing_smul]
    ring
  have hlin_pair : ∀ κ : VertexChain V ℚ d,
      fluxPairing ϕ κ = fluxPairing ϕ₀ (simplexBoundary V ℚ d (coneChain ℚ w d κ)) := by
    intro κ
    rw [fluxPairing, ← Finsupp.sum_single κ]
    have h1 : ((Finsupp.sum κ single).sum fun c a ↦ a * ϕ (c, true)) =
        ∑ c ∈ κ.support, κ c * ϕ (c, true) := by
      rw [Finsupp.sum_single κ]
      rfl
    rw [h1, Finsupp.sum, map_sum, map_sum]
    have h2 : ∀ s : Finset (SimplexCell V d),
        fluxPairing ϕ₀ (∑ c ∈ s, simplexBoundary V ℚ d (coneChain ℚ w d (single c (κ c)))) =
          ∑ c ∈ s, fluxPairing ϕ₀ (simplexBoundary V ℚ d (coneChain ℚ w d (single c (κ c)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [fluxPairing_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, fluxPairing_add, ih, Finset.sum_insert ha]
    rw [h2]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsingle : single c (κ c) =
        κ c • OrientedSimplex.toChain ℚ ((c, true) : OrientedSimplex V d) := by
      rw [OrientedSimplex.toChain_true, smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, map_smul, fluxPairing_smul]
  have hvanish : ∀ T : OrientedSimplex V d, w ∈ T.1.1.1 → ϕ T = 0 := by
    intro T hw
    rcases T with ⟨c, b⟩
    cases b
    · dsimp [ϕ]
      rw [OrientedSimplex.toChain_false, map_neg, coneChain_single, coneCell_of_mem ℚ w c hw,
        smul_zero, neg_zero, map_zero]
      exact fluxPairing_zero ϕ₀
    · dsimp [ϕ]
      rw [OrientedSimplex.toChain_true, coneChain_single, coneCell_of_mem ℚ w c hw,
        smul_zero, map_zero]
      exact fluxPairing_zero ϕ₀
  have hbox : ∀ T : OrientedSimplex V d, ϕ T ∈ Set.Icc (-1 : ℚ) 1 := by
    intro T
    by_cases hw : w ∈ T.1.1.1
    · rw [hvanish T hw]
      exact ⟨by norm_num, by norm_num⟩
    · let cw : SimplexCell V (d + 1) :=
        ⟨⟨insert w T.1.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
          (insert_nonempty w T.1.1.1)⟩, by rw [card_insert_of_notMem hw, T.1.2]⟩
      let sgn : Bool := decide (Even ((T.1.1.1.filter (· < w)).card)) != !T.2
      have hcone : coneChain ℚ w d (T.toChain ℚ) =
          OrientedSimplex.toChain ℚ ((cw, sgn) : OrientedSimplex V (d + 1)) := by
        rcases T with ⟨c, b⟩
        cases b
        · simp only [OrientedSimplex.toChain_false, map_neg, coneChain_single,
            coneCell_of_notMem ℚ w c hw, sgn, cw]
          by_cases hev : Even ((c.1.1.filter (· < w)).card)
          · simp [hev, Even.neg_one_pow hev]
          · have hodd : Odd ((c.1.1.filter (· < w)).card) := Nat.not_even_iff_odd.mp hev
            simp [hev, Odd.neg_one_pow hodd]
        · simp only [OrientedSimplex.toChain_true, coneChain_single,
            coneCell_of_notMem ℚ w c hw, sgn, cw]
          by_cases hev : Even ((c.1.1.filter (· < w)).card)
          · simp [hev, Even.neg_one_pow hev]
          · have hodd : Odd ((c.1.1.filter (· < w)).card) := Nat.not_even_iff_odd.mp hev
            simp [hev, Odd.neg_one_pow hodd]
      have hϕ_eq : ϕ T = outwardFlux ϕ₀ (cw, sgn) := by
        rw [outwardFlux, ← hcone]
      rw [hϕ_eq]
      exact abs_le.mp (hvalid₀.abs_outwardFlux_le_one (cw, sgn))
  refine ⟨ϕ, ⟨hanti, fun T ↦ ?_⟩, ?_, hbox, hvanish⟩
  · rw [outwardFlux, hlin_pair]
    cases d with
    | zero =>
      rw [boundary_coneChain_boundary_zero w T]
      exact hvalid₀.2 T
    | succ m =>
      have hhom := boundary_coneChain_add_coneChain_boundary ℚ w m
        (simplexBoundary V ℚ (m + 1) (T.toChain ℚ))
      rw [simplexBoundary_simplexBoundary, map_zero, add_zero] at hhom
      rw [hhom]
      exact hvalid₀.2 T
  · rw [hlin_pair]
    cases d with
    | zero => exact absurd K.one_le_dim (by omega)
    | succ m =>
      have hbd0 : simplexBoundary V ℚ m (mapChain V (Int.castRingHom ℚ) K.chain) = 0 := by
        rw [← mapChain_simplexBoundary]
        have hk0 : simplexBoundary V ℤ m K.chain = 0 := K.simplexBoundary_chain
        rw [hk0, mapChain_zero]
      have hhom := boundary_coneChain_add_coneChain_boundary ℚ w m
        (mapChain V (Int.castRingHom ℚ) K.chain)
      rw [hbd0, map_zero, add_zero] at hhom
      rw [hhom, hopt₀]

/-- **Section 5 (`main.tex` line 206)**: predicate that a real-valued flux function `ϕ` on
oriented `d`-simplices is an *optimal flux function* for `K`. -/
def IsOptimalFlux {d : ℕ} (K : AdmissibleComplex V d)
    (ϕ : OrientedSimplex V d → ℝ) : Prop :=
  IsValidFlux ϕ ∧
    fluxPairing ϕ (mapChain V (Int.castRingHom ℝ) K.chain) =
      (volQ (mapChain V (Int.castRingHom ℚ) K.chain) : ℝ)

omit [Finite V] in
@[simp, grind =]
theorem isOptimalFlux_iff {d : ℕ} {K : AdmissibleComplex V d}
    {ϕ : OrientedSimplex V d → ℝ} :
    IsOptimalFlux K ϕ ↔
      IsValidFlux ϕ ∧
        fluxPairing ϕ (mapChain V (Int.castRingHom ℝ) K.chain) =
          (volQ (mapChain V (Int.castRingHom ℚ) K.chain) : ℝ) := Iff.rfl

/-- **Section 5 (`main.tex` line 224)**: predicate that a real-valued flux function `ϕ` on
oriented `d`-simplices is an *optimal flux function for `K` centered at `w`*. -/
def IsOptimalFluxCentered {d : ℕ} (K : AdmissibleComplex V d) (w : V)
    (ϕ : OrientedSimplex V d → ℝ) : Prop :=
  IsOptimalFlux K ϕ ∧
    (∀ T : OrientedSimplex V d, ϕ T ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ T : OrientedSimplex V d, w ∈ T.1.1.1 → ϕ T = 0)

omit [Finite V] in
@[simp, grind =]
theorem isOptimalFluxCentered_iff {d : ℕ} {K : AdmissibleComplex V d} {w : V}
    {ϕ : OrientedSimplex V d → ℝ} :
    IsOptimalFluxCentered K w ϕ ↔
      IsOptimalFlux K ϕ ∧
        (∀ T : OrientedSimplex V d, ϕ T ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ T : OrientedSimplex V d, w ∈ T.1.1.1 → ϕ T = 0) := Iff.rfl

/-- **Lemma 3 (Optimal flux function centered at `w`, real form, `main.tex` Lemma
`flux_lemma_strong`)**: for every admissible `d`-complex `K` and every vertex `w : V`, there
exists a valid real-valued flux function `ϕ` attaining `V_ℚ(K)` such that `ϕ T ∈ [-1, 1]` for all
`T` and `ϕ T = 0` whenever `w ∈ T`. -/
theorem exists_optimal_flux_centered {d : ℕ} (K : AdmissibleComplex V d) (w : V) :
    ∃ ϕ : OrientedSimplex V d → ℝ,
      IsValidFlux ϕ ∧
      fluxPairing ϕ (mapChain V (Int.castRingHom ℝ) K.chain) =
        (volQ (mapChain V (Int.castRingHom ℚ) K.chain) : ℝ) ∧
      (∀ T : OrientedSimplex V d, ϕ T ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ T : OrientedSimplex V d, w ∈ T.1.1.1 → ϕ T = 0) := by
  obtain ⟨ϕℚ, hvalidℚ, hoptℚ, hboxℚ, hvanishℚ⟩ := exists_optimal_flux_centered_rat K w
  let ϕ : OrientedSimplex V d → ℝ := fun T ↦ (ϕℚ T : ℝ)
  refine ⟨ϕ, ⟨fun T ↦ by simp [ϕ, hvalidℚ.1 T], fun T ↦ ?_⟩, ?_, fun T ↦ ?_, fun T hw ↦ ?_⟩
  · have hm : mapChain V (Rat.castHom ℝ) (simplexBoundary V ℚ d (T.toChain ℚ)) =
        simplexBoundary V ℝ d (T.toChain ℝ) := by
      rw [mapChain_simplexBoundary]
      congr 1
      ext c₀
      rcases T with ⟨c', b⟩
      cases b <;> simp [mapChain_apply, Finsupp.single_apply, apply_ite]
    have hout : outwardFlux (R := ℝ) ϕ T = (outwardFlux (R := ℚ) ϕℚ T : ℝ) := by
      rw [outwardFlux, ← hm]
      exact fluxPairing_mapChain_rat_real ϕℚ _
    rw [hout]
    exact_mod_cast hvalidℚ.2 T
  · rw [fluxPairing_mapChain_int_real ϕℚ K.chain, hoptℚ]
  · obtain ⟨hlo, hhi⟩ := hboxℚ T
    dsimp [ϕ]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · simp [ϕ, hvanishℚ T hw]

end FluxLemmas

end Papers.arxiv_2404_01279
