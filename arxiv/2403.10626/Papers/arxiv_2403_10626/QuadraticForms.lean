module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmet I. Seven and İbrahim Ünal,
"Congruence invariants of matrix mutation", arXiv:2403.10626 (v2),
https://arxiv.org/abs/2403.10626 (DOI: https://doi.org/10.1016/j.jpaa.2025.107920).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2403.10626/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Papers.arxiv_2403_10626.Basic

/-!
# Associated Bilinear Forms, $\mathbb{F}_2$-Quadratic Forms, and Modulo-2 Subspaces

This module develops the integer bilinear form `intBilin`, the modulo-$2$ reduction projection
`mod2Proj`, the $\mathbb{F}_2$-bilinear form `mod2Bilin`, the associated quadratic form
`assocQuadForm` (built via the shared constructor `diagQuadForm`), and the filtration of subspaces
`subspaceV000Bar ≤ subspaceV00Bar ≤ subspaceV0Bar` for Seven and Ünal (`arXiv:2403.10626v2`).

## Main declarations

- `Papers.«arxiv-2403.10626».intBilin`, `Papers.«arxiv-2403.10626».mod2Proj`,
  `Papers.«arxiv-2403.10626».mod2Bilin`, `Papers.«arxiv-2403.10626».diagQuadForm`,
  `Papers.«arxiv-2403.10626».assocQuadForm`
- `Papers.«arxiv-2403.10626».submoduleV0`, `Papers.«arxiv-2403.10626».submoduleV00`,
  `Papers.«arxiv-2403.10626».submoduleV000`
- `Papers.«arxiv-2403.10626».subspaceV0Bar`, `Papers.«arxiv-2403.10626».subspaceV00Bar`,
  `Papers.«arxiv-2403.10626».subspaceV000Bar`
- `Papers.«arxiv-2403.10626».subspaceV0BarAddEquiv`,
  `Papers.«arxiv-2403.10626».subspaceV00BarAddEquiv`,
  `Papers.«arxiv-2403.10626».subspaceV000BarAddEquiv`
- `Papers.«arxiv-2403.10626».IsMod4Congruent.equivalent_assocQuadForm`,
  `Papers.«arxiv-2403.10626».IsMod4Congruent.finrank_subspaceV0Bar_eq`,
  `Papers.«arxiv-2403.10626».IsMod4Congruent.finrank_subspaceV00Bar_eq`,
  `Papers.«arxiv-2403.10626».IsMod4Congruent.finrank_subspaceV000Bar_eq`

## Source correspondence

- `eq:V000`, `lem:q-congruence`: Section 1 of `arXiv:2403.10626v2`.
-/

@[expose] public section

open Matrix
open scoped Matrix Pointwise

namespace Papers.arxiv_2403_10626

section QuadFormsAndSubspaces

/-- The symmetric integer bilinear form `(v, w) = vᵀ A w` on `Fin n → ℤ`. -/
def intBilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : LinearMap.BilinForm ℤ (Fin n → ℤ) :=
  Matrix.toBilin' A

theorem intBilin_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    intBilin A = Matrix.toBilin' A := rfl

@[simp, grind =]
theorem intBilin_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    intBilin A v w = v ⬝ᵥ A *ᵥ w :=
  Matrix.toBilin'_apply' A v w

/-- Sum-indexed formula for `intBilin A v w`. -/
theorem intBilin_apply_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    intBilin A v w = ∑ i : Fin n, ∑ j : Fin n, v i * A i j * w j :=
  Matrix.toBilin'_apply A v w

/-- Congruence identity `(Pᵀ A P)(v, w) = A(Pv, Pw)` for `intBilin`. -/
theorem intBilin_congr {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    intBilin (Pᵀ * A * P) v w = intBilin A (P *ᵥ v) (P *ᵥ w) := by
  simp only [intBilin_apply, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `intBilin A` is symmetric whenever `A` is symmetric. -/
theorem isSymm_intBilin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) :
    (intBilin A).IsSymm :=
  (Matrix.isSymm_toBilin'_iff_isSymm (M := A)).mpr hA

/-- For an even-diagonal symmetric matrix `A`, `intBilin A v v` is even for all `v : Fin n → ℤ`.
-/
theorem even_intBilin_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    (v : Fin n → ℤ) : Even (intBilin A v v) := by
  rw [intBilin_apply_sum, symm_quad_sum_eq_upper hA.isSymm v]
  refine Even.add ?_ (even_two_mul _)
  exact even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ ↦
    dvd_mul_of_dvd_left (even_iff_two_dvd.mp (hA.even_diag i)) _)

/-- Exact division-by-2 formula for `intBilin A v v` when `A` is even-diagonal symmetric. -/
theorem intBilin_self_div_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    (v : Fin n → ℤ) :
    intBilin A v v / 2 =
      ∑ i : Fin n, (A i i / 2) * v i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, A i j * (v i * v j) := by
  have hdiv : ∀ i : Fin n, 2 * (A i i / 2) = A i i := fun i ↦
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (hA.even_diag i))
  have hsum : intBilin A v v =
      2 * (∑ i : Fin n, (A i i / 2) * v i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, A i j * (v i * v j)) := by
    rw [intBilin_apply_sum, symm_quad_sum_eq_upper hA.isSymm v, mul_add, Finset.mul_sum]
    have hfirst : ∑ i : Fin n, A i i * v i ^ 2 =
        2 * ∑ i : Fin n, (A i i / 2) * v i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, hdiv i]
    rw [hfirst]
  rw [hsum]
  exact Int.mul_ediv_cancel_left _ (by decide)

/-- Quotient projection `ℤ^n →ₗ[ℤ] (ℤ/2ℤ)^n` reducing each coordinate modulo `2`. -/
def mod2Proj (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod 2) where
  toFun v i := (v i : ZMod 2)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

theorem mod2Proj_def (n : ℕ) :
    mod2Proj n =
      { toFun := fun v i ↦ (v i : ZMod 2)
        map_add' := fun v w ↦ by ext i; simp
        map_smul' := fun c v ↦ by ext i; simp } := rfl

@[simp, grind =]
theorem mod2Proj_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : mod2Proj n v i = (v i : ZMod 2) :=
  rfl

@[simp]
theorem mod2Proj_single {n : ℕ} (i : Fin n) (c : ℤ) :
    mod2Proj n (Pi.single i c) = Pi.single i (c : ZMod 2) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- `mod2Proj n` is surjective onto `Fin n → ZMod 2`. -/
theorem mod2Proj_surjective (n : ℕ) : Function.Surjective (mod2Proj n) := fun u ↦ by
  refine ⟨fun i ↦ ((u i).val : ℤ), ?_⟩
  ext i; simp

/-- The kernel of `mod2Proj n` is `2 • ⊤ : Submodule ℤ (Fin n → ℤ)`. -/
theorem ker_mod2Proj (n : ℕ) : LinearMap.ker (mod2Proj n) = (2 : ℤ) • ⊤ := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
    true_and]
  constructor
  · intro hv
    have heven : ∀ i : Fin n, (2 : ℤ) ∣ v i := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mp (congr_fun hv i)
    refine ⟨fun i ↦ v i / 2, ?_⟩
    ext i; simp [Int.mul_ediv_cancel' (heven i)]
  · rintro ⟨w, rfl⟩
    ext i
    simp only [mod2Proj_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * w i) 2).mpr ⟨w i, rfl⟩

/-- Membership in `(2 : ℤ) • ⊤` characterized coordinatewise by evenness. -/
theorem mem_two_smul_top_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) ↔ ∀ i : Fin n, Even (v i) := by
  rw [← ker_mod2Proj n, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simpa only [mod2Proj_apply, Pi.zero_apply] using ZMod.intCast_eq_zero_iff_even

/-- The `ZMod 2`-bilinear form on `Fin n → ZMod 2` induced by `mod2Map A`. -/
def mod2Bilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  Matrix.toBilin' (mod2Map A)

theorem mod2Bilin_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    mod2Bilin A = Matrix.toBilin' (mod2Map A) := rfl

@[simp, grind =]
theorem mod2Bilin_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (u w : Fin n → ZMod 2) :
    mod2Bilin A u w = u ⬝ᵥ mod2Map A *ᵥ w :=
  Matrix.toBilin'_apply' (mod2Map A) u w

/-- Sum-indexed formula for `mod2Bilin A u w`. -/
theorem mod2Bilin_apply_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (u w : Fin n → ZMod 2) :
    mod2Bilin A u w = ∑ i : Fin n, ∑ j : Fin n, u i * (A i j : ZMod 2) * w j :=
  Matrix.toBilin'_apply (mod2Map A) u w

/-- `mod2Bilin A` evaluates the modulo-`2` reduction of `intBilin A` on integer lifts. -/
theorem mod2Bilin_mod2Proj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    mod2Bilin A (mod2Proj n v) (mod2Proj n w) = (intBilin A v w : ZMod 2) := by
  simp only [mod2Bilin_apply_sum, intBilin_apply_sum, mod2Proj_apply, Int.cast_sum,
    Int.cast_mul]

/-- `mod2Bilin A` is symmetric when `A` is symmetric. -/
theorem isSymm_mod2Bilin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) :
    (mod2Bilin A).IsSymm := by
  refine (Matrix.isSymm_toBilin'_iff_isSymm (M := mod2Map A)).mpr ?_
  rw [IsSymm, ← mod2Map_transpose, hA.eq]

/-- `mod2Bilin A` is alternating whenever `A` is symmetric with even diagonal. -/
theorem isAlt_mod2Bilin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A) :
    (mod2Bilin A).IsAlt := by
  intro u
  obtain ⟨v, rfl⟩ := mod2Proj_surjective n u
  rw [mod2Bilin_mod2Proj]
  exact ZMod.intCast_eq_zero_iff_even.mpr (even_intBilin_self hA v)

/-- Congruence identity for `mod2Bilin`. -/
theorem mod2Bilin_congr {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ) (u w : Fin n → ZMod 2) :
    mod2Bilin (Pᵀ * A * P) u w = mod2Bilin A (mod2Map P *ᵥ u) (mod2Map P *ᵥ w) := by
  simp only [mod2Bilin_apply, mod2Map_mul, mod2Map_transpose, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

/-- Helper verifying `(mod2Proj n v)` and `mod2Map P *ᵥ mod2Proj n v`. -/
@[simp]
theorem mod2Proj_mulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    mod2Proj n (P *ᵥ v) = mod2Map P *ᵥ mod2Proj n v := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Congruence action of `Pᵀ * A * P` on `mod2Bilin`:
`mod2Bilin (Pᵀ * A * P) = (mod2Bilin A).comp (mod2Map P).toLin' (mod2Map P).toLin'`. -/
theorem mod2Bilin_congr_matrix {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℤ) :
    mod2Bilin (Pᵀ * A * P) =
      (mod2Bilin A).comp (Matrix.toLin' (mod2Map P)) (Matrix.toLin' (mod2Map P)) := by
  rw [mod2Bilin_def, mod2Bilin_def, mod2Map_mul, mod2Map_mul, mod2Map_transpose,
    Matrix.toBilin'_comp]

/-- Explicit `ZMod 2`-quadratic function with diagonal coefficients `d` and strictly upper
bilinear coefficients given by `M` modulo `2`. -/
def diagQuadFormFun {n : ℕ} (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, d i * u i ^ 2 + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * (u i * u j)

theorem diagQuadFormFun_def {n : ℕ} (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ZMod 2) :
    diagQuadFormFun d M u =
      ∑ i : Fin n, d i * u i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * (u i * u j) := rfl

private theorem diagQuadFormFun_polar {n : ℕ} (d : Fin n → ZMod 2) {M : Matrix (Fin n) (Fin n) ℤ}
    (hMsym : (mod2Map M).IsSymm) (hMdiag : ∀ i : Fin n, (M i i : ZMod 2) = 0)
    (u w : Fin n → ZMod 2) :
    diagQuadFormFun d M (u + w) - diagQuadFormFun d M u - diagQuadFormFun d M w =
      mod2Bilin M u w := by
  have hterm : ∀ x y : ZMod 2, (x + y) ^ 2 - x ^ 2 - y ^ 2 = 0 := by decide
  have hsq : ∀ i : Fin n, d i * (u i + w i) ^ 2 - d i * u i ^ 2 - d i * w i ^ 2 = 0 := fun i ↦ by
    rw [← mul_sub, ← mul_sub, hterm, mul_zero]
  have hdiag0 : (∑ i : Fin n, d i * (u i + w i) ^ 2) - (∑ i : Fin n, d i * u i ^ 2) -
      (∑ i : Fin n, d i * w i ^ 2) = 0 := by
    simp only [← Finset.sum_sub_distrib, hsq, Finset.sum_const_zero]
  have hcross : ∀ i j : Fin n,
      (M i j : ZMod 2) * ((u i + w i) * (u j + w j)) -
        (M i j : ZMod 2) * (u i * u j) - (M i j : ZMod 2) * (w i * w j) =
      u i * (M i j : ZMod 2) * w j + w i * (M i j : ZMod 2) * u j := fun i j ↦ by ring
  have hupper :
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * ((u i + w i) * (u j + w j))) -
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * (u i * u j)) -
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * (w i * w j)) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        (u i * (M i j : ZMod 2) * w j + w i * (M i j : ZMod 2) * u j) := by
    simp only [← Finset.sum_sub_distrib, hcross]
  have hsymm : ∀ i j : Fin n, (M j i : ZMod 2) = (M i j : ZMod 2) := fun i j ↦ by
    have h := congr_arg (fun K : Matrix (Fin n) (Fin n) (ZMod 2) ↦ K j i) hMsym.eq
    simpa [mod2Map_apply] using h.symm
  have hsplit : ∀ i : Fin n, ∑ j : Fin n, u i * (M i j : ZMod 2) * w j =
      ∑ j ∈ Finset.Ioi i, u i * (M i j : ZMod 2) * w j +
        ∑ j ∈ Finset.Iio i, u i * (M i j : ZMod 2) * w j := fun i ↦ by
    have huniv : (Finset.univ : Finset (Fin n)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio, true_iff]; omega
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_Ioi_Iio i),
      hMdiag i, mul_zero, zero_mul, zero_add]
  have hswap : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, u i * (M i j : ZMod 2) * w j =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, w i * (M i j : ZMod 2) * u j := by
    have h1 : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, u i * (M i j : ZMod 2) * w j =
        ∑ i : Fin n, ∑ j : Fin n, if j < i then u i * (M i j : ZMod 2) * w j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun i _ ↦ ?_
    rw [hsymm i j]; ring
  have hcalc : diagQuadFormFun d M (u + w) - diagQuadFormFun d M u - diagQuadFormFun d M w =
      ((∑ i : Fin n, d i * (u i + w i) ^ 2) - (∑ i : Fin n, d i * u i ^ 2) -
        (∑ i : Fin n, d i * w i ^ 2)) +
      ((∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * ((u i + w i) * (u j + w j))) -
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * (u i * u j)) -
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * (w i * w j))) := by
    simp only [diagQuadFormFun, Pi.add_apply]; ring
  rw [hcalc, hdiag0, hupper, zero_add, mod2Bilin_apply_sum]
  simp_rw [hsplit, Finset.sum_add_distrib, hswap]

/-- `ZMod 2`-valued quadratic form built from diagonal coefficients `d` and an integer matrix `M`
whose modulo-`2` reduction is alternating (symmetric with zero diagonal mod `2`). -/
def diagQuadForm {n : ℕ} (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) ℤ)
    (hMsym : (mod2Map M).IsSymm) (hMdiag : ∀ i : Fin n, (M i i : ZMod 2) = 0) :
    QuadraticForm (ZMod 2) (Fin n → ZMod 2) :=
  QuadraticMap.ofPolar
    (diagQuadFormFun d M)
    (fun a u ↦ by
      simp only [diagQuadFormFun, Pi.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring)
    (fun u u' w ↦ by
      change diagQuadFormFun d M (u + u' + w) - diagQuadFormFun d M (u + u') -
          diagQuadFormFun d M w =
        (diagQuadFormFun d M (u + w) - diagQuadFormFun d M u - diagQuadFormFun d M w) +
          (diagQuadFormFun d M (u' + w) - diagQuadFormFun d M u' - diagQuadFormFun d M w)
      rw [diagQuadFormFun_polar d hMsym hMdiag (u + u') w,
        diagQuadFormFun_polar d hMsym hMdiag u w,
        diagQuadFormFun_polar d hMsym hMdiag u' w, LinearMap.map_add, LinearMap.add_apply])
    (fun a u w ↦ by
      change diagQuadFormFun d M (a • u + w) - diagQuadFormFun d M (a • u) -
          diagQuadFormFun d M w =
        a • (diagQuadFormFun d M (u + w) - diagQuadFormFun d M u - diagQuadFormFun d M w)
      rw [diagQuadFormFun_polar d hMsym hMdiag (a • u) w,
        diagQuadFormFun_polar d hMsym hMdiag u w, LinearMap.map_smul, LinearMap.smul_apply])

theorem diagQuadForm_def {n : ℕ} (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) ℤ)
    (hMsym : (mod2Map M).IsSymm) (hMdiag : ∀ i : Fin n, (M i i : ZMod 2) = 0)
    (u : Fin n → ZMod 2) :
    diagQuadForm d M hMsym hMdiag u =
      ∑ i : Fin n, d i * u i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * (u i * u j) := rfl

@[simp, grind =]
theorem diagQuadForm_apply {n : ℕ} (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) ℤ)
    (hMsym : (mod2Map M).IsSymm) (hMdiag : ∀ i : Fin n, (M i i : ZMod 2) = 0)
    (u : Fin n → ZMod 2) :
    diagQuadForm d M hMsym hMdiag u =
      ∑ i : Fin n, d i * u i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (M i j : ZMod 2) * (u i * u j) := rfl

/-- The polar bilinear form of `diagQuadForm d M hMsym hMdiag` is `mod2Bilin M`. -/
@[simp]
theorem polarBilin_diagQuadForm {n : ℕ} (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) ℤ)
    (hMsym : (mod2Map M).IsSymm) (hMdiag : ∀ i : Fin n, (M i i : ZMod 2) = 0) :
    (diagQuadForm d M hMsym hMdiag).polarBilin = mod2Bilin M :=
  LinearMap.ext₂ fun u w ↦ diagQuadFormFun_polar d hMsym hMdiag u w

/-- `diagQuadForm` evaluates to `d i` on the standard basis vector `Pi.single i 1`. -/
theorem diagQuadForm_single_one {n : ℕ} (d : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) ℤ)
    (hMsym : (mod2Map M).IsSymm) (hMdiag : ∀ i : Fin n, (M i i : ZMod 2) = 0) (i : Fin n) :
    diagQuadForm d M hMsym hMdiag (Pi.single i (1 : ZMod 2)) = d i := by
  rw [diagQuadForm_apply]
  have h1 :
      (∑ k : Fin n, d k * ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) k) ^ 2) = d i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : ∑ k : Fin n, ∑ j ∈ Finset.Ioi k,
      (M k j : ZMod 2) *
        ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) k *
          (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hkj : k ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    by_cases hk : k = i
    · subst hk; simp [hkj.symm]
    · simp [hk]
  rw [h1, h2, add_zero]

/-- Symmetric modulo-`2` property of an even-diagonal symmetric integer matrix. -/
theorem isSymm_mod2Map_of_isEvenDiagSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) : (mod2Map A).IsSymm := by
  rw [IsSymm, ← mod2Map_transpose, hA.isSymm.eq]

/-- Diagonal entries of an even-diagonal symmetric integer matrix vanish modulo `2`. -/
theorem diag_mod2_eq_zero_of_isEvenDiagSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (i : Fin n) : (A i i : ZMod 2) = 0 :=
  ZMod.intCast_eq_zero_iff_even.mpr (hA.even_diag i)

/-- The `ZMod 2`-valued quadratic form `q_A` on `Fin n → ZMod 2` associated to an even-diagonal
symmetric integer matrix `A`, given explicitly by
`q_A(u) = ∑ i, (A i i / 2 : ZMod 2) * (u i)^2 + ∑ i, ∑ j > i, (A i j : ZMod 2) * (u i * u j)`. -/
def assocQuadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsEvenDiagSymm A) :
    QuadraticForm (ZMod 2) (Fin n → ZMod 2) :=
  diagQuadForm (fun i ↦ ((A i i / 2 : ℤ) : ZMod 2)) A
    (isSymm_mod2Map_of_isEvenDiagSymm hA) (diag_mod2_eq_zero_of_isEvenDiagSymm hA)

theorem assocQuadForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsEvenDiagSymm A)
    (u : Fin n → ZMod 2) :
    assocQuadForm A hA u =
      ∑ i : Fin n, ((A i i / 2 : ℤ) : ZMod 2) * (u i) ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (A i j : ZMod 2) * (u i * u j) := rfl

@[simp, grind =]
theorem assocQuadForm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsEvenDiagSymm A)
    (u : Fin n → ZMod 2) :
    assocQuadForm A hA u =
      ∑ i : Fin n, ((A i i / 2 : ℤ) : ZMod 2) * (u i) ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (A i j : ZMod 2) * (u i * u j) := rfl

/-- The polar bilinear form of `assocQuadForm A hA` is `mod2Bilin A`. -/
@[simp]
theorem polarBilin_assocQuadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsEvenDiagSymm A) :
    (assocQuadForm A hA).polarBilin = mod2Bilin A :=
  polarBilin_diagQuadForm _ A _ _

/-- `assocQuadForm A hA` on standard basis vector `Pi.single i 1` equals `(A i i / 2 : ZMod 2)`.
-/
theorem assocQuadForm_single_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsEvenDiagSymm A)
    (i : Fin n) :
    assocQuadForm A hA (Pi.single i (1 : ZMod 2)) = ((A i i / 2 : ℤ) : ZMod 2) :=
  diagQuadForm_single_one _ A _ _ i

/-- On an integer lift `v : Fin n → ℤ`, `assocQuadForm A hA (mod2Proj n v)` equals
`(intBilin A v v / 2 : ZMod 2)`. -/
theorem assocQuadForm_mod2Proj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    (v : Fin n → ℤ) :
    assocQuadForm A hA (mod2Proj n v) = ((intBilin A v v / 2 : ℤ) : ZMod 2) := by
  rw [intBilin_self_div_two hA v, assocQuadForm_apply]
  push_cast
  simp only [mod2Proj_apply]

/-- Equality modulo `4` of two even-diagonal symmetric integer matrices implies equality of their
associated quadratic forms over `ZMod 2`. -/
theorem assocQuadForm_eq_of_mod4Map_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (heq : mod4Map A = mod4Map A') :
    assocQuadForm A hA = assocQuadForm A' hA' := by
  ext u
  obtain ⟨v, rfl⟩ := mod2Proj_surjective n u
  rw [assocQuadForm_mod2Proj hA v, assocQuadForm_mod2Proj hA' v]
  have h4 : (intBilin A v v : ZMod 4) = (intBilin A' v v : ZMod 4) := by
    simp only [intBilin_apply_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : (A i j : ZMod 4) = (A' i j : ZMod 4) := by
      simpa only [mod4Map_apply] using congr_fun (congr_fun heq i) j
    rw [hij]
  have hdvd4 : (4 : ℤ) ∣ intBilin A v v - intBilin A' v v :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by push_cast; exact sub_eq_zero.mpr h4)
  rcases hdvd4 with ⟨k, hk⟩
  have h2a : 2 * (intBilin A v v / 2) = intBilin A v v :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (even_intBilin_self hA v))
  have h2b : 2 * (intBilin A' v v / 2) = intBilin A' v v :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (even_intBilin_self hA' v))
  have hdvd2 : (2 : ℤ) ∣ intBilin A v v / 2 - intBilin A' v v / 2 := ⟨k, by omega⟩
  exact sub_eq_zero.mp (by
    simpa only [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd2)

/-- Congruence formula for `assocQuadForm` under `Pᵀ * A * P`. -/
theorem assocQuadForm_congr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    (P : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ZMod 2) :
    assocQuadForm (Pᵀ * A * P) (hA.congr P) u = assocQuadForm A hA (mod2Map P *ᵥ u) := by
  obtain ⟨v, rfl⟩ := mod2Proj_surjective n u
  rw [← mod2Proj_mulVec, assocQuadForm_mod2Proj (hA.congr P) v, assocQuadForm_mod2Proj hA (P *ᵥ v),
    intBilin_congr]

-- Unimodular congruence modulo `4` induces an isometric equivalence between `q_{A'}` and `q_A`.
private noncomputable def assocQuadFormIsometryEquivOfMod4 {n : ℕ}
    {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (hcong : IsMod4Congruent A A') :
    (assocQuadForm A' hA').IsometryEquiv (assocQuadForm A hA) := by
  classical
  let P : Matrix (Fin n) (Fin n) ℤ := Classical.choose hcong
  have hPspec := Classical.choose_spec hcong
  have hP : P.det = 1 ∨ P.det = -1 := hPspec.1
  have hmap : mod4Map (Pᵀ * A * P) = mod4Map A' := hPspec.2
  have hPu : IsUnit (mod2Map P).det := by
    rw [det_mod2Map]; rcases hP with h | h <;> simp [h]
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    Matrix.toLinearEquiv (Pi.basisFun (ZMod 2) (Fin n)) (mod2Map P) hPu
  refine
    { toLinearEquiv := e
      map_app' := fun u ↦ ?_ }
  change assocQuadForm A hA (e u) = assocQuadForm A' hA' u
  have he : e u = mod2Map P *ᵥ u := by
    simp [e, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  rw [he, ← assocQuadForm_congr hA P u, assocQuadForm_eq_of_mod4Map_eq (hA.congr P) hA' hmap]

/-- Modulo-`4` unimodular congruence preserves the isomorphism class of `assocQuadForm`. -/
theorem IsMod4Congruent.equivalent_assocQuadForm {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (hcong : IsMod4Congruent A A') :
    (assocQuadForm A hA).Equivalent (assocQuadForm A' hA') :=
  ⟨(assocQuadFormIsometryEquivOfMod4 hA hA' hcong).symm⟩

/-- The `ℤ`-submodule `V₀(A) = {v ∈ ℤ^n : ∀ w, 2 ∣ (v, w)}`. -/
def submoduleV0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v : Fin n → ℤ | ∀ w : Fin n → ℤ, (intBilin A v w : ZMod 2) = 0}
  zero_mem' w := by simp
  add_mem' {u v} hu hv w := by
    change (intBilin A (u + v) w : ZMod 2) = 0
    rw [LinearMap.map_add, LinearMap.add_apply, Int.cast_add, hu w, hv w, zero_add]
  smul_mem' c v hv w := by
    change (intBilin A (c • v) w : ZMod 2) = 0
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hv w, mul_zero]

/-- The `ℤ`-submodule `V₀₀(A) = {v ∈ V₀(A) : 4 ∣ (v, v)}`. -/
def submoduleV00 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsEvenDiagSymm A) :
    Submodule ℤ (Fin n → ℤ) where
  carrier := {v : Fin n → ℤ | v ∈ submoduleV0 A ∧ (intBilin A v v : ZMod 4) = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' {u v} hu hv := by
    refine ⟨Submodule.add_mem _ hu.1 hv.1, ?_⟩
    have hdvd2 : (2 : ℤ) ∣ intBilin A u v :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa using hu.1 v)
    have hsum : intBilin A (u + v) (u + v) =
        intBilin A u u + intBilin A v v + (intBilin A u v + intBilin A v u) := by
      simp only [LinearMap.map_add, LinearMap.add_apply]; ring
    have hu4 : (4 : ℤ) ∣ intBilin A u u :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by simpa using hu.2)
    have hv4 : (4 : ℤ) ∣ intBilin A v v :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by simpa using hv.2)
    have hsym : intBilin A v u = intBilin A u v := (isSymm_intBilin hA.isSymm).eq v u
    have hdvd4 : (4 : ℤ) ∣ intBilin A (u + v) (u + v) := by
      rw [hsum, hsym]
      rcases hdvd2 with ⟨k, hk⟩
      exact dvd_add (dvd_add hu4 hv4) ⟨k, by omega⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hdvd4
  smul_mem' c v hv := by
    refine ⟨Submodule.smul_mem _ c hv.1, ?_⟩
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hv.2,
      mul_zero]

/-- The `ℤ`-submodule `V₀₀₀(A) = {v ∈ V₀(A) : ∀ w, 4 ∣ (v, w)}`. -/
def submoduleV000 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v : Fin n → ℤ | v ∈ submoduleV0 A ∧ ∀ w : Fin n → ℤ, (intBilin A v w : ZMod 4) = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp⟩
  add_mem' {u v} hu hv := by
    refine ⟨Submodule.add_mem _ hu.1 hv.1, fun w ↦ ?_⟩
    rw [LinearMap.map_add, LinearMap.add_apply, Int.cast_add, hu.2 w, hv.2 w, zero_add]
  smul_mem' c v hv := by
    refine ⟨Submodule.smul_mem _ c hv.1, fun w ↦ ?_⟩
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hv.2 w, mul_zero]

theorem mem_submoduleV0_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} :
    v ∈ submoduleV0 A ↔ ∀ w : Fin n → ℤ, (intBilin A v w : ZMod 2) = 0 := Iff.rfl

theorem mem_submoduleV00_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {hA : IsEvenDiagSymm A}
    {v : Fin n → ℤ} :
    v ∈ submoduleV00 A hA ↔ v ∈ submoduleV0 A ∧ (intBilin A v v : ZMod 4) = 0 := Iff.rfl

theorem mem_submoduleV000_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} :
    v ∈ submoduleV000 A ↔ ∀ w : Fin n → ℤ, (intBilin A v w : ZMod 4) = 0 := by
  change (v ∈ submoduleV0 A ∧ ∀ w, (intBilin A v w : ZMod 4) = 0) ↔ _
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun w ↦ ?_, h⟩⟩
  simpa using congr_arg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (h w)

/-- `2 • ⊤ ≤ submoduleV0 A`. -/
theorem two_smul_top_le_submoduleV0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) ≤ submoduleV0 A := by
  intro v hv
  rw [Submodule.mem_smul_pointwise_iff_exists] at hv
  rcases hv with ⟨u, -, rfl⟩
  intro w
  rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * intBilin A u w) 2).mpr ⟨intBilin A u w, rfl⟩

/-- `2 • ⊤ ≤ submoduleV00 A hA` when `A` is even-diagonal symmetric. -/
theorem two_smul_top_le_submoduleV00 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) :
    (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) ≤ submoduleV00 A hA := by
  intro v hv
  refine ⟨two_smul_top_le_submoduleV0 A hv, ?_⟩
  rw [Submodule.mem_smul_pointwise_iff_exists] at hv
  rcases hv with ⟨u, -, rfl⟩
  rcases even_intBilin_self hA u with ⟨k, hk⟩
  have h4 : intBilin A ((2 : ℤ) • u) ((2 : ℤ) • u) = 4 * (k + k) := by
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hk]; ring
  rw [h4]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * (k + k)) 4).mpr ⟨k + k, rfl⟩

/-- `submoduleV000 A ≤ submoduleV00 A hA`. -/
theorem submoduleV000_le_submoduleV00 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) : submoduleV000 A ≤ submoduleV00 A hA :=
  fun v hv ↦ ⟨hv.1, hv.2 v⟩

/-- `submoduleV00 A hA ≤ submoduleV0 A`. -/
theorem submoduleV00_le_submoduleV0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) : submoduleV00 A hA ≤ submoduleV0 A :=
  fun _ hv ↦ hv.1

/-- `submoduleV000 A ≤ submoduleV0 A`. -/
theorem submoduleV000_le_submoduleV0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    submoduleV000 A ≤ submoduleV0 A :=
  fun _ hv ↦ hv.1

/-- Image of a `ℤ`-submodule of `Fin n → ℤ` under `mod2Proj n` as a `ZMod 2`-submodule. -/
def imageMod2Submodule {n : ℕ} (S : Submodule ℤ (Fin n → ℤ)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := mod2Proj n '' (S : Set (Fin n → ℤ))
  zero_mem' := ⟨0, S.zero_mem, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, S.add_mem hx hy, map_add _ x y⟩
  smul_mem' a _ := by
    rintro ⟨x, hx, rfl⟩
    refine ⟨(a.val : ℤ) • x, S.smul_mem _ hx, ?_⟩
    ext i
    simp only [mod2Proj_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val]

@[simp, grind =]
theorem mem_imageMod2Submodule_iff {n : ℕ} {S : Submodule ℤ (Fin n → ℤ)}
    {u : Fin n → ZMod 2} :
    u ∈ imageMod2Submodule S ↔ ∃ v ∈ S, mod2Proj n v = u := Iff.rfl

/-- The `ZMod 2`-subspace `\overline{V}_0(A) = V_0(A) / 2V` inside `Fin n → ZMod 2`. -/
def subspaceV0Bar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  imageMod2Submodule (submoduleV0 A)

/-- The `ZMod 2`-subspace `\overline{V}_{00}(A) = V_{00}(A) / 2V` inside `Fin n → ZMod 2`. -/
def subspaceV00Bar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsEvenDiagSymm A) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  imageMod2Submodule (submoduleV00 A hA)

/-- The `ZMod 2`-subspace `\overline{V}_{000}(A) = (V_{000}(A) + 2V) / 2V` inside
`Fin n → ZMod 2`. -/
def subspaceV000Bar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  imageMod2Submodule (submoduleV000 A)

theorem mem_subspaceV0Bar_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {u : Fin n → ZMod 2} :
    u ∈ subspaceV0Bar A ↔ ∃ v ∈ submoduleV0 A, mod2Proj n v = u := Iff.rfl

theorem mem_subspaceV00Bar_iff_exists {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {hA : IsEvenDiagSymm A} {u : Fin n → ZMod 2} :
    u ∈ subspaceV00Bar A hA ↔ ∃ v ∈ submoduleV00 A hA, mod2Proj n v = u := Iff.rfl

theorem mem_subspaceV000Bar_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {u : Fin n → ZMod 2} :
    u ∈ subspaceV000Bar A ↔ ∃ v ∈ submoduleV000 A, mod2Proj n v = u := Iff.rfl

/-- `subspaceV000Bar A ≤ subspaceV00Bar A hA`. -/
theorem subspaceV000Bar_le_subspaceV00Bar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) : subspaceV000Bar A ≤ subspaceV00Bar A hA := by
  intro u hu
  rw [mem_subspaceV000Bar_iff] at hu
  rcases hu with ⟨v, hv, rfl⟩
  exact ⟨v, submoduleV000_le_submoduleV00 A hA hv, rfl⟩

/-- `subspaceV00Bar A hA ≤ subspaceV0Bar A`. -/
theorem subspaceV00Bar_le_subspaceV0Bar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) : subspaceV00Bar A hA ≤ subspaceV0Bar A := by
  intro u hu
  rw [mem_subspaceV00Bar_iff_exists] at hu
  rcases hu with ⟨v, hv, rfl⟩
  exact ⟨v, submoduleV00_le_submoduleV0 A hA hv, rfl⟩

/-- `subspaceV000Bar A ≤ subspaceV0Bar A`. -/
theorem subspaceV000Bar_le_subspaceV0Bar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    subspaceV000Bar A ≤ subspaceV0Bar A := by
  intro u hu
  rw [mem_subspaceV000Bar_iff] at hu
  rcases hu with ⟨v, hv, rfl⟩
  exact ⟨v, submoduleV000_le_submoduleV0 A hv, rfl⟩

/-- Every lift `v` of an element `u ∈ subspaceV0Bar A` belongs to `submoduleV0 A`, since
`ker (mod2Proj n) ≤ submoduleV0 A`. -/
theorem mod2Proj_mem_subspaceV0Bar_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} :
    mod2Proj n v ∈ subspaceV0Bar A ↔ v ∈ submoduleV0 A := by
  rw [mem_subspaceV0Bar_iff]
  refine ⟨fun ⟨v', hv', hvv'⟩ w ↦ ?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
  rw [← mod2Bilin_mod2Proj, ← hvv', mod2Bilin_mod2Proj]
  exact hv' w

/-- Every lift `v` of an element `u ∈ subspaceV00Bar A hA` belongs to `submoduleV00 A hA`, since
`ker (mod2Proj n) ≤ submoduleV00 A hA`. -/
theorem mod2Proj_mem_subspaceV00Bar_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {hA : IsEvenDiagSymm A} {v : Fin n → ℤ} :
    mod2Proj n v ∈ subspaceV00Bar A hA ↔ v ∈ submoduleV00 A hA := by
  rw [mem_subspaceV00Bar_iff_exists]
  refine ⟨fun ⟨v', hv', hvv'⟩ ↦ ⟨mod2Proj_mem_subspaceV0Bar_iff.mp ⟨v', hv'.1, hvv'⟩, ?_⟩,
    fun hv ↦ ⟨v, hv, rfl⟩⟩
  have hq : assocQuadForm A hA (mod2Proj n v) = assocQuadForm A hA (mod2Proj n v') := by rw [hvv']
  rw [assocQuadForm_mod2Proj hA v, assocQuadForm_mod2Proj hA v'] at hq
  have hv'0 : ((intBilin A v' v' / 2 : ℤ) : ZMod 2) = 0 := by
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hv'.2 with ⟨k, hk⟩
    have h2 : intBilin A v' v' / 2 = 2 * k := by omega
    rw [h2]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k) 2).mpr ⟨k, rfl⟩
  rw [hv'0] at hq
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hq with ⟨k, hk⟩
  have h2v : 2 * (intBilin A v v / 2) = intBilin A v v :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (even_intBilin_self hA v))
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨k, by omega⟩

/-- Every lift `v` of an element `u ∈ subspaceV000Bar A` belongs to
`submoduleV000 A ⊔ (2 : ℤ) • ⊤`. -/
theorem mod2Proj_mem_subspaceV000Bar_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} :
    mod2Proj n v ∈ subspaceV000Bar A ↔ v ∈ submoduleV000 A ⊔ (2 : ℤ) • ⊤ := by
  rw [mem_subspaceV000Bar_iff]
  constructor
  · rintro ⟨v', hv', hvv'⟩
    have hker : v - v' ∈ LinearMap.ker (mod2Proj n) := by
      rw [LinearMap.mem_ker, map_sub, hvv', sub_self]
    rw [ker_mod2Proj n] at hker
    have hsum : v = v' + (v - v') := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hv' hker
  · intro hv
    rw [Submodule.mem_sup] at hv
    rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    refine ⟨v₁, hv₁, ?_⟩
    rw [map_add]
    have h2 : mod2Proj n v₂ = 0 := by rw [← LinearMap.mem_ker, ker_mod2Proj]; exact hv₂
    rw [h2, add_zero]

/-- Canonical additive equivalence `imageMod2Submodule S ≃+ S ⧸ (2V ⊓ S)`. -/
noncomputable def imageMod2SubmoduleAddEquiv {n : ℕ} (S : Submodule ℤ (Fin n → ℤ)) :
    imageMod2Submodule S ≃+
      (S ⧸ (((2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).comap S.subtype).toAddSubgroup) := by
  let φ : S →+ imageMod2Submodule S :=
    { toFun := fun v ↦ ⟨mod2Proj n v.1, v.1, v.2, rfl⟩
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hker : φ.ker =
      (((2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).comap S.subtype).toAddSubgroup := by
    ext v
    simp only [AddMonoidHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
      Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
      ← ker_mod2Proj n, LinearMap.mem_ker]
    rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  exact (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)

@[simp, grind =]
theorem coe_imageMod2SubmoduleAddEquiv_symm_mk {n : ℕ} (S : Submodule ℤ (Fin n → ℤ)) (v : S) :
    (((imageMod2SubmoduleAddEquiv S).symm (QuotientAddGroup.mk v) : imageMod2Submodule S) :
      Fin n → ZMod 2) = mod2Proj n v.1 := rfl

/-- `imageMod2SubmoduleAddEquiv S` sends the modulo-`2` reduction of `v ∈ S` to its coset
`QuotientAddGroup.mk v`. -/
theorem imageMod2SubmoduleAddEquiv_apply_mod2Proj {n : ℕ} (S : Submodule ℤ (Fin n → ℤ)) (v : S) :
    imageMod2SubmoduleAddEquiv S ⟨mod2Proj n v.1, v.1, v.2, rfl⟩ = QuotientAddGroup.mk v :=
  (imageMod2SubmoduleAddEquiv S).toEquiv.eq_symm_apply.mp (Subtype.ext rfl)

/-- Canonical additive equivalence `subspaceV0Bar A ≃+ V₀(A) ⧸ (2V ⊓ V₀(A))` identifying
`\overline{V}_0(A)` with `V₀(A) / 2V`. -/
noncomputable def subspaceV0BarAddEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    subspaceV0Bar A ≃+
      (submoduleV0 A ⧸ (((2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).comap
        (submoduleV0 A).subtype).toAddSubgroup) :=
  imageMod2SubmoduleAddEquiv (submoduleV0 A)

theorem subspaceV0BarAddEquiv_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    subspaceV0BarAddEquiv A = imageMod2SubmoduleAddEquiv (submoduleV0 A) := rfl

@[simp, grind =]
theorem coe_subspaceV0BarAddEquiv_symm_mk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (v : submoduleV0 A) :
    (((subspaceV0BarAddEquiv A).symm (QuotientAddGroup.mk v) : subspaceV0Bar A) :
      Fin n → ZMod 2) = mod2Proj n v.1 := rfl

/-- `subspaceV0BarAddEquiv A` sends the modulo-`2` reduction of `v ∈ submoduleV0 A` to its coset
`QuotientAddGroup.mk v`. -/
theorem subspaceV0BarAddEquiv_apply_mod2Proj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (v : submoduleV0 A) :
    subspaceV0BarAddEquiv A ⟨mod2Proj n v.1, v.1, v.2, rfl⟩ = QuotientAddGroup.mk v :=
  imageMod2SubmoduleAddEquiv_apply_mod2Proj (submoduleV0 A) v

/-- Canonical additive equivalence `subspaceV00Bar A hA ≃+ V₀₀(A) ⧸ (2V ⊓ V₀₀(A))` identifying
`\overline{V}_{00}(A)` with `V₀₀(A) / 2V`. -/
noncomputable def subspaceV00BarAddEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) :
    subspaceV00Bar A hA ≃+
      (submoduleV00 A hA ⧸ (((2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).comap
        (submoduleV00 A hA).subtype).toAddSubgroup) :=
  imageMod2SubmoduleAddEquiv (submoduleV00 A hA)

theorem subspaceV00BarAddEquiv_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) :
    subspaceV00BarAddEquiv A hA = imageMod2SubmoduleAddEquiv (submoduleV00 A hA) := rfl

@[simp, grind =]
theorem coe_subspaceV00BarAddEquiv_symm_mk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) (v : submoduleV00 A hA) :
    (((subspaceV00BarAddEquiv A hA).symm (QuotientAddGroup.mk v) : subspaceV00Bar A hA) :
      Fin n → ZMod 2) = mod2Proj n v.1 := rfl

/-- `subspaceV00BarAddEquiv A hA` sends the modulo-`2` reduction of `v ∈ submoduleV00 A hA` to its
coset `QuotientAddGroup.mk v`. -/
theorem subspaceV00BarAddEquiv_apply_mod2Proj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsEvenDiagSymm A) (v : submoduleV00 A hA) :
    subspaceV00BarAddEquiv A hA ⟨mod2Proj n v.1, v.1, v.2, rfl⟩ = QuotientAddGroup.mk v :=
  imageMod2SubmoduleAddEquiv_apply_mod2Proj (submoduleV00 A hA) v

/-- Canonical additive equivalence `subspaceV000Bar A ≃+ (V₀₀₀(A) + 2V) ⧸ 2V` identifying
`\overline{V}_{000}(A)` with `(V₀₀₀(A) + 2V) / 2V`. -/
noncomputable def subspaceV000BarAddEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    subspaceV000Bar A ≃+
      (↥(submoduleV000 A ⊔ (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))) ⧸
        (((2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).comap
          (submoduleV000 A ⊔ (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))).subtype).toAddSubgroup) := by
  let S := submoduleV000 A ⊔ (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ))
  have hsub : subspaceV000Bar A = imageMod2Submodule S := by
    ext u
    obtain ⟨v, rfl⟩ := mod2Proj_surjective n u
    change mod2Proj n v ∈ subspaceV000Bar A ↔ ∃ v' ∈ S, mod2Proj n v' = mod2Proj n v
    rw [mod2Proj_mem_subspaceV000Bar_iff]
    constructor
    · intro hv; exact ⟨v, hv, rfl⟩
    · rintro ⟨v', hv', hvv'⟩
      have hker : v - v' ∈ (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)) := by
        rw [← ker_mod2Proj n, LinearMap.mem_ker, map_sub, hvv', sub_self]
      have hsum : v = v' + (v - v') := by abel
      rw [hsum]
      exact S.add_mem hv' (Submodule.mem_sup_right hker)
  exact (LinearEquiv.ofEq _ _ hsub).toAddEquiv.trans (imageMod2SubmoduleAddEquiv S)

@[simp, grind =]
theorem coe_subspaceV000BarAddEquiv_symm_mk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (v : ↥(submoduleV000 A ⊔ (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)))) :
    (((subspaceV000BarAddEquiv A).symm (QuotientAddGroup.mk v) : subspaceV000Bar A) :
      Fin n → ZMod 2) = mod2Proj n v.1 := rfl

/-- `subspaceV000BarAddEquiv A` sends the modulo-`2` reduction of `v ∈ submoduleV000 A ⊔ 2V` to its
coset `QuotientAddGroup.mk v`. -/
theorem subspaceV000BarAddEquiv_apply_mod2Proj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (v : ↥(submoduleV000 A ⊔ (2 : ℤ) • (⊤ : Submodule ℤ (Fin n → ℤ)))) :
    subspaceV000BarAddEquiv A ⟨mod2Proj n v.1, mod2Proj_mem_subspaceV000Bar_iff.mpr v.2⟩ =
      QuotientAddGroup.mk v :=
  (subspaceV000BarAddEquiv A).toEquiv.eq_symm_apply.mp (Subtype.ext rfl)

/-- `\overline{V}_0(A)` equals the kernel `LinearMap.ker (mod2Bilin A)`. -/
theorem subspaceV0Bar_eq_ker_mod2Bilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    subspaceV0Bar A = LinearMap.ker (mod2Bilin A) := by
  ext u
  obtain ⟨v, rfl⟩ := mod2Proj_surjective n u
  rw [mod2Proj_mem_subspaceV0Bar_iff, LinearMap.mem_ker, LinearMap.ext_iff]
  constructor
  · intro hv u'
    obtain ⟨w, rfl⟩ := mod2Proj_surjective n u'
    rw [mod2Bilin_mod2Proj]; exact hv w
  · intro hv w
    have h0 := hv (mod2Proj n w)
    rw [mod2Bilin_mod2Proj, LinearMap.zero_apply] at h0; exact h0

/-- Alternative characterization of `subspaceV0Bar A`:
`u ∈ subspaceV0Bar A ↔ ∀ w, mod2Bilin A u w = 0`. -/
theorem mem_subspaceV0Bar_iff_mod2Bilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ZMod 2) :
    u ∈ subspaceV0Bar A ↔ ∀ w : Fin n → ZMod 2, mod2Bilin A u w = 0 := by
  obtain ⟨v, rfl⟩ := mod2Proj_surjective n u
  rw [mod2Proj_mem_subspaceV0Bar_iff]
  constructor
  · intro hv u'
    obtain ⟨w, rfl⟩ := mod2Proj_surjective n u'
    rw [mod2Bilin_mod2Proj]; exact hv w
  · intro hv w
    have h0 := hv (mod2Proj n w)
    rw [mod2Bilin_mod2Proj] at h0; exact h0

/-- `\overline{V}_{00}(A) = \overline{V}_0(A) ∩ q_A⁻¹(0)`. -/
theorem mem_subspaceV00Bar_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    {u : Fin n → ZMod 2} :
    u ∈ subspaceV00Bar A hA ↔ u ∈ subspaceV0Bar A ∧ assocQuadForm A hA u = 0 := by
  obtain ⟨v, rfl⟩ := mod2Proj_surjective n u
  rw [mod2Proj_mem_subspaceV00Bar_iff, mod2Proj_mem_subspaceV0Bar_iff,
    mem_submoduleV00_iff, assocQuadForm_mod2Proj hA v]
  refine and_congr_right fun _ ↦ ?_
  have h2 : 2 * (intBilin A v v / 2) = intBilin A v v :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (even_intBilin_self hA v))
  constructor
  · intro h4
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h4 with ⟨k, hk⟩
    have hk2 : intBilin A v v / 2 = 2 * k := by omega
    rw [hk2]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k) 2).mpr ⟨k, rfl⟩
  · intro h2z
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2z with ⟨k, hk⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨k, by omega⟩

/-- `\overline{V}_{00}(A)` equals the radical `(assocQuadForm A hA).radical`. -/
theorem subspaceV00Bar_eq_radical {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsEvenDiagSymm A) :
    subspaceV00Bar A hA = (assocQuadForm A hA).radical := by
  ext u
  rw [mem_subspaceV00Bar_iff hA, subspaceV0Bar_eq_ker_mod2Bilin A,
    ← polarBilin_assocQuadForm A hA, QuadraticMap.mem_radical_iff']
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  simp only [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply]
  constructor
  · rintro ⟨hu, hq⟩
    refine ⟨hq, fun y ↦ ?_⟩
    have hpy := hu y
    rw [QuadraticMap.polar, hq, sub_zero, sub_eq_zero] at hpy; exact hpy
  · rintro ⟨hq, hu⟩
    refine ⟨fun y ↦ ?_, hq⟩
    rw [QuadraticMap.polar, hq, sub_zero, sub_eq_zero]; exact hu y

/-- Characterization of `subspaceV000Bar A` via modulo-`4` pairings of an integer lift. -/
theorem mem_subspaceV000Bar_iff_mod2Proj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {v : Fin n → ℤ} :
    mod2Proj n v ∈ subspaceV000Bar A ↔
      ∃ v' : Fin n → ℤ, (∀ w : Fin n → ℤ, (intBilin A v' w : ZMod 4) = 0) ∧
        mod2Proj n v' = mod2Proj n v := by
  simp only [mem_subspaceV000Bar_iff, mem_submoduleV000_iff]

/-- Equality modulo `4` implies equality of `subspaceV0Bar`. -/
theorem subspaceV0Bar_eq_of_mod4Map_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (heq : mod4Map A = mod4Map A') : subspaceV0Bar A = subspaceV0Bar A' := by
  ext u
  have heq2 : mod2Map A = mod2Map A' := mod2Map_eq_of_mod4Map_eq heq
  simp [mem_subspaceV0Bar_iff_mod2Bilin, mod2Bilin_def, heq2]

theorem subspaceV00Bar_eq_of_mod4Map_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (heq : mod4Map A = mod4Map A') :
    subspaceV00Bar A hA = subspaceV00Bar A' hA' := by
  rw [subspaceV00Bar_eq_radical A hA, subspaceV00Bar_eq_radical A' hA',
    assocQuadForm_eq_of_mod4Map_eq hA hA' heq]

theorem subspaceV000Bar_eq_of_mod4Map_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (heq : mod4Map A = mod4Map A') : subspaceV000Bar A = subspaceV000Bar A' := by
  have hint : ∀ v w : Fin n → ℤ, (intBilin A v w : ZMod 4) = (intBilin A' v w : ZMod 4) := by
    intro v w
    simp only [intBilin_apply_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : (A i j : ZMod 4) = (A' i j : ZMod 4) := by
      simpa only [mod4Map_apply] using congr_fun (congr_fun heq i) j
    rw [hij]
  ext u
  simp only [mem_subspaceV000Bar_iff, mem_submoduleV000_iff, hint]

/-- Congruence action of a unimodular matrix `P` on `submoduleV000`. -/
theorem mem_submoduleV000_congr_iff {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsUnimodular P) {v : Fin n → ℤ} :
    v ∈ submoduleV000 (Pᵀ * A * P) ↔ P *ᵥ v ∈ submoduleV000 A := by
  simp only [mem_submoduleV000_iff]
  constructor
  · intro hv w
    have hmul : intBilin A (P *ᵥ v) w = intBilin (Pᵀ * A * P) v (P⁻¹ *ᵥ w) := by
      rw [intBilin_congr, Matrix.mulVec_mulVec, hP.mul_inv, Matrix.one_mulVec]
    rw [hmul]
    exact hv (P⁻¹ *ᵥ w)
  · intro hv w
    rw [intBilin_congr]
    exact hv (P *ᵥ w)

-- Unimodular congruence `IsMod4Congruent A A'` induces a linear equivalence between
-- `subspaceV0Bar A'` and `subspaceV0Bar A`.
private noncomputable def subspaceV0BarEquivOfMod4 {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (hcong : IsMod4Congruent A A') :
    subspaceV0Bar A' ≃ₗ[ZMod 2] subspaceV0Bar A := by
  let iso := assocQuadFormIsometryEquivOfMod4 hA hA' hcong
  have h1 : subspaceV0Bar A' = LinearMap.ker (assocQuadForm A' hA').polarBilin := by
    rw [polarBilin_assocQuadForm, subspaceV0Bar_eq_ker_mod2Bilin A']
  have h2 : subspaceV0Bar A = LinearMap.ker (assocQuadForm A hA).polarBilin := by
    rw [polarBilin_assocQuadForm, subspaceV0Bar_eq_ker_mod2Bilin A]
  have hmap : (LinearMap.ker (assocQuadForm A' hA').polarBilin).map iso.toLinearMap =
      LinearMap.ker (assocQuadForm A hA).polarBilin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    constructor
    · rintro ⟨x, hx, rfl⟩ w
      have hwx := hx (iso.symm w)
      change (assocQuadForm A hA) ((iso : (Fin n → ZMod 2) → (Fin n → ZMod 2)) x + w) -
          (assocQuadForm A hA) ((iso : (Fin n → ZMod 2) → (Fin n → ZMod 2)) x) -
          (assocQuadForm A hA) w = 0
      simpa only [← iso.map_app, map_add, iso.apply_symm_apply] using hwx
    · intro hy
      refine ⟨iso.symm y, fun w ↦ ?_, iso.apply_symm_apply y⟩
      have hwy := hy (iso w)
      simpa only [← iso.map_app, map_add, iso.apply_symm_apply] using hwy
  exact (Submodule.equivMapOfInjective iso.toLinearMap iso.toLinearEquiv.injective _).trans
    (LinearEquiv.ofEq _ _ (by rw [← h1, ← h2] at hmap; exact hmap))

-- Unimodular congruence `IsMod4Congruent A A'` induces a linear equivalence between
-- `subspaceV00Bar A' hA'` and `subspaceV00Bar A hA`.
private noncomputable def subspaceV00BarEquivOfMod4 {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (hcong : IsMod4Congruent A A') :
    subspaceV00Bar A' hA' ≃ₗ[ZMod 2] subspaceV00Bar A hA := by
  let iso := assocQuadFormIsometryEquivOfMod4 hA hA' hcong
  have hmap : (subspaceV00Bar A' hA').map iso.toLinearMap = subspaceV00Bar A hA := by
    rw [subspaceV00Bar_eq_radical A' hA', subspaceV00Bar_eq_radical A hA]
    exact iso.map_radical
  exact (Submodule.equivMapOfInjective iso.toLinearMap iso.toLinearEquiv.injective _).trans
    (LinearEquiv.ofEq _ _ hmap)

-- Unimodular congruence `IsMod4Congruent A A'` induces a linear equivalence between
-- `subspaceV000Bar A'` and `subspaceV000Bar A`.
private noncomputable def subspaceV000BarEquivOfMod4 {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hcong : IsMod4Congruent A A') :
    subspaceV000Bar A' ≃ₗ[ZMod 2] subspaceV000Bar A := by
  classical
  let P : Matrix (Fin n) (Fin n) ℤ := Classical.choose hcong
  have hPspec := Classical.choose_spec hcong
  have hP : P.det = 1 ∨ P.det = -1 := hPspec.1
  have hmap : mod4Map (Pᵀ * A * P) = mod4Map A' := hPspec.2
  have hPu : IsUnimodular P := hP
  have hunit2 : IsUnit (mod2Map P).det := by
    rw [det_mod2Map]; rcases hP with h | h <;> simp [h]
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    Matrix.toLinearEquiv (Pi.basisFun (ZMod 2) (Fin n)) (mod2Map P) hunit2
  have he : ∀ u : Fin n → ZMod 2, e u = mod2Map P *ᵥ u := fun u ↦ by
    simp [e, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  have hsub : (subspaceV000Bar A').map e.toLinearMap = subspaceV000Bar A := by
    rw [← subspaceV000Bar_eq_of_mod4Map_eq hmap]
    ext u
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_subspaceV000Bar_iff, he]
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨P *ᵥ v, (mem_submoduleV000_congr_iff hPu).mp hv, mod2Proj_mulVec P v⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨mod2Proj n (P⁻¹ *ᵥ v), ⟨P⁻¹ *ᵥ v, ?_, rfl⟩, ?_⟩
      · rw [mem_submoduleV000_congr_iff hPu, Matrix.mulVec_mulVec, hPu.mul_inv,
          Matrix.one_mulVec]
        exact hv
      · rw [← mod2Proj_mulVec, Matrix.mulVec_mulVec, hPu.mul_inv, Matrix.one_mulVec]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).trans
    (LinearEquiv.ofEq _ _ hsub)

/-- Modulo-`4` unimodular congruence preserves `Module.finrank (ZMod 2) (subspaceV0Bar A)`. -/
theorem IsMod4Congruent.finrank_subspaceV0Bar_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (hcong : IsMod4Congruent A A') :
    Module.finrank (ZMod 2) (subspaceV0Bar A) = Module.finrank (ZMod 2) (subspaceV0Bar A') :=
  (subspaceV0BarEquivOfMod4 hA hA' hcong).symm.finrank_eq

/-- Modulo-`4` unimodular congruence preserves `Module.finrank (ZMod 2) (subspaceV00Bar A hA)`. -/
theorem IsMod4Congruent.finrank_subspaceV00Bar_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') (hcong : IsMod4Congruent A A') :
    Module.finrank (ZMod 2) (subspaceV00Bar A hA) =
      Module.finrank (ZMod 2) (subspaceV00Bar A' hA') :=
  (subspaceV00BarEquivOfMod4 hA hA' hcong).symm.finrank_eq

/-- Modulo-`4` unimodular congruence preserves `Module.finrank (ZMod 2) (subspaceV000Bar A)`. -/
theorem IsMod4Congruent.finrank_subspaceV000Bar_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hcong : IsMod4Congruent A A') :
    Module.finrank (ZMod 2) (subspaceV000Bar A) =
      Module.finrank (ZMod 2) (subspaceV000Bar A') :=
  (subspaceV000BarEquivOfMod4 hcong).symm.finrank_eq

end QuadFormsAndSubspaces

end Papers.arxiv_2403_10626
