module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André LeClair, "Thermodynamic formulation
   of vacuum energy density in flat spacetime and potential implications for the cosmological
   constant", arXiv:2404.02350 (v1), https://arxiv.org/abs/2404.02350. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02350.Integrable2D
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Affine `A_N` Toda Field Theories and Vacuum Energy (Section V.C)

Formalizes Section V.C of André LeClair, *Thermodynamic formulation of vacuum energy density in
flat spacetime and potential implications for the cosmological constant* (`arXiv:2404.02350v1`,
JHEP 2024): Euclidean `A_N` roots, Toda potential and minimum at `0`, classical mass operator and
Fourier eigenmodes, S-matrix `S_{11}`, TBA vacuum energy, `b ↦ b⁻¹` duality, maximum at `b = 1`,
weak-coupling limit, and sharp `N = 1` sinh-Gordon `O(b^8)` expansion.

## Source correspondence

- `eqs. roots, fields`: `todaFieldSubspace`, `todaFieldSubspace_finrank`, `aNRootsAmbient`,
  `aNZeroRootAmbient`, `todaExtendedRoot`, `norm_sq_todaExtendedRoot`,
  `aNRootsAmbient_inner_eq_cartan`.
- `eqs. AffineAction, Massterm, MassMatrix, masses, saddle, rhovacClass`: `todaPotential`,
  `todaPotential_zero`, `todaPotential_min_zero`, `todaPotential_hasFDerivAt_zero`,
  `todaMassOperator`, `todaMassOperator_apply_coord`, `todaMassSq`, `todaModeCos`, `todaModeSin`,
  `todaMassOperator_todaModeCos`, `todaMassOperator_todaModeSin`.
- `eqs. S11, Toda1, gcalToda2, semi, shGasym`: `todaDualCoxeter`, `todaGamma`, `todaResonances`,
  `todaS11`, `todaS11_zero`, `todaGcal`, `gcalOfResonances_todaResonances`, `rhovacToda`,
  `rhovacToda_eq_diagTBA`, `rhovacToda_neg`, `rhovacToda_duality`, `rhovacToda_lt_one`,
  `rhovacToda_le_one`, `rhovacToda_weak_coupling_limit`, `todaSemiclassical_mass_match`,
  `rhovacToda_one_eq`, `rhovacToda_one_taylor`.

## Formalization notes

In eq. `shGasym` (Section V.C), the subleading terms in parentheses for `N = 1` are printed with
flipped signs (`- 1/(8π) - π b^2/48 + π b^4/48 - (60 + 7 π^2) π b^6/2880`); `rhovacToda_one_taylor`
proves the exact asymptotic expansion `+ 1/(8π) + π b^2/48 - π b^4/48 + (60 + 7 π^2) π b^6/2880`.
-/

public section

namespace Papers.arxiv_2404_02350

open Real Complex Filter
open scoped InnerProductSpace RealInnerProductSpace Topology Asymptotics

/-! ### Euclidean `A_N` simple roots and extended affine root (`eqs. roots, fields`) -/

/-- Zero-sum hyperplane `{φ ∈ ℝ^{N+1} | ∑ k, φ k = 0}` representing the physical `N` real scalar
fields of the `SU(N + 1)` affine Toda theory (Section V.C, eq. `fields`). -/
def todaFieldSubspace (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) where
  carrier := {φ | ∑ k : Fin (N + 1), φ k = 0}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ := by
    change ∑ k : Fin (N + 1), (φ + ψ) k = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    rw [show ∑ k, φ k = 0 from hφ, show ∑ k, ψ k = 0 from hψ, add_zero]
  smul_mem' c {φ} hφ := by
    change ∑ k : Fin (N + 1), (c • φ) k = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show ∑ k, φ k = 0 from hφ, mul_zero]

@[simp]
theorem mem_todaFieldSubspace (N : ℕ) (φ : EuclideanSpace ℝ (Fin (N + 1))) :
    φ ∈ todaFieldSubspace N ↔ ∑ k : Fin (N + 1), φ k = 0 := Iff.rfl

/-- Physical scalar field space `todaFieldSubspace N` has real dimension `N` (eq. `fields`). -/
theorem todaFieldSubspace_finrank (N : ℕ) : Module.finrank ℝ (todaFieldSubspace N) = N := by
  let sumMap : EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ ∑ k : Fin (N + 1), φ k
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
  have hker : LinearMap.ker sumMap = todaFieldSubspace N := by ext φ; rfl
  have hrange : LinearMap.range sumMap = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨EuclideanSpace.single 0 c, by simp [sumMap, PiLp.single_apply]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange, hker, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn; omega

/-- Simple root `α_i = e_i - e_{i+1}` of `A_N` embedded in `ℝ^{N+1}` (Section V.C, eq. `roots`). -/
noncomputable def aNRootsAmbient (N : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin (N + 1)) :=
  EuclideanSpace.single i.castSucc 1 - EuclideanSpace.single i.succ 1

@[simp] theorem aNRootsAmbient_apply (N : ℕ) (i : Fin N) :
    aNRootsAmbient N i = EuclideanSpace.single i.castSucc 1 - EuclideanSpace.single i.succ 1 := by
  rw [aNRootsAmbient]

/-- Untwisted affine root `α_0 = -∑_{i=1}^N α_i` of `Â_N` in `ℝ^{N+1}` (Section V.C, line 1325). -/
noncomputable def aNZeroRootAmbient (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  -∑ i : Fin N, aNRootsAmbient N i

@[simp] theorem aNZeroRootAmbient_apply (N : ℕ) :
    aNZeroRootAmbient N = -∑ i : Fin N, aNRootsAmbient N i := by rw [aNZeroRootAmbient]

/-- Extended affine `A_N` root `α_k = e_k - e_{k+1}` mod `N + 1` (Section V.C, lines 1324–1331). -/
noncomputable def todaExtendedRoot (N : ℕ) (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  EuclideanSpace.single k 1 - EuclideanSpace.single (k + 1) 1

@[simp] theorem todaExtendedRoot_apply (N : ℕ) (k : Fin (N + 1)) :
    todaExtendedRoot N k = EuclideanSpace.single k 1 - EuclideanSpace.single (k + 1) 1 := by
  rw [todaExtendedRoot]

private lemma sum_fin_sub_succ {M : Type*} [AddCommGroup M] :
    ∀ (N : ℕ) (f : Fin (N + 1) → M),
      ∑ i : Fin N, (f i.castSucc - f i.succ) = f 0 - f (Fin.last N)
  | 0, f => by simp [Fin.eq_zero (Fin.last 0)]
  | N + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin N, (f i.castSucc.castSucc - f i.castSucc.succ) =
        ∑ i : Fin N, (f i.castSucc.castSucc - f i.succ.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcast, sum_fin_sub_succ N (fun k : Fin (N + 1) ↦ f k.castSucc),
      Fin.castSucc_zero, Fin.succ_last]; abel

/-- Telescoping evaluation `α_0 = e_N - e_0` for `aNZeroRootAmbient N` (Section V.C, line 1325). -/
theorem aNZeroRootAmbient_eq (N : ℕ) :
    aNZeroRootAmbient N = EuclideanSpace.single (Fin.last N) 1 - EuclideanSpace.single 0 1 := by
  rw [aNZeroRootAmbient]; simp_rw [aNRootsAmbient]
  rw [sum_fin_sub_succ N (fun k : Fin (N + 1) ↦ EuclideanSpace.single k (1 : ℝ))]; abel

/-- Each simple root `aNRootsAmbient N i` lies in `todaFieldSubspace N`. -/
theorem aNRootsAmbient_mem_todaFieldSubspace (N : ℕ) (i : Fin N) :
    aNRootsAmbient N i ∈ todaFieldSubspace N := by
  rw [mem_todaFieldSubspace, aNRootsAmbient]; simp [PiLp.sub_apply, PiLp.single_apply]

/-- Each extended root `todaExtendedRoot N k` lies in `todaFieldSubspace N`. -/
theorem todaExtendedRoot_mem_todaFieldSubspace (N : ℕ) (k : Fin (N + 1)) :
    todaExtendedRoot N k ∈ todaFieldSubspace N := by
  rw [mem_todaFieldSubspace, todaExtendedRoot]; simp [PiLp.sub_apply, PiLp.single_apply]

/-- For `i : Fin N`, `todaExtendedRoot N i.castSucc = aNRootsAmbient N i`. -/
theorem todaExtendedRoot_castSucc (N : ℕ) (i : Fin N) :
    todaExtendedRoot N i.castSucc = aNRootsAmbient N i := by
  rw [todaExtendedRoot, aNRootsAmbient]
  rcases N with _ | n; · exact i.elim0
  rw [show i.castSucc + 1 = i.succ by ext; simp]

/-- For `k = Fin.last N`, `todaExtendedRoot N (Fin.last N) = aNZeroRootAmbient N`. -/
theorem todaExtendedRoot_last (N : ℕ) :
    todaExtendedRoot N (Fin.last N) = aNZeroRootAmbient N := by
  rw [todaExtendedRoot, aNZeroRootAmbient_eq]
  rcases N with _ | n; · simp [Fin.eq_zero]
  rw [show Fin.last (n + 1) + (1 : Fin (n + 2)) = 0 by ext; simp]

/-- Every extended root of `A_N` (`1 ≤ N`) has squared norm `‖α_k‖^2 = 2` (Section V.C, L1326). -/
theorem norm_sq_todaExtendedRoot {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    ‖todaExtendedRoot N k‖ ^ 2 = 2 := by
  rcases N with _ | n; · omega
  rw [← real_inner_self_eq_norm_sq (todaExtendedRoot (n + 1) k), todaExtendedRoot]
  have hne : k ≠ k + 1 := fun h ↦ by
    have hv := congrArg Fin.val (by simpa using (congrArg (· - k) h).symm : (1 : Fin (n + 2)) = 0)
    simp at hv
  simp only [inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
    conj_trivial, one_mul, hne, hne.symm, ↓reduceIte]; norm_num

/-- Inner products of `aNRootsAmbient N` realize `CartanMatrix.A N`: `⟪α_i, α_j⟫ = C_{ij}`
(Section V.C, line 1338). -/
theorem aNRootsAmbient_inner_eq_cartan (N : ℕ) (i j : Fin N) :
    ⟪aNRootsAmbient N i, aNRootsAmbient N j⟫_ℝ = (CartanMatrix.A N i j : ℝ) := by
  rw [aNRootsAmbient, aNRootsAmbient, CartanMatrix.A, Matrix.of_apply]
  simp only [inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
    conj_trivial, one_mul, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Int.cast_ite]
  split_ifs <;> first | omega | norm_num

/-! ### Toda potential, saddle minimum, mass operator, and exact spectrum -/

/-- Affine `A_N` Toda potential `V(φ) = μ ∑_{k=0}^N exp(b ⟨α_k, φ⟩)` (Sec. V.C, `AffineAction`). -/
noncomputable def todaPotential (N : ℕ) (μ b : ℝ) (φ : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  μ * ∑ k : Fin (N + 1), Real.exp (b * inner ℝ (todaExtendedRoot N k) φ)

@[simp] theorem todaPotential_apply (N : ℕ) (μ b : ℝ) (φ : EuclideanSpace ℝ (Fin (N + 1))) :
    todaPotential N μ b φ =
      μ * ∑ k : Fin (N + 1), Real.exp (b * inner ℝ (todaExtendedRoot N k) φ) := by
  rw [todaPotential]

/-- Classical vacuum potential value `V(0) = (N + 1) μ` (Section V.C, eq. `rhovacClass`). -/
theorem todaPotential_zero (N : ℕ) (μ b : ℝ) : todaPotential N μ b 0 = ((N : ℝ) + 1) * μ := by
  rw [todaPotential]; simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_todaExtendedRoot (N : ℕ) : ∑ k : Fin (N + 1), todaExtendedRoot N k = 0 := by
  simp_rw [todaExtendedRoot, Finset.sum_sub_distrib]
  have hshift :
      (∑ k : Fin (N + 1), EuclideanSpace.single (k + 1) (1 : ℝ)) =
        ∑ k : Fin (N + 1), EuclideanSpace.single k (1 : ℝ) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (N + 1)))
      (fun k ↦ EuclideanSpace.single (k + 1) (1 : ℝ))
      (fun k ↦ EuclideanSpace.single k (1 : ℝ)) fun _ ↦ rfl
  rw [hshift, sub_self]

private lemma inner_todaExtendedRoot (N : ℕ) (k : Fin (N + 1))
    (φ : EuclideanSpace ℝ (Fin (N + 1))) : inner ℝ (todaExtendedRoot N k) φ = φ k - φ (k + 1) := by
  rw [todaExtendedRoot, inner_sub_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, conj_trivial]; simp only [one_mul]

/-- Global minimum of `todaPotential` on `todaFieldSubspace N`: for `0 < μ` and `b ≠ 0`,
`V(φ) ≥ (N + 1) μ`, with equality iff `φ = 0` (Section V.C, eqs. `saddle, rhovacClass`). -/
theorem todaPotential_min_zero {N : ℕ} {μ b : ℝ} (hμ : 0 < μ) (hb : b ≠ 0)
    {φ : EuclideanSpace ℝ (Fin (N + 1))} (hφ : φ ∈ todaFieldSubspace N) :
    ((N : ℝ) + 1) * μ ≤ todaPotential N μ b φ ∧
      (todaPotential N μ b φ = ((N : ℝ) + 1) * μ ↔ φ = 0) := by
  have hsum_inner : ∑ k : Fin (N + 1), b * inner ℝ (todaExtendedRoot N k) φ = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, sum_todaExtendedRoot, inner_zero_left, mul_zero]
  have hsum_lin : ∑ k : Fin (N + 1), (b * inner ℝ (todaExtendedRoot N k) φ + 1) = (N : ℝ) + 1 := by
    rw [Finset.sum_add_distrib, hsum_inner, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; ring
  have hle_sum : (N : ℝ) + 1 ≤
      ∑ k : Fin (N + 1), Real.exp (b * inner ℝ (todaExtendedRoot N k) φ) := by
    rw [← hsum_lin]; exact Finset.sum_le_sum fun k _ ↦ Real.add_one_le_exp _
  refine ⟨by rw [todaPotential]; nlinarith, ⟨fun heq ↦ ?_, fun h0 ↦ by rw [h0, todaPotential_zero]⟩⟩
  have hsum_eq : ∑ k : Fin (N + 1), (b * inner ℝ (todaExtendedRoot N k) φ + 1) =
      ∑ k : Fin (N + 1), Real.exp (b * inner ℝ (todaExtendedRoot N k) φ) := by
    rw [hsum_lin]; exact mul_left_cancel₀ hμ.ne' (by rw [← todaPotential_apply, heq]; ring)
  have hterm := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
    Real.add_one_le_exp (b * inner ℝ (todaExtendedRoot N k) φ)).mp hsum_eq
  have hstep : ∀ k : Fin (N + 1), φ k = φ (k + 1) := fun k ↦ by
    have hbx0 : b * inner ℝ (todaExtendedRoot N k) φ = 0 :=
      by_contra fun hne ↦ (Real.add_one_lt_exp hne).ne (hterm k (Finset.mem_univ k))
    have hinner0 := (mul_eq_zero.mp hbx0).resolve_left hb
    rw [inner_todaExtendedRoot] at hinner0; linarith
  have hconst_val : ∀ m : ℕ, ∀ k : Fin (N + 1), k.val = m → φ k = φ 0 := fun m ↦ by
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Fin.ext hk
      rw [hk0]
    | succ m ih =>
      intro k hk
      have hm_lt : m < N + 1 := by omega
      let k' : Fin (N + 1) := ⟨m, hm_lt⟩
      have hk_eq : k' + 1 = k := by
        ext
        simp [k', Fin.val_add, Nat.mod_eq_of_lt (by omega : m + 1 < N + 1), hk]
      rw [← hk_eq, ← hstep k']
      exact ih k' rfl
  have hconst : ∀ k : Fin (N + 1), φ k = φ 0 := fun k ↦ hconst_val k.val k rfl
  have hsum0 : ((N : ℝ) + 1) * φ 0 = 0 := by
    calc ((N : ℝ) + 1) * φ 0 = ∑ _k : Fin (N + 1), φ 0 := by simp
      _ = ∑ k : Fin (N + 1), φ k := Finset.sum_congr rfl fun k _ ↦ (hconst k).symm
      _ = 0 := hφ
  have hφ0 : φ 0 = 0 := (mul_eq_zero.mp hsum0).resolve_left (by positivity)
  ext k; rw [hconst k, hφ0, PiLp.zero_apply]

/-- Vanishing first variation `DV(0) = 0` on `todaFieldSubspace N` (Section V.C, eq. `saddle`). -/
theorem todaPotential_hasFDerivAt_zero (N : ℕ) (μ b : ℝ) :
    HasFDerivAt (fun φ : todaFieldSubspace N ↦ todaPotential N μ b φ)
      (0 : todaFieldSubspace N →L[ℝ] ℝ) 0 := by
  have hterm : ∀ k : Fin (N + 1),
      HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin (N + 1)) ↦
          Real.exp (b * inner ℝ (todaExtendedRoot N k) φ))
        (b • innerSL ℝ (todaExtendedRoot N k)) 0 := fun k ↦ by
    have hlin : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin (N + 1)) ↦
        b * inner ℝ (todaExtendedRoot N k) φ) (b • innerSL ℝ (todaExtendedRoot N k)) 0 := by
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ (todaExtendedRoot N k)).hasFDerivAt (x := 0)).const_mul b
    simpa [inner_zero_right, mul_zero, Real.exp_zero, one_smul] using hlin.exp
  have hsum : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin (N + 1)) ↦
        ∑ k : Fin (N + 1), Real.exp (b * inner ℝ (todaExtendedRoot N k) φ))
      (∑ k : Fin (N + 1), b • innerSL ℝ (todaExtendedRoot N k)) 0 := by
    convert HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k; simp [Finset.sum_apply]
  have hsum0 : (∑ k : Fin (N + 1), b • innerSL ℝ (todaExtendedRoot N k)) = 0 := by
    ext v; simp only [sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, zero_apply,
      ← Finset.mul_sum]; rw [← sum_inner, sum_todaExtendedRoot, inner_zero_left, mul_zero]
  rw [hsum0] at hsum
  have hpot : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin (N + 1)) ↦ todaPotential N μ b φ)
      (0 : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ) 0 := by
    convert hsum.const_mul μ using 1
    · ext φ; simp [todaPotential]
    · simp
  have hsub := hpot.comp (0 : todaFieldSubspace N) (todaFieldSubspace N).subtypeL.hasFDerivAt
  simpa [Function.comp_def] using hsub

/-- Classical mass-squared operator `M^2 = 4 π μ b^2 ∑_{k=0}^N α_k α_k^T` on `ℝ^{N+1}`
(Section V.C, eq. `MassMatrix`). -/
noncomputable def todaMassOperator (N : ℕ) (μ b : ℝ) :
    EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) where
  toFun v := (4 * π * μ * b ^ 2) • ∑ k : Fin (N + 1),
      (inner ℝ (todaExtendedRoot N k) v) • todaExtendedRoot N k
  map_add' u v := by simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c v := by
    have hsmul : ∀ k : Fin (N + 1), (inner ℝ (todaExtendedRoot N k) (c • v)) •
        todaExtendedRoot N k = c • ((inner ℝ (todaExtendedRoot N k) v) •
        todaExtendedRoot N k) := fun k ↦ by rw [inner_smul_right, mul_smul]
    simp_rw [hsmul]; simp only [RingHom.id_apply]; rw [← Finset.smul_sum, smul_comm]

@[simp] theorem todaMassOperator_apply (N : ℕ) (μ b : ℝ) (v : EuclideanSpace ℝ (Fin (N + 1))) :
    todaMassOperator N μ b v = (4 * π * μ * b ^ 2) • ∑ k : Fin (N + 1),
      (inner ℝ (todaExtendedRoot N k) v) • todaExtendedRoot N k := by rw [todaMassOperator]; rfl

/-- Coordinate formula `(M^2 v)_j = 4 π μ b^2 (2 v_j - v_{j+1} - v_{j-1})` (eq. `MassMatrix`). -/
theorem todaMassOperator_apply_coord (N : ℕ) (μ b : ℝ)
    (v : EuclideanSpace ℝ (Fin (N + 1))) (j : Fin (N + 1)) :
    todaMassOperator N μ b v j =
      4 * π * μ * b ^ 2 * (2 * v j - v (j + 1) - v (j - 1)) := by
  rw [todaMassOperator_apply, PiLp.smul_apply, smul_eq_mul]; congr 1
  change (∑ k : Fin (N + 1), (inner ℝ (todaExtendedRoot N k) v) • todaExtendedRoot N k).ofLp j = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    inner_todaExtendedRoot]
  have hroot : ∀ k : Fin (N + 1), todaExtendedRoot N k j =
      (if k = j then (1 : ℝ) else 0) - (if k = j - 1 then (1 : ℝ) else 0) := fun k ↦ by
    rw [todaExtendedRoot, PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply]
    simp [eq_comm, show (j = k + 1) ↔ (k = j - 1) from
      ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩]
  simp_rw [hroot, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ↓reduceIte, sub_add_cancel]; ring

/-- `todaMassOperator N μ b` maps every vector into `todaFieldSubspace N`. -/
theorem todaMassOperator_mem_todaFieldSubspace (N : ℕ) (μ b : ℝ)
    (v : EuclideanSpace ℝ (Fin (N + 1))) :
    todaMassOperator N μ b v ∈ todaFieldSubspace N := by
  rw [todaMassOperator_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (todaExtendedRoot_mem_todaFieldSubspace N k))

/-- Exact squared mass eigenvalues `m_a^2 = 16 π μ b^2 sin^2(a π / (N + 1))` (eq. `masses`). -/
noncomputable def todaMassSq (N : ℕ) (μ b : ℝ) (a : ℕ) : ℝ :=
  16 * π * μ * b ^ 2 * Real.sin ((a : ℝ) * π / ((N : ℝ) + 1)) ^ 2

@[simp] theorem todaMassSq_apply (N : ℕ) (μ b : ℝ) (a : ℕ) :
    todaMassSq N μ b a = 16 * π * μ * b ^ 2 * Real.sin ((a : ℝ) * π / ((N : ℝ) + 1)) ^ 2 := by
  rw [todaMassSq]

/-- Cosine Fourier normal mode `v_k = cos(2 π a k / (N + 1))` in `ℝ^{N+1}` (eq. `masses`). -/
noncomputable def todaModeCos (N a : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun k : Fin (N + 1) ↦ Real.cos (2 * π * (a : ℝ) * (k : ℝ) / ((N : ℝ) + 1))

@[simp] theorem todaModeCos_apply (N a : ℕ) (k : Fin (N + 1)) :
    todaModeCos N a k = Real.cos (2 * π * (a : ℝ) * (k : ℝ) / ((N : ℝ) + 1)) := by rw [todaModeCos]

/-- Sine Fourier normal mode `v_k = sin(2 π a k / (N + 1))` in `ℝ^{N+1}` (eq. `masses`). -/
noncomputable def todaModeSin (N a : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun k : Fin (N + 1) ↦ Real.sin (2 * π * (a : ℝ) * (k : ℝ) / ((N : ℝ) + 1))

@[simp] theorem todaModeSin_apply (N a : ℕ) (k : Fin (N + 1)) :
    todaModeSin N a k = Real.sin (2 * π * (a : ℝ) * (k : ℝ) / ((N : ℝ) + 1)) := by rw [todaModeSin]

private lemma cos_lt_one_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * π) : Real.cos θ < 1 := by
  rcases lt_trichotomy θ π with hlt | rfl | hgt
  · have hs := Real.sin_pos_of_pos_of_lt_pi h0 hlt
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hs, Real.cos_le_one θ]
  · rw [Real.cos_pi]; norm_num
  · rw [← Real.cos_two_pi_sub]
    have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith : 2 * π - θ < π)
    nlinarith [Real.sin_sq_add_cos_sq (2 * π - θ), sq_pos_of_pos hs, Real.cos_le_one (2 * π - θ)]

private lemma sum_exp_mode_eq_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    ∑ k : Fin (N + 1),
      Complex.exp ((2 * π * (a : ℝ) * (k : ℝ) / ((N : ℝ) + 1) : ℝ) * Complex.I) = 0 := by
  let θ : ℝ := 2 * π * (a : ℝ) / ((N : ℝ) + 1)
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hθ2pi : θ < 2 * π := by
    have ha_lt : (a : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : a < N + 1)
    rw [show θ = (2 * π) * ((a : ℝ) / ((N : ℝ) + 1)) by dsimp only [θ]; ring]
    exact mul_lt_of_lt_one_right Real.two_pi_pos ((div_lt_one (by positivity)).mpr ha_lt)
  have hz_ne : z ≠ 1 := fun hz1 ↦ (cos_lt_one_of_Ioo (by positivity) hθ2pi).ne (by
    simpa [z, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hz1)
  have hzpow : z ^ (N + 1) = 1 := by
    dsimp only [z]; rw [← Complex.exp_nat_mul]
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    rw [show ((N + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (a : ℂ) * (2 * (π : ℂ) * Complex.I) by dsimp only [θ]; push_cast; field_simp [hN1],
      Complex.exp_nat_mul_two_pi_mul_I]
  have hsum0 : ∑ k ∈ Finset.range (N + 1), z ^ k = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul, hzpow, sub_self])).resolve_right (sub_ne_zero.mpr hz_ne)
  rw [← Fin.sum_univ_eq_sum_range] at hsum0; convert hsum0 using 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; dsimp only [θ]; push_cast; ring

/-- `todaModeCos N a ∈ todaFieldSubspace N` for `1 ≤ a ≤ N`. -/
theorem todaModeCos_mem_todaFieldSubspace {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    todaModeCos N a ∈ todaFieldSubspace N := by
  rw [mem_todaFieldSubspace]
  have h := congrArg Complex.re (sum_exp_mode_eq_zero ha1 haN)
  simp_rw [Complex.re_sum, Complex.exp_ofReal_mul_I_re] at h; simpa only [todaModeCos_apply]

/-- `todaModeSin N a ∈ todaFieldSubspace N` for `1 ≤ a ≤ N`. -/
theorem todaModeSin_mem_todaFieldSubspace {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    todaModeSin N a ∈ todaFieldSubspace N := by
  rw [mem_todaFieldSubspace]
  have h := congrArg Complex.im (sum_exp_mode_eq_zero ha1 haN)
  simp_rw [Complex.im_sum, Complex.exp_ofReal_mul_I_im] at h; simpa only [todaModeSin_apply]

/-- Combined squared norm `‖todaModeCos N a‖^2 + ‖todaModeSin N a‖^2 = N + 1` (hence nonzero). -/
theorem todaModeCos_norm_sq_add_todaModeSin_norm_sq (N a : ℕ) :
    ‖todaModeCos N a‖ ^ 2 + ‖todaModeSin N a‖ ^ 2 = (N : ℝ) + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  simp_rw [todaModeCos_apply, todaModeSin_apply, Real.cos_sq_add_sin_sq]; simp

/-- The cosine Fourier mode `todaModeCos N a` is never zero (its `0`-th coordinate is `1`). -/
theorem todaModeCos_ne_zero (N a : ℕ) : todaModeCos N a ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (N + 1)) ↦ v 0) h
  simp [todaModeCos_apply] at h0

private lemma mode_shift_succ (N a : ℕ) (j : Fin (N + 1)) :
    ∃ m : ℤ, 2 * π * (a : ℝ) * ((j + 1 : Fin (N + 1)) : ℝ) / ((N : ℝ) + 1) =
      2 * π * (a : ℝ) * (j : ℝ) / ((N : ℝ) + 1) + 2 * π * (a : ℝ) / ((N : ℝ) + 1) +
        m * (2 * π) := by
  rcases N with _ | n
  · refine ⟨-a, ?_⟩; rw [Fin.eq_zero (j + 1), Fin.eq_zero j]; push_cast; ring
  have hN1 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  by_cases hj : j.val + 1 < n + 2
  · refine ⟨0, ?_⟩
    rw [show (j + 1 : Fin (n + 2)).val = j.val + 1 by simp [Fin.val_add, Nat.mod_eq_of_lt hj]]
    push_cast; ring
  · refine ⟨-a, ?_⟩; have hj_eq : j.val = n + 1 := by omega
    rw [show (j + 1 : Fin (n + 2)) = 0 by ext; simp [Fin.val_add, hj_eq, Nat.mod_self],
      Fin.val_zero, hj_eq]; push_cast; field_simp [hN1]; ring

private lemma mode_shift_pred (N a : ℕ) (j : Fin (N + 1)) :
    ∃ m : ℤ, 2 * π * (a : ℝ) * ((j - 1 : Fin (N + 1)) : ℝ) / ((N : ℝ) + 1) =
      2 * π * (a : ℝ) * (j : ℝ) / ((N : ℝ) + 1) - 2 * π * (a : ℝ) / ((N : ℝ) + 1) +
        m * (2 * π) := by
  rcases N with _ | n
  · refine ⟨a, ?_⟩; rw [Fin.eq_zero (j - 1), Fin.eq_zero j]; push_cast; ring
  have hN1 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  by_cases hj : j = 0
  · refine ⟨a, ?_⟩; subst hj
    rw [show (0 - 1 : Fin (n + 2)).val = n + 1 by simp, Fin.val_zero]
    push_cast; field_simp [hN1]; ring
  · refine ⟨0, ?_⟩; have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
    rw [Fin.val_sub_one_of_ne_zero hj, Nat.cast_sub hjpos, Nat.cast_one]; ring

private lemma one_sub_cos_eq (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h2 := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- `todaModeCos N a` is an eigenvector of `todaMassOperator N μ b` with eigenvalue
`todaMassSq N μ b a` (Section V.C, eqs. `MassMatrix, masses`). -/
theorem todaMassOperator_todaModeCos (N a : ℕ) (μ b : ℝ) :
    todaMassOperator N μ b (todaModeCos N a) = todaMassSq N μ b a • todaModeCos N a := by
  ext j; rw [todaMassOperator_apply_coord, PiLp.smul_apply, smul_eq_mul, todaMassSq]
  simp only [todaModeCos_apply]
  set x : ℝ := 2 * π * (a : ℝ) * (j : ℝ) / ((N : ℝ) + 1)
  set θ : ℝ := 2 * π * (a : ℝ) / ((N : ℝ) + 1)
  obtain ⟨ms, hms⟩ := mode_shift_succ N a j; obtain ⟨mp, hmp⟩ := mode_shift_pred N a j
  rw [hms, Real.cos_add_int_mul_two_pi, hmp, Real.cos_add_int_mul_two_pi]
  have hsum : Real.cos (x + θ) + Real.cos (x - θ) = 2 * Real.cos x * Real.cos θ := by
    rw [Real.cos_add, Real.cos_sub]; ring
  rw [show 2 * Real.cos x - Real.cos (x + θ) - Real.cos (x - θ) =
      2 * Real.cos x * (1 - Real.cos θ) by linear_combination -hsum,
    one_sub_cos_eq, show θ / 2 = (a : ℝ) * π / ((N : ℝ) + 1) by dsimp only [θ]; ring]; ring

/-- `todaModeSin N a` is an eigenvector of `todaMassOperator N μ b` with eigenvalue
`todaMassSq N μ b a` (Section V.C, eqs. `MassMatrix, masses`). -/
theorem todaMassOperator_todaModeSin (N a : ℕ) (μ b : ℝ) :
    todaMassOperator N μ b (todaModeSin N a) = todaMassSq N μ b a • todaModeSin N a := by
  ext j; rw [todaMassOperator_apply_coord, PiLp.smul_apply, smul_eq_mul, todaMassSq]
  simp only [todaModeSin_apply]
  set x : ℝ := 2 * π * (a : ℝ) * (j : ℝ) / ((N : ℝ) + 1)
  set θ : ℝ := 2 * π * (a : ℝ) / ((N : ℝ) + 1)
  obtain ⟨ms, hms⟩ := mode_shift_succ N a j; obtain ⟨mp, hmp⟩ := mode_shift_pred N a j
  rw [hms, Real.sin_add_int_mul_two_pi, hmp, Real.sin_add_int_mul_two_pi]
  have hsum : Real.sin (x + θ) + Real.sin (x - θ) = 2 * Real.sin x * Real.cos θ := by
    rw [Real.sin_add, Real.sin_sub]; ring
  rw [show 2 * Real.sin x - Real.sin (x + θ) - Real.sin (x - θ) =
      2 * Real.sin x * (1 - Real.cos θ) by linear_combination -hsum,
    one_sub_cos_eq, show θ / 2 = (a : ℝ) * π / ((N : ℝ) + 1) by dsimp only [θ]; ring]; ring

/-! ### Exact S-matrix, vacuum energy, duality, maximum at `b = 1`, and asymptotics -/

/-- Dual Coxeter number `h = N + 1` for affine `A_N = SU(N + 1)` Toda (Sec. V.C, eq. `S11`). -/
def todaDualCoxeter (N : ℕ) : ℝ := (N : ℝ) + 1

@[simp] theorem todaDualCoxeter_apply (N : ℕ) : todaDualCoxeter N = (N : ℝ) + 1 := by
  rw [todaDualCoxeter]

/-- Quantum coupling parameter `γ = b^2 / (1 + b^2)` (Section V.C, eq. `S11`). -/
noncomputable def todaGamma (b : ℝ) : ℝ := b ^ 2 / (1 + b ^ 2)

@[simp] theorem todaGamma_apply (b : ℝ) : todaGamma b = b ^ 2 / (1 + b ^ 2) := by rw [todaGamma]

private lemma todaGamma_pos {b : ℝ} (hb : b ≠ 0) : 0 < todaGamma b :=
  div_pos (sq_pos_of_ne_zero hb) (by positivity)

private lemma todaGamma_lt_one (b : ℝ) : todaGamma b < 1 := by
  rw [todaGamma, div_lt_one (by positivity)]; linarith

private lemma todaGamma_inv {b : ℝ} (hb : b ≠ 0) : todaGamma b⁻¹ = 1 - todaGamma b := by
  rw [todaGamma, todaGamma]; have hden : 1 + b ^ 2 ≠ 0 := by positivity
  field_simp [hb, hden]; ring

/-- Resonance list `[2 / h, -2 γ / h, 2 (γ - 1) / h]` for `S_{11}` (Sec. V.C, eq. `S11`). -/
noncomputable def todaResonances (N : ℕ) (b : ℝ) : List ℝ :=
  [2 / todaDualCoxeter N, -(2 * todaGamma b / todaDualCoxeter N),
    2 * (todaGamma b - 1) / todaDualCoxeter N]

@[simp] theorem todaResonances_apply (N : ℕ) (b : ℝ) :
    todaResonances N b = [2 / todaDualCoxeter N, -(2 * todaGamma b / todaDualCoxeter N),
      2 * (todaGamma b - 1) / todaDualCoxeter N] := by rw [todaResonances]

/-- Lightest-particle two-body S-matrix `S_{11}(θ)` of affine `A_N` Toda (Sec. V.C, eq. `S11`). -/
noncomputable def todaS11 (N : ℕ) (b : ℝ) (θ : ℂ) : ℂ := diagS (todaResonances N b) θ

@[simp] theorem todaS11_apply (N : ℕ) (b : ℝ) (θ : ℂ) :
    todaS11 N b θ = diagS (todaResonances N b) θ := by rw [todaS11]

/-- Zero-rapidity value `S_{11}(0) = (-1)^3 = -1` for `N ≥ 1` and `b ≠ 0` (eqs. `Ss, S11`). -/
theorem todaS11_zero {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : b ≠ 0) : todaS11 N b 0 = -1 := by
  have hh_ge2 : (2 : ℝ) ≤ todaDualCoxeter N := by
    rw [todaDualCoxeter]; exact_mod_cast (by omega : 2 ≤ N + 1)
  have hh_pos : 0 < todaDualCoxeter N := by linarith
  have hsin_div : ∀ c : ℝ, 0 < c → c ≤ 1 → Real.sin (π * c / todaDualCoxeter N) ≠ 0 :=
    fun c hc0 hc1 ↦ (Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_le_div_of_nonneg_right
      (mul_le_of_le_one_right Real.pi_pos.le hc1) hh_pos.le).trans_lt
      (div_lt_self Real.pi_pos (by linarith)))).ne'
  have hsin_nz : ∀ α ∈ todaResonances N b, Real.sin (π * α / 2) ≠ 0 := by
    intro α hα; simp only [todaResonances, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl
    · rw [show π * (2 / todaDualCoxeter N) / 2 = π * 1 / todaDualCoxeter N by ring]
      exact hsin_div 1 zero_lt_one le_rfl
    · rw [show π * -(2 * todaGamma b / todaDualCoxeter N) / 2 =
          -(π * todaGamma b / todaDualCoxeter N) by ring, Real.sin_neg, neg_ne_zero]
      exact hsin_div (todaGamma b) (todaGamma_pos hb) (todaGamma_lt_one b).le
    · rw [show π * (2 * (todaGamma b - 1) / todaDualCoxeter N) / 2 =
          -(π * (1 - todaGamma b) / todaDualCoxeter N) by ring, Real.sin_neg, neg_ne_zero]
      exact hsin_div (1 - todaGamma b) (sub_pos.mpr (todaGamma_lt_one b))
        (by linarith [todaGamma_pos hb])
  rw [todaS11, diagS_zero hsin_nz]; norm_num [todaResonances]

/-- Closed-form TBA coupling `gcal = -8 sin(π/h) sin(π γ/h) sin(π(1-γ)/h)` (eq. `Toda1`). -/
noncomputable def todaGcal (N : ℕ) (b : ℝ) : ℝ :=
  -8 * Real.sin (π / todaDualCoxeter N) * Real.sin (π * todaGamma b / todaDualCoxeter N) *
    Real.sin (π * (1 - todaGamma b) / todaDualCoxeter N)

@[simp] theorem todaGcal_apply (N : ℕ) (b : ℝ) :
    todaGcal N b = -8 * Real.sin (π / todaDualCoxeter N) *
      Real.sin (π * todaGamma b / todaDualCoxeter N) *
      Real.sin (π * (1 - todaGamma b) / todaDualCoxeter N) := by rw [todaGcal]

/-- Identity `gcalOfResonances (todaResonances N b) = todaGcal N b` (Section V.C, eq. `Toda1`). -/
theorem gcalOfResonances_todaResonances (N : ℕ) (b : ℝ) :
    gcalOfResonances (todaResonances N b) = todaGcal N b := by
  rw [gcalOfResonances_apply, todaResonances, todaGcal]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set A : ℝ := π / todaDualCoxeter N
  set B : ℝ := π * todaGamma b / todaDualCoxeter N
  set C : ℝ := π * (1 - todaGamma b) / todaDualCoxeter N
  have hBC : B + C = A := by dsimp only [A, B, C]; ring
  rw [show π * (2 / todaDualCoxeter N) = 2 * (B + C) by rw [hBC]; dsimp only [A]; ring,
    show π * -(2 * todaGamma b / todaDualCoxeter N) = -(2 * B) by dsimp only [B]; ring,
    show π * (2 * (todaGamma b - 1) / todaDualCoxeter N) = -(2 * C) by dsimp only [C]; ring,
    Real.sin_neg, Real.sin_neg, ← hBC, Real.sin_two_mul (B + C), Real.sin_two_mul B,
    Real.sin_two_mul C, Real.sin_add, Real.cos_add]
  linear_combination 4 * Real.sin B * Real.cos B * Real.sin_sq_add_cos_sq C +
    4 * Real.cos C * Real.sin C * Real.sin_sq_add_cos_sq B

/-- Exact vacuum energy `ρ_vac = -m_1^2 / (16 sin(π/h) sin(π γ/h) sin(π(1-γ)/h))`
(Section V.C, eq. `gcalToda2`). -/
noncomputable def rhovacToda (N : ℕ) (m₁ b : ℝ) : ℝ :=
  -(m₁ ^ 2 / (16 * Real.sin (π / todaDualCoxeter N) *
    Real.sin (π * todaGamma b / todaDualCoxeter N) *
    Real.sin (π * (1 - todaGamma b) / todaDualCoxeter N)))

@[simp] theorem rhovacToda_apply (N : ℕ) (m₁ b : ℝ) :
    rhovacToda N m₁ b = -(m₁ ^ 2 / (16 * Real.sin (π / todaDualCoxeter N) *
      Real.sin (π * todaGamma b / todaDualCoxeter N) *
      Real.sin (π * (1 - todaGamma b) / todaDualCoxeter N))) := by rw [rhovacToda]

private lemma todaSinProd_pos {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : b ≠ 0) :
    0 < Real.sin (π / todaDualCoxeter N) * Real.sin (π * todaGamma b / todaDualCoxeter N) *
      Real.sin (π * (1 - todaGamma b) / todaDualCoxeter N) := by
  have hh_ge2 : (2 : ℝ) ≤ todaDualCoxeter N := by
    rw [todaDualCoxeter]; exact_mod_cast (by omega : 2 ≤ N + 1)
  have hh_pos : 0 < todaDualCoxeter N := by linarith
  have hγ0 := todaGamma_pos hb; have hγ_lt := todaGamma_lt_one b
  have h1 := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hh_pos)
    (div_lt_self Real.pi_pos (by linarith))
  have h2 := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_div_of_pos_right (mul_lt_of_lt_one_right Real.pi_pos hγ_lt) hh_pos).trans
      (div_lt_self Real.pi_pos (by linarith)))
  have h3 := Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by linarith)) hh_pos)
    ((div_lt_div_of_pos_right (mul_lt_of_lt_one_right Real.pi_pos
      (by linarith : 1 - todaGamma b < 1)) hh_pos).trans (div_lt_self Real.pi_pos (by linarith)))
  exact mul_pos (mul_pos h1 h2) h3

/-- Identification of `rhovacToda N m₁ b` with `vacuumEnergy 2 (-3 / (π * todaGcal N b)) m₁`
for `1 ≤ N` and `b ≠ 0` (Section V.C, eqs. `Toda1, gcalToda2`). -/
theorem rhovacToda_eq_diagTBA {N : ℕ} (hN : 1 ≤ N) (m₁ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    rhovacToda N m₁ b = vacuumEnergy 2 (-3 / (π * todaGcal N b)) m₁ := by
  have hprod := todaSinProd_pos hN hb
  have hgcal_ne : todaGcal N b ≠ 0 := by rw [todaGcal]; nlinarith
  rw [vacuumEnergy_two_diagTBA hgcal_ne m₁, rhovacToda, todaGcal]; ring

/-- Strict negativity `rhovacToda N m₁ b < 0` for `1 ≤ N`, `m₁ ≠ 0`, `b ≠ 0` (line 1423). -/
theorem rhovacToda_neg {N : ℕ} (hN : 1 ≤ N) {m₁ b : ℝ} (hm : m₁ ≠ 0) (hb : b ≠ 0) :
    rhovacToda N m₁ b < 0 := by
  have hprod := todaSinProd_pos hN hb
  rw [rhovacToda]; exact neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hm) (by nlinarith))

/-- Strong-weak coupling duality `ρ_vac(b⁻¹) = ρ_vac(b)` for `b ≠ 0` (line 1429). -/
theorem rhovacToda_duality (N : ℕ) (m₁ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    rhovacToda N m₁ b⁻¹ = rhovacToda N m₁ b := by
  rw [rhovacToda, rhovacToda, todaGamma_inv hb, sub_sub_cancel]; ring_nf

/-- Strict maximum at `b = 1`: `rhovacToda N m₁ b < rhovacToda N m₁ 1` for `1 ≤ N`, `m₁ ≠ 0`,
`0 < b`, `b ≠ 1` (Section V.C, lines 1425–1431). -/
theorem rhovacToda_lt_one {N : ℕ} (hN : 1 ≤ N) {m₁ b : ℝ} (hm : m₁ ≠ 0)
    (hb : 0 < b) (hb1 : b ≠ 1) : rhovacToda N m₁ b < rhovacToda N m₁ 1 := by
  have hh_ge2 : (2 : ℝ) ≤ todaDualCoxeter N := by
    rw [todaDualCoxeter]; exact_mod_cast (by omega : 2 ≤ N + 1)
  have hh_pos : 0 < todaDualCoxeter N := by linarith
  have hγ_half : todaGamma 1 = 1 / 2 := by rw [todaGamma]; norm_num
  have hγ_ne : todaGamma b ≠ 1 / 2 := fun h ↦ by
    rw [todaGamma] at h
    have h1 := (div_eq_iff (by positivity : 1 + b ^ 2 ≠ 0)).mp h
    have h2 : (b - 1) * (b + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with hbm1 | hbp1
    · exact hb1 (sub_eq_zero.mp hbm1)
    · linarith
  set A : ℝ := π / todaDualCoxeter N
  set B : ℝ := π * todaGamma b / todaDualCoxeter N
  set C : ℝ := π * (1 - todaGamma b) / todaDualCoxeter N
  set D : ℝ := π * (2 * todaGamma b - 1) / todaDualCoxeter N
  have hD_ne : D ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero (by intro h; apply hγ_ne; linarith)) hh_pos.ne'
  have hD_abs : |D| < π / 2 := by
    have hγ0 := todaGamma_pos hb.ne'; have hγ1 := todaGamma_lt_one b
    have habs : |2 * todaGamma b - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [show D = A * (2 * todaGamma b - 1) by dsimp only [A, D]; ring, abs_mul,
      abs_of_pos (div_pos Real.pi_pos hh_pos)]
    calc A * |2 * todaGamma b - 1| < A * 1 := mul_lt_mul_of_pos_left habs (by positivity)
      _ ≤ π / 2 := by
        rw [mul_one]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hh_ge2
  have hcos_lt : Real.cos D < 1 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hD_abs
    rcases lt_or_gt_of_ne hD_ne with hlt | hgt
    · rw [← Real.cos_neg]; exact cos_lt_one_of_Ioo (neg_pos.mpr hlt) (by linarith [Real.pi_pos])
    · exact cos_lt_one_of_Ioo hgt (by linarith [Real.pi_pos])
  have hprod_lt : Real.sin B * Real.sin C < Real.sin (A / 2) * Real.sin (A / 2) := by
    have h2BC : 2 * Real.sin B * Real.sin C = Real.cos D - Real.cos A := by
      rw [Real.two_mul_sin_mul_sin, show B - C = D by dsimp only [B, C, D]; ring,
        show B + C = A by dsimp only [A, B, C]; ring]
    have h2AA : 2 * Real.sin (A / 2) * Real.sin (A / 2) = 1 - Real.cos A := by
      rw [Real.two_mul_sin_mul_sin, sub_self, Real.cos_zero, add_halves]
    linarith
  have hsinA := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hh_pos)
    (div_lt_self Real.pi_pos (by linarith))
  have hden_b_pos : 0 < 16 * Real.sin A * Real.sin B * Real.sin C := by
    have := todaSinProd_pos hN hb.ne'; dsimp only [A, B, C] at this ⊢; nlinarith
  have hden_lt : 16 * Real.sin A * Real.sin B * Real.sin C <
      16 * Real.sin A * Real.sin (A / 2) * Real.sin (A / 2) := by
    have h16A : 0 < 16 * Real.sin A := by positivity
    nlinarith
  rw [rhovacToda, rhovacToda, hγ_half]
  change -(m₁ ^ 2 / (16 * Real.sin A * Real.sin B * Real.sin C)) <
    -(m₁ ^ 2 / (16 * Real.sin A * Real.sin (π * (1 / 2) / todaDualCoxeter N) *
      Real.sin (π * (1 - 1 / 2) / todaDualCoxeter N)))
  rw [show π * (1 / 2 : ℝ) / todaDualCoxeter N = A / 2 by dsimp only [A]; ring,
    show π * (1 - (1 / 2 : ℝ)) / todaDualCoxeter N = A / 2 by dsimp only [A]; ring]
  exact neg_lt_neg (div_lt_div_of_pos_left (sq_pos_of_ne_zero hm) hden_b_pos hden_lt)

/-- Global maximum at `b = 1` for all `b > 0` (`1 ≤ N`): `rhovacToda N m₁ b ≤ rhovacToda N m₁ 1`
(Section V.C, lines 1425–1431). -/
theorem rhovacToda_le_one {N : ℕ} (hN : 1 ≤ N) (m₁ : ℝ) {b : ℝ} (hb : 0 < b) :
    rhovacToda N m₁ b ≤ rhovacToda N m₁ 1 := by
  rcases eq_or_ne m₁ 0 with rfl | hm; · simp [rhovacToda]
  rcases eq_or_ne b 1 with rfl | hb1; · exact le_rfl
  exact (rhovacToda_lt_one hN hm hb hb1).le

/-- Weak-coupling limit `b^2 ρ_vac → -(N + 1) m_1^2 / (16 π sin^2(π / (N + 1)))` as `b → 0`
(Section V.C, eq. `semi`). -/
theorem rhovacToda_weak_coupling_limit {N : ℕ} (hN : 1 ≤ N) (m₁ : ℝ) :
    Tendsto (fun b : ℝ ↦ b ^ 2 * rhovacToda N m₁ b) (𝓝[≠] 0)
      (𝓝 (-((N : ℝ) + 1) * m₁ ^ 2 / (16 * π * Real.sin (π / ((N : ℝ) + 1)) ^ 2))) := by
  set h : ℝ := todaDualCoxeter N
  have hh_ge2 : (2 : ℝ) ≤ h := by
    dsimp only [h, todaDualCoxeter]; exact_mod_cast (by omega : 2 ≤ N + 1)
  have hh_pos : 0 < h := by linarith
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hh_pos)
    (div_lt_self Real.pi_pos (by linarith))
  have hγ_tend : Tendsto todaGamma (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt todaGamma 0 := by
      unfold todaGamma
      exact (continuousAt_id.pow 2).div (continuousAt_const.add (continuousAt_id.pow 2))
        (by norm_num)
    simpa [todaGamma] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have harg_tend : Tendsto (fun b : ℝ ↦ π * todaGamma b / h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hγ_tend.const_mul π).div_const h, by
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact (div_pos (mul_pos Real.pi_pos (todaGamma_pos hb)) hh_pos).ne'⟩
  have hsinc : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hfac_tend : Tendsto (fun b : ℝ ↦ π / (h * (1 + b ^ 2))) (𝓝[≠] 0) (𝓝 (π / h)) := by
    have hc : ContinuousAt (fun b : ℝ ↦ π / (h * (1 + b ^ 2))) 0 := continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))) (by positivity)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsin_c_tend : Tendsto (fun b : ℝ ↦ Real.sin (π * (1 - todaGamma b) / h)) (𝓝[≠] 0)
      (𝓝 (Real.sin (π / h))) := Real.continuous_sin.continuousAt.tendsto.comp (by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hγ_tend).const_mul π).div_const h)
  have hden_tend : Tendsto (fun b : ℝ ↦ 16 * Real.sin (π / h) *
      ((Real.sin (π * todaGamma b / h) / (π * todaGamma b / h)) * (π / (h * (1 + b ^ 2)))) *
      Real.sin (π * (1 - todaGamma b) / h)) (𝓝[≠] 0)
      (𝓝 (16 * Real.sin (π / h) * (1 * (π / h)) * Real.sin (π / h))) :=
    (tendsto_const_nhds.mul ((hsinc.comp harg_tend).mul hfac_tend)).mul hsin_c_tend
  have hev : (fun b : ℝ ↦ b ^ 2 * rhovacToda N m₁ b) =ᶠ[𝓝[≠] 0]
      (fun b : ℝ ↦ -(m₁ ^ 2) / (16 * Real.sin (π / h) *
        ((Real.sin (π * todaGamma b / h) / (π * todaGamma b / h)) * (π / (h * (1 + b ^ 2)))) *
        Real.sin (π * (1 - todaGamma b) / h))) := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hden1 : 1 + b ^ 2 ≠ 0 := by positivity
    rw [rhovacToda, todaGamma]; change b ^ 2 * -(m₁ ^ 2 / (16 * Real.sin (π / h) *
      Real.sin (π * (b ^ 2 / (1 + b ^ 2)) / h) *
      Real.sin (π * (1 - b ^ 2 / (1 + b ^ 2)) / h))) = _
    field_simp [hb, hden1, hh_pos.ne', Real.pi_ne_zero]
  refine (((tendsto_const_nhds (x := -(m₁ ^ 2))).div hden_tend (by positivity)).congr'
    hev.symm).trans_eq ?_
  dsimp only [h, todaDualCoxeter]; field_simp [hh_pos.ne']

/-- Semi-classical matching between the classical minimum `(N + 1) μ` and the weak-coupling limit
when `m_1^2 = todaMassSq N μ b 1` (Section V.C, eqs. `masses, semi, rhovacClass`). -/
theorem todaSemiclassical_mass_match {N : ℕ} (hN : 1 ≤ N) {μ b m₁ : ℝ} (hb : b ≠ 0)
    (hm : m₁ ^ 2 = todaMassSq N μ b 1) :
    ((N : ℝ) + 1) * μ =
      ((N : ℝ) + 1) * m₁ ^ 2 / (16 * π * b ^ 2 * Real.sin (π / ((N : ℝ) + 1)) ^ 2) := by
  have hh_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hh_ge2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ N + 1)
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hh_pos)
    (div_lt_self Real.pi_pos (by linarith))
  rw [hm, todaMassSq]; simp only [Nat.cast_one, one_mul]
  field_simp [Real.pi_ne_zero, hb, hsin_pos.ne']

/-- Closed form for `N = 1` (sinh-Gordon): `ρ_vac = -m_1^2 / (8 sin(π b^2 / (1 + b^2)))`. -/
theorem rhovacToda_one_eq (m₁ b : ℝ) :
    rhovacToda 1 m₁ b = -(m₁ ^ 2 / (8 * Real.sin (π * b ^ 2 / (1 + b ^ 2)))) := by
  rw [rhovacToda, todaDualCoxeter, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Real.sin_pi_div_two,
    mul_one, show π * (1 - todaGamma b) / 2 = π / 2 - π * todaGamma b / 2 by ring,
    Real.sin_pi_div_two_sub]
  have h2s := Real.sin_two_mul (π * todaGamma b / 2)
  rw [show 2 * (π * todaGamma b / 2) = π * todaGamma b by ring] at h2s
  rw [show 16 * Real.sin (π * todaGamma b / 2) * Real.cos (π * todaGamma b / 2) =
    8 * Real.sin (π * todaGamma b) by linarith, todaGamma,
    show π * (b ^ 2 / (1 + b ^ 2)) = π * b ^ 2 / (1 + b ^ 2) by ring]

private lemma nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : 0 ≤ f 0) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  hf0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf x).deriv]; rw [interior_Ici] at hx; exact hf' x hx.le)
    (by simp) ht ht)

private lemma abs_sin_sub_quintic_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)| ≤ t ^ 7 / 5040 := by
  have hc4 : ∀ x, 0 ≤ x → 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x := fun x hx ↦
    nonneg_of_deriv_nonneg (fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
      (fun y ↦ Real.sin y - (y - y ^ 3 / 6)) (fun y ↦
        ((((hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 y).div_const 2)).fun_add
          ((hasDerivAt_pow 4 y).div_const 24)).fun_sub (Real.hasDerivAt_cos y)).congr_deriv
          (by ring)) (by norm_num [Real.cos_zero])
      (fun y hy ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube hy)) hx
  have hs5 : ∀ x, 0 ≤ x → 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x := fun x hx ↦
    nonneg_of_deriv_nonneg (fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y)
      (fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (fun y ↦
        ((((hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 3 y).div_const 6)).fun_add
          ((hasDerivAt_pow 5 y).div_const 120)).fun_sub (Real.hasDerivAt_sin y)).congr_deriv
          (by ring)) (by norm_num [Real.sin_zero]) hc4 hx
  have hc6 : ∀ x, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    fun x hx ↦ nonneg_of_deriv_nonneg
      (fun y ↦ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
      (fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y) (fun y ↦
        ((Real.hasDerivAt_cos y).fun_sub
          ((((hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 y).div_const 2)).fun_add
            ((hasDerivAt_pow 4 y).div_const 24)).fun_sub
            ((hasDerivAt_pow 6 y).div_const 720))).congr_deriv (by ring))
      (by norm_num [Real.cos_zero]) hs5 hx
  have hs7 : 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    nonneg_of_deriv_nonneg (fun y ↦ Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
      (fun y ↦ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)) (fun y ↦
        ((Real.hasDerivAt_sin y).fun_sub
          ((((hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 3 y).div_const 6)).fun_add
            ((hasDerivAt_pow 5 y).div_const 120)).fun_sub
            ((hasDerivAt_pow 7 y).div_const 5040))).congr_deriv (by ring))
      (by norm_num [Real.sin_zero]) hc6 ht
  exact abs_le.mpr ⟨by linarith, by linarith [hs5 t ht]⟩

/-- Sharp `O(b^8)` asymptotic expansion of the `N = 1` (sinh-Gordon) vacuum energy density as
`b → 0` (Section V.C, eq. `shGasym`, with the exact signs on the subleading terms):
`ρ_vac = -m_1^2 (1/(8 π b^2) + 1/(8 π) + π b^2/48 - π b^4/48 + (60 + 7 π^2) π b^6/2880) + O(b^8)`.
-/
theorem rhovacToda_one_taylor (m₁ : ℝ) :
    (fun b : ℝ ↦ rhovacToda 1 m₁ b -
      (-m₁ ^ 2 * (1 / (8 * π * b ^ 2) + 1 / (8 * π) + π * b ^ 2 / 48 -
        π * b ^ 4 / 48 + (60 + 7 * π ^ 2) * π * b ^ 6 / 2880))) =O[𝓝[≠] (0 : ℝ)]
      fun b ↦ b ^ 8 := by
  let C_rem : ℝ := m₁ ^ 2 * (π / 16 * π ^ 5 + π / 48 + 49 * π ^ 3 / 2880)
  refine Asymptotics.isBigO_iff.mpr ⟨C_rem, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with b hmem hb
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  set x : ℝ := b ^ 2
  have hx_pos : 0 < x := sq_pos_of_ne_zero hb
  have hx_lt : x < 1 / 4 := by
    have hsq : |b| ^ 2 < (1 / 2 : ℝ) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg b]) hmem
    norm_num at hsq; simpa [x, sq_abs] using hsq
  have h1px_ge1 : 1 ≤ 1 + x := by linarith
  have h1px_ne : 1 + x ≠ 0 := by linarith
  set t : ℝ := π * x / (1 + x)
  have ht_pos : 0 < t := div_pos (mul_pos Real.pi_pos hx_pos) (by linarith)
  have ht_le_pix : t ≤ π * x := div_le_self (mul_nonneg Real.pi_pos.le hx_pos.le) h1px_ge1
  have ht_lt_one : t < 1 := ht_le_pix.trans_lt (by nlinarith [Real.pi_lt_four])
  have ht_le_pi2 : t ≤ π / 2 := ht_le_pix.trans (by nlinarith [Real.pi_pos])
  have hsin_ge : 2 / π * t ≤ Real.sin t := Real.mul_le_sin ht_pos.le ht_le_pi2
  have hsin_pos : 0 < Real.sin t := lt_of_lt_of_le (by positivity) hsin_ge
  set R_sin : ℝ := Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)
  have hR_sin := abs_sin_sub_quintic_le ht_pos.le
  have hnum_abs : |t - Real.sin t * (1 + t ^ 2 / 6 + 7 * t ^ 4 / 360)| ≤ t ^ 7 := by
    rw [show t - Real.sin t * (1 + t ^ 2 / 6 + 7 * t ^ 4 / 360) =
      t ^ 7 / 540 - 7 * t ^ 9 / 43200 - R_sin * (1 + t ^ 2 / 6 + 7 * t ^ 4 / 360) by
        dsimp only [R_sin]; ring]
    have ht7 : 0 ≤ t ^ 7 := pow_nonneg ht_pos.le 7
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht_pos.le ht_lt_one.le
    have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht_pos.le ht_lt_one.le
    have ht9 : t ^ 9 ≤ t ^ 7 :=
      calc t ^ 9 = t ^ 7 * t ^ 2 := by ring
        _ ≤ t ^ 7 * 1 := by gcongr
        _ = t ^ 7 := mul_one _
    have hpoly : |1 + t ^ 2 / 6 + 7 * t ^ 4 / 360| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have h1 := abs_sub (t ^ 7 / 540 - 7 * t ^ 9 / 43200) (R_sin * (1 + t ^ 2 / 6 + 7 * t ^ 4 / 360))
    have h2 := abs_sub (t ^ 7 / 540) (7 * t ^ 9 / 43200)
    rw [abs_mul] at h1
    have h3 : |R_sin| * |1 + t ^ 2 / 6 + 7 * t ^ 4 / 360| ≤ t ^ 7 / 5040 * 2 := by gcongr
    have h4 : |t ^ 7 / 540| = t ^ 7 / 540 := abs_of_nonneg (by positivity)
    have h5 : |7 * t ^ 9 / 43200| ≤ 7 * t ^ 7 / 43200 := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    linarith
  have hsin_err_abs : |1 / (8 * Real.sin t) - (1 / t + t / 6 + 7 * t ^ 3 / 360) / 8| ≤
      (π / 16 * π ^ 5) * x ^ 4 := by
    rw [show 1 / (8 * Real.sin t) - (1 / t + t / 6 + 7 * t ^ 3 / 360) / 8 =
        (t - Real.sin t * (1 + t ^ 2 / 6 + 7 * t ^ 4 / 360)) / (8 * t * Real.sin t) by
          field_simp [ht_pos.ne', hsin_pos.ne'],
      abs_div, abs_of_pos (by positivity : 0 < 8 * t * Real.sin t)]
    have hden_ge : 16 / π * t ^ 2 ≤ 8 * t * Real.sin t :=
      calc 16 / π * t ^ 2 = 8 * t * (2 / π * t) := by ring
        _ ≤ 8 * t * Real.sin t := by gcongr
    have ht5_le : t ^ 5 ≤ π ^ 5 * x ^ 4 := by
      have hx5 : x ^ 5 ≤ x ^ 4 := by nlinarith [pow_pos hx_pos 4]
      calc t ^ 5 ≤ (π * x) ^ 5 := pow_le_pow_left₀ ht_pos.le ht_le_pix 5
        _ = π ^ 5 * x ^ 5 := mul_pow _ _ 5
        _ ≤ π ^ 5 * x ^ 4 := by gcongr
    calc |t - Real.sin t * (1 + t ^ 2 / 6 + 7 * t ^ 4 / 360)| / (8 * t * Real.sin t)
        ≤ t ^ 7 / (16 / π * t ^ 2) := by gcongr
      _ = (π / 16) * t ^ 5 := by field_simp [ht_pos.ne', Real.pi_ne_zero]
      _ ≤ (π / 16) * (π ^ 5 * x ^ 4) := by gcongr
      _ = (π / 16 * π ^ 5) * x ^ 4 := by ring
  have halg1_abs :
      |t / 48 - (π * x / 48 - π * x ^ 2 / 48 + π * x ^ 3 / 48)| ≤ (π / 48) * x ^ 4 := by
    rw [show t / 48 - (π * x / 48 - π * x ^ 2 / 48 + π * x ^ 3 / 48) =
        -(π / 48 * x ^ 4 / (1 + x)) by dsimp only [t]; field_simp [h1px_ne]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) h1px_ge1
  have halg2_abs :
      |7 * t ^ 3 / 2880 - 7 * π ^ 3 * x ^ 3 / 2880| ≤ (49 * π ^ 3 / 2880) * x ^ 4 := by
    rw [show 7 * t ^ 3 / 2880 - 7 * π ^ 3 * x ^ 3 / 2880 =
        -(7 * π ^ 3 * x ^ 4 * (3 + 3 * x + x ^ 2) / (2880 * (1 + x) ^ 3)) by
          dsimp only [t]; field_simp [h1px_ne]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    have hpoly : 3 + 3 * x + x ^ 2 ≤ 7 := by nlinarith
    have hden3 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ h1px_ge1
    calc 7 * π ^ 3 * x ^ 4 * (3 + 3 * x + x ^ 2) / (2880 * (1 + x) ^ 3)
        ≤ 7 * π ^ 3 * x ^ 4 * 7 / (2880 * 1) := by gcongr
      _ = (49 * π ^ 3 / 2880) * x ^ 4 := by ring
  have h1t_id : (1 / t) / 8 = 1 / (8 * π * x) + 1 / (8 * π) := by
    dsimp only [t]; field_simp [Real.pi_ne_zero, hx_pos.ne', h1px_ne]
  have hdecomp :
      rhovacToda 1 m₁ b - (-m₁ ^ 2 * (1 / (8 * π * b ^ 2) + 1 / (8 * π) + π * b ^ 2 / 48 -
        π * b ^ 4 / 48 + (60 + 7 * π ^ 2) * π * b ^ 6 / 2880)) =
        -(m₁ ^ 2) * ((1 / (8 * Real.sin t) - (1 / t + t / 6 + 7 * t ^ 3 / 360) / 8) +
          (t / 48 - (π * x / 48 - π * x ^ 2 / 48 + π * x ^ 3 / 48)) +
          (7 * t ^ 3 / 2880 - 7 * π ^ 3 * x ^ 3 / 2880)) := by
    rw [rhovacToda_one_eq, show π * b ^ 2 / (1 + b ^ 2) = t by rfl,
      show (1 / t + t / 6 + 7 * t ^ 3 / 360) / 8 = (1 / t) / 8 + t / 48 + 7 * t ^ 3 / 2880 by ring,
      h1t_id]
    dsimp only [x]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdecomp, abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg m₁), show |b ^ 8| = x ^ 4 by
      rw [show b ^ 8 = x ^ 4 by dsimp only [x]; ring, abs_of_nonneg (by positivity)]]
  have htri := (abs_add_le _ (7 * t ^ 3 / 2880 - 7 * π ^ 3 * x ^ 3 / 2880)).trans
    (add_le_add_left (abs_add_le (1 / (8 * Real.sin t) - (1 / t + t / 6 + 7 * t ^ 3 / 360) / 8)
      (t / 48 - (π * x / 48 - π * x ^ 2 / 48 + π * x ^ 3 / 48))) _)
  calc m₁ ^ 2 * |(1 / (8 * Real.sin t) - (1 / t + t / 6 + 7 * t ^ 3 / 360) / 8) +
        (t / 48 - (π * x / 48 - π * x ^ 2 / 48 + π * x ^ 3 / 48)) +
        (7 * t ^ 3 / 2880 - 7 * π ^ 3 * x ^ 3 / 2880)|
      ≤ m₁ ^ 2 * (|1 / (8 * Real.sin t) - (1 / t + t / 6 + 7 * t ^ 3 / 360) / 8| +
          |t / 48 - (π * x / 48 - π * x ^ 2 / 48 + π * x ^ 3 / 48)| +
          |7 * t ^ 3 / 2880 - 7 * π ^ 3 * x ^ 3 / 2880|) := by gcongr
    _ ≤ C_rem * x ^ 4 := by dsimp only [C_rem]; nlinarith [sq_nonneg m₁]

end Papers.arxiv_2404_02350
