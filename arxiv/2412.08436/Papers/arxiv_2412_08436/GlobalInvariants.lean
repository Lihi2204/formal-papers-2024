/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08436.DuPlessisWall
public import Papers.arxiv_2412_08436.QuasiHomogeneous
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Projective Plane Curve Singularities, Global Tjurina Degree, and Bézout's Theorem

Global-to-local singularity and intersection theory for projective plane curves in
`ℙ²(ℂ) = Projectivization ℂ (Fin 3 → ℂ)`:
1. `projZeroLocus`, `projSingLocus`, Euler characterization, and multiplicative behavior;
2. Coordinate frames, `chartPoly`, `chartGerm`, `localGermAt`, `chartGerm_transition`, and
   frame independence of local Tjurina/Milnor numbers, intersection multiplicities, smooth
   branches, ordinary $r$-fold singularities, quasi-homogeneity, and $A_k$ singularities;
3. Global-to-local length theorem combining affine dehomogenization of stabilizing homogeneous
   ideals with Artinian Chinese remainder decomposition and Hilbert's Nullstellensatz over `ℂ`;
4. Finiteness of `projSingLocus`, `jacobianDegree f = totalTjurinaNumber f`, du Plessis--Wall and
   K. Saito global formulas, global Bézout's theorem, and complex witnesses.

## Source correspondence
Corresponds to Section 2 global invariants (`\tau(C) = \deg(J_f)`, `\tau(C) = \mu(C)`,
du Plessis--Wall) and global Bézout intersection counts used in Section 3 of `arXiv:2412.08436`
(`source.tex`, lines 151--196, 199--361).

## Formalization notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2412_08436
open Filter Finset Matrix MvPolynomial RingTheory.Sequence Topology
open Function (Bijective Injective Surjective)
open TauCeti (analyticGerms)
open scoped BigOperators MvPowerSeries
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "ℙ²" => Projectivization ℂ (Fin 3 → ℂ)
local notation "R₃" => MvPolynomial (Fin 3) ℂ
local notation "R₂" => MvPolynomial (Fin 2) ℂ
local notation "GL₃" => GL (Fin 3) ℂ
local notation "𝒪₂" => analyticGerms ℂ (0 : Fin 2 → ℂ)
local notation "𝔪₂" => IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))
local notation "𝔪_p" => MvPolynomial.idealOfVars (Fin 2) ℂ
local notation "𝒪_alg" => Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) ℂ)
local notation "𝔪_alg" =>
  IsLocalRing.maximalIdeal (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) ℂ))
local notation "𝒜₃" => homogeneousSubmodule (Fin 3) ℂ
local notation "HIdeal₃" => HomogeneousIdeal (homogeneousSubmodule (Fin 3) ℂ)

/-! ### 1. Projective plane zero locus and singular locus -/
section ProjectiveLoci
/-- Projective zero locus $V_+(f) \subseteq \mathbb{P}^2(\mathbb{C})$ of a ternary polynomial,
defined via `TauCeti.complexProjectiveZeroLocus`. -/
abbrev projZeroLocus (f : R₃) : Set ℙ² :=
  TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ f)
theorem projZeroLocus_def (f : R₃) :
    projZeroLocus f = TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ f) := rfl
theorem mem_projZeroLocus_iff {f : R₃} {p : ℙ²} :
    p ∈ projZeroLocus f ↔ ∀ v ∈ p.submodule, eval v f = 0 := by
  simp [projZeroLocus]
/-- For a homogeneous form `f` of degree `d`, `[v] ∈ V_+(f)` iff `eval v f = 0`. -/
theorem mem_projZeroLocus_mk {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d) (v : Fin 3 → ℂ)
    (hv : v ≠ 0) : Projectivization.mk ℂ v hv ∈ projZeroLocus f ↔ eval v f = 0 := by
  simp [projZeroLocus, TauCeti.complexProjectiveZeroLocus_mk_iff (fun _ : Unit ↦ hf)]
/-- For homogeneous `f`, `p ∈ projZeroLocus f` iff `eval p.rep f = 0`. -/
theorem mem_projZeroLocus_iff_eval_rep {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d) (p : ℙ²) :
    p ∈ projZeroLocus f ↔ eval p.rep f = 0 := by
  simp [projZeroLocus, TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep (fun _ : Unit ↦ hf)]
/-- Scaling by a nonzero constant preserves `projZeroLocus`. -/
theorem projZeroLocus_C_mul {c : ℂ} (hc : c ≠ 0) (f : R₃) :
    projZeroLocus (C c * f) = projZeroLocus f := by
  ext p; simp only [mem_projZeroLocus_iff, map_mul, eval_C, mul_eq_zero, hc, false_or]
/-- For homogeneous polynomials `f, g`, `V_+(f * g) = V_+(f) ∪ V_+(g)`. -/
theorem projZeroLocus_mul {d e : ℕ} {f g : R₃} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) :
    projZeroLocus (f * g) = projZeroLocus f ∪ projZeroLocus g := by
  ext p; rw [Set.mem_union, mem_projZeroLocus_iff_eval_rep (hf.mul hg),
    mem_projZeroLocus_iff_eval_rep hf, mem_projZeroLocus_iff_eval_rep hg, map_mul, mul_eq_zero]
/-- For a finite family of homogeneous polynomials, `V_+(∏ i ∈ s, F i) = ⋃ i ∈ s, V_+(F i)`. -/
theorem projZeroLocus_prod {ι : Type*} (s : Finset ι) {d : ι → ℕ} {F : ι → R₃}
    (hF : ∀ i ∈ s, (F i).IsHomogeneous (d i)) :
    projZeroLocus (∏ i ∈ s, F i) = ⋃ i ∈ s, projZeroLocus (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p; simp only [Finset.prod_empty, Finset.notMem_empty, Set.iUnion_of_empty,
      Set.iUnion_empty, Set.mem_empty_iff_false, iff_false]
    rw [mem_projZeroLocus_iff_eval_rep (isHomogeneous_one (Fin 3) ℂ), map_one]; exact one_ne_zero
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, projZeroLocus_mul (hF a (Finset.mem_insert_self a s))
      (IsHomogeneous.prod s F d fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.set_biUnion_insert]
/-- Projective singular locus `Sing(V_+(f)) = V_+(f) ∩ ⋂ i, V_+(∂_i f) ⊆ ℙ²(ℂ)`. -/
noncomputable def projSingLocus (f : R₃) : Set ℙ² :=
  projZeroLocus f ∩ ⋂ i : Fin 3, projZeroLocus (pderiv i f)
theorem projSingLocus_def (f : R₃) : projSingLocus f =
    projZeroLocus f ∩ ⋂ i : Fin 3, projZeroLocus (pderiv i f) := rfl
@[simp, grind =] theorem mem_projSingLocus_iff {f : R₃} {p : ℙ²} : p ∈ projSingLocus f ↔
    p ∈ projZeroLocus f ∧ ∀ i : Fin 3, p ∈ projZeroLocus (pderiv i f) := by simp [projSingLocus_def]
theorem projSingLocus_subset_projZeroLocus (f : R₃) : projSingLocus f ⊆ projZeroLocus f :=
  Set.inter_subset_left
/-- Euler characterization: for homogeneous `f` of degree `d ≥ 1`, `p ∈ projSingLocus f` iff all
three partial derivatives vanish at `p`. -/
theorem mem_projSingLocus_iff_forall_pderiv {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    {p : ℙ²} : p ∈ projSingLocus f ↔ ∀ i : Fin 3, p ∈ projZeroLocus (pderiv i f) := by
  rw [mem_projSingLocus_iff, and_iff_right_iff_imp]; intro hp
  rw [mem_projZeroLocus_iff_eval_rep hf]
  have heuler := congrArg (eval p.rep) hf.sum_X_mul_pderiv
  rw [map_sum, nsmul_eq_mul, map_mul, map_natCast, Finset.sum_eq_zero fun i _ ↦ by
    rw [map_mul, (mem_projZeroLocus_iff_eval_rep hf.pderiv p).mp (hp i), mul_zero]] at heuler
  exact (mul_eq_zero.mp heuler.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
end ProjectiveLoci

/-! ### 2. Projective frames, chart germs, transition, and frame independence -/
section FramesAndLocalGerms
/-- For `A ∈ GL₃(ℂ)`, `A *ᵥ ![0, 0, 1]` is nonzero. -/
theorem frameBaseVec_ne_zero (A : GL₃) : A.1 *ᵥ (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 := fun h0 ↦ by
  have h1 : (A⁻¹.1 *ᵥ (A.1 *ᵥ (![0, 0, 1] : Fin 3 → ℂ))) 2 = 0 := by rw [h0, mulVec_zero]; rfl
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at h1
  exact one_ne_zero h1
/-- `A ∈ GL₃(ℂ)` is a coordinate frame at `p ∈ ℙ²(ℂ)` if `A *ᵥ ![0, 0, 1]` represents `p`. -/
def IsFrameAt (A : GL₃) (p : ℙ²) : Prop :=
  Projectivization.mk ℂ (A.1 *ᵥ ![0, 0, 1]) (frameBaseVec_ne_zero A) = p
theorem isFrameAt_def (A : GL₃) (p : ℙ²) : IsFrameAt A p ↔
    Projectivization.mk ℂ (A.1 *ᵥ ![0, 0, 1]) (frameBaseVec_ne_zero A) = p := Iff.rfl
/-- Every point `p ∈ ℙ²(ℂ)` admits a projective coordinate frame `A ∈ GL₃(ℂ)`. -/
theorem exists_isFrameAt (p : ℙ²) : ∃ A : GL₃, IsFrameAt A p := by
  let v := p.rep
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, v i₀ ≠ 0 := by by_contra! hall; exact p.rep_ne_zero (funext hall)
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if j = 2 then v i else match i₀ with
    | 0 => if j = 0 then (if i = 1 then 1 else 0) else (if i = 2 then 1 else 0)
    | 1 => if j = 0 then (if i = 0 then 1 else 0) else (if i = 2 then 1 else 0)
    | 2 => if j = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)
  let A : GL₃ := Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr <| by
    fin_cases i₀ <;> dsimp at hi₀ <;> simp [M, Matrix.det_fin_three, hi₀])
  refine ⟨A, ((Projectivization.mk_eq_mk_iff ℂ _ _ _ p.rep_ne_zero).mpr ⟨1, ?_⟩).trans p.mk_rep⟩
  have hA : A.1 = M := rfl; ext i; simp [hA, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v]
/-- Canonical chosen frame `A ∈ GL₃(ℂ)` centered at `p ∈ ℙ²(ℂ)`. -/
noncomputable def frameAt (p : ℙ²) : GL₃ := (exists_isFrameAt p).choose
@[simp] theorem isFrameAt_frameAt (p : ℙ²) : IsFrameAt (frameAt p) p :=
  (exists_isFrameAt p).choose_spec
/-- Affine translation frame sending `(x, y, 1)` to `(x + c 0, y + c 1, 1)`. -/
def translationFrame (c : Fin 2 → ℂ) : GL₃ := ⟨Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 0, 2 => c 0 | 1, 2 => c 1 | _, _ => 0,
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 0, 2 => -c 0 | 1, 2 => -c 1 | _, _ => 0,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩
theorem chartPointVec_ne_zero (c : Fin 2 → ℂ) : (![c 0, c 1, 1] : Fin 3 → ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h 2)
theorem isFrameAt_translationFrame (c : Fin 2 → ℂ) : IsFrameAt (translationFrame c)
    (Projectivization.mk ℂ ![c 0, c 1, 1] (chartPointVec_ne_zero c)) :=
  (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
    ext i; fin_cases i <;> simp [translationFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
/-- Affine chart dehomogenization of `f ∈ ℂ[X₀, X₁, X₂]` in the frame `A ∈ GL₃(ℂ)`. -/
noncomputable def chartPoly (A : GL₃) (f : R₃) : R₂ :=
  aeval (fun i : Fin 3 ↦ C (A.1 i 0) * X 0 + C (A.1 i 1) * X 1 + C (A.1 i 2)) f
theorem chartPoly_def (A : GL₃) (f : R₃) : chartPoly A f =
    aeval (fun i : Fin 3 ↦ C (A.1 i 0) * X 0 + C (A.1 i 1) * X 1 + C (A.1 i 2)) f := rfl
@[simp, grind =] theorem chartPoly_one (A : GL₃) : chartPoly A 1 = 1 := map_one _
@[simp, grind =] theorem chartPoly_mul (A : GL₃) (f g : R₃) :
    chartPoly A (f * g) = chartPoly A f * chartPoly A g := map_mul _ f g
@[simp, grind =] theorem chartPoly_prod {ι : Type*} (A : GL₃) (s : Finset ι) (F : ι → R₃) :
    chartPoly A (∏ i ∈ s, F i) = ∏ i ∈ s, chartPoly A (F i) := map_prod _ F s
@[simp, grind =] theorem chartPoly_translationFrame (c : Fin 2 → ℂ) (f : R₃) :
    chartPoly (translationFrame c) f = aeval ![X 0 + C (c 0), X 1 + C (c 1), 1] f := by
  rw [chartPoly_def]; exact DFunLike.congr_fun
    (algHom_ext fun i ↦ by fin_cases i <;> simp [translationFrame]) f
private lemma eval_chartPoly (A : GL₃) (f : R₃) (z : Fin 2 → ℂ) :
    eval z (chartPoly A f) = eval (A.1 *ᵥ ![z 0, z 1, 1]) f := by
  rw [chartPoly_def]; change ((eval z).comp (aeval _).toRingHom) f = _
  exact DFunLike.congr_fun (ringHom_ext (fun _ ↦ by simp) fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]) f
/-- Convergent analytic germ at `0 ∈ ℂ²` of `f` in the projective frame `A`. -/
noncomputable def chartGerm (A : GL₃) (f : R₃) : 𝒪₂ := ofMvPolynomial (chartPoly A f)
theorem chartGerm_def (A : GL₃) (f : R₃) :
    chartGerm A f = ofMvPolynomial (chartPoly A f) := rfl
@[simp, grind =] theorem chartGerm_mul (A : GL₃) (f g : R₃) :
    chartGerm A (f * g) = chartGerm A f * chartGerm A g := by
  rw [chartGerm_def, chartGerm_def, chartGerm_def, chartPoly_mul, map_mul]
@[simp, grind =] theorem chartGerm_prod {ι : Type*} (A : GL₃) (s : Finset ι) (F : ι → R₃) :
    chartGerm A (∏ i ∈ s, F i) = ∏ i ∈ s, chartGerm A (F i) := by
  rw [chartGerm_def, chartPoly_prod, map_prod]; rfl
/-- Canonical local analytic germ of `f` at `p ∈ ℙ²(ℂ)` in the frame `frameAt p`. -/
noncomputable def localGermAt (p : ℙ²) (f : R₃) : 𝒪₂ := chartGerm (frameAt p) f
theorem localGermAt_def (p : ℙ²) (f : R₃) : localGermAt p f = chartGerm (frameAt p) f := rfl
@[simp, grind =] theorem localGermAt_mul (p : ℙ²) (f g : R₃) :
    localGermAt p (f * g) = localGermAt p f * localGermAt p g := chartGerm_mul (frameAt p) f g
@[simp, grind =] theorem localGermAt_prod {ι : Type*} (p : ℙ²) (s : Finset ι) (F : ι → R₃) :
    localGermAt p (∏ i ∈ s, F i) = ∏ i ∈ s, localGermAt p (F i) := chartGerm_prod (frameAt p) s F
/-- Uniform frame transition: for any frames `A, B` at `p`, there exist a local biholomorphism `g`
at `0` and unit `u₀` (depending only on `A, B`) with `chartGerm B f = u₀ ^ d * g^*(chartGerm A f)`
for every degree-`d` form `f`. -/
theorem exists_biholomorphism_and_unit_of_isFrameAt {A B : GL₃} {p : ℙ²}
    (hA : IsFrameAt A p) (hB : IsFrameAt B p) :
    ∃ (g : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (hg : IsLocalBiholomorphismAtZero g)
      (u₀ : 𝒪₂), IsUnit u₀ ∧ ∀ {d : ℕ} {f : R₃}, f.IsHomogeneous d →
        chartGerm B f = u₀ ^ d * pullbackAlgEquiv g hg (chartGerm A f) := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ (frameBaseVec_ne_zero B)
    (frameBaseVec_ne_zero A)).mp (hB.trans hA.symm)
  let M : Matrix (Fin 3) (Fin 3) ℂ := (A⁻¹ * B).1
  have hMcol : M *ᵥ (![0, 0, 1] : Fin 3 → ℂ) = ![0, 0, (c : ℂ)] := by
    change (A⁻¹.1 * B.1) *ᵥ (![0, 0, 1] : Fin 3 → ℂ) = _
    rw [← mulVec_mulVec, ← hc, mulVec_smul, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mulVec]; ext i; fin_cases i <;> simp [Units.smul_def]
  have hM2 (i : Fin 3) : M i 2 = if i = 2 then (c : ℂ) else 0 := by
    have hi := congrFun hMcol i
    fin_cases i <;> simpa [mulVec, dotProduct, Fin.sum_univ_three] using hi
  have hc0 : (c : ℂ) ≠ 0 := c.ne_zero; set δ : ℂ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  have hδ : δ ≠ 0 := fun h0 ↦ (Matrix.isUnit_iff_isUnit_det M).mp (A⁻¹ * B).isUnit |>.ne_zero
    (by rw [Matrix.det_fin_three, hM2 0, hM2 1, hM2 2]; simp; linear_combination (c : ℂ) * h0)
  let pj (j : Fin 2) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j
  let lin (i : Fin 3) : (Fin 2 → ℂ) →L[ℂ] ℂ := M i 0 • pj 0 + M i 1 • pj 1
  let w (z : Fin 2 → ℂ) (i : Fin 3) : ℂ := lin i z + M i 2
  have hw_an (i : Fin 3) : AnalyticAt ℂ (fun z ↦ w z i) 0 :=
    ((lin i).analyticAt 0).add analyticAt_const
  have hw2_0 : w 0 2 = (c : ℂ) := by simp [w, hM2 2]
  have hw_inv_an : AnalyticAt ℂ (fun z ↦ (w z 2)⁻¹) 0 := (hw_an 2).inv (hw2_0 ▸ hc0)
  let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z k ↦ w z k.castSucc * (w z 2)⁻¹
  let L₀ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun k ↦ (c : ℂ)⁻¹ • lin k.castSucc
  let L_inv : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun k ↦ ((c : ℂ) * δ⁻¹) •
    (if k = 0 then M 1 1 • pj 0 - M 0 1 • pj 1 else -M 1 0 • pj 0 + M 0 0 • pj 1)
  let L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse L₀ L_inv
    (fun _ ↦ by ext k; fin_cases k <;> simp [L₀, L_inv, lin, pj] <;> field_simp [hc0, hδ] <;>
      simp only [δ] <;> ring)
    (fun _ ↦ by ext k; fin_cases k <;> simp [L₀, L_inv, lin, pj] <;> field_simp [hc0, hδ] <;>
      simp only [δ] <;> ring)
  have hg_fderiv : fderiv ℂ g 0 = L := (hasFDerivAt_pi.mpr fun k ↦ by
    have hmul := ((lin k.castSucc).hasFDerivAt.add_const (M k.castSucc 2)).mul
      hw_inv_an.differentiableAt.hasFDerivAt
    have hw0 : (lin k.castSucc) 0 + M k.castSucc 2 = 0 := by
      fin_cases k <;> simp [lin, pj, hM2 0, hM2 1]
    rwa [hw0, zero_smul, zero_add, hw2_0] at hmul).fderiv
  let u₀ : 𝒪₂ := analyticGerms.ofAnalyticAt (fun z ↦ w z 2) (hw_an 2)
  have hu₀ : IsUnit u₀ := by
    rw [analyticGerms.isUnit_iff, analyticGerms.eval_ofAnalyticAt, hw2_0]; exact hc0
  have hu₀_pow (d : ℕ) :
      u₀ ^ d = analyticGerms.ofAnalyticAt (fun z ↦ w z 2 ^ d) ((hw_an 2).pow d) := by
    induction d with
    | zero =>
      rw [pow_zero]; exact analyticGerms.ofAnalyticAt_one.symm.trans
        (analyticGerms.ofAnalyticAt_congr (.of_forall fun z ↦ (pow_zero (w z 2)).symm))
    | succ d ih =>
      rw [pow_succ, ih]; exact (analyticGerms.ofAnalyticAt_mul _ _ _ _).symm.trans
        (analyticGerms.ofAnalyticAt_congr (.of_forall fun z ↦ (pow_succ _ d).symm))
  have hg0 : g 0 = 0 := by ext k; fin_cases k <;> simp [g, w, hM2 0, hM2 1]
  have hg_bihol : IsLocalBiholomorphismAtZero g :=
    ⟨AnalyticAt.pi fun k ↦ (hw_an k.castSucc).mul hw_inv_an, hg0, L, hg_fderiv⟩
  refine ⟨g, hg_bihol, u₀, hu₀, fun {d f} hf ↦ ?_⟩
  rw [pullbackAlgEquiv_apply, analyticGerms.pullbackAlgHom_apply, chartGerm_def, chartGerm_def,
    ofMvPolynomial_eq_ofAnalyticAt, ofMvPolynomial_eq_ofAnalyticAt,
    analyticGerms.pullback_ofAnalyticAt, hu₀_pow d]
  have hcomp_an : AnalyticAt ℂ (fun z ↦ eval (g z) (chartPoly A f)) 0 :=
    (analyticAt_mvPolynomial_eval (chartPoly A f) (g 0)).comp hg_bihol.1
  refine Eq.symm <| (analyticGerms.ofAnalyticAt_mul _ _
    ((hw_an 2).pow d) hcomp_an).symm.trans (analyticGerms.ofAnalyticAt_congr ?_)
  filter_upwards [(hw_an 2).continuousAt.eventually_ne (hw2_0 ▸ hc0)] with z hz
  change w z 2 ^ d * eval (g z) (chartPoly A f) = eval z (chartPoly B f)
  rw [eval_chartPoly, eval_chartPoly, ← hf.eval_smul]; congr 1
  have hw_vec : w z 2 • (![g z 0, g z 1, 1] : Fin 3 → ℂ) = M *ᵥ ![z 0, z 1, 1] := by
    ext i; fin_cases i <;> [change w z 2 * (w z 0 * (w z 2)⁻¹) = _;
      change w z 2 * (w z 1 * (w z 2)⁻¹) = _; skip] <;>
      try rw [mul_comm (w z 2), inv_mul_cancel_right₀ hz]
    all_goals simp [w, lin, pj, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [← mulVec_smul, hw_vec, mulVec_mulVec]; congr 1
  simp only [M, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, one_mul]
/-- Frame transition theorem: for frames `A, B` at `p` and degree-`d` homogeneous `f`,
`chartGerm B f = u * pullbackAlgEquiv g hg (chartGerm A f)` for biholomorphism `g` and unit `u`. -/
theorem chartGerm_transition {A B : GL₃} {p : ℙ²} {d : ℕ} {f : R₃} (hA : IsFrameAt A p)
    (hB : IsFrameAt B p) (hf : f.IsHomogeneous d) :
    ∃ (g : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (hg : IsLocalBiholomorphismAtZero g)
      (u : 𝒪₂), IsUnit u ∧
        chartGerm B f = u * pullbackAlgEquiv g hg (chartGerm A f) := by
  obtain ⟨g, hg, u₀, hu₀, htr⟩ := exists_biholomorphism_and_unit_of_isFrameAt hA hB
  exact ⟨g, hg, u₀ ^ d, hu₀.pow d, htr hf⟩
/-- Local analytic Milnor number $\mu_p(f) \in \mathbb{N} \cup \{\infty\}$ of `f` at `p ∈ ℙ²(ℂ)`. -/
noncomputable def localMilnorNumber (p : ℙ²) (f : R₃) : ℕ∞ :=
  analyticMilnorNumber (localGermAt p f)
theorem localMilnorNumber_def (p : ℙ²) (f : R₃) :
    localMilnorNumber p f = analyticMilnorNumber (localGermAt p f) := rfl
/-- Local analytic Tjurina number $\tau_p(f) \in \mathbb{N} \cup \{\infty\}$ of `f` at `p`. -/
noncomputable def localTjurinaNumber (p : ℙ²) (f : R₃) : ℕ∞ :=
  analyticTjurinaNumber (localGermAt p f)
theorem localTjurinaNumber_def (p : ℙ²) (f : R₃) :
    localTjurinaNumber p f = analyticTjurinaNumber (localGermAt p f) := rfl
theorem localTjurinaNumber_le_localMilnorNumber (p : ℙ²) (f : R₃) :
    localTjurinaNumber p f ≤ localMilnorNumber p f :=
  analyticTjurinaNumber_le_analyticMilnorNumber (localGermAt p f)
/-- Local analytic intersection multiplicity $I_p(F, G) \in \mathbb{N} \cup \{\infty\}$ at `p`. -/
noncomputable def localInterMult (p : ℙ²) (F G : R₃) : ℕ∞ :=
  analyticInterMult (localGermAt p F) (localGermAt p G)
theorem localInterMult_def (p : ℙ²) (F G : R₃) : localInterMult p F G =
    analyticInterMult (localGermAt p F) (localGermAt p G) := rfl
theorem localInterMult_comm (p : ℙ²) (F G : R₃) : localInterMult p F G = localInterMult p G F :=
  analyticInterMult_comm _ _
/-- `f` defines a smooth analytic branch at `p ∈ ℙ²(ℂ)`. -/
def IsSmoothBranchAt (p : ℙ²) (f : R₃) : Prop :=
  IsSmoothBranch (taylorMvPowerSeries (localGermAt p f))
theorem isSmoothBranchAt_def (p : ℙ²) (f : R₃) : IsSmoothBranchAt p f ↔
    IsSmoothBranch (taylorMvPowerSeries (localGermAt p f)) := Iff.rfl
/-- `f` has an ordinary `r`-fold singularity at `p ∈ ℙ²(ℂ)`. -/
def IsOrdinarySingularityAt (r : ℕ) (p : ℙ²) (f : R₃) : Prop :=
  IsOrdinarySingularity r (taylorMvPowerSeries (localGermAt p f))
theorem isOrdinarySingularityAt_def (r : ℕ) (p : ℙ²) (f : R₃) : IsOrdinarySingularityAt r p f ↔
    IsOrdinarySingularity r (taylorMvPowerSeries (localGermAt p f)) :=
  Iff.rfl
/-- `f` is locally quasi-homogeneous at `p ∈ ℙ²(ℂ)`. -/
def IsQuasiHomogeneousAt (p : ℙ²) (f : R₃) : Prop :=
  IsQuasiHomogeneous (localGermAt p f)
theorem isQuasiHomogeneousAt_def (p : ℙ²) (f : R₃) :
    IsQuasiHomogeneousAt p f ↔ IsQuasiHomogeneous (localGermAt p f) := Iff.rfl
/-- `f` has an analytic $A_k$ singularity at `p ∈ ℙ²(ℂ)`. -/
def IsASingularityAt (k : ℕ) (p : ℙ²) (f : R₃) : Prop :=
  IsAnalyticASingularity k (localGermAt p f)
theorem isASingularityAt_def (k : ℕ) (p : ℙ²) (f : R₃) :
    IsASingularityAt k p f ↔ IsAnalyticASingularity k (localGermAt p f) := Iff.rfl
/-- Frame independence of `localTjurinaNumber`. -/
theorem localTjurinaNumber_eq_chartGerm {A : GL₃} {p : ℙ²} {d : ℕ} {f : R₃} (hA : IsFrameAt A p)
    (hf : f.IsHomogeneous d) : localTjurinaNumber p f = analyticTjurinaNumber (chartGerm A f) := by
  obtain ⟨g, hg, u, hu, htr⟩ := chartGerm_transition hA (isFrameAt_frameAt p) hf
  rw [localTjurinaNumber_def, localGermAt_def, htr, analyticTjurinaNumber_unit_mul hu,
    analyticTjurinaNumber_pullbackAlgEquiv]
/-- Frame independence of `localInterMult`. -/
theorem localInterMult_eq_chartGerm {A : GL₃} {p : ℙ²} {d e : ℕ} {F G : R₃} (hA : IsFrameAt A p)
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    localInterMult p F G = analyticInterMult (chartGerm A F) (chartGerm A G) := by
  obtain ⟨g, hg, u₀, hu₀, htr⟩ :=
    exists_biholomorphism_and_unit_of_isFrameAt hA (isFrameAt_frameAt p)
  rw [localInterMult_def, localGermAt_def, localGermAt_def, htr hF, htr hG,
    analyticInterMult_unit_mul_left (hu₀.pow d), analyticInterMult_unit_mul_right (hu₀.pow e),
    analyticInterMult_pullbackAlgEquiv]
/-- Frame independence of `IsSmoothBranchAt`. -/
theorem isSmoothBranchAt_iff_chartGerm {A : GL₃} {p : ℙ²} {d : ℕ} {f : R₃} (hA : IsFrameAt A p)
    (hf : f.IsHomogeneous d) :
    IsSmoothBranchAt p f ↔ IsSmoothBranch (taylorMvPowerSeries (chartGerm A f)) := by
  obtain ⟨g, hg, u, hu, htr⟩ := chartGerm_transition hA (isFrameAt_frameAt p) hf
  rw [isSmoothBranchAt_def, localGermAt_def, htr, map_mul, isSmoothBranch_iff,
    order_unit_mul (IsUnit.map taylorMvPowerSeries hu),
    ← isSmoothBranch_iff, isSmoothBranch_taylor_pullbackAlgEquiv hg]
/-- Frame independence of `IsOrdinarySingularityAt`. -/
theorem isOrdinarySingularityAt_iff_chartGerm {A : GL₃} {p : ℙ²} {r d : ℕ} {f : R₃}
    (hA : IsFrameAt A p) (hf : f.IsHomogeneous d) :
    IsOrdinarySingularityAt r p f ↔
      IsOrdinarySingularity r (taylorMvPowerSeries (chartGerm A f)) := by
  obtain ⟨g, hg, u, hu, htr⟩ := chartGerm_transition hA (isFrameAt_frameAt p) hf
  rw [isOrdinarySingularityAt_def, localGermAt_def, htr, map_mul,
    isOrdinarySingularity_unit_mul (IsUnit.map taylorMvPowerSeries hu),
    isOrdinarySingularity_taylor_pullbackAlgEquiv]
/-- Frame independence of `IsQuasiHomogeneousAt`. -/
theorem isQuasiHomogeneousAt_iff_chartGerm {A : GL₃} {p : ℙ²} {d : ℕ} {f : R₃} (hA : IsFrameAt A p)
    (hf : f.IsHomogeneous d) : IsQuasiHomogeneousAt p f ↔ IsQuasiHomogeneous (chartGerm A f) := by
  obtain ⟨g, hg, u, hu, htr⟩ := chartGerm_transition hA (isFrameAt_frameAt p) hf
  rw [isQuasiHomogeneousAt_def, localGermAt_def, htr, isQuasiHomogeneous_unit_mul_iff hu,
    isQuasiHomogeneous_pullbackAlgEquiv_iff]
/-- K. Saito's local theorem on `ℙ²(ℂ)`: `IsQuasiHomogeneousAt p f → τ_p(f) = μ_p(f)`. -/
theorem IsQuasiHomogeneousAt.localTjurinaNumber_eq_localMilnorNumber {p : ℙ²} {f : R₃}
    (hqh : IsQuasiHomogeneousAt p f) : localTjurinaNumber p f = localMilnorNumber p f :=
  IsQuasiHomogeneous.analyticTjurinaNumber_eq_analyticMilnorNumber hqh
/-- Frame independence of `localMilnorNumber` at any quasi-homogeneous point `p`. -/
theorem IsQuasiHomogeneousAt.localMilnorNumber_eq_chartGerm {A : GL₃} {p : ℙ²} {d : ℕ} {f : R₃}
    (hqh : IsQuasiHomogeneousAt p f) (hA : IsFrameAt A p) (hf : f.IsHomogeneous d) :
    localMilnorNumber p f = analyticMilnorNumber (chartGerm A f) := by
  have hqhA := (isQuasiHomogeneousAt_iff_chartGerm hA hf).mp hqh
  rw [← hqh.localTjurinaNumber_eq_localMilnorNumber, localTjurinaNumber_eq_chartGerm hA hf,
    hqhA.analyticTjurinaNumber_eq_analyticMilnorNumber]
/-- Frame independence of `IsASingularityAt`. -/
theorem isASingularityAt_iff_chartGerm {A : GL₃} {p : ℙ²} {k d : ℕ} {f : R₃} (hA : IsFrameAt A p)
    (hf : f.IsHomogeneous d) :
    IsASingularityAt k p f ↔ IsAnalyticASingularity k (chartGerm A f) := by
  obtain ⟨g, hg, u, hu, htr⟩ := chartGerm_transition hA (isFrameAt_frameAt p) hf
  rw [isASingularityAt_def, localGermAt_def, htr, isAnalyticASingularity_unit_mul_iff hu,
    isAnalyticASingularity_pullbackAlgEquiv_iff]
/-- Every projective $A_k$ singularity is locally quasi-homogeneous, with $\tau_p = \mu_p = k$. -/
theorem IsASingularityAt.invariants {k : ℕ} {p : ℙ²} {f : R₃} (hA : IsASingularityAt k p f) :
    IsQuasiHomogeneousAt p f ∧ localTjurinaNumber p f = k ∧ localMilnorNumber p f = k :=
  ⟨hA.isQuasiHomogeneous, hA.analyticTjurinaNumber_eq, hA.analyticMilnorNumber_eq⟩
/-- Branch count and local intersection multiplicity for an $A_{2m - 1}$ smooth product. -/
theorem IsASingularityAt.card_and_localInterMult_of_prod {ι : Type*} {s : Finset ι} {m : ℕ}
    (hm : 1 ≤ m) {p : ℙ²} {F : ι → R₃} (hF : ∀ i ∈ s, IsSmoothBranchAt p (F i))
    (hA : IsASingularityAt (2 * m - 1) p (∏ i ∈ s, F i)) :
    s.card = 2 ∧ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ localInterMult p (F a) (F b) = m := by
  rw [isASingularityAt_def, localGermAt_prod] at hA
  exact IsAnalyticASingularity.card_and_interMult_of_prod hm hF hA
/-- For any frame `A` at `p` and homogeneous `f`, `p ∈ V_+(f) ↔ ¬ IsUnit (chartGerm A f)`. -/
theorem mem_projZeroLocus_iff_not_isUnit_chartGerm {A : GL₃} {p : ℙ²} {d : ℕ} {f : R₃}
    (hA : IsFrameAt A p) (hf : f.IsHomogeneous d) :
    p ∈ projZeroLocus f ↔ ¬ IsUnit (chartGerm A f) := by
  rw [← hA, mem_projZeroLocus_mk hf, chartGerm_def, analyticGerms.isUnit_iff,
    eval_ofMvPolynomial, eval_chartPoly, not_not]; simp
/-- For homogeneous `f`, `p ∈ V_+(f) ↔ ¬ IsUnit (localGermAt p f)`. -/
theorem mem_projZeroLocus_iff_not_isUnit_localGermAt {p : ℙ²} {d : ℕ} {f : R₃}
    (hf : f.IsHomogeneous d) : p ∈ projZeroLocus f ↔ ¬ IsUnit (localGermAt p f) :=
  mem_projZeroLocus_iff_not_isUnit_chartGerm (isFrameAt_frameAt p) hf
end FramesAndLocalGerms

/-! ### 3. Unifying global-to-local length theorem (dehomogenization, CRT, Nullstellensatz) -/
section GlobalToLocalLength
private lemma linearSubst_coe_inv_cancel (A : GL₃) (p : R₃) :
    linearSubst A.1⁻¹ (linearSubst A.1 p) = p := by
  rw [← linearSubst_mul_apply, ← Matrix.GeneralLinearGroup.coe_inv, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, linearSubst_one, AlgHom.id_apply]
private lemma linearSubst_cancel_inv (A : GL₃) (p : R₃) :
    linearSubst A.1 (linearSubst A.1⁻¹ p) = p := by
  rw [← linearSubst_mul_apply, ← Matrix.GeneralLinearGroup.coe_inv, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, linearSubst_one, AlgHom.id_apply]
/-- `chartPoly A` factors as `TauCeti.dehomogenize 2` after `MvPolynomial.linearSubst A.1`. -/
theorem chartPoly_eq_dehomogenize_linearSubst (A : GL₃) (f : R₃) :
    chartPoly A f = TauCeti.dehomogenize (2 : Fin 3) (linearSubst A.1 f) := by
  rw [chartPoly_def]; change _ = ((TauCeti.dehomogenize (2 : Fin 3)).comp (linearSubst A.1)) f
  have h0 : Fin.insertNth (α := fun _ ↦ R₂) 2 1 X 0 = X 0 :=
    Fin.insertNth_apply_succAbove (α := fun _ ↦ R₂) 2 1 X 0
  have h1 : Fin.insertNth (α := fun _ ↦ R₂) 2 1 X 1 = X 1 :=
    Fin.insertNth_apply_succAbove (α := fun _ ↦ R₂) 2 1 X 1
  exact DFunLike.congr_fun (algHom_ext fun i ↦ by
    simp [linearSubst_X, TauCeti.dehomogenize_X, Fin.sum_univ_three, h0, h1]) f
private lemma map_jacobianIdeal_dehomogenize_eq_tjurinaIdeal {d : ℕ} {F : R₃}
    (hF : F.IsHomogeneous d) (hd : 1 ≤ d) :
    (jacobianIdeal F).map (TauCeti.dehomogenize (2 : Fin 3)).toRingHom =
      MvPolynomial.tjurinaIdeal (TauCeti.dehomogenize (2 : Fin 3) F) := by
  let δ := TauCeti.dehomogenize (R := ℂ) (2 : Fin 3)
  have heul : C (d : ℂ) * δ F =
      δ (pderiv 2 F) + (X 0 * pderiv 0 (δ F) + X 1 * pderiv 1 (δ F)) := by
    have h := congrArg δ hF.sum_X_mul_pderiv
    rw [map_sum, Fin.sum_univ_succAbove _ (2 : Fin 3), map_nsmul, nsmul_eq_mul, map_mul,
      TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_mul, Fin.sum_univ_two] at h
    simp only [δ, map_mul, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
      ← TauCeti.pderiv_dehomogenize, ← C_eq_natCast] at h; exact h.symm
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem (k : Fin 3) : δ (pderiv k F) ∈ (jacobianIdeal F).map δ.toRingHom :=
    Ideal.mem_map_of_mem _ (RingTheory.derivation_mem_jacobianIdeal _ F k)
  refine le_antisymm ?_ (RingTheory.tjurinaIdeal_le_iff.mpr ⟨?_, fun j ↦ ?_⟩)
  · rw [Ideal.map_le_iff_le_comap, RingTheory.jacobianIdeal_le_iff]; intro k; rw [Ideal.mem_comap]
    fin_cases k
    · change δ (pderiv ((2 : Fin 3).succAbove 0) F) ∈ _; rw [← TauCeti.pderiv_dehomogenize]
      exact RingTheory.derivation_mem_tjurinaIdeal _ (δ F) 0
    · change δ (pderiv ((2 : Fin 3).succAbove 1) F) ∈ _; rw [← TauCeti.pderiv_dehomogenize]
      exact RingTheory.derivation_mem_tjurinaIdeal _ (δ F) 1
    · change δ (pderiv 2 F) ∈ _; rw [show δ (pderiv 2 F) = C (d : ℂ) * δ F -
        X 0 * pderiv 0 (δ F) - X 1 * pderiv 1 (δ F) by linear_combination -heul]
      exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ (RingTheory.self_mem_tjurinaIdeal _ _))
        (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal _ _ 0)))
        (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal _ _ 1))
  · have hm := Ideal.mul_mem_left _ (C (d : ℂ)⁻¹) (show C (d : ℂ) * δ F ∈
        (jacobianIdeal F).map δ.toRingHom by
      rw [heul]; exact add_mem (hmem 2) (add_mem
        (Ideal.mul_mem_left _ _ (by rw [TauCeti.pderiv_dehomogenize]; exact hmem 0))
        (Ideal.mul_mem_left _ _ (by rw [TauCeti.pderiv_dehomogenize]; exact hmem 1))))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul] at hm
  · rw [TauCeti.pderiv_dehomogenize]; exact hmem _
/-- Local Tjurina characterization: for homogeneous `f` of degree `d ≥ 1`,
`p ∈ projSingLocus f ↔ 1 ≤ localTjurinaNumber p f`. -/
theorem mem_projSingLocus_iff_one_le_localTjurinaNumber {p : ℙ²} {d : ℕ} {f : R₃}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) : p ∈ projSingLocus f ↔ 1 ≤ localTjurinaNumber p f := by
  let A := frameAt p; let F := linearSubst A.1 f
  let δ := TauCeti.dehomogenize (R := ℂ) (2 : Fin 3)
  have hF : F.IsHomogeneous d := (isHomogeneous_linearSubst_iff A).mpr hf
  have hfr : Projectivization.mk ℂ (A.1 *ᵥ ![0, 0, 1]) (frameBaseVec_ne_zero A) = p :=
    isFrameAt_frameAt p
  have hsing : p ∈ projSingLocus f ↔
      ∀ k : Fin 3, eval (![0, 0, 1] : Fin 3 → ℂ) (pderiv k F) = 0 := by
    rw [mem_projSingLocus_iff_forall_pderiv hf hd]; simp_rw [← hfr, mem_projZeroLocus_mk hf.pderiv]
    refine ⟨fun hv k ↦ ?_, fun hk i ↦ ?_⟩
    · rw [pderiv_linearSubst, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_mul, eval_C, eval_linearSubst, hv i, mul_zero]
    · rw [← linearSubst_coe_inv_cancel A f, pderiv_linearSubst, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [map_mul, eval_C, eval_linearSubst, mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_inv,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec, hk k, mul_zero]
  have h001 : (2 : Fin 3).insertNth 1 (0 : Fin 2 → ℂ) = ![0, 0, 1] := by ext i; fin_cases i <;> rfl
  have hdehom : (∀ k : Fin 3, eval (![0, 0, 1] : Fin 3 → ℂ) (pderiv k F) = 0) ↔
      eval 0 (δ F) = 0 ∧ ∀ j : Fin 2, eval 0 (pderiv j (δ F)) = 0 := by
    refine ⟨fun hk ↦ ?_, fun ⟨h0, hj⟩ l ↦ h001 ▸
      ((TauCeti.forall_eval_pderiv_eq_zero_iff_dehomogenize (2 : Fin 3) hF 0 h0).mpr hj l)⟩
    have heul : eval (![0, 0, 1] : Fin 3 → ℂ) (pderiv 2 F) =
        (d : ℂ) * eval (![0, 0, 1] : Fin 3 → ℂ) F := by
      have h := congrArg (eval (![0, 0, 1] : Fin 3 → ℂ)) hF.sum_X_mul_pderiv
      rw [map_sum, Fin.sum_univ_three] at h; simpa [nsmul_eq_mul] using h
    have h0 : eval 0 (δ F) = 0 := by
      rw [TauCeti.eval_dehomogenize, h001]; rw [hk 2] at heul
      exact (mul_eq_zero.mp heul.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    exact ⟨h0, (TauCeti.forall_eval_pderiv_eq_zero_iff_dehomogenize (2 : Fin 3) hF 0 h0).mp
      (fun l ↦ h001.symm ▸ hk l)⟩
  have hlt_top (I : Ideal 𝒪₂) : I ≠ ⊤ ↔ I ≤ 𝔪₂ := ⟨IsLocalRing.le_maximalIdeal,
    fun hle htop ↦ (IsLocalRing.maximalIdeal.isMaximal 𝒪₂).ne_top (top_unique (htop ▸ hle))⟩
  have htj : 1 ≤ localTjurinaNumber p f ↔
      eval 0 (δ F) = 0 ∧ ∀ j : Fin 2, eval 0 (pderiv j (δ F)) = 0 := by
    rw [localTjurinaNumber_def, localGermAt_def, chartGerm_def,
      chartPoly_eq_dehomogenize_linearSubst, analyticTjurinaNumber_def,
      tjurinaNumber_eq_length_quotient, Order.one_le_iff_pos, Module.length_pos_iff,
      Ideal.Quotient.nontrivial_iff, hlt_top, RingTheory.tjurinaIdeal_le_iff]
    simp only [analyticGerms.mem_maximalIdeal_iff, analyticGermPDeriv_ofMvPolynomial,
      eval_ofMvPolynomial]; rfl
  exact hsing.trans (hdehom.trans htj.symm)
/-! #### 3a. Dehomogenization of homogeneous ideals and `eventualHilbertFun` -/
private lemma map_dehomogenize_irrelevantSaturation_eq {I : Ideal R₃} (hI : I.IsHomogeneous 𝒜₃) :
    (HomogeneousIdeal.irrelevantSaturation (⟨I, hI⟩ : HIdeal₃)).toIdeal.map
        (TauCeti.dehomogenize (2 : Fin 3)).toRingHom =
      I.map (TauCeti.dehomogenize (2 : Fin 3)).toRingHom := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
    (Ideal.map_mono (HomogeneousIdeal.le_irrelevantSaturation ⟨I, hI⟩))
  obtain ⟨n, hn⟩ := HomogeneousIdeal.mem_irrelevantSaturation_iff.mp hp
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← show TauCeti.dehomogenize (2 : Fin 3) (X 2 ^ n * p) =
      TauCeti.dehomogenize (2 : Fin 3) p by simp [TauCeti.dehomogenize_X]]
  exact Ideal.mem_map_of_mem _ (hn _ (Ideal.pow_mem_pow
    (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (isHomogeneous_X ℂ 2)) n))
private lemma mem_of_pow_X_two_mul_mem {J : Ideal R₃}
    (hX2 : IsSMulRegular (R₃ ⧸ J) (X 2 : R₃)) : ∀ t : ℕ, ∀ {p : R₃}, X 2 ^ t * p ∈ J → p ∈ J
  | 0, _, hp => by rwa [pow_zero, one_mul] at hp
  | t + 1, _, hp => mem_of_pow_X_two_mul_mem hX2 t <|
      (isSMulRegular_quotient_iff_mem_of_smul_mem J (X 2 : R₃)).mp hX2 _
        (by rw [smul_eq_mul, ← mul_assoc, ← pow_succ']; exact hp)
private lemma mem_of_dehomogenize_mem_map {J : HIdeal₃}
    (hX2 : IsSMulRegular (R₃ ⧸ J.toIdeal) (X 2 : R₃)) {k : ℕ} {p : R₃} (hp : p.IsHomogeneous k)
    (hmem : TauCeti.dehomogenize (2 : Fin 3) p ∈
      J.toIdeal.map (TauCeti.dehomogenize (2 : Fin 3)).toRingHom) : p ∈ J.toIdeal := by
  obtain ⟨q, hqJ, hqp⟩ := (Ideal.mem_map_iff_of_surjective _
    (Function.RightInverse.surjective (TauCeti.dehomogenize_rename_succAbove (2 : Fin 3)))).mp hmem
  let N := max k (q.totalDegree + 1)
  have hq_sum : q = ∑ m ∈ Finset.range N, homogeneousComponent m q := by
    conv_lhs => rw [← sum_homogeneousComponent q]
    exact Finset.sum_subset (Finset.range_mono (le_max_right k _)) fun m _ hm ↦
      homogeneousComponent_eq_zero m q (by simp only [Finset.mem_range, not_lt] at hm; omega)
  let Q : R₃ := ∑ m ∈ Finset.range N, X 2 ^ (N - m) * homogeneousComponent m q
  have hQ_mem : Q ∈ J.toIdeal := Ideal.sum_mem _ fun m _ ↦
    Ideal.mul_mem_left _ _ (homogeneousComponent_mem_of_mem J.isHomogeneous hqJ m)
  have hQ_hom : Q.IsHomogeneous N := IsHomogeneous.sum _ _ _ fun m hm ↦ by
    have hm_lt := Finset.mem_range.mp hm
    simpa [show N - m + m = N by omega] using
      ((isHomogeneous_X ℂ (2 : Fin 3)).pow (N - m)).mul (homogeneousComponent_isHomogeneous m q)
  have hp_hom : (X 2 ^ (N - k) * p).IsHomogeneous N := by
    simpa [show N - k + k = N by omega] using
      ((isHomogeneous_X ℂ (2 : Fin 3)).pow (N - k)).mul hp
  have hdeh_eq : TauCeti.dehomogenize (2 : Fin 3) (X 2 ^ (N - k) * p) =
      TauCeti.dehomogenize (2 : Fin 3) Q := by
    rw [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow, one_mul,
      ← hqp, hq_sum, map_sum, map_sum]; simp [TauCeti.dehomogenize_X]
  exact mem_of_pow_X_two_mul_mem hX2 (N - k)
    ((TauCeti.dehomogenize_injOn (2 : Fin 3) N hp_hom hQ_hom hdeh_eq).symm ▸ hQ_mem)
/-- Dehomogenization dimension theorem: if `I ⊆ ℂ[X₀, X₁, X₂]` is homogeneous, equals `⊤` or
contains a homogeneous regular pair, and `X 2` is regular modulo `I_sat`, then
`ℂ[X₀, X₁] ⧸ I.map (TauCeti.dehomogenize 2)` has finite `ℂ`-dimension equal to
`eventualHilbertFun ℂ I`. -/
theorem moduleFinite_and_eventualHilbertFun_eq_finrank_dehomogenize {I : Ideal R₃}
    (hI : I.IsHomogeneous 𝒜₃) (hreg : I = ⊤ ∨ ∃ a₁ a₂ : ℕ, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ ∃ g₁ g₂ : R₃,
      g₁ ∈ I ∧ g₂ ∈ I ∧ g₁.IsHomogeneous a₁ ∧ g₂.IsHomogeneous a₂ ∧ IsWeaklyRegular R₃ [g₁, g₂])
    (hX2 : IsSMulRegular
      (R₃ ⧸ (HomogeneousIdeal.irrelevantSaturation (⟨I, hI⟩ : HIdeal₃)).toIdeal) (X 2 : R₃)) :
    Module.Finite ℂ (R₂ ⧸ I.map (TauCeti.dehomogenize (2 : Fin 3)).toRingHom) ∧
      eventualHilbertFun ℂ I =
        Module.finrank ℂ (R₂ ⧸ I.map (TauCeti.dehomogenize (2 : Fin 3)).toRingHom) := by
  let δ := TauCeti.dehomogenize (R := ℂ) (2 : Fin 3)
  let J : HIdeal₃ := ⟨I, hI⟩; let Jsat := HomogeneousIdeal.irrelevantSaturation J
  let Kmap : Ideal R₂ := Jsat.toIdeal.map δ.toRingHom
  rw [← map_dehomogenize_irrelevantSaturation_eq hI]
  let W (k : ℕ) : Submodule ℂ (𝒜₃ k) := (Jsat.toIdeal.restrictScalars ℂ).comap (𝒜₃ k).subtype
  let ψ (k : ℕ) : (𝒜₃ k ⧸ W k) →ₗ[ℂ] (R₂ ⧸ Kmap) := Submodule.liftQ (W k)
    ((Submodule.mkQ (Kmap.restrictScalars ℂ)).comp (δ.toLinearMap.comp (𝒜₃ k).subtype))
    fun ⟨p, _⟩ hp ↦ LinearMap.mem_ker.mpr <|
      (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_map_of_mem _ hp)
  have hψ_inj (k : ℕ) : Injective (ψ k) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_of_dehomogenize_mem_map hX2 hp
      (Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hx)))
  let F (k : ℕ) : Submodule ℂ (R₂ ⧸ Kmap) := LinearMap.range (ψ k)
  have hF_fin (k : ℕ) : Module.Finite ℂ (F k) := LinearMap.finiteDimensional_range (ψ k)
  have hF_dim (k : ℕ) : Module.finrank ℂ (F k) = hilbertFun ℂ 2 Jsat.toIdeal k :=
    (LinearEquiv.ofInjective (ψ k) (hψ_inj k)).symm.finrank_eq
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun k _ ⟨x, hx⟩ ↦ by
    obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨Submodule.Quotient.mk ⟨X 2 * p,
      by simpa [add_comm 1 k] using (isHomogeneous_X ℂ (2 : Fin 3)).mul hp⟩, ?_⟩
    rw [← hx]; change Ideal.Quotient.mk Kmap (δ (X 2 * p)) = Ideal.Quotient.mk Kmap (δ p)
    simp [δ, TauCeti.dehomogenize_X]
  obtain ⟨N₀, hN₀⟩ := HomogeneousIdeal.eventually_eq_of_irrelevantSaturation_eq
    (J := J) (K := Jsat) (HomogeneousIdeal.irrelevantSaturation_idem J).symm
  obtain ⟨N₁, D, hN₁⟩ := hilbertFun_eventually_const_of_exists_regular_pair hI hreg
  have hD : eventualHilbertFun ℂ I = D := eventualHilbertFun_eq_of_eventually_eq ⟨N₁, hN₁⟩
  let N := max N₀ N₁
  have hdim_eq (k : ℕ) (hk : N ≤ k) : Module.finrank ℂ (F k) = D := by
    have hsat : hilbertFun ℂ 2 I k = hilbertFun ℂ 2 Jsat.toIdeal k :=
      congrArg (fun U : Submodule ℂ (𝒜₃ k) ↦ Module.finrank ℂ (𝒜₃ k ⧸ U))
        (Submodule.ext fun ⟨p, hp⟩ ↦ hN₀ k ((le_max_left N₀ N₁).trans hk) p hp)
    rw [hF_dim, ← hsat, hN₁ k ((le_max_right N₀ N₁).trans hk)]
  have hF_stab (k : ℕ) (hk : N ≤ k) : F N = F k := by
    let _ : Module.Finite ℂ (F k) := hF_fin k
    exact Submodule.eq_of_le_of_finrank_eq (hF_mono hk)
      ((hdim_eq N le_rfl).trans (hdim_eq k hk).symm)
  have hF_top : F N = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y; let k := max N P.totalDegree
    rw [hF_stab k (le_max_left N P.totalDegree)]
    obtain ⟨Q, hQ_hom, hQ_deh⟩ :=
      TauCeti.exists_isHomogeneous_dehomogenize_eq (2 : Fin 3) (le_max_right N P.totalDegree)
    refine ⟨Submodule.Quotient.mk ⟨Q, hQ_hom⟩, ?_⟩
    change Ideal.Quotient.mk Kmap (δ Q) = Ideal.Quotient.mk Kmap P; rw [hQ_deh]
  have hQ_fin : Module.Finite ℂ (R₂ ⧸ Kmap) := by
    let _ : Module.Finite ℂ (F N) := hF_fin N
    exact Module.Finite.equiv (hF_top ▸ Submodule.topEquiv)
  refine ⟨hQ_fin, ?_⟩; let _ : Module.Finite ℂ (R₂ ⧸ Kmap) := hQ_fin
  rw [hD, ← hdim_eq N le_rfl, hF_top, finrank_top]
/-! #### 3b. Affine translation, Artinian Chinese remainder, and Nullstellensatz length formula -/
private lemma taylor_surjective (c : Fin 2 → ℂ) : Surjective (taylor c : R₂ →ₐ[ℂ] R₂) :=
  fun P ↦ ⟨taylor (-c) P, by simpa using taylor_neg_taylor (-c) P⟩
private lemma aeval_eq_eval_complex (c : Fin 2 → ℂ) (P : R₂) : aeval c P = eval c P :=
  DFunLike.congr_fun (ringHom_ext (fun _ ↦ by simp) fun _ ↦ by simp) P
private lemma map_vanishingIdeal_taylor (c : Fin 2 → ℂ) :
    (vanishingIdeal ℂ ({c} : Set (Fin 2 → ℂ))).map (taylor c).toRingHom = 𝔪_p := by
  have hmem_p (Q : R₂) : Q ∈ 𝔪_p ↔ eval 0 Q = 0 := by
    rw [← ker_constantCoeff, RingHom.mem_ker, eval_zero]
  ext Q; rw [Ideal.mem_map_iff_of_surjective (taylor c).toRingHom (taylor_surjective c)]
  refine ⟨fun ⟨P, hP, hPQ⟩ ↦ (hmem_p Q).mpr ?_, fun hQ ↦ ⟨taylor (-c) Q, ?_, by
    simpa using taylor_neg_taylor (-c) Q⟩⟩
  · rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval_complex] at hP
    rw [← hPQ]; change eval 0 (taylor c P) = 0; rw [eval_taylor, zero_add]; exact hP
  · rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval_complex, eval_taylor, add_neg_cancel]
    exact (hmem_p Q).mp hQ
private noncomputable def affineZeroToMaxSpec {J : Ideal R₂} (c : zeroLocus ℂ J) :
    MaximalSpectrum (R₂ ⧸ J) :=
  let ev : (R₂ ⧸ J) →+* ℂ := Ideal.Quotient.lift J (eval c.1) fun _ h ↦
    (aeval_eq_eval_complex c.1 _).symm.trans ((mem_zeroLocus_iff.mp c.2) _ h)
  ⟨RingHom.ker ev, RingHom.ker_isMaximal_of_surjective ev fun z ↦
    ⟨Ideal.Quotient.mk J (C z), by simp [ev]⟩⟩
private lemma comap_affineZeroToMaxSpec {J : Ideal R₂} (c : zeroLocus ℂ J) :
    (affineZeroToMaxSpec c).asIdeal.comap (Ideal.Quotient.mk J) = vanishingIdeal ℂ {c.1} := by
  ext P; rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, aeval_eq_eval_complex]; rfl
private lemma affineZeroToMaxSpec_bijective (J : Ideal R₂) :
    Bijective (affineZeroToMaxSpec (J := J)) := by
  refine ⟨fun c₁ c₂ hEq ↦ Subtype.ext <| funext fun i ↦ ?_, fun M ↦ ?_⟩
  · have hcom : vanishingIdeal ℂ ({c₁.1} : Set (Fin 2 → ℂ)) = vanishingIdeal ℂ {c₂.1} := by
      rw [← comap_affineZeroToMaxSpec c₁, ← comap_affineZeroToMaxSpec c₂, hEq]
    have hmem : X i - C (c₁.1 i) ∈ vanishingIdeal ℂ ({c₂.1} : Set (Fin 2 → ℂ)) := by
      rw [← hcom, mem_vanishingIdeal_singleton_iff]; simp
    rw [mem_vanishingIdeal_singleton_iff] at hmem; exact (sub_eq_zero.mp (by simpa using hmem)).symm
  · let I : Ideal R₂ := M.asIdeal.comap (Ideal.Quotient.mk J)
    have hJI : J ≤ I := fun P hP ↦ by
      change Ideal.Quotient.mk J P ∈ M.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hP]; exact M.asIdeal.zero_mem
    have hI_max : I.IsMaximal := Ideal.isMaximal_iff.mpr
      ⟨fun h1 ↦ (Ideal.isMaximal_iff.mp M.isMaximal).1 h1, fun K x hIK hxI hxK ↦ by
        have hMK : M.asIdeal ≤ K.map (Ideal.Quotient.mk J) := fun y hy ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; exact Ideal.mem_map_of_mem _ (hIK hy)
        obtain ⟨k, hkK, hk1⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
          ((Ideal.isMaximal_iff.mp M.isMaximal).2 _ (Ideal.Quotient.mk J x) hMK hxI
            (Ideal.mem_map_of_mem _ hxK))
        simpa using sub_mem hkK (hIK (hJI (Ideal.Quotient.eq.mp hk1)))⟩
    obtain ⟨c, hc⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hI_max
    have hc_zero : c ∈ zeroLocus ℂ J := mem_zeroLocus_iff.mpr fun P hP ↦ by
      rw [← mem_vanishingIdeal_singleton_iff, ← hc]; exact hJI hP
    refine ⟨⟨c, hc_zero⟩, MaximalSpectrum.ext ?_⟩
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective
      (affineZeroToMaxSpec ⟨c, hc_zero⟩).asIdeal,
      ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective M.asIdeal,
      comap_affineZeroToMaxSpec, show M.asIdeal.comap (Ideal.Quotient.mk J) =
        vanishingIdeal ℂ {c} from hc]
/-- If `ℂ[X₀, X₁] ⧸ J` is finite-dimensional over `ℂ`, then `MvPolynomial.zeroLocus ℂ J` is
finite. -/
theorem finite_zeroLocus {J : Ideal R₂} (hJ : Module.Finite ℂ (R₂ ⧸ J)) :
    (zeroLocus ℂ J).Finite := by
  have _ : IsArtinianRing (R₂ ⧸ J) := IsArtinianRing.of_finite ℂ (R₂ ⧸ J)
  have _ : Finite (MaximalSpectrum (R₂ ⧸ J)) := inferInstance
  exact Set.finite_coe_iff.mpr
    (Finite.of_equiv _ (Equiv.ofBijective _ (affineZeroToMaxSpec_bijective J)).symm)
private lemma maxPow_le_localized_shifted_ideal {J : Ideal R₂} {n : ℕ}
    [IsArtinianRing (R₂ ⧸ J)] (hn : nilradical (R₂ ⧸ J) ^ n = ⊥) (c : zeroLocus ℂ J) :
    𝔪_alg ^ n ≤ (J.map (taylor c.1).toRingHom).map (algebraMap R₂ 𝒪_alg) := by
  classical
  let A := R₂ ⧸ J; let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let M := affineZeroToMaxSpec c
  have hM_map : M.asIdeal = (vanishingIdeal ℂ {c.1}).map (Ideal.Quotient.mk J) := by
    rw [← comap_affineZeroToMaxSpec c, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hex (M' : MaximalSpectrum A) (hne : M' ≠ M) : ∃ x ∈ M'.asIdeal, x ∉ M.asIdeal := by
    by_contra! hle; exact hne (MaximalSpectrum.ext (M'.isMaximal.eq_of_le M.isMaximal.ne_top hle))
  let pick (M' : MaximalSpectrum A) : A := if h : M' ≠ M then (hex M' h).choose else 1
  have hpick {M' : MaximalSpectrum A} (hne : M' ≠ M) :
      pick M' ∈ M'.asIdeal ∧ pick M' ∉ M.asIdeal := by
    dsimp [pick]; rw [dite_eq_left hne]; exact (hex M' hne).choose_spec
  let y : A := ∏ M' ∈ Finset.univ.erase M, pick M' ^ n
  have hy_notMem : y ∉ M.asIdeal := by
    have _ := M.isMaximal.isPrime; intro hy
    obtain ⟨M', hM', hp⟩ := M.isMaximal.isPrime.prod_mem_iff.mp hy
    exact (hpick (Finset.mem_erase.mp hM').1).2 (M.isMaximal.isPrime.mem_of_pow_mem n hp)
  obtain ⟨S₀, hS₀⟩ := Ideal.Quotient.mk_surjective y
  have hS₀_notMem : S₀ ∉ vanishingIdeal ℂ ({c.1} : Set (Fin 2 → ℂ)) := by
    rw [← comap_affineZeroToMaxSpec c]; change Ideal.Quotient.mk J S₀ ∉ M.asIdeal; rwa [hS₀]
  let T₀ := taylor c.1 S₀
  have hT₀_compl : T₀ ∈ Ideal.primeCompl 𝔪_p := by
    change T₀ ∉ 𝔪_p; rw [← map_vanishingIdeal_taylor c.1]; intro hmem
    obtain ⟨U, hU, hUT⟩ := (Ideal.mem_map_iff_of_surjective _ (taylor_surjective c.1)).mp hmem
    exact hS₀_notMem (taylor_injective c.1 hUT ▸ hU)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪_p 𝒪_alg, ← Ideal.map_pow,
    Ideal.map_le_iff_le_comap]; intro Q hQ
  have hQ_van : taylor (-c.1) Q ∈ vanishingIdeal ℂ ({c.1} : Set (Fin 2 → ℂ)) ^ n := by
    have hm := Ideal.mem_map_of_mem (taylor (-c.1)).toRingHom hQ
    rwa [Ideal.map_pow, ← map_vanishingIdeal_taylor c.1, Ideal.map_map,
      show (taylor (-c.1)).toRingHom.comp (taylor c.1).toRingHom = RingHom.id _ from
        RingHom.ext (taylor_neg_taylor c.1), Ideal.map_id] at hm
  have hyQ_zero : y * Ideal.Quotient.mk J (taylor (-c.1) Q) = 0 := by
    rw [← Submodule.mem_bot (R := A), ← hn, IsArtinianRing.nilradical_pow_eq_iInf A n,
      Ideal.mem_iInf]; intro M''
    by_cases hM'' : M'' = M
    · subst hM''; rw [hM_map, ← Ideal.map_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hQ_van)
    · obtain ⟨z, hz⟩ := Finset.dvd_prod_of_mem (fun K ↦ pick K ^ n)
        (Finset.mem_erase.mpr ⟨hM'', Finset.mem_univ _⟩)
      exact Ideal.mul_mem_right _ _ (show y ∈ M''.asIdeal ^ n by
        rw [show y = pick M'' ^ n * z from hz]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hpick hM'').1 n))
  have hmul_Jc : T₀ * Q ∈ J.map (taylor c.1).toRingHom := by
    have hm := Ideal.mem_map_of_mem (taylor c.1).toRingHom (show S₀ * taylor (-c.1) Q ∈ J by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hS₀]; exact hyQ_zero)
    simpa [T₀, taylor_taylor] using hm
  let uT : 𝒪_algˣ := (IsLocalization.map_units 𝒪_alg ⟨T₀, hT₀_compl⟩).unit
  have hu_mul := Ideal.mul_mem_left _ ((uT⁻¹ : 𝒪_algˣ) : 𝒪_alg)
    (map_mul (algebraMap R₂ 𝒪_alg) T₀ Q ▸ Ideal.mem_map_of_mem (algebraMap R₂ 𝒪_alg) hmul_Jc)
  have huT_val : ((uT : 𝒪_algˣ) : 𝒪_alg) = algebraMap R₂ 𝒪_alg T₀ := IsUnit.unit_spec _
  rw [Ideal.mem_comap]; rwa [← mul_assoc, ← huT_val, Units.inv_mul, one_mul] at hu_mul
/-- Artinian Chinese remainder and Nullstellensatz length formula: for finite-codimension
`J ⊆ ℂ[X₀, X₁]`, `dim_ℂ (ℂ[X₀, X₁] ⧸ J)` equals the sum over `c ∈ zeroLocus ℂ J` of the local
lengths of `(J.map (taylor c))` in `ℂ[X₀, X₁]_{(X₀, X₁)}`. -/
theorem finrank_quotient_eq_sum_length_localization {J : Ideal R₂}
    (hJ : Module.Finite ℂ (R₂ ⧸ J)) : ((Module.finrank ℂ (R₂ ⧸ J) : ℕ) : ℕ∞) =
      ∑ c ∈ (finite_zeroLocus hJ).toFinset, Module.length ℂ (𝒪_alg ⧸
        (J.map (taylor c).toRingHom).map (algebraMap R₂ 𝒪_alg)) := by
  classical
  let A := R₂ ⧸ J
  have _ : Module.Finite ℂ A := hJ; have _ : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite (MaximalSpectrum A)
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical A
  let e_crt : A ≃ₐ[ℂ] ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal ^ n :=
    (AlgEquiv.quotientBot ℂ A).symm.trans <| (Ideal.quotientEquivAlgOfEq ℂ hn.symm).trans
      ((IsArtinianRing.quotNilradicalPowEquivPi A n).restrictScalars ℂ)
  rw [← Module.length_eq_finrank ℂ A, e_crt.toLinearEquiv.length_eq, Module.length_pi_of_fintype]
  let eqv := (finite_zeroLocus hJ).subtypeEquivToFinset.symm.trans
    (Equiv.ofBijective _ (affineZeroToMaxSpec_bijective J))
  rw [← eqv.sum_comp (fun M : MaximalSpectrum A ↦ Module.length ℂ (A ⧸ M.asIdeal ^ n)),
    ← Finset.sum_coe_sort (finite_zeroLocus hJ).toFinset]
  refine Fintype.sum_congr _ _ fun c ↦ ?_
  let x : zeroLocus ℂ J := ⟨c.1, (finite_zeroLocus hJ).mem_toFinset.mp c.2⟩
  let Jc := J.map (taylor x.1).toRingHom; let Jloc := Jc.map (algebraMap R₂ 𝒪_alg)
  have hM_pow : (eqv c).asIdeal ^ n = (vanishingIdeal ℂ {x.1} ^ n).map (Ideal.Quotient.mk J) := by
    rw [Ideal.map_pow]; congr 1; change (affineZeroToMaxSpec x).asIdeal = _
    rw [← comap_affineZeroToMaxSpec x, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  let e₁ := (Ideal.quotientEquivAlgOfEq ℂ hM_pow).trans (DoubleQuot.quotQuotEquivQuotSupₐ ℂ J _)
  have hsh_map : (J ⊔ vanishingIdeal ℂ ({x.1} : Set (Fin 2 → ℂ)) ^ n).map
      (taylor x.1).toRingHom = Jc ⊔ 𝔪_p ^ n := by
    rw [Ideal.map_sup, Ideal.map_pow, map_vanishingIdeal_taylor]
  let sh : R₂ ≃ₐ[ℂ] R₂ := AlgEquiv.ofAlgHom (taylor x.1) (taylor (-x.1))
    (algHom_ext fun i ↦ by simp [taylor_X]) (algHom_ext fun i ↦ by simp [taylor_X])
  let e₂ := Ideal.quotientEquivAlg _ _ sh hsh_map.symm
  let e_loc := (localizationModMaxPowEquivPoly n).symm
  have hloc_map : (Jc.map (Ideal.Quotient.mk (𝔪_p ^ n))).map e_loc.toAlgHom.toRingHom =
      Jloc.map (Ideal.Quotient.mk (𝔪_alg ^ n)) :=
    (Ideal.map_map _ _).trans ((congrArg (Ideal.map · Jc)
      (RingHom.ext fun P ↦ localizationModMaxPowEquivPoly_symm_mk n P)).trans
      (Ideal.map_map _ _).symm)
  let e₃ := (Ideal.quotientEquivAlgOfEq ℂ (sup_comm (a := Jc) (b := 𝔪_p ^ n))).trans <|
    (DoubleQuot.quotQuotEquivQuotSupₐ ℂ (𝔪_p ^ n) Jc).symm.trans <|
      (Ideal.quotientEquivAlg _ _ e_loc hloc_map.symm).trans <|
        (DoubleQuot.quotQuotEquivQuotSupₐ ℂ (𝔪_alg ^ n) Jloc).trans <|
          Ideal.quotientEquivAlgOfEq ℂ (sup_eq_right.mpr (maxPow_le_localized_shifted_ideal hn x))
  exact (e₁.trans (e₂.trans e₃)).toLinearEquiv.length_eq
end GlobalToLocalLength

/-! ### 4. Global Tjurina degree, du Plessis--Wall, Saito's global equality, and Bézout -/
section GlobalCorollaries
private lemma mem_idealZeroLocus_mk {I : Ideal R₃} (hI : I.IsHomogeneous 𝒜₃)
    (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ TauCeti.complexProjectiveZeroLocus (fun g : I ↦ (g : R₃)) ↔
      ∀ f ∈ I, eval v f = 0 := by
  rw [TauCeti.complexProjectiveZeroLocus_mk_iff_forall_smul]
  refine ⟨fun h f hf ↦ by simpa using h ⟨f, hf⟩ 1, fun h ⟨f, hf⟩ c ↦ ?_⟩
  change eval (c • v) f = 0
  rw [← sum_homogeneousComponent f, map_sum]
  exact Finset.sum_eq_zero fun m _ ↦ by
    change eval (c • v) (homogeneousComponent m f) = 0
    rw [(homogeneousComponent_isHomogeneous m f).eval_smul,
      h _ (homogeneousComponent_mem_of_mem hI hf m), mul_zero]
private lemma linearSubst_surjective (A : GL₃) : Surjective (linearSubst A.1 : R₃ →ₐ[ℂ] R₃) :=
  fun p ↦ ⟨linearSubst A.1⁻¹ p, linearSubst_cancel_inv A p⟩
private lemma linearSubst_injective (A : GL₃) : Injective (linearSubst A.1 : R₃ →ₐ[ℂ] R₃) :=
  Function.LeftInverse.injective (linearSubst_coe_inv_cancel A)
private lemma mem_map_linearSubst_iff (A : GL₃) (I : Ideal R₃) (p : R₃) :
    p ∈ I.map (linearSubst A.1).toRingHom ↔ linearSubst A.1⁻¹ p ∈ I :=
  ⟨fun hp ↦ by
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (linearSubst_surjective A)).mp hp
    rwa [linearSubst_coe_inv_cancel],
      fun hp ↦ linearSubst_cancel_inv A p ▸ Ideal.mem_map_of_mem _ hp⟩
private lemma map_irrelevant_linearSubst (A : GL₃) :
    (HomogeneousIdeal.irrelevant 𝒜₃).toIdeal.map (linearSubst A.1).toRingHom =
      (HomogeneousIdeal.irrelevant 𝒜₃).toIdeal := by
  have hle (B : GL₃) : (HomogeneousIdeal.irrelevant 𝒜₃).toIdeal.map (linearSubst B.1).toRingHom ≤
      (HomogeneousIdeal.irrelevant 𝒜₃).toIdeal := by
    conv_lhs => rw [HomogeneousIdeal.irrelevant_eq_span]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩; obtain ⟨i, hi, hqi⟩ := Set.mem_iUnion₂.mp hq
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ hi
      ((mem_homogeneousSubmodule i _).mpr ((isHomogeneous_linearSubst_iff B).mpr hqi))
  refine le_antisymm (hle A) fun x hx ↦ (mem_map_linearSubst_iff A _ _).mpr ?_
  simpa [Matrix.GeneralLinearGroup.coe_inv] using hle A⁻¹ (Ideal.mem_map_of_mem _ hx)
private lemma isHomogeneous_map_linearSubst (A : GL₃) {I : Ideal R₃} (hI : I.IsHomogeneous 𝒜₃) :
    (I.map (linearSubst A.1).toRingHom).IsHomogeneous 𝒜₃ := by
  obtain ⟨S, rfl⟩ := (Ideal.IsHomogeneous.iff_exists 𝒜₃ I).mp hI; rw [Ideal.map_span]
  refine Ideal.homogeneous_span 𝒜₃ _ ?_; rintro _ ⟨_, ⟨⟨p, d, hp⟩, _, rfl⟩, rfl⟩
  exact ⟨d, (mem_homogeneousSubmodule d _).mpr
    ((isHomogeneous_linearSubst_iff A).mpr ((mem_homogeneousSubmodule d p).mp hp))⟩
private lemma irrelevantSaturation_map_linearSubst (A : GL₃) {I : Ideal R₃}
    (hI : I.IsHomogeneous 𝒜₃) :
    (HomogeneousIdeal.irrelevantSaturation
        (⟨I.map (linearSubst A.1).toRingHom,
          isHomogeneous_map_linearSubst A hI⟩ : HIdeal₃)).toIdeal =
      (HomogeneousIdeal.irrelevantSaturation (⟨I, hI⟩ : HIdeal₃)).toIdeal.map
        (linearSubst A.1).toRingHom := by
  ext q; rw [mem_map_linearSubst_iff]
  change q ∈ HomogeneousIdeal.irrelevantSaturation (⟨I.map _, _⟩ : HIdeal₃) ↔
    linearSubst A.1⁻¹ q ∈ HomogeneousIdeal.irrelevantSaturation (⟨I, hI⟩ : HIdeal₃)
  simp_rw [HomogeneousIdeal.mem_irrelevantSaturation_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun g hg ↦ ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, fun g hg ↦ ?_⟩⟩
  · have hgA : linearSubst A.1 g ∈ (HomogeneousIdeal.irrelevant 𝒜₃ ^ n : HIdeal₃) := by
      change linearSubst A.1 g ∈ (HomogeneousIdeal.irrelevant 𝒜₃).toIdeal ^ n
      rw [← map_irrelevant_linearSubst A, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hg
    have h := (mem_map_linearSubst_iff A I (linearSubst A.1 g * q)).mp (hn _ hgA)
    rwa [map_mul, linearSubst_coe_inv_cancel] at h
  · have hg_inv : linearSubst A.1⁻¹ g ∈ (HomogeneousIdeal.irrelevant 𝒜₃ ^ n : HIdeal₃) := by
      change linearSubst A.1⁻¹ g ∈ (HomogeneousIdeal.irrelevant 𝒜₃).toIdeal ^ n
      rw [← Matrix.GeneralLinearGroup.coe_inv, ← map_irrelevant_linearSubst A⁻¹, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hg
    change g * q ∈ I.map (linearSubst A.1).toRingHom
    rw [mem_map_linearSubst_iff, map_mul]; exact hn _ hg_inv
private lemma taylor_dehomogenize_linearSubst_eq_chartPoly (A : GL₃) (c : Fin 2 → ℂ)
    (f : R₃) :
    taylor c (TauCeti.dehomogenize (2 : Fin 3) (linearSubst A.1 f)) =
      chartPoly (A * translationFrame c) f := by
  rw [chartPoly_def]
  change ((taylor c).comp ((TauCeti.dehomogenize (2 : Fin 3)).comp (linearSubst A.1))) f = _
  have h0 : Fin.insertNth (α := fun _ ↦ R₂) 2 1 X 0 = X 0 :=
    Fin.insertNth_apply_succAbove (α := fun _ ↦ R₂) 2 1 X 0
  have h1 : Fin.insertNth (α := fun _ ↦ R₂) 2 1 X 1 = X 1 :=
    Fin.insertNth_apply_succAbove (α := fun _ ↦ R₂) 2 1 X 1
  refine DFunLike.congr_fun (algHom_ext fun i ↦ ?_) f
  fin_cases i <;> simp [linearSubst_X, TauCeti.dehomogenize_X, h0, h1, taylor_X,
    Fin.sum_univ_three, Units.val_mul, Matrix.mul_apply, translationFrame] <;> ring
private lemma eval_X_two_ne_zero_of_isSMulRegular {I' : Ideal R₃} (hI' : I'.IsHomogeneous 𝒜₃)
    (hstab : ∃ N D : ℕ, ∀ k ≥ N,
      hilbertFun ℂ 2 (HomogeneousIdeal.irrelevantSaturation (⟨I', hI'⟩ : HIdeal₃)).toIdeal k = D)
    (hX2 : IsSMulRegular
      (R₃ ⧸ (HomogeneousIdeal.irrelevantSaturation (⟨I', hI'⟩ : HIdeal₃)).toIdeal) (X 2 : R₃))
    {w : Fin 3 → ℂ} (hw : w ≠ 0) (hwI : ∀ g ∈ I', eval w g = 0) : w 2 ≠ 0 := by
  intro hw2; let Jsat := HomogeneousIdeal.irrelevantSaturation (⟨I', hI'⟩ : HIdeal₃)
  obtain ⟨N, D, hND⟩ := hstab
  have hadd := hilbertFun_sup_span_singleton_add Jsat.isHomogeneous (isHomogeneous_X ℂ 2) hX2 N
  have hN0 : hilbertFun ℂ 2 (Jsat.toIdeal ⊔ Ideal.span {X 2}) (N + 1) = 0 := by
    rw [hND N le_rfl, hND (N + 1) (Nat.le_succ N)] at hadd; omega
  refine hw (funext fun i ↦ ?_)
  obtain ⟨a, ha_sat, b, hb_span, hab⟩ := Submodule.mem_sup.mp <|
    mem_of_le_of_hilbertFun_eq (I := Jsat.toIdeal ⊔ Ideal.span {X 2}) (J := ⊤) le_top
      (hN0.trans (hilbertFun_top ℂ 2 (N + 1)).symm) Submodule.mem_top
      (by simpa using (isHomogeneous_X ℂ i).pow (N + 1))
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hb_span
  obtain ⟨M, hM⟩ := HomogeneousIdeal.mem_irrelevantSaturation_iff.mp ha_sat
  have haI := hM _ (Ideal.pow_mem_pow
    (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (isHomogeneous_X ℂ i)) M)
  have hev := congrArg (eval w) (show (X i : R₃) ^ (M + (N + 1)) =
      X i ^ M * a + X i ^ M * (X 2 * q) by rw [pow_add, ← hab, mul_add])
  rw [map_pow, eval_X, map_add, hwI _ haI, zero_add, map_mul, map_mul, eval_X, hw2,
    zero_mul, mul_zero] at hev; exact eq_zero_of_pow_eq_zero hev
private lemma isWeaklyRegular_pair_map_linearSubst (A : GL₃) {g₁ g₂ : R₃}
    (hwr : IsWeaklyRegular R₃ [g₁, g₂]) :
    IsWeaklyRegular R₃ [linearSubst A.1 g₁, linearSubst A.1 g₂] := by
  have hrw {a b : R₃} : IsWeaklyRegular R₃ [a, b] ↔
      IsSMulRegular R₃ a ∧ IsSMulRegular (R₃ ⧸ Ideal.span {a}) b := by
    rw [show [a, b] = [a] ++ [b] from rfl, isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff, isWeaklyRegular_singleton_iff, Ideal.ofList_singleton,
      Ideal.smul_eq_mul, Ideal.mul_top]
  rw [hrw] at hwr ⊢
  have hspan (g x : R₃) :
      x ∈ Ideal.span {linearSubst A.1 g} ↔ linearSubst A.1⁻¹ x ∈ Ideal.span {g} := by
    rw [show Ideal.span {linearSubst A.1 g} = (Ideal.span {g}).map (linearSubst A.1).toRingHom by
      rw [Ideal.map_span, Set.image_singleton]; rfl, mem_map_linearSubst_iff]
  refine ⟨fun x y hxy ↦ ?_, (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun x hx ↦ ?_⟩
  · have h := congrArg (linearSubst A.1) (hwr.1 <| by
      simpa only [smul_eq_mul, map_mul, linearSubst_coe_inv_cancel] using
        congrArg (linearSubst A.1⁻¹) hxy)
    rwa [linearSubst_cancel_inv, linearSubst_cancel_inv] at h
  · rw [hspan, smul_eq_mul, map_mul, linearSubst_coe_inv_cancel] at hx
    exact (hspan _ _).mpr ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hwr.2 _ hx)
private lemma global_to_local_chartPoly_sum {I : Ideal R₃} (hI : I.IsHomogeneous 𝒜₃)
    (hreg : I = ⊤ ∨ ∃ a₁ a₂ : ℕ, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ ∃ g₁ g₂ : R₃,
      g₁ ∈ I ∧ g₂ ∈ I ∧ g₁.IsHomogeneous a₁ ∧ g₂.IsHomogeneous a₂ ∧ IsWeaklyRegular R₃ [g₁, g₂]) :
    ∃ (hfin : (TauCeti.complexProjectiveZeroLocus (fun g : I ↦ (g : R₃))).Finite)
      (frameOf : ℙ² → GL₃),
      (∀ p ∈ TauCeti.complexProjectiveZeroLocus (fun g : I ↦ (g : R₃)),
        IsFrameAt (frameOf p) p) ∧
      ((eventualHilbertFun ℂ I : ℕ) : ℕ∞) = ∑ p ∈ hfin.toFinset, Module.length ℂ (𝒪_alg ⧸
        (I.map ((TauCeti.dehomogenize (2 : Fin 3)).comp
          (linearSubst (frameOf p).1)).toRingHom).map (algebraMap R₂ 𝒪_alg)) := by
  classical
  let δ := TauCeti.dehomogenize (R := ℂ) (2 : Fin 3)
  let V := TauCeti.complexProjectiveZeroLocus (fun g : I ↦ (g : R₃))
  let J : HIdeal₃ := ⟨I, hI⟩
  have hsat : (HomogeneousIdeal.irrelevantSaturation J).IsSaturated :=
    HomogeneousIdeal.isSaturated_iff_irrelevantSaturation_eq_self.mpr
      (HomogeneousIdeal.irrelevantSaturation_idem J)
  obtain ⟨ℓ, hℓ_hom, hℓ0, hℓ_reg⟩ := exists_linearForm_isSMulRegular_of_isSaturated hsat
  obtain ⟨A, hA⟩ := exists_linearSubst_eq_X_two hℓ_hom hℓ0
  let I' := I.map (linearSubst A.1).toRingHom
  have hI' : I'.IsHomogeneous 𝒜₃ := isHomogeneous_map_linearSubst A hI
  let J' : HIdeal₃ := ⟨I', hI'⟩
  have hX2_reg : IsSMulRegular
      (R₃ ⧸ (HomogeneousIdeal.irrelevantSaturation J').toIdeal) (X 2 : R₃) := by
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]; intro p hp
    rw [irrelevantSaturation_map_linearSubst A hI, mem_map_linearSubst_iff] at hp ⊢
    rw [smul_eq_mul, map_mul, show linearSubst A.1⁻¹ (X 2) = ℓ by
      rw [← hA, linearSubst_coe_inv_cancel]] at hp
    exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ ℓ).mp hℓ_reg _ hp
  have hreg' : I' = ⊤ ∨ ∃ a₁ a₂ : ℕ, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ ∃ g₁ g₂ : R₃, g₁ ∈ I' ∧ g₂ ∈ I' ∧
      g₁.IsHomogeneous a₁ ∧ g₂.IsHomogeneous a₂ ∧ IsWeaklyRegular R₃ [g₁, g₂] := by
    rcases hreg with rfl | ⟨a₁, a₂, ha₁, ha₂, g₁, g₂, hg₁, hg₂, hh₁, hh₂, hwr⟩
    · exact Or.inl ((Ideal.eq_top_iff_one I').mpr <|
        (map_one (linearSubst A.1).toRingHom) ▸ Ideal.mem_map_of_mem _ Submodule.mem_top)
    · exact Or.inr ⟨a₁, a₂, ha₁, ha₂, linearSubst A.1 g₁, linearSubst A.1 g₂,
        Ideal.mem_map_of_mem _ hg₁, Ideal.mem_map_of_mem _ hg₂,
        (isHomogeneous_linearSubst_iff A).mpr hh₁,
        (isHomogeneous_linearSubst_iff A).mpr hh₂, isWeaklyRegular_pair_map_linearSubst A hwr⟩
  obtain ⟨hModFin, hHilbFin⟩ :=
    moduleFinite_and_eventualHilbertFun_eq_finrank_dehomogenize hI' hreg' hX2_reg
  have hHilbEq : eventualHilbertFun ℂ I = eventualHilbertFun ℂ I' := by
    simp only [I', eventualHilbertFun_def, hilbertFun_map_linearSubst]
  let J₂ := I'.map δ.toRingHom
  have hstab_sat : ∃ N D : ℕ, ∀ k ≥ N,
      hilbertFun ℂ 2 (HomogeneousIdeal.irrelevantSaturation J').toIdeal k = D := by
    obtain ⟨N₀, hN₀⟩ := HomogeneousIdeal.eventually_eq_of_irrelevantSaturation_eq
      (J := J') (K := HomogeneousIdeal.irrelevantSaturation J')
      (HomogeneousIdeal.irrelevantSaturation_idem J').symm
    obtain ⟨N₁, D, hN₁⟩ := hilbertFun_eventually_const_of_exists_regular_pair hI' hreg'
    refine ⟨max N₀ N₁, D, fun k hk ↦ ?_⟩
    have heq : hilbertFun ℂ 2 I' k =
        hilbertFun ℂ 2 (HomogeneousIdeal.irrelevantSaturation J').toIdeal k :=
      congrArg (fun U : Submodule ℂ (𝒜₃ k) ↦ Module.finrank ℂ (𝒜₃ k ⧸ U))
        (Submodule.ext fun ⟨p, hp⟩ ↦ hN₀ k ((le_max_left N₀ N₁).trans hk) p hp)
    exact heq.symm.trans (hN₁ k ((le_max_right N₀ N₁).trans hk))
  let ptOf (c : Fin 2 → ℂ) : ℙ² := Projectivization.mk ℂ
    ((A * translationFrame c).1 *ᵥ ![0, 0, 1]) (frameBaseVec_ne_zero (A * translationFrame c))
  have hpt_vec (c : Fin 2 → ℂ) :
      (A * translationFrame c).1 *ᵥ (![0, 0, 1] : Fin 3 → ℂ) = A.1 *ᵥ ![c 0, c 1, 1] := by
    rw [Units.val_mul, ← mulVec_mulVec]; congr 1; ext i; fin_cases i <;>
      simp [translationFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hins (c : Fin 2 → ℂ) : (2 : Fin 3).insertNth 1 c = ![c 0, c 1, 1] := by
    ext i; fin_cases i <;> rfl
  have hev_J₂ (c : Fin 2 → ℂ) : c ∈ zeroLocus ℂ J₂ ↔ ptOf c ∈ V := by
    rw [mem_zeroLocus_iff, mem_idealZeroLocus_mk hI, hpt_vec]
    refine ⟨fun hc f hf ↦ ?_, fun hpt P hP ↦ ?_⟩
    · rw [← eval_linearSubst A.1, ← hins c, ← TauCeti.eval_dehomogenize, ← aeval_eq_eval_complex]
      exact hc _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hf))
    · rw [aeval_eq_eval_complex]
      refine Submodule.span_induction (p := fun P _ ↦ eval c P = 0) ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun a _ _ h1 ↦ by simp [h1]) hP
      rintro _ ⟨g, hgI', rfl⟩
      rw [show eval c (δ.toRingHom g) = eval (A.1 *ᵥ ![c 0, c 1, 1]) (linearSubst A.1⁻¹ g) by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TauCeti.eval_dehomogenize, hins,
          eval_linearSubst, mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_inv, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]]
      exact hpt _ ((mem_map_linearSubst_iff A I g).mp hgI')
  have hpt_inj : Set.InjOn ptOf (zeroLocus ℂ J₂) := fun c₁ _ c₂ _ h12 ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h12; rw [hpt_vec, hpt_vec] at ha
    have ha' : (a : ℂ) • (![c₂ 0, c₂ 1, 1] : Fin 3 → ℂ) = ![c₁ 0, c₁ 1, 1] := by
      have hm := congrArg (A⁻¹.1 *ᵥ ·) ha
      rwa [Units.smul_def, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mulVec, one_mulVec] at hm
    have ha1 : (a : ℂ) = 1 := by simpa using congrFun ha' 2
    rw [ha1, one_smul] at ha'; ext j; fin_cases j <;>
      [exact (congrFun ha' 0).symm; exact (congrFun ha' 1).symm]
  have hpt_img : ptOf '' zeroLocus ℂ J₂ = V := by
    refine Set.Subset.antisymm (by rintro _ ⟨c, hc, rfl⟩; exact (hev_J₂ c).mp hc) fun p hp ↦ ?_
    let w : Fin 3 → ℂ := A⁻¹.1 *ᵥ p.rep
    have hw_mul : A.1 *ᵥ w = p.rep := by
      dsimp [w]; rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have hw0 : w ≠ 0 := fun h0 ↦ p.rep_ne_zero (by rw [← hw_mul, h0, mulVec_zero])
    have hwI' : ∀ g ∈ I', eval w g = 0 := fun g hg ↦ by
      rw [← linearSubst_cancel_inv A g, eval_linearSubst, hw_mul]
      exact (mem_idealZeroLocus_mk hI p.rep p.rep_ne_zero).mp (p.mk_rep.symm ▸ hp) _
        ((mem_map_linearSubst_iff A I g).mp hg)
    have hw2 : w 2 ≠ 0 := eval_X_two_ne_zero_of_isSMulRegular hI' hstab_sat hX2_reg hw0 hwI'
    let c : Fin 2 → ℂ := ![(w 2)⁻¹ * w 0, (w 2)⁻¹ * w 1]
    have hcw : w 2 • (![c 0, c 1, 1] : Fin 3 → ℂ) = w := by
      ext i; fin_cases i <;> simp [c, mul_inv_cancel_left₀ hw2]
    have hmul : A.1 *ᵥ (w 2 • (![c 0, c 1, 1] : Fin 3 → ℂ)) = p.rep := hcw.symm ▸ hw_mul
    have hpt_eq : ptOf c = p := ((Projectivization.mk_eq_mk_iff ℂ _ p.rep _ p.rep_ne_zero).mpr
      ⟨Units.mk0 (w 2)⁻¹ (inv_ne_zero hw2), by
        rw [Units.smul_def, Units.val_mk0, hpt_vec, ← hmul, mulVec_smul, smul_smul,
          inv_mul_cancel₀ hw2, one_smul]⟩).trans p.mk_rep
    exact ⟨c, (hev_J₂ c).mpr (hpt_eq.symm ▸ hp), hpt_eq⟩
  have hfin_aff := finite_zeroLocus hModFin
  have hfin_proj : V.Finite := hpt_img ▸ hfin_aff.image ptOf
  have hex_c (p : ℙ²) (hp : p ∈ V) : ∃ c ∈ zeroLocus ℂ J₂, ptOf c = p := by rwa [← hpt_img] at hp
  let frameOf (p : ℙ²) : GL₃ :=
    if hp : p ∈ V then A * translationFrame (hex_c p hp).choose else frameAt p
  have hframeOf (p : ℙ²) (hp : p ∈ V) : IsFrameAt (frameOf p) p := by
    dsimp only [frameOf]; rw [dite_eq_left hp]; exact (hex_c p hp).choose_spec.2
  have hframe_pt (c : Fin 2 → ℂ) (hc : c ∈ zeroLocus ℂ J₂) :
      frameOf (ptOf c) = A * translationFrame c := by
    have hp := (hev_J₂ c).mp hc; dsimp only [frameOf]
    rw [dite_eq_left hp, hpt_inj (hex_c _ hp).choose_spec.1 hc (hex_c _ hp).choose_spec.2]
  refine ⟨hfin_proj, frameOf, hframeOf, ?_⟩
  rw [hHilbEq, hHilbFin, finrank_quotient_eq_sum_length_localization hModFin]
  have himg_fin : hfin_proj.toFinset = hfin_aff.toFinset.image ptOf := by
    ext p; simp only [Set.Finite.mem_toFinset, Finset.mem_image, ← hpt_img, Set.mem_image]; rfl
  rw [himg_fin, Finset.sum_image fun c₁ hc₁ c₂ hc₂ h12 ↦
    hpt_inj (hfin_aff.mem_toFinset.mp hc₁) (hfin_aff.mem_toFinset.mp hc₂) h12]
  refine Finset.sum_congr rfl fun c hc ↦ ?_; rw [hframe_pt c (hfin_aff.mem_toFinset.mp hc)]
  rw [show J₂.map (taylor c).toRingHom =
      I.map (δ.comp (linearSubst (A * translationFrame c).1)).toRingHom by
    dsimp [J₂, I']; rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (Ideal.map · I) (RingHom.ext fun f ↦ by
      change taylor c (δ (linearSubst A.1 f)) = δ (linearSubst (A * translationFrame c).1 f)
      rw [taylor_dehomogenize_linearSubst_eq_chartPoly, chartPoly_eq_dehomogenize_linearSubst])]
private lemma idealZeroLocus_jacobianIdeal {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d)
    (hd : 1 ≤ d) :
    TauCeti.complexProjectiveZeroLocus (fun g : jacobianIdeal f ↦ (g : R₃)) = projSingLocus f := by
  ext p; rw [← p.mk_rep, mem_idealZeroLocus_mk (isHomogeneous_jacobianIdeal hf),
    mem_projSingLocus_iff_forall_pderiv hf hd]; simp_rw [mem_projZeroLocus_mk hf.pderiv]
  exact ⟨fun h i ↦ h _ (RingTheory.derivation_mem_jacobianIdeal _ f i), fun h g hg ↦
    RingHom.mem_ker.mp ((RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ RingHom.mem_ker.mpr (h i)) hg)⟩
private lemma jacobianIdeal_regular_pair {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hsq : Squarefree f) : jacobianIdeal f = ⊤ ∨ ∃ a₁ a₂ : ℕ, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ ∃ g₁ g₂ : R₃,
      g₁ ∈ jacobianIdeal f ∧ g₂ ∈ jacobianIdeal f ∧ g₁.IsHomogeneous a₁ ∧ g₂.IsHomogeneous a₂ ∧
      IsWeaklyRegular R₃ [g₁, g₂] := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · left; obtain ⟨i, hi⟩ : ∃ i : Fin 3, pderiv i f ≠ 0 := by
      by_contra! hall; exact not_isUnit_zero (isRelPrime_pderiv_of_squarefree hf le_rfl hsq 0
        fun i ↦ by rw [hall i])
    have hC := totalDegree_eq_zero_iff_eq_C.mp (hf.pderiv.totalDegree hi)
    exact Ideal.eq_top_of_isUnit_mem _ (RingTheory.derivation_mem_jacobianIdeal _ f i)
      (hC ▸ IsUnit.map C (isUnit_iff_ne_zero.mpr fun h ↦ hi (by simpa [h] using hC)))
  · right; obtain ⟨g₁, g₂, hg₁, hg₂, hh₁, hh₂, hwr⟩ := exists_coprime_pair_in_span_three
      (u := fun i ↦ pderiv i f) (fun _ ↦ hf.pderiv) (isRelPrime_pderiv_of_squarefree hf hd hsq)
    have hle : Ideal.span (Set.range fun i : Fin 3 ↦ pderiv i f) ≤ jacobianIdeal f :=
      Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ RingTheory.derivation_mem_jacobianIdeal _ f i
    exact ⟨d - 1, d - 1, by omega, by omega, g₁, g₂, hle hg₁, hle hg₂, hh₁, hh₂, hwr⟩
/-- Finiteness of `projSingLocus`: the singular locus in `ℙ²(ℂ)` of any reduced homogeneous
ternary form `f` of degree `d ≥ 1` is finite. -/
theorem finite_projSingLocus {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hsq : Squarefree f) : (projSingLocus f).Finite := by
  obtain ⟨hfin, -, -, -⟩ := global_to_local_chartPoly_sum (isHomogeneous_jacobianIdeal hf)
    (jacobianIdeal_regular_pair hf hd hsq)
  rwa [idealZeroLocus_jacobianIdeal hf hd] at hfin
/-- `Finset` of singular points of `f` in `ℙ²(ℂ)` (empty if `projSingLocus f` is infinite). -/
noncomputable def projSingFinset (f : R₃) : Finset ℙ² :=
  have _ : Decidable (projSingLocus f).Finite := Classical.propDecidable _
  if h : (projSingLocus f).Finite then h.toFinset else ∅
theorem projSingFinset_eq_toFinset {f : R₃} (h : (projSingLocus f).Finite) :
    projSingFinset f = h.toFinset := by dsimp [projSingFinset]; split_ifs; rfl
theorem mem_projSingFinset_iff {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hsq : Squarefree f) {p : ℙ²} : p ∈ projSingFinset f ↔ p ∈ projSingLocus f := by
  rw [projSingFinset_eq_toFinset (finite_projSingLocus hf hd hsq), Set.Finite.mem_toFinset]
/-- Total Tjurina number `τ(C) = ∑ p ∈ projSingFinset f, τ_p(f) ∈ ℕ`. -/
noncomputable def totalTjurinaNumber (f : R₃) : ℕ :=
  ∑ p ∈ projSingFinset f, ENat.toNat (localTjurinaNumber p f)
theorem totalTjurinaNumber_def (f : R₃) :
    totalTjurinaNumber f = ∑ p ∈ projSingFinset f, ENat.toNat (localTjurinaNumber p f) := rfl
/-- Total Milnor number `μ(C) = ∑ p ∈ projSingFinset f, μ_p(f) ∈ ℕ`. -/
noncomputable def totalMilnorNumber (f : R₃) : ℕ :=
  ∑ p ∈ projSingFinset f, ENat.toNat (localMilnorNumber p f)
theorem totalMilnorNumber_def (f : R₃) :
    totalMilnorNumber f = ∑ p ∈ projSingFinset f, ENat.toNat (localMilnorNumber p f) := rfl
private lemma map_jacobianIdeal_dehomogenize_linearSubst {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d)
    (hd : 1 ≤ d) (A : GL₃) :
    (jacobianIdeal f).map
        ((TauCeti.dehomogenize (2 : Fin 3)).comp (linearSubst A.1)).toRingHom =
      MvPolynomial.tjurinaIdeal (chartPoly A f) := by
  rw [show ((TauCeti.dehomogenize (2 : Fin 3)).comp (linearSubst A.1)).toRingHom =
      (TauCeti.dehomogenize (2 : Fin 3)).toRingHom.comp (linearSubst A.1).toRingHom from rfl,
    ← Ideal.map_map, ← jacobianIdeal_linearSubst,
    map_jacobianIdeal_dehomogenize_eq_tjurinaIdeal ((isHomogeneous_linearSubst_iff A).mpr hf) hd,
    chartPoly_eq_dehomogenize_linearSubst]
/-- Global-to-local Tjurina sum in `ℕ∞`: `∑ p ∈ projSingFinset f, τ_p(f) = jacobianDegree f`. -/
theorem sum_localTjurinaNumber_eq_jacobianDegree {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d)
    (hd : 1 ≤ d) (hsq : Squarefree f) :
    ∑ p ∈ projSingFinset f, localTjurinaNumber p f = ((jacobianDegree f : ℕ) : ℕ∞) := by
  obtain ⟨hfin, frameOf, hframe, hsum⟩ := global_to_local_chartPoly_sum
    (isHomogeneous_jacobianIdeal hf) (jacobianIdeal_regular_pair hf hd hsq)
  have hset : hfin.toFinset = projSingFinset f := by
    ext p; rw [Set.Finite.mem_toFinset, idealZeroLocus_jacobianIdeal hf hd,
      mem_projSingFinset_iff hf hd hsq]
  rw [jacobianDegree_def, hsum, hset]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_sing : p ∈ TauCeti.complexProjectiveZeroLocus (fun g : jacobianIdeal f ↦ (g : R₃)) := by
    rwa [idealZeroLocus_jacobianIdeal hf hd, ← mem_projSingFinset_iff hf hd hsq]
  rw [map_jacobianIdeal_dehomogenize_linearSubst hf hd (frameOf p),
    length_localization_tjurinaIdeal_eq_analyticTjurinaNumber,
    ← chartGerm_def, ← localTjurinaNumber_eq_chartGerm (hframe p hp_sing) hf]
/-- Every point `p ∈ ℙ²(ℂ)` has finite local Tjurina number `localTjurinaNumber p f < ⊤`. -/
theorem localTjurinaNumber_lt_top {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hsq : Squarefree f) (p : ℙ²) : localTjurinaNumber p f < ⊤ := by
  by_cases hp : p ∈ projSingLocus f
  · have hle := Finset.single_le_sum (f := fun q ↦ localTjurinaNumber q f) (fun _ _ ↦ bot_le)
      ((mem_projSingFinset_iff hf hd hsq).mpr hp)
    rw [sum_localTjurinaNumber_eq_jacobianDegree hf hd hsq] at hle
    exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)
  · rw [mem_projSingLocus_iff_one_le_localTjurinaNumber hf hd, not_le, Order.lt_one_iff] at hp
    rw [hp]; exact ENat.natCast_lt_top 0
/-- Jacobian degree equals total Tjurina number: `jacobianDegree f = totalTjurinaNumber f`. -/
theorem jacobianDegree_eq_sum_localTjurinaNumber {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d)
    (hd : 1 ≤ d) (hsq : Squarefree f) : jacobianDegree f = totalTjurinaNumber f := by
  have hsum := sum_localTjurinaNumber_eq_jacobianDegree hf hd hsq
  have hcast : ((totalTjurinaNumber f : ℕ) : ℕ∞) =
      ∑ p ∈ projSingFinset f, localTjurinaNumber p f := by
    rw [totalTjurinaNumber_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦
      ENat.natCast_toNat (localTjurinaNumber_lt_top hf hd hsq p).ne
  exact Nat.cast_injective (R := ℕ∞) (hsum.symm.trans hcast.symm)
/-- du Plessis--Wall freeness criterion in terms of `totalTjurinaNumber`. -/
theorem duPlessisWall_totalTjurinaNumber {d : ℕ} {f : R₃} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hsq : Squarefree f) :
    IsFreePlaneCurve d f ↔ (d - 1) ^ 2 - mdr f * (d - 1 - mdr f) = totalTjurinaNumber f := by
  rw [duPlessisWall_isFreePlaneCurve_iff hf hd hsq,
    jacobianDegree_eq_sum_localTjurinaNumber hf hd hsq]
/-- Global K. Saito equality: for locally quasi-homogeneous `f`, `τ(f) = μ(f)`. -/
theorem totalTjurinaNumber_eq_totalMilnorNumber_of_forall_isQuasiHomogeneousAt {d : ℕ} {f : R₃}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    (hqh : ∀ p ∈ projSingLocus f, IsQuasiHomogeneousAt p f) :
    totalTjurinaNumber f = totalMilnorNumber f := by
  rw [totalTjurinaNumber_def, totalMilnorNumber_def]; exact Finset.sum_congr rfl fun p hp ↦ by
    rw [(hqh p ((mem_projSingFinset_iff hf hd hsq).mp hp)).localTjurinaNumber_eq_localMilnorNumber]
/-! #### 4b. Global Bézout's theorem in `ℙ²(ℂ)` -/
private lemma ne_zero_and_isWeaklyRegular_of_isRelPrime {d e : ℕ} {F G : R₃}
    (hF : F.IsHomogeneous d) (hd : 1 ≤ d) (hG : G.IsHomogeneous e) (he : 1 ≤ e)
    (hcop : IsRelPrime F G) : F ≠ 0 ∧ G ≠ 0 ∧ IsWeaklyRegular R₃ [F, G] := by
  have hnot_unit {m : ℕ} {H : R₃} (hH : H.IsHomogeneous m) (hm : 1 ≤ m) : ¬ IsUnit H := by
    rintro ⟨u, hu⟩; have hmul : ((u : R₃) * (u⁻¹ : R₃ˣ)).totalDegree = 0 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]; exact totalDegree_one
    rw [totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero, hu,
      hH.totalDegree (hu ▸ u.ne_zero)] at hmul; omega
  have hF0 : F ≠ 0 := fun h0 ↦ hnot_unit hG he (hcop (h0 ▸ dvd_zero G) dvd_rfl)
  refine ⟨hF0, fun h0 ↦ hnot_unit hF hd (hcop dvd_rfl (h0 ▸ dvd_zero F)), ?_⟩
  rw [show [F, G] = [F] ++ [G] from rfl, isWeaklyRegular_append_iff,
    isWeaklyRegular_singleton_iff, isWeaklyRegular_singleton_iff, Ideal.ofList_singleton,
    Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨fun x y hxy ↦ mul_left_cancel₀ hF0 (by simpa [smul_eq_mul] using hxy),
    (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun x hx ↦ ?_⟩
  rw [Ideal.mem_span_singleton] at hx ⊢
  exact UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hF0
    (fun {p} h1 h2 hp ↦ hp.not_isUnit (hcop h1 h2)) hx
private lemma isHomogeneous_span_pair {d e : ℕ} {F G : R₃} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous e) : (Ideal.span ({F, G} : Set R₃)).IsHomogeneous 𝒜₃ := by
  rw [← Set.singleton_union, Ideal.span_union]
  exact (Ideal.homogeneous_span 𝒜₃ {F} (by rintro _ rfl; exact ⟨d, hF⟩)).sup
    (Ideal.homogeneous_span 𝒜₃ {G} (by rintro _ rfl; exact ⟨e, hG⟩))
private lemma idealZeroLocus_span_pair {d e : ℕ} {F G : R₃} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous e) :
    TauCeti.complexProjectiveZeroLocus (fun g : Ideal.span ({F, G} : Set R₃) ↦ (g : R₃)) =
      projZeroLocus F ∩ projZeroLocus G := by
  ext p; rw [← p.mk_rep, mem_idealZeroLocus_mk (isHomogeneous_span_pair hF hG),
    Set.mem_inter_iff, mem_projZeroLocus_mk hF, mem_projZeroLocus_mk hG]
  exact ⟨fun h ↦ ⟨h F (Ideal.subset_span (by simp)), h G (Ideal.subset_span (by simp))⟩,
    fun ⟨h1, h2⟩ q hq ↦ (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption) :
      Ideal.span ({F, G} : Set R₃) ≤ RingHom.ker (eval p.rep)) hq⟩
/-- Finiteness of projective curve intersections for coprime forms `F, G` of degrees `d, e ≥ 1`. -/
theorem finite_projInter {d e : ℕ} {F G : R₃} (hF : F.IsHomogeneous d) (hd : 1 ≤ d)
    (hG : G.IsHomogeneous e) (he : 1 ≤ e) (hcop : IsRelPrime F G) :
    (projZeroLocus F ∩ projZeroLocus G).Finite := by
  obtain ⟨-, -, hwr⟩ := ne_zero_and_isWeaklyRegular_of_isRelPrime hF hd hG he hcop
  obtain ⟨hfin, -, -, -⟩ := global_to_local_chartPoly_sum (isHomogeneous_span_pair hF hG)
    (Or.inr ⟨d, e, hd, he, F, G, Ideal.subset_span (by simp),
      Ideal.subset_span (by simp), hF, hG, hwr⟩)
  rwa [idealZeroLocus_span_pair hF hG] at hfin
/-- `Finset` of common zeroes `V_+(F) ∩ V_+(G)` in `ℙ²(ℂ)` (empty if infinite). -/
noncomputable def projInterFinset (F G : R₃) : Finset ℙ² :=
  have _ : Decidable (projZeroLocus F ∩ projZeroLocus G).Finite := Classical.propDecidable _
  if h : (projZeroLocus F ∩ projZeroLocus G).Finite then h.toFinset else ∅
theorem projInterFinset_eq_toFinset {F G : R₃} (h : (projZeroLocus F ∩ projZeroLocus G).Finite) :
    projInterFinset F G = h.toFinset := by dsimp [projInterFinset]; split_ifs; rfl
theorem mem_projInterFinset_iff {d e : ℕ} {F G : R₃} (hF : F.IsHomogeneous d) (hd : 1 ≤ d)
    (hG : G.IsHomogeneous e) (he : 1 ≤ e) (hcop : IsRelPrime F G) {p : ℙ²} :
    p ∈ projInterFinset F G ↔ p ∈ projZeroLocus F ∩ projZeroLocus G := by
  rw [projInterFinset_eq_toFinset (finite_projInter hF hd hG he hcop), Set.Finite.mem_toFinset]
/-- Global Bézout's theorem in `ℕ∞`: `∑ p ∈ projInterFinset F G, localInterMult p F G = d * e`. -/
theorem sum_localInterMult_eq_mul_deg_enat {d e : ℕ} {F G : R₃} (hF : F.IsHomogeneous d)
    (hd : 1 ≤ d) (hG : G.IsHomogeneous e) (he : 1 ≤ e) (hcop : IsRelPrime F G) :
    ∑ p ∈ projInterFinset F G, localInterMult p F G = ((d * e : ℕ) : ℕ∞) := by
  obtain ⟨-, -, hwr⟩ := ne_zero_and_isWeaklyRegular_of_isRelPrime hF hd hG he hcop
  let I := Ideal.span ({F, G} : Set R₃)
  obtain ⟨hfin, frameOf, hframe, hsum⟩ := global_to_local_chartPoly_sum
    (isHomogeneous_span_pair hF hG) (Or.inr ⟨d, e, hd, he, F, G,
      Ideal.subset_span (by simp), Ideal.subset_span (by simp), hF, hG, hwr⟩)
  have hev_prod : eventualHilbertFun ℂ I = d * e := by
    refine eventualHilbertFun_eq_of_eventually_eq ⟨d + e, fun k hk ↦ ?_⟩
    have hci := hilbertFun_completeIntersection_codim_n_eq_prod (K := ℂ) (n := 2)
      (f := ![F, G]) (a := ![d, e]) (b := k) hwr (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption) (by simp [Fin.sum_univ_two]; omega)
    rw [show Ideal.ofList (List.ofFn ![F, G]) = I by
      rw [show List.ofFn ![F, G] = [F] ++ [G] by simp [List.ofFn_succ],
        Ideal.ofList_append, Ideal.ofList_singleton, Ideal.ofList_singleton,
        ← Ideal.span_union, Set.singleton_union], Fin.prod_univ_two] at hci; exact hci
  have hset : hfin.toFinset = projInterFinset F G := by
    ext p; rw [Set.Finite.mem_toFinset, idealZeroLocus_span_pair hF hG,
      mem_projInterFinset_iff hF hd hG he hcop]
  rw [← hev_prod, hsum, hset]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_in : p ∈ TauCeti.complexProjectiveZeroLocus (fun g : I ↦ (g : R₃)) := by
    rwa [idealZeroLocus_span_pair hF hG, ← mem_projInterFinset_iff hF hd hG he hcop]
  rw [show I.map ((TauCeti.dehomogenize (2 : Fin 3)).comp (linearSubst (frameOf p).1)).toRingHom =
      Ideal.span {chartPoly (frameOf p) F, chartPoly (frameOf p) G} by
    dsimp [I]; rw [Ideal.map_span, Set.image_pair]; simp [chartPoly_eq_dehomogenize_linearSubst],
    length_localization_span_pair_eq_analyticInterMult, ← chartGerm_def, ← chartGerm_def,
    ← localInterMult_eq_chartGerm (hframe p hp_in) hF hG]
/-- Every intersection point of coprime homogeneous curves `F, G` (`d, e ≥ 1`) has finite
local intersection multiplicity `localInterMult p F G < ⊤`. -/
theorem localInterMult_lt_top {d e : ℕ} {F G : R₃} (hF : F.IsHomogeneous d) (hd : 1 ≤ d)
    (hG : G.IsHomogeneous e) (he : 1 ≤ e) (hcop : IsRelPrime F G) {p : ℙ²}
    (hp : p ∈ projInterFinset F G) : localInterMult p F G < ⊤ := by
  have hle := Finset.single_le_sum (f := fun q ↦ localInterMult q F G) (fun _ _ ↦ bot_le) hp
  rw [sum_localInterMult_eq_mul_deg_enat hF hd hG he hcop] at hle
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)
/-- Global Bézout's theorem in `ℕ`: `∑ p ∈ projInterFinset F G, ENat.toNat (I_p(F, G)) = d * e`. -/
theorem sum_localInterMult_eq_mul_deg {d e : ℕ} {F G : R₃} (hF : F.IsHomogeneous d) (hd : 1 ≤ d)
    (hG : G.IsHomogeneous e) (he : 1 ≤ e) (hcop : IsRelPrime F G) :
    ∑ p ∈ projInterFinset F G, ENat.toNat (localInterMult p F G) = d * e := by
  have hsum := sum_localInterMult_eq_mul_deg_enat hF hd hG he hcop
  have hcast : ((∑ p ∈ projInterFinset F G, ENat.toNat (localInterMult p F G) : ℕ) : ℕ∞) =
      ∑ p ∈ projInterFinset F G, localInterMult p F G := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun p hp ↦
      ENat.natCast_toNat (localInterMult_lt_top hF hd hG he hcop hp).ne
  exact Nat.cast_injective (R := ℕ∞) (hcast.trans hsum)
/-! #### 4c. Concrete non-vacuity witnesses over `ℂ` -/
private lemma isRelPrime_X_complex {i j : Fin 3} (hij : i ≠ j) : IsRelPrime (X i : R₃) (X j) :=
  (prime_X (R := ℂ) (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr fun ⟨q, hq⟩ ↦ by
    simpa [Pi.single_eq_of_ne hij] using congrArg (eval (Pi.single j (1 : ℂ))) hq
private lemma isQuasiHomogeneousAt_triangle_single {p : ℙ²} {i : Fin 3} (hi : p.rep i ≠ 0)
    (hj : ∀ j ≠ i, p.rep j = 0) : IsQuasiHomogeneousAt p (X 0 * X 1 * X 2) := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r c ↦ match i with
    | 2 => if r = c then 1 else 0
    | 1 => if (r = 0 ∧ c = 0) ∨ (r = 2 ∧ c = 1) ∨ (r = 1 ∧ c = 2) then 1 else 0
    | 0 => if (r = 1 ∧ c = 0) ∨ (r = 2 ∧ c = 1) ∨ (r = 0 ∧ c = 2) then 1 else 0
  have hM_sq : M * Mᵀ = 1 := by
    ext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [M, Matrix.mul_apply]
  let A : GL₃ := ⟨M, Mᵀ, hM_sq, by rw [← mul_eq_one_comm]; exact hM_sq⟩
  have hcol : A.1 *ᵥ (![0, 0, 1] : Fin 3 → ℂ) = Pi.single i 1 := by
    ext r; fin_cases i <;> fin_cases r <;> simp [A, M, Matrix.mulVec, dotProduct]
  have hA : IsFrameAt A p := ((Projectivization.mk_eq_mk_iff ℂ _ p.rep _ p.rep_ne_zero).mpr
    ⟨Units.mk0 (p.rep i)⁻¹ (inv_ne_zero hi), by
      ext k; rw [hcol, Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = i <;> simp [hk, hj, inv_mul_cancel₀ hi]⟩).trans p.mk_rep
  rw [isQuasiHomogeneousAt_iff_chartGerm hA
    (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 2)), chartGerm_def,
    show chartPoly A (X 0 * X 1 * X 2) = X 0 * X 1 by fin_cases i <;> simp [chartPoly_def, A, M]]
  exact isQuasiHomogeneous_ofMvPolynomial_isHomogeneous (by omega)
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1))
/-- Coordinate triangle witness over `ℂ`: `X 0 * X 1 * X 2` is free of degree `3` with
`mdr = 1`, `totalTjurinaNumber = 3`, and `totalMilnorNumber = 3`. -/
theorem witness_triangle_totalTjurina_complex :
    IsFreePlaneCurve 3 (X 0 * X 1 * X 2 : R₃) ∧ mdr (X 0 * X 1 * X 2 : R₃) = 1 ∧
      totalTjurinaNumber (X 0 * X 1 * X 2) = 3 ∧ totalMilnorNumber (X 0 * X 1 * X 2) = 3 := by
  let f : R₃ := X 0 * X 1 * X 2
  have hf : f.IsHomogeneous 3 :=
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 2)
  have hsq : Squarefree f := squarefree_mul_iff.mpr ⟨(isRelPrime_X_complex (by decide)).mul_left
    (isRelPrime_X_complex (by decide)), squarefree_mul_iff.mpr ⟨isRelPrime_X_complex (by decide),
      (prime_X (R := ℂ) (i := 0)).squarefree, (prime_X (R := ℂ) (i := 1)).squarefree⟩,
    (prime_X (R := ℂ) (i := 2)).squarefree⟩
  have hρ₁ : (![X 0, -X 1, 0] : Fin 3 → R₃) ∈ jacobianSyzygyPiece f 1 :=
    mem_jacobianSyzygyPiece_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [isHomogeneous_zero,
      isHomogeneous_X, (isHomogeneous_X ℂ (1 : Fin 3)).neg],
      mem_jacobianSyzygySubmodule_iff.mpr (by simp [f, Fin.sum_univ_three]; ring)⟩
  have hρ₂ : (![0, X 1, -X 2] : Fin 3 → R₃) ∈ jacobianSyzygyPiece f 1 :=
    mem_jacobianSyzygyPiece_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [isHomogeneous_zero,
      isHomogeneous_X, (isHomogeneous_X ℂ (2 : Fin 3)).neg],
      mem_jacobianSyzygySubmodule_iff.mpr (by simp [f, Fin.sum_univ_three]; ring)⟩
  have hcr : crossProduct (![X 0, -X 1, 0] : Fin 3 → R₃) ![0, X 1, -X 2] =
      (C 1 : R₃) • fun i : Fin 3 ↦ pderiv i f :=
    funext fun i ↦ by fin_cases i <;> simp [cross_apply, f] <;> ring
  have hfree := isFreePlaneCurve_of_crossProduct_eq hf (by omega) hsq one_ne_zero hcr
  have hmdr := mdr_eq_of_crossProduct_eq hf (by omega) hsq hρ₁ hρ₂ le_rfl one_ne_zero hcr
  have htau : totalTjurinaNumber f = 3 := by
    have h := (duPlessisWall_totalTjurinaNumber hf (by omega) hsq).mp hfree; rw [hmdr] at h; omega
  have hqh_all : ∀ p ∈ projSingLocus f, IsQuasiHomogeneousAt p f := fun p hp ↦ by
    have hp' := (mem_projSingLocus_iff_forall_pderiv hf (by omega)).mp hp
    have hv (k : Fin 3) : eval p.rep (pderiv k f) = 0 :=
      (mem_projZeroLocus_iff_eval_rep hf.pderiv p).mp (hp' k)
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, p.rep i ≠ 0 := by by_contra! h; exact p.rep_ne_zero (funext h)
    refine isQuasiHomogeneousAt_triangle_single hi fun j hj ↦ ?_
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    simp [f] at h0 h1 h2; fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨hfree, hmdr, htau, (totalTjurinaNumber_eq_totalMilnorNumber_of_forall_isQuasiHomogeneousAt
    hf (by omega) hsq hqh_all).symm.trans htau⟩
/-- Bézout witness over `ℂ`: smooth conic `X 0 ^ 2 - X 1 * X 2` and tangent line `X 1` are
coprime of degrees `2` and `1` with global intersection sum `2`. -/
theorem witness_bezout_conic_line_complex : IsRelPrime (X 0 ^ 2 - X 1 * X 2 : R₃) (X 1) ∧
    ∑ p ∈ projInterFinset (X 0 ^ 2 - X 1 * X 2 : R₃) (X 1),
      ENat.toNat (localInterMult p (X 0 ^ 2 - X 1 * X 2 : R₃) (X 1)) = 2 := by
  let F : R₃ := X 0 ^ 2 - X 1 * X 2
  have hF : F.IsHomogeneous 2 :=
    ((isHomogeneous_X ℂ 0).pow 2).sub ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2))
  have hcop : IsRelPrime F (X 1) := by
    refine IsRelPrime.symm <| (prime_X (R := ℂ) (i := 1)).irreducible.isRelPrime_iff_not_dvd.mpr
      fun ⟨q, hq⟩ ↦ ?_
    have hev := congrArg (eval (![1, 0, 0] : Fin 3 → ℂ)) hq; norm_num [F] at hev
  exact ⟨hcop, by
    simpa using sum_localInterMult_eq_mul_deg hF (by omega) (isHomogeneous_X ℂ 1) (by omega) hcop⟩
end GlobalCorollaries
end Papers.arxiv_2412_08436
