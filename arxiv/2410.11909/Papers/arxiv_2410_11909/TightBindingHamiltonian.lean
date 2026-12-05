module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Jung, "Stop using Landau gauge for
   Tight-binding Models", arXiv:2410.11909 (v1), https://arxiv.org/abs/2410.11909v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11909.CrystalModel
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.MatrixGcd
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight-Binding Peierls Hamiltonians and Momentum-Space Reduction

Formalizes Section 2 (`main.tex:90–100`), Section 3 (`main.tex:102–118`), Section 4
(`main.tex:190–239`), and Appendix B (`main.tex:407–626`) of `arXiv:2410.11909v1` under standard
Lean axioms.

## Main declarations

* `FermionFock`, `fermionCreate`, `fermionAnnihilate`, `fermionCreate_anticomm`,
  `fermionAnnihilate_anticomm`, `fermionCreate_annihilate_anticomm`: second-quantized fermionic
  CAR operators on `ExteriorAlgebra ℂ (ι →₀ ℂ)`.
* `blochTransform`, `blochTransform_inversion`, `blochTransform_parseval`: magnetic Bloch-Fourier
  transform, Fourier inversion, and Parseval identity over `brillouinZone`.
* `realSpaceFockHamOn`, `realSpaceSingleHam`, `realSpaceFockHamOn_iota`,
  `inner_realSpaceSingleHam`: real-space Peierls tight-binding Hamiltonian on Fock and single-
  particle `ℓ²` spaces.
* `linearVecPot`, `blochHamLinear`, `linear_kspace_expectation_of_commensurable`,
  `linear_kspace_iff`, `linearKPhase_reverse_odd`: linear-gauge momentum-space reduction iff
  `∀ R ∈ C.hopSet, Tᵀ Aᵀ R ∈ ℤ²`.
* `gaugeLambdaLiteral`, `gaugeLambdaGeneral`, `blochHamNonlinear`, `nonlinear_kspace_iff`,
  `nonlinear_kspace_iff_of_connected`, `nonlinearKPhase_quad_gauge_cancel_and_sym_unique`,
  `blochHamNonlinear_landauOptimal`, `nonlinearKPhase_reverse_odd`: nonlinear-gauge momentum-space
  reduction iff `Tᵀ A T ∈ ℤ^{2×2}`, repaired phase factors, and optimal Landau-like gauge form.

## Source correspondence

* `main.tex`: `\label{eq:Real-space Hamiltonian}`,
  `\label{theorem:k-space Hamiltonian}`.

## Formalization notes

* Missing `i` factor in the nonlinear `H_k` exponentials (`main.tex:210–214, 234–238, 447–451`)
  is repaired here with `Complex.I`; see `Papers/arxiv_2410_11909/README.md`
  (`## Formalization Notes`, Item 1).
* Literal `{r}_{VT}` in `gaugeLambdaLiteral` agrees with `gaugeLambdaGeneral` on diagonal `T`
  (`gaugeLambdaLiteral_eq_gaugeLambdaGeneral_of_diagonal`) while `gaugeLambdaGeneral` holds for
  arbitrary invertible `T`; see `Papers/arxiv_2410_11909/README.md`
  (`## Formalization Notes`, Item 2).
* The converse of `nonlinear_kspace_iff` requires `ℤ² ⊆ span_ℤ {Δ_m}` (satisfied whenever
  `C.hopGraph.Connected` via `nonlinear_kspace_iff_of_connected`);
  see `Papers/arxiv_2410_11909/README.md` (`## Formalization Notes`, Item 3).
-/

public section
noncomputable section
namespace Papers.arxiv_2410_11909
open Matrix MeasureTheory PaperLib PaperLib.Matrix TightBindingCrystal CliffordAlgebra Fin
open Complex (I exp exp_add exp_conj)
open Real (pi)
open Finsupp (single lsum_single mem_support_iff)
open Finset (sum_congr sum_eq_single mem_univ sum_add_distrib mul_sum sum_mul smul_sum sum_comm
  univ mem_image mem_insert_of_mem mem_insert_self)
local notation "TBCrystal" => TightBindingCrystal
local notation "Mat2ℝ" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Mat2ℤ" => Matrix (Fin 2) (Fin 2) ℤ
local notation "Vec2ℝ" => (Fin 2 → ℝ)
local notation "Vec2ℤ" => (Fin 2 → ℤ)
local notation "iMat" => intMatToReal
local notation "iVec" => intVecToReal
/-! ### Section 1: Orbital Indices and Canonical Fermionic CAR Operators -/
/-- Magnetic-unit-cell internal orbital index `(j, n)` in `mucFinset T hT × Fin C.N_atom`. -/
abbrev MUCOrbital (C : TBCrystal) (T : Mat2ℤ) (hT : T.det ≠ 0) := mucFinset T hT × Fin C.N_atom
/-- Full real-space crystal orbital index `(i, (j, n))` in `ℤ² × MUCOrbital C T hT`. -/
abbrev OrbitalIndex (C : TBCrystal) (T : Mat2ℤ) (hT : T.det ≠ 0) := Vec2ℤ × MUCOrbital C T hT
/-- Canonical fermionic Fock space `ExteriorAlgebra ℂ (ι →₀ ℂ)` over orbital index type `ι`. -/
abbrev FermionFock (ι : Type*) : Type _ := ExteriorAlgebra ℂ (ι →₀ ℂ)
local notation "OrbIdx" => OrbitalIndex
section FermionCAR
variable (ι : Type*)
/-- Fermionic creation operator `c_x†` acting by left exterior multiplication. -/
def fermionCreate (x : ι) : FermionFock ι →ₗ[ℂ] FermionFock ι :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (single x (1 : ℂ)))
@[simp] lemma fermionCreate_apply (x : ι) (ψ : FermionFock ι) : fermionCreate ι x ψ =
  ExteriorAlgebra.ι ℂ (single x (1 : ℂ)) * ψ := by rw [fermionCreate]; rfl
/-- Fermionic annihilation operator `c_x` on `FermionFock ι` via interior contraction. -/
def fermionAnnihilate (x : ι) : FermionFock ι →ₗ[ℂ] FermionFock ι :=
  contractLeft (Q := (0 : QuadraticForm ℂ (ι →₀ ℂ))) (Finsupp.lapply x)
@[simp] lemma fermionAnnihilate_one (x : ι) :
  fermionAnnihilate ι x (1 : FermionFock ι) = 0 := CliffordAlgebra.contractLeft_one (Q := 0) _
@[simp] lemma fermionAnnihilate_iota (x : ι) (v : ι →₀ ℂ) : fermionAnnihilate ι x
  (ExteriorAlgebra.ι ℂ v) = algebraMap ℂ (FermionFock ι) (v x) :=
  CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (ι →₀ ℂ)) (Finsupp.lapply x) v
/-- Canonical anticommutation relation `c_x† c_y† + c_y† c_x† = 0` on `FermionFock ι`. -/
theorem fermionCreate_anticomm (x y : ι) :
  fermionCreate ι x ∘ₗ fermionCreate ι y + fermionCreate ι y ∘ₗ fermionCreate ι x = 0 := by
  ext ψ; simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    fermionCreate_apply, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]
/-- Canonical anticommutation relation `c_x c_y + c_y c_x = 0` on `FermionFock ι`. -/
theorem fermionAnnihilate_anticomm (x y : ι) : fermionAnnihilate ι x ∘ₗ fermionAnnihilate ι y +
  fermionAnnihilate ι y ∘ₗ fermionAnnihilate ι x = 0 := by
  ext ψ; rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, fermionAnnihilate, fermionAnnihilate,
    CliffordAlgebra.contractLeft_comm, neg_add_cancel]
/-- Canonical anticommutation relation `c_x† c_y + c_y c_x† = δ_{x, y} id` on `FermionFock ι`. -/
theorem fermionCreate_annihilate_anticomm [DecidableEq ι] (x y : ι) : fermionCreate ι x ∘ₗ
  fermionAnnihilate ι y + fermionAnnihilate ι y ∘ₗ fermionCreate ι x =
  (if x = y then (1 : ℂ) else 0) • LinearMap.id := by
  ext ψ; rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, fermionCreate_apply, fermionAnnihilate]
  change ExteriorAlgebra.ι ℂ (single x (1 : ℂ)) * _ + contractLeft (Finsupp.lapply y)
    (CliffordAlgebra.ι (0 : QuadraticForm ℂ (ι →₀ ℂ)) (single x 1) * ψ) = _
  rw [CliffordAlgebra.contractLeft_ι_mul, Finsupp.lapply_apply, Finsupp.single_apply,
    add_sub_cancel]
/-- Action of a single-particle hopping operator `c_x† c_y` on one-fermion states. -/
theorem fermionHop_iota (x y : ι) (v : ι →₀ ℂ) : fermionCreate ι x
  (fermionAnnihilate ι y (ExteriorAlgebra.ι ℂ v)) = ExteriorAlgebra.ι ℂ (single x (v y)) := by
  rw [fermionAnnihilate_iota, fermionCreate_apply, ← Algebra.commutes, ← Algebra.smul_def,
    ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
end FermionCAR
/-! ### Section 2: Peierls Line Integral, Bloch-Fourier Transform, and Real-Space Hamiltonian -/
/-- Straight-line segment integral `∫_{r_i}^{r_f} A(r) · dr` in `ℝ²`. -/
def lineIntegral2D (A_vec : Vec2ℝ → Vec2ℝ) (r_i r_f : Vec2ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, A_vec (r_i + t • (r_f - r_i)) ⬝ᵥ (r_f - r_i)
/-- Gauge transformation of `lineIntegral2D` under adding a segment gradient `∇Λ`. -/
theorem lineIntegral2D_add_grad (A_vec grad_Λ : Vec2ℝ → Vec2ℝ) (Λ : Vec2ℝ → ℝ) (r_i r_f : Vec2ℝ)
  (hA : IntervalIntegrable (fun t : ℝ ↦ A_vec (r_i + t • (r_f - r_i)) ⬝ᵥ (r_f - r_i)) volume 0 1)
  (hgrad : IntervalIntegrable (fun t : ℝ ↦ grad_Λ (r_i + t • (r_f - r_i)) ⬝ᵥ (r_f - r_i)) volume 0
  1) (hΛ_cont : ContinuousOn (fun t : ℝ ↦ Λ (r_i + t • (r_f - r_i))) (Set.Icc 0 1)) (hΛ_deriv : ∀
  t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Λ (r_i + s • (r_f - r_i))) (grad_Λ (r_i + t •
  (r_f - r_i)) ⬝ᵥ (r_f - r_i)) t) :
  lineIntegral2D (A_vec + grad_Λ) r_i r_f = lineIntegral2D A_vec r_i r_f + (Λ r_f - Λ r_i) := by
  rw [lineIntegral2D, lineIntegral2D]; simp_rw [Pi.add_apply, add_dotProduct]
  rw [intervalIntegral.integral_add hA hgrad]; congr 1; simpa [show r_i + (1 : ℝ) • (r_f - r_i) =
    r_f by ext a; simp, show r_i + (0 : ℝ) • (r_f - r_i) = r_i by ext a; simp] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΛ_cont hΛ_deriv hgrad
/-- Exact closed-form evaluation of `lineIntegral2D` for any linear vector field `r ↦ M *ᵥ r`. -/
theorem lineIntegral2D_mulVec (M : Mat2ℝ) (r_i r_f : Vec2ℝ) : lineIntegral2D (fun r ↦ M *ᵥ r) r_i
  r_f = (r_f - r_i) ⬝ᵥ (M *ᵥ r_i) + (1 / 2) * ((r_f - r_i) ⬝ᵥ (M *ᵥ (r_f - r_i))) := by
  rw [lineIntegral2D]; simp_rw [show ∀ t : ℝ, (M *ᵥ (r_i + t • (r_f - r_i))) ⬝ᵥ (r_f - r_i) = (r_f
    - r_i) ⬝ᵥ (M *ᵥ r_i) + ((r_f - r_i) ⬝ᵥ (M *ᵥ (r_f - r_i))) * t from fun t ↦ by
    rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (M
      *ᵥ r_i), dotProduct_comm (M *ᵥ (r_f - r_i)), mul_comm t]]
  rw [intervalIntegral.integral_add intervalIntegrable_const (Continuous.intervalIntegrable
    (by fun_prop) 0 1), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]; simp; ring
section LpEmbedding
variable {C : TBCrystal} {T : Mat2ℤ} {hT : T.det ≠ 0}
/-- Canonical `ℂ`-linear embedding of finitely supported orbital states into `ℓ²`. -/
def toLpState : (OrbIdx C T hT →₀ ℂ) →ₗ[ℂ] lp (fun _ : OrbIdx C T hT ↦ ℂ) 2 := Finsupp.lsum ℂ fun
  x ↦ LinearMap.smulRight LinearMap.id (lp.single 2 x 1)
@[simp] lemma toLpState_single (x : OrbIdx C T hT) (c : ℂ) :
  toLpState (single x c) = lp.single 2 x c := by
  rw [toLpState, lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]
  ext y; simp [lp.single_apply, Pi.single_apply]
@[simp] lemma toLpState_apply (ψ : OrbIdx C T hT →₀ ℂ) (x : OrbIdx C T hT) :
  (toLpState ψ : OrbIdx C T hT → ℂ) x = ψ x :=
  Finsupp.induction_linear ψ (by simp) (fun f g hf hg ↦ by simp [map_add, hf, hg])
    fun y c ↦ by simp [lp.single_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
private lemma inner_single_toLp (x : OrbIdx C T hT) (c : ℂ) (ψ : OrbIdx C T hT →₀ ℂ) :
  inner ℂ (toLpState (single x c)) (toLpState ψ) = star c * ψ x := by
  rw [toLpState_single, lp.inner_single_left, toLpState_apply, RCLike.inner_apply,
    ← RCLike.star_def, mul_comm]
/-- Explicit finite-sum formula for the `ℓ²` inner product on finitely supported orbital states. -/
theorem inner_toLpState (φ ψ : OrbIdx C T hT →₀ ℂ) : inner ℂ (toLpState φ) (toLpState ψ) =
  ∑ x ∈ φ.support, star (φ x) * ψ x := by
  conv_lhs => rw [← Finsupp.sum_single φ, Finsupp.sum, map_sum, sum_inner]
  exact sum_congr rfl fun x _ ↦ inner_single_toLp x (φ x) ψ
end LpEmbedding
private lemma zero_of_notMem_fst {α β : Type*} [DecidableEq α] (ψ : α × β →₀ ℂ) {i : α}
  (hi : i ∉ ψ.support.image Prod.fst) (b : β) : ψ (i, b) = 0 :=
  by_contra fun hne ↦ hi (mem_image.mpr ⟨(i, b), mem_support_iff.mpr hne, rfl⟩)
private abbrev latDot (V : Mat2ℝ) (T : Mat2ℤ) (u : Vec2ℤ) (k : Vec2ℝ) : ℝ :=
  ((V * iMat T) *ᵥ iVec u) ⬝ᵥ k
/-- Normalization factor `√(|det V · det T|) / (2π)` of the Bloch-Fourier transform. -/
def blochNorm (V : Mat2ℝ) (T : Mat2ℤ) : ℝ := Real.sqrt (|V.det * (T.det : ℝ)|) / (2 * pi)
/-- Squared Bloch-Fourier normalization factor `(|V| |T|) / (2π)²` for `0 < |V|` and `0 < |T|`. -/
lemma blochNorm_sq {V : Mat2ℝ} {T : Mat2ℤ} (hV : 0 < V.det) (hT : 0 < T.det) :
  (blochNorm V T) ^ 2 = (V.det * (T.det : ℝ)) / (2 * pi) ^ 2 := by
  have hpos : 0 < V.det * T.det := mul_pos hV (Int.cast_pos.mpr hT)
  rw [blochNorm, div_pow, abs_of_pos hpos, Real.sq_sqrt hpos.le]
/-- Bloch-Fourier transform of a finitely supported real-space state `ψ`. -/
def blochTransform (C : TBCrystal) (T : Mat2ℤ) (hT : T.det ≠ 0) (ψ : OrbIdx C T hT →₀ ℂ)
  (k : Vec2ℝ) (α : MUCOrbital C T hT) : ℂ :=
  (blochNorm C.V T : ℂ) * ∑' i : Vec2ℤ, ψ (i, α) * exp (-I * (latDot C.V T i k : ℝ))
local notation "blochTf" => blochTransform
private lemma integrableOn_bz {V : Mat2ℝ} {T : Mat2ℤ} (hV : V.det ≠ 0) (hT : T.det ≠ 0)
  {g : Vec2ℝ → ℂ} (hg : Continuous g) : IntegrableOn g (brillouinZone V T hV hT) volume := by
  let L := (recipLinearEquiv V T hV hT).toContinuousLinearEquiv
  have hKc : IsCompact (L '' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image L.continuous
  exact (hg.continuousOn.integrableOn_compact hKc).mono_set
    (brillouinZone_eq_image_unitSquare V T hV hT ▸ Set.image_mono fun q hq a ha ↦
      Set.Ico_subset_Icc_self (hq a ha))
@[local fun_prop] private lemma cont_dot (v : Vec2ℝ) : Continuous fun k : Vec2ℝ ↦ v ⬝ᵥ k := by
  simp only [dotProduct, sum_univ_two]; fun_prop
private lemma blochTf_sum (C : TBCrystal) (T : Mat2ℤ) (hT : T.det ≠ 0) (ψ : OrbIdx C T hT →₀ ℂ)
  (α : MUCOrbital C T hT) (S : Finset Vec2ℤ) (hS : ∀ i ∉ S, ψ (i, α) = 0) (k : Vec2ℝ) :
  blochTf C T hT ψ k α = (blochNorm C.V T : ℂ) * ∑ i ∈ S, ψ (i, α) * exp (-I * (latDot C.V T i k
    : ℂ)) := by rw [blochTransform]; congr 1; exact tsum_eq_sum fun i hi ↦ by simp [hS i hi]
@[local fun_prop] private lemma cont_blochTf (C : TBCrystal) (T : Mat2ℤ) (hT : T.det ≠ 0)
  (ψ : OrbIdx C T hT →₀ ℂ) (α : MUCOrbital C T hT) : Continuous fun k ↦ blochTf C T hT ψ k α := by
  rw [funext fun k ↦ blochTf_sum C T hT ψ α (ψ.support.image Prod.fst) (fun _ hi ↦
    zero_of_notMem_fst ψ hi α) k]; fun_prop
/-- Source MUC orbital `(j, src_m)` of hopping bond `m` from unit cell `j`. -/
def mucBondSrc (C : TBCrystal) {T : Mat2ℤ} {hT : T.det ≠ 0} (j : mucFinset T hT)
  (m : Fin C.N_hop) : MUCOrbital C T hT := (j, (C.bonds m).src)
/-- Destination MUC orbital `({j + Δ_m}_T, dst_m)` of hopping bond `m` from unit cell `j`. -/
def mucBondDst (C : TBCrystal) {T : Mat2ℤ} (hT : T.det ≠ 0) (j : mucFinset T hT)
  (m : Fin C.N_hop) : MUCOrbital C T hT :=
  (⟨intLatRem T (j.1 + (C.bonds m).delta), intLatRem_mem_mucFinset T hT _⟩, (C.bonds m).dst)
/-- Copy of `C` replacing hopping amplitudes by `amps` while preserving crystal geometry. -/
def TightBindingCrystal.withAmps (C : TBCrystal) (amps : Fin C.N_hop → ℂ) : TBCrystal :=
  ⟨C.N_atom, C.N_hop, C.V, C.hV, C.atomPos, fun m ↦ { C.bonds m with amp := amps m }⟩
lemma TightBindingCrystal.hopSet_withAmps (C : TBCrystal) (amps : Fin C.N_hop → ℂ) :
  (C.withAmps amps).hopSet = C.hopSet := by
  rw [hopSet_def, hopSet_def]; ext v; simp [TightBindingCrystal.withAmps, hopDisp_def]
private def pWt (C : TBCrystal) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) (i j : Vec2ℤ)
  (m : Fin C.N_hop) : ℂ := -(C.bonds m).amp * exp (I * (θ i j m : ℂ))
private def bondMat {α : Type*} [DecidableEq α] (dst src : α) (w : ℂ) : Matrix α α ℂ :=
  Matrix.of fun r c ↦ (if r = dst ∧ c = src then w else 0) +
    (if c = dst ∧ r = src then star w else 0)
private lemma bondMat_conj {α : Type*} [DecidableEq α] (dst src : α) (w : ℂ) :
  (bondMat dst src w)ᴴ = bondMat dst src w := by
  ext r c; simp only [bondMat, conjTranspose_apply, Matrix.of_apply, star_add, apply_ite star,
    star_star, star_zero]; ac_rfl
private lemma dot_bondMat {α : Type*} [Fintype α] [DecidableEq α] (u v : α → ℂ) (dst src : α)
  (w : ℂ) : star u ⬝ᵥ (bondMat dst src w *ᵥ v) =
  star (u dst) * w * v src + star (u src) * star w * v dst := by
  have h1 (a b : α) (z : ℂ) : (∑ r, star (u r) * ∑ c, (if r = a ∧ c = b then z else 0) * v c) =
    star (u a) * z * v b := (by
    rw [sum_eq_single a (fun r _ hr ↦ by simp [hr]) (fun h ↦ (h (mem_univ _)).elim), sum_eq_single
      b (fun c _ hc ↦ by simp [hc]) (fun h ↦ (h (mem_univ _)).elim)]; simp [mul_assoc])
  simp only [bondMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, add_mul, mul_add,
    sum_add_distrib]
  simpa only [and_comm (a := _ = dst)] using congr_arg₂ (· + ·) (h1 dst src w) (h1 src dst _)
section BlochAndRealSpace
variable (C : TBCrystal) (T : Mat2ℤ)
/-- Magnetic Bloch-Fourier inversion formula on `brillouinZone` (`main.tex:98`). -/
theorem blochTransform_inversion (hTpos : 0 < T.det) (ψ : OrbIdx C T hTpos.ne' →₀ ℂ) (i : Vec2ℤ)
  (α : MUCOrbital C T hTpos.ne') : ψ (i, α) = (blochNorm C.V T : ℂ) * ∫ k in brillouinZone C.V T
  C.hV.ne' hTpos.ne', blochTf C T hTpos.ne' ψ k α * exp (I * (((C.V * iMat T) *ᵥ iVec i) ⬝ᵥ k :
  ℝ)) := by
  let S : Finset Vec2ℤ := insert i (ψ.support.image Prod.fst)
  have hS (i') (hi' : i' ∉ S) : ψ (i', α) = 0 :=
    zero_of_notMem_fst ψ (fun hm ↦ hi' (mem_insert_of_mem hm)) α
  have hfun (k : Vec2ℝ) : blochTf C T hTpos.ne' ψ k α * exp (I * (latDot C.V T i k : ℂ)) =
    (blochNorm C.V T : ℂ) * ∑ i' ∈ S, ψ (i', α) * exp (I * (latDot C.V T (i - i') k : ℂ)) := by
    rw [blochTf_sum C T hTpos.ne' ψ α S hS k, mul_assoc, sum_mul]; congr 1
    refine sum_congr rfl fun i' _ ↦ ?_; rw [mul_assoc, ← exp_add]; congr 2; dsimp [latDot]
    rw [intVecToReal_sub, mulVec_sub, sub_dotProduct]; push_cast; ring
  change ψ (i, α) = (blochNorm C.V T : ℂ) * ∫ k in brillouinZone C.V T C.hV.ne' hTpos.ne',
    blochTf C T hTpos.ne' ψ k α * exp (I * (latDot C.V T i k : ℂ)); simp_rw [hfun]
  rw [integral_const_mul, ← mul_assoc, integral_finsetSum S fun _ _ ↦ integrableOn_bz C.hV.ne'
    hTpos.ne' (by fun_prop), mul_sum]
  have hsq : (blochNorm C.V T : ℂ) * (blochNorm C.V T : ℂ) =
    ((C.V.det * (T.det : ℝ)) / (2 * pi) ^ 2 : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, blochNorm_sq C.hV hTpos]; push_cast; rfl
  refine Eq.symm ((sum_congr (g := fun i' ↦ ψ (i', α) * if i - i' = 0 then 1 else 0) rfl
    fun i' _ ↦ ?_).trans ?_)
  · rw [integral_const_mul, hsq, ← brillouinZone_planeWave_orthogonality C.V T C.hV hTpos
      (i - i')]; ring
  · rw [sum_eq_single i (fun i' _ hi' ↦ by simp [sub_ne_zero.mpr hi'.symm]) (fun hi ↦ (hi
      (mem_insert_self i _)).elim)]; simp
private lemma shifted_parseval (hTpos : 0 < T.det) (φ ψ : OrbIdx C T hTpos.ne' →₀ ℂ) (d : Vec2ℤ)
  (α β : MUCOrbital C T hTpos.ne') (S : Finset Vec2ℤ) (hSψ : ∀ i ∉ S, ψ (i, β) = 0) : (∑ i ∈ S,
  star (φ (i + d, α)) * ψ (i, β)) = ∫ k in brillouinZone C.V T C.hV.ne' hTpos.ne', star (blochTf C
  T hTpos.ne' φ k α) * exp (-I * (latDot C.V T d k : ℂ)) * blochTf C T hTpos.ne' ψ k β := by
  let f (i : Vec2ℤ) (k : Vec2ℝ) : ℂ := star (blochTf C T hTpos.ne' φ k α) * exp (-I * (latDot
    C.V T d k : ℂ)) * ((blochNorm C.V T : ℂ) * (ψ (i, β) * exp (-I * (latDot C.V T i k : ℂ))))
  refine (sum_congr (g := fun i ↦ ∫ k in brillouinZone C.V T C.hV.ne' hTpos.ne', f i k) rfl
    fun i _ ↦ ?_).trans ?_
  · conv_lhs => rw [blochTransform_inversion C T hTpos φ (i + d) α]
    rw [star_mul', RCLike.star_def, Complex.conj_ofReal, ← integral_conj]; simp_rw [←
      RCLike.star_def, star_mul', show ∀ k : Vec2ℝ, star (exp (I * (latDot C.V T (i + d) k : ℂ)))
      = exp (-I * (latDot C.V T d k : ℂ)) * exp (-I * (latDot C.V T i k : ℂ)) from fun k ↦ by
      rw [RCLike.star_def, ← exp_conj, ← exp_add]; congr 1; dsimp [latDot]; rw [intVecToReal_add,
        mulVec_add, add_dotProduct]; simp; ring]
    rw [← integral_const_mul, ← integral_mul_const]; congr 1; ext k; dsimp [f]; ring
  · rw [← integral_finsetSum S fun _ _ ↦ integrableOn_bz C.hV.ne' hTpos.ne' (by fun_prop)]
    congr 1; ext k; dsimp [f]; rw [← mul_sum, ← mul_sum, ← blochTf_sum C T hTpos.ne' ψ β S hSψ k]
/-- Orbital-wise Parseval identity for the Bloch-Fourier transform over `brillouinZone`. -/
theorem blochTransform_parseval_orbital (hTpos : 0 < T.det) (φ ψ : OrbIdx C T hTpos.ne' →₀ ℂ) (α :
  MUCOrbital C T hTpos.ne') : (∑' i : Vec2ℤ, star (φ (i, α)) * ψ (i, α)) = ∫ k in brillouinZone
  C.V T C.hV.ne' hTpos.ne', star (blochTf C T hTpos.ne' φ k α) * blochTf C T hTpos.ne' ψ k α := by
  rw [tsum_eq_sum (s := ψ.support.image Prod.fst) fun i hi ↦ by simp [zero_of_notMem_fst ψ hi α]]
  simpa [latDot] using shifted_parseval C T hTpos φ ψ 0 α α _ fun i hi ↦ zero_of_notMem_fst ψ hi α
/-- Full `ℓ²`-to-`BZ` Parseval identity `⟪φ, ψ⟫ = ∫_{BZ} φ_k† · ψ_k d²k`. -/
theorem blochTransform_parseval (hTpos : 0 < T.det) (φ ψ : OrbIdx C T hTpos.ne' →₀ ℂ) :
  inner ℂ (toLpState φ) (toLpState ψ) = ∫ k in brillouinZone C.V T C.hV.ne' hTpos.ne',
  star (blochTf C T hTpos.ne' φ k) ⬝ᵥ blochTf C T hTpos.ne' ψ k := by
  simp_rw [dotProduct, Pi.star_apply]; rw [integral_finsetSum univ fun _ _ ↦ integrableOn_bz
    C.hV.ne' hTpos.ne' (by fun_prop), ← sum_congr rfl fun α _ ↦
    blochTransform_parseval_orbital C T hTpos φ ψ α]; let S := φ.support.image Prod.fst
  rw [show (∑ α : MUCOrbital C T hTpos.ne', ∑' i : Vec2ℤ, star (φ (i, α)) * ψ (i, α)) =
    ∑ x ∈ S ×ˢ (univ : Finset (MUCOrbital C T hTpos.ne')), star (φ x) * ψ x by
    rw [Finset.sum_product_right]; exact sum_congr rfl fun α _ ↦ tsum_eq_sum fun i hi ↦ by
      simp [zero_of_notMem_fst φ hi α], inner_toLpState]
  exact Finset.sum_subset (fun x hx ↦ Finset.mem_product.mpr ⟨mem_image.mpr ⟨x, hx, rfl⟩,
    mem_univ _⟩) fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]
/-- Inter-MUC integer lattice displacement `⌊j + Δ_m⌋_T` of hopping bond `m`. -/
def mucBondShift (j : Vec2ℤ) (m : Fin C.N_hop) : Vec2ℤ := intLatFloor T (j + (C.bonds m).delta)
/-- Second-quantized Hermitian bond hopping operator on `FermionFock (OrbitalIndex C T hT)`. -/
def fockBondOp (hT : T.det ≠ 0) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) (i : Vec2ℤ) (j : mucFinset T
  hT) (m : Fin C.N_hop) : FermionFock (OrbIdx C T hT) →ₗ[ℂ] FermionFock (OrbIdx C T hT) :=
  let xSrc : OrbIdx C T hT := (i, mucBondSrc C j m); let w := pWt C θ i j.1 m
  let xDst : OrbIdx C T hT := (i + mucBondShift C T j.1 m, mucBondDst C hT j m)
  w • (fermionCreate _ xDst ∘ₗ fermionAnnihilate _ xSrc) + star w • (fermionCreate _ xSrc ∘ₗ
    fermionAnnihilate _ xDst)
/-- Second-quantized real-space Peierls Hamiltonian summed over a finite MUC window `W`. -/
def realSpaceFockHamOn (hT : T.det ≠ 0) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) (W : Finset Vec2ℤ) :
  FermionFock (OrbIdx C T hT) →ₗ[ℂ] FermionFock (OrbIdx C T hT) := ∑ i ∈ W, ∑ j : mucFinset T hT,
  ∑ m : Fin C.N_hop, fockBondOp C T hT θ i j m
private def bondOut (hT : T.det ≠ 0) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) (x : OrbIdx C T hT) (j
  : mucFinset T hT) (m : Fin C.N_hop) : OrbIdx C T hT →₀ ℂ :=
  let Δi := mucBondShift C T j.1 m
  (if x.2 = mucBondSrc C j m then single (x.1 + Δi, mucBondDst C hT j m) (pWt C θ x.1 j.1 m)
    else 0) + if x.2 = mucBondDst C hT j m then
    single (x.1 - Δi, mucBondSrc C j m) (star (pWt C θ (x.1 - Δi) j.1 m)) else 0
/-- Exact untruncated single-particle real-space Peierls tight-binding Hamiltonian. -/
def realSpaceSingleHam (hT : T.det ≠ 0) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) : (OrbIdx C T hT →₀
  ℂ) →ₗ[ℂ] (OrbIdx C T hT →₀ ℂ) := Finsupp.lsum ℂ fun x : OrbIdx C T hT ↦ LinearMap.smulRight
  LinearMap.id (∑ j : mucFinset T hT, ∑ m : Fin C.N_hop, bondOut C T hT θ x j m)
/-- Equivalence between the windowed Fock Hamiltonian on one-particle states and
`realSpaceSingleHam`. -/
theorem realSpaceFockHamOn_iota (hT : T.det ≠ 0) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) (ψ : OrbIdx
  C T hT →₀ ℂ) (W : Finset Vec2ℤ) (hW_fwd : ∀ x ∈ ψ.support, x.1 ∈ W) (hW_bwd : ∀ x ∈ ψ.support, ∀
  (j : mucFinset T hT) (m : Fin C.N_hop), x.1 - mucBondShift C T j.1 m ∈ W) : realSpaceFockHamOn C
  T hT θ W (ExteriorAlgebra.ι ℂ ψ) = ExteriorAlgebra.ι ℂ (realSpaceSingleHam C T hT θ ψ) := by
  conv_lhs => rw [← Finsupp.sum_single ψ, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single ψ, Finsupp.sum, map_sum, map_sum]
  refine sum_congr rfl fun x hx ↦ ?_; rw [realSpaceFockHamOn, realSpaceSingleHam, lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply, map_smul]; simp only [LinearMap.sum_apply,
    map_sum, smul_sum]; rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_; rw [sum_comm]; refine
    sum_congr rfl fun m _ ↦ ?_; simp only [fockBondOp, bondOut, LinearMap.add_apply]
  have hhit (d : Vec2ℤ) (hd : x.1 - d ∈ W) (orb : MUCOrbital C T hT) (f : Vec2ℤ → OrbIdx C T hT)
    (c : Vec2ℤ → ℂ) : (∑ i ∈ W, (c i •
      (fermionCreate _ (f i) ∘ₗ fermionAnnihilate _ (i + d, orb)))
      (ExteriorAlgebra.ι ℂ (single x (ψ x)))) =
    ψ x • ExteriorAlgebra.ι ℂ (if x.2 = orb then single (f (x.1 - d)) (c (x.1 - d)) else 0) := by
    rw [sum_eq_single (x.1 - d) (fun i _ hi ↦ by simp [LinearMap.smul_apply, LinearMap.comp_apply,
      show x ≠ (i + d, orb) from fun h ↦ hi (eq_sub_of_add_eq (congr_arg Prod.fst h).symm)])
      (fun h ↦ (h hd).elim)]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, fermionHop_iota, sub_add_cancel, ←
      map_smul, Finsupp.smul_single, smul_eq_mul]; by_cases ho : x.2 = orb
    · simp [ho, show (x.1, orb) = x from Prod.ext rfl ho.symm, mul_comm (ψ x)]
    · simp [ho, show x ≠ (x.1, orb) from fun h ↦ ho (congr_arg Prod.snd h)]
  rw [sum_add_distrib, map_add, smul_add]; congr 1
  · simpa only [add_zero, sub_zero] using hhit 0 (by simpa using hW_fwd x hx) (mucBondSrc C j m)
      (fun i ↦ (i + mucBondShift C T j.1 m, mucBondDst C hT j m)) fun i ↦ pWt C θ i j.1 m
  · exact hhit (mucBondShift C T j.1 m) (hW_bwd x hx j m) (mucBondDst C hT j m)
      (fun i ↦ (i, mucBondSrc C j m)) fun i ↦ star (pWt C θ i j.1 m)
/-- Single-particle `ℓ²` matrix element expansion of `realSpaceSingleHam` (`main.tex:92`). -/
theorem inner_realSpaceSingleHam (hT : T.det ≠ 0) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) (φ ψ :
  OrbIdx C T hT →₀ ℂ) : inner ℂ (toLpState φ) (toLpState (realSpaceSingleHam C T hT θ ψ)) = ∑' i :
  Vec2ℤ, ∑ j : mucFinset T hT, ∑ m : Fin C.N_hop, (star (φ (i + mucBondShift C T j.1 m, mucBondDst
  C hT j m)) * (-(C.bonds m).amp * exp (I * (θ i j.1 m : ℂ))) * ψ (i, mucBondSrc C j m) + star (φ
  (i, mucBondSrc C j m)) * star (-(C.bonds m).amp * exp (I * (θ i j.1 m : ℂ))) * ψ (i +
  mucBondShift C T j.1 m, mucBondDst C hT j m)) := by
  let W : Finset Vec2ℤ := ψ.support.image Prod.fst ∪ univ.biUnion fun jm : mucFinset T hT ×
    Fin C.N_hop ↦ (ψ.support.image Prod.fst).image (· - mucBondShift C T jm.1.1 jm.2)
  have hW_fwd (x) (hx : x ∈ ψ.support) : x.1 ∈ W :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hW_bwd (x) (hx : x ∈ ψ.support) (j : mucFinset T hT) (m : Fin C.N_hop) :
    x.1 - mucBondShift C T j.1 m ∈ W := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨(j, m), mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)⟩)
  rw [tsum_eq_sum (s := W) fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ by
    simp [Finsupp.notMem_support_iff.mp (mt (hW_fwd (i, mucBondSrc C j m)) hi),
      Finsupp.notMem_support_iff.mp fun hm ↦ hi (by
        simpa using hW_bwd (i + mucBondShift C T j.1 m, mucBondDst C hT j m) hm j m)]]
  let bf (i : Vec2ℤ) (j : mucFinset T hT) (m : Fin C.N_hop) :=
    Finsupp.single (i + mucBondShift C T j.1 m, mucBondDst C hT j m)
      (pWt C θ i j.1 m * ψ (i, mucBondSrc C j m)) + Finsupp.single (i, mucBondSrc C j m)
      (star (pWt C θ i j.1 m) * ψ (i + mucBondShift C T j.1 m, mucBondDst C hT j m))
  have hfock : realSpaceSingleHam C T hT θ ψ = ∑ i ∈ W, ∑ j, ∑ m, bf i j m := by
    apply (ExteriorAlgebra.ι_inj ℂ _ _).mp
    rw [← realSpaceFockHamOn_iota C T hT θ ψ W hW_fwd hW_bwd, realSpaceFockHamOn]
    simp only [bf, LinearMap.sum_apply, map_sum, fockBondOp, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, fermionHop_iota, map_add, ← map_smul,
      Finsupp.smul_single, smul_eq_mul]
  rw [hfock, map_sum, inner_sum]; refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, inner_sum]; refine sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, inner_sum]; refine sum_congr rfl fun m _ ↦ ?_
  have hs (y : OrbIdx C T hT) (c : ℂ) : inner ℂ (toLpState φ) (toLpState (single y c)) =
    star (φ y) * c := by rw [toLpState_single, lp.inner_single_right, toLpState_apply,
      RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  rw [map_add, inner_add_right, hs, hs, pWt]; ring
/-- Generic Hermitian Bloch Hamiltonian matrix built from base Peierls bond phases `θ₀ j m`. -/
def blochHamFromBasePhase (hT : T.det ≠ 0) (θ₀ : Vec2ℤ → Fin C.N_hop → ℝ) (k : Vec2ℝ) :
  Matrix (MUCOrbital C T hT) (MUCOrbital C T hT) ℂ := ∑ j : mucFinset T hT, ∑ m : Fin C.N_hop,
  bondMat (mucBondDst C hT j m) (mucBondSrc C j m) (-(C.bonds m).amp *
    exp (-I * (((C.V * iMat T) *ᵥ iVec (mucBondShift C T j.1 m)) ⬝ᵥ k : ℝ) + I * (θ₀ j.1 m : ℂ)))
lemma blochHamFromBasePhase_conjTranspose (hT : T.det ≠ 0) (θ₀ : Vec2ℤ → Fin C.N_hop → ℝ)
  (k : Vec2ℝ) : (blochHamFromBasePhase C T hT θ₀ k)ᴴ = blochHamFromBasePhase C T hT θ₀ k := by
  simp [blochHamFromBasePhase, conjTranspose_sum, bondMat_conj]
/-- Single-particle `ℓ²` real-space matrix element `⟪φ, H ψ⟫_ℂ`. -/
abbrev realExpectation (hT : T.det ≠ 0) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) (φ ψ : OrbIdx C T hT
  →₀ ℂ) : ℂ := inner ℂ (toLpState φ) (toLpState (realSpaceSingleHam C T hT θ ψ))
/-- Brillouin-zone expectation integral `∫ k in BZ, φ_k† (H_k ψ_k)` of a Bloch Hamiltonian. -/
abbrev blochExpectation (hT : T.det ≠ 0)
  (H_k : Vec2ℝ → Matrix (MUCOrbital C T hT) (MUCOrbital C T hT) ℂ) (φ ψ : OrbIdx C T hT →₀ ℂ) :
  ℂ := ∫ k in brillouinZone C.V T C.hV.ne' hT, star (blochTf C T hT φ k) ⬝ᵥ
  (H_k k *ᵥ blochTf C T hT ψ k)
private lemma expect_eq_of_phase (hTpos : 0 < T.det) (θ : Vec2ℤ → Vec2ℤ → Fin C.N_hop → ℝ) (θ₀ :
  Vec2ℤ → Fin C.N_hop → ℝ) (hphase : ∀ (i : Vec2ℤ) (j : mucFinset T hTpos.ne') (m : Fin C.N_hop),
  exp (I * (θ i j.1 m : ℂ)) = exp (I * (θ₀ j.1 m : ℂ))) (φ ψ : OrbIdx C T hTpos.ne' →₀ ℂ) :
  realExpectation C T hTpos.ne' θ φ ψ = blochExpectation C T hTpos.ne' (blochHamFromBasePhase C T
  hTpos.ne' θ₀) φ ψ := by
  have hint : ∀ {g : Vec2ℝ → ℂ}, Continuous g → IntegrableOn g (brillouinZone C.V T C.hV.ne'
    hTpos.ne') volume := integrableOn_bz C.hV.ne' hTpos.ne'
  let blochTerm (j : mucFinset T hTpos.ne') (m : Fin C.N_hop) (k : Vec2ℝ) : ℂ :=
    let w : ℂ := -(C.bonds m).amp *
      exp (-I * (latDot C.V T (mucBondShift C T j.1 m) k : ℂ) + I * (θ₀ j.1 m : ℂ))
    star (blochTf C T hTpos.ne' φ k (mucBondDst C hTpos.ne' j m)) * w *
      blochTf C T hTpos.ne' ψ k (mucBondSrc C j m) +
    star (blochTf C T hTpos.ne' φ k (mucBondSrc C j m)) * star w *
      blochTf C T hTpos.ne' ψ k (mucBondDst C hTpos.ne' j m)
  rw [blochExpectation]; simp_rw [show ∀ k : Vec2ℝ, star (blochTf C T hTpos.ne' φ k) ⬝ᵥ
    (blochHamFromBasePhase C T hTpos.ne' θ₀ k *ᵥ blochTf C T hTpos.ne' ψ k) =
    ∑ j : mucFinset T hTpos.ne', ∑ m : Fin C.N_hop, blochTerm j m k from fun k ↦ by
    rw [blochHamFromBasePhase, sum_mulVec, dotProduct_sum]; refine sum_congr rfl fun j _ ↦ ?_; rw
      [sum_mulVec, dotProduct_sum]; exact sum_congr rfl fun m _ ↦ dot_bondMat _ _ _ _ _]
  rw [integral_finsetSum univ (f := fun j k ↦ ∑ m, blochTerm j m k) fun _ _ ↦ hint (by fun_prop)]
  let S : Finset Vec2ℤ := (φ.support ∪ ψ.support).image Prod.fst
  have hS (i) (hi : i ∉ S) (α) : φ (i, α) = 0 ∧ ψ (i, α) = 0 :=
    ⟨zero_of_notMem_fst φ (fun hm ↦ hi (Finset.image_subset_image Finset.subset_union_left hm)) α,
     zero_of_notMem_fst ψ (fun hm ↦ hi
       (Finset.image_subset_image Finset.subset_union_right hm)) α⟩
  rw [realExpectation, inner_realSpaceSingleHam, tsum_eq_sum (s := S) (fun i hi ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [(hS i hi _).1, (hS i hi _).2]), sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_; rw [sum_comm, integral_finsetSum univ fun _ _ ↦
    hint (by fun_prop)]; refine sum_congr rfl fun m _ ↦ ?_
  let dst := mucBondDst C hTpos.ne' j m; let src := mucBondSrc C j m
  let Δi := mucBondShift C T j.1 m; let w₀ : ℂ := -(C.bonds m).amp * exp (I * (θ₀ j.1 m : ℂ))
  trans w₀ * (∑ i ∈ S, star (φ (i + Δi, dst)) * ψ (i, src)) +
    star (w₀ * ∑ i ∈ S, star (ψ (i + Δi, dst)) * φ (i, src))
  · rw [mul_sum, mul_sum, star_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hphase i j m]; dsimp only [w₀]; simp; ring
  · rw [shifted_parseval C T hTpos φ ψ Δi dst src S (fun i hi ↦ (hS i hi src).2), shifted_parseval
      C T hTpos ψ φ Δi dst src S (fun i hi ↦ (hS i hi src).1), ← integral_const_mul, star_mul',
      RCLike.star_def, ← integral_conj, ← RCLike.star_def, ← integral_const_mul, ← integral_add
      (hint (by fun_prop)) (hint (by fun_prop))]; congr 1; ext k
    dsimp only [blochTerm, dst, src, Δi, w₀]; rw [exp_add]; simp only [star_mul', star_star]; ring
end BlochAndRealSpace
private def orbLatPos (T : Mat2ℤ) {C : TBCrystal} {hT : T.det ≠ 0} (x : OrbIdx C T hT) : Vec2ℤ :=
  T *ᵥ x.1 + x.2.1.1
private lemma orbLatPos_dst {C : TBCrystal} {T : Mat2ℤ} (hT : T.det ≠ 0) (i : Vec2ℤ)
  (j : mucFinset T hT) (m : Fin C.N_hop) : orbLatPos T (i + mucBondShift C T j.1 m,
  mucBondDst C hT j m) = orbLatPos T (i, mucBondSrc C j m) + (C.bonds m).delta := by
  simp only [orbLatPos, mucBondShift, mucBondDst, mucBondSrc, mulVec_add]
  have h := intLatFloor_mul_add_intLatRem T (j.1 + (C.bonds m).delta); ext b
  have hb := congr_fun h b; simp only [Pi.add_apply] at hb ⊢; omega
private lemma shift_int_of_expect (C : TBCrystal) (T : Mat2ℤ) (hTpos : 0 < T.det) (θ₀ : Vec2ℤ →
  Fin C.N_hop → ℝ) (shift : Vec2ℤ → Fin C.N_hop → Vec2ℝ) (j₀ : mucFinset T hTpos.ne') (m₀ : Fin
  C.N_hop) (hamp₀ : (C.bonds m₀).amp = 1) (hamp_ne : ∀ m ≠ m₀, (C.bonds m).amp = 0) (hnonloop :
  (C.bonds m₀).src ≠ (C.bonds m₀).dst ∨ (C.bonds m₀).delta ≠ 0) (hexp : ∀ φ ψ : OrbIdx C T
  hTpos.ne' →₀ ℂ, realExpectation C T hTpos.ne' (fun i j m ↦ θ₀ j m + (2 * pi) * (iVec i ⬝ᵥ shift
  j m)) φ ψ = blochExpectation C T hTpos.ne' (blochHamFromBasePhase C T hTpos.ne' θ₀) φ ψ) (a :
  Fin 2) : ∃ z : ℤ, shift j₀.1 m₀ a = z := by
  let i₀ := stdIntVec a; let x₀ : OrbIdx C T hTpos.ne' := (i₀, mucBondSrc C j₀ m₀)
  let y₀ : OrbIdx C T hTpos.ne' := (i₀ + mucBondShift C T j₀.1 m₀, mucBondDst C hTpos.ne' j₀ m₀)
  have heval (θ') : realExpectation C T hTpos.ne' θ' (single y₀ 1) (single x₀ 1) =
    -exp (I * (θ' i₀ j₀.1 m₀ : ℂ)) := by
    rw [realExpectation, inner_single_toLp, star_one, one_mul, realSpaceSingleHam, lsum_single,
      LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    change Finsupp.lapply (R := ℂ) y₀
      (∑ j : mucFinset T hTpos.ne', ∑ m : Fin C.N_hop, bondOut C T hTpos.ne' θ' x₀ j m) = _
    simp only [map_sum, Finsupp.lapply_apply]
    have hj_term (j : mucFinset T hTpos.ne') : (∑ m : Fin C.N_hop,
      bondOut C T hTpos.ne' θ' x₀ j m y₀) = if j = j₀ then -exp (I * (θ' i₀ j₀.1 m₀ : ℂ)) else 0
      := by
      rw [sum_eq_single m₀ (fun m _ hm ↦ by simp [bondOut, pWt, hamp_ne m hm]) (fun h ↦ (h
        (mem_univ _)).elim), bondOut, Finsupp.add_apply, apply_ite (fun f : OrbIdx C T hTpos.ne'
        →₀ ℂ ↦ f y₀), apply_ite (fun f : OrbIdx C T hTpos.ne' →₀ ℂ ↦ f y₀), Finsupp.zero_apply]
      refine (add_eq_left.mpr ?_).trans ?_
      · split_ifs with hx; swap; · rfl
        refine Finsupp.single_eq_of_ne fun hy ↦ hnonloop.elim (fun hne ↦ hne (congr_arg Prod.snd
          hx)) fun hdel ↦ hdel ?_; have h1 : orbLatPos T y₀ = orbLatPos T x₀ + (C.bonds m₀).delta
          := orbLatPos_dst hTpos.ne' i₀ j₀ m₀; have h2 : orbLatPos T x₀ = orbLatPos T y₀ +
          (C.bonds m₀).delta := by
          rw [hy, ← orbLatPos_dst hTpos.ne' (i₀ - mucBondShift C T j.1 m₀) j m₀]; congr 1; exact
            Prod.ext (sub_add_cancel _ _).symm hx
        ext b; have hb1 := congr_fun h1 b; have hb2 := congr_fun h2 b; simp only [Pi.add_apply,
          Pi.zero_apply] at hb1 hb2 ⊢; omega
      · by_cases hj : j = j₀; · subst hj; simp [x₀, y₀, pWt, hamp₀]
        · simp [hj, show x₀.2 ≠ mucBondSrc C j m₀ from fun h ↦ hj (congr_arg Prod.fst h).symm]
    simp_rw [hj_term]; simp
  have hrhs := expect_eq_of_phase C T hTpos (fun _ j m ↦ θ₀ j m) θ₀ (fun _ _ _ ↦ rfl)
    (single y₀ 1) (single x₀ 1); obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (neg_inj.mp ((heval _).symm.trans ((hexp _ _).trans (hrhs.symm.trans (heval _)))))
  rw [show iVec i₀ ⬝ᵥ shift j₀.1 m₀ = shift j₀.1 m₀ a by
    dsimp only [i₀]; fin_cases a <;> simp [dotProduct]] at hz
  exact ⟨z, Complex.ofReal_injective ((mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_left_cancel
    (by convert hz using 1; push_cast; ring))).trans (Complex.ofReal_intCast z).symm)⟩
private lemma shift_int_withAmps (C : TBCrystal) (T : Mat2ℤ) (hTpos : 0 < T.det) (j₀ : mucFinset T
  hTpos.ne') (m₀ : Fin C.N_hop) (θ₀ : Vec2ℤ → Fin (C.withAmps (Pi.single m₀ 1)).N_hop → ℝ) (shift
  : Vec2ℤ → Fin (C.withAmps (Pi.single m₀ 1)).N_hop → Vec2ℝ) (hnonloop : (C.bonds m₀).src ≠
  (C.bonds m₀).dst ∨ (C.bonds m₀).delta ≠ 0) (hexp : ∀ φ ψ, realExpectation (C.withAmps (Pi.single
  m₀ 1)) T hTpos.ne' (fun i j m ↦ θ₀ j m + (2 * pi) * (iVec i ⬝ᵥ shift j m)) φ ψ =
  blochExpectation (C.withAmps (Pi.single m₀ 1)) T hTpos.ne' (blochHamFromBasePhase (C.withAmps
  (Pi.single m₀ 1)) T hTpos.ne' θ₀) φ ψ) (a : Fin 2) : ∃ z : ℤ, shift j₀.1 m₀ a = z :=
  shift_int_of_expect (C.withAmps (Pi.single m₀ 1)) T hTpos θ₀ shift j₀ m₀ (by simp
  [TightBindingCrystal.withAmps]) (fun m hm ↦ by dsimp [TightBindingCrystal.withAmps] at hm ⊢; rw
  [Pi.single_eq_of_ne hm]) hnonloop hexp a
/-- Magnetic reciprocal lattice `span_ℤ (range (recipBasis V T hV hT))` in `ℝ²`. -/
abbrev recipLattice (V : Mat2ℝ) (T : Mat2ℤ) (hV : V.det ≠ 0) (hT : T.det ≠ 0) :
  Submodule ℤ Vec2ℝ := Submodule.span ℤ (Set.range (recipBasis V T hV hT))
/-- Membership `recipMatrix V T *ᵥ v ∈ recipLattice V T hV hT` iff `v ∈ ℤ²`. -/
theorem recipMatrix_mulVec_mem_recipLattice_iff (V : Mat2ℝ) (T : Mat2ℤ) (hV : V.det ≠ 0)
  (hT : T.det ≠ 0) (v : Vec2ℝ) : recipMatrix V T *ᵥ v ∈ recipLattice V T hV hT ↔
  ∀ a : Fin 2, ∃ z : ℤ, v a = z := by
  let e : Vec2ℝ ≃ₗ[ℤ] Vec2ℝ := (recipLinearEquiv V T hV hT).toIntLinearEquiv
  have hspan : Submodule.map (e : Vec2ℝ →ₗ[ℤ] Vec2ℝ) (Submodule.span ℤ (Set.range (Pi.basisFun ℝ
      (Fin 2)))) = recipLattice V T hV hT := by
    rw [Submodule.map_span, ← Set.range_comp, recipLattice, recipBasis_def]; rfl
  rw [← recipLinearEquiv_apply V T hV hT v, ← hspan, show ((recipLinearEquiv V T hV hT) v ∈
    Submodule.map (e : Vec2ℝ →ₗ[ℤ] Vec2ℝ) (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))))
    ↔ v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) from ⟨fun ⟨w, hw, hew⟩ ↦
    e.injective hew ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩, ← Fintype.range_linearCombination ℤ (Pi.basisFun
    ℝ (Fin 2)), LinearMap.mem_range]; refine ⟨fun ⟨z, hz⟩ a ↦ ⟨z a, ?_⟩, fun hv ↦ ?_⟩
  · rw [← hz, Fintype.linearCombination_apply]; fin_cases a <;> simp [sum_univ_two,
      Pi.basisFun_apply]
  · choose z hz using hv; refine ⟨z, funext fun a ↦ ?_⟩; rw [Fintype.linearCombination_apply,
      hz a]; fin_cases a <;> simp [sum_univ_two, Pi.basisFun_apply]
private lemma dot_mulVec_eq (M : Mat2ℝ) (u v : Vec2ℝ) :
  (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by simp [dotProduct, Matrix.mulVec, sum_univ_two]; ring
private lemma iVec_dot_int (i : Vec2ℤ) (v : Vec2ℝ) (hv : ∀ a : Fin 2, ∃ z : ℤ, v a = z) :
  ∃ z : ℤ, iVec i ⬝ᵥ v = z := by
  obtain ⟨z₀, hz₀⟩ := hv 0; obtain ⟨z₁, hz₁⟩ := hv 1; exact ⟨i 0 * z₀ + i 1 * z₁, by
    rw [dotProduct, sum_univ_two, intVecToReal_apply, intVecToReal_apply, hz₀, hz₁]; simp⟩
private lemma exp_add_two_pi_int (x : ℝ) (z : ℤ) :
  exp (I * ((x + (2 * pi) * (z : ℝ) : ℝ) : ℂ)) = exp (I * (x : ℂ)) := by
  rw [show I * ((x + (2 * pi) * z : ℝ) : ℂ) = I * x + z * (2 * pi * I) by push_cast; ring,
    exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-! ### Section 3: Linear Vector Potential and Momentum-Space Reduction -/
/-- Symmetric part `(1 / 2) • (A + Aᵀ)` of a `2 × 2` real matrix `A`. -/
def matSym (A : Mat2ℝ) : Mat2ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
/-- Antisymmetric part `(1 / 2) • (A - Aᵀ)` of a `2 × 2` real matrix `A`. -/
def matAsym (A : Mat2ℝ) : Mat2ℝ := (1 / 2 : ℝ) • (A - Aᵀ)
lemma matSym_add_matAsym (A : Mat2ℝ) : matSym A + matAsym A = A :=
  by ext i j; simp [matSym, matAsym]; ring
/-- Identification `matAsym A = (Φ / 2) • stdSkewTwo ℝ` when `A 1 0 - A 0 1 = Φ`. -/
theorem matAsym_eq_stdSkewTwo {A : Mat2ℝ} {Φ : ℝ} (hΦ : A 1 0 - A 0 1 = Φ) :
  matAsym A = (Φ / 2) • stdSkewTwo ℝ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matAsym, stdSkewTwo_apply, ← hΦ] <;> ring
/-- Linear vector potential `A_vec(r) = (h / q) • ((Vᵀ)⁻¹ *ᵥ (A *ᵥ (V⁻¹ *ᵥ r)))`. -/
def linearVecPot (h q : ℝ) (V A : Mat2ℝ) (r : Vec2ℝ) : Vec2ℝ :=
  (h / q) • ((Vᵀ)⁻¹ *ᵥ (A *ᵥ (V⁻¹ *ᵥ r)))
/-- Planar scalar curl `∂_x F_y - ∂_y F_x` via coordinate partial derivatives. -/
def partialCurl2D (F : Vec2ℝ → Vec2ℝ) (r : Vec2ℝ) : ℝ := deriv (fun x : ℝ ↦
  F (Function.update r 0 x) 1) (r 0) - deriv (fun y : ℝ ↦ F (Function.update r 1 y) 0) (r 1)
/-- Constant magnetic curl `h (A 1 0 - A 0 1) / (q det V)` of `linearVecPot`. -/
theorem partialCurl2D_linearVecPot (h q : ℝ) (V A : Mat2ℝ) (hV : V.det ≠ 0) (r : Vec2ℝ) :
  partialCurl2D (linearVecPot h q V A) r = (h / (q * V.det)) * (A 1 0 - A 0 1) := by
  let N : Mat2ℝ := (Vᵀ)⁻¹ * A * V⁻¹; let M := (h / q) • N
  have hF : linearVecPot h q V A = fun v ↦ M *ᵥ v := funext fun v ↦ by
    ext a; rw [linearVecPot, smul_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hN : N - Nᵀ = ((A 1 0 - A 0 1) * ((Vᵀ)⁻¹).det) • stdSkewTwo ℝ := by
    rw [show N - Nᵀ = (Vᵀ)⁻¹ * (A - Aᵀ) * ((Vᵀ)⁻¹)ᵀ by
        dsimp [N]; rw [show V⁻¹ = ((Vᵀ)⁻¹)ᵀ by rw [transpose_nonsing_inv, transpose_transpose],
          transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.sub_mul,
          ← Matrix.mul_sub], show A - Aᵀ = (A 1 0 - A 0 1) • stdSkewTwo ℝ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [stdSkewTwo_apply],
      Matrix.mul_smul, Matrix.smul_mul, mul_stdSkewTwo_mul_transpose, smul_smul]
  have hN10 := congr_fun (congr_fun hN 1) 0; simp only [Matrix.sub_apply, transpose_apply,
    Matrix.smul_apply, stdSkewTwo_apply, det_nonsing_inv, det_transpose, Ring.inverse_eq_inv',
    smul_eq_mul] at hN10
  have hd0 : deriv (fun x ↦ (M *ᵥ Function.update r 0 x) 1) (r 0) = M 1 0 := by
    rw [show (fun x ↦ (M *ᵥ Function.update r 0 x) 1) = fun x ↦ M 1 0 * x + M 1 1 * r 1 by
      ext x; simp [Matrix.mulVec, dotProduct, sum_univ_two]]; simp
  have hd1 : deriv (fun y ↦ (M *ᵥ Function.update r 1 y) 0) (r 1) = M 0 1 := by
    rw [show (fun y ↦ (M *ᵥ Function.update r 1 y) 0) = fun y ↦ M 0 0 * r 0 + M 0 1 * y by
      ext y; simp [Matrix.mulVec, dotProduct, sum_univ_two]]; simp
  rw [partialCurl2D, hF, hd0, hd1, show M 1 0 - M 0 1 = (h / q) * (N 1 0 - N 0 1) from
    (by simp [M]; ring),
    show N 1 0 - N 0 1 = (A 1 0 - A 0 1) * V.det⁻¹ by simpa using hN10]; field_simp [hV]
/-- Normalized MUC shift vector `|I⟩ = T i` in lattice coordinates. -/
def ketI (T : Mat2ℤ) (i : Vec2ℤ) : Vec2ℝ := iMat T *ᵥ iVec i
private lemma invVt_dot {V : Mat2ℝ} (hV : V.det ≠ 0) (w R : Vec2ℝ) :
  ((Vᵀ)⁻¹ *ᵥ w) ⬝ᵥ (V *ᵥ R) = R ⬝ᵥ w := by rw [dotProduct_comm, dot_mulVec_eq,
    mulVec_mulVec, mul_nonsing_inv Vᵀ (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hV),
    one_mulVec]
private lemma lineInt_linVecPot (h q : ℝ) (V A : Mat2ℝ) (hV : V.det ≠ 0) (r_i r_f : Vec2ℝ) :
  lineIntegral2D (linearVecPot h q V A) r_i r_f = (h / q) * lineIntegral2D (fun R ↦ A *ᵥ R) (V⁻¹
  *ᵥ r_i) (V⁻¹ *ᵥ r_f) := by
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV; rw [lineIntegral2D, lineIntegral2D, ←
    intervalIntegral.integral_const_mul]; congr 1; ext t; have hdr : r_f - r_i = V *ᵥ (V⁻¹ *ᵥ r_f
    - V⁻¹ *ᵥ r_i) := by rw [← mulVec_sub, mulVec_mulVec, mul_nonsing_inv V hunit, one_mulVec]
  rw [linearVecPot, smul_dotProduct, smul_eq_mul, mulVec_add, mulVec_smul, mulVec_sub, hdr,
    invVt_dot hV, dotProduct_comm]
private lemma two_pi_invVt_eq_recip (V : Mat2ℝ) (T : Mat2ℤ) (hT : T.det ≠ 0) (w : Vec2ℝ) :
  (2 * pi) • ((Vᵀ)⁻¹ *ᵥ w) = recipMatrix V T *ᵥ ((iMat T)ᵀ *ᵥ w) := by
  have hTt : IsUnit ((iMat T)ᵀ).det := by rw [det_transpose, det_intMatToReal]; simp [hT]
  rw [recipMatrix_def, smul_mulVec, transpose_mul, Matrix.mul_inv_rev, mulVec_mulVec,
    Matrix.mul_assoc, nonsing_inv_mul _ hTt, Matrix.mul_one]
section LinearCrystal
variable (C : TBCrystal) (T : Mat2ℤ)
/-- Normalized initial bond position `|R_i⟩ = j + V⁻¹ r_{src}` in lattice coordinates. -/
def ketRi (j : Vec2ℤ) (m : Fin C.N_hop) : Vec2ℝ := iVec j + C.V⁻¹ *ᵥ C.atomPos (C.bonds m).src
/-- Normalized wrapped final bond position `|R_f⟩ = {j + Δ_m}_T + V⁻¹ r_{dst}`. -/
def ketRf (j : Vec2ℤ) (m : Fin C.N_hop) : Vec2ℝ :=
  iVec (intLatRem T (j + (C.bonds m).delta)) + C.V⁻¹ *ᵥ C.atomPos (C.bonds m).dst
/-- Normalized inter-MUC jump `|Δ⟩ = T ⌊j + Δ_m⌋_T` in lattice coordinates. -/
def ketDelta (j : Vec2ℤ) (m : Fin C.N_hop) : Vec2ℝ :=
  iMat T *ᵥ iVec (intLatFloor T (j + (C.bonds m).delta))
lemma ketDelta_add_ketRf_sub_ketRi (j : Vec2ℤ) (m : Fin C.N_hop) : ketDelta C T j m + ketRf C T j
  m - ketRi C j m = C.hopDisp m := by
  rw [ketDelta, ketRf, ketRi, hopDisp_def, intMatToReal_mulVec, mulVec_sub]
  have hlat := congr_arg iVec (intLatFloor_mul_add_intLatRem T (j + (C.bonds m).delta))
  ext a; have ha := congr_fun hlat a
  simp only [intVecToReal_add, Pi.add_apply, Pi.sub_apply] at ha ⊢; linarith
private lemma ketRi_add_disp (j : Vec2ℤ) (m : Fin C.N_hop) : iVec (j + (C.bonds m).delta) +
  C.V⁻¹ *ᵥ C.atomPos (C.bonds m).dst = ketRi C j m + C.hopDisp m := by
  rw [ketRi, hopDisp_def, intVecToReal_add, mulVec_sub]; ext a; simp; ring
/-- Base (`i = 0`) Peierls phase `2π ∫ (A R) · dR` for the linear vector potential. -/
def linearBasePhase (A : Mat2ℝ) (j : Vec2ℤ) (m : Fin C.N_hop) : ℝ :=
  (2 * pi) * lineIntegral2D (fun R ↦ A *ᵥ R) (iVec j + C.V⁻¹ *ᵥ C.atomPos (C.bonds m).src)
    (iVec (j + (C.bonds m).delta) + C.V⁻¹ *ᵥ C.atomPos (C.bonds m).dst)
/-- Real-space Peierls phase `(2π q / h) ∫_{r_i}^{r_f} A_lin(r) · dr` of bond `(i, j, m)`. -/
def linearRealPhase (h q : ℝ) (A : Mat2ℝ) (i j : Vec2ℤ) (m : Fin C.N_hop) : ℝ :=
  (2 * pi * q / h) *
    lineIntegral2D (linearVecPot h q C.V A) (C.bondStartPos T i j m) (C.bondEndPos T i j m)
/-- Momentum-space bond phase `θ_lin^k` for the linear vector potential. -/
def linearKPhase (A : Mat2ℝ) (k : Vec2ℝ) (j : Vec2ℤ) (m : Fin C.N_hop) : ℝ := -(((C.V * iMat T) *ᵥ
  iVec (mucBondShift C T j m)) ⬝ᵥ k) + linearBasePhase C A j m
/-- Hermitian momentum-space Bloch Hamiltonian matrix `H_k` for the linear vector potential. -/
def blochHamLinear (hT : T.det ≠ 0) (A : Mat2ℝ) (k : Vec2ℝ) : Matrix (MUCOrbital C T hT)
  (MUCOrbital C T hT) ℂ := blochHamFromBasePhase C T hT (linearBasePhase C A) k
/-- Momentum shift `Δk_m = 2π (Vᵀ)⁻¹ Aᵀ R_m` of hopping bond `m` under `linearVecPot`. -/
def linearMomShift (A : Mat2ℝ) (m : Fin C.N_hop) : Vec2ℝ :=
  (2 * pi) • ((C.Vᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ C.hopDisp m))
/-- Translation shift law relating `linearRealPhase C T h q A i j m` to `linearBasePhase`. -/
theorem linearRealPhase_shift {h q : ℝ} (hh : h ≠ 0) (hq : q ≠ 0) (A : Mat2ℝ) (i j : Vec2ℤ)
  (m : Fin C.N_hop) : linearRealPhase C T h q A i j m = linearBasePhase C A j m +
  (2 * pi) * ((iMat T *ᵥ iVec i) ⬝ᵥ (Aᵀ *ᵥ C.hopDisp m)) ∧
  linearRealPhase C T h q A 0 j m = linearBasePhase C A j m := by
  have hunit : IsUnit C.V.det := isUnit_iff_ne_zero.mpr C.hV.ne'
  have hcalc (i' : Vec2ℤ) : linearRealPhase C T h q A i' j m =
    linearBasePhase C A j m + (2 * pi) * ((iMat T *ᵥ iVec i') ⬝ᵥ (Aᵀ *ᵥ C.hopDisp m)) := by
    have hst : C.V⁻¹ *ᵥ C.bondStartPos T i' j m = ketI T i' + ketRi C j m := by rw
      [bondStartPos_def, sitePos_def, mulVec_add, mulVec_mulVec, nonsing_inv_mul C.V hunit,
      one_mulVec, intVecToReal_add, ← intMatToReal_mulVec, ketI, ketRi, add_assoc]
    have hed : C.V⁻¹ *ᵥ C.bondEndPos T i' j m = ketI T i' + ketRi C j m + C.hopDisp m := by
      rw [bondEndPos_def, mulVec_add, mulVec_mulVec, nonsing_inv_mul C.V hunit, one_mulVec,
        intVecToReal_add, intVecToReal_add, ← intMatToReal_mulVec, ketI, ketRi, hopDisp_def,
        mulVec_sub]; ext a; simp; ring
    rw [linearRealPhase, lineInt_linVecPot h q C.V A C.hV.ne', hst, hed, linearBasePhase, ←
      mul_assoc, show (2 * pi * q / h) * (h / q) = 2 * pi by field_simp [hh, hq], ketRi_add_disp C
      j m, ← ketRi, lineIntegral2D_mulVec, lineIntegral2D_mulVec, add_sub_cancel_left,
      add_sub_cancel_left, ketI]; simp [dotProduct, Matrix.mulVec, sum_univ_two]; ring
  exact ⟨hcalc i, by simp [hcalc 0]⟩
/-- Bra-ket decomposition of the linear real-space Peierls phase `linearRealPhase`. -/
theorem linearRealPhase_braket_decomp {h q : ℝ} (hh : h ≠ 0) (hq : q ≠ 0) (A : Mat2ℝ) (i j :
  Vec2ℤ) (m : Fin C.N_hop) : let Iv := ketI T i; let Ri := ketRi C j m; let Rf := ketRf C T j m;
  let Δv := ketDelta C T j m; linearRealPhase C T h q A i j m = (2 * pi) * ((Δv + Rf - Ri) ⬝ᵥ (A
  *ᵥ Iv)) + pi * ((Δv + Rf - Ri) ⬝ᵥ (A *ᵥ Δv)) + pi * (Δv ⬝ᵥ (A *ᵥ (Rf + Ri))) + (2 * pi) * (Rf ⬝ᵥ
  (matAsym A *ᵥ Ri)) + pi * (Rf ⬝ᵥ (matSym A *ᵥ Rf) - Ri ⬝ᵥ (matSym A *ᵥ Ri)) := by
  dsimp only; rw [(linearRealPhase_shift C T hh hq A i j m).1, linearBasePhase, ketRi_add_disp C j
    m, ← ketRi, lineIntegral2D_mulVec, add_sub_cancel_left, ← ketDelta_add_ketRf_sub_ketRi C T j
    m, ← ketI]; simp [dotProduct, Matrix.mulVec, sum_univ_two, matSym, matAsym]; ring
/-- Bra-ket decomposition of the linear momentum-space bond phase `linearKPhase`. -/
theorem linearKPhase_braket_decomp (A : Mat2ℝ) (k : Vec2ℝ) (j : Vec2ℤ) (m : Fin C.N_hop) :
  let Ri := ketRi C j m; let Rf := ketRf C T j m; let Δv := ketDelta C T j m
  linearKPhase C T A k j m = -((C.V *ᵥ Δv) ⬝ᵥ k) + pi * ((Δv + Rf - Ri) ⬝ᵥ (A *ᵥ Δv)) + pi * (Δv
  ⬝ᵥ (A *ᵥ (Rf + Ri))) + (2 * pi) * (Rf ⬝ᵥ (matAsym A *ᵥ Ri)) +
  pi * (Rf ⬝ᵥ (matSym A *ᵥ Rf) - Ri ⬝ᵥ (matSym A *ᵥ Ri)) := by
  have hlin := linearRealPhase_braket_decomp C T one_ne_zero one_ne_zero A 0 j m
  rw [(linearRealPhase_shift C T one_ne_zero one_ne_zero A 0 j m).2] at hlin
  rw [linearKPhase, hlin, show ketI T 0 = 0 by rw [ketI, intVecToReal_zero, mulVec_zero],
    mulVec_zero, dotProduct_zero, mul_zero, zero_add, ketDelta, ← mulVec_mulVec _ C.V (iMat T),
    mucBondShift]; ring
/-- Hermiticity of the linear-gauge Bloch Hamiltonian `blochHamLinear`. -/
theorem blochHamLinear_conjTranspose (hT : T.det ≠ 0) (A : Mat2ℝ) (k : Vec2ℝ) :
  (blochHamLinear C T hT A k)ᴴ = blochHamLinear C T hT A k :=
  blochHamFromBasePhase_conjTranspose C T hT (linearBasePhase C A) k
/-- Equivalence between `linearMomShift C A m ∈ recipLattice` and
`∀ R ∈ C.hopSet, Tᵀ Aᵀ R ∈ ℤ²`. -/
theorem linearMomShift_mem_recipLattice_iff (hT : T.det ≠ 0) (A : Mat2ℝ) : (∀ m : Fin C.N_hop,
  linearMomShift C A m ∈ recipLattice C.V T C.hV.ne' hT) ↔ ∀ R ∈ C.hopSet, ∀ a : Fin 2, ∃ z : ℤ,
  ((iMat T)ᵀ *ᵥ (Aᵀ *ᵥ R)) a = z := by
  simp_rw [linearMomShift, two_pi_invVt_eq_recip C.V T hT, recipMatrix_mulVec_mem_recipLattice_iff
    C.V T C.hV.ne' hT, hopSet_def, Set.forall_mem_range]
/-- Real-space to Brillouin-zone expectation identity for `linearRealPhase` when
`∀ R ∈ C.hopSet, Tᵀ Aᵀ R ∈ ℤ²`. -/
theorem linear_kspace_expectation_of_commensurable (hTpos : 0 < T.det) {h q : ℝ} (hh : h ≠ 0)
  (hq : q ≠ 0) (A : Mat2ℝ) (hcomm : ∀ R ∈ C.hopSet, ∀ a : Fin 2, ∃ z : ℤ,
  ((iMat T)ᵀ *ᵥ (Aᵀ *ᵥ R)) a = z) (φ ψ : OrbIdx C T hTpos.ne' →₀ ℂ) :
  inner ℂ (toLpState φ) (toLpState (realSpaceSingleHam C T hTpos.ne' (linearRealPhase C T h q A)
  ψ)) = ∫ k in brillouinZone C.V T C.hV.ne' hTpos.ne', star (blochTf C T hTpos.ne' φ k) ⬝ᵥ
  (blochHamLinear C T hTpos.ne' A k *ᵥ blochTf C T hTpos.ne' ψ k) := by
  refine expect_eq_of_phase C T hTpos _ _ (fun i j m ↦ ?_) φ ψ; obtain ⟨z, hz⟩ := iVec_dot_int i _
    (hcomm _ (C.hopDisp_mem_hopSet m)); rw [(linearRealPhase_shift C T hh hq A i j.1 m).1,
    dot_mulVec_eq, hz]; exact exp_add_two_pi_int _ z
/-- Equivalence between real-space and Bloch Hamiltonians for the linear vector potential iff
`∀ R ∈ C.hopSet, Tᵀ Aᵀ R ∈ ℤ²` (`theorem:k-space Hamiltonian` part 1). -/
theorem linear_kspace_iff (hTpos : 0 < T.det) {h q : ℝ} (hh : h ≠ 0) (hq : q ≠ 0) (A : Mat2ℝ) :
  (∀ amps, let C' := C.withAmps amps; ∀ φ ψ, realExpectation C' T hTpos.ne'
    (linearRealPhase C' T h q A) φ ψ = blochExpectation C' T hTpos.ne'
    (blochHamLinear C' T hTpos.ne' A) φ ψ) ↔
  ∀ R ∈ C.hopSet, ∀ a : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ *ᵥ (Aᵀ *ᵥ R)) a = z := by
  refine ⟨fun hall R hR a ↦ ?_, fun hcomm amps φ ψ ↦ linear_kspace_expectation_of_commensurable
    (C.withAmps amps) T hTpos hh hq A (by rwa [TightBindingCrystal.hopSet_withAmps]) φ ψ⟩
  rw [hopSet_def] at hR; rcases hR with ⟨m₀, rfl⟩; by_cases hloop : (C.bonds m₀).src =
    (C.bonds m₀).dst ∧ (C.bonds m₀).delta = 0
  · exact ⟨0, by rw [hopDisp_def, hloop.1, hloop.2]; simp⟩
  · let C' := C.withAmps (Pi.single m₀ 1); have hd : C'.hopDisp m₀ = C.hopDisp m₀ := by
      simp [C', TightBindingCrystal.withAmps, hopDisp_def]
    rw [← hd]; refine shift_int_withAmps C T hTpos ⟨0, zero_mem_mucFinset T hTpos.ne'⟩ m₀
      (linearBasePhase C' A) (fun _ m ↦ (iMat T)ᵀ *ᵥ (Aᵀ *ᵥ C'.hopDisp m))
      (by by_contra hc; push Not at hc; exact hloop hc) (fun φ ψ ↦ ?_) a
    rw [show (fun i j m ↦ linearBasePhase C' A j m +
      (2 * pi) * (iVec i ⬝ᵥ ((iMat T)ᵀ *ᵥ (Aᵀ *ᵥ C'.hopDisp m)))) = linearRealPhase C' T h q A by
      ext i j m; rw [(linearRealPhase_shift C' T hh hq A i j m).1, dot_mulVec_eq]]
    exact hall (Pi.single m₀ 1) φ ψ
end LinearCrystal
/-- Hermiticity / conjugate-reversal relation `exp(i θ_rev) = star (exp(i θ_fwd))` for
`linearKPhase` under the linear commensurability condition. -/
theorem linearKPhase_reverse_odd (V A : Mat2ℝ) (T : Mat2ℤ) (u : Vec2ℤ) (k Ri Rf : Vec2ℝ) (hcomm :
  ∀ a : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ *ᵥ (Aᵀ *ᵥ ((iMat T *ᵥ iVec u) + Rf - Ri))) a = z) :
  let Δv := iMat T *ᵥ iVec u
  let θ_fwd := -((V *ᵥ Δv) ⬝ᵥ k) + pi * ((Δv + Rf - Ri) ⬝ᵥ (A *ᵥ Δv)) +
    pi * (Δv ⬝ᵥ (A *ᵥ (Rf + Ri))) + (2 * pi) * (Rf ⬝ᵥ (matAsym A *ᵥ Ri)) +
    pi * (Rf ⬝ᵥ (matSym A *ᵥ Rf) - Ri ⬝ᵥ (matSym A *ᵥ Ri))
  let θ_rev := -((V *ᵥ (-Δv)) ⬝ᵥ k) + pi * ((-Δv + Ri - Rf) ⬝ᵥ (A *ᵥ (-Δv))) +
    pi * ((-Δv) ⬝ᵥ (A *ᵥ (Ri + Rf))) + (2 * pi) * (Ri ⬝ᵥ (matAsym A *ᵥ Rf)) +
    pi * (Ri ⬝ᵥ (matSym A *ᵥ Ri) - Rf ⬝ᵥ (matSym A *ᵥ Rf))
  (∃ z : ℤ, (Δv + Rf - Ri) ⬝ᵥ (A *ᵥ Δv) = z) ∧
    exp (I * (θ_rev : ℂ)) = star (exp (I * (θ_fwd : ℂ))) := by
  intro Δv θ_fwd θ_rev; obtain ⟨z, hz⟩ := iVec_dot_int u _ hcomm; have hz' : (Δv + Rf - Ri) ⬝ᵥ (A
    *ᵥ Δv) = (z : ℝ) := by
    rw [show (Δv + Rf - Ri) ⬝ᵥ (A *ᵥ Δv) = iVec u ⬝ᵥ ((iMat T)ᵀ *ᵥ (Aᵀ *ᵥ (Δv + Rf - Ri))) by
      dsimp only [Δv]; simp [dotProduct, Matrix.mulVec, sum_univ_two]; ring, hz]
  refine ⟨⟨z, hz'⟩, ?_⟩; rw [show θ_rev = -θ_fwd + (2 * pi) * (z : ℝ) by
      dsimp only [θ_fwd, θ_rev]; rw [← hz']
      simp [dotProduct, Matrix.mulVec, sum_univ_two, matSym, matAsym]; ring,
    exp_add_two_pi_int, RCLike.star_def, ← exp_conj]; simp
/-! ### Section 4: Nonlinear Vector Potential and Momentum-Space Reduction -/
/-- Literal `{r}_{VT}` nonlinear gauge function `Λ(r)` using `latRem (V * intMatToReal T) r`. -/
def gaugeLambdaLiteral (h q : ℝ) (V : Mat2ℝ) (T : Mat2ℤ) (A : Mat2ℝ) (r : Vec2ℝ) : ℝ :=
  let rem := latRem (V * iMat T) r
  (-(h / q) * (((Vᵀ)⁻¹ *ᵥ (A *ᵥ (iMat T *ᵥ iVec (intLatFloor T (latFloor V r))))) ⬝ᵥ rem)) -
    (h / (2 * q)) * (rem ⬝ᵥ ((Vᵀ)⁻¹ *ᵥ (A *ᵥ (V⁻¹ *ᵥ rem))))
/-- General `r - V T i(r)` nonlinear gauge function `Λ(r)` valid for arbitrary `T`. -/
def gaugeLambdaGeneral (h q : ℝ) (V : Mat2ℝ) (T : Mat2ℤ) (A : Mat2ℝ) (r : Vec2ℝ) : ℝ :=
  let i_r := intLatFloor T (latFloor V r); let rem := r - (V * iMat T) *ᵥ iVec i_r
  (-(h / q) * (((Vᵀ)⁻¹ *ᵥ (A *ᵥ (iMat T *ᵥ iVec i_r))) ⬝ᵥ rem)) - (h / (2 * q)) * (rem ⬝ᵥ ((Vᵀ)⁻¹
    *ᵥ (A *ᵥ (V⁻¹ *ᵥ rem))))
/-- Equivalence of the literal `{r}_{VT}` gauge `gaugeLambdaLiteral` and `gaugeLambdaGeneral`
for diagonal MUC matrices `T = diag(d₀, d₁)` with `0 < d₀, 0 < d₁`. -/
theorem gaugeLambdaLiteral_eq_gaugeLambdaGeneral_of_diagonal (h q : ℝ) (V : Mat2ℝ) {d₀ d₁ : ℤ}
  (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (A : Mat2ℝ) (r : Vec2ℝ) : let T := diagonal ![d₀, d₁];
  gaugeLambdaLiteral h q V T A r = gaugeLambdaGeneral h q V T A r := by
  intro T; rw [gaugeLambdaLiteral, gaugeLambdaGeneral, latRem_def,
    intLatFloor_latFloor_eq_latFloor_mul_of_diagonal V d₀ d₁ hd₀ hd₁ r]
/-- Momentum shift `2π (Vᵀ)⁻¹ Aᵀ T ⌊j + Δ_m⌋_T` under the nonlinear vector potential. -/
def nonlinearMomShift (V : Mat2ℝ) (T : Mat2ℤ) (A : Mat2ℝ) (j delta : Vec2ℤ) : Vec2ℝ :=
  (2 * pi) • ((Vᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ (iMat T *ᵥ iVec (intLatFloor T (j + delta)))))
private lemma tat_mulVec_int {T : Mat2ℤ} {A : Mat2ℝ} (hint : ∀ a b : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ *
  A * iMat T) a b = z) (u : Vec2ℤ) (a : Fin 2) : ∃ z : ℤ, (((iMat T)ᵀ * Aᵀ * iMat T) *ᵥ iVec u) a
  = z := by
  obtain ⟨z₀, hz₀⟩ := hint 0 a; obtain ⟨z₁, hz₁⟩ := hint 1 a; refine ⟨z₀ * u 0 + z₁ * u 1, ?_⟩; rw
    [show (((iMat T)ᵀ * Aᵀ * iMat T) *ᵥ iVec u) a = ((iMat T)ᵀ * A * iMat T) 0 a * (u 0 : ℝ) +
    ((iMat T)ᵀ * A * iMat T) 1 a * (u 1 : ℝ) by
    fin_cases a <;> simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, sum_univ_two] <;> ring,
    hz₀, hz₁]; push_cast; ring
section NonlinearCrystal
variable (C : TBCrystal) (T : Mat2ℤ)
/-- Base (`i = 0`) bond phase of the nonlinear vector potential. -/
def nonlinearBasePhase (A : Mat2ℝ) (j : Vec2ℤ) (m : Fin C.N_hop) : ℝ := pi * (ketDelta C T j m ⬝ᵥ
  (matSym A *ᵥ ketDelta C T j m)) + (2 * pi) * (ketRf C T j m ⬝ᵥ (matAsym A *ᵥ ketRi C j m)) + (2
  * pi) * (ketDelta C T j m ⬝ᵥ (matAsym A *ᵥ (ketRf C T j m + ketRi C j m)))
/-- Real-space bond phase `θ_non^r` of the nonlinear vector potential. -/
def nonlinearRealPhase (A : Mat2ℝ) (i j : Vec2ℤ) (m : Fin C.N_hop) : ℝ :=
  (2 * pi) * (ketDelta C T j m ⬝ᵥ (A *ᵥ ketI T i)) + nonlinearBasePhase C T A j m
/-- Momentum-space bond phase `θ_non^k` of the nonlinear vector potential. -/
def nonlinearKPhase (A : Mat2ℝ) (k : Vec2ℝ) (j : Vec2ℤ) (m : Fin C.N_hop) : ℝ := -(((C.V * iMat T)
  *ᵥ iVec (mucBondShift C T j m)) ⬝ᵥ k) + nonlinearBasePhase C T A j m
/-- Hermitian momentum-space Bloch Hamiltonian `H_k` for the nonlinear vector potential. -/
def blochHamNonlinear (hT : T.det ≠ 0) (A : Mat2ℝ) (k : Vec2ℝ) : Matrix (MUCOrbital C T hT)
  (MUCOrbital C T hT) ℂ := blochHamFromBasePhase C T hT (nonlinearBasePhase C T A) k
/-- Evaluation of `gaugeLambdaGeneral` and wrapped coordinate `r - V T i(r)` at crystal
atomic sites `C.sitePos T i j n`. -/
theorem gaugeLambdaGeneral_sitePos (hT : T.det ≠ 0) (h q : ℝ) (A : Mat2ℝ) (i j : Vec2ℤ) (hj : j ∈
  mucSet T) (n : Fin C.N_atom) (hn : latFloor C.V (C.atomPos n) = 0) : let r := C.sitePos T i j n;
  let R := iVec j + C.V⁻¹ *ᵥ C.atomPos n; C.V⁻¹ *ᵥ (r - (C.V * iMat T) *ᵥ iVec (intLatFloor T
  (latFloor C.V r))) = R ∧ gaugeLambdaGeneral h q C.V T A r = (-(h / q) * (R ⬝ᵥ (A *ᵥ ketI T i)))
  - (h / (2 * q)) * (R ⬝ᵥ (A *ᵥ R)) := by
  intro r R; have hunit : IsUnit C.V.det := isUnit_iff_ne_zero.mpr C.hV.ne'
  have hflT : intLatFloor T (latFloor C.V r) = i := by
    dsimp only [r]; rw [sitePos_def, latFloor_mulVec_add C.V C.hV.ne', hn, add_zero,
      intLatFloor_mulVec_add T hT, mem_mucSet_iff.mp hj, add_zero]
  have hrem : r - (C.V * iMat T) *ᵥ iVec (intLatFloor T (latFloor C.V r)) = C.V *ᵥ R := by
    dsimp only [r, R]; rw [hflT, sitePos_def, intVecToReal_add, ← intMatToReal_mulVec, mulVec_add,
      mulVec_mulVec, mulVec_add, mulVec_mulVec, mul_nonsing_inv C.V hunit, one_mulVec]
    ext a; simp; ring
  have hVinv : C.V⁻¹ *ᵥ (C.V *ᵥ R) = R := by simp [mulVec_mulVec, nonsing_inv_mul C.V hunit]
  refine ⟨by rw [hrem, hVinv], ?_⟩; rw [gaugeLambdaGeneral, hrem, hflT, hVinv, invVt_dot C.hV.ne',
    dotProduct_comm (C.V *ᵥ R), invVt_dot C.hV.ne', ketI]
/-- Exact Peierls plus gauge-gradient identity using `gaugeLambdaGeneral` for arbitrary
invertible `T` (`Eq:Hk for nonlinear vector potential`). -/
theorem nonlinearRealPhase_eq_peierls_plus_gaugeGeneral (hT : T.det ≠ 0) {h q : ℝ} (hh : h ≠ 0)
  (hq : q ≠ 0) (A : Mat2ℝ) (i j : Vec2ℤ) (hj : j ∈ mucSet T) (m : Fin C.N_hop) (hatom : ∀ n : Fin
  C.N_atom, latFloor C.V (C.atomPos n) = 0) : let u := intLatFloor T (j + (C.bonds m).delta); (q /
  h) * (lineIntegral2D (linearVecPot h q C.V A) (C.bondStartPos T i j m) (C.bondEndPos T i j m) +
  gaugeLambdaGeneral h q C.V T A (C.bondEndPos T i j m) - gaugeLambdaGeneral h q C.V T A
  (C.bondStartPos T i j m)) = nonlinearRealPhase C T A i j m / (2 * pi) ∧ nonlinearRealPhase C T A
  i j m / (2 * pi) = iVec i ⬝ᵥ (((iMat T)ᵀ * Aᵀ * iMat T) *ᵥ iVec u) +
  (1 / 2) * (iVec u ⬝ᵥ (((iMat T)ᵀ * matSym A * iMat T) *ᵥ iVec u)) +
  ketRf C T j m ⬝ᵥ (matAsym A *ᵥ ketRi C j m) +
  iVec u ⬝ᵥ (((iMat T)ᵀ * matAsym A) *ᵥ (ketRf C T j m + ketRi C j m)) := by
  intro u; have hpi : (2 * pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hq1 : (q / h) * (-(h / q)) = -1 := (by field_simp [hh, hq])
  have hq2 : (q / h) * (h / (2 * q)) = 1 / 2 := (by field_simp [hh, hq]); refine ⟨?_, ?_⟩
  · rw [bondEndPos_eq_sitePos, (gaugeLambdaGeneral_sitePos C T hT h q A _ _ (intLatRem_mem_mucSet
      T hT _) _ (hatom _)).2, ← bondEndPos_eq_sitePos, bondStartPos_def,
      (gaugeLambdaGeneral_sitePos C T hT h q A i j hj _ (hatom _)).2, ← bondStartPos_def, mul_sub,
      mul_add, show (q / h) * lineIntegral2D (linearVecPot h q C.V A) (C.bondStartPos T i j m)
        (C.bondEndPos T i j m) = linearRealPhase C T h q A i j m / (2 * pi) by
        rw [linearRealPhase]; field_simp [hpi], linearRealPhase_braket_decomp C T hh hq A i j m]
    simp only [mul_sub, ← mul_assoc, hq1, hq2]; rw [nonlinearRealPhase, nonlinearBasePhase]; dsimp
      only [ketRf, ketRi, ketDelta, ketI]; rw [intVecToReal_add, mulVec_add]; field_simp [hpi];
      simp [dotProduct, Matrix.mulVec, sum_univ_two, matSym, matAsym]; ring
  · rw [nonlinearRealPhase, nonlinearBasePhase]; dsimp only [ketDelta, ketI, u]; field_simp [hpi];
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, sum_univ_two]; ring
/-- Hermiticity of the nonlinear-gauge Bloch Hamiltonian `blochHamNonlinear`. -/
theorem blochHamNonlinear_conjTranspose (hT : T.det ≠ 0) (A : Mat2ℝ) (k : Vec2ℝ) :
  (blochHamNonlinear C T hT A k)ᴴ = blochHamNonlinear C T hT A k :=
  blochHamFromBasePhase_conjTranspose C T hT (nonlinearBasePhase C T A) k
/-- Expresses `nonlinearBasePhase` in terms of `Tᵀ A T` and flux `Φ = A 1 0 - A 0 1`. -/
theorem nonlinearBasePhase_eq_of_flux {A : Mat2ℝ} {Φ : ℝ} (hΦ : A 1 0 - A 0 1 = Φ) (j : Vec2ℤ)
  (m : Fin C.N_hop) : let u := intLatFloor T (j + (C.bonds m).delta); nonlinearBasePhase C T A j m
  = pi * (iVec u ⬝ᵥ (((iMat T)ᵀ * A * iMat T) *ᵥ iVec u)) +
  pi * Φ * (ketRf C T j m ⬝ᵥ (stdSkewTwo ℝ *ᵥ ketRi C j m)) +
  pi * Φ * (iVec u ⬝ᵥ (((iMat T)ᵀ * stdSkewTwo ℝ) *ᵥ (ketRf C T j m + ketRi C j m))) := by
  intro u; rw [nonlinearBasePhase, matAsym_eq_stdSkewTwo hΦ]; dsimp only [ketDelta, u]; simp
    [dotProduct, Matrix.mulVec, Matrix.mul_apply, sum_univ_two, matSym]; ring
private lemma intMat_of_shifts (hT : T.det ≠ 0) (A : Mat2ℝ) (hspan : ∀ a : Fin 2, iVec (stdIntVec
  a) ∈ zSpan (Set.range fun m : Fin C.N_hop ↦ iVec (C.bonds m).delta)) (hall : ∀ (j : mucFinset T
  hT) (m : Fin C.N_hop) (a : Fin 2), ∃ z : ℤ, (((iMat T)ᵀ * Aᵀ * iMat T) *ᵥ iVec (intLatFloor T
  (j.1 + (C.bonds m).delta))) a = z) :
  ∀ a b : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ * A * iMat T) a b = z := by
  let M : Mat2ℝ := (iMat T)ᵀ * Aᵀ * iMat T; let H : AddSubgroup Vec2ℤ := {
    carrier := {u | ∀ a, ∃ z : ℤ, (M *ᵥ iVec u) a = z}, zero_mem' := fun a ↦ ⟨0, by simp⟩
    add_mem' := fun hu hv a ↦ by obtain ⟨z₁, h₁⟩ := hu a; obtain ⟨z₂, h₂⟩ := hv a; exact
      ⟨z₁ + z₂, by rw [intVecToReal_add, mulVec_add, Pi.add_apply, h₁, h₂]; simp⟩
    neg_mem' := fun hu a ↦ by obtain ⟨z, hz⟩ := hu a; exact
      ⟨-z, by rw [intVecToReal_neg, mulVec_neg, Pi.neg_apply, hz]; simp⟩ }
  let K : AddSubgroup Vec2ℤ :=
    { carrier := {w | ∀ u, intLatFloor T (u + w) - intLatFloor T u ∈ H},
      zero_mem' := fun u ↦ by simp [H.zero_mem]
      add_mem' := fun {w₁ w₂} hw₁ hw₂ u ↦ by
        convert H.add_mem (hw₂ (u + w₁)) (hw₁ u) using 1; ext c; simp [add_assoc]
      neg_mem' := fun {w} hw u ↦ by
        convert H.neg_mem (hw (u - w)) using 1; ext c; simp [sub_eq_add_neg] }
  have hgen : ∀ m : Fin C.N_hop, (C.bonds m).delta ∈ K := fun m u ↦ by
    rw [show u + (C.bonds m).delta = T *ᵥ intLatFloor T u + (intLatRem T u + (C.bonds m).delta) by
      have h := intLatFloor_mul_add_intLatRem T u; ext c; have hc := congr_fun h c
      simp only [Pi.add_apply] at hc ⊢; linarith,
      intLatFloor_mulVec_add T hT, add_sub_cancel_left]
    exact hall ⟨intLatRem T u, intLatRem_mem_mucFinset T hT u⟩ m
  have hstdK : ∀ a : Fin 2, stdIntVec a ∈ K := fun a ↦ by
    have hm := hspan a; rw [mem_zSpan_iff, ← Fintype.range_linearCombination ℤ (fun m : Fin
      C.N_hop ↦ iVec (C.bonds m).delta), LinearMap.mem_range] at hm; rcases hm with ⟨c, hc⟩
    rw [show stdIntVec a = ∑ m : Fin C.N_hop, c m • (C.bonds m).delta from intVecToReal_injective
      (by rw [← hc, Fintype.linearCombination_apply]; ext d; simp [Finset.sum_apply])]
    exact K.sum_mem fun m _ ↦ K.zsmul_mem (hgen m) (c m)
  intro a b; let v : Vec2ℤ := T *ᵥ stdIntVec a; have hvK : v ∈ K := by
    rw [show v = v 0 • stdIntVec 0 + v 1 • stdIntVec 1 by ext d; fin_cases d <;> simp]
    exact K.add_mem (K.zsmul_mem (hstdK 0) (v 0)) (K.zsmul_mem (hstdK 1) (v 1))
  have h0 := hvK 0; rw [intLatFloor_add_mulVec T hT 0, intLatFloor_zero, zero_add, sub_zero] at h0
  obtain ⟨z, hz⟩ := h0 b; exact ⟨z, (show (M *ᵥ iVec (stdIntVec a)) b = ((iMat T)ᵀ * A * iMat T)
    a b by dsimp only [M]; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, sum_univ_two] <;> ring) ▸ hz⟩
/-- Characterization of when all nonlinear momentum shifts belong to `recipLattice`, assuming
`ℤ² ⊆ span_ℤ {Δ_m}`. -/
theorem nonlinearMomShift_mem_recipLattice_iff (hT : T.det ≠ 0) (A : Mat2ℝ) (hspan : ∀ a : Fin 2,
  iVec (stdIntVec a) ∈ zSpan (Set.range fun m : Fin C.N_hop ↦ iVec (C.bonds m).delta)) : (∀ (j :
  mucFinset T hT) (m : Fin C.N_hop), nonlinearMomShift C.V T A j.1 (C.bonds m).delta ∈
  recipLattice C.V T C.hV.ne' hT) ↔ ∀ a b : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ * A * iMat T) a b = z := by
  simp_rw [nonlinearMomShift, two_pi_invVt_eq_recip C.V T hT,
    recipMatrix_mulVec_mem_recipLattice_iff C.V T C.hV.ne' hT, mulVec_mulVec, ← Matrix.mul_assoc]
  exact ⟨intMat_of_shifts C T hT A hspan, fun hint _ _ a ↦ tat_mulVec_int hint _ a⟩
/-- For a connected crystal (`hopGraph.Connected`), all nonlinear momentum shifts lie in
`recipLattice` iff `Tᵀ A T ∈ ℤ^{2×2}`. -/
theorem nonlinearMomShift_mem_recipLattice_iff_of_connected (hconn : C.hopGraph.Connected)
  (hT : T.det ≠ 0) (A : Mat2ℝ) : (∀ (j : mucFinset T hT) (m : Fin C.N_hop),
  nonlinearMomShift C.V T A j.1 (C.bonds m).delta ∈ recipLattice C.V T C.hV.ne' hT) ↔
  ∀ a b : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ * A * iMat T) a b = z :=
  nonlinearMomShift_mem_recipLattice_iff C T hT A fun a ↦ (C.stdBasis_mem_zSpan_of_connected
    hconn a).1
/-- Real-space to Brillouin-zone expectation identity for `nonlinearRealPhase` when
`Tᵀ A T ∈ ℤ^{2×2}`. -/
theorem nonlinear_kspace_expectation_of_int (hTpos : 0 < T.det) (A : Mat2ℝ) (hint : ∀ a b : Fin 2,
  ∃ z : ℤ, ((iMat T)ᵀ * A * iMat T) a b = z) (φ ψ : OrbIdx C T hTpos.ne' →₀ ℂ) : inner ℂ
  (toLpState φ) (toLpState (realSpaceSingleHam C T hTpos.ne' (nonlinearRealPhase C T A) ψ)) = ∫ k
  in brillouinZone C.V T C.hV.ne' hTpos.ne', star (blochTf C T hTpos.ne' φ k) ⬝ᵥ
  (blochHamNonlinear C T hTpos.ne' A k *ᵥ blochTf C T hTpos.ne' ψ k) := by
  refine expect_eq_of_phase C T hTpos _ _ (fun i j m ↦ ?_) φ ψ; let u := intLatFloor T (j.1 +
    (C.bonds m).delta); obtain ⟨z, hz⟩ := iVec_dot_int i _ (tat_mulVec_int hint u); rw
    [nonlinearRealPhase, add_comm, show ketDelta C T j.1 m ⬝ᵥ (A *ᵥ ketI T i) =
      iVec i ⬝ᵥ (((iMat T)ᵀ * Aᵀ * iMat T) *ᵥ iVec u) by
      dsimp only [ketDelta, ketI, u]; simp [dotProduct, Matrix.mulVec, Matrix.mul_apply,
        sum_univ_two]; ring, hz]; exact exp_add_two_pi_int _ z
/-- Equivalence between real-space and Bloch Hamiltonians for the nonlinear vector potential iff
`Tᵀ A T ∈ ℤ^{2×2}`, assuming `ℤ² ⊆ span_ℤ {Δ_m}`. -/
theorem nonlinear_kspace_iff (hTpos : 0 < T.det) (A : Mat2ℝ) (hspan : ∀ a : Fin 2, iVec (stdIntVec
  a) ∈ zSpan (Set.range fun m : Fin C.N_hop ↦ iVec (C.bonds m).delta)) :
  (∀ amps, let C' := C.withAmps amps; ∀ φ ψ, realExpectation C' T hTpos.ne'
    (nonlinearRealPhase C' T A) φ ψ = blochExpectation C' T hTpos.ne'
    (blochHamNonlinear C' T hTpos.ne' A) φ ψ) ↔
  ∀ a b : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ * A * iMat T) a b = z := by
  refine ⟨fun hall ↦ intMat_of_shifts C T hTpos.ne' A hspan fun j m₀ a ↦ ?_, fun hint amps φ ψ ↦
    nonlinear_kspace_expectation_of_int (C.withAmps amps) T hTpos A hint φ ψ⟩
  by_cases hdel : (C.bonds m₀).delta = 0
  · exact ⟨0, by rw [hdel, add_zero, (mem_mucFinset_iff hTpos.ne').mp j.2]; simp⟩
  · let C' := C.withAmps (Pi.single m₀ 1); refine shift_int_withAmps C T hTpos j m₀
      (nonlinearBasePhase C' T A) (fun j' m ↦ ((iMat T)ᵀ * Aᵀ * iMat T) *ᵥ iVec (intLatFloor T
      (j' + (C'.bonds m).delta))) (Or.inr hdel) (fun φ ψ ↦ ?_) a
    rw [show (fun i j' m ↦ nonlinearBasePhase C' T A j' m + (2 * pi) *
      (iVec i ⬝ᵥ (((iMat T)ᵀ * Aᵀ * iMat T) *ᵥ iVec (intLatFloor T (j' + (C'.bonds m).delta))))) =
      nonlinearRealPhase C' T A by
      ext i j' m; rw [nonlinearRealPhase, add_comm]; congr 2; dsimp only [ketDelta, ketI]; simp
        [dotProduct, Matrix.mulVec, Matrix.mul_apply, sum_univ_two]; ring]
    exact hall (Pi.single m₀ 1) φ ψ
/-- Equivalence between real-space and Bloch Hamiltonians for the nonlinear vector potential on
any connected crystal (`hopGraph.Connected`) iff `Tᵀ A T ∈ ℤ^{2×2}`. -/
theorem nonlinear_kspace_iff_of_connected (hconn : C.hopGraph.Connected) (hTpos : 0 < T.det)
  (A : Mat2ℝ) : (∀ amps, let C' := C.withAmps amps; ∀ φ ψ, realExpectation C' T hTpos.ne'
  (nonlinearRealPhase C' T A) φ ψ = blochExpectation C' T hTpos.ne' (blochHamNonlinear C' T
  hTpos.ne' A) φ ψ) ↔ ∀ a b : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ * A * iMat T) a b = z :=
  nonlinear_kspace_iff C T hTpos A fun a ↦ (C.stdBasis_mem_zSpan_of_connected hconn a).1
/-- Cancellation of the quadratic symmetric gauge term between linear and nonlinear phases, and
dependence of `θ_non^k` differences strictly on `matSym A`. -/
theorem nonlinearKPhase_quad_gauge_cancel_and_sym_unique (A₁ A₂ : Mat2ℝ) (hasym : matAsym A₁ =
  matAsym A₂) (k : Vec2ℝ) (j : Vec2ℤ) (m : Fin C.N_hop) :
  let Ri := ketRi C j m; let Rf := ketRf C T j m; let Δv := ketDelta C T j m
  (linearBasePhase C A₁ j m - (2 * pi) * (Rf ⬝ᵥ (A₁ *ᵥ Δv))) -
  pi * (Rf ⬝ᵥ (matSym A₁ *ᵥ Rf) - Ri ⬝ᵥ (matSym A₁ *ᵥ Ri)) = nonlinearBasePhase C T A₁ j m ∧
  nonlinearKPhase C T A₁ k j m - nonlinearKPhase C T A₂ k j m =
  pi * (Δv ⬝ᵥ (matSym A₁ *ᵥ Δv) - Δv ⬝ᵥ (matSym A₂ *ᵥ Δv)) := by
  intro Ri Rf Δv; refine ⟨?_, ?_⟩
  · have hlin := linearRealPhase_braket_decomp C T one_ne_zero one_ne_zero A₁ 0 j m; rw
      [(linearRealPhase_shift C T one_ne_zero one_ne_zero A₁ 0 j m).2] at hlin
    dsimp only [Ri, Rf, Δv]; rw [hlin, show ketI T 0 = 0 by rw [ketI, intVecToReal_zero,
      mulVec_zero], nonlinearBasePhase]
    simp [dotProduct, Matrix.mulVec, sum_univ_two, matSym, matAsym]; ring
  · rw [nonlinearKPhase, nonlinearKPhase, nonlinearBasePhase, nonlinearBasePhase, hasym]; ring
end NonlinearCrystal
/-- Optimal Landau-like nonlinear gauge `(A, T)` with `T = diag(Φ.den, 1)` and MUC area `Φ.den`,
reducing `Tᵀ A T` to `[[0, 0], [Φ.num, 0]]` (`Eq:Hk for nonlinear vector potential`). -/
theorem blochHamNonlinear_landauOptimal (C : TBCrystal) (Φ : ℚ) :
  let A : Mat2ℝ := Matrix.of ![![0, 0], ![(Φ : ℝ), 0]]; let T : Mat2ℤ := diagonal ![Φ.den, 1]
  0 < T.det ∧ T.det = (Φ.den : ℤ) ∧ (∀ a b : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ * A * iMat T) a b = z) ∧
  ∀ (j : Vec2ℤ) (m : Fin C.N_hop), let u := intLatFloor T (j + (C.bonds m).delta)
    nonlinearBasePhase C T A j m = pi * (Φ.num : ℝ) *
      (iVec u ⬝ᵥ (Matrix.of ![![(0 : ℝ), 0], ![1, 0]] *ᵥ iVec u)) +
    pi * (Φ : ℝ) * (ketRf C T j m ⬝ᵥ (stdSkewTwo ℝ *ᵥ ketRi C j m)) +
    pi * (Φ : ℝ) *
      (iVec u ⬝ᵥ (((iMat T)ᵀ * stdSkewTwo ℝ) *ᵥ (ketRf C T j m + ketRi C j m))) := by
  intro A T; have hdet : T.det = (Φ.den : ℤ) := by simp [T]
  have hΦmul : (Φ : ℝ) * Φ.den = Φ.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Φ.den_nz)]
  have hTAT : (iMat T)ᵀ * A * iMat T = (Φ.num : ℝ) • Matrix.of ![![(0 : ℝ), 0], ![1, 0]] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [T, A, Matrix.mul_apply, diagonal, hΦmul]
  refine ⟨hdet ▸ Int.natCast_pos.mpr Φ.den_pos, hdet, fun a b ↦ ?_, fun j m ↦ ?_⟩
  · rw [hTAT]; fin_cases a <;> fin_cases b
    exacts [⟨0, by simp⟩, ⟨0, by simp⟩, ⟨Φ.num, by simp⟩, ⟨0, by simp⟩]
  · intro u; rw [nonlinearBasePhase_eq_of_flux C T (show A 1 0 - A 0 1 = (Φ : ℝ) by simp [A]) j
      m, hTAT, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
/-- Hermiticity / conjugate-reversal relation `exp(i θ_rev) = star (exp(i θ_fwd))` for the
nonlinear momentum-space bond phase when `Tᵀ A T ∈ ℤ^{2×2}`. -/
theorem nonlinearKPhase_reverse_odd (V A : Mat2ℝ) (T : Mat2ℤ) (u : Vec2ℤ) (k Ri Rf : Vec2ℝ)
  (hint : ∀ a b : Fin 2, ∃ z : ℤ, ((iMat T)ᵀ * A * iMat T) a b = z) : let Δv := iMat T *ᵥ iVec u
  let θ_fwd := -((V *ᵥ Δv) ⬝ᵥ k) + pi * (Δv ⬝ᵥ (matSym A *ᵥ Δv)) +
    (2 * pi) * (Rf ⬝ᵥ (matAsym A *ᵥ Ri)) + (2 * pi) * (Δv ⬝ᵥ (matAsym A *ᵥ (Rf + Ri)))
  let θ_rev := -((V *ᵥ (-Δv)) ⬝ᵥ k) + pi * ((-Δv) ⬝ᵥ (matSym A *ᵥ (-Δv))) +
    (2 * pi) * (Ri ⬝ᵥ (matAsym A *ᵥ Rf)) + (2 * pi) * ((-Δv) ⬝ᵥ (matAsym A *ᵥ (Ri + Rf)))
  (∃ z : ℤ, Δv ⬝ᵥ (matSym A *ᵥ Δv) = z) ∧
    exp (I * (θ_rev : ℂ)) = star (exp (I * (θ_fwd : ℂ))) := by
  intro Δv θ_fwd θ_rev; obtain ⟨z, hz⟩ := iVec_dot_int u _ (tat_mulVec_int hint u)
  have hz' : Δv ⬝ᵥ (matSym A *ᵥ Δv) = (z : ℝ) := by rw [show Δv ⬝ᵥ (matSym A *ᵥ Δv) = iVec u ⬝ᵥ
    (((iMat T)ᵀ * Aᵀ * iMat T) *ᵥ iVec u) by dsimp only [Δv]; simp [dotProduct, Matrix.mulVec,
    Matrix.mul_apply, sum_univ_two, matSym]; ring, hz]
  refine ⟨⟨z, hz'⟩, ?_⟩; rw [show θ_rev = -θ_fwd + (2 * pi) * (z : ℝ) by
    dsimp only [θ_fwd, θ_rev]; rw [← hz']; simp [dotProduct, Matrix.mulVec, sum_univ_two, matSym,
      matAsym]; ring, exp_add_two_pi_int, RCLike.star_def, ← exp_conj]; simp
end Papers.arxiv_2410_11909
