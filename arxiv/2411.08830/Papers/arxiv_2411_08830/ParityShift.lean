module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Homogeneous quadratic
   Lie super algebras", arXiv:2411.08830, https://arxiv.org/abs/2411.08830. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08830.Basic
public import PaperLib.LinearAlgebra.Graded.Shift

/-!
# Parity Shift, $\delta$-Coadjoint Representation, and Generalized Semi-Direct Products

Formalizes Sections 1.1 and 1.2 of *Homogeneous quadratic Lie super algebras*
(`arXiv:2411.08830v1`) under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

- Proposition 1.1 (`propiedades de P`): the parity-shift functor `parityShift`
  ($\mathbf{P}_\delta$) and underlying module equivalence `parityShiftHom` ($P_\delta$),
  involution `parityShift_parityShift`, internal Hom invariance `parityShift_hom_left` and
  `parityShift_hom_right`, bilinear Hom invariance `parityShift_bilinHomGrading`, dual
  invariance `parityShift_dualGrading`, and Remark 1.2 (`RMK`) shift-degree identities over
  arbitrary commutative semirings/rings without finite-dimensionality assumptions.
- Proposition 1.3 (`prop delta coadjunta`): the $\delta$-coadjoint representation
  `coadjointRepDelta` ($\mathrm{ad}_\delta^*$) on `Module.Dual R L` graded by
  `dualGrading (parityShift δ ℒ)`, its homogeneous formulas, intertwining
  `coadjointRepDelta_comp_parityShiftHom` with `coadjointRep`, homogeneity, and superbracket
  representation law `coadjointRepDelta_bracket` over arbitrary commutative rings.
- The graded direct-sum product `sumGrading`, compatibility predicate `IsGenSemiDirectCompat`,
  generalized semi-direct bracket `genSemiDirectBracket`, and induced Lie superalgebra structure
  `genSemiDirectLieSuperalgebra` without any `Invertible 2` hypothesis.

## Main declarations

- `Papers.arxiv_2411_08830.parityShift`, `Papers.arxiv_2411_08830.parityShiftHom`,
  `Papers.arxiv_2411_08830.bilinHomGrading`.
- `Papers.arxiv_2411_08830.parityShift_parityShift`,
  `Papers.arxiv_2411_08830.parityShift_hom_left`,
  `Papers.arxiv_2411_08830.parityShift_hom_right`,
  `Papers.arxiv_2411_08830.parityShift_bilinHomGrading`,
  `Papers.arxiv_2411_08830.parityShift_dualGrading`.
- `Papers.arxiv_2411_08830.coadjointRepDelta`,
  `Papers.arxiv_2411_08830.coadjointRepDelta_apply_of_mem`,
  `Papers.arxiv_2411_08830.coadjointRepDelta_comp_parityShiftHom`,
  `Papers.arxiv_2411_08830.coadjointRepDelta_bracket`.
- `Papers.arxiv_2411_08830.sumGrading`,
  `Papers.arxiv_2411_08830.IsGenSemiDirectCompat`,
  `Papers.arxiv_2411_08830.genSemiDirectBracket`,
  `Papers.arxiv_2411_08830.genSemiDirectLieSuperalgebra`.

## Source correspondence

- `main.tex` (`arXiv:2411.08830v1`, §1.1–1.2, lines 319–473).
-/

public section

namespace Papers.arxiv_2411_08830

open Superalgebra LieSuperalgebra TauCeti.LinearMap TauCeti.Graded

private lemma zmod2_add_self (i : ZMod 2) : i + i = 0 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;>
    rcases eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma smul_units_mem {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    {S : Submodule R L} (u : ℤˣ) {a : L} (ha : a ∈ S) : u • a ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using ha
  · simpa using neg_mem ha

/-! ### Parity shift functor $\mathbf{P}_\delta$ and graded Hom calculus -/

section ParityShiftBasic

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The parity-shift `ZMod 2`-grading `P_δ(ℳ)` whose degree-`p` piece is `ℳ (p + δ)`. -/
@[expose, nolint defsWithUnderscore] def parityShift (δ : ZMod 2) (ℳ : ZMod 2 → Submodule R M) :
    ZMod 2 → Submodule R M :=
  TauCeti.Graded.shift ℳ δ

theorem parityShift_def (δ : ZMod 2) (ℳ : ZMod 2 → Submodule R M) :
    parityShift δ ℳ = TauCeti.Graded.shift ℳ δ := by rfl

@[simp, grind =] theorem parityShift_apply (δ : ZMod 2) (ℳ : ZMod 2 → Submodule R M)
    (p : ZMod 2) : parityShift δ ℳ p = ℳ (p + δ) :=
  TauCeti.Graded.shift_apply ℳ δ p

@[simp, grind =] theorem parityShift_zero (ℳ : ZMod 2 → Submodule R M) :
    parityShift 0 ℳ = ℳ :=
  TauCeti.Graded.shift_zero ℳ

/-- Canonical direct-sum decomposition on the parity-shifted superspace `parityShift δ ℳ`. -/
@[nolint defsWithUnderscore]
noncomputable instance instDecompositionParityShift (δ : ZMod 2) (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] : DirectSum.Decomposition (parityShift δ ℳ) :=
  TauCeti.Graded.decompositionShift ℳ δ

@[simp, grind =] theorem proj_parityShift_apply (δ : ZMod 2) (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (p : ZMod 2) (x : M) :
    proj (parityShift δ ℳ) p x = proj ℳ (p + δ) x := by
  let _ := TauCeti.Graded.decompositionShift ℳ δ
  rw [proj_apply, proj_apply]
  exact TauCeti.Graded.coe_decompose_shift ℳ δ x p

variable (R M)

/-- The canonical underlying `R`-linear equivalence `P_δ : M ≃ₗ[R] M` identifying a superspace
with its parity-shifted counterpart. -/
@[nolint defsWithUnderscore] def parityShiftHom : M ≃ₗ[R] M :=
  TauCeti.Graded.shiftEquiv R M

theorem parityShiftHom_def :
    parityShiftHom R M = TauCeti.Graded.shiftEquiv R M := by rfl

@[simp, grind =] theorem parityShiftHom_apply (x : M) : parityShiftHom R M x = x :=
  TauCeti.Graded.shiftEquiv_apply R M x

@[simp, grind =] theorem parityShiftHom_symm_apply (x : M) :
    (parityShiftHom R M).symm x = x :=
  TauCeti.Graded.shiftEquiv_symm_apply R M x

variable {R M}

/-- Viewed from `(M, ℳ)` to `(M, parityShift δ ℳ)`, `parityShiftHom R M` is homogeneous of degree
`δ`. -/
theorem isHomogeneous_parityShiftHom (δ : ZMod 2) (ℳ : ZMod 2 → Submodule R M) :
    IsHomogeneous (parityShiftHom R M).toLinearMap ℳ (parityShift δ ℳ) δ := by
  have h := TauCeti.LinearMap.isHomogeneous_shiftEquiv (R := R) (M := M) ℳ δ
  have hneg : -δ = δ := by rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide
  rwa [hneg] at h

/-- Viewed from `(M, parityShift δ ℳ)` to `(M, ℳ)`, `(parityShiftHom R M).symm` is homogeneous
of degree `δ`. -/
theorem isHomogeneous_parityShiftHom_symm (δ : ZMod 2) (ℳ : ZMod 2 → Submodule R M) :
    IsHomogeneous (parityShiftHom R M).symm.toLinearMap (parityShift δ ℳ) ℳ δ :=
  TauCeti.LinearMap.isHomogeneous_shiftEquiv_symm ℳ δ

/-- Parity shifting twice by the same `δ : ZMod 2` recovers the original grading. -/
theorem parityShift_parityShift (δ : ZMod 2) (ℳ : ZMod 2 → Submodule R M) :
    parityShift δ (parityShift δ ℳ) = ℳ := by
  rw [parityShift_def, parityShift_def, TauCeti.Graded.shift_shift, zmod2_add_self,
    TauCeti.Graded.shift_zero]

end ParityShiftBasic

section ParityShiftHomAndDual

variable {R U V W : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Shifting the Hom grading equals shifting the domain grading:
`P_δ(Hom(V, W)) = Hom(P_δ(V), W)`. -/
theorem parityShift_hom_left (δ : ZMod 2) (𝒱 : ZMod 2 → Submodule R V)
    (𝒲 : ZMod 2 → Submodule R W) :
    parityShift δ (homogeneousSubmodule (R := R) (S := R) 𝒱 𝒲) =
      homogeneousSubmodule (R := R) (S := R) (parityShift δ 𝒱) 𝒲 := by
  funext d
  rw [parityShift_apply, parityShift_def,
    TauCeti.LinearMap.homogeneousSubmodule_shift_source, zmod2_sub_eq_add]

/-- Shifting the Hom grading equals shifting the codomain grading:
`P_δ(Hom(V, W)) = Hom(V, P_δ(W))`. -/
theorem parityShift_hom_right (δ : ZMod 2) (𝒱 : ZMod 2 → Submodule R V)
    (𝒲 : ZMod 2 → Submodule R W) :
    parityShift δ (homogeneousSubmodule (R := R) (S := R) 𝒱 𝒲) =
      homogeneousSubmodule (R := R) (S := R) 𝒱 (parityShift δ 𝒲) := by
  funext d
  rw [parityShift_apply, parityShift_def,
    TauCeti.LinearMap.homogeneousSubmodule_shift_target]

/-- Evaluation identity `P_δ(T)(P_δ(v)) = T(v)` from Remark 1.2 (`RMK`). -/
theorem shift_hom_apply_shift (T : V →ₗ[R] W) (v : V) :
    (parityShiftHom R (V →ₗ[R] W) T) (parityShiftHom R V v) = T v := by
  rw [parityShiftHom_apply, parityShiftHom_apply]

/-- A linear map `T : V →ₗ[R] W` has degree `d` as a map `P_δ(V) → W` if and only if it has
degree `d + δ` as a map `V → W`. -/
theorem mem_hom_shifted_domain_iff {δ d : ZMod 2} {𝒱 : ZMod 2 → Submodule R V}
    {𝒲 : ZMod 2 → Submodule R W} {T : V →ₗ[R] W} :
    T ∈ homogeneousSubmodule (R := R) (S := R) (parityShift δ 𝒱) 𝒲 d ↔
      T ∈ homogeneousSubmodule (R := R) (S := R) 𝒱 𝒲 (d + δ) := by
  rw [← parityShift_hom_left, parityShift_apply]

/-- A linear map `T : V →ₗ[R] W` has degree `d` as a map `V → P_δ(W)` if and only if it has
degree `d + δ` as a map `V → W`. -/
theorem mem_hom_shifted_codomain_iff {δ d : ZMod 2} {𝒱 : ZMod 2 → Submodule R V}
    {𝒲 : ZMod 2 → Submodule R W} {T : V →ₗ[R] W} :
    T ∈ homogeneousSubmodule (R := R) (S := R) 𝒱 (parityShift δ 𝒲) d ↔
      T ∈ homogeneousSubmodule (R := R) (S := R) 𝒱 𝒲 (d + δ) := by
  rw [← parityShift_hom_right, parityShift_apply]

/-- Canonical `ZMod 2`-grading on `U →ₗ[R] V →ₗ[R] W` of homogeneous bilinear maps from
`U × V` to `W`. -/
@[expose, nolint defsWithUnderscore]
def bilinHomGrading (𝒰 : ZMod 2 → Submodule R U) (𝒱 : ZMod 2 → Submodule R V)
    (𝒲 : ZMod 2 → Submodule R W) : ZMod 2 → Submodule R (U →ₗ[R] V →ₗ[R] W) :=
  homogeneousSubmodule (R := R) (S := R) 𝒰 (homogeneousSubmodule (R := R) (S := R) 𝒱 𝒲)

theorem bilinHomGrading_def (𝒰 : ZMod 2 → Submodule R U) (𝒱 : ZMod 2 → Submodule R V)
    (𝒲 : ZMod 2 → Submodule R W) :
    bilinHomGrading 𝒰 𝒱 𝒲 =
      homogeneousSubmodule (R := R) (S := R) 𝒰
        (homogeneousSubmodule (R := R) (S := R) 𝒱 𝒲) := by
  rfl

@[simp, grind =] theorem mem_bilinHomGrading_iff {𝒰 : ZMod 2 → Submodule R U}
    {𝒱 : ZMod 2 → Submodule R V} {𝒲 : ZMod 2 → Submodule R W} {d : ZMod 2}
    {f : U →ₗ[R] V →ₗ[R] W} :
    f ∈ bilinHomGrading 𝒰 𝒱 𝒲 d ↔
      ∀ (i j : ZMod 2) (x : U) (y : V), x ∈ 𝒰 i → y ∈ 𝒱 j → f x y ∈ 𝒲 (i + j + d) := by
  rw [bilinHomGrading_def, mem_homogeneousSubmodule, isHomogeneous_def]
  constructor
  · intro hf i j x y hx hy
    have hfx := (mem_homogeneousSubmodule.mp (hf i x hx)).map_mem hy
    simpa only [add_assoc, add_comm j (i + d)] using by
      simpa only [add_left_comm, add_assoc] using hfx
  · intro hf i x hx
    rw [mem_homogeneousSubmodule, isHomogeneous_def]
    intro j y hy
    simpa only [add_left_comm, add_assoc] using hf i j x y hx hy

/-- Shifting the grading on bilinear maps equals shifting the target grading:
`P_δ(ℒ²(U; V; W)) = ℒ²(U; V; P_δ(W))`. -/
theorem parityShift_bilinHomGrading (δ : ZMod 2) (𝒰 : ZMod 2 → Submodule R U)
    (𝒱 : ZMod 2 → Submodule R V) (𝒲 : ZMod 2 → Submodule R W) :
    parityShift δ (bilinHomGrading 𝒰 𝒱 𝒲) = bilinHomGrading 𝒰 𝒱 (parityShift δ 𝒲) := by
  rw [bilinHomGrading_def, bilinHomGrading_def, parityShift_hom_right, parityShift_hom_right]

end ParityShiftHomAndDual

section ParityShiftDual

variable {R V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]

/-- Shifting the dual grading equals the dual grading of the shifted space:
`P_δ(V^*) = (P_δ(V))^*`. -/
theorem parityShift_dualGrading (δ : ZMod 2) (𝒱 : ZMod 2 → Submodule R V) :
    parityShift δ (dualGrading 𝒱) = dualGrading (parityShift δ 𝒱) := by
  rw [dualGrading_def, dualGrading_def, parityShift_hom_left]

end ParityShiftDual

/-! ### $\delta$-coadjoint representation $\mathrm{ad}_\delta^\ast$ -/

section CoadjointRepDelta

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The `δ`-coadjoint representation `ad_δ^* : L →ₗ[R] Dual R L →ₗ[R] Dual R L` on the
parity-shifted dual `(P_δ(L))^*`, agreeing with `coadjointRep` when `δ = 0`. -/
@[nolint defsWithUnderscore] noncomputable def coadjointRepDelta (δ : ZMod 2) :
    L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L :=
  LinearMap.mk₂ R
    (fun x θ ↦
      -(θ.comp (bracket ℒ (proj ℒ 0 x)) +
        (parityInvolution (dualGrading (parityShift δ ℒ)) θ).comp (bracket ℒ (proj ℒ 1 x))))
    (fun x₁ x₂ θ ↦ by
      ext y
      simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
      ring)
    (fun r x θ ↦ by
      ext y
      simp only [map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x θ₁ θ₂ ↦ by
      ext y
      simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
      ring)
    (fun r x θ ↦ by
      ext y
      simp only [map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring)

theorem coadjointRepDelta_def (δ : ZMod 2) :
    coadjointRepDelta ℒ δ =
      LinearMap.mk₂ R
        (fun x θ ↦
          -(θ.comp (bracket ℒ (proj ℒ 0 x)) +
            (parityInvolution (dualGrading (parityShift δ ℒ)) θ).comp
              (bracket ℒ (proj ℒ 1 x))))
        (fun _ _ _ ↦ by
          ext _; simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
          ring)
        (fun _ _ _ ↦ by
          ext _; simp only [map_smul, LinearMap.neg_apply, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
          ring)
        (fun _ _ _ ↦ by
          ext _; simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
          ring)
        (fun _ _ _ ↦ by
          ext _; simp only [map_smul, LinearMap.neg_apply, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
          ring) := by
  rfl

@[simp, grind =] theorem coadjointRepDelta_apply (δ : ZMod 2) (x : L) (θ : Module.Dual R L)
    (y : L) :
    coadjointRepDelta ℒ δ x θ y =
      -(θ (bracket ℒ (proj ℒ 0 x) y) +
        parityInvolution (dualGrading (parityShift δ ℒ)) θ (bracket ℒ (proj ℒ 1 x) y)) := by
  rfl

/-- Evaluation of `coadjointRepDelta ℒ δ x θ y` when `x ∈ ℒ i` and `θ ∈ (P_δ(L))^*_j`. -/
theorem coadjointRepDelta_apply_of_shifted_mem {δ i j : ZMod 2} {x : L} {θ : Module.Dual R L}
    (hx : x ∈ ℒ i) (hθ : θ ∈ dualGrading (parityShift δ ℒ) j) (y : L) :
    coadjointRepDelta ℒ δ x θ y = -(koszulSign i j • θ (bracket ℒ x y)) := by
  rw [coadjointRepDelta_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx (by decide), map_zero, LinearMap.zero_apply,
      map_zero, add_zero, koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne ℒ hx (by decide), proj_of_mem_same ℒ hx, map_zero, LinearMap.zero_apply,
      map_zero, zero_add]
    rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [parityInvolution_of_mem_zero (dualGrading (parityShift δ ℒ)) hθ,
        koszulSign_zero_right, one_smul]
    · rw [parityInvolution_of_mem_one (dualGrading (parityShift δ ℒ)) hθ,
        LinearMap.neg_apply, koszulSign_one_one, Units.neg_smul, one_smul]

/-- At `δ = 0`, `coadjointRepDelta ℒ 0` agrees with the ordinary coadjoint representation
`coadjointRep ℒ`. -/
@[simp] theorem coadjointRepDelta_zero : coadjointRepDelta ℒ 0 = coadjointRep ℒ := by
  refine linearMap_ext_of_mem ℒ fun i x hx ↦
    linearMap_ext_of_mem (dualGrading ℒ) fun j θ hθ ↦ LinearMap.ext fun y ↦ ?_
  have hθ' : θ ∈ dualGrading (parityShift 0 ℒ) j := by rwa [parityShift_zero]
  rw [coadjointRepDelta_apply_of_shifted_mem ℒ hx hθ' y, coadjointRep_apply_of_mem ℒ hx hθ y]

/-- Explicit `δ`-coadjoint evaluation formula
`ad_δ^*(x)(P_δ(f))(P_δ(y)) = -(-1)^((|f|+δ)|x|) f([x, y])` (equation `coadjunta`). -/
theorem coadjointRepDelta_apply_of_mem {δ i j : ZMod 2} {x : L} {f : Module.Dual R L}
    (hx : x ∈ ℒ i) (hf : f ∈ dualGrading ℒ j) (y : L) :
    coadjointRepDelta ℒ δ x (parityShiftHom R (Module.Dual R L) f) (parityShiftHom R L y) =
      -(koszulSign i (j + δ) • f (bracket ℒ x y)) := by
  have hf' : parityShiftHom R (Module.Dual R L) f ∈ dualGrading (parityShift δ ℒ) (j + δ) := by
    rw [parityShiftHom_apply, ← parityShift_dualGrading, parityShift_apply, add_assoc,
      zmod2_add_self, add_zero]
    exact hf
  rw [coadjointRepDelta_apply_of_shifted_mem ℒ hx hf', parityShiftHom_apply, parityShiftHom_apply]

/-- Intertwining relation `ad_δ^*(x) ∘ P_δ = (-1)^(δ |x|) P_δ ∘ ad^*(x)` for `x ∈ ℒ i`
(equation `relacion coadjuntas`). -/
theorem coadjointRepDelta_comp_parityShiftHom {δ i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    (coadjointRepDelta ℒ δ x).comp (parityShiftHom R (Module.Dual R L)).toLinearMap =
      koszulSign δ i •
        ((parityShiftHom R (Module.Dual R L)).toLinearMap.comp (coadjointRep ℒ x)) := by
  refine linearMap_ext_of_mem (dualGrading ℒ) fun j f hf ↦ LinearMap.ext fun y ↦ ?_
  have hy : parityShiftHom R L y = y := parityShiftHom_apply R L y
  have h1 := coadjointRepDelta_apply_of_mem ℒ hx hf y (δ := δ)
  rw [hy] at h1
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, units_smul_linearMap_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, h1, parityShiftHom_apply,
    LinearMap.smul_apply, coadjointRep_apply_of_mem ℒ hx hf y, koszulSign_add_right,
    koszulSign_comm δ i, smul_neg, smul_smul, mul_comm (koszulSign i j)]

/-- For `x ∈ ℒ i`, `coadjointRepDelta ℒ δ x` is homogeneous of degree `i` on
`(P_δ(L))^*`. -/
theorem isHomogeneous_coadjointRepDelta {δ i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    IsHomogeneous (coadjointRepDelta ℒ δ x)
      (dualGrading (parityShift δ ℒ)) (dualGrading (parityShift δ ℒ)) i := by
  rw [isHomogeneous_def]
  intro j θ hθ
  rw [mem_dualGrading_iff]
  intro y hy
  rw [coadjointRepDelta_apply_of_shifted_mem ℒ hx hθ y]
  rw [parityShift_apply] at hy
  have hmem : bracket ℒ x y ∈ parityShift δ ℒ (j + 1) := by
    rw [parityShift_apply]
    have hbr := bracket_mem_grading hx hy
    have hidx : i + (j + i + 1 + δ) = j + 1 + δ := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide
    rwa [hidx] at hbr
  have h0 : θ (bracket ℒ x y) = 0 := (mem_dualGrading_iff.mp hθ) (bracket ℒ x y) hmem
  rw [h0, smul_zero, neg_zero]

/-- `coadjointRepDelta ℒ δ` is a Lie superalgebra representation of `(L, ℒ)` on `(P_δ(L))^*`. -/
theorem coadjointRepDelta_bracket (δ : ZMod 2) {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    coadjointRepDelta ℒ δ (bracket ℒ x y) =
      supercommutator i j (coadjointRepDelta ℒ δ x) (coadjointRepDelta ℒ δ y) := by
  refine linearMap_ext_of_mem (dualGrading ℒ) fun k f hf ↦ LinearMap.ext fun z ↦ ?_
  have hshift : ∀ {p : ZMod 2} {a : L} (ha : a ∈ ℒ p) (g : Module.Dual R L),
      coadjointRepDelta ℒ δ a g = koszulSign δ p • coadjointRep ℒ a g := fun {p a} ha g ↦ by
    have h := LinearMap.congr_fun (coadjointRepDelta_comp_parityShiftHom ℒ ha (δ := δ)) g
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, parityShiftHom_apply,
      units_smul_linearMap_apply] using h
  rw [supercommutator_linearMap_apply, LinearMap.sub_apply, units_smul_linearMap_apply,
    hshift (bracket_mem_grading hx hy) f, hshift hy f, map_units_smul,
    hshift hx (coadjointRep ℒ y f), hshift hx f, map_units_smul, hshift hy (coadjointRep ℒ x f),
    coadjointRep_bracket ℒ hx hy, supercommutator_linearMap_apply]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_smul,
    koszulSign_add_right]
  rw [mul_comm (koszulSign δ i) (koszulSign δ j),
    mul_comm (koszulSign δ j * koszulSign δ i) (koszulSign i j)]

end CoadjointRepDelta

/-! ### Graded direct-sum product and generalized semi-direct product -/

section SumGrading

variable {R A H : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid H] [Module R H]

/-- The graded direct-sum product `(𝒜 ⊕ ℋ)_i = 𝒜_i × ℋ_i` on `A × H`. -/
@[expose, nolint defsWithUnderscore]
def sumGrading (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
    (i : ZMod 2) : Submodule R (A × H) :=
  (𝒜 i).prod (ℋ i)

theorem sumGrading_def (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
    (i : ZMod 2) : sumGrading 𝒜 ℋ i = (𝒜 i).prod (ℋ i) := by rfl

@[simp, grind =] theorem mem_sumGrading_iff {𝒜 : ZMod 2 → Submodule R A}
    {ℋ : ZMod 2 → Submodule R H} {i : ZMod 2} {z : A × H} :
    z ∈ sumGrading 𝒜 ℋ i ↔ z.1 ∈ 𝒜 i ∧ z.2 ∈ ℋ i :=
  Iff.rfl

/-- Canonical direct-sum decomposition of `A × H` along `sumGrading 𝒜 ℋ`. -/
@[nolint defsWithUnderscore]
instance instDecompositionSumGrading (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ] :
    DirectSum.Decomposition (sumGrading 𝒜 ℋ) :=
  let p (i : ZMod 2) : (A × H) →ₗ[R] ↥(sumGrading 𝒜 ℋ i) :=
    ((proj 𝒜 i).prodMap (proj ℋ i)).codRestrict (sumGrading 𝒜 ℋ i) fun z ↦
      ⟨proj_mem 𝒜 i z.1, proj_mem ℋ i z.2⟩
  DirectSum.Decomposition.ofLinearMap (sumGrading 𝒜 ℋ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(sumGrading 𝒜 ℋ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(sumGrading 𝒜 ℋ i)) 1).comp (p 1))
    (LinearMap.ext fun z ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact Prod.ext (proj_zero_add_proj_one 𝒜 z.1) (proj_zero_add_proj_one ℋ z.2))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy := mem_sumGrading_iff.mp y.2
        have h0 : p 0 (y : A × H) = y := Subtype.ext <| Prod.ext
          (proj_of_mem_same 𝒜 hy.1) (proj_of_mem_same ℋ hy.2)
        have h1 : p 1 (y : A × H) = 0 := Subtype.ext <| Prod.ext
          (proj_of_mem_ne 𝒜 hy.1 (by decide)) (proj_of_mem_ne ℋ hy.2 (by decide))
        rw [h0, h1, map_zero, add_zero]
      · have hy := mem_sumGrading_iff.mp y.2
        have h0 : p 0 (y : A × H) = 0 := Subtype.ext <| Prod.ext
          (proj_of_mem_ne 𝒜 hy.1 (by decide)) (proj_of_mem_ne ℋ hy.2 (by decide))
        have h1 : p 1 (y : A × H) = y := Subtype.ext <| Prod.ext
          (proj_of_mem_same 𝒜 hy.1) (proj_of_mem_same ℋ hy.2)
        rw [h0, h1, map_zero, zero_add])

@[simp, grind =] theorem proj_sumGrading_apply (𝒜 : ZMod 2 → Submodule R A)
    (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ]
    (i : ZMod 2) (z : A × H) :
    proj (sumGrading 𝒜 ℋ) i z = (proj 𝒜 i z.1, proj ℋ i z.2) := by
  have hz : (proj 𝒜 0 z.1, proj ℋ 0 z.2) + (proj 𝒜 1 z.1, proj ℋ 1 z.2) = z :=
    Prod.ext (proj_zero_add_proj_one 𝒜 z.1) (proj_zero_add_proj_one ℋ z.2)
  have h0 : (proj 𝒜 0 z.1, proj ℋ 0 z.2) ∈ sumGrading 𝒜 ℋ 0 :=
    ⟨proj_mem 𝒜 0 z.1, proj_mem ℋ 0 z.2⟩
  have h1 : (proj 𝒜 1 z.1, proj ℋ 1 z.2) ∈ sumGrading 𝒜 ℋ 1 :=
    ⟨proj_mem 𝒜 1 z.1, proj_mem ℋ 1 z.2⟩
  conv_lhs => rw [← hz]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

end SumGrading

section GenSemiDirect

variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup H] [Module R H]
variable (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ]
variable [LieSuperalgebra R 𝒜] [LieSuperalgebra R ℋ]

/-- Compatibility conditions for `(Θ, Λ)` to define the generalized semi-direct product of
`(H, ℋ)` by `(A, 𝒜)`: `Θ` is an even linear map into `Der(ℋ)`, `Λ` is even and super
skew-symmetric, and `(Θ, Λ)` satisfy equations `semidirect 1` and `semidirect 2`. -/
@[nolint defsWithUnderscore]
def IsGenSemiDirectCompat (Θ : A →ₗ[R] H →ₗ[R] H) (Λ : A →ₗ[R] A →ₗ[R] H) : Prop :=
  (∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i → IsLieSuperderivation ℋ i (Θ x)) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → Λ x y ∈ ℋ (i + j)) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → Λ x y = -(koszulSign i j • Λ y x)) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    supercommutator i j (Θ x) (Θ y) - Θ (bracket 𝒜 x y) = bracket ℋ (Λ x y)) ∧
  (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    koszulSign i k • (Θ x (Λ y z) + Λ x (bracket 𝒜 y z)) +
      koszulSign j i • (Θ y (Λ z x) + Λ y (bracket 𝒜 z x)) +
      koszulSign k j • (Θ z (Λ x y) + Λ z (bracket 𝒜 x y)) = 0)

theorem isGenSemiDirectCompat_def (Θ : A →ₗ[R] H →ₗ[R] H) (Λ : A →ₗ[R] A →ₗ[R] H) :
    IsGenSemiDirectCompat 𝒜 ℋ Θ Λ =
      ((∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i → IsLieSuperderivation ℋ i (Θ x)) ∧
       (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → Λ x y ∈ ℋ (i + j)) ∧
       (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → Λ x y = -(koszulSign i j • Λ y x)) ∧
       (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
         supercommutator i j (Θ x) (Θ y) - Θ (bracket 𝒜 x y) = bracket ℋ (Λ x y)) ∧
       (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
         koszulSign i k • (Θ x (Λ y z) + Λ x (bracket 𝒜 y z)) +
           koszulSign j i • (Θ y (Λ z x) + Λ y (bracket 𝒜 z x)) +
           koszulSign k j • (Θ z (Λ x y) + Λ z (bracket 𝒜 x y)) = 0)) := by
  rfl

@[simp, grind =] theorem isGenSemiDirectCompat_iff {Θ : A →ₗ[R] H →ₗ[R] H}
    {Λ : A →ₗ[R] A →ₗ[R] H} :
    IsGenSemiDirectCompat 𝒜 ℋ Θ Λ ↔
      (∀ (i : ZMod 2) (x : A), x ∈ 𝒜 i → IsLieSuperderivation ℋ i (Θ x)) ∧
      (∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j → Λ x y ∈ ℋ (i + j)) ∧
      (∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j → Λ x y = -(koszulSign i j • Λ y x)) ∧
      (∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
        supercommutator i j (Θ x) (Θ y) - Θ (bracket 𝒜 x y) = bracket ℋ (Λ x y)) ∧
      (∀ (i j k : ZMod 2) (x y z : A), x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
        koszulSign i k • (Θ x (Λ y z) + Λ x (bracket 𝒜 y z)) +
          koszulSign j i • (Θ y (Λ z x) + Λ y (bracket 𝒜 z x)) +
          koszulSign k j • (Θ z (Λ x y) + Λ z (bracket 𝒜 x y)) = 0) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨fun _ _ hx ↦ h1 hx, fun _ _ _ _ hx hy ↦ h2 hx hy, fun _ _ _ _ hx hy ↦ h3 hx hy,
     fun _ _ _ _ hx hy ↦ h4 hx hy, fun _ _ _ _ _ _ hx hy hz ↦ h5 hx hy hz⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨fun _ _ hx ↦ h1 _ _ hx, fun _ _ _ _ hx hy ↦ h2 _ _ _ _ hx hy,
     fun _ _ _ _ hx hy ↦ h3 _ _ _ _ hx hy, fun _ _ _ _ hx hy ↦ h4 _ _ _ _ hx hy,
     fun _ _ _ _ _ _ hx hy hz ↦ h5 _ _ _ _ _ _ hx hy hz⟩⟩

/-- The zero pair `(0, 0)` always satisfies `IsGenSemiDirectCompat`. -/
theorem isGenSemiDirectCompat_zero :
    IsGenSemiDirectCompat 𝒜 ℋ (0 : A →ₗ[R] H →ₗ[R] H) (0 : A →ₗ[R] A →ₗ[R] H) := by
  refine ⟨fun i _ _ ↦ isLieSuperderivation_zero ℋ i, fun i j _ _ _ _ ↦ zero_mem _,
    fun i j _ _ _ _ ↦ by simp, fun i j _ _ _ _ ↦ by simp, fun i j k _ _ _ _ _ _ ↦ by simp⟩

variable {𝒜 ℋ}

theorem IsGenSemiDirectCompat.isLieSuperderivation {Θ : A →ₗ[R] H →ₗ[R] H}
    {Λ : A →ₗ[R] A →ₗ[R] H} (h : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i : ZMod 2} {x : A}
    (hx : x ∈ 𝒜 i) : IsLieSuperderivation ℋ i (Θ x) :=
  h.1 hx

theorem IsGenSemiDirectCompat.theta_map_mem {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (h : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {x : A} {u : H}
    (hx : x ∈ 𝒜 i) (hu : u ∈ ℋ j) : Θ x u ∈ ℋ (i + j) := by
  rw [add_comm i j]
  exact (h.1 hx).map_mem hu

theorem IsGenSemiDirectCompat.theta_leibniz {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (h : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {x : A} {u : H}
    (hx : x ∈ 𝒜 i) (hu : u ∈ ℋ j) (v : H) :
    Θ x (bracket ℋ u v) = bracket ℋ (Θ x u) v + koszulSign i j • bracket ℋ u (Θ x v) :=
  (h.1 hx).leibniz hu v

theorem IsGenSemiDirectCompat.lambda_mem {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (h : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : Λ x y ∈ ℋ (i + j) :=
  h.2.1 hx hy

theorem IsGenSemiDirectCompat.lambda_skew {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (h : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : Λ x y = -(koszulSign i j • Λ y x) :=
  h.2.2.1 hx hy

theorem IsGenSemiDirectCompat.supercommutator_sub_theta {Θ : A →ₗ[R] H →ₗ[R] H}
    {Λ : A →ₗ[R] A →ₗ[R] H} (h : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    supercommutator i j (Θ x) (Θ y) - Θ (bracket 𝒜 x y) = bracket ℋ (Λ x y) :=
  h.2.2.2.1 hx hy

theorem IsGenSemiDirectCompat.cyclic {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (h : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign i k • (Θ x (Λ y z) + Λ x (bracket 𝒜 y z)) +
      koszulSign j i • (Θ y (Λ z x) + Λ y (bracket 𝒜 z x)) +
      koszulSign k j • (Θ z (Λ x y) + Λ z (bracket 𝒜 x y)) = 0 :=
  h.2.2.2.2 hx hy hz

variable (𝒜 ℋ)

/-- The bilinear bracket on `A × H` defined by `(Θ, Λ)` (equation `semidirect 3`). -/
@[nolint defsWithUnderscore]
def genSemiDirectBracket (Θ : A →ₗ[R] H →ₗ[R] H) (Λ : A →ₗ[R] A →ₗ[R] H) :
    (A × H) →ₗ[R] (A × H) →ₗ[R] (A × H) :=
  LinearMap.mk₂ R
    (fun z₁ z₂ ↦
      (bracket 𝒜 z₁.1 z₂.1,
        Θ z₁.1 z₂.2 -
          (Θ (proj 𝒜 0 z₂.1) z₁.2 + Θ (proj 𝒜 1 z₂.1) (parityInvolution ℋ z₁.2)) +
          Λ z₁.1 z₂.1 + bracket ℋ z₁.2 z₂.2))
    (fun z₁ z₂ w ↦ Prod.ext
      (by simp only [Prod.fst_add, map_add, LinearMap.add_apply])
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun r z w ↦ Prod.ext
      (by simp only [Prod.smul_fst, map_smul, LinearMap.smul_apply])
      (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add,
        smul_sub]))
    (fun z w₁ w₂ ↦ Prod.ext
      (by simp only [Prod.fst_add, map_add])
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun r z w ↦ Prod.ext
      (by simp only [Prod.smul_fst, map_smul])
      (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add,
        smul_sub]))

theorem genSemiDirectBracket_def (Θ : A →ₗ[R] H →ₗ[R] H) (Λ : A →ₗ[R] A →ₗ[R] H) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ =
      LinearMap.mk₂ R
        (fun z₁ z₂ ↦
          (bracket 𝒜 z₁.1 z₂.1,
            Θ z₁.1 z₂.2 -
              (Θ (proj 𝒜 0 z₂.1) z₁.2 + Θ (proj 𝒜 1 z₂.1) (parityInvolution ℋ z₁.2)) +
              Λ z₁.1 z₂.1 + bracket ℋ z₁.2 z₂.2))
        (fun _ _ _ ↦ Prod.ext (by simp only [Prod.fst_add, map_add, LinearMap.add_apply])
          (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
        (fun _ _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, map_smul, LinearMap.smul_apply])
          (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add,
            smul_sub]))
        (fun _ _ _ ↦ Prod.ext (by simp only [Prod.fst_add, map_add])
          (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
        (fun _ _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, map_smul])
          (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add,
            smul_sub])) := by
  rfl

@[simp, grind =] theorem genSemiDirectBracket_apply (Θ : A →ₗ[R] H →ₗ[R] H)
    (Λ : A →ₗ[R] A →ₗ[R] H) (z₁ z₂ : A × H) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ z₂ =
      (bracket 𝒜 z₁.1 z₂.1,
        Θ z₁.1 z₂.2 -
          (Θ (proj 𝒜 0 z₂.1) z₁.2 + Θ (proj 𝒜 1 z₂.1) (parityInvolution ℋ z₁.2)) +
          Λ z₁.1 z₂.1 + bracket ℋ z₁.2 z₂.2) := by
  rfl

/-- Homogeneous evaluation of `genSemiDirectBracket` (equation `semidirect 3`). -/
theorem genSemiDirectBracket_apply_of_mem {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    {i j : ZMod 2} {x y : A} {u v : H} (hu : u ∈ ℋ i) (hy : y ∈ 𝒜 j) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ (x, u) (y, v) =
      (bracket 𝒜 x y, Θ x v - koszulSign i j • Θ y u + Λ x y + bracket ℋ u v) := by
  rw [genSemiDirectBracket_apply]
  refine Prod.ext rfl ?_
  dsimp only
  congr 3
  rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [proj_of_mem_same 𝒜 hy, proj_of_mem_ne 𝒜 hy (by decide), map_zero, LinearMap.zero_apply,
      add_zero, koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne 𝒜 hy (by decide), proj_of_mem_same 𝒜 hy, map_zero, LinearMap.zero_apply,
      zero_add]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [parityInvolution_of_mem_zero ℋ hu, koszulSign_zero_left, one_smul]
    · rw [parityInvolution_of_mem_one ℋ hu, map_neg, koszulSign_one_one, Units.neg_smul,
        one_smul]

variable {𝒜 ℋ}

private lemma genSemiDirect_mem_grading {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {z₁ z₂ : A × H}
    (hz₁ : z₁ ∈ sumGrading 𝒜 ℋ i) (hz₂ : z₂ ∈ sumGrading 𝒜 ℋ j) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ z₂ ∈ sumGrading 𝒜 ℋ (i + j) := by
  rcases z₁ with ⟨x, u⟩
  rcases z₂ with ⟨y, v⟩
  rcases mem_sumGrading_iff.mp hz₁ with ⟨hx, hu⟩
  rcases mem_sumGrading_iff.mp hz₂ with ⟨hy, hv⟩
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ hu hy, mem_sumGrading_iff]
  refine ⟨bracket_mem_grading hx hy, add_mem (add_mem (sub_mem ?_ ?_) ?_) ?_⟩
  · exact hcompat.theta_map_mem hx hv
  · exact smul_units_mem (koszulSign i j) (add_comm j i ▸ hcompat.theta_map_mem hy hu)
  · exact hcompat.lambda_mem hx hy
  · exact bracket_mem_grading hu hv

private lemma genSemiDirect_skew {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {z₁ z₂ : A × H}
    (hz₁ : z₁ ∈ sumGrading 𝒜 ℋ i) (hz₂ : z₂ ∈ sumGrading 𝒜 ℋ j) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ z₂ =
      -(koszulSign i j • genSemiDirectBracket 𝒜 ℋ Θ Λ z₂ z₁) := by
  rcases z₁ with ⟨x, u⟩
  rcases z₂ with ⟨y, v⟩
  rcases mem_sumGrading_iff.mp hz₁ with ⟨hx, hu⟩
  rcases mem_sumGrading_iff.mp hz₂ with ⟨hy, hv⟩
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ hu hy, genSemiDirectBracket_apply_of_mem 𝒜 ℋ hv hx]
  refine Prod.ext (bracket_skew hx hy) ?_
  change Θ x v - koszulSign i j • Θ y u + Λ x y + bracket ℋ u v =
    -(koszulSign i j • (Θ y u - koszulSign j i • Θ x v + Λ y x + bracket ℋ v u))
  simp only [smul_add, smul_sub, smul_smul, koszulSign_comm j i, koszulSign_mul_self, one_smul]
  rw [hcompat.lambda_skew hx hy, bracket_skew hu hv]
  abel

private lemma genSemiDirect_jacobi_cycle {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j k : ZMod 2} {z₁ z₂ z₃ : A × H}
    (hz₁ : z₁ ∈ sumGrading 𝒜 ℋ i) (hz₂ : z₂ ∈ sumGrading 𝒜 ℋ j)
    (hz₃ : z₃ ∈ sumGrading 𝒜 ℋ k)
    (hJ : genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₂ z₃) =
      genSemiDirectBracket 𝒜 ℋ Θ Λ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ z₂) z₃ +
        koszulSign i j •
          genSemiDirectBracket 𝒜 ℋ Θ Λ z₂ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ z₃)) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ z₂ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₃ z₁) =
      genSemiDirectBracket 𝒜 ℋ Θ Λ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₂ z₃) z₁ +
        koszulSign j k •
          genSemiDirectBracket 𝒜 ℋ Θ Λ z₃ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₂ z₁) := by
  let br := genSemiDirectBracket 𝒜 ℋ Θ Λ
  have h1 : br z₁ (br z₂ z₃) =
      -(koszulSign i (j + k) • br (br z₂ z₃) z₁) :=
    genSemiDirect_skew hcompat hz₁ (genSemiDirect_mem_grading hcompat hz₂ hz₃)
  have h2 : br (br z₁ z₂) z₃ =
      (koszulSign (i + j) k * koszulSign i j) • br z₃ (br z₂ z₁) := by
    rw [genSemiDirect_skew hcompat hz₁ hz₂, map_neg, LinearMap.neg_apply,
      map_units_smul, units_smul_linearMap_apply,
      genSemiDirect_skew hcompat (genSemiDirect_mem_grading hcompat hz₂ hz₁) hz₃,
      smul_neg, neg_neg, smul_smul, add_comm j i, mul_comm (koszulSign i j)]
  have h3 : koszulSign i j • br z₂ (br z₁ z₃) =
      -((koszulSign i j * koszulSign i k) • br z₂ (br z₃ z₁)) := by
    rw [genSemiDirect_skew hcompat hz₁ hz₃, map_neg, map_units_smul, smul_neg, smul_smul]
  change br z₁ (br z₂ z₃) = br (br z₁ z₂) z₃ + koszulSign i j • br z₂ (br z₁ z₃) at hJ
  rw [h1, h2, h3] at hJ
  have hs := congrArg (fun w ↦ -(koszulSign i j * koszulSign i k) • w) hJ
  simp only [smul_add, smul_neg, smul_smul] at hs
  have ha : -(koszulSign i j * koszulSign i k) * koszulSign i (j + k) = -1 := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
  have hb : -(koszulSign i j * koszulSign i k) * (koszulSign (i + j) k * koszulSign i j) =
      -koszulSign j k := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
  have hc : -(koszulSign i j * koszulSign i k) * (koszulSign i j * koszulSign i k) = -1 := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
  simp only [ha, hb, hc, Units.neg_smul, one_smul, neg_neg] at hs
  change br (br z₂ z₃) z₁ = -(koszulSign j k • br z₃ (br z₂ z₁)) + br z₂ (br z₃ z₁) at hs
  change br z₂ (br z₃ z₁) = br (br z₂ z₃) z₁ + koszulSign j k • br z₃ (br z₂ z₁)
  rw [hs]
  abel

private lemma genSemiDirect_jacobi_aaa {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H))
        (genSemiDirectBracket 𝒜 ℋ Θ Λ (y, (0 : H)) (z, (0 : H))) =
      genSemiDirectBracket 𝒜 ℋ Θ Λ
          (genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H)) (y, (0 : H))) (z, (0 : H)) +
        koszulSign i j •
          genSemiDirectBracket 𝒜 ℋ Θ Λ (y, (0 : H))
            (genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H)) (z, (0 : H))) := by
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) hz,
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) hy,
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) hz]
  simp only [map_zero, smul_zero, sub_zero, add_zero, zero_add]
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (bracket_mem_grading hy hz),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (hcompat.lambda_mem hx hy) hz,
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (bracket_mem_grading hx hz)]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero, smul_zero, zero_sub]
  refine Prod.ext (bracket_jacobi z hx hy) ?_
  change Θ x (Λ y z) + Λ x (bracket 𝒜 y z) =
    -(koszulSign (i + j) k • Θ z (Λ x y)) + Λ (bracket 𝒜 x y) z +
      koszulSign i j • (Θ y (Λ x z) + Λ y (bracket 𝒜 x z))
  have hcyc := congrArg (fun w ↦ koszulSign i k • w) (hcompat.cyclic hx hy hz)
  simp only [smul_add, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hcyc
  have h1 : (koszulSign i k * koszulSign j i) • Θ y (Λ z x) +
      (koszulSign i k * koszulSign j i) • Λ y (bracket 𝒜 z x) =
      -(koszulSign i j • (Θ y (Λ x z) + Λ y (bracket 𝒜 x z))) := by
    rw [hcompat.lambda_skew hx hz, bracket_skew hx hz, map_neg, map_neg,
      map_units_smul, map_units_smul, smul_add, smul_neg, smul_neg, neg_add,
      smul_smul, smul_smul, neg_neg, neg_neg, koszulSign_comm j i,
      mul_comm (koszulSign i k) (koszulSign i j)]
  have h2 : (koszulSign i k * koszulSign k j) • Θ z (Λ x y) +
      (koszulSign i k * koszulSign k j) • Λ z (bracket 𝒜 x y) =
      koszulSign (i + j) k • Θ z (Λ x y) - Λ (bracket 𝒜 x y) z := by
    rw [hcompat.lambda_skew (bracket_mem_grading hx hy) hz, sub_neg_eq_add,
      koszulSign_comm k j, ← koszulSign_add_left]
  rw [h1, h2] at hcyc
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hcyc]; abel)

private lemma genSemiDirect_jacobi_aah {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {x y : A} {w : H}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H))
        (genSemiDirectBracket 𝒜 ℋ Θ Λ (y, (0 : H)) ((0 : A), w)) =
      genSemiDirectBracket 𝒜 ℋ Θ Λ
          (genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H)) (y, (0 : H))) ((0 : A), w) +
        koszulSign i j •
          genSemiDirectBracket 𝒜 ℋ Θ Λ (y, (0 : H))
            (genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H)) ((0 : A), w)) := by
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) hy,
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (zero_mem (𝒜 0))]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, smul_zero]
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (hcompat.lambda_mem hx hy) (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (zero_mem (𝒜 0))]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero, smul_zero]
  refine Prod.ext (by simp) ?_
  have hsc := LinearMap.congr_fun (hcompat.supercommutator_sub_theta hx hy) w
  rw [LinearMap.sub_apply, supercommutator_linearMap_apply] at hsc
  change Θ x (Θ y w) = Θ (bracket 𝒜 x y) w + bracket ℋ (Λ x y) w +
    koszulSign i j • Θ y (Θ x w)
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hsc]; abel)

private lemma genSemiDirect_jacobi_ahh {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j : ZMod 2} {x : A} {v w : H}
    (hx : x ∈ 𝒜 i) (hv : v ∈ ℋ j) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H))
        (genSemiDirectBracket 𝒜 ℋ Θ Λ ((0 : A), v) ((0 : A), w)) =
      genSemiDirectBracket 𝒜 ℋ Θ Λ
          (genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H)) ((0 : A), v)) ((0 : A), w) +
        koszulSign i j •
          genSemiDirectBracket 𝒜 ℋ Θ Λ ((0 : A), v)
            (genSemiDirectBracket 𝒜 ℋ Θ Λ (x, (0 : H)) ((0 : A), w)) := by
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ hv (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (zero_mem (𝒜 0))]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, smul_zero]
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ (zero_mem (ℋ 0)) (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (hcompat.theta_map_mem hx hv) (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ hv (zero_mem (𝒜 0))]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, smul_zero]
  refine Prod.ext (by simp) (hcompat.theta_leibniz hx hv w)

private lemma genSemiDirect_jacobi_hhh {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    {i j : ZMod 2} {u v : H} (w : H) (hu : u ∈ ℋ i) (hv : v ∈ ℋ j) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ ((0 : A), u)
        (genSemiDirectBracket 𝒜 ℋ Θ Λ ((0 : A), v) ((0 : A), w)) =
      genSemiDirectBracket 𝒜 ℋ Θ Λ
          (genSemiDirectBracket 𝒜 ℋ Θ Λ ((0 : A), u) ((0 : A), v)) ((0 : A), w) +
        koszulSign i j •
          genSemiDirectBracket 𝒜 ℋ Θ Λ ((0 : A), v)
            (genSemiDirectBracket 𝒜 ℋ Θ Λ ((0 : A), u) ((0 : A), w)) := by
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ hv (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ hu (zero_mem (𝒜 0))]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, smul_zero]
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ hu (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ hu (zero_mem (𝒜 0)),
    genSemiDirectBracket_apply_of_mem 𝒜 ℋ (bracket_mem_grading hu hv) (zero_mem (𝒜 0))]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, smul_zero]
  rw [genSemiDirectBracket_apply_of_mem 𝒜 ℋ hv (zero_mem (𝒜 0))]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, smul_zero]
  refine Prod.ext (by simp) (bracket_jacobi w hu hv)

private lemma genSemiDirect_jacobi_hom {Θ : A →ₗ[R] H →ₗ[R] H} {Λ : A →ₗ[R] A →ₗ[R] H}
    (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) {i j k : ZMod 2} {z₁ z₂ z₃ : A × H}
    (hz₁ : z₁ ∈ sumGrading 𝒜 ℋ i) (hz₂ : z₂ ∈ sumGrading 𝒜 ℋ j)
    (hz₃ : z₃ ∈ sumGrading 𝒜 ℋ k) :
    genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₂ z₃) =
      genSemiDirectBracket 𝒜 ℋ Θ Λ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ z₂) z₃ +
        koszulSign i j •
          genSemiDirectBracket 𝒜 ℋ Θ Λ z₂ (genSemiDirectBracket 𝒜 ℋ Θ Λ z₁ z₃) := by
  let br := genSemiDirectBracket 𝒜 ℋ Θ Λ
  have Jadd₁ : ∀ {a₁ a₂ b c : A × H},
      br a₁ (br b c) = br (br a₁ b) c + koszulSign i j • br b (br a₁ c) →
      br a₂ (br b c) = br (br a₂ b) c + koszulSign i j • br b (br a₂ c) →
      br (a₁ + a₂) (br b c) = br (br (a₁ + a₂) b) c + koszulSign i j • br b (br (a₁ + a₂) c) :=
    fun h₁ h₂ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]; abel
  have Jadd₂ : ∀ {a b₁ b₂ c : A × H},
      br a (br b₁ c) = br (br a b₁) c + koszulSign i j • br b₁ (br a c) →
      br a (br b₂ c) = br (br a b₂) c + koszulSign i j • br b₂ (br a c) →
      br a (br (b₁ + b₂) c) = br (br a (b₁ + b₂)) c + koszulSign i j • br (b₁ + b₂) (br a c) :=
    fun h₁ h₂ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]; abel
  have Jadd₃ : ∀ {a b c₁ c₂ : A × H},
      br a (br b c₁) = br (br a b) c₁ + koszulSign i j • br b (br a c₁) →
      br a (br b c₂) = br (br a b) c₂ + koszulSign i j • br b (br a c₂) →
      br a (br b (c₁ + c₂)) = br (br a b) (c₁ + c₂) + koszulSign i j • br b (br a (c₁ + c₂)) :=
    fun h₁ h₂ ↦ by
      simp only [map_add, smul_add, h₁, h₂]; abel
  rcases z₁ with ⟨x, u⟩
  rcases z₂ with ⟨y, v⟩
  rcases z₃ with ⟨z, w⟩
  rcases mem_sumGrading_iff.mp hz₁ with ⟨hx, hu⟩
  rcases mem_sumGrading_iff.mp hz₂ with ⟨hy, hv⟩
  rcases mem_sumGrading_iff.mp hz₃ with ⟨hz, hw⟩
  have hx0 : ((x, (0 : H)) : A × H) ∈ sumGrading 𝒜 ℋ i := ⟨hx, zero_mem _⟩
  have h0u : (((0 : A), u) : A × H) ∈ sumGrading 𝒜 ℋ i := ⟨zero_mem _, hu⟩
  have hy0 : ((y, (0 : H)) : A × H) ∈ sumGrading 𝒜 ℋ j := ⟨hy, zero_mem _⟩
  have h0v : (((0 : A), v) : A × H) ∈ sumGrading 𝒜 ℋ j := ⟨zero_mem _, hv⟩
  have hz0 : ((z, (0 : H)) : A × H) ∈ sumGrading 𝒜 ℋ k := ⟨hz, zero_mem _⟩
  have h0w : (((0 : A), w) : A × H) ∈ sumGrading 𝒜 ℋ k := ⟨zero_mem _, hw⟩
  have hsplit : ∀ (p : A) (q : H), (p, q) = (p, (0 : H)) + ((0 : A), q) := fun p q ↦
    Prod.ext (add_zero p).symm (zero_add q).symm
  have hAHA := genSemiDirect_jacobi_cycle hcompat hz0 hx0 h0v
    (genSemiDirect_jacobi_aah hcompat hz hx)
  have hHAA := genSemiDirect_jacobi_cycle hcompat hz0 h0u hy0
    (genSemiDirect_jacobi_cycle hcompat hy0 hz0 h0u
      (genSemiDirect_jacobi_aah hcompat hy hz))
  have hHAH := genSemiDirect_jacobi_cycle hcompat h0w h0u hy0
    (genSemiDirect_jacobi_cycle hcompat hy0 h0w h0u
      (genSemiDirect_jacobi_ahh hcompat hy hw))
  have hHHA := genSemiDirect_jacobi_cycle hcompat hz0 h0u h0v
    (genSemiDirect_jacobi_ahh hcompat hz hu)
  rw [hsplit x u, hsplit y v, hsplit z w]
  refine Jadd₁ (Jadd₂ (Jadd₃ ?_ ?_) (Jadd₃ ?_ ?_)) (Jadd₂ (Jadd₃ ?_ ?_) (Jadd₃ ?_ ?_))
  · exact genSemiDirect_jacobi_aaa hcompat hx hy hz
  · exact genSemiDirect_jacobi_aah hcompat hx hy
  · exact hAHA
  · exact genSemiDirect_jacobi_ahh hcompat hx hv
  · exact hHAA
  · exact hHAH
  · exact hHHA
  · exact genSemiDirect_jacobi_hhh w hu hv

/-- The generalized semi-direct product Lie superalgebra structure on `(A × H, sumGrading 𝒜 ℋ)`
induced by compatible maps `(Θ, Λ)`, without requiring `2` to be invertible. -/
@[instance_reducible, nolint defsWithUnderscore]
def genSemiDirectLieSuperalgebra {Θ : A →ₗ[R] H →ₗ[R] H}
    {Λ : A →ₗ[R] A →ₗ[R] H} (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) :
    LieSuperalgebra R (sumGrading 𝒜 ℋ) where
  bracket := genSemiDirectBracket 𝒜 ℋ Θ Λ
  bracket_mem_grading := fun {_ _ _ _} hz₁ hz₂ ↦
    genSemiDirect_mem_grading hcompat hz₁ hz₂
  bracket_skew := fun {_ _ _ _} hz₁ hz₂ ↦ genSemiDirect_skew hcompat hz₁ hz₂
  bracket_jacobi := fun {i j z₁ z₂} z₃ hz₁ hz₂ ↦ by
    have hz₃ : proj (sumGrading 𝒜 ℋ) 0 z₃ + proj (sumGrading 𝒜 ℋ) 1 z₃ = z₃ :=
      proj_zero_add_proj_one (sumGrading 𝒜 ℋ) z₃
    rw [← hz₃]
    simp only [map_add, smul_add,
      genSemiDirect_jacobi_hom hcompat hz₁ hz₂ (proj_mem (sumGrading 𝒜 ℋ) 0 z₃),
      genSemiDirect_jacobi_hom hcompat hz₁ hz₂ (proj_mem (sumGrading 𝒜 ℋ) 1 z₃)]
    abel

@[simp] theorem genSemiDirectLieSuperalgebra_bracket {Θ : A →ₗ[R] H →ₗ[R] H}
    {Λ : A →ₗ[R] A →ₗ[R] H} (hcompat : IsGenSemiDirectCompat 𝒜 ℋ Θ Λ) :
    (genSemiDirectLieSuperalgebra hcompat).bracket = genSemiDirectBracket 𝒜 ℋ Θ Λ := by
  rfl

end GenSemiDirect

end Papers.arxiv_2411_08830
