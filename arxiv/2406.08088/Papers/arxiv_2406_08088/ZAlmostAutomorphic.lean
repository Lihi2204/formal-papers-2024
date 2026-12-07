module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.AlmostAutomorphic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Vector-Valued Piecewise Continuous $\mathbb{Z}$-Almost Automorphic Functions

This module formalizes Section 3.1 of Chávez and Quiñones Huatangari (2025, `arXiv:2406.08088`),
developing vector-valued piecewise continuous functions $PC_{\mathbb{Z}}(\mathbb{R}; E)$ and
$\mathbb{Z}$-almost automorphic functions $\mathbb{Z}AA(\mathbb{R}; E)$ under standard Lean
axioms:

1. **Piecewise continuous space $PC_{\mathbb{Z}}(\mathbb{R}; E)$**:
   `IsPiecewiseContinuousZ`, left-hand limits `leftLimit`, the bounded normed space `BoundedPCZ E`
   under the supremum norm, and its completeness `completeSpace_boundedPCZ`.
2. **$\mathbb{Z}$-almost automorphic functions $\mathbb{Z}AA(\mathbb{R}; E)$**:
   `IsZAlmostAutomorphic` and its bounded counterpart `IsBoundedZAlmostAutomorphic`, inclusions
   from `AlmostAutomorphic.IsAlmostAutomorphic`, the floor-discretization example
   `isBoundedZAlmostAutomorphic_comp_floor_of_discrete`, and strictness of
   $AA \subsetneq \mathbb{Z}AA$.
3. **Piecewise continuous extension and algebraic closure**:
   `piecewiseExtension` on $[n, n + 1]$, uniform continuity on compact intervals, integer
   restriction `IsZAlmostAutomorphic.restrict_int`, boundedness on $\mathbb{Z}$, jump boundedness
   under boundedness (`IsBoundedZAlmostAutomorphic.bddAbove_norm_jump`), closure under
   pointwise vector-space and normed-ring operations, and completeness
   (`completeSpace_boundedZAA`, `boundedZAAClosedSubmodule`).
4. **Banach algebra and multivariable polynomials**:
   Non-unital and unital subalgebras `boundedZAANonUnitalSubalgebra` and
   `boundedZAASubalgebra`, and invariance under `MvPolynomial.aeval`.
5. **Characterization of compact almost automorphic functions**:
   `isCompactAlmostAutomorphic_iff_isZAlmostAutomorphic_and_uniformContinuous`, proved
   unconditionally on `IsZAlmostAutomorphic` without assuming boundedness.
-/

public section

open Filter Set Topology AlmostAutomorphic

namespace Papers.arxiv_2406_08088

/-! ### Piecewise Continuous Functions $PC_{\mathbb{Z}}(\mathbb{R}; E)$ -/

section PiecewiseContinuousZ

/-- A function `f : ℝ → E` belongs to `PC_ℤ(ℝ; E)` if it is continuous on every half-open unit
interval `[n, n + 1)` (`n : ℤ`) and admits a finite left-hand limit at every integer `n : ℤ`. -/
def IsPiecewiseContinuousZ {E : Type*} [TopologicalSpace E] (f : ℝ → E) : Prop :=
  (∀ n : ℤ, ContinuousOn f (Ico (n : ℝ) ((n : ℝ) + 1))) ∧
    ∀ n : ℤ, ∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l)

/-- Definitional unfolding of `IsPiecewiseContinuousZ`. -/
theorem isPiecewiseContinuousZ_def {E : Type*} [TopologicalSpace E] (f : ℝ → E) :
    IsPiecewiseContinuousZ f =
      ((∀ n : ℤ, ContinuousOn f (Ico (n : ℝ) ((n : ℝ) + 1))) ∧
        ∀ n : ℤ, ∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l)) := by rfl

/-- Characterization of `IsPiecewiseContinuousZ`. -/
@[simp, grind =]
theorem isPiecewiseContinuousZ_iff {E : Type*} [TopologicalSpace E] {f : ℝ → E} :
    IsPiecewiseContinuousZ f ↔
      (∀ n : ℤ, ContinuousOn f (Ico (n : ℝ) ((n : ℝ) + 1))) ∧
        ∀ n : ℤ, ∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l) := by rfl

/-- Every continuous function `ℝ → E` belongs to `PC_ℤ(ℝ; E)`. -/
theorem isPiecewiseContinuousZ_of_continuous {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : Continuous f) : IsPiecewiseContinuousZ f :=
  ⟨fun _ ↦ hf.continuousOn, fun n ↦ ⟨f n, hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

/-- Constant functions belong to `PC_ℤ(ℝ; E)`. -/
theorem isPiecewiseContinuousZ_const {E : Type*} [TopologicalSpace E] (c : E) :
    IsPiecewiseContinuousZ (fun _ : ℝ ↦ c) :=
  isPiecewiseContinuousZ_of_continuous continuous_const

/-- The left-hand limit `f(n⁻)` of `f : ℝ → E` at an integer `n : ℤ`, defaulting to `0` if no
left-hand limit exists. -/
noncomputable def leftLimit {E : Type*} [TopologicalSpace E] [Zero E]
    (f : ℝ → E) (n : ℤ) : E :=
  @dite E (∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l)) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ 0)

/-- Definitional unfolding of `leftLimit`. -/
theorem leftLimit_def {E : Type*} [TopologicalSpace E] [Zero E] (f : ℝ → E) (n : ℤ) :
    leftLimit f n =
      @dite E (∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l)) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ 0) := by rfl

/-- When `f` is piecewise continuous on `ℤ`-intervals, `f(t)` converges to `leftLimit f n` as
`t → n⁻`. -/
theorem tendsto_leftLimit {E : Type*} [TopologicalSpace E] [Zero E] {f : ℝ → E}
    (hf : IsPiecewiseContinuousZ f) (n : ℤ) :
    Tendsto f (𝓝[<] (n : ℝ)) (𝓝 (leftLimit f n)) := by
  classical
  have h : ∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l) := (isPiecewiseContinuousZ_iff.mp hf).2 n
  rw [leftLimit_def]
  split_ifs
  exact Classical.choose_spec h

/-- In a Hausdorff space, any left-hand limit `l` of `f` at `n : ℤ` equals `leftLimit f n`. -/
theorem leftLimit_eq_of_tendsto {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    {f : ℝ → E} {n : ℤ} {l : E} (hl : Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l)) :
    leftLimit f n = l := by
  classical
  rw [leftLimit_def]
  split_ifs with h'
  · exact tendsto_nhds_unique (Classical.choose_spec h') hl
  · exact absurd ⟨l, hl⟩ h'

@[simp]
theorem leftLimit_const {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    (c : E) (n : ℤ) : leftLimit (fun _ : ℝ ↦ c) n = c :=
  leftLimit_eq_of_tendsto tendsto_const_nhds

theorem IsPiecewiseContinuousZ.add {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {f g : ℝ → E} (hf : IsPiecewiseContinuousZ f) (hg : IsPiecewiseContinuousZ g) :
    IsPiecewiseContinuousZ (f + g) := by
  rw [isPiecewiseContinuousZ_iff] at hf hg ⊢
  exact ⟨fun n ↦ (hf.1 n).add (hg.1 n),
    fun n ↦ let ⟨lf, hlf⟩ := hf.2 n; let ⟨lg, hlg⟩ := hg.2 n; ⟨lf + lg, hlf.add hlg⟩⟩

theorem IsPiecewiseContinuousZ.neg {E : Type*} [TopologicalSpace E] [Neg E] [ContinuousNeg E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) : IsPiecewiseContinuousZ (-f) := by
  rw [isPiecewiseContinuousZ_iff] at hf ⊢
  exact ⟨fun n ↦ (hf.1 n).neg, fun n ↦ let ⟨lf, hlf⟩ := hf.2 n; ⟨-lf, hlf.neg⟩⟩

theorem IsPiecewiseContinuousZ.sub {E : Type*} [TopologicalSpace E] [Sub E] [ContinuousSub E]
    {f g : ℝ → E} (hf : IsPiecewiseContinuousZ f) (hg : IsPiecewiseContinuousZ g) :
    IsPiecewiseContinuousZ (f - g) := by
  rw [isPiecewiseContinuousZ_iff] at hf hg ⊢
  exact ⟨fun n ↦ (hf.1 n).sub (hg.1 n),
    fun n ↦ let ⟨lf, hlf⟩ := hf.2 n; let ⟨lg, hlg⟩ := hg.2 n; ⟨lf - lg, hlf.sub hlg⟩⟩

theorem IsPiecewiseContinuousZ.smul {𝕜 E : Type*} [TopologicalSpace E] [SMul 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (c : 𝕜) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) :
    IsPiecewiseContinuousZ (c • f) := by
  rw [isPiecewiseContinuousZ_iff] at hf ⊢
  exact ⟨fun n ↦ (hf.1 n).const_smul c,
    fun n ↦ let ⟨lf, hlf⟩ := hf.2 n; ⟨c • lf, hlf.const_smul c⟩⟩

theorem IsPiecewiseContinuousZ.mul {E : Type*} [TopologicalSpace E] [Mul E] [ContinuousMul E]
    {f g : ℝ → E} (hf : IsPiecewiseContinuousZ f) (hg : IsPiecewiseContinuousZ g) :
    IsPiecewiseContinuousZ (f * g) := by
  rw [isPiecewiseContinuousZ_iff] at hf hg ⊢
  exact ⟨fun n ↦ (hf.1 n).mul (hg.1 n),
    fun n ↦ let ⟨lf, hlf⟩ := hf.2 n; let ⟨lg, hlg⟩ := hg.2 n; ⟨lf * lg, hlf.mul hlg⟩⟩

theorem leftLimit_add {E : Type*} [TopologicalSpace E] [T2Space E] [AddZeroClass E]
    [ContinuousAdd E] {f g : ℝ → E} (hf : IsPiecewiseContinuousZ f)
    (hg : IsPiecewiseContinuousZ g) (n : ℤ) :
    leftLimit (f + g) n = leftLimit f n + leftLimit g n :=
  leftLimit_eq_of_tendsto ((tendsto_leftLimit hf n).add (tendsto_leftLimit hg n))

theorem leftLimit_neg {E : Type*} [TopologicalSpace E] [T2Space E] [NegZeroClass E]
    [ContinuousNeg E] {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) (n : ℤ) :
    leftLimit (-f) n = -leftLimit f n :=
  leftLimit_eq_of_tendsto (tendsto_leftLimit hf n).neg

theorem leftLimit_sub {E : Type*} [TopologicalSpace E] [T2Space E] [SubNegZeroMonoid E]
    [ContinuousSub E] {f g : ℝ → E} (hf : IsPiecewiseContinuousZ f)
    (hg : IsPiecewiseContinuousZ g) (n : ℤ) :
    leftLimit (f - g) n = leftLimit f n - leftLimit g n :=
  leftLimit_eq_of_tendsto ((tendsto_leftLimit hf n).sub (tendsto_leftLimit hg n))

theorem leftLimit_smul {𝕜 E : Type*} [TopologicalSpace E] [T2Space E] [Zero E] [SMul 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (c : 𝕜) {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) (n : ℤ) :
    leftLimit (c • f) n = c • leftLimit f n :=
  leftLimit_eq_of_tendsto ((tendsto_leftLimit hf n).const_smul c)

theorem leftLimit_mul {E : Type*} [TopologicalSpace E] [T2Space E] [MulZeroClass E]
    [ContinuousMul E] {f g : ℝ → E} (hf : IsPiecewiseContinuousZ f)
    (hg : IsPiecewiseContinuousZ g) (n : ℤ) :
    leftLimit (f * g) n = leftLimit f n * leftLimit g n :=
  leftLimit_eq_of_tendsto ((tendsto_leftLimit hf n).mul (tendsto_leftLimit hg n))

end PiecewiseContinuousZ

/-! ### Bounded $PC_{\mathbb{Z}}(\mathbb{R}; E)$ Space and Completeness -/

section BoundedPCZSpace

/-- The normed space `PC_ℤ(ℝ; E) ∩ B(ℝ; E)` of bounded piecewise continuous functions on `ℝ` with
jumps only at integers, endowed with the supremum norm. -/
structure BoundedPCZ (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying function `ℝ → E`. -/
  toFun : ℝ → E
  /-- Piecewise continuity on `[n, n + 1)` with left-hand limits at every integer. -/
  piecewiseContinuousZ' : IsPiecewiseContinuousZ toFun
  /-- Boundedness of the range of `toFun` in `E`. -/
  bounded' : Bornology.IsBounded (Set.range toFun)

namespace BoundedPCZ

section AddGroupAndNorm

variable {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (BoundedPCZ E) ℝ E where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨_, _, _⟩ := f; obtain ⟨_, _, _⟩ := g; congr

@[ext]
theorem ext {f g : BoundedPCZ E} (h : ∀ t : ℝ, f t = g t) : f = g := DFunLike.ext f g h

theorem piecewiseContinuousZ (f : BoundedPCZ E) : IsPiecewiseContinuousZ f :=
  f.piecewiseContinuousZ'

theorem isBounded_range (f : BoundedPCZ E) : Bornology.IsBounded (Set.range f) := f.bounded'

theorem bddAbove_norm (f : BoundedPCZ E) : BddAbove (Set.range fun t : ℝ ↦ ‖f t‖) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp f.isBounded_range
  exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM _ ⟨t, rfl⟩⟩

theorem exists_norm_le (f : BoundedPCZ E) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp f.isBounded_range
  exact ⟨max M 0, le_max_right _ _, fun t ↦ (hM _ ⟨t, rfl⟩).trans (le_max_left _ _)⟩

/-- Construct a `BoundedPCZ E` from a piecewise continuous function with explicit norm bound. -/
@[expose] def ofNormed (f : ℝ → E) (hf : IsPiecewiseContinuousZ f) (C : ℝ)
    (hC : ∀ t : ℝ, ‖f t‖ ≤ C) : BoundedPCZ E where
  toFun := f
  piecewiseContinuousZ' := hf
  bounded' := isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨t, rfl⟩; exact hC t⟩

@[simp]
theorem coe_ofNormed (f : ℝ → E) (hf : IsPiecewiseContinuousZ f) (C : ℝ)
    (hC : ∀ t : ℝ, ‖f t‖ ≤ C) : (ofNormed f hf C hC : ℝ → E) = f := rfl

/-- Constant bounded piecewise continuous function. -/
@[expose] def const (c : E) : BoundedPCZ E :=
  ofNormed (fun _ ↦ c) (isPiecewiseContinuousZ_const c) ‖c‖ (fun _ ↦ le_rfl)

@[simp] theorem const_apply (c : E) (t : ℝ) : const c t = c := rfl

instance instZero : Zero (BoundedPCZ E) := ⟨const 0⟩

@[simp] theorem zero_apply (t : ℝ) : (0 : BoundedPCZ E) t = 0 := rfl

noncomputable instance instAdd : Add (BoundedPCZ E) where
  add f g :=
    ofNormed (f + g) (f.piecewiseContinuousZ.add g.piecewiseContinuousZ)
      (Classical.choose f.exists_norm_le + Classical.choose g.exists_norm_le) fun t ↦
        (norm_add_le _ _).trans (add_le_add
          ((Classical.choose_spec f.exists_norm_le).2 t)
          ((Classical.choose_spec g.exists_norm_le).2 t))

@[simp] theorem add_apply (f g : BoundedPCZ E) (t : ℝ) : (f + g) t = f t + g t := rfl

noncomputable instance instNeg : Neg (BoundedPCZ E) where
  neg f :=
    ofNormed (-f) f.piecewiseContinuousZ.neg (Classical.choose f.exists_norm_le) fun t ↦ by
      simpa using (Classical.choose_spec f.exists_norm_le).2 t

@[simp] theorem neg_apply (f : BoundedPCZ E) (t : ℝ) : (-f) t = -f t := rfl

noncomputable instance instSub : Sub (BoundedPCZ E) where
  sub f g :=
    ofNormed (f - g) (f.piecewiseContinuousZ.sub g.piecewiseContinuousZ)
      (Classical.choose f.exists_norm_le + Classical.choose g.exists_norm_le) fun t ↦
        (norm_sub_le _ _).trans (add_le_add
          ((Classical.choose_spec f.exists_norm_le).2 t)
          ((Classical.choose_spec g.exists_norm_le).2 t))

@[simp] theorem sub_apply (f g : BoundedPCZ E) (t : ℝ) : (f - g) t = f t - g t := rfl

noncomputable instance instSMulNat : SMul ℕ (BoundedPCZ E) where
  smul n f :=
    ofNormed (n • (f : ℝ → E))
      (isPiecewiseContinuousZ_iff.mpr
        ⟨fun m ↦ ((isPiecewiseContinuousZ_iff.mp f.piecewiseContinuousZ).1 m).const_smul n,
          fun m ↦ ⟨n • leftLimit f m, (tendsto_leftLimit f.piecewiseContinuousZ m).const_smul n⟩⟩)
      ((n : ℝ) * Classical.choose f.exists_norm_le) fun t ↦ by
        simpa [nsmul_eq_smul] using (norm_nsmul_le : ‖n • f t‖ ≤ (n : ℝ) * ‖f t‖).trans
          (mul_le_mul_of_nonneg_left ((Classical.choose_spec f.exists_norm_le).2 t)
            (Nat.cast_nonneg n))

@[simp] theorem nsmul_apply (n : ℕ) (f : BoundedPCZ E) (t : ℝ) : (n • f) t = n • f t := rfl

noncomputable instance instSMulInt : SMul ℤ (BoundedPCZ E) where
  smul n f :=
    ofNormed (n • (f : ℝ → E))
      (isPiecewiseContinuousZ_iff.mpr
        ⟨fun m ↦ ((isPiecewiseContinuousZ_iff.mp f.piecewiseContinuousZ).1 m).const_smul n,
          fun m ↦ ⟨n • leftLimit f m, (tendsto_leftLimit f.piecewiseContinuousZ m).const_smul n⟩⟩)
      (|(n : ℝ)| * Classical.choose f.exists_norm_le) fun t ↦
        (norm_zsmul_le n (f t)).trans (mul_le_mul_of_nonneg_left
          ((Classical.choose_spec f.exists_norm_le).2 t) (abs_nonneg _))

@[simp] theorem zsmul_apply (n : ℤ) (f : BoundedPCZ E) (t : ℝ) : (n • f) t = n • f t := rfl

noncomputable instance instAddCommGroup : AddCommGroup (BoundedPCZ E) :=
  DFunLike.coe_injective.addCommGroup (⇑) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedPCZ E) where
  __ := instAddCommGroup
  norm f := ⨆ t : ℝ, ‖f t‖
  dist f g := ⨆ t : ℝ, ‖(f - g) t‖
  dist_self f := le_antisymm (ciSup_le fun _ ↦ by simp)
    ((norm_nonneg ((f - f) 0)).trans (le_ciSup (f - f).bddAbove_norm 0))
  dist_comm f g := congr_arg iSup (funext fun t ↦ by simp [norm_sub_rev])
  dist_triangle f g h := ciSup_le fun t ↦ calc
    ‖(f - h) t‖ = ‖(f - g) t + (g - h) t‖ := by simp [sub_add_sub_cancel]
    _ ≤ ‖(f - g) t‖ + ‖(g - h) t‖ := norm_add_le _ _
    _ ≤ (⨆ s, ‖(f - g) s‖) + (⨆ s, ‖(g - h) s‖) :=
        add_le_add (le_ciSup (f - g).bddAbove_norm t) (le_ciSup (g - h).bddAbove_norm t)
  eq_of_dist_eq_zero {f g} hfg := by
    ext t
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((le_ciSup (f - g).bddAbove_norm t).trans hfg.le))
  dist_eq f g := congr_arg iSup (funext fun t ↦ by
    simpa [sub_eq_add_neg, add_comm] using norm_sub_rev (f t) (g t))

theorem norm_def (f : BoundedPCZ E) : ‖f‖ = ⨆ t : ℝ, ‖f t‖ := by rfl

theorem norm_coe_le_norm (f : BoundedPCZ E) (t : ℝ) : ‖f t‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_norm t

theorem norm_le {f : BoundedPCZ E} {C : ℝ} : ‖f‖ ≤ C ↔ ∀ t : ℝ, ‖f t‖ ≤ C :=
  ⟨fun h t ↦ (f.norm_coe_le_norm t).trans h, fun h ↦ ciSup_le h⟩

theorem norm_nonneg' (f : BoundedPCZ E) : 0 ≤ ‖f‖ :=
  (norm_nonneg (f 0)).trans (f.norm_coe_le_norm 0)

@[simp]
theorem norm_const (c : E) : ‖const c‖ = ‖c‖ :=
  le_antisymm (norm_le.mpr fun _ ↦ le_rfl) (by simpa using (const c).norm_coe_le_norm 0)

theorem dist_coe_le_dist (f g : BoundedPCZ E) (t : ℝ) : dist (f t) (g t) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (f - g).norm_coe_le_norm t

theorem dist_le {f g : BoundedPCZ E} {C : ℝ} : dist f g ≤ C ↔ ∀ t : ℝ, dist (f t) (g t) ≤ C := by
  simp only [dist_eq_norm, norm_le, sub_apply]

end AddGroupAndNorm

section Module

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

noncomputable instance instSMul : SMul 𝕜 (BoundedPCZ E) where
  smul c f :=
    ofNormed (c • (f : ℝ → E)) (f.piecewiseContinuousZ.smul c)
      (‖c‖ * Classical.choose f.exists_norm_le) fun t ↦ by
        simpa [norm_smul] using
          mul_le_mul_of_nonneg_left ((Classical.choose_spec f.exists_norm_le).2 t) (norm_nonneg c)

@[simp] theorem smul_apply (c : 𝕜) (f : BoundedPCZ E) (t : ℝ) : (c • f) t = c • f t := rfl

noncomputable instance instModule : Module 𝕜 (BoundedPCZ E) :=
  Function.Injective.module 𝕜 ⟨⟨(⇑), rfl⟩, fun _ _ ↦ rfl⟩ DFunLike.coe_injective
    (fun _ _ ↦ rfl)

noncomputable instance instNormedSpace : NormedSpace 𝕜 (BoundedPCZ E) where
  norm_smul_le c f := norm_le.mpr fun t ↦ by
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg c)

end Module

section RingAndAlgebra

section NonUnital

variable {E : Type*} [NonUnitalNormedRing E]

noncomputable instance instMul : Mul (BoundedPCZ E) where
  mul f g :=
    ofNormed (f * g) (f.piecewiseContinuousZ.mul g.piecewiseContinuousZ)
      (Classical.choose f.exists_norm_le * Classical.choose g.exists_norm_le) fun t ↦
        (norm_mul_le _ _).trans (mul_le_mul ((Classical.choose_spec f.exists_norm_le).2 t)
          ((Classical.choose_spec g.exists_norm_le).2 t) (norm_nonneg _)
          (Classical.choose_spec f.exists_norm_le).1)

@[simp] theorem mul_apply (f g : BoundedPCZ E) (t : ℝ) : (f * g) t = f t * g t := rfl

noncomputable instance instNonUnitalRing : NonUnitalRing (BoundedPCZ E) :=
  DFunLike.coe_injective.nonUnitalRing (⇑) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instNonUnitalNormedRing : NonUnitalNormedRing (BoundedPCZ E) where
  __ := instNormedAddCommGroup
  __ := instNonUnitalRing
  norm_mul_le f g := norm_le.mpr fun t ↦ (norm_mul_le (f t) (g t)).trans
    (mul_le_mul (f.norm_coe_le_norm t) (g.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

end NonUnital

section Unital

variable {E : Type*} [NormedRing E]

instance instOne : One (BoundedPCZ E) := ⟨const 1⟩

@[simp] theorem one_apply (t : ℝ) : (1 : BoundedPCZ E) t = 1 := rfl

noncomputable instance instPow : Pow (BoundedPCZ E) ℕ where
  pow f n :=
    ofNormed ((f : ℝ → E) ^ n)
      (isPiecewiseContinuousZ_iff.mpr
        ⟨fun m ↦ ((isPiecewiseContinuousZ_iff.mp f.piecewiseContinuousZ).1 m).pow n,
          fun m ↦ ⟨(leftLimit f m) ^ n, (tendsto_leftLimit f.piecewiseContinuousZ m).pow n⟩⟩)
      (max ‖(1 : E)‖ (Classical.choose f.exists_norm_le ^ n)) fun t ↦ by
        rcases n with _ | n
        · simp
        · exact ((norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _)
            ((Classical.choose_spec f.exists_norm_le).2 t) _)).trans (le_max_right _ _)

@[simp] theorem pow_apply (f : BoundedPCZ E) (n : ℕ) (t : ℝ) : (f ^ n) t = f t ^ n := rfl

instance instNatCast : NatCast (BoundedPCZ E) := ⟨fun n ↦ const (n : E)⟩

@[simp] theorem natCast_apply (n : ℕ) (t : ℝ) : (n : BoundedPCZ E) t = n := rfl

instance instIntCast : IntCast (BoundedPCZ E) := ⟨fun n ↦ const (n : E)⟩

@[simp] theorem intCast_apply (n : ℤ) (t : ℝ) : (n : BoundedPCZ E) t = n := rfl

noncomputable instance instRing : Ring (BoundedPCZ E) :=
  DFunLike.coe_injective.ring (⇑) rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance instNormedRing : NormedRing (BoundedPCZ E) where
  __ := instRing
  __ := instNonUnitalNormedRing

end Unital

section CommAndAlgebra

noncomputable instance instNormedCommRing {E : Type*} [NormedCommRing E] :
    NormedCommRing (BoundedPCZ E) where
  mul_comm f g := by ext t; simp [mul_comm]

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E]

noncomputable instance instAlgebra : Algebra 𝕜 (BoundedPCZ E) where
  algebraMap :=
    { toFun := fun c ↦ const (algebraMap 𝕜 E c)
      map_one' := by ext t; simp
      map_mul' := fun _ _ ↦ by ext t; simp
      map_zero' := by ext t; simp
      map_add' := fun _ _ ↦ by ext t; simp }
  commutes' c f := by ext t; simp [Algebra.commutes]
  smul_def' c f := by ext t; simp [Algebra.smul_def]

@[simp]
theorem algebraMap_apply (c : 𝕜) (t : ℝ) : algebraMap 𝕜 (BoundedPCZ E) c t = algebraMap 𝕜 E c :=
  rfl

noncomputable instance instNormedAlgebra : NormedAlgebra 𝕜 (BoundedPCZ E) where
  norm_smul_le := norm_smul_le

end CommAndAlgebra

end RingAndAlgebra

section Completeness

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Completeness of `PC_ℤ(ℝ; E) ∩ B(ℝ; E)` under the supremum norm (Theorem `CompletePC`). -/
instance instCompleteSpace : CompleteSpace (BoundedPCZ E) :=
  Metric.complete_of_cauchySeq_tendsto fun (f : ℕ → BoundedPCZ E) (hf : CauchySeq f) ↦ by
    rcases cauchySeq_iff_le_tendsto_0.mp hf with ⟨b, hb0, hb_bound, hb_lim⟩
    have hf_pt : ∀ t : ℝ, CauchySeq (fun n ↦ f n t) := fun t ↦
      cauchySeq_iff_le_tendsto_0.mpr
        ⟨b, hb0, fun n m N hn hm ↦ (dist_coe_le_dist _ _ t).trans (hb_bound n m N hn hm), hb_lim⟩
    choose g hg using fun t ↦ cauchySeq_tendsto_of_complete (hf_pt t)
    have hg_bdd : ∀ t : ℝ, ∀ N : ℕ, dist (f N t) (g t) ≤ b N := fun t N ↦
      le_of_tendsto (tendsto_const_nhds.dist (hg t))
        (eventually_atTop.mpr ⟨N, fun m hm ↦
          (dist_coe_le_dist _ _ t).trans (hb_bound N m N le_rfl hm)⟩)
    have hg_unif : TendstoUniformly (fun n t ↦ f n t) g atTop :=
      Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ((tendsto_order.mp hb_lim).2 ε hε).mono
        fun n hn t ↦ by rw [dist_comm]; exact (hg_bdd t n).trans_lt hn
    have hg_cont : ∀ m : ℤ, ContinuousOn g (Ico (m : ℝ) ((m : ℝ) + 1)) := fun m ↦
      hg_unif.tendstoUniformlyOn.continuousOn (Frequently.of_forall fun n ↦
        (isPiecewiseContinuousZ_iff.mp (f n).piecewiseContinuousZ).1 m)
    have hg_left : ∀ m : ℤ, ∃ l : E, Tendsto g (𝓝[<] (m : ℝ)) (𝓝 l) := fun m ↦ by
      let L : ℕ → E := fun k ↦ leftLimit (f k) m
      have hL_cau : CauchySeq L := cauchySeq_iff_le_tendsto_0.mpr
        ⟨b, hb0, fun k j N hk hj ↦ le_of_tendsto
            ((tendsto_leftLimit (f k).piecewiseContinuousZ m).dist
              (tendsto_leftLimit (f j).piecewiseContinuousZ m))
            (Eventually.of_forall fun t ↦ (dist_coe_le_dist _ _ t).trans (hb_bound k j N hk hj)),
          hb_lim⟩
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hL_cau
      refine ⟨l, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨k₁, hk₁⟩ :=
        ((tendsto_order.mp hb_lim).2 (ε / 3) (by positivity)).exists_forall_of_atTop
      obtain ⟨k₂, hk₂⟩ :=
        (Metric.tendsto_nhds.mp hl (ε / 3) (by positivity)).exists_forall_of_atTop
      let k := max k₁ k₂
      filter_upwards [Metric.tendsto_nhds.mp (tendsto_leftLimit (f k).piecewiseContinuousZ m)
        (ε / 3) (by positivity)] with t ht
      have h1 : dist (g t) (f k t) < ε / 3 := by
        rw [dist_comm]; exact (hg_bdd t k).trans_lt (hk₁ k (le_max_left _ _))
      have h2 : dist (L k) l < ε / 3 := hk₂ k (le_max_right _ _)
      calc dist (g t) l ≤ dist (g t) (f k t) + dist (f k t) l := dist_triangle _ _ _
        _ ≤ dist (g t) (f k t) + (dist (f k t) (L k) + dist (L k) l) := by
            gcongr; exact dist_triangle _ _ _
        _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
        _ = ε := by ring
    obtain ⟨M₀, _, hM₀⟩ := (f 0).exists_norm_le
    refine ⟨ofNormed g (isPiecewiseContinuousZ_iff.mpr ⟨hg_cont, hg_left⟩) (M₀ + b 0) fun t ↦ ?_,
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ dist_le.mpr fun t ↦ hg_bdd t N) hb_lim)⟩
    calc ‖g t‖ = ‖f 0 t + (g t - f 0 t)‖ := by simp
      _ ≤ ‖f 0 t‖ + ‖g t - f 0 t‖ := norm_add_le _ _
      _ ≤ M₀ + b 0 := add_le_add (hM₀ t) (by rw [← dist_eq_norm, dist_comm]; exact hg_bdd t 0)

end Completeness

end BoundedPCZ

/-- Completeness of `BoundedPCZ E` under the supremum norm when `E` is complete. -/
theorem completeSpace_boundedPCZ {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (BoundedPCZ E) :=
  inferInstance

end BoundedPCZSpace

/-! ### $\mathbb{Z}$-Almost Automorphic Functions $\mathbb{Z}AA(\mathbb{R}; E)$ -/

section ZAlmostAutomorphicDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A piecewise continuous function `f : ℝ → E` in `PC_ℤ(ℝ; E)` is **$\mathbb{Z}$-almost
automorphic** (`ℤAA(ℝ; E)`) if every integer shift sequence `s' : ℕ → ℤ` admits a subsequence
`s' ∘ φ` and a limit function `ftilde : ℝ → E` such that `f (t + s' (φ n)) → ftilde t` and
`ftilde (t - s' (φ n)) → f t` pointwise for all `t : ℝ`. -/
def IsZAlmostAutomorphic (f : ℝ → E) : Prop :=
  IsPiecewiseContinuousZ f ∧ ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ ftilde : ℝ → E, ∀ t : ℝ,
      Tendsto (fun n ↦ f (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
      Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (f t))

/-- Definitional unfolding of `IsZAlmostAutomorphic`. -/
theorem isZAlmostAutomorphic_def (f : ℝ → E) :
    IsZAlmostAutomorphic f =
      (IsPiecewiseContinuousZ f ∧ ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ ftilde : ℝ → E, ∀ t : ℝ,
          Tendsto (fun n ↦ f (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
          Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (f t))) := by rfl

/-- Characterization of `IsZAlmostAutomorphic`. -/
@[simp, grind =]
theorem isZAlmostAutomorphic_iff {f : ℝ → E} :
    IsZAlmostAutomorphic f ↔
      IsPiecewiseContinuousZ f ∧ ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ ftilde : ℝ → E, ∀ t : ℝ,
          Tendsto (fun n ↦ f (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
          Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (f t)) := by rfl

/-- A function `f : ℝ → E` is **bounded $\mathbb{Z}$-almost automorphic** if it belongs to
`ℤAA(ℝ; E) ∩ B(ℝ; E)`. -/
def IsBoundedZAlmostAutomorphic (f : ℝ → E) : Prop :=
  IsZAlmostAutomorphic f ∧ Bornology.IsBounded (Set.range f)

/-- Definitional unfolding of `IsBoundedZAlmostAutomorphic`. -/
theorem isBoundedZAlmostAutomorphic_def (f : ℝ → E) :
    IsBoundedZAlmostAutomorphic f =
      (IsZAlmostAutomorphic f ∧ Bornology.IsBounded (Set.range f)) := by rfl

/-- Characterization of `IsBoundedZAlmostAutomorphic`. -/
@[simp, grind =]
theorem isBoundedZAlmostAutomorphic_iff {f : ℝ → E} :
    IsBoundedZAlmostAutomorphic f ↔
      IsZAlmostAutomorphic f ∧ Bornology.IsBounded (Set.range f) := by rfl

theorem IsZAlmostAutomorphic.isPiecewiseContinuousZ {f : ℝ → E} (hf : IsZAlmostAutomorphic f) :
    IsPiecewiseContinuousZ f := (isZAlmostAutomorphic_iff.mp hf).1

theorem IsBoundedZAlmostAutomorphic.isZAlmostAutomorphic {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) : IsZAlmostAutomorphic f :=
  (isBoundedZAlmostAutomorphic_iff.mp hf).1

theorem IsBoundedZAlmostAutomorphic.isBounded_range {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) : Bornology.IsBounded (Set.range f) :=
  (isBoundedZAlmostAutomorphic_iff.mp hf).2

/-- Canonical `BoundedPCZ E` representative of a bounded `ℤ`-almost automorphic function. -/
def IsBoundedZAlmostAutomorphic.toBoundedPCZ {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) :
    BoundedPCZ E :=
  ⟨f, hf.isZAlmostAutomorphic.isPiecewiseContinuousZ, hf.isBounded_range⟩

@[simp]
theorem IsBoundedZAlmostAutomorphic.toBoundedPCZ_apply {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) (t : ℝ) : hf.toBoundedPCZ t = f t := by rfl

/-- Every constant function `ℝ → E` is `ℤ`-almost automorphic. -/
theorem isZAlmostAutomorphic_const (c : E) : IsZAlmostAutomorphic (fun _ : ℝ ↦ c) :=
  isZAlmostAutomorphic_iff.mpr ⟨isPiecewiseContinuousZ_const c, fun _ ↦
    ⟨id, strictMono_id, fun _ ↦ c, fun _ ↦ ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩⟩

/-- Every constant function `ℝ → E` is bounded `ℤ`-almost automorphic. -/
theorem isBoundedZAlmostAutomorphic_const (c : E) :
    IsBoundedZAlmostAutomorphic (fun _ : ℝ ↦ c) :=
  isBoundedZAlmostAutomorphic_iff.mpr ⟨isZAlmostAutomorphic_const c,
    isBounded_iff_forall_norm_le.mpr ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

/-- Every almost automorphic function is `ℤ`-almost automorphic. -/
theorem isZAlmostAutomorphic_of_isAlmostAutomorphic {f : ℝ → E}
    (hf : IsAlmostAutomorphic f) : IsZAlmostAutomorphic f := by
  rw [isAlmostAutomorphic_iff] at hf
  rw [isZAlmostAutomorphic_iff]
  refine ⟨isPiecewiseContinuousZ_of_continuous hf.1, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, hlim⟩ := hf.2 (fun n ↦ (s' n : ℝ))
  exact ⟨φ, hφ, ftilde, hlim⟩

/-- Every almost automorphic function is bounded `ℤ`-almost automorphic. -/
theorem isBoundedZAlmostAutomorphic_of_isAlmostAutomorphic {f : ℝ → E}
    (hf : IsAlmostAutomorphic f) : IsBoundedZAlmostAutomorphic f :=
  isBoundedZAlmostAutomorphic_iff.mpr
    ⟨isZAlmostAutomorphic_of_isAlmostAutomorphic hf, hf.isBounded_range⟩

/-- Every compact almost automorphic function is bounded `ℤ`-almost automorphic. -/
theorem isBoundedZAlmostAutomorphic_of_isCompactAlmostAutomorphic
    {f : ℝ → E} (hf : IsCompactAlmostAutomorphic f) : IsBoundedZAlmostAutomorphic f :=
  isBoundedZAlmostAutomorphic_of_isAlmostAutomorphic hf.isAlmostAutomorphic

/-- Every Bochner almost periodic function is bounded `ℤ`-almost automorphic. -/
theorem isBoundedZAlmostAutomorphic_of_isBochnerAlmostPeriodic
    {f : ℝ → E} (hf : IsBochnerAlmostPeriodic f) : IsBoundedZAlmostAutomorphic f :=
  isBoundedZAlmostAutomorphic_of_isAlmostAutomorphic hf.isAlmostAutomorphic

/-- If `x : ℤ → E` is discrete almost automorphic, then `t ↦ x ⌊t⌋` is bounded `ℤ`-almost
automorphic. -/
theorem isBoundedZAlmostAutomorphic_comp_floor_of_discrete {x : ℤ → E}
    (hx : IsDiscreteAlmostAutomorphic x) :
    IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ x ⌊t⌋) := by
  have hpc : IsPiecewiseContinuousZ (fun t : ℝ ↦ x ⌊t⌋) := isPiecewiseContinuousZ_iff.mpr
    ⟨fun n ↦ (continuousOn_const (c := x n)).congr fun t ht ↦ by
      rw [Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩],
     fun n ↦ ⟨x (n - 1), tendsto_const_nhds.congr' <|
      Eventually.mono (Ico_mem_nhdsLT (by linarith : (n : ℝ) - 1 < n)) fun t ht ↦ by
        have hfl : ⌊t⌋ = n - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; exact ht.1, by push_cast; linarith [ht.2]⟩
        dsimp only; rw [hfl]⟩⟩
  have hzaa : IsZAlmostAutomorphic (fun t : ℝ ↦ x ⌊t⌋) := isZAlmostAutomorphic_iff.mpr
    ⟨hpc, fun s' ↦ let ⟨φ, hφ, xtilde, hlim⟩ := (isDiscreteAlmostAutomorphic_iff.mp hx) s'
      ⟨φ, hφ, fun t : ℝ ↦ xtilde ⌊t⌋, fun t ↦
        ⟨by simpa only [Int.floor_add_intCast] using (hlim ⌊t⌋).1,
         by simpa only [Int.floor_sub_intCast] using (hlim ⌊t⌋).2⟩⟩⟩
  exact isBoundedZAlmostAutomorphic_iff.mpr ⟨hzaa, hx.isBounded_range.subset (by
    rintro _ ⟨t, rfl⟩; exact ⟨⌊t⌋, rfl⟩)⟩

/-- If `f : ℝ → E` is almost automorphic, then `t ↦ f (⌊t⌋ : ℝ)` is bounded `ℤ`-almost
automorphic. -/
theorem isBoundedZAlmostAutomorphic_comp_floor_of_isAlmostAutomorphic {f : ℝ → E}
    (hf : IsAlmostAutomorphic f) :
    IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ f (⌊t⌋ : ℝ)) :=
  isBoundedZAlmostAutomorphic_comp_floor_of_discrete hf.restrict_int

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ S := by
  have hgt : ∀ M : ℕ, ∃ n, n ∈ S ∧ M < n := Set.infinite_iff_exists_gt.mp hS
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hgt 0)) (fun _ p ↦ Classical.choose (hgt p))
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hgt (φ n))).2, fun n ↦ ?_⟩
  cases n with
  | zero => exact (Classical.choose_spec (hgt 0)).1
  | succ k => exact (Classical.choose_spec (hgt (φ k))).1

/-- Strict inclusion `AA(ℝ; E) ⊂neq ℤAA(ℝ; E)` whenever `E` is nontrivial: there exists a bounded
`ℤ`-almost automorphic function that is not continuous (hence not almost automorphic). -/
theorem exists_isBoundedZAlmostAutomorphic_not_isAlmostAutomorphic [Nontrivial E] :
    ∃ g : ℝ → E, IsBoundedZAlmostAutomorphic g ∧ ¬ IsAlmostAutomorphic g := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let x : ℤ → E := fun n ↦ if Even n then x₀ else 0
  have hx_aa : IsDiscreteAlmostAutomorphic x := isDiscreteAlmostAutomorphic_iff.mpr fun s' ↦ by
    by_cases hinf : ({n : ℕ | Even (s' n)} : Set ℕ).Infinite
    · obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_mem_of_infinite hinf
      exact ⟨φ, hφ, x, fun k ↦ ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
          have hs : Even (s' (φ n)) := hmem n; simp [x, Int.even_add, hs]),
        tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
          have hs : Even (s' (φ n)) := hmem n; simp [x, Int.even_sub, hs])⟩⟩
    · have hinf_odd : ({n : ℕ | ¬ Even (s' n)} : Set ℕ).Infinite := by
        obtain ⟨N, hN⟩ := (Set.not_infinite.mp hinf).bddAbove
        exact Set.infinite_iff_exists_gt.mpr fun M ↦
          ⟨max M N + 1, fun hm ↦ by have := hN hm; omega, by omega⟩
      obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_mem_of_infinite hinf_odd
      have h1 : ¬ Even (1 : ℤ) := by decide
      exact ⟨φ, hφ, fun k ↦ x (k + 1), fun k ↦
        ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
          have hs : ¬ Even (s' (φ n)) := hmem n
          have hk : Even (k + s' (φ n)) ↔ Even (k + 1) := by simp only [Int.even_add]; tauto
          simp [x, hk]),
         tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
          have hs : ¬ Even (s' (φ n)) := hmem n
          have hk : Even (k - s' (φ n) + 1) ↔ Even k := by
            simp only [Int.even_add, Int.even_sub]; tauto
          simp [x, hk])⟩⟩
  refine ⟨fun t : ℝ ↦ x ⌊t⌋, isBoundedZAlmostAutomorphic_comp_floor_of_discrete hx_aa,
    fun haa ↦ ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ x ⌊t⌋) (𝓝[<] (0 : ℝ)) (𝓝 x₀) := by
    simpa [x] using ((isAlmostAutomorphic_iff.mp haa).1.continuousAt (x := (0 : ℝ))).tendsto
      |>.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), x ⌊t⌋ = 0 :=
    Eventually.mono (Ico_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)) fun t ht ↦ by
      have hfl : ⌊t⌋ = -1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; exact ht.1, by norm_num; exact ht.2⟩
      have hodd : ¬ Even (-1 : ℤ) := by decide
      simp [x, hfl, hodd]
  exact hx₀
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (hneg.mono fun _ h ↦ h.symm)) hlim).symm

end ZAlmostAutomorphicDefs

/-! ### Piecewise Continuous Extension, Integer Bounds, and Jump Bounds -/

section ExtensionAndBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Auxiliary continuous extension `F_f` of `f : ℝ → E` on `[n, n + 1]`, replacing `f (n + 1)` by
the left-hand limit `leftLimit f (n + 1)`. -/
noncomputable def piecewiseExtension (f : ℝ → E) (n : ℤ) (t : ℝ) : E :=
  if t = (n : ℝ) + 1 then leftLimit f (n + 1) else f t

theorem piecewiseExtension_def (f : ℝ → E) (n : ℤ) (t : ℝ) :
    piecewiseExtension f n t = if t = (n : ℝ) + 1 then leftLimit f (n + 1) else f t := by rfl

@[simp]
theorem piecewiseExtension_apply_of_ne {f : ℝ → E} {n : ℤ} {t : ℝ} (ht : t ≠ (n : ℝ) + 1) :
    piecewiseExtension f n t = f t := by
  rw [piecewiseExtension_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]

@[simp]
theorem piecewiseExtension_apply_right (f : ℝ → E) (n : ℤ) :
    piecewiseExtension f n ((n : ℝ) + 1) = leftLimit f (n + 1) := by
  rw [piecewiseExtension_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- `piecewiseExtension f n` is continuous on `[n, n + 1]` whenever `f ∈ PC_ℤ(ℝ; E)`. -/
theorem continuousOn_piecewiseExtension {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) (n : ℤ) :
    ContinuousOn (piecewiseExtension f n) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp
      ((isPiecewiseContinuousZ_iff.mp hf).1 n t ⟨ht.1, hlt⟩) ε hε
    refine ⟨min δ ((n : ℝ) + 1 - t), lt_min hδ (sub_pos.mpr hlt), fun y hy hyd ↦ ?_⟩
    have hyt : y < (n : ℝ) + 1 := by
      have hd : |y - t| < (n : ℝ) + 1 - t := by
        simpa [Real.dist_eq] using hyd.trans_le (min_le_right _ _)
      linarith [(abs_lt.mp hd).2]
    rw [piecewiseExtension_apply_of_ne hlt.ne, piecewiseExtension_apply_of_ne hyt.ne]
    exact hδ_lt ⟨hy.1, hyt⟩ (hyd.trans_le (min_le_left _ _))
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_leftLimit hf (n + 1)) ε hε
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
    rw [piecewiseExtension_apply_right]
    rcases lt_or_eq_of_le hy.2 with hylt | rfl
    · rw [piecewiseExtension_apply_of_ne hylt.ne]
      exact hδ_lt (by push_cast; exact hylt) (by push_cast; exact hyd)
    · simp [hε]

/-- `piecewiseExtension f n` is uniformly continuous on `[n, n + 1]` whenever `f ∈ PC_ℤ(ℝ; E)`. -/
theorem uniformContinuousOn_piecewiseExtension {f : ℝ → E} (hf : IsPiecewiseContinuousZ f)
    (n : ℤ) : UniformContinuousOn (piecewiseExtension f n) (Icc (n : ℝ) ((n : ℝ) + 1)) :=
  isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_piecewiseExtension hf n)

/-- Restricting a `ℤ`-almost automorphic function `ℝ → E` to `ℤ` yields a discrete almost
automorphic sequence. -/
theorem IsZAlmostAutomorphic.restrict_int {f : ℝ → E} (hf : IsZAlmostAutomorphic f) :
    IsDiscreteAlmostAutomorphic (fun n : ℤ ↦ f n) := isDiscreteAlmostAutomorphic_iff.mpr fun s' ↦
  let ⟨φ, hφ, ftilde, hlim⟩ := (isZAlmostAutomorphic_iff.mp hf).2 s'
  ⟨φ, hφ, fun k : ℤ ↦ ftilde k, fun k ↦ by simpa only [Int.cast_add, Int.cast_sub] using hlim k⟩

/-- Every `ℤ`-almost automorphic function is bounded on `ℤ` (Lemma `lem010`, without requiring
global boundedness). -/
theorem IsZAlmostAutomorphic.bddAbove_norm_int {f : ℝ → E} (hf : IsZAlmostAutomorphic f) :
    BddAbove (Set.range fun n : ℤ ↦ ‖f n‖) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hf.restrict_int.isBounded_range
  exact ⟨M, by rintro _ ⟨n, rfl⟩; exact hM _ ⟨n, rfl⟩⟩

/-- Unconditionally on `ℤAA(ℝ; E)`, jump boundedness is equivalent to boundedness of the left
limits `leftLimit f n`. -/
theorem IsZAlmostAutomorphic.bddAbove_norm_jump_iff_leftLimit {f : ℝ → E}
    (hf : IsZAlmostAutomorphic f) :
    BddAbove (Set.range fun n : ℤ ↦ ‖f n - leftLimit f n‖) ↔
      BddAbove (Set.range fun n : ℤ ↦ ‖leftLimit f n‖) := by
  obtain ⟨M, hM⟩ := hf.bddAbove_norm_int
  refine ⟨fun ⟨J, hJ⟩ ↦ ⟨M + J, ?_⟩, fun ⟨L, hL⟩ ↦ ⟨M + L, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    calc ‖leftLimit f n‖ = ‖f n - (f n - leftLimit f n)‖ := by simp
      _ ≤ ‖f n‖ + ‖f n - leftLimit f n‖ := norm_sub_le _ _
      _ ≤ M + J := add_le_add (hM ⟨n, rfl⟩) (hJ ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hM ⟨n, rfl⟩) (hL ⟨n, rfl⟩))

/-- Boundedness of the left-hand limits for a bounded `ℤ`-almost automorphic function. -/
theorem IsBoundedZAlmostAutomorphic.bddAbove_norm_leftLimit {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) :
    BddAbove (Set.range fun n : ℤ ↦ ‖leftLimit f n‖) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_of_tendsto (tendsto_leftLimit hf.isZAlmostAutomorphic.isPiecewiseContinuousZ n).norm
    (Eventually.of_forall fun t ↦ hM _ ⟨t, rfl⟩)

/-- Boundedness of the discontinuity jumps `‖f(n) - f(n⁻)‖` for a bounded `ℤ`-almost automorphic
function (repaired Lemma `jump`). -/
theorem IsBoundedZAlmostAutomorphic.bddAbove_norm_jump {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) :
    BddAbove (Set.range fun n : ℤ ↦ ‖f n - leftLimit f n‖) :=
  hf.isZAlmostAutomorphic.bddAbove_norm_jump_iff_leftLimit.mpr hf.bddAbove_norm_leftLimit

end ExtensionAndBounds

/-! ### Vector Space, Banach Space, and Banach Algebra Closure -/

section AlgebraicAndBanachStructure

section LinearAndMul

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise sum of two `ℤ`-almost automorphic functions is `ℤ`-almost automorphic. -/
theorem IsZAlmostAutomorphic.add {f g : ℝ → E} (hf : IsZAlmostAutomorphic f)
    (hg : IsZAlmostAutomorphic g) : IsZAlmostAutomorphic (f + g) := by
  rw [isZAlmostAutomorphic_iff] at hf hg ⊢
  refine ⟨hf.1.add hg.1, fun s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, ftilde, h1⟩ := hf.2 s'
  obtain ⟨φ₂, hφ₂, gtilde, h2⟩ := hg.2 (s' ∘ φ₁)
  exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ftilde + gtilde, fun t ↦
    ⟨by simpa [Function.comp_def] using ((h1 t).1.comp hφ₂.tendsto_atTop).add (h2 t).1,
     by simpa [Function.comp_def] using ((h1 t).2.comp hφ₂.tendsto_atTop).add (h2 t).2⟩⟩

/-- Negation of a `ℤ`-almost automorphic function is `ℤ`-almost automorphic. -/
theorem IsZAlmostAutomorphic.neg {f : ℝ → E} (hf : IsZAlmostAutomorphic f) :
    IsZAlmostAutomorphic (-f) := by
  rw [isZAlmostAutomorphic_iff] at hf ⊢
  refine ⟨hf.1.neg, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, h1⟩ := hf.2 s'
  exact ⟨φ, hφ, -ftilde, fun t ↦ ⟨by simpa using (h1 t).1.neg, by simpa using (h1 t).2.neg⟩⟩

/-- Difference of two `ℤ`-almost automorphic functions is `ℤ`-almost automorphic. -/
theorem IsZAlmostAutomorphic.sub {f g : ℝ → E} (hf : IsZAlmostAutomorphic f)
    (hg : IsZAlmostAutomorphic g) : IsZAlmostAutomorphic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiple of a `ℤ`-almost automorphic function is `ℤ`-almost automorphic. -/
theorem IsZAlmostAutomorphic.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    {f : ℝ → E} (hf : IsZAlmostAutomorphic f) : IsZAlmostAutomorphic (c • f) := by
  rw [isZAlmostAutomorphic_iff] at hf ⊢
  refine ⟨hf.1.smul c, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, h1⟩ := hf.2 s'
  exact ⟨φ, hφ, c • ftilde, fun t ↦
    ⟨by simpa using (h1 t).1.const_smul c, by simpa using (h1 t).2.const_smul c⟩⟩

/-- Pointwise product of two `ℤ`-almost automorphic functions into a normed ring is `ℤ`-almost
automorphic. -/
theorem IsZAlmostAutomorphic.mul {R : Type*} [NonUnitalNormedRing R] {f g : ℝ → R}
    (hf : IsZAlmostAutomorphic f) (hg : IsZAlmostAutomorphic g) :
    IsZAlmostAutomorphic (f * g) := by
  rw [isZAlmostAutomorphic_iff] at hf hg ⊢
  refine ⟨hf.1.mul hg.1, fun s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, ftilde, h1⟩ := hf.2 s'
  obtain ⟨φ₂, hφ₂, gtilde, h2⟩ := hg.2 (s' ∘ φ₁)
  exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ftilde * gtilde, fun t ↦
    ⟨by simpa [Function.comp_def] using ((h1 t).1.comp hφ₂.tendsto_atTop).mul (h2 t).1,
     by simpa [Function.comp_def] using ((h1 t).2.comp hφ₂.tendsto_atTop).mul (h2 t).2⟩⟩

/-- Pointwise sum of two bounded `ℤ`-almost automorphic functions is bounded `ℤ`-almost
automorphic. -/
theorem IsBoundedZAlmostAutomorphic.add {f g : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f)
    (hg : IsBoundedZAlmostAutomorphic g) : IsBoundedZAlmostAutomorphic (f + g) := by
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  refine isBoundedZAlmostAutomorphic_iff.mpr
    ⟨hf.isZAlmostAutomorphic.add hg.isZAlmostAutomorphic,
     isBounded_iff_forall_norm_le.mpr ⟨Mf + Mg, by
      rintro _ ⟨t, rfl⟩
      exact (norm_add_le _ _).trans (add_le_add (hMf _ ⟨t, rfl⟩) (hMg _ ⟨t, rfl⟩))⟩⟩

/-- Negation of a bounded `ℤ`-almost automorphic function is bounded `ℤ`-almost automorphic. -/
theorem IsBoundedZAlmostAutomorphic.neg {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) :
    IsBoundedZAlmostAutomorphic (-f) := by
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  exact isBoundedZAlmostAutomorphic_iff.mpr ⟨hf.isZAlmostAutomorphic.neg,
    isBounded_iff_forall_norm_le.mpr ⟨Mf, by rintro _ ⟨t, rfl⟩; simpa using hMf _ ⟨t, rfl⟩⟩⟩

/-- Difference of two bounded `ℤ`-almost automorphic functions is bounded `ℤ`-almost
automorphic. -/
theorem IsBoundedZAlmostAutomorphic.sub {f g : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f)
    (hg : IsBoundedZAlmostAutomorphic g) : IsBoundedZAlmostAutomorphic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiple of a bounded `ℤ`-almost automorphic function is bounded `ℤ`-almost
automorphic. -/
theorem IsBoundedZAlmostAutomorphic.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    {f : ℝ → E} (hf : IsBoundedZAlmostAutomorphic f) : IsBoundedZAlmostAutomorphic (c • f) := by
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  refine isBoundedZAlmostAutomorphic_iff.mpr ⟨hf.isZAlmostAutomorphic.smul c,
    isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * max Mf 0, by
      rintro _ ⟨t, rfl⟩
      simpa [norm_smul] using
        mul_le_mul_of_nonneg_left ((hMf _ ⟨t, rfl⟩).trans (le_max_left _ _)) (norm_nonneg c)⟩⟩

/-- Pointwise product of two bounded `ℤ`-almost automorphic functions into a normed ring is
bounded `ℤ`-almost automorphic. -/
theorem IsBoundedZAlmostAutomorphic.mul {R : Type*} [NonUnitalNormedRing R] {f g : ℝ → R}
    (hf : IsBoundedZAlmostAutomorphic f) (hg : IsBoundedZAlmostAutomorphic g) :
    IsBoundedZAlmostAutomorphic (f * g) := by
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  refine isBoundedZAlmostAutomorphic_iff.mpr
    ⟨hf.isZAlmostAutomorphic.mul hg.isZAlmostAutomorphic,
     isBounded_iff_forall_norm_le.mpr ⟨max Mf 0 * max Mg 0, by
      rintro _ ⟨t, rfl⟩
      exact (norm_mul_le _ _).trans (mul_le_mul ((hMf _ ⟨t, rfl⟩).trans (le_max_left _ _))
        ((hMg _ ⟨t, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))⟩⟩

/-- Supremum-norm invariance for any limit function `ftilde` witnessing two-way integer-shift
limits for a bounded function `f : ℝ → E` (Theorem `finalthm(4)`). -/
theorem iSup_norm_eq_of_isBoundedZAlmostAutomorphic {f ftilde : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) {s : ℕ → ℤ}
    (h1 : ∀ t : ℝ, Tendsto (fun n ↦ f (t + s n)) atTop (𝓝 (ftilde t)))
    (h2 : ∀ t : ℝ, Tendsto (fun n ↦ ftilde (t - s n)) atTop (𝓝 (f t))) :
    Bornology.IsBounded (Set.range ftilde) ∧ (⨆ t : ℝ, ‖ftilde t‖) = (⨆ t : ℝ, ‖f t‖) := by
  have hf_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖f t‖) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
    exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM _ ⟨t, rfl⟩⟩
  obtain ⟨⟨M, hM⟩, hsup⟩ := iSup_norm_eq_of_twoSided_tendsto hf_bdd
    (fun t ↦ h1 t) (fun t ↦ h2 t)
  exact ⟨isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨t, rfl⟩⟩, hsup⟩

/-- Every bounded `ℤ`-almost automorphic function admits, for any integer shift sequence, a
subsequence and a bounded limit function with identical supremum norm (Theorem `finalthm(4)`). -/
theorem IsBoundedZAlmostAutomorphic.exists_ftilde_norm_iSup_eq {f : ℝ → E}
    (hf : IsBoundedZAlmostAutomorphic f) (s' : ℕ → ℤ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ftilde : ℝ → E,
      (∀ t : ℝ, Tendsto (fun n ↦ f (t + s' (φ n))) atTop (𝓝 (ftilde t)) ∧
        Tendsto (fun n ↦ ftilde (t - s' (φ n))) atTop (𝓝 (f t))) ∧
      Bornology.IsBounded (Set.range ftilde) ∧ (⨆ t : ℝ, ‖ftilde t‖) = (⨆ t : ℝ, ‖f t‖) := by
  obtain ⟨φ, hφ, ftilde, hlim⟩ := (isZAlmostAutomorphic_iff.mp hf.isZAlmostAutomorphic).2 s'
  obtain ⟨hbdd, hsup⟩ :=
    iSup_norm_eq_of_isBoundedZAlmostAutomorphic hf (fun t ↦ (hlim t).1) (fun t ↦ (hlim t).2)
  exact ⟨φ, hφ, ftilde, hlim, hbdd, hsup⟩

end LinearAndMul

section CompletenessAndSubmodule

private structure DiagStep (E : Type*) [NormedAddCommGroup E] (f : ℕ → BoundedPCZ E)
    (s' : ℕ → ℤ) (k : ℕ) where
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  ftilde : ℝ → E
  tendsto_fwd : ∀ t : ℝ, Tendsto (fun n ↦ f k (t + s' (subseq n))) atTop (𝓝 (ftilde t))
  tendsto_bwd : ∀ t : ℝ, Tendsto (fun n ↦ ftilde (t - s' (subseq n))) atTop (𝓝 (f k t))

private noncomputable def buildDiag {E : Type*} [NormedAddCommGroup E] (f : ℕ → BoundedPCZ E)
    (hf : ∀ k, IsZAlmostAutomorphic (f k)) (s' : ℕ → ℤ) :
    ∀ k : ℕ, DiagStep E f s' k
  | 0 =>
    let h := (isZAlmostAutomorphic_iff.mp (hf 0)).2 s'
    let hft := (Classical.choose_spec h).2
    let hlim := Classical.choose_spec hft
    ⟨Classical.choose h, (Classical.choose_spec h).1, Classical.choose hft,
      fun t ↦ (hlim t).1, fun t ↦ (hlim t).2⟩
  | k + 1 =>
    let prev := buildDiag f hf s' k
    let h := (isZAlmostAutomorphic_iff.mp (hf (k + 1))).2 (s' ∘ prev.subseq)
    let hft := (Classical.choose_spec h).2
    let hlim := Classical.choose_spec hft
    ⟨prev.subseq ∘ Classical.choose h, prev.strictMono.comp (Classical.choose_spec h).1,
      Classical.choose hft, fun t ↦ (hlim t).1, fun t ↦ (hlim t).2⟩

private lemma diag_factor_tail {E : Type*} [NormedAddCommGroup E] (f : ℕ → BoundedPCZ E)
    (hf : ∀ k, IsZAlmostAutomorphic (f k)) (s' : ℕ → ℤ) (k : ℕ) :
    ∀ d : ℕ, ∃ β : ℕ → ℕ, (∀ m : ℕ, m ≤ β m) ∧
      (buildDiag f hf s' (k + d)).subseq = (buildDiag f hf s' k).subseq ∘ β
  | 0 => ⟨id, fun _ ↦ le_rfl, rfl⟩
  | d + 1 => by
    obtain ⟨β, hβ_ge, hβ_eq⟩ := diag_factor_tail f hf s' k d
    let prev := buildDiag f hf s' (k + d)
    let h := (isZAlmostAutomorphic_iff.mp (hf (k + d + 1))).2 (s' ∘ prev.subseq)
    let α := Classical.choose h
    refine ⟨β ∘ α, fun m ↦ ((Classical.choose_spec h).1.id_le m).trans (hβ_ge (α m)), ?_⟩
    have hstep : (buildDiag f hf s' (k + (d + 1))).subseq = prev.subseq ∘ α := rfl
    rw [hstep, hβ_eq, Function.comp_assoc]

private lemma exists_diag_subseq {E : Type*} [NormedAddCommGroup E] (f : ℕ → BoundedPCZ E)
    (hf : ∀ k : ℕ, IsZAlmostAutomorphic (f k)) (s' : ℕ → ℤ) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ ∃ ftilde : ℕ → ℝ → E, ∀ k : ℕ, ∀ t : ℝ,
      Tendsto (fun n ↦ f k (t + s' (η n))) atTop (𝓝 (ftilde k t)) ∧
      Tendsto (fun n ↦ ftilde k (t - s' (η n))) atTop (𝓝 (f k t)) := by
  let D := buildDiag f hf s'
  let η : ℕ → ℕ := fun n ↦ (D n).subseq n
  have hη : StrictMono η := strictMono_nat_of_lt_succ fun n ↦ by
    let prev := buildDiag f hf s' n
    let h := (isZAlmostAutomorphic_iff.mp (hf (n + 1))).2 (s' ∘ prev.subseq)
    have hsub : (D (n + 1)).subseq = prev.subseq ∘ Classical.choose h := rfl
    have hlt : n < Classical.choose h (n + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self n) ((Classical.choose_spec h).1.id_le (n + 1))
    change prev.subseq n < (D (n + 1)).subseq (n + 1)
    rw [hsub, Function.comp_apply]
    exact prev.strictMono hlt
  refine ⟨η, hη, fun k ↦ (D k).ftilde, fun k t ↦ ?_⟩
  have hmem : ∀ n ≥ k, ∃ m ≥ n, η n = (D k).subseq m := fun n hn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨β, hβ_ge, hβ_eq⟩ := diag_factor_tail f hf s' k d
    refine ⟨β (k + d), hβ_ge (k + d), ?_⟩
    change (buildDiag f hf s' (k + d)).subseq (k + d) = _
    rw [hβ_eq, Function.comp_apply]
  choose idx hidx_ge hidx_eq using hmem
  have h_tend : Tendsto (fun n ↦ if h : k ≤ n then idx n h else 0) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨max k N, fun n hn ↦ by
      have hkn : k ≤ n := (le_max_left k N).trans hn
      split_ifs
      exact ((le_max_right k N).trans hn).trans (hidx_ge n hkn)⟩
  refine ⟨(((D k).tendsto_fwd t).comp h_tend).congr' ?_,
    (((D k).tendsto_bwd t).comp h_tend).congr' ?_⟩ <;>
  · filter_upwards [eventually_ge_atTop k] with n hn
    simp only [Function.comp_apply]
    split_ifs with h_le
    · rw [← hidx_eq n hn]
    · exact absurd hn h_le

/-- The set of `ℤ`-almost automorphic functions is closed in `BoundedPCZ E` when `E` is complete
(Theorem `BanachZAA`). -/
theorem boundedZAA_isClosed {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] :
    IsClosed {f : BoundedPCZ E | IsZAlmostAutomorphic (f : ℝ → E)} := by
  refine isSeqClosed_iff_isClosed.mp fun f_seq g hf_seq hlim ↦ ?_
  change IsZAlmostAutomorphic (g : ℝ → E)
  rw [isZAlmostAutomorphic_iff]
  refine ⟨g.piecewiseContinuousZ, fun s' ↦ ?_⟩
  obtain ⟨η, hη, ftilde, hdiag⟩ := exists_diag_subseq f_seq hf_seq s'
  have hcau : ∀ t : ℝ, CauchySeq (fun k ↦ ftilde k t) := fun t ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hlim.cauchySeq) ε hε
    refine ⟨N, fun k hk l hl ↦ (le_of_tendsto ((hdiag k t).1.dist (hdiag l t).1)
      (Eventually.of_forall fun _ ↦ BoundedPCZ.dist_coe_le_dist _ _ _)).trans_lt (hN k hk l hl)⟩
  choose gtilde hgtilde using fun t ↦ cauchySeq_tendsto_of_complete (hcau t)
  have hdiff_unif : ∀ k : ℕ, ∀ u : ℝ, dist (ftilde k u) (gtilde u) ≤ dist (f_seq k) g :=
    fun k u ↦ le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hgtilde u))
      (tendsto_const_nhds.dist hlim) (Eventually.of_forall fun l ↦
        le_of_tendsto ((hdiag k u).1.dist (hdiag l u).1)
          (Eventually.of_forall fun _ ↦ BoundedPCZ.dist_coe_le_dist _ _ _))
  refine ⟨η, hη, gtilde, fun t ↦ ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)).exists
    filter_upwards [Metric.tendsto_nhds.mp (hdiag k t).1 (ε / 3) (by positivity)] with n hn
    have h1 : dist (g (t + s' (η n))) (f_seq k (t + s' (η n))) < ε / 3 := by
      rw [dist_comm]; exact (BoundedPCZ.dist_coe_le_dist _ _ _).trans_lt hk
    have h3 : dist (ftilde k t) (gtilde t) < ε / 3 := (hdiff_unif k t).trans_lt hk
    calc dist (g (t + s' (η n))) (gtilde t)
        ≤ dist (g (t + s' (η n))) (f_seq k (t + s' (η n))) +
            dist (f_seq k (t + s' (η n))) (gtilde t) := dist_triangle _ _ _
      _ ≤ dist (g (t + s' (η n))) (f_seq k (t + s' (η n))) +
            (dist (f_seq k (t + s' (η n))) (ftilde k t) + dist (ftilde k t) (gtilde t)) := by
          gcongr; exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  · obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)).exists
    filter_upwards [Metric.tendsto_nhds.mp (hdiag k t).2 (ε / 3) (by positivity)] with n hn
    have h1 : dist (gtilde (t - s' (η n))) (ftilde k (t - s' (η n))) < ε / 3 := by
      rw [dist_comm]; exact (hdiff_unif k (t - s' (η n))).trans_lt hk
    have h3 : dist (f_seq k t) (g t) < ε / 3 := (BoundedPCZ.dist_coe_le_dist _ _ _).trans_lt hk
    calc dist (gtilde (t - s' (η n))) (g t)
        ≤ dist (gtilde (t - s' (η n))) (ftilde k (t - s' (η n))) +
            dist (ftilde k (t - s' (η n))) (g t) := dist_triangle _ _ _
      _ ≤ dist (gtilde (t - s' (η n))) (ftilde k (t - s' (η n))) +
            (dist (ftilde k (t - s' (η n))) (f_seq k t) + dist (f_seq k t) (g t)) := by
          gcongr; exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

/-- The algebraic submodule of bounded `ℤ`-almost automorphic functions inside `BoundedPCZ E`. -/
def boundedZAASubmodule (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (BoundedPCZ E) where
  carrier := {f | IsZAlmostAutomorphic (f : ℝ → E)}
  zero_mem' := by
    change IsZAlmostAutomorphic (⇑(0 : BoundedPCZ E))
    rw [show (⇑(0 : BoundedPCZ E)) = fun _ ↦ 0 from funext BoundedPCZ.zero_apply]
    exact isZAlmostAutomorphic_const (0 : E)
  add_mem' {f g} hf hg := by
    change IsZAlmostAutomorphic (⇑(f + g))
    rw [show (⇑(f + g)) = (⇑f) + (⇑g) from funext (BoundedPCZ.add_apply f g)]
    exact hf.add hg
  smul_mem' c {f} hf := by
    change IsZAlmostAutomorphic (⇑(c • f))
    rw [show (⇑(c • f)) = c • (⇑f) from funext (BoundedPCZ.smul_apply c f)]
    exact hf.smul c

@[simp]
theorem mem_boundedZAASubmodule {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : BoundedPCZ E) :
    f ∈ boundedZAASubmodule 𝕜 E ↔ IsZAlmostAutomorphic (f : ℝ → E) := by rfl

/-- The closed submodule of bounded `ℤ`-almost automorphic functions inside `BoundedPCZ E`
(Theorem `BanachZAA`). -/
def boundedZAAClosedSubmodule (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] : ClosedSubmodule 𝕜 (BoundedPCZ E) where
  toSubmodule := boundedZAASubmodule 𝕜 E
  isClosed' := boundedZAA_isClosed (E := E)

@[simp]
theorem mem_boundedZAA_submodule {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (f : BoundedPCZ E) :
    f ∈ boundedZAAClosedSubmodule 𝕜 E ↔ IsZAlmostAutomorphic (f : ℝ → E) := by rfl

/-- Completeness of `boundedZAAClosedSubmodule 𝕜 E` under the supremum norm when `E` is a Banach
space (Theorem `BanachZAA`). -/
theorem completeSpace_boundedZAA (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] :
    CompleteSpace (boundedZAAClosedSubmodule 𝕜 E) :=
  inferInstance

end CompletenessAndSubmodule

section BanachAlgebraAndPolynomials

/-- Non-unital `𝕜`-subalgebra of bounded `ℤ`-almost automorphic functions inside `BoundedPCZ E`
(Theorem `thm001`). -/
def boundedZAANonUnitalSubalgebra (𝕜 E : Type*) [NormedField 𝕜] [NonUnitalNormedRing E]
    [NormedSpace 𝕜 E] : NonUnitalSubalgebra 𝕜 (BoundedPCZ E) where
  carrier := {f | IsZAlmostAutomorphic (f : ℝ → E)}
  mul_mem' {f g} hf hg := by
    change IsZAlmostAutomorphic (⇑(f * g))
    rw [show (⇑(f * g)) = (⇑f) * (⇑g) from funext (BoundedPCZ.mul_apply f g)]
    exact hf.mul hg
  add_mem' {f g} hf hg := by
    change IsZAlmostAutomorphic (⇑(f + g))
    rw [show (⇑(f + g)) = (⇑f) + (⇑g) from funext (BoundedPCZ.add_apply f g)]
    exact hf.add hg
  zero_mem' := by
    change IsZAlmostAutomorphic (⇑(0 : BoundedPCZ E))
    rw [show (⇑(0 : BoundedPCZ E)) = fun _ ↦ 0 from funext BoundedPCZ.zero_apply]
    exact isZAlmostAutomorphic_const (0 : E)
  smul_mem' c {f} hf := by
    change IsZAlmostAutomorphic (⇑(c • f))
    rw [show (⇑(c • f)) = c • (⇑f) from funext (BoundedPCZ.smul_apply c f)]
    exact hf.smul c

@[simp]
theorem mem_boundedZAANonUnitalSubalgebra {𝕜 E : Type*} [NormedField 𝕜] [NonUnitalNormedRing E]
    [NormedSpace 𝕜 E] (f : BoundedPCZ E) :
    f ∈ boundedZAANonUnitalSubalgebra 𝕜 E ↔ IsZAlmostAutomorphic (f : ℝ → E) := by rfl

/-- Completeness of the non-unital Banach algebra `boundedZAANonUnitalSubalgebra 𝕜 E` when `E`
is complete (Theorem `thm001`). -/
theorem completeSpace_boundedZAANonUnitalSubalgebra (𝕜 E : Type*) [NormedField 𝕜]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    CompleteSpace (boundedZAANonUnitalSubalgebra 𝕜 E) :=
  (boundedZAA_isClosed (E := E)).isComplete.completeSpace_coe

/-- Unital `𝕜`-subalgebra of bounded `ℤ`-almost automorphic functions inside `BoundedPCZ E`
(Theorem `thm001` and Remark `Rem001`). -/
def boundedZAASubalgebra (𝕜 E : Type*) [NormedField 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] :
    Subalgebra 𝕜 (BoundedPCZ E) where
  carrier := {f | IsZAlmostAutomorphic (f : ℝ → E)}
  mul_mem' {f g} hf hg := by
    change IsZAlmostAutomorphic (⇑(f * g))
    rw [show (⇑(f * g)) = (⇑f) * (⇑g) from funext (BoundedPCZ.mul_apply f g)]
    exact hf.mul hg
  one_mem' := by
    change IsZAlmostAutomorphic (⇑(1 : BoundedPCZ E))
    rw [show (⇑(1 : BoundedPCZ E)) = fun _ ↦ 1 from funext BoundedPCZ.one_apply]
    exact isZAlmostAutomorphic_const (1 : E)
  add_mem' {f g} hf hg := by
    change IsZAlmostAutomorphic (⇑(f + g))
    rw [show (⇑(f + g)) = (⇑f) + (⇑g) from funext (BoundedPCZ.add_apply f g)]
    exact hf.add hg
  zero_mem' := by
    change IsZAlmostAutomorphic (⇑(0 : BoundedPCZ E))
    rw [show (⇑(0 : BoundedPCZ E)) = fun _ ↦ 0 from funext BoundedPCZ.zero_apply]
    exact isZAlmostAutomorphic_const (0 : E)
  algebraMap_mem' c := by
    change IsZAlmostAutomorphic (⇑(algebraMap 𝕜 (BoundedPCZ E) c))
    rw [show (⇑(algebraMap 𝕜 (BoundedPCZ E) c)) = fun _ ↦ algebraMap 𝕜 E c from
      funext (BoundedPCZ.algebraMap_apply c)]
    exact isZAlmostAutomorphic_const (algebraMap 𝕜 E c)

@[simp]
theorem mem_boundedZAA_subalgebra {𝕜 E : Type*} [NormedField 𝕜] [NormedRing E]
    [NormedAlgebra 𝕜 E] (f : BoundedPCZ E) :
    f ∈ boundedZAASubalgebra 𝕜 E ↔ IsZAlmostAutomorphic (f : ℝ → E) := by rfl

/-- Completeness of the unital Banach algebra `boundedZAASubalgebra 𝕜 E` when `E` is complete
(Theorem `thm001`). -/
theorem completeSpace_boundedZAA_subalgebra (𝕜 E : Type*) [NormedField 𝕜] [NormedRing E]
    [NormedAlgebra 𝕜 E] [CompleteSpace E] :
    CompleteSpace (boundedZAASubalgebra 𝕜 E) :=
  (boundedZAA_isClosed (E := E)).isComplete.completeSpace_coe

/-- Evaluating a multivariable polynomial `P : MvPolynomial σ 𝕜` on `ℤ`-almost automorphic
functions preserves `ℤ`-almost automorphy (unconditional form of Corollary `Cor001`). -/
theorem isZAlmostAutomorphic_mvPolynomial_aeval {𝕜 E σ : Type*} [NormedField 𝕜]
    [NormedCommRing E] [NormedAlgebra 𝕜 E] (P : MvPolynomial σ 𝕜) {f : σ → ℝ → E}
    (hf : ∀ i, IsZAlmostAutomorphic (f i)) :
    IsZAlmostAutomorphic (fun t : ℝ ↦ MvPolynomial.aeval (fun i ↦ f i t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using isZAlmostAutomorphic_const (algebraMap 𝕜 E a)
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp => simp_rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hf i)

/-- Evaluating a multivariable polynomial `P : MvPolynomial σ 𝕜` on bounded `ℤ`-almost automorphic
functions preserves bounded `ℤ`-almost automorphy (Corollary `Cor001`). -/
theorem isBoundedZAlmostAutomorphic_mvPolynomial_aeval {𝕜 E σ : Type*} [NormedField 𝕜]
    [NormedCommRing E] [NormedAlgebra 𝕜 E] (P : MvPolynomial σ 𝕜) {f : σ → ℝ → E}
    (hf : ∀ i, IsBoundedZAlmostAutomorphic (f i)) :
    IsBoundedZAlmostAutomorphic (fun t : ℝ ↦ MvPolynomial.aeval (fun i ↦ f i t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C] using isBoundedZAlmostAutomorphic_const (algebraMap 𝕜 E a)
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp => simp_rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hf i)

end BanachAlgebraAndPolynomials

end AlgebraicAndBanachStructure

/-! ### Characterization of Compact Almost Automorphic Functions (`KAA = ℤAA ∩ UC`) -/

section CompactnessCharacterization

/-- **Chávez–Quiñones characterization of compact almost automorphy**: a function `f : ℝ → E` is
compact almost automorphic if and only if it is `ℤ`-almost automorphic and uniformly continuous,
proved unconditionally without assuming boundedness (Theorem `charCaa`). -/
theorem isCompactAlmostAutomorphic_iff_isZAlmostAutomorphic_and_uniformContinuous
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    IsCompactAlmostAutomorphic f ↔ IsZAlmostAutomorphic f ∧ UniformContinuous f := by
  rw [isCompactAlmostAutomorphic_iff_isAlmostAutomorphic_and_uniformContinuous]
  refine ⟨fun ⟨haa, huc⟩ ↦ ⟨isZAlmostAutomorphic_of_isAlmostAutomorphic haa, huc⟩,
    fun ⟨hz, huc⟩ ↦ ⟨?_, huc⟩⟩
  rw [isAlmostAutomorphic_iff]
  refine ⟨huc.continuous, fun s' ↦ ?_⟩
  have hmem_Icc : ∀ n : ℕ, s' n - (⌊s' n⌋ : ℝ) ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨sub_nonneg.mpr (Int.floor_le (s' n)), by linarith [Int.lt_floor_add_one (s' n)]⟩
  obtain ⟨t₀, _, ψ, hψ_mono, ht₀_lim⟩ := isCompact_Icc.isSeqCompact hmem_Icc
  obtain ⟨α, hα_mono, ftilde, hlim⟩ := (isZAlmostAutomorphic_iff.mp hz).2 (fun n ↦ ⌊s' (ψ n)⌋)
  let φ : ℕ → ℕ := ψ ∘ α
  have hr_lim : Tendsto (fun n ↦ s' (φ n) - (⌊s' (φ n)⌋ : ℝ)) atTop (𝓝 t₀) :=
    ht₀_lim.comp hα_mono.tendsto_atTop
  have huc_ft : UniformContinuous ftilde := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun u v huv ↦ (le_of_tendsto ((hlim u).1.dist (hlim v).1)
      (Eventually.of_forall fun n ↦
        (hδf (by simpa [Real.dist_eq] using huv)).le)).trans_lt (half_lt_self hε)⟩
  refine ⟨φ, hψ_mono.comp hα_mono, fun t ↦ ftilde (t + t₀), fun t ↦
    ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hr_lim δ hδ,
      Metric.tendsto_nhds.mp (hlim (t + t₀)).1 (ε / 2) (half_pos hε)] with n hn1 hn2
    have hA : dist (f (t + s' (φ n))) (f (t + t₀ + (⌊s' (φ n)⌋ : ℝ))) < ε / 2 := hδf (by
      rw [Real.dist_eq] at hn1 ⊢
      have heq : t + s' (φ n) - (t + t₀ + (⌊s' (φ n)⌋ : ℝ)) = s' (φ n) - (⌊s' (φ n)⌋ : ℝ) - t₀ :=
        by ring
      rwa [heq])
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hA hn2) |>.trans_eq (add_halves ε)
  · obtain ⟨δ, hδ, hδft⟩ := Metric.uniformContinuous_iff.mp huc_ft (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hr_lim δ hδ,
      Metric.tendsto_nhds.mp (hlim t).2 (ε / 2) (half_pos hε)] with n hn1 hn2
    have hA : dist (ftilde (t - s' (φ n) + t₀)) (ftilde (t - (⌊s' (φ n)⌋ : ℝ))) < ε / 2 :=
      hδft (by
        rw [Real.dist_eq] at hn1 ⊢
        have heq : t - s' (φ n) + t₀ - (t - (⌊s' (φ n)⌋ : ℝ)) =
            -(s' (φ n) - (⌊s' (φ n)⌋ : ℝ) - t₀) := by ring
        rwa [heq, abs_neg])
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hA hn2) |>.trans_eq (add_halves ε)

end CompactnessCharacterization

end Papers.arxiv_2406_08088
