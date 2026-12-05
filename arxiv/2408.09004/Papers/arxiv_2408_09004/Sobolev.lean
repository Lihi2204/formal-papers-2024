module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v1), https://arxiv.org/abs/2408.09004v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.WeakDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# The $(s, 2)$-Sobolev Hilbert Space $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$

This module formalizes Section 2.3 of `arXiv:2408.09004v1`:
the $(s, 2)$-Sobolev Hilbert space $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ indexed by
multi-indices $|k|_\infty \le s$, its complete inner-product and Borel structure, its exact
Fourier-multiplier norm expansion, smooth periodic embedding, and canonical continuous
representative evaluation `SobolevTorus.eval`.

## Main declarations

* `Papers.arxiv_2408_09004.MemSobolevTorus`, `Papers.arxiv_2408_09004.sobolevModeWeight`,
  `Papers.arxiv_2408_09004.SobolevTorus`: the $(s, 2)$-Sobolev Hilbert space
  $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$.
* `Papers.arxiv_2408_09004.SobolevTorus.inner_eq_sum_weakPartial`,
  `Papers.arxiv_2408_09004.SobolevTorus.hasSum_sobolev_norm_sq`,
  `Papers.arxiv_2408_09004.SobolevTorus.norm_sq_eq_tsum`: Sobolev inner product and Parseval
  norm identity.
* `Papers.arxiv_2408_09004.SobolevTorus.ofSmoothFun`,
  `Papers.arxiv_2408_09004.SobolevTorus.eval`,
  `Papers.arxiv_2408_09004.SobolevTorus.hasSum_eval_of_summable`: smooth embedding and canonical
  continuous representative evaluation.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v1`), Section 2.3
  (`\label{sec:Sobolev}`, `main.tex:230-243`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Real

/-- Membership predicate for $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$: every mixed partial
derivative $\partial^k u$ with $|k|_\infty \le s$ exists weakly in
$L^2(\mathbb{T}^d, \mathbb{R})$. -/
def MemSobolevTorus {d : ℕ} (s : ℕ) (u : L2RealTorus d) : Prop :=
  ∀ k : Fin d → ℕ, (∀ i : Fin d, k i ≤ s) → ∃ g : L2RealTorus d, HasWeakMixedPartial k u g

theorem memSobolevTorus_def {d : ℕ} (s : ℕ) (u : L2RealTorus d) :
    MemSobolevTorus s u ↔
      ∀ k : Fin d → ℕ, (∀ i : Fin d, k i ≤ s) → ∃ g : L2RealTorus d, HasWeakMixedPartial k u g :=
  by rfl

/-- Multi-index weight
$\sum_{k \in \mathbb{N}_0^d : |k|_\infty \le s} \prod_{j=1}^d (2\pi m_j)^{2k_j}$ appearing in the
Fourier expansion of $\|u\|_{\mathcal{H}^s}^2$. -/
def sobolevModeWeight {d : ℕ} (s : ℕ) (m : Fin d → ℤ) : ℝ :=
  ∑ k : Fin d → Fin (s + 1), ‖derivSymbol (fun i ↦ (k i).1) m‖ ^ 2

theorem sobolevModeWeight_def {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    sobolevModeWeight s m = ∑ k : Fin d → Fin (s + 1), ‖derivSymbol (fun i ↦ (k i).1) m‖ ^ 2 := by
  rfl

theorem sobolevModeWeight_nonneg {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    0 ≤ sobolevModeWeight s m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem one_le_sobolevModeWeight {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    1 ≤ sobolevModeWeight s m := by
  rw [sobolevModeWeight_def]
  have h0 : ‖derivSymbol (fun _ : Fin d ↦ ((0 : Fin (s + 1)).1)) m‖ ^ 2 = 1 := by
    change ‖derivSymbol (0 : Fin d → ℕ) m‖ ^ 2 = 1
    simp
  rw [← h0]
  exact Finset.single_le_sum
    (f := fun k : Fin d → Fin (s + 1) ↦ ‖derivSymbol (fun i ↦ (k i).1) m‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin d → Fin (s + 1)))

theorem memSobolevTorus_iff_summable {d : ℕ} (s : ℕ) (u : L2RealTorus d) :
    MemSobolevTorus s u ↔
      Summable fun m : Fin d → ℤ ↦ sobolevModeWeight s m * ‖realFourierCoeff u m‖ ^ 2 := by
  constructor
  · intro hu
    have hall : ∀ k : Fin d → Fin (s + 1),
        Summable fun m : Fin d → ℤ ↦
          ‖derivSymbol (fun i ↦ (k i).1) m‖ ^ 2 * ‖realFourierCoeff u m‖ ^ 2 := by
      intro k
      exact (exists_hasWeakMixedPartial_iff _ u).1
        (hu (fun i ↦ (k i).1) fun i ↦ Nat.lt_succ_iff.1 (k i).2)
    refine (summable_sum fun k (_ : k ∈ Finset.univ) ↦ hall k).congr fun m ↦ ?_
    rw [sobolevModeWeight, Finset.sum_mul]
  · intro hsum k hk
    rw [exists_hasWeakMixedPartial_iff]
    let kFin : Fin d → Fin (s + 1) := fun i ↦ ⟨k i, Nat.lt_succ_of_le (hk i)⟩
    have hnn (m : Fin d → ℤ) : 0 ≤ ‖derivSymbol k m‖ ^ 2 * ‖realFourierCoeff u m‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine Summable.of_nonneg_of_le hnn (fun m ↦ ?_) hsum
    have hle : ‖derivSymbol k m‖ ^ 2 ≤ sobolevModeWeight s m := by
      change ‖derivSymbol (fun i ↦ (kFin i).1) m‖ ^ 2 ≤ _
      exact Finset.single_le_sum
        (f := fun j : Fin d → Fin (s + 1) ↦ ‖derivSymbol (fun i ↦ (j i).1) m‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ kFin)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- **The $(s, 2)$-Sobolev Hilbert space $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$** from
Section 2.3 of `arXiv:2408.09004v1`, consisting of all $u \in L^2(\mathbb{T}^d, \mathbb{R})$ whose
weak mixed partials $\partial^k u$ belong to $L^2(\mathbb{T}^d, \mathbb{R})$ for all
$|k|_\infty \le s$. -/
@[ext]
structure SobolevTorus (d s : ℕ) : Type where
  /-- Underlying element of $L^2(\mathbb{T}^d, \mathbb{R})$. -/
  toL2 : L2RealTorus d
  /-- Existence of weak mixed partials $\partial^k u \in L^2$ for all $|k|_\infty \le s$. -/
  mem : MemSobolevTorus s toL2

namespace SobolevTorus

variable {d s : ℕ}

theorem toL2_injective :
    Function.Injective (SobolevTorus.toL2 : SobolevTorus d s → L2RealTorus d) :=
  fun _ _ h ↦ SobolevTorus.ext h

/-- The weak mixed partial derivative $\partial^k u \in L^2(\mathbb{T}^d, \mathbb{R})$ of
`u : SobolevTorus d s` for `∀ i, k i ≤ s`. -/
def weakPartial (u : SobolevTorus d s) (k : Fin d → ℕ) (hk : ∀ i : Fin d, k i ≤ s) :
    L2RealTorus d :=
  (u.mem k hk).choose

theorem hasWeakMixedPartial_weakPartial (u : SobolevTorus d s) (k : Fin d → ℕ)
    (hk : ∀ i : Fin d, k i ≤ s) :
    HasWeakMixedPartial k u.toL2 (u.weakPartial k hk) :=
  (u.mem k hk).choose_spec

@[simp]
theorem realFourierCoeff_weakPartial (u : SobolevTorus d s) (k : Fin d → ℕ)
    (hk : ∀ i : Fin d, k i ≤ s) (m : Fin d → ℤ) :
    realFourierCoeff (u.weakPartial k hk) m = derivSymbol k m * realFourierCoeff u.toL2 m :=
  (hasWeakMixedPartial_iff_fourier k u.toL2 (u.weakPartial k hk)).1
    (u.hasWeakMixedPartial_weakPartial k hk) m

@[simp]
theorem weakPartial_zero (u : SobolevTorus d s) :
    u.weakPartial 0 (fun _ ↦ Nat.zero_le s) = u.toL2 :=
  (u.hasWeakMixedPartial_weakPartial 0 (fun _ ↦ Nat.zero_le s)).unique
    (hasWeakMixedPartial_zero u.toL2)

instance instZero : Zero (SobolevTorus d s) :=
  ⟨⟨0, (memSobolevTorus_iff_summable s 0).2 (by simp)⟩⟩

instance instAdd : Add (SobolevTorus d s) :=
  ⟨fun u v ↦ ⟨u.toL2 + v.toL2, by
    rw [memSobolevTorus_iff_summable]
    have hu := (memSobolevTorus_iff_summable s u.toL2).1 u.mem
    have hv := (memSobolevTorus_iff_summable s v.toL2).1 v.mem
    have hnn (m : Fin d → ℤ) :
        0 ≤ sobolevModeWeight s m * ‖realFourierCoeff (u.toL2 + v.toL2) m‖ ^ 2 :=
      mul_nonneg (sobolevModeWeight_nonneg s m) (sq_nonneg _)
    refine Summable.of_nonneg_of_le hnn (fun m ↦ ?_) ((hu.add hv).mul_left 2)
    rw [realFourierCoeff_add]
    have hw := sobolevModeWeight_nonneg s m
    have htri : ‖realFourierCoeff u.toL2 m + realFourierCoeff v.toL2 m‖ ^ 2 ≤
        2 * (‖realFourierCoeff u.toL2 m‖ ^ 2 + ‖realFourierCoeff v.toL2 m‖ ^ 2) := by
      have hle := norm_add_le (realFourierCoeff u.toL2 m) (realFourierCoeff v.toL2 m)
      nlinarith [norm_nonneg (realFourierCoeff u.toL2 m + realFourierCoeff v.toL2 m),
        sq_nonneg (‖realFourierCoeff u.toL2 m‖ - ‖realFourierCoeff v.toL2 m‖)]
    nlinarith⟩⟩

instance instNeg : Neg (SobolevTorus d s) :=
  ⟨fun u ↦ ⟨-u.toL2, by
    rw [memSobolevTorus_iff_summable]
    refine ((memSobolevTorus_iff_summable s u.toL2).1 u.mem).congr fun m ↦ ?_
    simp⟩⟩

instance instSub : Sub (SobolevTorus d s) :=
  ⟨fun u v ↦ ⟨u.toL2 - v.toL2, by rw [sub_eq_add_neg]; exact (u + -v).mem⟩⟩

instance instSMulReal : SMul ℝ (SobolevTorus d s) :=
  ⟨fun c u ↦ ⟨c • u.toL2, by
    rw [memSobolevTorus_iff_summable]
    refine (((memSobolevTorus_iff_summable s u.toL2).1 u.mem).mul_left (c ^ 2)).congr fun m ↦ ?_
    rw [realFourierCoeff_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring⟩⟩

instance instSMulNat : SMul ℕ (SobolevTorus d s) := ⟨fun n u ↦ (n : ℝ) • u⟩
instance instSMulInt : SMul ℤ (SobolevTorus d s) := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem toL2_zero : (0 : SobolevTorus d s).toL2 = 0 := by rfl
@[simp] theorem toL2_add (u v : SobolevTorus d s) : (u + v).toL2 = u.toL2 + v.toL2 := by rfl
@[simp] theorem toL2_neg (u : SobolevTorus d s) : (-u).toL2 = -u.toL2 := by rfl
@[simp] theorem toL2_sub (u v : SobolevTorus d s) : (u - v).toL2 = u.toL2 - v.toL2 := by rfl
@[simp] theorem toL2_smul (c : ℝ) (u : SobolevTorus d s) : (c • u).toL2 = c • u.toL2 := by rfl

instance instAddCommGroup : AddCommGroup (SobolevTorus d s) :=
  toL2_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℝ) • u.toL2 = n • u.toL2; exact Nat.cast_smul_eq_nsmul ℝ n u.toL2)
    (fun u n ↦ by change (n : ℝ) • u.toL2 = n • u.toL2; exact Int.cast_smul_eq_zsmul ℝ n u.toL2)

instance instModuleReal : Module ℝ (SobolevTorus d s) :=
  toL2_injective.module ℝ ⟨⟨toL2, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Linear jet embedding $u \mapsto (\partial^k u)_{|k|_\infty \le s}$ into the finite
$\ell^2$-product of $L^2(\mathbb{T}^d, \mathbb{R})$. -/
def jetEmbed : SobolevTorus d s →ₗ[ℝ]
    PiLp 2 (fun _ : Fin d → Fin (s + 1) ↦ L2RealTorus d) where
  toFun u := WithLp.toLp 2 fun k ↦
    u.weakPartial (fun i ↦ (k i).1) (fun i ↦ Nat.lt_succ_iff.1 (k i).2)
  map_add' u v := by
    ext k : 1
    apply eq_of_realFourierCoeff_eq
    intro m
    simp [realFourierCoeff_add, mul_add]
  map_smul' c u := by
    ext k : 1
    apply eq_of_realFourierCoeff_eq
    intro m
    simp
    ring

theorem jetEmbed_apply (u : SobolevTorus d s) (k : Fin d → Fin (s + 1)) :
    jetEmbed u k = u.weakPartial (fun i ↦ (k i).1) (fun i ↦ Nat.lt_succ_iff.1 (k i).2) := by
  rfl

theorem jetEmbed_injective : Function.Injective (jetEmbed : SobolevTorus d s → _) := by
  intro u v h
  apply SobolevTorus.ext
  let zIdx : Fin d → Fin (s + 1) := 0
  have h0 : jetEmbed u zIdx = jetEmbed v zIdx := congrFun (congrArg WithLp.ofLp h) zIdx
  rw [jetEmbed_apply, jetEmbed_apply] at h0
  have hu0 : u.weakPartial (fun i ↦ (zIdx i).1) (fun i ↦ Nat.lt_succ_iff.1 (zIdx i).2) = u.toL2 :=
    weakPartial_zero u
  have hv0 : v.weakPartial (fun i ↦ (zIdx i).1) (fun i ↦ Nat.lt_succ_iff.1 (zIdx i).2) = v.toL2 :=
    weakPartial_zero v
  exact hu0.symm.trans (h0.trans hv0)

instance instNormedAddCommGroup : NormedAddCommGroup (SobolevTorus d s) :=
  fast_instance% NormedAddCommGroup.induced _ _ jetEmbed jetEmbed_injective

instance instNormedSpace : NormedSpace ℝ (SobolevTorus d s) :=
  fast_instance% NormedSpace.induced ℝ _ _ jetEmbed

instance instInnerProductSpace : InnerProductSpace ℝ (SobolevTorus d s) :=
  fast_instance% InnerProductSpace.induced (jetEmbed (d := d) (s := s))

/-- The inner product on $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ equals
$\sum_{k \in \mathbb{N}_0^d : |k|_\infty \le s} \langle \partial^k u, \partial^k v \rangle_{L^2}$
(matching Section 2.3 of `arXiv:2408.09004v1`). -/
theorem inner_eq_sum_weakPartial (u v : SobolevTorus d s) :
    ⟪u, v⟫_ℝ = ∑ k : Fin d → Fin (s + 1),
      ⟪u.weakPartial (fun i ↦ (k i).1) (fun i ↦ Nat.lt_succ_iff.1 (k i).2),
        v.weakPartial (fun i ↦ (k i).1) (fun i ↦ Nat.lt_succ_iff.1 (k i).2)⟫_ℝ := by
  have h : ⟪u, v⟫_ℝ = ⟪jetEmbed u, jetEmbed v⟫_ℝ := rfl
  rw [h, PiLp.inner_apply]
  rfl

/-- The squared norm $\|u\|_{\mathcal{H}^s}^2$ equals
$\sum_{k \in \mathbb{N}_0^d : |k|_\infty \le s} \|\partial^k u\|_{L^2}^2$. -/
theorem norm_sq_eq_sum_weakPartial (u : SobolevTorus d s) :
    ‖u‖ ^ 2 = ∑ k : Fin d → Fin (s + 1),
      ‖u.weakPartial (fun i ↦ (k i).1) (fun i ↦ Nat.lt_succ_iff.1 (k i).2)‖ ^ 2 := by
  have h : ‖u‖ = ‖jetEmbed u‖ := rfl
  rw [h, PiLp.norm_sq_eq_of_L2]
  rfl

/-- Exact Parseval expansion of $\|u\|_{\mathcal{H}^s}^2$ in Fourier space. -/
theorem hasSum_sobolev_norm_sq (u : SobolevTorus d s) :
    HasSum (fun m : Fin d → ℤ ↦ sobolevModeWeight s m * ‖realFourierCoeff u.toL2 m‖ ^ 2)
      (‖u‖ ^ 2) := by
  rw [norm_sq_eq_sum_weakPartial]
  have hpart (k : Fin d → Fin (s + 1)) :
      HasSum (fun m : Fin d → ℤ ↦
        ‖derivSymbol (fun i ↦ (k i).1) m‖ ^ 2 * ‖realFourierCoeff u.toL2 m‖ ^ 2)
        (‖u.weakPartial (fun i ↦ (k i).1) (fun i ↦ Nat.lt_succ_iff.1 (k i).2)‖ ^ 2) := by
    refine (hasSum_norm_sq_realFourierCoeff _).congr_fun fun m ↦ ?_
    rw [realFourierCoeff_weakPartial, norm_mul, mul_pow]
  refine (hasSum_sum fun k (_ : k ∈ Finset.univ) ↦ hpart k).congr_fun fun m ↦ ?_
  rw [sobolevModeWeight, Finset.sum_mul]

theorem norm_sq_eq_tsum (u : SobolevTorus d s) :
    ‖u‖ ^ 2 = ∑' m : Fin d → ℤ, sobolevModeWeight s m * ‖realFourierCoeff u.toL2 m‖ ^ 2 :=
  (hasSum_sobolev_norm_sq u).tsum_eq.symm

theorem norm_weakPartial_le (u : SobolevTorus d s) (k : Fin d → ℕ)
    (hk : ∀ i : Fin d, k i ≤ s) : ‖u.weakPartial k hk‖ ≤ ‖u‖ := by
  let kFin : Fin d → Fin (s + 1) := fun i ↦ ⟨k i, Nat.lt_succ_of_le (hk i)⟩
  have hkeq : u.weakPartial k hk =
      u.weakPartial (fun i ↦ (kFin i).1) (fun i ↦ Nat.lt_succ_iff.1 (kFin i).2) := by
    congr
  have hsq : ‖u.weakPartial k hk‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hkeq, norm_sq_eq_sum_weakPartial]
    exact Finset.single_le_sum
      (f := fun j : Fin d → Fin (s + 1) ↦
        ‖u.weakPartial (fun i ↦ (j i).1) (fun i ↦ Nat.lt_succ_iff.1 (j i).2)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ kFin)
  nlinarith [norm_nonneg (u.weakPartial k hk), norm_nonneg u]

theorem norm_toL2_le (u : SobolevTorus d s) : ‖u.toL2‖ ≤ ‖u‖ := by
  rw [← weakPartial_zero u]
  exact norm_weakPartial_le u 0 (fun _ ↦ Nat.zero_le s)

/-- Continuous real-linear inclusion $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R}) \hookrightarrow
L^2(\mathbb{T}^d, \mathbb{R})$. -/
def toL2CLM : SobolevTorus d s →L[ℝ] L2RealTorus d :=
  LinearMap.mkContinuous
    { toFun := SobolevTorus.toL2
      map_add' := toL2_add
      map_smul' := toL2_smul }
    1 fun u ↦ by simpa using norm_toL2_le u

@[simp]
theorem toL2CLM_apply (u : SobolevTorus d s) : toL2CLM u = u.toL2 := by rfl

private theorem isometry_jetEmbed : Isometry (jetEmbed : SobolevTorus d s → _) :=
  AddMonoidHomClass.isometry_of_norm jetEmbed fun _ ↦ rfl

private theorem isClosed_range_jetEmbed :
    IsClosed (Set.range (jetEmbed : SobolevTorus d s → _)) := by
  let J := PiLp 2 (fun _ : Fin d → Fin (s + 1) ↦ L2RealTorus d)
  let zIdx : Fin d → Fin (s + 1) := 0
  have hrange : Set.range (jetEmbed : SobolevTorus d s → J) =
      {x : J | ∀ (k : Fin d → Fin (s + 1)) (φ : UnitAddTorus (Fin d) → ℝ), IsSmoothTorusFun φ →
        ∫ z, (x k) z * φ z = (-1 : ℝ) ^ (∑ i : Fin d, (k i).1) *
          ∫ z, (x zIdx) z * torusMixedPartial (fun i ↦ (k i).1) φ z} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩ k φ hφ
      have hk := (hasWeakMixedPartial_def _ _ _).1
        (u.hasWeakMixedPartial_weakPartial (fun i ↦ (k i).1)
          (fun i ↦ Nat.lt_succ_iff.1 (k i).2)) φ hφ
      have h0 : jetEmbed u zIdx = u.toL2 := (jetEmbed_apply u zIdx).trans (weakPartial_zero u)
      rwa [jetEmbed_apply, h0]
    · intro hx
      have hmem : MemSobolevTorus s (x zIdx) := by
        intro k hk
        let kFin : Fin d → Fin (s + 1) := fun i ↦ ⟨k i, Nat.lt_succ_of_le (hk i)⟩
        have hk_eq : (fun i : Fin d ↦ (kFin i).1) = k := rfl
        exact ⟨x kFin, (hasWeakMixedPartial_def _ _ _).2 fun φ hφ ↦ hk_eq ▸ hx kFin φ hφ⟩
      refine ⟨⟨x zIdx, hmem⟩, ?_⟩
      ext k : 1
      rw [jetEmbed_apply]
      exact (SobolevTorus.hasWeakMixedPartial_weakPartial ⟨x zIdx, hmem⟩
        (fun i ↦ (k i).1) (fun i ↦ Nat.lt_succ_iff.1 (k i).2)).unique
        ((hasWeakMixedPartial_def _ _ _).2 fun φ hφ ↦ hx k φ hφ)
  rw [hrange]
  have hcont_int {ψ : UnitAddTorus (Fin d) → ℝ} (hψ : IsSmoothTorusFun ψ) :
      Continuous (fun w : L2RealTorus d ↦ ∫ z : UnitAddTorus (Fin d), w z * ψ z) := by
    have hψc : Continuous ψ := hψ.continuous_torus
    let ψLp : L2RealTorus d := ContinuousMap.toLp 2 volume ℝ ⟨ψ, hψc⟩
    have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) ⟨ψ, hψc⟩
    have heq : (fun w : L2RealTorus d ↦ ∫ z : UnitAddTorus (Fin d), w z * ψ z) =
        fun w ↦ ⟪ψLp, w⟫_ℝ := by
      ext w
      rw [L2.inner_def]
      refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
      have hz' : (ψLp : UnitAddTorus (Fin d) → ℝ) z = ψ z := hz
      change w z * ψ z = ⟪(ψLp : UnitAddTorus (Fin d) → ℝ) z, w z⟫_ℝ
      rw [hz', RCLike.inner_apply, conj_trivial, mul_comm]
    rw [heq]
    exact (innerSL ℝ ψLp).continuous
  simp_rw [Set.ofPred_forall]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun φ ↦ isClosed_iInter fun hφ ↦ ?_
  refine isClosed_eq ?_ ?_
  · exact (hcont_int hφ).comp (PiLp.continuous_apply 2 _ k)
  · exact continuous_const.mul
      ((hcont_int (isSmoothTorusFun_torusMixedPartial _ hφ).1).comp
        (PiLp.continuous_apply 2 _ zIdx))

instance instCompleteSpace : CompleteSpace (SobolevTorus d s) :=
  completeSpace_iff_isComplete_univ.2 <|
    isometry_jetEmbed.isUniformInducing.isComplete_iff.1 <| by
      rw [Set.image_univ]
      exact isClosed_range_jetEmbed.isComplete

instance instSecondCountableTopology : SecondCountableTopology (SobolevTorus d s) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  exact Topology.IsInducing.secondCountableTopology
    (isometry_jetEmbed (d := d) (s := s)).isUniformInducing.isInducing

instance instMeasurableSpace : MeasurableSpace (SobolevTorus d s) := borel (SobolevTorus d s)
instance instBorelSpace : BorelSpace (SobolevTorus d s) := ⟨rfl⟩

/-- Construct an element of `SobolevTorus d s` from a smooth periodic function on
`UnitAddTorus (Fin d)`. -/
def ofSmoothFun (φ : UnitAddTorus (Fin d) → ℝ) (hφ : IsSmoothTorusFun φ) : SobolevTorus d s where
  toL2 := ContinuousMap.toLp 2 volume ℝ ⟨φ, hφ.continuous_torus⟩
  mem := by
    intro k _
    obtain ⟨hsk, hcoeffk⟩ := isSmoothTorusFun_torusMixedPartial k hφ
    have hcont0 : Continuous φ := hφ.continuous_torus
    have hcontk : Continuous (torusMixedPartial k φ) := hsk.continuous_torus
    refine ⟨ContinuousMap.toLp 2 volume ℝ ⟨torusMixedPartial k φ, hcontk⟩, ?_⟩
    rw [hasWeakMixedPartial_iff_fourier]
    intro m
    have hae0 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) ⟨φ, hcont0⟩
    have haek := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ)
      ⟨torusMixedPartial k φ, hcontk⟩
    have hc0 : realFourierCoeff (ContinuousMap.toLp 2 volume ℝ ⟨φ, hcont0⟩) m =
        mFourierCoeff (fun z ↦ (φ z : ℂ)) m := by
      rw [realFourierCoeff_eq_integral, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae (hae0.mono fun z hz ↦ ?_)
      have hz' : (ContinuousMap.toLp 2 volume ℝ ⟨φ, hcont0⟩ :
          UnitAddTorus (Fin d) → ℝ) z = φ z := hz
      change mFourier (-m) z * ((ContinuousMap.toLp 2 volume ℝ ⟨φ, hcont0⟩ :
          UnitAddTorus (Fin d) → ℝ) z : ℂ) = mFourier (-m) z • (φ z : ℂ)
      rw [hz', smul_eq_mul]
    have hck : realFourierCoeff (ContinuousMap.toLp 2 volume ℝ ⟨torusMixedPartial k φ, hcontk⟩) m =
        mFourierCoeff (fun z ↦ (torusMixedPartial k φ z : ℂ)) m := by
      rw [realFourierCoeff_eq_integral, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae (haek.mono fun z hz ↦ ?_)
      have hz' : (ContinuousMap.toLp 2 volume ℝ ⟨torusMixedPartial k φ, hcontk⟩ :
          UnitAddTorus (Fin d) → ℝ) z = torusMixedPartial k φ z := hz
      change mFourier (-m) z * ((ContinuousMap.toLp 2 volume ℝ ⟨torusMixedPartial k φ, hcontk⟩ :
          UnitAddTorus (Fin d) → ℝ) z : ℂ) = mFourier (-m) z • (torusMixedPartial k φ z : ℂ)
      rw [hz', smul_eq_mul]
    rw [hck, hc0, hcoeffk m]

@[simp]
theorem ofSmoothFun_toL2 (φ : UnitAddTorus (Fin d) → ℝ) (hφ : IsSmoothTorusFun φ) :
    (ofSmoothFun (s := s) φ hφ).toL2 = ContinuousMap.toLp 2 volume ℝ ⟨φ, hφ.continuous_torus⟩ := by
  rfl

/-- Canonical pointwise evaluation of `u : SobolevTorus d s`: if `u.toL2` admits a continuous
representative in `C(UnitAddTorus (Fin d), ℝ)` (which holds for **all** `u` when `d / 2 < s` by
Sobolev embedding / absolute Fourier summability), returns that unique continuous function;
otherwise `0`. -/
def eval (u : SobolevTorus d s) : UnitAddTorus (Fin d) → ℝ := by
  classical
  exact if h : ∃ f : C(UnitAddTorus (Fin d), ℝ), ContinuousMap.toLp 2 volume ℝ f = u.toL2
    then ⇑h.choose else 0

/-- Unique determination of `eval` on any continuous representative of `u.toL2`. -/
theorem eval_eq_of_continuous_rep {u : SobolevTorus d s} (f : C(UnitAddTorus (Fin d), ℝ))
    (hf : ContinuousMap.toLp 2 volume ℝ f = u.toL2) : u.eval = ⇑f := by
  classical
  have hex : ∃ g : C(UnitAddTorus (Fin d), ℝ), ContinuousMap.toLp 2 volume ℝ g = u.toL2 := ⟨f, hf⟩
  have heq : hex.choose = f :=
    ContinuousMap.toLp_injective (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (𝕜 := ℝ) (hex.choose_spec.trans hf.symm)
  simp [eval, hex, heq]

@[simp]
theorem eval_ofSmoothFun (φ : UnitAddTorus (Fin d) → ℝ) (hφ : IsSmoothTorusFun φ) :
    (ofSmoothFun (s := s) φ hφ).eval = φ :=
  eval_eq_of_continuous_rep (u := ofSmoothFun (s := s) φ hφ) ⟨φ, hφ.continuous_torus⟩ rfl

/-- Whenever `∑ m, ‖realFourierCoeff u.toL2 m‖ < ∞`, the Fourier series of `u` converges uniformly
to a continuous representative of `u.toL2`, and `u.eval x` equals the pointwise Fourier series sum
at every `x : UnitAddTorus (Fin d)`. -/
theorem hasSum_eval_of_summable {u : SobolevTorus d s}
    (hsum : Summable fun m : Fin d → ℤ ↦ ‖realFourierCoeff u.toL2 m‖) :
    Continuous u.eval ∧
      (∀ x : UnitAddTorus (Fin d),
        HasSum (fun m : Fin d → ℤ ↦ (realFourierCoeff u.toL2 m * mFourier m x).re) (u.eval x)) ∧
      (∀ x : UnitAddTorus (Fin d),
        HasSum (fun m : Fin d → ℤ ↦ realFourierCoeff u.toL2 m * mFourier m x)
          ((u.eval x : ℝ) : ℂ)) := by
  have hsum_c : Summable (fun m : Fin d → ℤ ↦ realFourierCoeff u.toL2 m • mFourier m) :=
    Summable.of_norm <| hsum.congr fun m ↦ by rw [norm_smul, mFourier_norm, mul_one]
  let F : C(UnitAddTorus (Fin d), ℂ) := ∑' m : Fin d → ℤ, realFourierCoeff u.toL2 m • mFourier m
  have hF_hasSum : HasSum (fun m : Fin d → ℤ ↦ realFourierCoeff u.toL2 m • mFourier m) F :=
    hsum_c.hasSum
  have hF_eval (x : UnitAddTorus (Fin d)) :
      HasSum (fun m : Fin d → ℤ ↦ realFourierCoeff u.toL2 m * mFourier m x) (F x) := by
    refine (hF_hasSum.map (ContinuousMap.evalCLM ℂ x)
      (ContinuousMap.evalCLM ℂ x).continuous).congr_fun fun m ↦ ?_
    simp [Function.comp_apply, smul_eq_mul]
  have hF_real (x : UnitAddTorus (Fin d)) : (F x).im = 0 := by
    have h1 := hF_eval x
    have h2 : HasSum (fun m : Fin d → ℤ ↦ conj (realFourierCoeff u.toL2 m * mFourier m x))
        (conj (F x)) :=
      (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasSum h1
    have hreindex : HasSum (fun m : Fin d → ℤ ↦ conj (realFourierCoeff u.toL2 (-m) *
        mFourier (-m) x)) (conj (F x)) :=
      (Equiv.neg (Fin d → ℤ)).hasSum_iff.2 h2
    have hcongr : (fun m : Fin d → ℤ ↦ conj (realFourierCoeff u.toL2 (-m) * mFourier (-m) x)) =
        fun m ↦ realFourierCoeff u.toL2 m * mFourier m x := funext fun m ↦ by
      rw [realFourierCoeff_neg_mode, mFourier_neg, map_mul, conj_conj, conj_conj]
    rw [hcongr] at hreindex
    have hc : conj (F x) = F x := hreindex.unique h1
    have h_im := congrArg Complex.im hc
    simp only [conj_im] at h_im
    linarith
  let f : C(UnitAddTorus (Fin d), ℝ) := ⟨fun x ↦ (F x).re, Complex.continuous_re.comp F.continuous⟩
  have hf_toC (x : UnitAddTorus (Fin d)) : ((f x : ℝ) : ℂ) = F x :=
    Complex.ext rfl (hF_real x).symm
  have hf_lp : ContinuousMap.toLp 2 volume ℝ f = u.toL2 := by
    apply eq_of_realFourierCoeff_eq
    intro m
    have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) f
    rw [realFourierCoeff_eq_integral]
    have hint : (∫ z : UnitAddTorus (Fin d),
          mFourier (-m) z * (ContinuousMap.toLp 2 volume ℝ f z : ℂ)) =
        mFourierCoeff (fun z ↦ ∑' n : Fin d → ℤ, realFourierCoeff u.toL2 n • mFourier n z) m := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
      have hz' : (ContinuousMap.toLp 2 volume ℝ f : UnitAddTorus (Fin d) → ℝ) z = f z := hz
      have hts : F z = ∑' n : Fin d → ℤ, realFourierCoeff u.toL2 n • mFourier n z := by
        simpa [smul_eq_mul] using (hF_eval z).tsum_eq.symm
      change mFourier (-m) z * ((ContinuousMap.toLp 2 volume ℝ f :
          UnitAddTorus (Fin d) → ℝ) z : ℂ) =
        mFourier (-m) z • ∑' n : Fin d → ℤ, realFourierCoeff u.toL2 n • mFourier n z
      rw [hz', hf_toC z, hts, smul_eq_mul]
    rw [hint, TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum m]
  have heval_eq : u.eval = ⇑f := eval_eq_of_continuous_rep f hf_lp
  refine ⟨heval_eq ▸ f.continuous, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [heval_eq]
    exact Complex.reCLM.hasSum (hF_eval x)
  · rw [heval_eq, hf_toC x]
    exact hF_eval x

end SobolevTorus

end Papers.arxiv_2408_09004
