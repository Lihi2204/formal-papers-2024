module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Splitting of homotopy
   idempotents revisited", arXiv:2408.02785 (v1), https://arxiv.org/abs/2408.02785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CWComplex
public import PaperLib.AlgebraicTopology.UniversalCover.Functoriality
public import PaperLib.Topology.CWComplex.MappingTelescope
public import Papers.arxiv_2408_02785.Defs
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence

import all PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.CWComplex.Classical.Covering
import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.Path

/-!
# Stage-Push Homotopies and the Universal Cover of the Mapping Telescope

This module formalizes the mapping-telescope stage-push machinery, basepoint-loop straightening via
the singleton homotopy extension property, and **Lemma 2.2** (`\label{UniversalCoverOfTel}`,
`main.tex` lines 154–164) of Jerzy Dydak, *Splitting of homotopy idempotents revisited*,
`arXiv:2408.02785v1`:

- Quotient-lift and cylinder-homotopy constructors (`telLift`, `telHomotopy`, `telescopeSeqMap`)
  and the ray-preserving stage-push deformation `stagePushHomotopy`.
- Basepoint-loop straightening `homotopicRel_singleton_of_evalAt_homotopic_refl`.
- **Lemma 2.2** (`universalCoverOfTel`, `universalCoverOfTel_self`), together with the canonical
  lift `universalCoverTelLift` and its deck-equivariant stage-inclusion bridge
  `universalCoverTelLift_incl_smul`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- Lemma 2.2 (`\label{UniversalCoverOfTel}`, `main.tex` lines 154–164): `universalLiftSeq`,
  `universalCoverTelProj`, `universalCoverTelLift`, `universalCoverTelLift_incl_smul`,
  `universalCoverTelLift_isWeakHomotopyEquivalence`, `universalCoverOfTel`,
  `universalCoverOfTel_self`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open AlgebraicTopology ContinuousMap Set Topology Topology.CWComplex Topology.RelCWComplex
  TauCeti
open scoped unitInterval

universe u v

/-! ### Part 1: Quotient-Lift Helpers, Stage-Push Homotopy, and Basepoint Straightening -/

section StagePush

variable {X Y : ℤ → Type u} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]

/-- Every connected Hausdorff CW complex is path-connected. -/
theorem pathConnectedSpace_of_connectedSpace_cwComplex {K : Type u} [TopologicalSpace K]
    [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K] : PathConnectedSpace K :=
  pathConnectedSpace_iff_univ.mpr (isOpen_univ.isConnected_iff_isPathConnected.mp isConnected_univ)

/-- Transporting a homotopy class forward along `γ` and back along `γ.symm` is the identity. -/
theorem transport_symm_cancel {A : Type u} [TopologicalSpace A] {N : Type*} [Fintype N]
    {a b : A} (γ : Path a b) (x : HomotopyGroup N A a) :
    homotopyGroupTransport γ.symm (homotopyGroupTransport γ x) = x := by
  rw [← Function.comp_apply (f := homotopyGroupTransport γ.symm),
    ← TauCeti.homotopyGroupTransport_trans,
    TauCeti.homotopyGroupTransport_congr (Path.Homotopic.trans_symm γ),
    TauCeti.homotopyGroupTransport_refl, id_eq]

/-- Stage inclusion of `Telescope f` agrees with the constant-sequence `doubleTelescopeIncl`. -/
theorem telescopeIncl_eq_double {K : Type u} [TopologicalSpace K] (f : C(K, K)) (n : ℤ) :
    telescopeIncl f n = doubleTelescopeIncl (fun _ : ℤ ↦ f) n := by
  ext x; rw [telescopeIncl_apply, doubleTelescopeIncl_apply]

private theorem doubleTelescopeRay_eq_mk_of_floor (f : ∀ n : ℤ, C(X n, X (n + 1)))
    (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1)) (r : ℝ) (n : ℤ) (t : I)
    (hfl : ⌊r⌋ = n) (ht : r - (n : ℝ) = (t : ℝ)) :
    doubleTelescopeRay f x₀ hx₀ r = DoubleMappingTelescope.mk f ⟨n, (x₀ n, t)⟩ := by
  rw [doubleTelescopeRay_apply]
  refine congrArg (DoubleMappingTelescope.mk f) (Sigma.ext hfl ?_)
  have h : ∀ (k : ℤ) (_ : k = n) (hk0 : 0 ≤ r - (k : ℝ)) (hk1 : r - (k : ℝ) ≤ 1),
      (⟨k, (x₀ k, ⟨r - (k : ℝ), hk0, hk1⟩)⟩ : DoubleTelescopePre X).2 ≍
        (⟨n, (x₀ n, t)⟩ : DoubleTelescopePre X).2 := by
    rintro _ rfl hk0 hk1; exact heq_of_eq (Prod.ext rfl (Subtype.ext ht))
  exact h ⌊r⌋ hfl (sub_nonneg.mpr (Int.floor_le r))
    (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)).le

/-- Evaluating `doubleTelescopeRay` at an integer `n : ℤ` gives the stage-`n` basepoint
`doubleTelescopeIncl f n (x₀ n)`. -/
theorem doubleTelescopeRay_intCast (f : ∀ n : ℤ, C(X n, X (n + 1)))
    (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1)) (n : ℤ) :
    doubleTelescopeRay f x₀ hx₀ (n : ℝ) = doubleTelescopeIncl f n (x₀ n) := by
  rw [doubleTelescopeIncl_apply]
  exact doubleTelescopeRay_eq_mk_of_floor f x₀ hx₀ (n : ℝ) n 0 (Int.floor_intCast n) (by simp)

private theorem telLift_factors {Z : Type*} [TopologicalSpace Z]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (φ : ∀ n : ℤ, C(X n × I, Z))
    (hφ : ∀ n x, φ n (x, 1) = φ (n + 1) (f n x, 0)) :
    Function.FactorsThrough
      (fun p : DoubleTelescopePre X ↦ φ p.1 p.2) (DoubleMappingTelescope.mk f) :=
  fun a b hab ↦ by
    have hrel : (DoubleTelescopeSetoid f).r a b := Quotient.exact hab
    clear hab
    induction hrel with
    | rel _ _ h => rcases h with ⟨n, x, rfl, rfl⟩; exact hφ n x
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Descend a compatible family of continuous maps `X n × I → Z` to `DoubleMappingTelescope f`. -/
def telLift {Z : Type*} [TopologicalSpace Z] (f : ∀ n : ℤ, C(X n, X (n + 1)))
    (φ : ∀ n : ℤ, C(X n × I, Z)) (hφ : ∀ n x, φ n (x, 1) = φ (n + 1) (f n x, 0)) :
    C(DoubleMappingTelescope f, Z) :=
  (DoubleMappingTelescope.isQuotientMap_mk f).lift
    ⟨fun p ↦ φ p.1 p.2, continuous_sigma fun n ↦ (φ n).continuous⟩ (telLift_factors f φ hφ)

/-- Evaluation of `telLift` on a quotient representative. -/
theorem telLift_mk {Z : Type*} [TopologicalSpace Z] (f : ∀ n : ℤ, C(X n, X (n + 1)))
    (φ : ∀ n : ℤ, C(X n × I, Z)) (hφ : ∀ n x, φ n (x, 1) = φ (n + 1) (f n x, 0))
    (n : ℤ) (x : X n) (t : I) :
    telLift f φ hφ (DoubleMappingTelescope.mk f ⟨n, (x, t)⟩) = φ n (x, t) := by
  let pre : C(DoubleTelescopePre X, Z) :=
    ⟨fun p ↦ φ p.1 p.2, continuous_sigma fun m ↦ (φ m).continuous⟩
  have hcomp := Topology.IsQuotientMap.lift_comp (DoubleMappingTelescope.isQuotientMap_mk f)
    pre (telLift_factors f φ hφ)
  exact DFunLike.congr_fun hcomp ⟨n, (x, t)⟩

/-- Descend a compatible family of homotopies `(X n × I) × I → Z` to
`I × DoubleMappingTelescope f → Z`. -/
def telHomotopy {Z : Type*} [TopologicalSpace Z] (f : ∀ n : ℤ, C(X n, X (n + 1)))
    (H : ∀ n : ℤ, C((X n × I) × I, Z))
    (hH : ∀ n x s, H n ((x, 1), s) = H (n + 1) ((f n x, 0), s)) :
    C(I × DoubleMappingTelescope f, Z) :=
  let cur : C(DoubleMappingTelescope f, C(I, Z)) :=
    telLift f (fun n ↦ (H n).curry) fun n x ↦ by ext s; exact hH n x s
  ⟨fun p ↦ cur p.2 p.1,
    continuous_eval.comp ((cur.continuous.comp continuous_snd).prodMk continuous_fst)⟩

/-- Evaluation of `telHomotopy` on a quotient representative. -/
theorem telHomotopy_mk {Z : Type*} [TopologicalSpace Z] (f : ∀ n : ℤ, C(X n, X (n + 1)))
    (H : ∀ n : ℤ, C((X n × I) × I, Z))
    (hH : ∀ n x s, H n ((x, 1), s) = H (n + 1) ((f n x, 0), s))
    (s : I) (n : ℤ) (x : X n) (t : I) :
    telHomotopy f H hH (s, DoubleMappingTelescope.mk f ⟨n, (x, t)⟩) = H n ((x, t), s) := by
  have hcur : ∀ m y, (H m).curry (y, 1) = (H (m + 1)).curry (f m y, 0) :=
    fun m y ↦ by ext u; exact hH m y u
  change telLift f (fun m ↦ (H m).curry) hcur (DoubleMappingTelescope.mk f ⟨n, (x, t)⟩) s = _
  rw [telLift_mk]; rfl

/-- Map between double mapping telescopes induced by a commuting levelwise family of continuous
maps `φ n : C(X n, Y n)`. -/
def telescopeSeqMap {f : ∀ n : ℤ, C(X n, X (n + 1))} {g : ∀ n : ℤ, C(Y n, Y (n + 1))}
    (φ : ∀ n : ℤ, C(X n, Y n)) (hφ : ∀ n x, g n (φ n x) = φ (n + 1) (f n x)) :
    C(DoubleMappingTelescope f, DoubleMappingTelescope g) :=
  telLift f
    (fun n ↦ ⟨fun q ↦ DoubleMappingTelescope.mk g ⟨n, (φ n q.1, q.2)⟩,
      (DoubleMappingTelescope.mk g).continuous.comp
        (continuous_sigmaMk.comp (((φ n).continuous.comp continuous_fst).prodMk continuous_snd))⟩)
    fun n x ↦ by
      change DoubleMappingTelescope.mk g ⟨n, (φ n x, 1)⟩ =
        DoubleMappingTelescope.mk g ⟨n + 1, (φ (n + 1) (f n x), 0)⟩
      rw [DoubleMappingTelescope.mk_glue g n (φ n x), hφ n x]

@[simp]
theorem telescopeSeqMap_mk {f : ∀ n : ℤ, C(X n, X (n + 1))} {g : ∀ n : ℤ, C(Y n, Y (n + 1))}
    (φ : ∀ n : ℤ, C(X n, Y n)) (hφ : ∀ n x, g n (φ n x) = φ (n + 1) (f n x))
    (n : ℤ) (x : X n) (t : I) :
    telescopeSeqMap φ hφ (DoubleMappingTelescope.mk f ⟨n, (x, t)⟩) =
      DoubleMappingTelescope.mk g ⟨n, (φ n x, t)⟩ :=
  telLift_mk f _ _ n x t

@[simp]
theorem telescopeSeqMap_comp_incl {f : ∀ n : ℤ, C(X n, X (n + 1))}
    {g : ∀ n : ℤ, C(Y n, Y (n + 1))}
    (φ : ∀ n : ℤ, C(X n, Y n)) (hφ : ∀ n x, g n (φ n x) = φ (n + 1) (f n x)) (n : ℤ) :
    (telescopeSeqMap φ hφ).comp (doubleTelescopeIncl f n) =
      (doubleTelescopeIncl g n).comp (φ n) := by
  ext x; simp

/-- `k`-fold composite `X i → X j` (`i + k = j`) along the bonding sequence `f`. -/
def iterSeq (f : ∀ n : ℤ, C(X n, X (n + 1))) :
    ∀ (k : ℕ) (i j : ℤ), i + k = j → C(X i, X j)
  | 0, i, j, h => by obtain rfl : i = j := (by omega); exact ContinuousMap.id (X i)
  | k + 1, i, j, h => (iterSeq f k (i + 1) j (by omega)).comp (f i)

theorem iterSeq_zero (f : ∀ n : ℤ, C(X n, X (n + 1))) (i : ℤ) (h : i + (0 : ℕ) = i)
    (x : X i) : iterSeq f 0 i i h x = x := by rfl

theorem iterSeq_succ (f : ∀ n : ℤ, C(X n, X (n + 1))) (k : ℕ) (i j : ℤ)
    (h : i + ((k + 1 : ℕ) : ℤ) = j) (x : X i) :
    iterSeq f (k + 1) i j h x = iterSeq f k (i + 1) j (by omega) (f i x) := by rfl

private theorem iterSeq_congr (f : ∀ n : ℤ, C(X n, X (n + 1))) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (i j : ℤ) (h₁ : i + k₁ = j) (h₂ : i + k₂ = j) (x : X i) :
    iterSeq f k₁ i j h₁ x = iterSeq f k₂ i j h₂ x := by subst hk; rfl

private theorem iterSeq_coherent (f : ∀ n : ℤ, C(X n, X (n + 1)))
    (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1)) :
    ∀ (k : ℕ) (i j : ℤ) (h : i + k = j), iterSeq f k i j h (x₀ i) = x₀ j
  | 0, i, j, h => by obtain rfl : i = j := (by omega); exact iterSeq_zero f i h (x₀ i)
  | k + 1, i, j, h => by
    rw [iterSeq_succ, hx₀ i]; exact iterSeq_coherent f x₀ hx₀ k (i + 1) j (by omega)

private theorem iterSeq_comm {f : ∀ n : ℤ, C(X n, X (n + 1))} {g : ∀ n : ℤ, C(Y n, Y (n + 1))}
    (φ : ∀ n : ℤ, C(X n, Y n)) (hφ : ∀ n x, g n (φ n x) = φ (n + 1) (f n x)) :
    ∀ (k : ℕ) (i j : ℤ) (h : i + k = j) (x : X i),
      φ j (iterSeq f k i j h x) = iterSeq g k i j h (φ i x)
  | 0, i, j, h, x => by
    obtain rfl : i = j := (by omega); rw [iterSeq_zero, iterSeq_zero]
  | k + 1, i, j, h, x => by
    rw [iterSeq_succ, iterSeq_succ, hφ i x]
    exact iterSeq_comm φ hφ k (i + 1) j (by omega) (f i x)

/-- Every vertical cylinder point `(x₀ i, t)` along a coherent basepoint family lies on
`doubleTelescopeRay f x₀ hx₀`. -/
theorem mk_mem_ray_of_coherent (f : ∀ n : ℤ, C(X n, X (n + 1)))
    (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1)) (i : ℤ) (t : I) :
    DoubleMappingTelescope.mk f ⟨i, (x₀ i, t)⟩ ∈ range (doubleTelescopeRay f x₀ hx₀) := by
  refine ⟨(i : ℝ) + (t : ℝ), ?_⟩
  rcases lt_or_eq_of_le t.2.2 with ht | ht
  · have hfl : ⌊(i : ℝ) + (t : ℝ)⌋ = i :=
      Int.floor_eq_iff.mpr ⟨by linarith [t.2.1], by linarith⟩
    exact doubleTelescopeRay_eq_mk_of_floor f x₀ hx₀ _ i t hfl (by ring)
  · obtain rfl : t = 1 := Subtype.ext ht
    have hr : (i : ℝ) + ((1 : I) : ℝ) = ((i + 1 : ℤ) : ℝ) := by simp
    rw [hr, doubleTelescopeRay_intCast, doubleTelescopeIncl_apply,
      DoubleMappingTelescope.mk_glue f i (x₀ i), hx₀ i]

section Push

variable (f : ∀ n : ℤ, C(X n, X (n + 1)))

private def pushPath : ℕ → ∀ i : ℤ, X i → ℝ → DoubleMappingTelescope f
  | 0, i, x, r => DoubleMappingTelescope.mk f ⟨i, (x, projIcc 0 1 zero_le_one r)⟩
  | K + 1, i, x, r =>
    if r ≤ 1 then DoubleMappingTelescope.mk f ⟨i, (x, projIcc 0 1 zero_le_one r)⟩
    else pushPath K (i + 1) (f i x) (r - 1)

private theorem pushPath_nonpos (K : ℕ) (i : ℤ) (x : X i) {r : ℝ} (hr : r ≤ 0) :
    pushPath f K i x r = DoubleMappingTelescope.mk f ⟨i, (x, 0)⟩ := by
  have h0 : projIcc 0 1 zero_le_one r = (0 : I) := projIcc_of_le_left zero_le_one hr
  cases K with
  | zero => simp [pushPath, h0]
  | succ K => simp [pushPath, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : r ≤ 1) h, h0]

private theorem pushPath_unitInterval (K : ℕ) (i : ℤ) (x : X i) (t : I) :
    pushPath f K i x (t : ℝ) = DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ := by
  cases K with
  | zero => simp [pushPath]
  | succ K => simp [pushPath, t.2.2]

private theorem continuous_pushPath (K : ℕ) (i : ℤ) :
    Continuous (fun p : X i × ℝ ↦ pushPath f K i p.1 p.2) := by
  induction K generalizing i with
  | zero =>
    exact (DoubleMappingTelescope.mk f).continuous.comp
      (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  | succ K ih =>
    simp only [pushPath]
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun p hp ↦ ?_
    · exact (DoubleMappingTelescope.mk f).continuous.comp
        (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
    · exact (ih (i + 1)).comp
        (((f i).continuous.comp continuous_fst).prodMk (continuous_snd.sub continuous_const))
    · have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
      rw [hp, sub_self, pushPath_nonpos f K (i + 1) (f i p.1) le_rfl, h1]
      exact DoubleMappingTelescope.mk_glue f i p.1

private theorem pushPath_add_one (K : ℕ) (i : ℤ) (x : X i) {r : ℝ} (hr : 0 ≤ r) :
    pushPath f (K + 1) i x (r + 1) = pushPath f K (i + 1) (f i x) r := by
  simp only [pushPath]; split_ifs with h
  · obtain rfl : r = 0 := by linarith
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
    rw [zero_add, pushPath_nonpos f K (i + 1) (f i x) le_rfl, h1]
    exact DoubleMappingTelescope.mk_glue f i x
  · rw [add_sub_cancel_right]

private theorem pushPath_at_end (K : ℕ) :
    ∀ (i j : ℤ) (h : i + ((K + 1 : ℕ) : ℤ) = j) (x : X i),
      pushPath f K i x ((K : ℝ) + 1) = doubleTelescopeIncl f j (iterSeq f (K + 1) i j h x) := by
  induction K with
  | zero =>
    intro i j h x
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
    simp only [pushPath, Nat.cast_zero, zero_add, h1]
    rw [DoubleMappingTelescope.mk_glue f i x, doubleTelescopeIncl_apply]
    obtain rfl : j = i + 1 := by omega
    rw [iterSeq_succ, iterSeq_zero]
  | succ K ih =>
    intro i j h x
    have hcast : ((K + 1 : ℕ) : ℝ) + 1 = ((K : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, pushPath_add_one f K i x (by positivity), iterSeq_succ]
    exact ih (i + 1) j (by omega) (f i x)

private theorem pushPath_mem_ray (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1)) :
    ∀ (K : ℕ) (i : ℤ) (r : ℝ),
      pushPath f K i (x₀ i) r ∈ range (doubleTelescopeRay f x₀ hx₀)
  | 0, i, r => mk_mem_ray_of_coherent f x₀ hx₀ i (projIcc 0 1 zero_le_one r)
  | K + 1, i, r => by
    simp only [pushPath]; split_ifs
    · exact mk_mem_ray_of_coherent f x₀ hx₀ i (projIcc 0 1 zero_le_one r)
    · rw [hx₀ i]; exact pushPath_mem_ray x₀ hx₀ K (i + 1) (r - 1)

private def stageCylHomotopy (N i : ℤ) : C((X i × I) × I, DoubleMappingTelescope f) :=
  if _ : i < N then
    let K := (N - 1 - i).toNat
    ⟨fun p ↦ pushPath f K i p.1.1 ((1 - (p.2 : ℝ)) * (p.1.2 : ℝ) + (p.2 : ℝ) * ((K : ℝ) + 1)),
      (continuous_pushPath f K i).comp
        ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))⟩
  else
    ⟨fun p ↦ DoubleMappingTelescope.mk f ⟨i, p.1⟩,
      (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp continuous_fst)⟩

/-- Continuous deformation of `DoubleMappingTelescope f` pushing all points at height `≤ N` into
stage `N` while leaving stages `≥ N` fixed and keeping coherent rays inside themselves. -/
def stagePushHomotopy (N : ℤ) :
    C(I × DoubleMappingTelescope f, DoubleMappingTelescope f) :=
  telHomotopy f (stageCylHomotopy f N) fun i x s ↦ by
    simp only [stageCylHomotopy]
    by_cases hi : i + 1 < N
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd (by omega : i < N) h,
        dite_eq_left_iff.mpr fun h ↦ absurd hi h]
      simp only [ContinuousMap.coe_mk, Icc.coe_one, mul_one, Icc.coe_zero, mul_zero, zero_add]
      set K₁ := (N - 1 - (i + 1)).toNat
      have hK : (N - 1 - i).toNat = K₁ + 1 := by omega
      rw [hK, show (1 - (s : ℝ)) + (s : ℝ) * (((K₁ + 1 : ℕ) : ℝ) + 1) =
        (s : ℝ) * ((K₁ : ℝ) + 1) + 1 by push_cast; ring]
      exact pushPath_add_one f K₁ i x (mul_nonneg s.2.1 (by positivity))
    · by_cases heq : i + 1 = N
      · rw [dite_eq_left_iff.mpr fun h ↦ absurd (by omega : i < N) h,
          dite_eq_right_iff.mpr fun h ↦ absurd h hi]
        have hK0 : (N - 1 - i).toNat = 0 := by omega
        simp only [hK0, ContinuousMap.coe_mk, Icc.coe_one, mul_one, Nat.cast_zero, zero_add]
        rw [show (1 - (s : ℝ)) + (s : ℝ) = ((1 : I) : ℝ) by simp, pushPath_unitInterval f 0 i x 1]
        exact DoubleMappingTelescope.mk_glue f i x
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ i < N),
          dite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact DoubleMappingTelescope.mk_glue f i x

theorem stagePushHomotopy_zero (N : ℤ) (z : DoubleMappingTelescope f) :
    stagePushHomotopy f N (0, z) = z := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  rw [stagePushHomotopy, telHomotopy_mk]; simp only [stageCylHomotopy]; split_ifs
  · simp only [ContinuousMap.coe_mk, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact pushPath_unitInterval f (N - 1 - i).toNat i x t
  · rfl

theorem stagePushHomotopy_one_incl (N i : ℤ) (hi : i ≤ N) (x : X i) :
    stagePushHomotopy f N (1, doubleTelescopeIncl f i x) =
      doubleTelescopeIncl f N (iterSeq f (N - i).toNat i N (by omega) x) := by
  rw [doubleTelescopeIncl_apply, stagePushHomotopy, telHomotopy_mk]
  simp only [stageCylHomotopy]; split_ifs with hlt
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [pushPath_at_end f (N - 1 - i).toNat i N (by omega) x]
    exact congrArg (doubleTelescopeIncl f N) (iterSeq_congr f (by omega) i N _ _ x)
  · obtain rfl : i = N := by omega
    rw [doubleTelescopeIncl_apply, iterSeq_congr f (k₂ := 0) (by omega) i i _ (by omega) x,
      iterSeq_zero]
    rfl

private theorem stagePushHomotopy_one_mem_range_incl (N : ℤ)
    {z : DoubleMappingTelescope f} (hz : doubleTelescopeHeight f z ≤ (N : ℝ)) :
    stagePushHomotopy f N (1, z) ∈ range (doubleTelescopeIncl f N) := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  simp only [doubleTelescopeHeight_mk] at hz
  rw [stagePushHomotopy, telHomotopy_mk]; simp only [stageCylHomotopy]; split_ifs with hlt
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact ⟨_, (pushPath_at_end f (N - 1 - i).toNat i N (by omega) x).symm⟩
  · have hi : i = N := by
      have : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_of_not_gt hlt
      exact_mod_cast le_antisymm (by linarith [t.2.1]) this
    subst hi
    obtain rfl : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1])
    exact ⟨x, doubleTelescopeIncl_apply f i x⟩

theorem stagePushHomotopy_ray (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1))
    (N : ℤ) (s : I) :
    stagePushHomotopy f N (s, doubleTelescopeIncl f 0 (x₀ 0)) ∈
      range (doubleTelescopeRay f x₀ hx₀) := by
  rw [doubleTelescopeIncl_apply, stagePushHomotopy, telHomotopy_mk]
  simp only [stageCylHomotopy]; split_ifs
  · exact pushPath_mem_ray f x₀ hx₀ (N - 1 - 0).toNat 0 _
  · exact mk_mem_ray_of_coherent f x₀ hx₀ 0 0

/-- Ray path from `ι_0 (x₀ 0)` to `ι_N (x₀ N)` traced by `stagePushHomotopy f N`. -/
def stagePushRayPath (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1))
    (N : ℤ) (hN : 0 ≤ N) :
    Path (doubleTelescopeIncl f 0 (x₀ 0)) (doubleTelescopeIncl f N (x₀ N)) where
  toFun s := stagePushHomotopy f N (s, doubleTelescopeIncl f 0 (x₀ 0))
  continuous_toFun :=
    (stagePushHomotopy f N).continuous.comp (continuous_id.prodMk continuous_const)
  source' := stagePushHomotopy_zero f N (doubleTelescopeIncl f 0 (x₀ 0))
  target' := by
    rw [stagePushHomotopy_one_incl f N 0 hN (x₀ 0), iterSeq_coherent f x₀ hx₀]

@[simp]
theorem stagePushRayPath_apply (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1))
    (N : ℤ) (hN : 0 ≤ N) (s : I) :
    stagePushRayPath f x₀ hx₀ N hN s = stagePushHomotopy f N (s, doubleTelescopeIncl f 0 (x₀ 0)) :=
  by rfl

/-- Any two paths with the same endpoints lying inside `range (doubleTelescopeRay f x₀ hx₀)` are
homotopic relative to endpoints (since the coherent ray is contractible). -/
theorem path_homotopic_of_mem_ray (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1))
    {a b : DoubleMappingTelescope f} (γ₁ γ₂ : Path a b)
    (h₁ : ∀ t, γ₁ t ∈ range (doubleTelescopeRay f x₀ hx₀))
    (h₂ : ∀ t, γ₂ t ∈ range (doubleTelescopeRay f x₀ hx₀)) :
    γ₁.Homotopic γ₂ := by
  have : ContractibleSpace (range (doubleTelescopeRay f x₀ hx₀)) :=
    contractibleSpace_range_doubleTelescopeRay f x₀ hx₀
  have : SimplyConnectedSpace (range (doubleTelescopeRay f x₀ hx₀)) := inferInstance
  let a' : range (doubleTelescopeRay f x₀ hx₀) := ⟨a, γ₁.source ▸ h₁ 0⟩
  let b' : range (doubleTelescopeRay f x₀ hx₀) := ⟨b, γ₁.target ▸ h₁ 1⟩
  have hp : (γ₁.codRestrict h₁ : Path a' b').Homotopic (γ₂.codRestrict h₂) :=
    SimplyConnectedSpace.paths_homotopic _ _
  simpa [Path.map_codRestrict] using hp.map ⟨Subtype.val, continuous_subtype_val⟩

/-- Every generalized loop in `DoubleMappingTelescope f` factors (after transport along
`stagePushRayPath`) through some stage inclusion `doubleTelescopeIncl f N` with `N ≥ max 0 n₀`. -/
theorem exists_genLoop_stage_factorization {M : Type*} [Fintype M]
    (x₀ : ∀ n, X n) (hx₀ : ∀ n, f n (x₀ n) = x₀ (n + 1))
    (p : GenLoop M (DoubleMappingTelescope f) (doubleTelescopeIncl f 0 (x₀ 0))) (n₀ : ℤ) :
    ∃ (N : ℤ) (hN : 0 ≤ N) (_ : n₀ ≤ N) (q : GenLoop M (X N) (x₀ N)),
      homotopyGroupTransport (stagePushRayPath f x₀ hx₀ N hN)
        (⟦p⟧ : HomotopyGroup M (DoubleMappingTelescope f) (doubleTelescopeIncl f 0 (x₀ 0))) =
        HomotopyGroup.map (doubleTelescopeIncl f N) rfl ⟦q⟧ := by
  obtain ⟨hi, hhi⟩ :=
    (isCompact_range ((doubleTelescopeHeight f).continuous.comp p.1.continuous)).bddAbove
  let N : ℤ := max 0 (max n₀ ⌈hi⌉)
  have hN0 : 0 ≤ N := le_max_left _ _
  have hmem : ∀ v : M → I, stagePushHomotopy f N (1, p v) ∈ range (doubleTelescopeIncl f N) :=
    fun v ↦ stagePushHomotopy_one_mem_range_incl f N <|
      (hhi (mem_range_self v)).trans ((Int.le_ceil hi).trans
        (by exact_mod_cast (le_max_right n₀ ⌈hi⌉).trans (le_max_right 0 _)))
  choose q₀ hq₀ using hmem
  have hq_cont : Continuous q₀ :=
    (isClosedEmbedding_doubleTelescopeIncl f N).isEmbedding.continuous_iff.mpr
      (((stagePushHomotopy f N).continuous.comp
        (continuous_const.prodMk p.1.continuous)).congr fun v ↦ (hq₀ v).symm)
  have hq_bdry : ∀ v ∈ Cube.boundary M, q₀ v = x₀ N := fun v hv ↦
    (isClosedEmbedding_doubleTelescopeIncl f N).injective <| by
      rw [hq₀ v, GenLoop.boundary p v hv]; exact (stagePushRayPath f x₀ hx₀ N hN0).target
  let q : GenLoop M (X N) (x₀ N) := ⟨⟨q₀, hq_cont⟩, hq_bdry⟩
  let H : TauCeti.GenLoop.HomotopyAlong (stagePushRayPath f x₀ hx₀ N hN0)
      p (GenLoop.map (doubleTelescopeIncl f N) rfl q) :=
    { toFun := fun sv ↦ stagePushHomotopy f N (sv.1, p sv.2)
      continuous_toFun := (stagePushHomotopy f N).continuous.comp
        (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))
      map_zero_left := fun v ↦ stagePushHomotopy_zero f N (p v)
      map_one_left := fun v ↦ by
        rw [GenLoop.coe_map, ContinuousMap.comp_apply]; exact (hq₀ v).symm
      map_boundary := fun s v hv ↦ by
        change stagePushHomotopy f N (s, p v) =
          stagePushHomotopy f N (s, doubleTelescopeIncl f 0 (x₀ 0))
        rw [GenLoop.boundary p v hv] }
  refine ⟨N, hN0, (le_max_left _ _).trans (le_max_right _ _), q, ?_⟩
  rw [TauCeti.homotopyGroupTransport_mk, HomotopyGroup.map_mk]
  exact Quotient.sound H.homotopic_transport.symm

end Push

private theorem telescopeSeqMap_stagePushHomotopy {f : ∀ n : ℤ, C(X n, X (n + 1))}
    {g : ∀ n : ℤ, C(Y n, Y (n + 1))}
    (φ : ∀ n : ℤ, C(X n, Y n)) (hφ : ∀ n x, g n (φ n x) = φ (n + 1) (f n x))
    (N : ℤ) (s : I) (z : DoubleMappingTelescope f) :
    telescopeSeqMap φ hφ (stagePushHomotopy f N (s, z)) =
      stagePushHomotopy g N (s, telescopeSeqMap φ hφ z) := by
  have hpp : ∀ (K : ℕ) (i : ℤ) (x : X i) (r : ℝ),
      telescopeSeqMap φ hφ (pushPath f K i x r) = pushPath g K i (φ i x) r := by
    intro K; induction K with
    | zero => intro _ _ _; simp [pushPath]
    | succ K ih =>
      intro i x r; simp only [pushPath]; split_ifs
      · simp
      · rw [ih (i + 1) (f i x) (r - 1), hφ i x]
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  rw [telescopeSeqMap_mk, stagePushHomotopy, stagePushHomotopy, telHomotopy_mk, telHomotopy_mk]
  simp only [stageCylHomotopy]; split_ifs
  · exact hpp (N - 1 - i).toNat i x _
  · simp

/-- **Basepoint-loop straightening via singleton HEP**: if `{x₀}` has the homotopy extension
property in `A` and `G : f₀.Homotopy f₁` between pointed maps `(f₀ x₀ = y₀, f₁ x₀ = y₀)` has
null-homotopic basepoint loop at `x₀`, then `f₀` and `f₁` are homotopic relative to `{x₀}`. -/
theorem homotopicRel_singleton_of_evalAt_homotopic_refl
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {x₀ : A} {y₀ : B} (hHEP : HasHomotopyExtensionProperty ({x₀} : Set A))
    {f₀ f₁ : C(A, B)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (G : f₀.Homotopy f₁)
    (hloop : ((G.evalAt x₀).cast hf₀.symm hf₁.symm).Homotopic (Path.refl y₀)) :
    f₀.HomotopicRel f₁ {x₀} := by
  obtain ⟨P⟩ := hloop
  let base : C(A, C(I, B)) :=
    ContinuousMap.curry ⟨fun p : A × I ↦ G (p.2, p.1), G.continuous.comp continuous_swap⟩
  let side : C(I × ({x₀} : Set A), C(I, B)) :=
    ContinuousMap.curry ⟨fun p : (I × ({x₀} : Set A)) × I ↦ P (p.1.1, p.2),
      P.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨E, hE₀, hE₁⟩ := hHEP.exists_extension base side fun ⟨a, ha⟩ ↦ by
    obtain rfl : a = x₀ := ha; ext t; exact P.apply_zero t
  have hE : Continuous (fun p : (I × A) × I ↦ E p.1 p.2) :=
    continuous_eval.comp ((E.continuous.comp continuous_fst).prodMk continuous_snd)
  let g₀ : C(A, B) := ⟨fun a ↦ E (1, a) 0,
    hE.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩
  let g₁ : C(A, B) := ⟨fun a ↦ E (1, a) 1,
    hE.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)⟩
  have h1 : f₀.HomotopicRel g₀ {x₀} := ⟨{
    toFun := fun p ↦ E p 0
    continuous_toFun := hE.comp (continuous_id.prodMk continuous_const)
    map_zero_left := fun a ↦ by rw [hE₀]; exact G.apply_zero a
    map_one_left := fun _ ↦ rfl
    prop' := fun u a ha ↦ by
      have ha' : a = x₀ := ha; subst ha'
      calc E (u, a) 0 = P (u, 0) := congrArg (fun φ : C(I, B) ↦ φ 0) (hE₁ u ⟨a, rfl⟩)
        _ = ((G.evalAt a).cast hf₀.symm hf₁.symm) 0 := P.eq_fst u (Or.inl rfl)
        _ = f₀ a := by simp [hf₀] }⟩
  have h2 : g₀.HomotopicRel g₁ {x₀} := ⟨{
    toFun := fun p ↦ E (1, p.2) p.1
    continuous_toFun := hE.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl
    prop' := fun t a ha ↦ by
      have ha' : a = x₀ := ha; subst ha'
      have hE1 := hE₁ 1 ⟨a, rfl⟩
      calc E (1, a) t = P (1, t) := congrArg (fun φ : C(I, B) ↦ φ t) hE1
        _ = y₀ := P.apply_one t
        _ = P (1, 0) := (P.apply_one 0).symm
        _ = E (1, a) 0 := (congrArg (fun φ : C(I, B) ↦ φ 0) hE1).symm }⟩
  have h3 : g₁.HomotopicRel f₁ {x₀} := ⟨{
    toFun := fun p ↦ E (σ p.1, p.2) 1
    continuous_toFun := hE.comp
      (((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd).prodMk
        continuous_const)
    map_zero_left := fun _ ↦ by simp [g₁]
    map_one_left := fun a ↦ by simp only [unitInterval.symm_one]; rw [hE₀]; exact G.apply_one a
    prop' := fun u a ha ↦ by
      have ha' : a = x₀ := ha; subst ha'
      calc E (σ u, a) 1 = P (σ u, 1) := congrArg (fun φ : C(I, B) ↦ φ 1) (hE₁ (σ u) ⟨a, rfl⟩)
        _ = ((G.evalAt a).cast hf₀.symm hf₁.symm) 1 := P.eq_fst (σ u) (Or.inr rfl)
        _ = y₀ := by simp
        _ = P (1, 1) := (P.apply_one 1).symm
        _ = E (1, a) 1 := (congrArg (fun φ : C(I, B) ↦ φ 1) (hE₁ 1 ⟨a, rfl⟩)).symm }⟩
  exact (h1.trans h2).trans h3

end StagePush

/-! ### Part 2: Lemma 2.2 (`universalCoverOfTel`) and Deck-Equivariant Stage Bridge -/

section UniversalCoverTel

variable {K : ℤ → Type u} [∀ n, TopologicalSpace (K n)]

/-- Sequence of lifted maps `\tilde{f}_n : UniversalCover (x n) → UniversalCover (x (n + 1))`
associated to pointed continuous maps `f n : C(K n, K (n + 1))` with `f n (x n) = x (n + 1)`. -/
def universalLiftSeq (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) :
    ∀ n : ℤ, C(UniversalCover (x n), UniversalCover (x (n + 1))) :=
  fun n ↦ UniversalCover.mapOfEq (f n) (hx n)

theorem universalLiftSeq_def (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) (n : ℤ) :
    universalLiftSeq f x hx n = UniversalCover.mapOfEq (f n) (hx n) := by rfl

theorem universalLiftSeq_apply_basepointLift (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) (n : ℤ) :
    universalLiftSeq f x hx n (UniversalCover.basepointLift (x n) : UniversalCover (x n)) =
      (UniversalCover.basepointLift (x (n + 1)) : UniversalCover (x (n + 1))) :=
  UniversalCover.mapOfEq_basepointLift (f n) (hx n)

@[simp]
theorem proj_universalLiftSeq (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) (n : ℤ) (e : UniversalCover (x n)) :
    UniversalCover.proj (universalLiftSeq f x hx n e) = f n (UniversalCover.proj e) :=
  UniversalCover.proj_mapOfEq (f n) (hx n) e

/-- Natural projection `p : Tel({f̃_n}) → Tel({f_n})` descending `⟨n, (e, t)⟩ ↦ ⟨n, (e.proj, t)⟩`
(`\label{UniversalCoverOfTel}`, `main.tex` line 156). -/
def universalCoverTelProj (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) :
    C(DoubleMappingTelescope (universalLiftSeq f x hx), DoubleMappingTelescope f) :=
  telescopeSeqMap
    (fun n ↦ ⟨UniversalCover.proj, UniversalCover.continuous_proj (x n)⟩)
    (fun n e ↦ (proj_universalLiftSeq f x hx n e).symm)

@[simp]
theorem universalCoverTelProj_mk (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) (n : ℤ) (e : UniversalCover (x n)) (t : I) :
    universalCoverTelProj f x hx
      (DoubleMappingTelescope.mk (universalLiftSeq f x hx) ⟨n, (e, t)⟩) =
        DoubleMappingTelescope.mk f ⟨n, (UniversalCover.proj e, t)⟩ :=
  telescopeSeqMap_mk (f := universalLiftSeq f x hx) (g := f)
    (fun m ↦ ⟨UniversalCover.proj, UniversalCover.continuous_proj (x m)⟩)
    (fun m u ↦ (proj_universalLiftSeq f x hx m u).symm) n e t

theorem universalCoverTelProj_incl (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) (n : ℤ) (e : UniversalCover (x n)) :
    universalCoverTelProj f x hx (doubleTelescopeIncl (universalLiftSeq f x hx) n e) =
      doubleTelescopeIncl f n (UniversalCover.proj e) := by
  rw [doubleTelescopeIncl_apply, doubleTelescopeIncl_apply]
  exact universalCoverTelProj_mk f x hx n e 0

/-- For Hausdorff CW complexes `K n`, each lifted map `universalLiftSeq f x hx n` is cellular with
respect to the lifted universal-cover CW structures. -/
theorem isCellular_universalLiftSeq [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ))) (n : ℤ) :
    let _ : CWComplex (univ : Set (UniversalCover (x n))) :=
      TauCeti.cwComplexPreimage (univ : Set (K n)) (UniversalCover.isCoveringMap (x n))
    let _ : CWComplex (univ : Set (UniversalCover (x (n + 1)))) :=
      TauCeti.cwComplexPreimage (univ : Set (K (n + 1))) (UniversalCover.isCoveringMap (x (n + 1)))
    have _ := (UniversalCover.isCoveringMap (x n)).t2Space
    have _ := (UniversalCover.isCoveringMap (x (n + 1))).t2Space
    IsCellular (univ : Set (UniversalCover (x n))) (univ : Set (UniversalCover (x (n + 1))))
      (TopCat.ofHom ((universalLiftSeq f x hx n).restrictPreimage univ)) := by
  dsimp only
  let _ : CWComplex (univ : Set (UniversalCover (x n))) :=
    TauCeti.cwComplexPreimage (univ : Set (K n)) (UniversalCover.isCoveringMap (x n))
  let _ : CWComplex (univ : Set (UniversalCover (x (n + 1)))) :=
    TauCeti.cwComplexPreimage (univ : Set (K (n + 1))) (UniversalCover.isCoveringMap (x (n + 1)))
  have _ := (UniversalCover.isCoveringMap (x n)).t2Space
  have _ := (UniversalCover.isCoveringMap (x (n + 1))).t2Space
  intro k ⟨e, _⟩ he
  have hproj_mem : UniversalCover.proj e ∈ skeletonLT (univ : Set (K n)) (k : ℕ∞) :=
    TauCeti.isCellular_restrictPreimage (univ : Set (K n))
      (UniversalCover.isCoveringMap (x n)) k he
  have hf_mem : f n (UniversalCover.proj e) ∈ skeletonLT (univ : Set (K (n + 1))) (k : ℕ∞) :=
    hf n k (x := ⟨UniversalCover.proj e, trivial⟩) hproj_mem
  change universalLiftSeq f x hx n e ∈
    skeletonLT (univ : Set (UniversalCover (x (n + 1)))) (k : ℕ∞)
  have hmemU : universalLiftSeq f x hx n e ∈
      ⋃ (m : ℕ) (c : cell (univ : Set (UniversalCover (x (n + 1)))) m),
        openCell (C := (univ : Set (UniversalCover (x (n + 1))))) m c := by
    rw [CWComplex.iUnion_openCell_eq_complex]; trivial
  rcases mem_iUnion₂.mp hmemU with ⟨m, c, hmc⟩
  let cov := UniversalCover.isCoveringMap (x (n + 1))
  let cPair := TauCeti.cellPreimageEquiv (univ : Set (K (n + 1))) cov m c
  have hproj_open : f n (UniversalCover.proj e) ∈
      openCell (C := (univ : Set (K (n + 1)))) m cPair.1 := by
    rw [← proj_universalLiftSeq f x hx n e]
    rcases hmc with ⟨y, hy, hy_eq⟩
    refine ⟨y, hy, ?_⟩
    have hlift := TauCeti.apply_map_cellPreimageEquiv_symm (C := (univ : Set (K (n + 1))))
      cov cPair (Metric.ball_subset_closedBall hy)
    have hsymm : (TauCeti.cellPreimageEquiv (univ : Set (K (n + 1))) cov m).symm cPair = c :=
      Equiv.symm_apply_apply (TauCeti.cellPreimageEquiv (univ : Set (K (n + 1))) cov m) c
    rw [hsymm] at hlift
    exact hlift.symm.trans (congrArg UniversalCover.proj hy_eq)
  rw [CWComplex.mem_skeletonLT_iff] at hf_mem ⊢
  rcases hf_mem with ⟨m', hm', c', y', hy', hy'eq⟩
  have hm_eq : m = m' := by
    have hnd : ¬ Disjoint (openCell (C := (univ : Set (K (n + 1)))) m cPair.1)
        (openCell (C := (univ : Set (K (n + 1)))) m' c') :=
      not_disjoint_iff.mpr ⟨f n (UniversalCover.proj e), hproj_open, ⟨y', hy', hy'eq⟩⟩
    exact congrArg Sigma.fst (RelCWComplex.eq_of_not_disjoint_openCell hnd)
  rcases hmc with ⟨y, hy, hy_eq⟩
  exact ⟨m, hm_eq ▸ hm', c, y, hy, hy_eq⟩

/-- The telescope of universal covers `DoubleMappingTelescope (universalLiftSeq f x hx)` is simply
connected. -/
theorem simplyConnectedSpace_doubleMappingTelescope_universalLiftSeq
    [∀ n, LocallyPathConnectedSpace (K n)] [∀ n, SemilocallySimplyConnectedSpace (K n)]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1)) :
    SimplyConnectedSpace (DoubleMappingTelescope (universalLiftSeq f x hx)) := by
  let xtilde : ∀ n, UniversalCover (x n) := fun n ↦ UniversalCover.basepointLift (x n)
  have hxtilde : ∀ n, universalLiftSeq f x hx n (xtilde n) = xtilde (n + 1) :=
    universalLiftSeq_apply_basepointLift f x hx
  let z0tilde := doubleTelescopeIncl (universalLiftSeq f x hx) 0 (xtilde 0)
  have : Subsingleton (π_ 1 (DoubleMappingTelescope (universalLiftSeq f x hx)) z0tilde) := by
    refine subsingleton_iff.mpr fun u v ↦ ?_
    suffices h1 : ∀ w : π_ 1 (DoubleMappingTelescope (universalLiftSeq f x hx)) z0tilde, w = 1 by
      rw [h1 u, h1 v]
    intro w
    obtain ⟨p, hp⟩ := Quotient.exists_rep w
    obtain ⟨N, hN, _, q, hfac⟩ :=
      exists_genLoop_stage_factorization (universalLiftSeq f x hx) xtilde hxtilde p 0
    have : SimplyConnectedSpace (UniversalCover (x N)) := UniversalCover.simplyConnectedSpace (x N)
    let qClass : π_ 1 (UniversalCover (x N)) (xtilde N) := ⟦q⟧
    have hq1 : qClass = 1 :=
      HomotopyGroup.pi1EquivFundamentalGroup.injective (Subsingleton.elim _ _)
    have hfac' : homotopyGroupTransport
        (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN) w =
        HomotopyGroup.map (doubleTelescopeIncl (universalLiftSeq f x hx) N) rfl qClass :=
      hp ▸ hfac
    rw [hq1, HomotopyGroup.map_one] at hfac'
    have hinv := congrArg (homotopyGroupTransport
      (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN).symm) hfac'
    rw [transport_symm_cancel] at hinv
    exact hinv.trans ((TauCeti.homotopyGroupMulEquivOfPath_apply _ _).symm.trans
      (TauCeti.homotopyGroupMulEquivOfPath _).map_one)
  have : Subsingleton
      (FundamentalGroup (DoubleMappingTelescope (universalLiftSeq f x hx)) z0tilde) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup z0tilde

private theorem existsUnique_universalCoverTelLift
    [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ))) :
    ∃! F : C(DoubleMappingTelescope (universalLiftSeq f x hx),
        UniversalCover (doubleTelescopeIncl f 0 (x 0))),
      F (doubleTelescopeIncl (universalLiftSeq f x hx) 0 (UniversalCover.basepointLift (x 0))) =
        (UniversalCover.basepointLift (doubleTelescopeIncl f 0 (x 0)) :
          UniversalCover (doubleTelescopeIncl f 0 (x 0))) ∧
      UniversalCover.proj ∘ F = universalCoverTelProj f x hx := by
  let _ : ∀ n, T2Space (UniversalCover (x n)) :=
    fun n ↦ (UniversalCover.isCoveringMap (x n)).t2Space
  let _ : ∀ n, CWComplex (univ : Set (UniversalCover (x n))) :=
    fun n ↦ TauCeti.cwComplexPreimage (univ : Set (K n)) (UniversalCover.isCoveringMap (x n))
  let _ : CWComplex (univ : Set (DoubleMappingTelescope (universalLiftSeq f x hx))) :=
    cwComplexDoubleMappingTelescope (universalLiftSeq f x hx)
      (isCellular_universalLiftSeq f x hx hf)
  let _ : CWComplex (univ : Set (DoubleMappingTelescope f)) :=
    cwComplexDoubleMappingTelescope f hf
  have : SimplyConnectedSpace (DoubleMappingTelescope (universalLiftSeq f x hx)) :=
    simplyConnectedSpace_doubleMappingTelescope_universalLiftSeq f x hx
  have hcov := UniversalCover.isCoveringMap (doubleTelescopeIncl f 0 (x 0))
  exact hcov.existsUnique_continuousMap_lifts
    (universalCoverTelProj f x hx)
    (doubleTelescopeIncl (universalLiftSeq f x hx) 0 (UniversalCover.basepointLift (x 0)))
    (UniversalCover.basepointLift (doubleTelescopeIncl f 0 (x 0)))
    (by simp)

/-- Canonical lift `g : Tel({f̃_n}) → UniversalCover (ι_0 (x 0))` of `universalCoverTelProj`
sending `ι̃_0 (basepointLift (x 0))` to `basepointLift (ι_0 (x 0))`. -/
def universalCoverTelLift [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ))) :
    C(DoubleMappingTelescope (universalLiftSeq f x hx),
      UniversalCover (doubleTelescopeIncl f 0 (x 0))) :=
  (existsUnique_universalCoverTelLift f x hx hf).choose

theorem universalCoverTelLift_basepoint [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ))) :
    universalCoverTelLift f x hx hf
      (doubleTelescopeIncl (universalLiftSeq f x hx) 0 (UniversalCover.basepointLift (x 0))) =
        (UniversalCover.basepointLift (doubleTelescopeIncl f 0 (x 0)) :
          UniversalCover (doubleTelescopeIncl f 0 (x 0))) :=
  (existsUnique_universalCoverTelLift f x hx hf).choose_spec.1.1

@[simp]
theorem proj_universalCoverTelLift [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ)))
    (z : DoubleMappingTelescope (universalLiftSeq f x hx)) :
    UniversalCover.proj (universalCoverTelLift f x hx hf z) =
      universalCoverTelProj f x hx z :=
  congrFun (existsUnique_universalCoverTelLift f x hx hf).choose_spec.1.2 z

/-- Path along the coherent base ray from `ι_0 (x 0)` to `ι_n (x n)` for any integer `n : ℤ`. -/
def doubleTelescopeRayPath (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) (n : ℤ) :
    Path (doubleTelescopeIncl f 0 (x 0)) (doubleTelescopeIncl f n (x n)) where
  toFun t := doubleTelescopeRay f x hx ((t : ℝ) * (n : ℝ))
  continuous_toFun :=
    (doubleTelescopeRay f x hx).continuous.comp (continuous_subtype_val.mul continuous_const)
  source' := by rw [Icc.coe_zero, zero_mul, ← Int.cast_zero, doubleTelescopeRay_intCast]
  target' := by rw [Icc.coe_one, one_mul, doubleTelescopeRay_intCast]

/-- Stage-`n` fundamental-group homomorphism `π_1(K_n, x_n) → π_1(Tel({f_k}), ι_0(x_0))` obtained
by conjugating `(ι_n)_*` along the coherent base ray path `doubleTelescopeRayPath`. -/
def stageFundamentalGroupHom (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) (n : ℤ) :
    FundamentalGroup (K n) (x n) →*
      FundamentalGroup (DoubleMappingTelescope f) (doubleTelescopeIncl f 0 (x 0)) :=
  ((FundamentalGroup.fundamentalGroupMulEquivOfPath
    (doubleTelescopeRayPath f x hx n)).symm : _ →* _).comp
    (FundamentalGroup.map (doubleTelescopeIncl f n) (x n))

@[simp]
theorem stageFundamentalGroupHom_zero (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) :
    stageFundamentalGroupHom f x hx 0 =
      FundamentalGroup.map (doubleTelescopeIncl f 0) (x 0) := by
  refine MonoidHom.ext fun γ ↦ ?_
  have h0 : doubleTelescopeRayPath f x hx 0 = Path.refl (doubleTelescopeIncl f 0 (x 0)) := by
    ext t
    change doubleTelescopeRay f x hx ((t : ℝ) * (0 : ℤ)) = doubleTelescopeIncl f 0 (x 0)
    rw [Int.cast_zero, mul_zero, ← Int.cast_zero, doubleTelescopeRay_intCast]
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath (doubleTelescopeRayPath f x hx 0)).symm
    (FundamentalGroup.map (doubleTelescopeIncl f 0) (x 0) γ) = _
  rw [h0, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]; rfl

theorem stageFundamentalGroupHom_succ_comp (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n)
    (hx : ∀ n, f n (x n) = x (n + 1)) (n : ℤ) (γ : FundamentalGroup (K n) (x n)) :
    stageFundamentalGroupHom f x hx (n + 1) (FundamentalGroup.mapOfEq (f n) (hx n) γ) =
      stageFundamentalGroupHom f x hx n γ := by
  let Hcyl : (doubleTelescopeIncl f n).Homotopy ((doubleTelescopeIncl f (n + 1)).comp (f n)) :=
    { toFun := fun p ↦ DoubleMappingTelescope.mk f ⟨n, (p.2, p.1)⟩
      continuous_toFun := (DoubleMappingTelescope.mk f).continuous.comp
        (continuous_sigmaMk.comp (continuous_snd.prodMk continuous_fst))
      map_zero_left := fun y ↦ (doubleTelescopeIncl_apply f n y).symm
      map_one_left := fun y ↦ (DoubleMappingTelescope.mk_glue f n y).trans
        (doubleTelescopeIncl_apply f (n + 1) (f n y)).symm }
  let δ : Path (doubleTelescopeIncl f n (x n)) (doubleTelescopeIncl f (n + 1) (x (n + 1))) :=
    (Hcyl.evalAt (x n)).cast rfl (by simp [hx n])
  have hray_eq : ((doubleTelescopeRayPath f x hx n).trans δ).Homotopic
      (doubleTelescopeRayPath f x hx (n + 1)) := by
    refine path_homotopic_of_mem_ray f x hx _ _ (fun t ↦ ?_) (fun t ↦ ⟨_, rfl⟩)
    rw [Path.trans_apply]; split_ifs
    · exact ⟨_, rfl⟩
    · exact mk_mem_ray_of_coherent f x hx n _
  have hδ_eq : FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map (doubleTelescopeIncl f n) (x n) γ) =
      FundamentalGroup.map (doubleTelescopeIncl f (n + 1)) (x (n + 1))
        (FundamentalGroup.mapOfEq (f n) (hx n) γ) := by
    have hcast : ∀ {y : K (n + 1)} (hy : f n (x n) = y),
        FundamentalGroup.fundamentalGroupMulEquivOfPath
          ((Hcyl.evalAt (x n)).cast rfl (by simp [hy]))
          (FundamentalGroup.map (doubleTelescopeIncl f n) (x n) γ) =
          FundamentalGroup.map (doubleTelescopeIncl f (n + 1)) y
            (FundamentalGroup.mapOfEq (f n) hy γ) := by
      rintro _ rfl
      simpa [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_comp] using
        Hcyl.fundamentalGroupMulEquivOfPath_evalAt_map (x n) γ
    exact hcast (hx n)
  have hq : Path.Homotopic.Quotient.mk ((doubleTelescopeRayPath f x hx n).trans δ) =
      Path.Homotopic.Quotient.mk (doubleTelescopeRayPath f x hx (n + 1)) :=
    Quotient.sound hray_eq
  have htrans_eq : FundamentalGroup.fundamentalGroupMulEquivOfPath
      (doubleTelescopeRayPath f x hx (n + 1)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (doubleTelescopeRayPath f x hx n)).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ) := by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    refine MulEquiv.ext fun g ↦ ?_
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, hq]
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (doubleTelescopeRayPath f x hx (n + 1))).symm _ = _
  rw [← hδ_eq, htrans_eq, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]; rfl

/-- The lift `universalCoverTelLift` restricts on stage `n` to the functorial map
`UniversalCover.mapOfEq (doubleTelescopeIncl f n) rfl` composed with basepoint change along
`doubleTelescopeRayPath f x hx n`. -/
theorem universalCoverTelLift_comp_incl_eq [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ))) (n : ℤ) :
    (universalCoverTelLift f x hx hf).comp (doubleTelescopeIncl (universalLiftSeq f x hx) n) =
      ((UniversalCover.basepointChangeHomeomorph (doubleTelescopeRayPath f x hx n) :
        C(_, _)).comp (UniversalCover.mapOfEq (doubleTelescopeIncl f n) rfl)) := by
  let _ : CWComplex (univ : Set (DoubleMappingTelescope f)) :=
    cwComplexDoubleMappingTelescope f hf
  have hcov := UniversalCover.isCoveringMap (doubleTelescopeIncl f 0 (x 0))
  let rhs : C(UniversalCover (x n), UniversalCover (doubleTelescopeIncl f 0 (x 0))) :=
    ((UniversalCover.basepointChangeHomeomorph (doubleTelescopeRayPath f x hx n) : C(_, _)).comp
      (UniversalCover.mapOfEq (doubleTelescopeIncl f n) rfl))
  refine ContinuousMap.ext fun e ↦ congrFun (hcov.eq_of_comp_eq
      ((universalCoverTelLift f x hx hf).comp
        (doubleTelescopeIncl (universalLiftSeq f x hx) n)).continuous
      rhs.continuous ?_ (UniversalCover.basepointLift (x n) : UniversalCover (x n)) ?_) e
  · ext u; simp [rhs, UniversalCover.proj_basepointChangeHomeomorph]
  · change universalCoverTelLift f x hx hf
        (doubleTelescopeIncl (universalLiftSeq f x hx) n (UniversalCover.basepointLift (x n))) =
      UniversalCover.basepointChangeHomeomorph (doubleTelescopeRayPath f x hx n)
        (UniversalCover.mapOfEq (doubleTelescopeIncl f n) rfl (UniversalCover.basepointLift (x n)))
    rw [UniversalCover.mapOfEq_basepointLift,
      UniversalCover.basepointChangeHomeomorph_apply_basepointLift]
    let xtilde : ∀ k, UniversalCover (x k) := fun k ↦ UniversalCover.basepointLift (x k)
    have hxtilde : ∀ k, universalLiftSeq f x hx k (xtilde k) = xtilde (k + 1) :=
      universalLiftSeq_apply_basepointLift f x hx
    let γtilde := doubleTelescopeRayPath (universalLiftSeq f x hx) xtilde hxtilde n
    let Γ : I → UniversalCover (doubleTelescopeIncl f 0 (x 0)) :=
      fun t ↦ universalCoverTelLift f x hx hf (γtilde t)
    have hΓ_proj : ∀ t, (Γ t).proj = doubleTelescopeRayPath f x hx n t := fun t ↦ by
      simp only [Γ, proj_universalCoverTelLift, γtilde, doubleTelescopeRayPath,
        Path.coe_mk_mk, doubleTelescopeRay_apply, universalCoverTelProj_mk]
      simp [xtilde]
    have hΓ_zero : Γ 0 = UniversalCover.ofBasedPath (doubleTelescopeIncl f 0 (x 0))
        (BasedPath.refl _) := by
      change universalCoverTelLift f x hx hf (γtilde 0) = _
      rw [γtilde.source]
      exact (universalCoverTelLift_basepoint f x hx hf).trans (by
        rw [UniversalCover.basepointLift_coe, UniversalCover.ofBasedPath_def]; rfl)
    have h1 := UniversalCover.apply_one_eq_ofBasedPath
      ((universalCoverTelLift f x hx hf).continuous.comp γtilde.continuous)
      (BasedPath.ofPath (doubleTelescopeRayPath f x hx n)) hΓ_proj hΓ_zero
    have hγ1 : γtilde 1 = doubleTelescopeIncl (universalLiftSeq f x hx) n
        (UniversalCover.basepointLift (x n)) := γtilde.target
    rw [← hγ1]
    simpa only [Γ, Function.comp_apply, UniversalCover.ofBasedPath_ofPath] using h1

/-- **Deck-action equivariance bridge**: on every stage `n`, `universalCoverTelLift` intertwines
the deck action of `γ ∈ π_1(K_n, x_n)` on `UniversalCover (x n)` with the deck action of
`stageFundamentalGroupHom f x hx n γ ∈ π_1(Tel({f_k}), ι_0(x_0))`. -/
theorem universalCoverTelLift_incl_smul [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ))) (n : ℤ)
    (γ : FundamentalGroup (K n) (x n)) (e : UniversalCover (x n)) :
    universalCoverTelLift f x hx hf (doubleTelescopeIncl (universalLiftSeq f x hx) n (γ • e)) =
      stageFundamentalGroupHom f x hx n γ •
        universalCoverTelLift f x hx hf (doubleTelescopeIncl (universalLiftSeq f x hx) n e) := by
  have h1 := DFunLike.congr_fun (universalCoverTelLift_comp_incl_eq f x hx hf n) (γ • e)
  have h2 := DFunLike.congr_fun (universalCoverTelLift_comp_incl_eq f x hx hf n) e
  change universalCoverTelLift f x hx hf (doubleTelescopeIncl (universalLiftSeq f x hx) n (γ • e)) =
    UniversalCover.basepointChangeHomeomorph (doubleTelescopeRayPath f x hx n)
      (UniversalCover.mapOfEq (doubleTelescopeIncl f n) rfl (γ • e)) at h1
  change universalCoverTelLift f x hx hf (doubleTelescopeIncl (universalLiftSeq f x hx) n e) =
    UniversalCover.basepointChangeHomeomorph (doubleTelescopeRayPath f x hx n)
      (UniversalCover.mapOfEq (doubleTelescopeIncl f n) rfl e) at h2
  rw [h1, h2, UniversalCover.mapOfEq_smul]
  rcases UniversalCover.mapOfEq (doubleTelescopeIncl f n) rfl e with ⟨y, q⟩
  rw [UniversalCover.smul_mk, UniversalCover.basepointChangeHomeomorph_apply_mk,
    UniversalCover.basepointChangeHomeomorph_apply_mk, UniversalCover.smul_mk]
  congr 1
  have hinv : (stageFundamentalGroupHom f x hx n γ)⁻¹.toPath =
      (Path.Homotopic.Quotient.mk (doubleTelescopeRayPath f x hx n)).trans
        ((FundamentalGroup.map (doubleTelescopeIncl f n) (x n) γ)⁻¹.toPath.trans
          (Path.Homotopic.Quotient.mk (doubleTelescopeRayPath f x hx n)).symm) := by
    rw [← map_inv]
    change ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (doubleTelescopeRayPath f x hx n)).symm
      (FundamentalGroup.map (doubleTelescopeIncl f n) (x n) γ⁻¹)).toPath = _
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply, map_inv]
  rw [hinv, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    FundamentalGroup.mapOfEq_rfl]

/-- **Lemma 2.2 (weak homotopy equivalence)**: `universalCoverTelLift` is a weak homotopy
equivalence. -/
theorem universalCoverTelLift_isWeakHomotopyEquivalence
    [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))] [∀ n, ConnectedSpace (K n)]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ))) :
    (universalCoverTelLift f x hx hf).IsWeakHomotopyEquivalence := by
  have : ∀ n, PathConnectedSpace (K n) := fun n ↦ pathConnectedSpace_of_connectedSpace_cwComplex
  let _ : CWComplex (univ : Set (DoubleMappingTelescope f)) :=
    cwComplexDoubleMappingTelescope f hf
  let xtilde : ∀ n, UniversalCover (x n) := fun n ↦ UniversalCover.basepointLift (x n)
  have hxtilde : ∀ n, universalLiftSeq f x hx n (xtilde n) = xtilde (n + 1) :=
    universalLiftSeq_apply_basepointLift f x hx
  let z₀ := doubleTelescopeIncl f 0 (x 0)
  let z0tilde := doubleTelescopeIncl (universalLiftSeq f x hx) 0 (xtilde 0)
  have hbase : universalCoverTelLift f x hx hf z0tilde = UniversalCover.basepointLift z₀ :=
    universalCoverTelLift_basepoint f x hx hf
  rw [ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective z0tilde]
  intro k
  match k with
  | 0 =>
    have hsub1 : Subsingleton (π_ 0 (DoubleMappingTelescope (universalLiftSeq f x hx)) z0tilde) :=
      (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z0tilde).mp inferInstance
    have hsub2 : Subsingleton
        (π_ 0 (UniversalCover z₀) (universalCoverTelLift f x hx hf z0tilde)) :=
      (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).mp inferInstance
    exact ⟨fun _ _ _ ↦ hsub1.elim _ _, fun y ↦ ⟨⟦GenLoop.const⟧, hsub2.elim _ _⟩⟩
  | 1 =>
    have : SimplyConnectedSpace (DoubleMappingTelescope (universalLiftSeq f x hx)) :=
      simplyConnectedSpace_doubleMappingTelescope_universalLiftSeq f x hx
    have : SimplyConnectedSpace (UniversalCover z₀) := UniversalCover.simplyConnectedSpace z₀
    have hsub1 : Subsingleton (π_ 1 (DoubleMappingTelescope (universalLiftSeq f x hx)) z0tilde) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    have hsub2 : Subsingleton
        (π_ 1 (UniversalCover z₀) (universalCoverTelLift f x hx hf z0tilde)) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    exact ⟨fun _ _ _ ↦ hsub1.elim _ _, fun y ↦ ⟨1, hsub2.elim _ _⟩⟩
  | m + 2 =>
    have hcov_tel := UniversalCover.isCoveringMap z₀
    let projC : C(UniversalCover z₀, DoubleMappingTelescope f) :=
      ⟨UniversalCover.proj, hcov_tel.continuous⟩
    have hcomp_p : projC.comp (universalCoverTelLift f x hx hf) = universalCoverTelProj f x hx := by
      ext z; exact proj_universalCoverTelLift f x hx hf z
    have hproj_bij : Function.Bijective (HomotopyGroup.map (N := Fin (m + 2)) projC
        (show projC (universalCoverTelLift f x hx hf z0tilde) = z₀ by simp [projC, hbase])) :=
      HomotopyGroup.map_bijective hcov_tel _
    have hp0 : universalCoverTelProj f x hx z0tilde = z₀ := by simp [z0tilde, z₀, xtilde]
    have hpN : ∀ N : ℤ, universalCoverTelProj f x hx
        (doubleTelescopeIncl (universalLiftSeq f x hx) N (xtilde N)) =
        doubleTelescopeIncl f N (x N) := fun N ↦ by simp [xtilde]
    suffices hp_bij : Function.Bijective
        (HomotopyGroup.map (N := Fin (m + 2)) (universalCoverTelProj f x hx) hp0) by
      have hfac := HomotopyGroup.map_comp_map_of_comp_eq (N := Fin (m + 2)) hcomp_p
        (show projC (universalCoverTelLift f x hx hf z0tilde) = z₀ by simp [projC, hbase]) rfl hp0
      exact ⟨fun a b hab ↦ hp_bij.1 (by rw [← hfac]; simp [hab]), fun b ↦ by
        obtain ⟨a, ha⟩ := hp_bij.2 (HomotopyGroup.map projC _ b)
        exact ⟨a, hproj_bij.1 ((congrFun hfac a).trans ha)⟩⟩
    have hmap_tr : ∀ (N : ℤ) (hN : 0 ≤ N)
        (a : π_ (m + 2) (DoubleMappingTelescope (universalLiftSeq f x hx)) z0tilde),
        HomotopyGroup.map (universalCoverTelProj f x hx) (hpN N)
          (homotopyGroupTransport
            (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN) a) =
        homotopyGroupTransport (stagePushRayPath f x hx N hN)
          (HomotopyGroup.map (universalCoverTelProj f x hx) hp0 a) := by
      intro N hN a
      have h1 := TauCeti.map_homotopyGroupEquivOfPath (universalCoverTelProj f x hx)
        (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN) a
      have hpath_map :
          (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN).map
            (universalCoverTelProj f x hx).continuous =
          (stagePushRayPath f x hx N hN).cast hp0 (hpN N) := by
        ext s
        change universalCoverTelProj f x hx
          (stagePushHomotopy (universalLiftSeq f x hx) N (s, z0tilde)) =
            stagePushHomotopy f N (s, z₀)
        rw [universalCoverTelProj, telescopeSeqMap_stagePushHomotopy]
        exact congrArg (fun u ↦ stagePushHomotopy f N (s, u)) hp0
      have h_eq : ∀ {y₀ y₁ : DoubleMappingTelescope f}
          (hy₀ : universalCoverTelProj f x hx z0tilde = y₀)
          (hy₁ : universalCoverTelProj f x hx
            (doubleTelescopeIncl (universalLiftSeq f x hx) N (xtilde N)) = y₁)
          (γ : Path y₀ y₁)
          (_ : (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN).map
            (universalCoverTelProj f x hx).continuous = γ.cast hy₀ hy₁),
          HomotopyGroup.map (universalCoverTelProj f x hx) hy₁
            (homotopyGroupTransport
              (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN) a) =
          homotopyGroupTransport γ (HomotopyGroup.map (universalCoverTelProj f x hx) hy₀ a) := by
        rintro _ _ rfl rfl γ hγ
        simpa [TauCeti.homotopyGroupEquivOfPath_apply, hγ] using h1
      exact h_eq hp0 (hpN N) (stagePushRayPath f x hx N hN) hpath_map
    have hcomm_stage : ∀ (N : ℤ) (u : π_ (m + 2) (UniversalCover (x N)) (xtilde N)),
        HomotopyGroup.map (universalCoverTelProj f x hx) (hpN N)
          (HomotopyGroup.map (doubleTelescopeIncl (universalLiftSeq f x hx) N) rfl u) =
        HomotopyGroup.map (doubleTelescopeIncl f N) rfl
          (HomotopyGroup.map ⟨UniversalCover.proj, UniversalCover.continuous_proj (x N)⟩
            (UniversalCover.proj_basepointLift (x N)) u) := fun N u ↦ by
      rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
      exact HomotopyGroup.map_congr (by ext e; simp) _ _ _
    constructor
    · -- Injectivity of `p_*` on `π_{m+2}` (`main.tex` lines 158–161)
      have hker : ∀ a : π_ (m + 2) (DoubleMappingTelescope (universalLiftSeq f x hx)) z0tilde,
          HomotopyGroup.map (universalCoverTelProj f x hx) hp0 a = 1 → a = 1 := by
        intro a ha
        obtain ⟨p, hp⟩ := Quotient.exists_rep a
        obtain ⟨N, hN, _, q, hfac⟩ :=
          exists_genLoop_stage_factorization (universalLiftSeq f x hx) xtilde hxtilde p 0
        let qC : π_ (m + 2) (UniversalCover (x N)) (xtilde N) := ⟦q⟧
        have hfac' : homotopyGroupTransport
            (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN) a =
            HomotopyGroup.map (doubleTelescopeIncl (universalLiftSeq f x hx) N) rfl qC :=
          hp ▸ hfac
        have hq_triv_tel : HomotopyGroup.map (doubleTelescopeIncl f N) rfl
            (HomotopyGroup.map ⟨UniversalCover.proj, UniversalCover.continuous_proj (x N)⟩
              (UniversalCover.proj_basepointLift (x N)) qC) = 1 := by
          rw [← hcomm_stage N qC, ← hfac', hmap_tr N hN a, ha]
          exact (TauCeti.homotopyGroupMulEquivOfPath_apply _ _).symm.trans
            (TauCeti.homotopyGroupMulEquivOfPath (stagePushRayPath f x hx N hN)).map_one
        have hq_triv_mk : (⟦GenLoop.map (doubleTelescopeIncl f N) rfl
            (GenLoop.map ⟨UniversalCover.proj, UniversalCover.continuous_proj (x N)⟩
              (UniversalCover.proj_basepointLift (x N)) q)⟧ :
            π_ (m + 2) (DoubleMappingTelescope f) (doubleTelescopeIncl f N (x N))) =
            ⟦GenLoop.const⟧ := by
          rw [← HomotopyGroup.map_mk, ← HomotopyGroup.map_mk,
            HomotopyGroup.mk_const_eq_one (N := Fin (m + 2))]
          exact hq_triv_tel
        obtain ⟨Knull⟩ := Quotient.exact hq_triv_mk
        obtain ⟨hi, hhi⟩ :=
          (isCompact_range ((doubleTelescopeHeight f).continuous.comp Knull.continuous)).bddAbove
        let M : ℤ := max N ⌈hi⌉
        have hNM : N ≤ M := le_max_left _ _
        have hKmem : ∀ uv, stagePushHomotopy f M (1, Knull uv) ∈ range (doubleTelescopeIncl f M) :=
          fun uv ↦ stagePushHomotopy_one_mem_range_incl f M <|
            (hhi (mem_range_self uv)).trans ((Int.le_ceil hi).trans
              (by exact_mod_cast le_max_right N ⌈hi⌉))
        choose L₀ hL₀ using hKmem
        have hL_cont : Continuous L₀ :=
          (isClosedEmbedding_doubleTelescopeIncl f M).isEmbedding.continuous_iff.mpr
            (((stagePushHomotopy f M).continuous.comp
              (continuous_const.prodMk Knull.continuous)).congr fun uv ↦ (hL₀ uv).symm)
        let iterN : C(K N, K M) := iterSeq f (M - N).toNat N M (by omega)
        let iterNtilde : C(UniversalCover (x N), UniversalCover (x M)) :=
          iterSeq (universalLiftSeq f x hx) (M - N).toNat N M (by omega)
        have hiter_x : iterN (x N) = x M := iterSeq_coherent f x hx _ N M (by omega)
        have hiter_xtilde : iterNtilde (xtilde N) = xtilde M :=
          iterSeq_coherent (universalLiftSeq f x hx) xtilde hxtilde _ N M (by omega)
        have hL_zero : ∀ v, L₀ (0, v) = iterN (UniversalCover.proj (q v)) := fun v ↦
          (isClosedEmbedding_doubleTelescopeIncl f M).injective <| by
            rw [hL₀ (0, v), Knull.apply_zero v, GenLoop.coe_map, GenLoop.coe_map]
            exact stagePushHomotopy_one_incl f M N hNM (UniversalCover.proj (q v))
        have hL_one : ∀ v, L₀ (1, v) = x M := fun v ↦
          (isClosedEmbedding_doubleTelescopeIncl f M).injective <| by
            rw [hL₀ (1, v), Knull.apply_one v]
            change stagePushHomotopy f M (1, doubleTelescopeIncl f N (x N)) = _
            rw [stagePushHomotopy_one_incl f M N hNM (x N)]
            exact congrArg (doubleTelescopeIncl f M) hiter_x
        have hpush_triv_K : HomotopyGroup.map iterN hiter_x
            (HomotopyGroup.map ⟨UniversalCover.proj, UniversalCover.continuous_proj (x N)⟩
              (UniversalCover.proj_basepointLift (x N)) qC) = 1 := by
          change HomotopyGroup.map iterN hiter_x
            (HomotopyGroup.map ⟨UniversalCover.proj, UniversalCover.continuous_proj (x N)⟩
              (UniversalCover.proj_basepointLift (x N)) ⟦q⟧) = 1
          rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk,
            ← HomotopyGroup.mk_const_eq_one (N := Fin (m + 2))]
          exact Quotient.sound ⟨{
            toFun := L₀
            continuous_toFun := hL_cont
            map_zero_left := fun v ↦ (hL_zero v).trans (by
              rw [GenLoop.coe_map, GenLoop.coe_map]; rfl)
            map_one_left := hL_one
            prop' := fun t v hv ↦
              (isClosedEmbedding_doubleTelescopeIncl f M).injective <| by
                change doubleTelescopeIncl f M (L₀ (t, v)) = _
                rw [hL₀ (t, v), Knull.eq_fst t hv, GenLoop.coe_map, GenLoop.coe_map,
                  GenLoop.coe_map, GenLoop.coe_map]
                change stagePushHomotopy f M (1, doubleTelescopeIncl f N (q v).proj) =
                  doubleTelescopeIncl f M (iterN (q v).proj)
                exact stagePushHomotopy_one_incl f M N hNM (q v).proj }⟩
        have hpush_triv_Ktilde : HomotopyGroup.map iterNtilde hiter_xtilde qC = 1 := by
          apply (HomotopyGroup.map_bijective (N := Fin (m + 2))
            (UniversalCover.isCoveringMap (x M)) (UniversalCover.proj_basepointLift (x M))).1
          rw [HomotopyGroup.map_one, HomotopyGroup.map_comp_apply]
          have hcomm : (⟨UniversalCover.proj, UniversalCover.continuous_proj (x M)⟩ :
              C(UniversalCover (x M), K M)).comp iterNtilde =
              iterN.comp ⟨UniversalCover.proj, UniversalCover.continuous_proj (x N)⟩ := by
            ext e
            exact iterSeq_comm (f := universalLiftSeq f x hx) (g := f)
              (fun j ↦ ⟨UniversalCover.proj, UniversalCover.continuous_proj (x j)⟩)
              (fun j u ↦ (proj_universalLiftSeq f x hx j u).symm) _ N M (by omega) e
          rw [HomotopyGroup.map_congr hcomm _ (by simp [xtilde, hiter_x]),
            ← HomotopyGroup.map_comp_apply]
          exact hpush_triv_K
        let Hpush : (doubleTelescopeIncl (universalLiftSeq f x hx) N).Homotopy
            ((doubleTelescopeIncl (universalLiftSeq f x hx) M).comp iterNtilde) :=
          { toFun := fun se ↦ stagePushHomotopy (universalLiftSeq f x hx) M
              (se.1, doubleTelescopeIncl (universalLiftSeq f x hx) N se.2)
            continuous_toFun := (stagePushHomotopy (universalLiftSeq f x hx) M).continuous.comp
              (continuous_fst.prodMk ((doubleTelescopeIncl _ N).continuous.comp continuous_snd))
            map_zero_left := fun e ↦ stagePushHomotopy_zero _ M _
            map_one_left := fun e ↦ stagePushHomotopy_one_incl
              (universalLiftSeq f x hx) M N hNM e }
        have hq_triv_teltilde : HomotopyGroup.map (doubleTelescopeIncl (universalLiftSeq f x hx) N)
            rfl qC = 1 := by
          have ht := TauCeti.homotopyGroupTransport_map Hpush (x := xtilde N)
            (y₀ := doubleTelescopeIncl (universalLiftSeq f x hx) N (xtilde N))
            (y₁ := doubleTelescopeIncl (universalLiftSeq f x hx) M (xtilde M)) rfl
            (by simp [hiter_xtilde]) qC
          rw [← HomotopyGroup.map_comp_apply
            (g := doubleTelescopeIncl (universalLiftSeq f x hx) M) (hg := rfl)
            (f := iterNtilde) (hf := hiter_xtilde), hpush_triv_Ktilde, HomotopyGroup.map_one] at ht
          have hinv := congrArg (homotopyGroupTransport
            ((Hpush.evalAt (xtilde N)).cast rfl (by simp [hiter_xtilde])).symm) ht
          rw [transport_symm_cancel] at hinv
          exact hinv.trans ((TauCeti.homotopyGroupMulEquivOfPath_apply _ _).symm.trans
            (TauCeti.homotopyGroupMulEquivOfPath _).map_one)
        rw [hq_triv_teltilde] at hfac'
        have hinv := congrArg (homotopyGroupTransport
          (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN).symm) hfac'
        rw [transport_symm_cancel] at hinv
        exact hinv.trans ((TauCeti.homotopyGroupMulEquivOfPath_apply _ _).symm.trans
          (TauCeti.homotopyGroupMulEquivOfPath _).map_one)
      intro a b hab
      exact mul_inv_eq_one.mp (hker (a * b⁻¹) (by
        rw [HomotopyGroup.map_mul, HomotopyGroup.map_inv, hab, mul_inv_cancel]))
    · -- Surjectivity of `p_*` on `π_{m+2}` (`main.tex` lines 162–163)
      intro c
      obtain ⟨p, hp⟩ := Quotient.exists_rep c
      obtain ⟨N, hN, _, q, hfac⟩ := exists_genLoop_stage_factorization f x hx p 0
      have hfac' : homotopyGroupTransport (stagePushRayPath f x hx N hN) c =
          HomotopyGroup.map (doubleTelescopeIncl f N) rfl (⟦q⟧ : π_ (m + 2) (K N) (x N)) :=
        hp ▸ hfac
      obtain ⟨qtilde, hqtilde⟩ := (HomotopyGroup.map_bijective (N := Fin (m + 2))
        (e := xtilde N) (UniversalCover.isCoveringMap (x N))
        (UniversalCover.proj_basepointLift (x N))).2 (⟦q⟧ : π_ (m + 2) (K N) (x N))
      let a : π_ (m + 2) (DoubleMappingTelescope (universalLiftSeq f x hx)) z0tilde :=
        homotopyGroupTransport (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN).symm
          (HomotopyGroup.map (doubleTelescopeIncl (universalLiftSeq f x hx) N) rfl qtilde)
      refine ⟨a, ?_⟩
      have h1 := hmap_tr N hN a
      have ha_tr : homotopyGroupTransport
          (stagePushRayPath (universalLiftSeq f x hx) xtilde hxtilde N hN) a =
          HomotopyGroup.map (doubleTelescopeIncl (universalLiftSeq f x hx) N) rfl qtilde := by
        dsimp only [a]
        rw [← Function.comp_apply (f := homotopyGroupTransport _),
          ← TauCeti.homotopyGroupTransport_trans,
          TauCeti.homotopyGroupTransport_congr (Path.Homotopic.symm_trans _),
          TauCeti.homotopyGroupTransport_refl, id_eq]
      rw [ha_tr, hcomm_stage N qtilde, hqtilde, ← hfac'] at h1
      have hinv := congrArg (homotopyGroupTransport (stagePushRayPath f x hx N hN).symm) h1.symm
      rw [transport_symm_cancel, transport_symm_cancel] at hinv
      exact hinv

/-- For a sequence of pointed cellular maps `f_n : K_n → K_{n+1}` on connected Hausdorff CW
complexes, the natural projection `p : Tel({f̃_n}) → Tel({f_n})` lifts to a homotopy equivalence
`g : Tel({f̃_n}) ≃ₕ UniversalCover (ι_0 (x 0))` with `e.toFun = universalCoverTelLift f x hx hf`. -/
theorem universalCoverOfTel [∀ n, T2Space (K n)] [∀ n, CWComplex (univ : Set (K n))]
    [∀ n, ConnectedSpace (K n)]
    (f : ∀ n : ℤ, C(K n, K (n + 1))) (x : ∀ n, K n) (hx : ∀ n, f n (x n) = x (n + 1))
    (hf : ∀ n, IsCellular (univ : Set (K n)) (univ : Set (K (n + 1)))
      (TopCat.ofHom ((f n).restrictPreimage univ))) :
    ∃ e : DoubleMappingTelescope (universalLiftSeq f x hx) ≃ₕ
        UniversalCover (doubleTelescopeIncl f 0 (x 0)),
      e.toFun = universalCoverTelLift f x hx hf := by
  let _ : ∀ n, T2Space (UniversalCover (x n)) :=
    fun n ↦ (UniversalCover.isCoveringMap (x n)).t2Space
  let _ : ∀ n, CWComplex (univ : Set (UniversalCover (x n))) :=
    fun n ↦ TauCeti.cwComplexPreimage (univ : Set (K n)) (UniversalCover.isCoveringMap (x n))
  let _ : CWComplex (univ : Set (DoubleMappingTelescope f)) :=
    cwComplexDoubleMappingTelescope f hf
  have : CWType (DoubleMappingTelescope (universalLiftSeq f x hx)) :=
    cwType_doubleMappingTelescope (universalLiftSeq f x hx)
      (isCellular_universalLiftSeq f x hx hf)
  have : T2Space (UniversalCover (doubleTelescopeIncl f 0 (x 0))) :=
    (UniversalCover.isCoveringMap (doubleTelescopeIncl f 0 (x 0))).t2Space
  let _ : CWComplex (univ : Set (UniversalCover (doubleTelescopeIncl f 0 (x 0)))) :=
    cwComplexPreimageUniversalCover (doubleTelescopeIncl f 0 (x 0))
  have : CWType (UniversalCover (doubleTelescopeIncl f 0 (x 0))) := CWType.of_cwComplex_univ _
  have hw := universalCoverTelLift_isWeakHomotopyEquivalence f x hx hf
  exact ⟨hw.homotopyEquiv, hw.homotopyEquiv_toFun⟩

/-- Specialization of Lemma 2.2 (`universalCoverOfTel`) to the constant sequence `f_n = f`. -/
theorem universalCoverOfTel_self {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [ConnectedSpace X]
    (f : C(X, X)) (x₀ : X) (hx₀ : f x₀ = x₀)
    (hf : IsCellular (univ : Set X) (univ : Set X) (TopCat.ofHom (f.restrictPreimage univ))) :
    ∃ e : DoubleMappingTelescope (universalLiftSeq (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀)) ≃ₕ
        UniversalCover (doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 x₀),
      e.toFun = universalCoverTelLift (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) (fun _ ↦ hf) :=
  universalCoverOfTel (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) (fun _ ↦ hf)

end UniversalCoverTel

end Papers.arxiv_2408_02785
