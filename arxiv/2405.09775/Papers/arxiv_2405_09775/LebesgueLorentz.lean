module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09775.Basic
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic

import PaperLib.MeasureTheory.Function.Basic

/-!
# Lebesgue–Lorentz Realization, Decreasing Rearrangement `E`-Identity, and Sharp Bounds

This module formalizes the Lebesgue–Lorentz realization of bilateral approximation spaces on
measurable quasi-normed-group-valued functions over a measure space `(X, μ)`:

1. **Quotient measurable functions (`AEMeasFun`), `L^0_μ(A)`, and `L^∞_μ(A)`**: equivalence
   classes of measurable maps `X → A` modulo `μ`-a.e. equality, the support-measure quasi-norm
   `‖f‖_0 = μ {x | f x ≠ 0}` (`K₀ = 1`), the essential-supremum quasi-norm `‖f‖_∞` (`K₁ = K`),
   the compatible couple `lebesgueZeroInfCouple`, sequential separation
   `isSeparated_lebesgueZeroInfCouple`, and bridges from `AEStronglyMeasurable` maps and
   `MeasureTheory.Lp E ∞ μ`.
2. **Exact identity `E(t, f; L^0_μ, L^∞_μ) = f*(t)`**: pointwise equality for all `t ≥ 0` and
   `f ∈ L^∞_μ(A)`, plus the `TauCeti.multHaar`-a.e. coincidence for `eFunctionalStrict`.
3. **Lorentz-space isometry and Lebesgue diagonal**: identification of `approxScaleENorm s τ` on
   `(L^0_μ, L^∞_μ)` with `MeasureTheory.eLorentzNorm` at `(s⁻¹, τ)` for all `0 < s` and
   `0 ≤ τ ≤ ∞`, together with the diagonal Lebesgue specialization `τ = s⁻¹` (including `L¹_μ` at
   `s = 1, τ = 1`) and the `ApproxScaleSpace` / `KTwoSpace` quasi-normed group identifications.
4. **Sharp bilateral Bernstein–Jackson and Chebyshev/Markov bounds**: sharp Jackson and bilateral
   Bernstein–Jackson inequalities on `(L^0_μ, L^∞_μ)` and `L^0_μ ∩ L^∞_μ`, together with sharp
   Chebyshev/Markov rearrangement inequalities for `0 < p < ∞` and `p = 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2405_09775

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Measurable `A`-valued functions modulo `μ`-a.e. equality -/

section AEMeasFun

/-- Equivalence relation of `μ`-almost-everywhere equality on measurable maps `X → A`. -/
@[expose]
def aeMeasSetoid (X A : Type*) [MeasurableSpace X] [MeasurableSpace A] (μ : Measure X) :
    Setoid {f : X → A // Measurable f} where
  r f g := f.1 =ᵐ[μ] g.1
  iseqv := ⟨fun f ↦ ae_eq_refl f.1, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Measurable `A`-valued functions on `(X, μ)` modulo `μ`-almost-everywhere equality. -/
@[ext]
structure AEMeasFun (X A : Type*) [MeasurableSpace X] [MeasurableSpace A] (μ : Measure X) where
  ofQuot ::
  /-- Underlying `μ`-a.e. equivalence class. -/
  toQuot : Quotient (aeMeasSetoid X A μ)

namespace AEMeasFun

section Basic

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] {μ : Measure X}

/-- Equivalence class in `AEMeasFun X A μ` of a measurable map `f : X → A`. -/
def mk (μ : Measure X) (f : X → A) (hf : Measurable f) : AEMeasFun X A μ :=
  ofQuot (Quotient.mk (aeMeasSetoid X A μ) ⟨f, hf⟩)

@[simp] theorem mk_eq_mk_iff {f g : X → A} {hf : Measurable f} {hg : Measurable g} :
    mk μ f hf = mk μ g hg ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ Quotient.eq.mp (congrArg toQuot h), fun h ↦ AEMeasFun.ext (Quotient.sound h)⟩

/-- Induction principle on `AEMeasFun X A μ`. -/
@[elab_as_elim] private theorem ind {motive : AEMeasFun X A μ → Prop}
    (h : ∀ (f : X → A) (hf : Measurable f), motive (mk μ f hf)) (u : AEMeasFun X A μ) :
    motive u := by
  rcases u with ⟨q⟩
  exact Quotient.ind (motive := fun q ↦ motive (ofQuot q)) (fun ⟨f, hf⟩ ↦ h f hf) q

/-- Two-variable induction principle on `AEMeasFun X A μ`. -/
@[elab_as_elim] private theorem ind₂ {motive : AEMeasFun X A μ → AEMeasFun X A μ → Prop}
    (h : ∀ (f : X → A) (hf : Measurable f) (g : X → A) (hg : Measurable g),
      motive (mk μ f hf) (mk μ g hg)) (u v : AEMeasFun X A μ) : motive u v :=
  ind (fun f hf ↦ ind (fun g hg ↦ h f hf g hg) v) u

/-- Chosen measurable representative of an element of `AEMeasFun X A μ`. -/
def rep (u : AEMeasFun X A μ) : X → A := (Quotient.out u.toQuot).1
theorem measurable_rep (u : AEMeasFun X A μ) : Measurable u.rep := (Quotient.out u.toQuot).2
@[simp] theorem mk_rep (u : AEMeasFun X A μ) : mk μ u.rep u.measurable_rep = u :=
  AEMeasFun.ext (Quotient.out_eq u.toQuot)

end Basic

section Group

variable {X A : Type*} [MeasurableSpace X] [AddCommGroup A] [MeasurableSpace A] {μ : Measure X}

instance : Zero (AEMeasFun X A μ) := ⟨mk μ (fun _ ↦ (0 : A)) measurable_const⟩
@[simp] theorem mk_zero : mk μ (fun _ : X ↦ (0 : A)) measurable_const = 0 := by rfl
instance [MeasurableAdd₂ A] : Add (AEMeasFun X A μ) where
  add u v := ofQuot (Quotient.liftOn₂ u.toQuot v.toQuot
    (fun f g ↦ Quotient.mk (aeMeasSetoid X A μ) ⟨f.1 + g.1, f.2.add g.2⟩)
    (fun _ _ _ _ hf hg ↦ Quotient.sound (hf.add hg)))
@[simp] theorem mk_add [MeasurableAdd₂ A] (f g : X → A) (hf : Measurable f) (hg : Measurable g) :
    mk μ f hf + mk μ g hg = mk μ (f + g) (hf.add hg) := by rfl
instance [MeasurableNeg A] : Neg (AEMeasFun X A μ) where
  neg u := ofQuot (Quotient.liftOn u.toQuot
    (fun f ↦ Quotient.mk (aeMeasSetoid X A μ) ⟨-f.1, f.2.neg⟩)
    (fun _ _ hf ↦ Quotient.sound hf.neg))
@[simp] theorem mk_neg [MeasurableNeg A] (f : X → A) (hf : Measurable f) :
    -mk μ f hf = mk μ (-f) hf.neg := by rfl
instance [MeasurableAdd₂ A] [MeasurableNeg A] : Sub (AEMeasFun X A μ) where
  sub u v := ofQuot (Quotient.liftOn₂ u.toQuot v.toQuot
    (fun f g ↦ Quotient.mk (aeMeasSetoid X A μ) ⟨f.1 - g.1, f.2.sub g.2⟩)
    (fun _ _ _ _ hf hg ↦ Quotient.sound (hf.sub hg)))
@[simp] theorem mk_sub [MeasurableAdd₂ A] [MeasurableNeg A] (f g : X → A) (hf : Measurable f)
    (hg : Measurable g) : mk μ f hf - mk μ g hg = mk μ (f - g) (hf.sub hg) := by rfl

instance [MeasurableAdd₂ A] [MeasurableNeg A] : AddCommGroup (AEMeasFun X A μ) where
  add_assoc u v w := by
    induction u, v using ind₂ with | h f hf g hg => induction w using ind with | h k hk =>
      rw [mk_add, mk_add, mk_add, mk_add, mk_eq_mk_iff]; exact ae_of_all μ fun x ↦ add_assoc _ _ _
  zero_add u := by
    induction u using ind with | h f hf =>
      change mk μ (fun _ ↦ (0 : A)) measurable_const + mk μ f hf = mk μ f hf
      rw [mk_add, mk_eq_mk_iff]; exact ae_of_all μ fun x ↦ zero_add (f x)
  add_zero u := by
    induction u using ind with | h f hf =>
      change mk μ f hf + mk μ (fun _ ↦ (0 : A)) measurable_const = mk μ f hf
      rw [mk_add, mk_eq_mk_iff]; exact ae_of_all μ fun x ↦ add_zero (f x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by
    induction u using ind with | h f hf =>
      change -mk μ f hf + mk μ f hf = mk μ (fun _ ↦ (0 : A)) measurable_const
      rw [mk_neg, mk_add, mk_eq_mk_iff]; exact ae_of_all μ fun x ↦ neg_add_cancel (f x)
  add_comm u v := by
    induction u, v using ind₂ with | h f hf g hg =>
      rw [mk_add, mk_add, mk_eq_mk_iff]; exact ae_of_all μ fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg u v := by
    induction u, v using ind₂ with | h f hf g hg =>
      rw [mk_sub, mk_neg, mk_add, mk_eq_mk_iff]; exact ae_of_all μ fun x ↦ sub_eq_add_neg _ _

end Group

section NormedBridge

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableAdd₂ E] (μ : Measure X)

/-- Canonical embedding of `X →ₘ[μ] E` into `AEMeasFun X E μ` for a Borel measurable normed
additive group `E`. -/
def ofAEEqFun : (X →ₘ[μ] E) →+ AEMeasFun X E μ where
  toFun f := mk μ f f.measurable
  map_zero' := by
    change mk μ (0 : X →ₘ[μ] E) _ = mk μ (fun _ ↦ (0 : E)) measurable_const
    rw [mk_eq_mk_iff]; exact AEEqFun.coeFn_zero
  map_add' f g := by
    change mk μ (f + g : X →ₘ[μ] E) _ = mk μ f f.measurable + mk μ g g.measurable
    rw [mk_add, mk_eq_mk_iff]; exact AEEqFun.coeFn_add f g

theorem ofAEEqFun_apply (f : X →ₘ[μ] E) : ofAEEqFun μ f = mk μ f f.measurable := by rfl
theorem ofAEEqFun_injective : Function.Injective (ofAEEqFun (X := X) (E := E) μ) := by
  intro f g h; rw [ofAEEqFun_apply, ofAEEqFun_apply, mk_eq_mk_iff] at h; exact AEEqFun.ext h

end NormedBridge

end AEMeasFun

end AEMeasFun

/-! ### 2. `L^0_μ` and `L^∞_μ` functionals, spaces, and compatible couple -/

section Functionals

variable {X A : Type*} [MeasurableSpace X]

/-- Support-measure `L^0_μ` functional `‖f‖_0 = μ {x | f x ≠ 0}` on `X → A`. -/
def eLpZeroFun [Zero A] (μ : Measure X) (f : X → A) : ℝ≥0∞ := μ {x : X | f x ≠ 0}
theorem eLpZeroFun_def [Zero A] (μ : Measure X) (f : X → A) :
    eLpZeroFun μ f = μ {x : X | f x ≠ 0} := by rfl

theorem eLpZeroFun_congr_ae [Zero A] {μ : Measure X} {f g : X → A} (h : f =ᵐ[μ] g) :
    eLpZeroFun μ f = eLpZeroFun μ g := by
  have hle : ∀ {u v : X → A}, u =ᵐ[μ] v → eLpZeroFun μ u ≤ eLpZeroFun μ v := fun {u v} huv ↦ by
    have hsub : {x : X | u x ≠ 0} ⊆ {x : X | v x ≠ 0} ∪ {x : X | u x ≠ v x} := fun x hx ↦ by
      by_cases hv : v x = 0
      · exact Or.inr fun huvx ↦ hx (huvx.trans hv)
      · exact Or.inl hv
    rw [eLpZeroFun_def, eLpZeroFun_def]
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp huv, add_zero]))
  exact le_antisymm (hle h) (hle h.symm)

@[simp] theorem eLpZeroFun_zero [Zero A] (μ : Measure X) : eLpZeroFun μ (0 : X → A) = 0 := by
  simp [eLpZeroFun_def]
@[simp] theorem eLpZeroFun_neg [AddCommGroup A] (μ : Measure X) (f : X → A) :
    eLpZeroFun μ (-f) = eLpZeroFun μ f := by simp [eLpZeroFun_def]

theorem eLpZeroFun_add_le [AddCommGroup A] (μ : Measure X) (f g : X → A) :
    eLpZeroFun μ (f + g) ≤ eLpZeroFun μ f + eLpZeroFun μ g := by
  have hsub : {x : X | (f + g) x ≠ 0} ⊆ {x : X | f x ≠ 0} ∪ {x : X | g x ≠ 0} := fun x hx ↦ by
    by_contra hnot; simp only [mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hx (by simp [Pi.add_apply, hnot.1, hnot.2])
  exact (measure_mono hsub).trans (measure_union_le _ _)

theorem eLpZeroFun_eq_zero_iff [Zero A] (μ : Measure X) (f : X → A) :
    eLpZeroFun μ f = 0 ↔ f =ᵐ[μ] 0 := by rw [eLpZeroFun_def, Filter.EventuallyEq, ae_iff]; simp

theorem eLpZeroFun_eq_measure_of_supp [Zero A] {μ : Measure X} {f : X → A} {S : Set X}
    (hS : MeasurableSet S) (hzero : ∀ x ∉ S, f x = 0)
    (hne : ∀ᵐ x ∂(μ.restrict S), f x ≠ 0) : eLpZeroFun μ f = μ S := by
  have hsub : {x : X | f x ≠ 0} ⊆ S := fun x hx ↦ by_contra fun hxS ↦ hx (hzero x hxS)
  have hnull : μ (S \ {x : X | f x ≠ 0}) = 0 := by
    have hrest : μ.restrict S {x : X | ¬ f x ≠ 0} = 0 := ae_iff.mp hne
    simp only [not_not] at hrest; rw [Measure.restrict_apply' hS] at hrest
    convert hrest using 2; ext x; simp [and_comm]
  rw [eLpZeroFun_def, ← Set.sdiff_sdiff_cancel_left hsub, MeasureTheory.measure_sdiff_null hnull]

theorem measurableSet_support_of_measurable [AddCommGroup A] [Norm A] [MeasurableSpace A]
    {K : ℝ} (hA : NormedSpace.IsQuasiNormedGroup A K) (hnorm : Measurable (norm : A → ℝ))
    {f : X → A} (hf : Measurable f) : MeasurableSet {x : X | f x ≠ 0} := by
  have heq : {x : X | f x ≠ 0} = (fun x ↦ ‖f x‖) ⁻¹' {(0 : ℝ)}ᶜ := by
    ext x; simp [hA.norm_eq_zero]
  rw [heq]; exact (hnorm.comp hf) (measurableSet_singleton (0 : ℝ)).compl

/-- Essential-supremum `L^∞_μ` functional `‖f‖_∞ = essSup (x ↦ ENNReal.ofReal ‖f x‖) μ`. -/
def eLpInfFun [Norm A] (μ : Measure X) (f : X → A) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal ‖f x‖) μ
theorem eLpInfFun_def [Norm A] (μ : Measure X) (f : X → A) :
    eLpInfFun μ f = essSup (fun x ↦ ENNReal.ofReal ‖f x‖) μ := by rfl
theorem eLpInfFun_congr_ae [Norm A] {μ : Measure X} {f g : X → A} (h : f =ᵐ[μ] g) :
    eLpInfFun μ f = eLpInfFun μ g :=
  essSup_congr_ae (h.mono fun _ hx ↦ congrArg (fun a ↦ ENNReal.ofReal ‖a‖) hx)
theorem eLpInfFun_zero [AddCommGroup A] [Norm A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) : eLpInfFun μ (0 : X → A) = 0 := by
  rw [eLpInfFun_def, ← nonpos_iff_eq_zero]
  exact essSup_le_of_ae_le 0 (ae_of_all μ fun _ ↦ by simp [hA.norm_zero])
theorem eLpInfFun_neg [AddCommGroup A] [Norm A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) (f : X → A) :
    eLpInfFun μ (-f) = eLpInfFun μ f := by simp [eLpInfFun_def, hA.norm_neg]

theorem eLpInfFun_add_le [AddCommGroup A] [Norm A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) (f g : X → A) :
    eLpInfFun μ (f + g) ≤ ENNReal.ofReal K * (eLpInfFun μ f + eLpInfFun μ g) := by
  rw [eLpInfFun_def]; refine essSup_le_of_ae_le _ ?_
  filter_upwards [ENNReal.ae_le_essSup (fun x ↦ ENNReal.ofReal ‖f x‖) (μ := μ),
    ENNReal.ae_le_essSup (fun x ↦ ENNReal.ofReal ‖g x‖) (μ := μ)] with x hfx hgx
  rw [← eLpInfFun_def] at hfx hgx
  calc ENNReal.ofReal ‖(f + g) x‖
      ≤ ENNReal.ofReal (K * (‖f x‖ + ‖g x‖)) := ENNReal.ofReal_le_ofReal (hA.norm_add_le _ _)
    _ = ENNReal.ofReal K * (ENNReal.ofReal ‖f x‖ + ENNReal.ofReal ‖g x‖) := by
        rw [ENNReal.ofReal_mul hA.pos.le,
          ENNReal.ofReal_add (hA.norm_nonneg _) (hA.norm_nonneg _)]
    _ ≤ ENNReal.ofReal K * (eLpInfFun μ f + eLpInfFun μ g) := by gcongr

theorem eLpInfFun_eq_zero_iff [AddCommGroup A] [Norm A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) (f : X → A) :
    eLpInfFun μ f = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ by rw [eLpInfFun_congr_ae hf, eLpInfFun_zero hA]⟩
  rw [eLpInfFun_def] at h0
  filter_upwards [ENNReal.ae_le_essSup (fun x ↦ ENNReal.ofReal ‖f x‖) (μ := μ)] with x hx
  rw [h0] at hx
  exact (hA.norm_eq_zero _).mp
    (le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hx)) (hA.norm_nonneg _))

theorem eLpInfFun_normed_eq_eLpNormEssSup {E : Type*} [NormedAddCommGroup E] (μ : Measure X)
    (f : X → E) : eLpInfFun μ f = eLpNormEssSup f μ := by
  rw [eLpInfFun_def, eLpNormEssSup_eq_essSup_eNorm]
  congr 1; ext x; exact _root_.ofReal_norm (f x)

/-- Lifted `L^0_μ` functional on `AEMeasFun X A μ`. -/
def eLpZero [Zero A] [MeasurableSpace A] (μ : Measure X) (u : AEMeasFun X A μ) : ℝ≥0∞ :=
  Quotient.liftOn u.toQuot (fun f ↦ eLpZeroFun μ f.1) (fun _ _ h ↦ eLpZeroFun_congr_ae h)
@[simp] theorem eLpZero_mk [Zero A] [MeasurableSpace A] (μ : Measure X) (f : X → A)
    (hf : Measurable f) : eLpZero μ (AEMeasFun.mk μ f hf) = eLpZeroFun μ f := by rfl
theorem eLpZero_rep [Zero A] [MeasurableSpace A] (μ : Measure X) (u : AEMeasFun X A μ) :
    eLpZero μ u = eLpZeroFun μ u.rep := by conv_lhs => rw [← u.mk_rep, eLpZero_mk]
@[simp] theorem eLpZero_zero [AddCommGroup A] [MeasurableSpace A] (μ : Measure X) :
    eLpZero μ (0 : AEMeasFun X A μ) = 0 := eLpZeroFun_zero μ
@[simp] theorem eLpZero_neg [AddCommGroup A] [MeasurableSpace A] [MeasurableNeg A] (μ : Measure X)
    (u : AEMeasFun X A μ) : eLpZero μ (-u) = eLpZero μ u := by
  induction u using AEMeasFun.ind with
  | h f hf => rw [AEMeasFun.mk_neg, eLpZero_mk, eLpZero_mk, eLpZeroFun_neg]
theorem eLpZero_add_le [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] (μ : Measure X)
    (u v : AEMeasFun X A μ) : eLpZero μ (u + v) ≤ eLpZero μ u + eLpZero μ v := by
  induction u, v using AEMeasFun.ind₂ with | h f hf g hg =>
    rw [AEMeasFun.mk_add, eLpZero_mk, eLpZero_mk, eLpZero_mk]; exact eLpZeroFun_add_le μ f g
@[simp] theorem eLpZero_eq_zero_iff [AddCommGroup A] [MeasurableSpace A] (μ : Measure X)
    (u : AEMeasFun X A μ) : eLpZero μ u = 0 ↔ u = 0 := by
  induction u using AEMeasFun.ind with | h f hf =>
    change eLpZeroFun μ f = 0 ↔
      AEMeasFun.mk μ f hf = AEMeasFun.mk μ (fun _ ↦ (0 : A)) measurable_const
    rw [eLpZeroFun_eq_zero_iff, AEMeasFun.mk_eq_mk_iff]; rfl

/-- Lifted `L^∞_μ` functional on `AEMeasFun X A μ`. -/
def eLpInf [Norm A] [MeasurableSpace A] (μ : Measure X) (u : AEMeasFun X A μ) : ℝ≥0∞ :=
  Quotient.liftOn u.toQuot (fun f ↦ eLpInfFun μ f.1) (fun _ _ h ↦ eLpInfFun_congr_ae h)
@[simp] theorem eLpInf_mk [Norm A] [MeasurableSpace A] (μ : Measure X) (f : X → A)
    (hf : Measurable f) : eLpInf μ (AEMeasFun.mk μ f hf) = eLpInfFun μ f := by rfl
theorem eLpInf_rep [Norm A] [MeasurableSpace A] (μ : Measure X) (u : AEMeasFun X A μ) :
    eLpInf μ u = eLpInfFun μ u.rep := by conv_lhs => rw [← u.mk_rep, eLpInf_mk]
theorem eLpInf_zero [AddCommGroup A] [Norm A] [MeasurableSpace A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) :
    eLpInf μ (0 : AEMeasFun X A μ) = 0 := eLpInfFun_zero hA μ
theorem eLpInf_neg [AddCommGroup A] [Norm A] [MeasurableSpace A] [MeasurableNeg A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) (u : AEMeasFun X A μ) :
    eLpInf μ (-u) = eLpInf μ u := by
  induction u using AEMeasFun.ind with
  | h f hf => rw [AEMeasFun.mk_neg, eLpInf_mk, eLpInf_mk, eLpInfFun_neg hA]
theorem eLpInf_add_le [AddCommGroup A] [Norm A] [MeasurableSpace A] [MeasurableAdd₂ A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) (u v : AEMeasFun X A μ) :
    eLpInf μ (u + v) ≤ ENNReal.ofReal K * (eLpInf μ u + eLpInf μ v) := by
  induction u, v using AEMeasFun.ind₂ with | h f hf g hg =>
    rw [AEMeasFun.mk_add, eLpInf_mk, eLpInf_mk, eLpInf_mk]; exact eLpInfFun_add_le hA μ f g
theorem eLpInf_eq_zero_iff [AddCommGroup A] [Norm A] [MeasurableSpace A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) (u : AEMeasFun X A μ) :
    eLpInf μ u = 0 ↔ u = 0 := by
  induction u using AEMeasFun.ind with | h f hf =>
    change eLpInfFun μ f = 0 ↔
      AEMeasFun.mk μ f hf = AEMeasFun.mk μ (fun _ ↦ (0 : A)) measurable_const
    rw [eLpInfFun_eq_zero_iff hA, AEMeasFun.mk_eq_mk_iff]; rfl

/-- Decreasing rearrangement lifted to `AEMeasFun X A μ`. -/
def rearrangement [Norm A] [MeasurableSpace A] (μ : Measure X) (u : AEMeasFun X A μ) (t : ℝ) :
    ℝ≥0∞ :=
  Quotient.liftOn u.toQuot
    (fun f ↦ μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f.1 x‖) t)
    (fun _ _ h ↦ congrFun (μ.decreasingRearrangement_congr_ae
      (h.mono fun _ hx ↦ congrArg (fun a ↦ ENNReal.ofReal ‖a‖) hx)) t)
@[simp] theorem rearrangement_mk [Norm A] [MeasurableSpace A] (μ : Measure X) (f : X → A)
    (hf : Measurable f) (t : ℝ) :
    rearrangement μ (AEMeasFun.mk μ f hf) t =
      μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t := by rfl
theorem rearrangement_rep [Norm A] [MeasurableSpace A] (μ : Measure X) (u : AEMeasFun X A μ)
    (t : ℝ) :
    rearrangement μ u t = μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖u.rep x‖) t := by
  conv_lhs => rw [← u.mk_rep, rearrangement_mk]
theorem antitone_rearrangement [Norm A] [MeasurableSpace A] (μ : Measure X)
    (u : AEMeasFun X A μ) : Antitone (rearrangement μ u) := by
  induction u using AEMeasFun.ind with | h f hf =>
    intro s t hst; simp only [rearrangement_mk]; exact μ.antitone_decreasingRearrangement _ hst
@[fun_prop] theorem measurable_rearrangement [Norm A] [MeasurableSpace A] (μ : Measure X)
    (u : AEMeasFun X A μ) : Measurable (rearrangement μ u) :=
  (antitone_rearrangement μ u).measurable
theorem rearrangement_of_nonpos [Norm A] [MeasurableSpace A] (μ : Measure X)
    (u : AEMeasFun X A μ) {t : ℝ} (ht : t ≤ 0) : rearrangement μ u t = eLpInf μ u := by
  induction u using AEMeasFun.ind with | h f hf =>
    rw [rearrangement_mk, eLpInf_mk, eLpInfFun_def, μ.decreasingRearrangement_of_nonpos _ ht]
theorem rearrangement_of_measure_le [Norm A] [MeasurableSpace A] (μ : Measure X)
    (u : AEMeasFun X A μ) {t : ℝ} (ht : μ univ ≤ ENNReal.ofReal t) :
    rearrangement μ u t = 0 := by
  induction u using AEMeasFun.ind with | h f hf =>
    rw [rearrangement_mk, ← nonpos_iff_eq_zero, μ.decreasingRearrangement_le_iff]
    exact (measure_mono (subset_univ _)).trans ht
theorem tendsto_rearrangement_nhdsGT_zero [Norm A] [MeasurableSpace A] (μ : Measure X)
    (u : AEMeasFun X A μ) : Tendsto (rearrangement μ u) (𝓝[>] 0) (𝓝 (eLpInf μ u)) := by
  induction u using AEMeasFun.ind with | h f hf =>
    have hfun : rearrangement μ (AEMeasFun.mk μ f hf) =
        μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) :=
      funext (rearrangement_mk μ f hf)
    rw [hfun, eLpInf_mk, eLpInfFun_def]; exact μ.tendsto_decreasingRearrangement_nhdsGT_zero _
theorem rearrangement_neg [AddCommGroup A] [Norm A] [MeasurableSpace A] [MeasurableNeg A]
    {K : ℝ} (hA : NormedSpace.IsQuasiNormedGroup A K) (μ : Measure X) (u : AEMeasFun X A μ)
    (t : ℝ) : rearrangement μ (-u) t = rearrangement μ u t := by
  induction u using AEMeasFun.ind with | h f hf =>
    rw [AEMeasFun.mk_neg, rearrangement_mk, rearrangement_mk]; simp [Pi.neg_apply, hA.norm_neg]

end Functionals

section Spaces

/-- Quasi-normed Abelian group `L^0_μ(A)` of measurable `A`-valued functions modulo `μ`-a.e.
equality with finite support measure. -/
@[ext]
structure L0Space (X A : Type*) [MeasurableSpace X] [AddCommGroup A] [MeasurableSpace A]
    (μ : Measure X) where
  /-- Underlying `μ`-a.e. equivalence class. -/
  toAEMeasFun : AEMeasFun X A μ
  /-- Finiteness of `eLpZero μ toAEMeasFun`. -/
  mem : eLpZero μ toAEMeasFun < ∞

namespace L0Space

section Ops

variable {X A : Type*} [MeasurableSpace X] [AddCommGroup A] [MeasurableSpace A] {μ : Measure X}

instance : Zero (L0Space X A μ) := ⟨⟨0, by simp⟩⟩
@[simp] theorem toAEMeasFun_zero : (0 : L0Space X A μ).toAEMeasFun = 0 := by rfl
instance : Norm (L0Space X A μ) := ⟨fun x ↦ (eLpZero μ x.toAEMeasFun).toReal⟩
theorem norm_def (x : L0Space X A μ) : ‖x‖ = (eLpZero μ x.toAEMeasFun).toReal := by rfl
@[simp] theorem ofReal_norm (x : L0Space X A μ) : ENNReal.ofReal ‖x‖ = eLpZero μ x.toAEMeasFun :=
  ENNReal.ofReal_toReal x.mem.ne

/-- Construct an element of `L0Space X A μ` from a measurable map with finite support measure. -/
def ofMeasFun {f : X → A} (hf : Measurable f) (hfin : eLpZeroFun μ f < ∞) : L0Space X A μ :=
  ⟨AEMeasFun.mk μ f hf, by simpa using hfin⟩
@[simp] theorem toAEMeasFun_ofMeasFun {f : X → A} (hf : Measurable f)
    (hfin : eLpZeroFun μ f < ∞) : (ofMeasFun hf hfin).toAEMeasFun = AEMeasFun.mk μ f hf := by rfl
theorem ofReal_norm_ofMeasFun {f : X → A} (hf : Measurable f) (hfin : eLpZeroFun μ f < ∞) :
    ENNReal.ofReal ‖ofMeasFun hf hfin‖ = eLpZeroFun μ f := by
  rw [ofReal_norm, toAEMeasFun_ofMeasFun, eLpZero_mk]

instance [MeasurableAdd₂ A] : Add (L0Space X A μ) :=
  ⟨fun x y ↦ ⟨x.toAEMeasFun + y.toAEMeasFun, (eLpZero_add_le μ _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨x.mem, y.mem⟩)⟩⟩
@[simp] theorem toAEMeasFun_add [MeasurableAdd₂ A] (x y : L0Space X A μ) :
    (x + y).toAEMeasFun = x.toAEMeasFun + y.toAEMeasFun := by rfl
instance [MeasurableNeg A] : Neg (L0Space X A μ) :=
  ⟨fun x ↦ ⟨-x.toAEMeasFun, by simpa using x.mem⟩⟩
@[simp] theorem toAEMeasFun_neg [MeasurableNeg A] (x : L0Space X A μ) :
    (-x).toAEMeasFun = -x.toAEMeasFun := by rfl
instance [MeasurableAdd₂ A] [MeasurableNeg A] : Sub (L0Space X A μ) :=
  ⟨fun x y ↦ ⟨x.toAEMeasFun - y.toAEMeasFun, by
    rw [sub_eq_add_neg]; exact (eLpZero_add_le μ _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨x.mem, by simpa using y.mem⟩)⟩⟩
@[simp] theorem toAEMeasFun_sub [MeasurableAdd₂ A] [MeasurableNeg A] (x y : L0Space X A μ) :
    (x - y).toAEMeasFun = x.toAEMeasFun - y.toAEMeasFun := by rfl

instance [MeasurableAdd₂ A] [MeasurableNeg A] : AddCommGroup (L0Space X A μ) where
  add_assoc _ _ _ := L0Space.ext (add_assoc _ _ _)
  zero_add _ := L0Space.ext (zero_add _)
  add_zero _ := L0Space.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := L0Space.ext (neg_add_cancel _)
  add_comm _ _ := L0Space.ext (add_comm _ _)
  sub_eq_add_neg _ _ := L0Space.ext (sub_eq_add_neg _ _)

end Ops

/-- `L0Space X A μ` is a `1`-quasi-normed Abelian group. -/
theorem isQuasiNormedGroup (X A : Type*) [MeasurableSpace X] [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd₂ A] [MeasurableNeg A] (μ : Measure X) :
    NormedSpace.IsQuasiNormedGroup (L0Space X A μ) 1 := by
  refine ⟨le_rfl, fun _ ↦ ENNReal.toReal_nonneg, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ⟨fun hx ↦ L0Space.ext ?_, by rintro rfl; simp [norm_def]⟩
    have he0 : eLpZero μ x.toAEMeasFun = 0 := by rw [← ofReal_norm, hx, ENNReal.ofReal_zero]
    rw [toAEMeasFun_zero]; exact (eLpZero_eq_zero_iff μ _).mp he0
  · simp [norm_def]
  · simp only [norm_def, one_mul]
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (x + y).mem.ne, ENNReal.ofReal_toReal x.mem.ne,
      ENNReal.ofReal_toReal y.mem.ne, toAEMeasFun_add]
    exact eLpZero_add_le μ x.toAEMeasFun y.toAEMeasFun

/-- Canonical additive embedding `L0Space X A μ →+ AEMeasFun X A μ`. -/
def toAEMeasFunHom (X A : Type*) [MeasurableSpace X] [AddCommGroup A] [MeasurableSpace A]
    [MeasurableAdd₂ A] [MeasurableNeg A] (μ : Measure X) :
    L0Space X A μ →+ AEMeasFun X A μ where
  toFun := L0Space.toAEMeasFun
  map_zero' := toAEMeasFun_zero
  map_add' := toAEMeasFun_add

section HomAPI

variable {X A : Type*} [MeasurableSpace X] [AddCommGroup A] [MeasurableSpace A]
  [MeasurableAdd₂ A] [MeasurableNeg A] {μ : Measure X}

@[simp] theorem toAEMeasFunHom_apply (x : L0Space X A μ) :
    toAEMeasFunHom X A μ x = x.toAEMeasFun := by rfl
@[simp] theorem toAEMeasFun_nsmul (n : ℕ) (x : L0Space X A μ) :
    (n • x).toAEMeasFun = n • x.toAEMeasFun := map_nsmul (toAEMeasFunHom X A μ) n x
@[simp] theorem toAEMeasFun_zsmul (n : ℤ) (x : L0Space X A μ) :
    (n • x).toAEMeasFun = n • x.toAEMeasFun := map_zsmul (toAEMeasFunHom X A μ) n x

end HomAPI

end L0Space

/-- Quasi-normed Abelian group `L^∞_μ(A)` of essentially bounded measurable `A`-valued functions
modulo `μ`-a.e. equality. -/
@[ext]
structure LInfSpace (X A : Type*) [MeasurableSpace X] [AddCommGroup A] [Norm A]
    [MeasurableSpace A] (μ : Measure X) {K : ℝ} (hA : NormedSpace.IsQuasiNormedGroup A K) where
  /-- Underlying `μ`-a.e. equivalence class. -/
  toAEMeasFun : AEMeasFun X A μ
  /-- Finiteness of `eLpInf μ toAEMeasFun`. -/
  mem : eLpInf μ toAEMeasFun < ∞

namespace LInfSpace

section Ops

variable {X A : Type*} [MeasurableSpace X] [AddCommGroup A] [Norm A] [MeasurableSpace A]
  {μ : Measure X} {K : ℝ} {hA : NormedSpace.IsQuasiNormedGroup A K}

instance : Zero (LInfSpace X A μ hA) := ⟨⟨0, by simp [eLpInf_zero hA]⟩⟩
@[simp] theorem toAEMeasFun_zero : (0 : LInfSpace X A μ hA).toAEMeasFun = 0 := by rfl
instance : Norm (LInfSpace X A μ hA) := ⟨fun x ↦ (eLpInf μ x.toAEMeasFun).toReal⟩
theorem norm_def (x : LInfSpace X A μ hA) : ‖x‖ = (eLpInf μ x.toAEMeasFun).toReal := by rfl
@[simp] theorem ofReal_norm (x : LInfSpace X A μ hA) :
    ENNReal.ofReal ‖x‖ = eLpInf μ x.toAEMeasFun := ENNReal.ofReal_toReal x.mem.ne

/-- Construct an element of `LInfSpace X A μ hA` from an essentially bounded measurable map. -/
def ofMeasFun {f : X → A} (hf : Measurable f) (hfin : eLpInfFun μ f < ∞) :
    LInfSpace X A μ hA := ⟨AEMeasFun.mk μ f hf, by simpa using hfin⟩
@[simp] theorem toAEMeasFun_ofMeasFun {f : X → A} (hf : Measurable f)
    (hfin : eLpInfFun μ f < ∞) :
    (ofMeasFun (hA := hA) hf hfin).toAEMeasFun = AEMeasFun.mk μ f hf := by rfl
theorem ofReal_norm_ofMeasFun {f : X → A} (hf : Measurable f) (hfin : eLpInfFun μ f < ∞) :
    ENNReal.ofReal ‖ofMeasFun (hA := hA) hf hfin‖ = eLpInfFun μ f := by
  rw [ofReal_norm, toAEMeasFun_ofMeasFun, eLpInf_mk]

section AEStrongly

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Construct an element of `LInfSpace` from an `AEStronglyMeasurable` `E`-valued map. -/
def ofAEStronglyMeasurable {f : X → E} (hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f ∞ μ < ∞) :
    LInfSpace X E μ (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E) :=
  ofMeasFun hf.stronglyMeasurable_mk.measurable (by
    rw [eLpInfFun_congr_ae hf.ae_eq_mk.symm, eLpInfFun_normed_eq_eLpNormEssSup,
      ← eLpNorm_exponent_top hf]; exact hfin)

theorem toAEMeasFun_ofAEStronglyMeasurable_rep {f : X → E} (hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f ∞ μ < ∞) : (ofAEStronglyMeasurable hf hfin).toAEMeasFun.rep =ᵐ[μ] f := by
  have hmk : AEMeasFun.mk μ (ofAEStronglyMeasurable hf hfin).toAEMeasFun.rep
      (ofAEStronglyMeasurable hf hfin).toAEMeasFun.measurable_rep =
      AEMeasFun.mk μ (hf.mk f) hf.stronglyMeasurable_mk.measurable := by
    rw [AEMeasFun.mk_rep, ofAEStronglyMeasurable, toAEMeasFun_ofMeasFun]
  exact (AEMeasFun.mk_eq_mk_iff.mp hmk).trans hf.ae_eq_mk.symm

theorem ofReal_norm_ofAEStronglyMeasurable {f : X → E} (hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f ∞ μ < ∞) :
    ENNReal.ofReal ‖ofAEStronglyMeasurable hf hfin‖ = eLpNorm f ∞ μ := by
  rw [ofAEStronglyMeasurable, ofReal_norm_ofMeasFun, eLpInfFun_congr_ae hf.ae_eq_mk.symm,
    eLpInfFun_normed_eq_eLpNormEssSup, eLpNorm_exponent_top hf]

theorem rearrangement_ofAEStronglyMeasurable {f : X → E} (hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f ∞ μ < ∞) (t : ℝ) :
    rearrangement μ (ofAEStronglyMeasurable hf hfin).toAEMeasFun t =
      μ.decreasingRearrangement (‖f ·‖ₑ) t := by
  rw [rearrangement_rep]; refine congrFun (μ.decreasingRearrangement_congr_ae ?_) t
  filter_upwards [toAEMeasFun_ofAEStronglyMeasurable_rep hf hfin] with x hx
  rw [hx]; exact _root_.ofReal_norm (f x)

end AEStrongly

instance [MeasurableAdd₂ A] : Add (LInfSpace X A μ hA) :=
  ⟨fun x y ↦ ⟨x.toAEMeasFun + y.toAEMeasFun, (eLpInf_add_le hA μ _ _).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨x.mem, y.mem⟩))⟩⟩
@[simp] theorem toAEMeasFun_add [MeasurableAdd₂ A] (x y : LInfSpace X A μ hA) :
    (x + y).toAEMeasFun = x.toAEMeasFun + y.toAEMeasFun := by rfl
instance [MeasurableNeg A] : Neg (LInfSpace X A μ hA) :=
  ⟨fun x ↦ ⟨-x.toAEMeasFun, by simpa [eLpInf_neg hA] using x.mem⟩⟩
@[simp] theorem toAEMeasFun_neg [MeasurableNeg A] (x : LInfSpace X A μ hA) :
    (-x).toAEMeasFun = -x.toAEMeasFun := by rfl
instance [MeasurableAdd₂ A] [MeasurableNeg A] : Sub (LInfSpace X A μ hA) :=
  ⟨fun x y ↦ ⟨x.toAEMeasFun - y.toAEMeasFun, by
    rw [sub_eq_add_neg]; exact (eLpInf_add_le hA μ _ _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨x.mem, by simpa [eLpInf_neg hA] using y.mem⟩))⟩⟩
@[simp] theorem toAEMeasFun_sub [MeasurableAdd₂ A] [MeasurableNeg A] (x y : LInfSpace X A μ hA) :
    (x - y).toAEMeasFun = x.toAEMeasFun - y.toAEMeasFun := by rfl

instance [MeasurableAdd₂ A] [MeasurableNeg A] : AddCommGroup (LInfSpace X A μ hA) where
  add_assoc _ _ _ := LInfSpace.ext (add_assoc _ _ _)
  zero_add _ := LInfSpace.ext (zero_add _)
  add_zero _ := LInfSpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := LInfSpace.ext (neg_add_cancel _)
  add_comm _ _ := LInfSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := LInfSpace.ext (sub_eq_add_neg _ _)

end Ops

/-- `LInfSpace X A μ hA` is a `K`-quasi-normed Abelian group. -/
theorem isQuasiNormedGroup (X A : Type*) [MeasurableSpace X] [AddCommGroup A] [Norm A]
    [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableNeg A] (μ : Measure X) {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) :
    NormedSpace.IsQuasiNormedGroup (LInfSpace X A μ hA) K := by
  refine ⟨hA.one_le, fun _ ↦ ENNReal.toReal_nonneg, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine ⟨fun hx ↦ LInfSpace.ext ?_, by rintro rfl; simp [norm_def, eLpInf_zero hA]⟩
    have he0 : eLpInf μ x.toAEMeasFun = 0 := by rw [← ofReal_norm, hx, ENNReal.ofReal_zero]
    rw [toAEMeasFun_zero]; exact (eLpInf_eq_zero_iff hA μ _).mp he0
  · simp [norm_def, eLpInf_neg hA]
  · simp only [norm_def]
    rw [← ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hA.pos.le (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)),
      ENNReal.ofReal_mul hA.pos.le,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (x + y).mem.ne, ENNReal.ofReal_toReal x.mem.ne,
      ENNReal.ofReal_toReal y.mem.ne, toAEMeasFun_add]
    exact eLpInf_add_le hA μ x.toAEMeasFun y.toAEMeasFun

/-- Canonical additive embedding `LInfSpace X A μ hA →+ AEMeasFun X A μ`. -/
def toAEMeasFunHom (X A : Type*) [MeasurableSpace X] [AddCommGroup A] [Norm A]
    [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableNeg A] (μ : Measure X) {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) :
    LInfSpace X A μ hA →+ AEMeasFun X A μ where
  toFun := LInfSpace.toAEMeasFun
  map_zero' := toAEMeasFun_zero
  map_add' := toAEMeasFun_add

section HomAPI

variable {X A : Type*} [MeasurableSpace X] [AddCommGroup A] [Norm A] [MeasurableSpace A]
  [MeasurableAdd₂ A] [MeasurableNeg A] {μ : Measure X} {K : ℝ}
  {hA : NormedSpace.IsQuasiNormedGroup A K}

@[simp] theorem toAEMeasFunHom_apply (x : LInfSpace X A μ hA) :
    toAEMeasFunHom X A μ hA x = x.toAEMeasFun := by rfl
@[simp] theorem toAEMeasFun_nsmul (n : ℕ) (x : LInfSpace X A μ hA) :
    (n • x).toAEMeasFun = n • x.toAEMeasFun := map_nsmul (toAEMeasFunHom X A μ hA) n x
@[simp] theorem toAEMeasFun_zsmul (n : ℤ) (x : LInfSpace X A μ hA) :
    (n • x).toAEMeasFun = n • x.toAEMeasFun := map_zsmul (toAEMeasFunHom X A μ hA) n x

end HomAPI

end LInfSpace

end Spaces

section Couple

/-- The compatible couple `(L^0_μ(A), L^∞_μ(A))` of measurable `A`-valued functions inside
`AEMeasFun X A μ`, with quasi-triangle moduli `K₀ = 1` and `K₁ = K`. -/
def lebesgueZeroInfCouple (X A : Type*) [MeasurableSpace X] [AddCommGroup A] [Norm A]
    [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableNeg A] (μ : Measure X) {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) :
    Interpolation.GroupCouple (L0Space X A μ) (LInfSpace X A μ hA) (AEMeasFun X A μ) where
  embed₀ := L0Space.toAEMeasFunHom X A μ
  embed₁ := LInfSpace.toAEMeasFunHom X A μ hA
  embed₀_injective _ _ h := L0Space.ext h
  embed₁_injective _ _ h := LInfSpace.ext h
  K₀ := 1
  K₁ := K
  quasi₀ := L0Space.isQuasiNormedGroup X A μ
  quasi₁ := LInfSpace.isQuasiNormedGroup X A μ hA

section CoupleAPI

variable {X A : Type*} [MeasurableSpace X] [AddCommGroup A] [Norm A] [MeasurableSpace A]
  [MeasurableAdd₂ A] [MeasurableNeg A] (μ : Measure X) {K : ℝ}
  (hA : NormedSpace.IsQuasiNormedGroup A K)

@[simp] theorem lebesgueZeroInfCouple_K₀ : (lebesgueZeroInfCouple X A μ hA).K₀ = 1 := by rfl
@[simp] theorem lebesgueZeroInfCouple_K₁ : (lebesgueZeroInfCouple X A μ hA).K₁ = K := by rfl
@[simp] theorem lebesgueZeroInfCouple_embed₀_apply (x : L0Space X A μ) :
    (lebesgueZeroInfCouple X A μ hA).embed₀ x = x.toAEMeasFun := by rfl
@[simp] theorem lebesgueZeroInfCouple_embed₁_apply (x : LInfSpace X A μ hA) :
    (lebesgueZeroInfCouple X A μ hA).embed₁ x = x.toAEMeasFun := by rfl

/-- Construct an element of `(lebesgueZeroInfCouple X A μ hA).InterType` from a measurable
function lying in both `L^0_μ(A)` and `L^∞_μ(A)`. -/
def lebesgueZeroInfInter {f : X → A} (hf : Measurable f)
    (hf0 : eLpZeroFun μ f < ∞) (hfInf : eLpInfFun μ f < ∞) :
    (lebesgueZeroInfCouple X A μ hA).InterType :=
  ⟨(L0Space.ofMeasFun hf hf0, LInfSpace.ofMeasFun hf hfInf),
    (lebesgueZeroInfCouple X A μ hA).mem_interSubgroup_iff.mpr rfl⟩
@[simp] theorem coe_lebesgueZeroInfInter {f : X → A} (hf : Measurable f)
    (hf0 : eLpZeroFun μ f < ∞) (hfInf : eLpInfFun μ f < ∞) :
    ((lebesgueZeroInfInter μ hA hf hf0 hfInf :
        (lebesgueZeroInfCouple X A μ hA).InterType) : L0Space X A μ × LInfSpace X A μ hA) =
      (L0Space.ofMeasFun hf hf0, LInfSpace.ofMeasFun hf hfInf) := by rfl
theorem lebesgueZeroInfInter_fst {f : X → A} (hf : Measurable f)
    (hf0 : eLpZeroFun μ f < ∞) (hfInf : eLpInfFun μ f < ∞) :
    (lebesgueZeroInfCouple X A μ hA).interFst (lebesgueZeroInfInter μ hA hf hf0 hfInf) =
      L0Space.ofMeasFun hf hf0 := by rw [Interpolation.GroupCouple.interFst_apply]; rfl
theorem lebesgueZeroInfInter_snd {f : X → A} (hf : Measurable f)
    (hf0 : eLpZeroFun μ f < ∞) (hfInf : eLpInfFun μ f < ∞) :
    (lebesgueZeroInfCouple X A μ hA).interSnd (lebesgueZeroInfInter μ hA hf hf0 hfInf) =
      LInfSpace.ofMeasFun hf hfInf := by rw [Interpolation.GroupCouple.interSnd_apply]; rfl

end CoupleAPI

section LpInfBridge

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableAdd₂ E]

/-- Canonical isometric additive embedding of `MeasureTheory.Lp E ∞ μ` into `LInfSpace X E μ`. -/
def lpInfToLInfSpace (μ : Measure X) :
    MeasureTheory.Lp E ∞ μ →+
      LInfSpace X E μ (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E) where
  toFun f :=
    ⟨AEMeasFun.ofAEEqFun μ (f : X →ₘ[μ] E), by
      rw [AEMeasFun.ofAEEqFun_apply, eLpInf_mk, eLpInfFun_normed_eq_eLpNormEssSup,
        ← eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable f)]
      exact MeasureTheory.Lp.eLpNorm_lt_top f⟩
  map_zero' := LInfSpace.ext (by
    rw [LInfSpace.toAEMeasFun_zero]; exact map_zero (AEMeasFun.ofAEEqFun μ))
  map_add' f g := LInfSpace.ext (by
    rw [LInfSpace.toAEMeasFun_add]; exact map_add (AEMeasFun.ofAEEqFun μ) (f : X →ₘ[μ] E) g)

@[simp] theorem toAEMeasFun_lpInfToLInfSpace {μ : Measure X} (f : MeasureTheory.Lp E ∞ μ) :
    (lpInfToLInfSpace μ f).toAEMeasFun = AEMeasFun.mk μ f (f : X →ₘ[μ] E).measurable := by rfl
theorem lpInfToLInfSpace_injective (μ : Measure X) :
    Function.Injective (lpInfToLInfSpace (X := X) (E := E) μ) := fun _ _ h ↦
  Subtype.ext (AEMeasFun.ofAEEqFun_injective μ (congrArg LInfSpace.toAEMeasFun h))
theorem norm_lpInfToLInfSpace {μ : Measure X} (f : MeasureTheory.Lp E ∞ μ) :
    ‖lpInfToLInfSpace μ f‖ = ‖f‖ := by
  rw [LInfSpace.norm_def, toAEMeasFun_lpInfToLInfSpace, eLpInf_mk,
    eLpInfFun_normed_eq_eLpNormEssSup,
    ← eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable f), MeasureTheory.Lp.norm_def]
theorem rearrangement_lpInfToLInfSpace {μ : Measure X} (f : MeasureTheory.Lp E ∞ μ) (t : ℝ) :
    rearrangement μ (lpInfToLInfSpace μ f).toAEMeasFun t =
      μ.decreasingRearrangement (‖f ·‖ₑ) t := by
  rw [toAEMeasFun_lpInfToLInfSpace, rearrangement_mk]
  congr 1; ext x; exact _root_.ofReal_norm ((f : X → E) x)

end LpInfBridge

/-- Core tail-measure bound for any decomposition `g₀ + g₁ = f` in `L^0_μ + L^∞_μ`. -/
private lemma measure_setOf_norm_gt_le_of_decomp {X A : Type*} [MeasurableSpace X]
    [AddCommGroup A] [Norm A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {μ : Measure X} {K : ℝ} {hA : NormedSpace.IsQuasiNormedGroup A K}
    (g₀ : L0Space X A μ) (g₁ : LInfSpace X A μ hA) {f : X → A} (hf : Measurable f)
    (hsum : g₀.toAEMeasFun + g₁.toAEMeasFun = AEMeasFun.mk μ f hf) :
    μ {x : X | ENNReal.ofReal ‖g₁‖ < ENNReal.ofReal ‖f x‖} ≤ ENNReal.ofReal ‖g₀‖ := by
  set φ₀ := g₀.toAEMeasFun.rep; set φ₁ := g₁.toAEMeasFun.rep
  have hsum_ae : φ₀ + φ₁ =ᵐ[μ] f := by
    have hmk : AEMeasFun.mk μ φ₀ g₀.toAEMeasFun.measurable_rep +
        AEMeasFun.mk μ φ₁ g₁.toAEMeasFun.measurable_rep = AEMeasFun.mk μ f hf := by
      rw [AEMeasFun.mk_rep, AEMeasFun.mk_rep, hsum]
    rwa [AEMeasFun.mk_add, AEMeasFun.mk_eq_mk_iff] at hmk
  have hbd₁ : ∀ᵐ x ∂μ, ENNReal.ofReal ‖φ₁ x‖ ≤ ENNReal.ofReal ‖g₁‖ := by
    rw [LInfSpace.ofReal_norm, eLpInf_rep, eLpInfFun_def]
    exact ENNReal.ae_le_essSup (fun x ↦ ENNReal.ofReal ‖φ₁ x‖)
  let N : Set X :=
    {x : X | ¬ (φ₀ x + φ₁ x = f x ∧ ENNReal.ofReal ‖φ₁ x‖ ≤ ENNReal.ofReal ‖g₁‖)}
  have hN : μ N = 0 := by
    rw [← ae_iff]; filter_upwards [hsum_ae, hbd₁] with x h1 h2; exact ⟨h1, h2⟩
  have hsub : {x : X | ENNReal.ofReal ‖g₁‖ < ENNReal.ofReal ‖f x‖} ⊆ {x : X | φ₀ x ≠ 0} ∪ N := by
    intro x hx; by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · left; intro hφ0; simp only [N, Set.mem_ofPred_eq, not_not] at hxN
      exact not_le_of_gt hx ((by rw [← hxN.1, hφ0, zero_add] : f x = φ₁ x) ▸ hxN.2)
  have hmeas₀ : μ {x : X | φ₀ x ≠ 0} = ENNReal.ofReal ‖g₀‖ := by
    rw [L0Space.ofReal_norm, eLpZero_rep, eLpZeroFun_def]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hN, add_zero, hmeas₀]))

/-- The Lebesgue–Lorentz couple `(L^0_μ(A), L^∞_μ(A))` is sequentially separated. -/
theorem isSeparated_lebesgueZeroInfCouple (X A : Type*) [MeasurableSpace X] [AddCommGroup A]
    [Norm A] [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableNeg A] (μ : Measure X) {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) :
    (lebesgueZeroInfCouple X A μ hA).IsSeparated := by
  rw [Interpolation.GroupCouple.isSeparated_iff]; intro a₀ a₁ v hv ht₀ ht₁; set g : X → A := v.rep
  have hg_zero : ∀ r : ℝ, 0 < r → μ {x : X | r < ‖g x‖} = 0 := fun r hr ↦ by
    have hle : ∀ n : ℕ, ‖a₁ n‖ < r → μ {x : X | r < ‖g x‖} ≤ ENNReal.ofReal ‖a₀ n‖ :=
      fun n hn ↦ by
        have hsub : {x : X | r < ‖g x‖} ⊆
            {x : X | ENNReal.ofReal ‖a₁ n‖ < ENNReal.ofReal ‖g x‖} := fun x hx ↦
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
            ((LInfSpace.isQuasiNormedGroup X A μ hA).norm_nonneg (a₁ n)) (hn.trans hx))).mpr
              (hn.trans hx)
        refine (measure_mono hsub).trans
          (measure_setOf_norm_gt_le_of_decomp (a₀ n) (a₁ n) v.measurable_rep ?_)
        rw [v.mk_rep]; exact hv n
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ‖a₀ n‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto).comp ht₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht₁ (Iio_mem_nhds hr))
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend
      (eventually_atTop.mpr ⟨N, fun n hn ↦ hle n (hN n hn)⟩))
  have hg_supp : μ {x : X | g x ≠ 0} = 0 := by
    have hunion : {x : X | g x ≠ 0} = ⋃ n : ℕ, {x : X | (1 / (n + 1 : ℝ)) < ‖g x‖} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iUnion]; constructor
      · intro hx; exact exists_nat_one_div_lt (lt_of_le_of_ne (hA.norm_nonneg _)
          (Ne.symm (mt (hA.norm_eq_zero (g x)).mp hx)))
      · rintro ⟨n, hn⟩ hg0; rw [hg0, hA.norm_zero] at hn
        linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    rw [hunion]; exact measure_iUnion_null fun n ↦ hg_zero (1 / (n + 1 : ℝ)) (by positivity)
  rw [← v.mk_rep, ← AEMeasFun.mk_zero, AEMeasFun.mk_eq_mk_iff]
  exact ae_iff.mpr (by simpa using hg_supp)

end Couple

/-! ### 3. Exact `E`-functional identity `f*(t) = E(t, f; L^0_μ, L^∞_μ)` -/

section EFunctionalIdentity

variable {X A : Type*} [MeasurableSpace X] [AddCommGroup A] [Norm A] [MeasurableSpace A]
  [MeasurableAdd₂ A] [MeasurableNeg A] {μ : Measure X} {K : ℝ}
  (hA : NormedSpace.IsQuasiNormedGroup A K) (hnorm : Measurable (norm : A → ℝ))

include hnorm in
/-- **Exact pointwise identity** `E(t, f; L^0_μ, L^∞_μ) = f*(t)` for all `t ≥ 0` and all
`f ∈ L^∞_μ(A)`. -/
theorem eFunctional_sndToSum_eq_rearrangement (fInf : LInfSpace X A μ hA) {t : ℝ} (ht : 0 ≤ t) :
    (lebesgueZeroInfCouple X A μ hA).eFunctional t
        ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf) =
      rearrangement μ fInf.toAEMeasFun t := by
  set C := lebesgueZeroInfCouple X A μ hA; set f := fInf.toAEMeasFun.rep
  have hf_meas : Measurable f := fInf.toAEMeasFun.measurable_rep
  have hf_eq : fInf.toAEMeasFun = AEMeasFun.mk μ f hf_meas := fInf.toAEMeasFun.mk_rep.symm
  rw [rearrangement_rep]
  set r : ℝ≥0∞ := μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t
  have hr_lt_top : r < ∞ := (μ.decreasingRearrangement_le_essSup _ t).trans_lt (by
    rw [← eLpInfFun_def, ← eLpInf_mk (μ := μ) f hf_meas, ← hf_eq]; exact fInf.mem)
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε _ _ ↦ ?_
    set c : ℝ≥0∞ := r + ε; set S : Set X := {x : X | c < ENNReal.ofReal ‖f x‖}
    have hS_le : μ S ≤ ENNReal.ofReal t := μ.decreasingRearrangement_le_iff.mp le_self_add
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const (ENNReal.measurable_ofReal.comp (hnorm.comp hf_meas))
    set f₀ : X → A := S.indicator f; have hf₀_meas : Measurable f₀ := hf_meas.indicator hS_meas
    have hsub : {x : X | f₀ x ≠ 0} ⊆ S := fun x hx ↦
      by_contra fun hxS ↦ hx (indicator_of_notMem hxS f)
    have hf₀_zero : eLpZeroFun μ f₀ ≤ ENNReal.ofReal t := (measure_mono hsub).trans hS_le
    set g₀ := L0Space.ofMeasFun hf₀_meas (hf₀_zero.trans_lt ENNReal.ofReal_lt_top)
    have hg₀_norm : ‖g₀‖ ≤ t := by
      rw [← ENNReal.ofReal_le_ofReal_iff ht, L0Space.ofReal_norm_ofMeasFun]; exact hf₀_zero
    set f₁ : X → A := f - f₀
    have hf₁_inf : eLpInfFun μ f₁ ≤ c := essSup_le_of_ae_le c (ae_of_all μ fun x ↦ by
      dsimp only; by_cases hxS : x ∈ S
      · have hfx : f₁ x = 0 := by simp [f₁, f₀, indicator_of_mem hxS]
        rw [hfx, hA.norm_zero, ENNReal.ofReal_zero]; exact zero_le
      · have hfx : f₁ x = f x := by simp [f₁, f₀, indicator_of_notMem hxS]
        rw [hfx]; exact not_lt.mp hxS)
    set g₁ : LInfSpace X A μ hA := LInfSpace.ofMeasFun (hf_meas.sub hf₀_meas)
      (hf₁_inf.trans_lt (ENNReal.add_lt_top.mpr ⟨hr_lt_top, ENNReal.coe_lt_top⟩))
    have hdecomp : C.fstToSum g₀ + C.sndToSum g₁ = C.sndToSum fInf := by
      refine Subtype.ext ?_
      rw [AddSubgroup.coe_add, Interpolation.GroupCouple.coe_fstToSum,
        Interpolation.GroupCouple.coe_sndToSum, Interpolation.GroupCouple.coe_sndToSum,
        lebesgueZeroInfCouple_embed₀_apply, lebesgueZeroInfCouple_embed₁_apply,
        lebesgueZeroInfCouple_embed₁_apply, L0Space.toAEMeasFun_ofMeasFun,
        LInfSpace.toAEMeasFun_ofMeasFun, AEMeasFun.mk_add, hf_eq, AEMeasFun.mk_eq_mk_iff]
      exact ae_of_all μ fun x ↦ add_sub_cancel (f₀ x) (f x)
    exact (C.eFunctional_le_of_decomp hdecomp hg₀_norm).trans
      ((LInfSpace.ofReal_norm_ofMeasFun _ _).trans_le hf₁_inf)
  · rw [C.eFunctional_def]
    refine le_iInf fun g₀ ↦ le_iInf fun g₁ ↦ le_iInf fun hdecomp ↦ le_iInf fun hg₀ ↦
      μ.decreasingRearrangement_le_iff.mpr ?_
    have hsum : g₀.toAEMeasFun + g₁.toAEMeasFun = AEMeasFun.mk μ f hf_meas := by
      simpa only [C, AddSubgroup.coe_add, Interpolation.GroupCouple.coe_fstToSum,
        Interpolation.GroupCouple.coe_sndToSum, lebesgueZeroInfCouple_embed₀_apply,
        lebesgueZeroInfCouple_embed₁_apply, hf_eq] using congrArg Subtype.val hdecomp
    exact (measure_setOf_norm_gt_le_of_decomp g₀ g₁ hf_meas hsum).trans
      (ENNReal.ofReal_le_ofReal hg₀)

include hnorm in
/-- Function-level specialization of `eFunctional_sndToSum_eq_rearrangement` for `f : X → A`. -/
theorem eFunctional_ofMeasFun_eq_decreasingRearrangement {f : X → A} (hf : Measurable f)
    (hfin : eLpInfFun μ f < ∞) {t : ℝ} (ht : 0 ≤ t) :
    (lebesgueZeroInfCouple X A μ hA).eFunctional t
        ((lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin)) =
      μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t := by
  rw [eFunctional_sndToSum_eq_rearrangement hA hnorm _ ht, LInfSpace.toAEMeasFun_ofMeasFun,
    rearrangement_mk]

include hnorm in
/-- `TauCeti.multHaar`-almost-everywhere coincidence of `eFunctionalStrict` on `(L^0_μ, L^∞_μ)`
with the decreasing rearrangement `f*`. -/
theorem eFunctionalStrict_sndToSum_ae_eq_rearrangement (fInf : LInfSpace X A μ hA) :
    (fun t : ℝ ↦ (lebesgueZeroInfCouple X A μ hA).eFunctionalStrict t
        ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf)) =ᵐ[TauCeti.multHaar]
      rearrangement μ fInf.toAEMeasFun := by
  filter_upwards [(lebesgueZeroInfCouple X A μ hA).eFunctional_eq_eFunctionalStrict_ae_multHaar
      ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf),
    TauCeti.ae_pos_multHaar] with t hEq ht
  rw [← hEq, eFunctional_sndToSum_eq_rearrangement hA hnorm fInf ht.le]

include hnorm in
/-- `TauCeti.multHaar`-almost-everywhere coincidence of `eFunctionalStrict` with
`μ.decreasingRearrangement` for a measurable function `f : X → A`. -/
theorem eFunctionalStrict_ofMeasFun_ae_eq_decreasingRearrangement {f : X → A} (hf : Measurable f)
    (hfin : eLpInfFun μ f < ∞) :
    (fun t : ℝ ↦ (lebesgueZeroInfCouple X A μ hA).eFunctionalStrict t
        ((lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin))) =ᵐ[
          TauCeti.multHaar] μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) := by
  filter_upwards [eFunctionalStrict_sndToSum_ae_eq_rearrangement hA hnorm
    (LInfSpace.ofMeasFun hf hfin)] with t ht; simpa using ht

/-- Pointwise identity `E(t, f; L^0_μ, L^∞_μ) = ‖f‖*(t)` for `f : MeasureTheory.Lp E ∞ μ`. -/
theorem eFunctional_lpInf_eq_decreasingRearrangement {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (f : MeasureTheory.Lp E ∞ μ) {t : ℝ} (ht : 0 ≤ t) :
    (lebesgueZeroInfCouple X E μ
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E)).eFunctional t
        ((lebesgueZeroInfCouple X E μ
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E)).sndToSum
            (lpInfToLInfSpace μ f)) =
      μ.decreasingRearrangement (‖f ·‖ₑ) t := by
  rw [eFunctional_sndToSum_eq_rearrangement _ continuous_norm.measurable _ ht,
    rearrangement_lpInfToLInfSpace]

end EFunctionalIdentity

/-! ### 4. Lorentz-space isometry & Lebesgue diagonal specialization -/

section LorentzIsometry

variable {X A : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma eLorentzNorm_enorm_ofReal_eq [Norm A] (f : X → A) {s : ℝ} (hs : 0 < s)
    (τ : ℝ≥0∞) :
    eLorentzNorm (fun x ↦ ENNReal.ofReal ‖f x‖) (ENNReal.ofReal s⁻¹) τ μ =
      if τ = 0 then 0
      else if τ = ∞ then
        ⨆ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ s) * μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t
      else
        (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal (t ^ s) *
            μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t) ^ τ.toReal *
            (ENNReal.ofReal t)⁻¹) ^ (1 / τ.toReal) := by
  have hp0 : ENNReal.ofReal s⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne'
  have hpinv : ((ENNReal.ofReal s⁻¹)⁻¹).toReal = s := by
    rw [ENNReal.ofReal_inv_of_pos hs, inv_inv, ENNReal.toReal_ofReal hs.le]
  have hfn : (‖(fun x ↦ ENNReal.ofReal ‖f x‖) ·‖ₑ) = fun x ↦ ENNReal.ofReal ‖f x‖ := by
    ext x; exact eNorm_eq_self _
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [hτ0, ↓reduceIte, eLorentzNorm_top_right _ hp0, hpinv, hfn]
    exact iSup_congr fun t ↦ iSup_congr fun (ht : 0 < t) ↦ by rw [ENNReal.ofReal_rpow_of_pos ht]
  · simp only [hτ0, hτtop, ↓reduceIte, eLorentzNorm_eq_lintegral_rpow _ hp0 hτ0 hτtop,
      hpinv, hfn, ENNReal.toReal_inv, one_div]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [ENNReal.ofReal_rpow_of_pos ht]

section GroupLorentz

variable [AddCommGroup A] [Norm A] [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableNeg A]
  {K : ℝ} (hA : NormedSpace.IsQuasiNormedGroup A K) (hnorm : Measurable (norm : A → ℝ))

include hnorm in
/-- **Lorentz-space isometry on `(L^0_μ, L^∞_μ)`**: for all `0 < s`, `0 ≤ τ ≤ ∞`, and
`f ∈ L^∞_μ(A)`, `approxScaleENorm s τ` coincides identically with `eLorentzNorm` at `(s⁻¹, τ)`. -/
theorem approxScaleENorm_sndToSum_eq_eLorentzNorm {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞)
    (fInf : LInfSpace X A μ hA) :
    (lebesgueZeroInfCouple X A μ hA).approxScaleENorm s τ
        ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf) =
      eLorentzNorm (fun x ↦ ENNReal.ofReal ‖fInf.toAEMeasFun.rep x‖)
        (ENNReal.ofReal s⁻¹) τ μ := by
  set C := lebesgueZeroInfCouple X A μ hA; set u := C.sndToSum fInf
  rw [eLorentzNorm_enorm_ofReal_eq _ hs τ]
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [hτ0, ↓reduceIte, C.approxScaleENorm_top]
    exact iSup_congr fun t ↦ iSup_congr fun (ht : 0 < t) ↦ by
      rw [eFunctional_sndToSum_eq_rearrangement hA hnorm fInf ht.le, rearrangement_rep]
  · simp only [hτ0, hτtop, ↓reduceIte, C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop]
    have hmeasH : Measurable (fun t : ℝ ↦
        (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ τ.toReal) :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
        (C.measurable_eFunctional u)).pow_const τ.toReal
    rw [MeasureTheory.lintegral_multHaar_eq _ hmeasH]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [eFunctional_sndToSum_eq_rearrangement hA hnorm fInf ht.le, rearrangement_rep]

include hnorm in
/-- Function-level Lorentz-space isometry for `f : X → A` with `Measurable f` and
`eLpInfFun μ f < ∞`. -/
theorem approxScaleENorm_ofMeasFun_eq_eLorentzNorm {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞)
    {f : X → A} (hf : Measurable f) (hfin : eLpInfFun μ f < ∞) :
    (lebesgueZeroInfCouple X A μ hA).approxScaleENorm s τ
        ((lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin)) =
      eLorentzNorm (fun x ↦ ENNReal.ofReal ‖f x‖) (ENNReal.ofReal s⁻¹) τ μ := by
  rw [approxScaleENorm_sndToSum_eq_eLorentzNorm hA hnorm hs τ (LInfSpace.ofMeasFun hf hfin)]
  refine eLorentzNorm_congr_ae ?_ _ _
  have hmk : AEMeasFun.mk μ (LInfSpace.ofMeasFun (hA := hA) hf hfin).toAEMeasFun.rep
      (LInfSpace.ofMeasFun (hA := hA) hf hfin).toAEMeasFun.measurable_rep =
      AEMeasFun.mk μ f hf := by
    rw [AEMeasFun.mk_rep, LInfSpace.toAEMeasFun_ofMeasFun]
  exact (AEMeasFun.mk_eq_mk_iff.mp hmk).mono fun _ hx ↦ by dsimp only; rw [hx]

include hnorm in
/-- Explicit integral/supremum representation of `approxScaleENorm` on `(L^0_μ, L^∞_μ)` in
`(θ, q)` parameters (`s = (1 - θ) / θ`, `τ = θ q`). -/
theorem approxScaleENorm_sndToSum_theta_q {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (q : ℝ≥0∞)
    (fInf : LInfSpace X A μ hA) :
    (lebesgueZeroInfCouple X A μ hA).approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q)
        ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf) =
      if q = 0 then 0
      else if q = ∞ then
        ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ sOfTheta θ) * rearrangement μ fInf.toAEMeasFun t
      else
        (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal (t ^ sOfTheta θ) * rearrangement μ fInf.toAEMeasFun t) ^
            (θ * q.toReal) * (ENNReal.ofReal t)⁻¹) ^ (1 / (θ * q.toReal)) := by
  have hs := sOfTheta_pos hθ0 hθ1
  rw [approxScaleENorm_sndToSum_eq_eLorentzNorm hA hnorm hs (tauOfThetaQ θ q) fInf,
    eLorentzNorm_enorm_ofReal_eq _ hs (tauOfThetaQ θ q)]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [tauOfThetaQ_apply]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp [tauOfThetaQ_apply, rearrangement_rep]
  · simp only [hq0, hqtop, tauOfThetaQ_ne_zero hθ0 hq0, tauOfThetaQ_ne_top hqtop, ↓reduceIte,
      tauOfThetaQ_toReal hθ0.le hqtop, rearrangement_rep]

include hnorm in
/-- **Lebesgue diagonal specialization** (`τ = s⁻¹`): for measurable `f ∈ L^∞_μ(A)` and `0 < s`,
`approxScaleENorm s (ENNReal.ofReal s⁻¹)` equals `eLpNorm (x ↦ ENNReal.ofReal ‖f x‖) _ μ`. -/
theorem approxScaleENorm_ofMeasFun_diag_eq_eLpNorm {s : ℝ} (hs : 0 < s)
    {f : X → A} (hf : Measurable f) (hfin : eLpInfFun μ f < ∞) :
    (lebesgueZeroInfCouple X A μ hA).approxScaleENorm s (ENNReal.ofReal s⁻¹)
        ((lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin)) =
      eLpNorm (fun x ↦ ENNReal.ofReal ‖f x‖) (ENNReal.ofReal s⁻¹) μ := by
  rw [approxScaleENorm_ofMeasFun_eq_eLorentzNorm hA hnorm hs (ENNReal.ofReal s⁻¹) hf hfin]
  exact eLorentzNorm_same_eq_eLpNorm
    (ENNReal.measurable_ofReal.comp (hnorm.comp hf)).aestronglyMeasurable _

include hnorm in
/-- Lebesgue diagonal specialization in `(θ, q)` parameters (`q = (1 - θ)⁻¹`, `0 < θ < 1`). -/
theorem approxScaleENorm_ofMeasFun_theta_diag_eq_eLpNorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : X → A} (hf : Measurable f) (hfin : eLpInfFun μ f < ∞) :
    (lebesgueZeroInfCouple X A μ hA).approxScaleENorm (sOfTheta θ)
        (tauOfThetaQ θ (ENNReal.ofReal (1 - θ)⁻¹))
        ((lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin)) =
      eLpNorm (fun x ↦ ENNReal.ofReal ‖f x‖) (ENNReal.ofReal (sOfTheta θ)⁻¹) μ := by
  have htau : tauOfThetaQ θ (ENNReal.ofReal (1 - θ)⁻¹) = ENNReal.ofReal (sOfTheta θ)⁻¹ := by
    rw [tauOfThetaQ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (inv_pos.mpr (sub_pos.mpr hθ1)).le,
      sOfTheta_apply, inv_div, div_eq_mul_inv]
  rw [htau]
  exact approxScaleENorm_ofMeasFun_diag_eq_eLpNorm hA hnorm (sOfTheta_pos hθ0 hθ1) hf hfin

include hnorm in
/-- Specialization at `s = 1, τ = 1` (`θ = 1/2, q = 2`): exact `L¹_μ` integral. -/
theorem approxScaleENorm_ofMeasFun_one_one_eq_lintegral {f : X → A} (hf : Measurable f)
    (hfin : eLpInfFun μ f < ∞) :
    (lebesgueZeroInfCouple X A μ hA).approxScaleENorm 1 1
        ((lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin)) =
      ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ := by
  have hdiag := approxScaleENorm_ofMeasFun_diag_eq_eLpNorm hA hnorm one_pos hf hfin
  rw [inv_one, ENNReal.ofReal_one] at hdiag
  have haes : AEStronglyMeasurable (fun x ↦ ENNReal.ofReal ‖f x‖) μ :=
    (ENNReal.measurable_ofReal.comp (hnorm.comp hf)).aestronglyMeasurable
  rw [hdiag, eLpNorm_one_eq_lintegral_eNorm haes]; simp only [eNorm_eq_self]

include hnorm in
/-- Membership identification on `L^∞_μ(A)` matching `ℬ_τ^s(L^0_μ, L^∞_μ) = L^{s⁻¹, τ}_μ`. -/
theorem sndToSum_mem_approxScaleSubgroup_iff {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞) {f : X → A}
    (hf : Measurable f) (hfin : eLpInfFun μ f < ∞) :
    (lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin) ∈
        (lebesgueZeroInfCouple X A μ hA).approxScaleSubgroup s τ ↔
      MemLorentz (fun x ↦ ENNReal.ofReal ‖f x‖) (ENNReal.ofReal s⁻¹) τ μ := by
  rw [Interpolation.GroupCouple.mem_approxScaleSubgroup_iff, memLorentz_iff,
    approxScaleENorm_ofMeasFun_eq_eLorentzNorm hA hnorm hs τ hf hfin]
  exact (and_iff_right (ENNReal.measurable_ofReal.comp (hnorm.comp hf)).aestronglyMeasurable).symm

/-- For `τ ≠ 0`, `ℬ_τ^s(L^0_μ(A), L^∞_μ(A))` is a quasi-normed Abelian group. -/
theorem lebesgueZeroInf_approxScale_isQuasiNormedGroup (s : ℝ) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    NormedSpace.IsQuasiNormedGroup ((lebesgueZeroInfCouple X A μ hA).ApproxScaleSpace s τ)
      ((lebesgueZeroInfCouple X A μ hA).approxScaleQuasiModulus s τ) :=
  Interpolation.GroupCouple.ApproxScaleSpace.isQuasiNormedGroup
    (isSeparated_lebesgueZeroInfCouple X A μ hA) hτ

include hnorm in
/-- Norm identification on `ℬ_τ^s(L^0_μ(A), L^∞_μ(A))` with the Lorentz functional at
`(s⁻¹, τ)`. -/
theorem ofReal_norm_approxScale_sndToSum {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞) {f : X → A}
    (hf : Measurable f) (hfin : eLpInfFun μ f < ∞)
    (hmem : (lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin) ∈
      (lebesgueZeroInfCouple X A μ hA).approxScaleSubgroup s τ) :
    ENNReal.ofReal ‖(⟨(lebesgueZeroInfCouple X A μ hA).sndToSum (LInfSpace.ofMeasFun hf hfin),
        hmem⟩ : (lebesgueZeroInfCouple X A μ hA).ApproxScaleSpace s τ)‖ =
      eLorentzNorm (fun x ↦ ENNReal.ofReal ‖f x‖) (ENNReal.ofReal s⁻¹) τ μ := by
  rw [Interpolation.GroupCouple.ApproxScaleSpace.ofReal_norm]
  exact approxScaleENorm_ofMeasFun_eq_eLorentzNorm hA hnorm hs τ hf hfin

/-- Canonical isomorphism `ℬ_τ^s(L^0_μ, L^∞_μ) ≃+ E_{θ,q}(L^0_μ, L^∞_μ)` between the
approximation and quadratic real-interpolation spaces. -/
def lebesgueZeroInfApproxEquivKTwo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) :
    (lebesgueZeroInfCouple X A μ hA).ApproxScaleSpace (sOfTheta θ) (tauOfThetaQ θ q) ≃+
      (lebesgueZeroInfCouple X A μ hA).KTwoSpace θ q :=
  have hsub :
      (lebesgueZeroInfCouple X A μ hA).approxScaleSubgroup (sOfTheta θ) (tauOfThetaQ θ q) =
        (lebesgueZeroInfCouple X A μ hA).kTwoSubgroup θ q := by
    rw [sOfTheta_apply, tauOfThetaQ_apply]
    exact (lebesgueZeroInfCouple X A μ hA).approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq0
  { toFun := fun x ↦ ⟨x.toSum, hsub ▸ x.mem⟩
    invFun := fun y ↦ ⟨y.toSum, hsub.symm ▸ y.mem⟩
    left_inv := fun _ ↦ Interpolation.GroupCouple.ApproxScaleSpace.ext rfl
    right_inv := fun _ ↦ Interpolation.GroupCouple.KTwoSpace.ext rfl
    map_add' := fun x₁ x₂ ↦ Interpolation.GroupCouple.KTwoSpace.ext (by
      rw [Interpolation.GroupCouple.KTwoSpace.toSum_add]
      change (x₁ + x₂).toSum = x₁.toSum + x₂.toSum
      rw [Interpolation.GroupCouple.ApproxScaleSpace.toSum_add]) }

@[simp] theorem toSum_lebesgueZeroInfApproxEquivKTwo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (x : (lebesgueZeroInfCouple X A μ hA).ApproxScaleSpace (sOfTheta θ) (tauOfThetaQ θ q)) :
    (lebesgueZeroInfApproxEquivKTwo hA hθ0 hθ1 hq0 x).toSum = x.toSum := by rfl
@[simp] theorem toSum_lebesgueZeroInfApproxEquivKTwo_symm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (y : (lebesgueZeroInfCouple X A μ hA).KTwoSpace θ q) :
    ((lebesgueZeroInfApproxEquivKTwo hA hθ0 hθ1 hq0).symm y).toSum = y.toSum := by rfl

end GroupLorentz

section NormedLorentz

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableAdd₂ E]

omit [BorelSpace E] [MeasurableAdd₂ E] in
private lemma eLorentzNorm_rep_eq_of_ae_eq {f : X → E}
    (x : LInfSpace X E μ (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E))
    (hrep : x.toAEMeasFun.rep =ᵐ[μ] f) (p τ : ℝ≥0∞) :
    eLorentzNorm (fun y ↦ ENNReal.ofReal ‖x.toAEMeasFun.rep y‖) p τ μ =
      eLorentzNorm f p τ μ := by
  refine EquimeasurableENorm.eLorentzNorm_eq (equimeasurableENorm_iff.mpr fun c ↦
    measure_congr ?_) p τ
  filter_upwards [hrep] with y hy
  have heq : ENNReal.ofReal ‖x.toAEMeasFun.rep y‖ = ‖f y‖ₑ := by
    rw [hy]; exact _root_.ofReal_norm (f y)
  simp only [eNorm_eq_self, heq]

/-- Lorentz-space isometry for `f : X → E` (`AEStronglyMeasurable f μ`, `eLpNorm f ∞ μ < ∞`). -/
theorem approxScaleENorm_ofAEStronglyMeasurable_eq_eLorentzNorm {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞)
    {f : X → E} (hf : AEStronglyMeasurable f μ) (hfin : eLpNorm f ∞ μ < ∞) :
    (lebesgueZeroInfCouple X E μ
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E)).approxScaleENorm s τ
        ((lebesgueZeroInfCouple X E μ
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E)).sndToSum
            (LInfSpace.ofAEStronglyMeasurable hf hfin)) =
      eLorentzNorm f (ENNReal.ofReal s⁻¹) τ μ := by
  rw [approxScaleENorm_sndToSum_eq_eLorentzNorm _ continuous_norm.measurable hs τ]
  exact eLorentzNorm_rep_eq_of_ae_eq _ (LInfSpace.toAEMeasFun_ofAEStronglyMeasurable_rep hf hfin)
    _ _

/-- Lorentz-space isometry for `f : MeasureTheory.Lp E ∞ μ`. -/
theorem approxScaleENorm_lpInf_eq_eLorentzNorm {s : ℝ} (hs : 0 < s) (τ : ℝ≥0∞)
    (f : MeasureTheory.Lp E ∞ μ) :
    (lebesgueZeroInfCouple X E μ
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E)).approxScaleENorm s τ
        ((lebesgueZeroInfCouple X E μ
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E)).sndToSum
            (lpInfToLInfSpace μ f)) =
      eLorentzNorm f (ENNReal.ofReal s⁻¹) τ μ := by
  rw [approxScaleENorm_sndToSum_eq_eLorentzNorm _ continuous_norm.measurable hs τ]
  refine eLorentzNorm_rep_eq_of_ae_eq _ ?_ _ _
  have hmk : AEMeasFun.mk μ (lpInfToLInfSpace μ f).toAEMeasFun.rep
      (lpInfToLInfSpace μ f).toAEMeasFun.measurable_rep =
      AEMeasFun.mk μ f (f : X →ₘ[μ] E).measurable := by
    rw [AEMeasFun.mk_rep, toAEMeasFun_lpInfToLInfSpace]
  exact AEMeasFun.mk_eq_mk_iff.mp hmk

/-- Lebesgue diagonal specialization for `f : X → E` (`AEStronglyMeasurable f μ`, `0 < p < ∞`). -/
theorem approxScaleENorm_ofAEStronglyMeasurable_diag_eq_eLpNorm {p : ℝ} (hp : 0 < p) {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hfin : eLpNorm f ∞ μ < ∞) :
    (lebesgueZeroInfCouple X E μ
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E)).approxScaleENorm p⁻¹
        (ENNReal.ofReal p)
        ((lebesgueZeroInfCouple X E μ
          (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup E)).sndToSum
            (LInfSpace.ofAEStronglyMeasurable hf hfin)) =
      eLpNorm f (ENNReal.ofReal p) μ := by
  have hinv : p⁻¹⁻¹ = p := inv_inv p
  rw [approxScaleENorm_ofAEStronglyMeasurable_eq_eLorentzNorm (inv_pos.mpr hp) (ENNReal.ofReal p)
    hf hfin, hinv, eLorentzNorm_same_eq_eLpNorm hf]

end NormedLorentz

end LorentzIsometry

/-! ### 5. Sharp bilateral Bernstein–Jackson & Chebyshev/Markov inequalities -/

section BilateralAndChebyshev

variable {X A : Type*} [MeasurableSpace X] [AddCommGroup A] [Norm A] [MeasurableSpace A]
  [MeasurableAdd₂ A] [MeasurableNeg A] {μ : Measure X} {K : ℝ}
  (hA : NormedSpace.IsQuasiNormedGroup A K) (hnorm : Measurable (norm : A → ℝ))

include hnorm in
/-- **Sharp Jackson inequality on `(L^0_μ(A), L^∞_μ(A))`**: for all `0 < s`, `τ ≠ 0`, `t > 0`, and
`f ∈ L^∞_μ(A)`, `t^s f*(t) ≤ sharpJacksonConst s τ * ‖f‖_{ℬ_τ^s}`. -/
theorem rearrangement_le_approxScaleENorm {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    {t : ℝ} (ht : 0 < t) (fInf : LInfSpace X A μ hA) :
    ENNReal.ofReal (t ^ s) * rearrangement μ fInf.toAEMeasFun t ≤
      ENNReal.ofReal (sharpJacksonConst s τ) *
        (lebesgueZeroInfCouple X A μ hA).approxScaleENorm s τ
          ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf) := by
  set C := lebesgueZeroInfCouple X A μ hA
  have h1 := C.eFunctional_le_eFunctionalStrict t (C.sndToSum fInf)
  rw [eFunctional_sndToSum_eq_rearrangement hA hnorm fInf ht.le] at h1
  have h2 := C.eFunctionalStrict_le_approxScaleENorm hs hτ ht (C.sndToSum fInf)
  rw [← sharpJacksonConst_apply] at h2
  exact (by gcongr : ENNReal.ofReal (t ^ s) * rearrangement μ fInf.toAEMeasFun t ≤
    ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t (C.sndToSum fInf)).trans h2

include hnorm in
/-- Sharp Jackson inequality in `(θ, q)` parameters via `sharpJacksonConst` and via the
`2^{1/(2θ)}`-scaled `sharpBigCConst`. -/
theorem rearrangement_le_approxScaleENorm_theta_q {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) {t : ℝ} (ht : 0 < t) (fInf : LInfSpace X A μ hA) :
    ENNReal.ofReal (t ^ sOfTheta θ) * rearrangement μ fInf.toAEMeasFun t ≤
      ENNReal.ofReal (sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ q)) *
        (lebesgueZeroInfCouple X A μ hA).approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q)
          ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf) ∧
    ENNReal.ofReal (t ^ sOfTheta θ) * rearrangement μ fInf.toAEMeasFun t ≤
      ENNReal.ofReal (sharpBigCConst θ q) *
        (lebesgueZeroInfCouple X A μ hA).approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q)
          ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf) := by
  have hs := sOfTheta_pos hθ0 hθ1; have hτ := tauOfThetaQ_ne_zero hθ0 hq0
  have hJ := rearrangement_le_approxScaleENorm hA hnorm hs hτ ht fInf
  refine ⟨hJ, hJ.trans ?_⟩; rw [sharpBigCConst_apply]; gcongr
  exact le_mul_of_one_le_left (sharpJacksonConst_pos hs hτ).le
    (Real.one_le_rpow one_le_two (by positivity))

include hnorm in
/-- `K_2`-routed Jackson bound on `(L^0_μ(A), L^∞_μ(A))` using `sharpKTwoBigCConst` and
`sharpBigCConst`. -/
theorem rearrangement_le_kTwoMethodENorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) {t : ℝ} (ht : 0 < t) (fInf : LInfSpace X A μ hA) :
    ENNReal.ofReal (t ^ sOfTheta θ) * rearrangement μ fInf.toAEMeasFun t ≤
      ENNReal.ofReal (sharpKTwoBigCConst θ q) *
        (lebesgueZeroInfCouple X A μ hA).kTwoMethodENorm θ q
          ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf) ^ θ⁻¹ ∧
    ENNReal.ofReal (t ^ sOfTheta θ) * rearrangement μ fInf.toAEMeasFun t ≤
      ENNReal.ofReal (sharpBigCConst θ q) *
        (lebesgueZeroInfCouple X A μ hA).kTwoMethodENorm θ q
          ((lebesgueZeroInfCouple X A μ hA).sndToSum fInf) ^ θ⁻¹ := by
  set C := lebesgueZeroInfCouple X A μ hA
  have h1 := C.eFunctional_le_eFunctionalStrict t (C.sndToSum fInf)
  rw [eFunctional_sndToSum_eq_rearrangement hA hnorm fInf ht.le] at h1
  have h2 := C.eFunctionalStrict_le_kTwoMethodENorm hθ0 hθ1 hq0 ht (C.sndToSum fInf)
  rw [← sOfTheta_apply, ← sharpKTwoBigCConst_apply] at h2
  have hK2 := (by gcongr : ENNReal.ofReal (t ^ sOfTheta θ) * rearrangement μ fInf.toAEMeasFun t ≤
    ENNReal.ofReal (t ^ sOfTheta θ) * C.eFunctionalStrict t (C.sndToSum fInf)).trans h2
  refine ⟨hK2, hK2.trans ?_⟩
  have hle := sharpKTwoBigCConst_le_sharpBigCConst hθ0 hθ1 hq0; gcongr

/-- **Unconditional Jackson bound in Lorentz form** (without assuming `f ∈ L^∞_μ`): for any
`f : X → E` into an `[ENorm E]`, `0 < s`, `τ ≠ 0`, and `t > 0`,
`t^s f*(t) ≤ sharpJacksonConst s τ * eLorentzNorm f (ENNReal.ofReal s⁻¹) τ μ`. -/
theorem decreasingRearrangement_le_eLorentzNorm {E : Type*} [ENorm E] (f : X → E) {s : ℝ}
    (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ s) * μ.decreasingRearrangement (‖f ·‖ₑ) t ≤
      ENNReal.ofReal (sharpJacksonConst s τ) * eLorentzNorm f (ENNReal.ofReal s⁻¹) τ μ := by
  set p : ℝ≥0∞ := ENNReal.ofReal s⁻¹
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne'
  have hpinv : (p⁻¹).toReal = s := by
    dsimp only [p]; rw [ENNReal.ofReal_inv_of_pos hs, inv_inv, ENNReal.toReal_ofReal hs.le]
  have hsup : ENNReal.ofReal (t ^ s) * μ.decreasingRearrangement (‖f ·‖ₑ) t ≤
      eLorentzNorm f p ∞ μ := by
    rw [eLorentzNorm_top_right f hp0 μ, hpinv, ← ENNReal.ofReal_rpow_of_pos ht]
    exact le_iSup₂_of_le t ht le_rfl
  refine hsup.trans ?_
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp [sharpJacksonConst_apply]
  · have hstair :=
      eLorentzNorm_le_of_exponent_le f hp0 ENNReal.ofReal_ne_top hτ (le_top : τ ≤ ∞) μ
    have hconst : (τ.toReal / p.toReal) ^ ((τ⁻¹).toReal - ((∞ : ℝ≥0∞)⁻¹).toReal) =
        sharpJacksonConst s τ := by
      dsimp only [p]; rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (inv_pos.mpr hs).le, div_inv_eq_mul, sharpJacksonConst_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hτtop]
    simpa only [hconst] using hstair

/-- Sharp `q = 2` Lorentz Jackson bound (`s = (1 - θ) / θ`, `τ = 2 θ`). -/
theorem decreasingRearrangement_le_eLorentzNorm_two {E : Type*} [ENorm E] (f : X → E) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ sOfTheta θ) * μ.decreasingRearrangement (‖f ·‖ₑ) t ≤
      ENNReal.ofReal ((2 * (1 - θ)) ^ (2 * θ)⁻¹) *
        eLorentzNorm f (ENNReal.ofReal (sOfTheta θ)⁻¹) (tauOfThetaQ θ 2) μ := by
  have hs := sOfTheta_pos hθ0 hθ1
  have hτ := tauOfThetaQ_ne_zero hθ0 (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  have hconst : sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ 2) = (2 * (1 - θ)) ^ (2 * θ)⁻¹ := by
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := by simp
    rw [sharpJacksonConst_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (tauOfThetaQ_ne_top h2top),
      tauOfThetaQ_toReal hθ0.le h2top, sOfTheta_apply, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show θ * 2 * ((1 - θ) / θ) = 2 * (1 - θ) by field_simp [hθ0.ne'], mul_comm θ 2]
  simpa only [hconst] using decreasingRearrangement_le_eLorentzNorm (μ := μ) f hs hτ ht

include hnorm in
/-- **Sharp bilateral Bernstein–Jackson chain on `L^0_μ(A) ∩ L^∞_μ(A)`**: for every
`x ∈ (lebesgueZeroInfCouple X A μ hA).InterType`, `0 < s`, `τ ≠ 0`, and `t > 0`,
`t^s f*(t) ≤ sharpJacksonConst s τ * approxScaleENorm s τ f ≤ ‖f‖₀^s * ‖f‖_∞`. -/
theorem bilateral_lebesgueZeroInf {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) {t : ℝ}
    (ht : 0 < t) (x : (lebesgueZeroInfCouple X A μ hA).InterType) :
    ENNReal.ofReal (t ^ s) *
        rearrangement μ ((lebesgueZeroInfCouple X A μ hA).interSnd x).toAEMeasFun t ≤
      ENNReal.ofReal (sharpJacksonConst s τ) *
        (lebesgueZeroInfCouple X A μ hA).approxScaleENorm s τ
          ((lebesgueZeroInfCouple X A μ hA).interToSum x) ∧
    (lebesgueZeroInfCouple X A μ hA).approxScaleENorm s τ
        ((lebesgueZeroInfCouple X A μ hA).interToSum x) ≤
      ENNReal.ofReal (sharpBernsteinConst s τ) *
        ENNReal.ofReal (‖(lebesgueZeroInfCouple X A μ hA).interFst x‖ ^ s *
          ‖(lebesgueZeroInfCouple X A μ hA).interSnd x‖) ∧
    ENNReal.ofReal (sharpJacksonConst s τ) *
        (lebesgueZeroInfCouple X A μ hA).approxScaleENorm s τ
          ((lebesgueZeroInfCouple X A μ hA).interToSum x) ≤
      ENNReal.ofReal (‖(lebesgueZeroInfCouple X A μ hA).interFst x‖ ^ s *
        ‖(lebesgueZeroInfCouple X A μ hA).interSnd x‖) := by
  let C := lebesgueZeroInfCouple X A μ hA
  have hB : C.approxScaleENorm s τ (C.interToSum x) ≤ ENNReal.ofReal (sharpBernsteinConst s τ) *
      ENNReal.ofReal (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) := by
    simpa only [← sharpBernsteinConst_apply] using C.approxScaleENorm_interToSum_le hs hτ x
  refine ⟨?_, hB, ?_⟩
  · rw [C.interToSum_eq_sndToSum x]; exact rearrangement_le_approxScaleENorm hA hnorm hs hτ ht _
  · refine (by gcongr : ENNReal.ofReal (sharpJacksonConst s τ) *
        C.approxScaleENorm s τ (C.interToSum x) ≤ ENNReal.ofReal (sharpJacksonConst s τ) *
        (ENNReal.ofReal (sharpBernsteinConst s τ) *
          ENNReal.ofReal (‖C.interFst x‖ ^ s * ‖C.interSnd x‖))).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sharpJacksonConst_pos hs hτ).le,
      sharpJacksonConst_mul_sharpBernsteinConst hs hτ, ENNReal.ofReal_one, one_mul]

include hnorm in
/-- `2^{-(s+1)/2}`-rescaled bilateral Bernstein–Jackson chain in `(θ, q)` parameters. -/
theorem bilateral_lebesgueZeroInf_rescaled {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) {t : ℝ} (ht : 0 < t) (x : (lebesgueZeroInfCouple X A μ hA).InterType) :
    ENNReal.ofReal (2 ^ (-((sOfTheta θ + 1) / 2)) * t ^ sOfTheta θ) *
        rearrangement μ ((lebesgueZeroInfCouple X A μ hA).interSnd x).toAEMeasFun t ≤
      ENNReal.ofReal (sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ q)) *
        (lebesgueZeroInfCouple X A μ hA).approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q)
          ((lebesgueZeroInfCouple X A μ hA).interToSum x) ∧
    ENNReal.ofReal (t ^ sOfTheta θ) *
        rearrangement μ ((lebesgueZeroInfCouple X A μ hA).interSnd x).toAEMeasFun t ≤
      ENNReal.ofReal (sharpBigCConst θ q) *
        (lebesgueZeroInfCouple X A μ hA).approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q)
          ((lebesgueZeroInfCouple X A μ hA).interToSum x) ∧
    ENNReal.ofReal (sharpBigCConst θ q) *
        (lebesgueZeroInfCouple X A μ hA).approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q)
          ((lebesgueZeroInfCouple X A μ hA).interToSum x) ≤
      ENNReal.ofReal (2 ^ (1 / (2 * θ)) *
        ‖(lebesgueZeroInfCouple X A μ hA).interFst x‖ ^ sOfTheta θ *
        ‖(lebesgueZeroInfCouple X A μ hA).interSnd x‖) := by
  let C := lebesgueZeroInfCouple X A μ hA
  have hs := sOfTheta_pos hθ0 hθ1; have hτ := tauOfThetaQ_ne_zero hθ0 hq0
  obtain ⟨hJ, _, hJB⟩ := bilateral_lebesgueZeroInf hA hnorm hs hτ ht x
  refine ⟨?_, ?_, ?_⟩
  · have hpow : 2 ^ (-((sOfTheta θ + 1) / 2)) ≤ (1 : ℝ) :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have hmul := mul_le_of_le_one_left (Real.rpow_nonneg ht.le (sOfTheta θ)) hpow
    exact (by gcongr : ENNReal.ofReal (2 ^ (-((sOfTheta θ + 1) / 2)) * t ^ sOfTheta θ) *
      rearrangement μ (C.interSnd x).toAEMeasFun t ≤
        ENNReal.ofReal (t ^ sOfTheta θ) * rearrangement μ (C.interSnd x).toAEMeasFun t).trans hJ
  · rw [C.interToSum_eq_sndToSum x]
    exact (rearrangement_le_approxScaleENorm_theta_q hA hnorm hθ0 hθ1 hq0 ht (C.interSnd x)).2
  · rw [sharpBigCConst_apply, ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine (by gcongr : ENNReal.ofReal (2 ^ (1 / (2 * θ))) *
        (ENNReal.ofReal (sharpJacksonConst (sOfTheta θ) (tauOfThetaQ θ q)) *
          C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (C.interToSum x)) ≤
        ENNReal.ofReal (2 ^ (1 / (2 * θ))) *
        ENNReal.ofReal (‖C.interFst x‖ ^ sOfTheta θ * ‖C.interSnd x‖)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-! #### Sharp Chebyshev/Markov inequalities -/

private lemma lintegral_rpow_ge_mul_decreasingRearrangement {g : X → ℝ≥0∞} (hg : AEMeasurable g μ)
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ENNReal.ofReal t * (μ.decreasingRearrangement g t) ^ p ≤ ∫⁻ x, g x ^ p ∂μ := by
  calc ENNReal.ofReal t * (μ.decreasingRearrangement g t) ^ p
      = ∫⁻ _ in Ioc 0 t, (μ.decreasingRearrangement g t) ^ p := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ ≤ ∫⁻ s in Ioc 0 t, (μ.decreasingRearrangement g s) ^ p :=
        setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun s hs ↦
          ENNReal.rpow_le_rpow (μ.antitone_decreasingRearrangement g hs.2) hp.le)
    _ ≤ ∫⁻ s in Ioi 0, (μ.decreasingRearrangement g s) ^ p :=
        lintegral_mono_set Ioc_subset_Ioi_self
    _ = ∫⁻ x, g x ^ p ∂μ := μ.lintegral_rpow_decreasingRearrangement hg hp

private lemma decreasingRearrangement_le_rpow_neg_mul_lintegral {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement g t ≤
      ENNReal.ofReal (t ^ (-p⁻¹)) * (∫⁻ x, g x ^ p ∂μ) ^ p⁻¹ := by
  have h := ENNReal.rpow_le_rpow (lintegral_rpow_ge_mul_decreasingRearrangement hg hp t)
    (inv_pos.mpr hp).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos ht] at h
  have hinv : ENNReal.ofReal (t ^ (-p⁻¹)) * ENNReal.ofReal (t ^ p⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc μ.decreasingRearrangement g t
      = ENNReal.ofReal (t ^ (-p⁻¹)) *
          (ENNReal.ofReal (t ^ p⁻¹) * μ.decreasingRearrangement g t) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (t ^ (-p⁻¹)) * (∫⁻ x, g x ^ p ∂μ) ^ p⁻¹ := by gcongr

section Chebyshev

omit [AddCommGroup A] [MeasurableAdd₂ A] [MeasurableNeg A]

include hnorm in
/-- **Chebyshev/Markov inequality in Lorentz form** for general `A`:
`eLorentzNorm _ p ∞ μ ≤ eLpNorm _ p μ`. -/
theorem eLorentzNorm_top_right_le_eLpNorm_ofMeasFun {f : X → A} (hf : Measurable f)
    (p : ℝ≥0∞) :
    eLorentzNorm (fun x ↦ ENNReal.ofReal ‖f x‖) p ∞ μ ≤
      eLpNorm (fun x ↦ ENNReal.ofReal ‖f x‖) p μ :=
  (eLorentzNorm_top_right_le_same _ p μ).trans_eq
    (eLorentzNorm_same_eq_eLpNorm
      (ENNReal.measurable_ofReal.comp (hnorm.comp hf)).aestronglyMeasurable p)

include hnorm in
/-- **Sharp Chebyshev/Markov bound** for `0 < p < ∞` on general `A`-valued measurable
functions: `t * f*(t)^p ≤ ∫ |f(x)|^p dμ(x)` for all `t ≥ 0`. -/
theorem chebyshev_decreasingRearrangement_rpow_ofMeasFun {f : X → A} (hf : Measurable f)
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ENNReal.ofReal t * (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t) ^ p ≤
      ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ :=
  lintegral_rpow_ge_mul_decreasingRearrangement
    (ENNReal.measurable_ofReal.comp (hnorm.comp hf)).aemeasurable hp t

include hnorm in
/-- **Sharp `L^p` rearrangement bound** for `0 < p < ∞` and `t > 0` on `A`-valued measurable
functions: `f*(t) ≤ t^{-1/p} * (∫ |f(x)|^p dμ(x))^{1/p}`. -/
theorem decreasingRearrangement_le_rpow_neg_mul_lintegral_ofMeasFun {f : X → A}
    (hf : Measurable f) {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t ≤
      ENNReal.ofReal (t ^ (-p⁻¹)) * (∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ) ^ p⁻¹ :=
  decreasingRearrangement_le_rpow_neg_mul_lintegral
    (ENNReal.measurable_ofReal.comp (hnorm.comp hf)).aemeasurable hp ht

include hnorm in
/-- **Sharp `L¹` Chebyshev/Markov bound** (`p = 1`, `θ = 1/2, q = 2`) for general `A`-valued
measurable functions: `t * f*(t) ≤ ∫ |f(x)| dμ(x)` (sharp form with constant `1`). -/
theorem chebyshev_decreasingRearrangement_one_ofMeasFun {f : X → A} (hf : Measurable f)
    (t : ℝ) :
    ENNReal.ofReal t * μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t ≤
      ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ := by
  simpa only [ENNReal.rpow_one] using
    chebyshev_decreasingRearrangement_rpow_ofMeasFun hnorm hf one_pos t

include hnorm in
theorem decreasingRearrangement_le_inv_mul_lintegral_ofMeasFun {f : X → A} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t ≤
      (ENNReal.ofReal t)⁻¹ * ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ := by
  have h :=
    decreasingRearrangement_le_rpow_neg_mul_lintegral_ofMeasFun (μ := μ) hnorm hf one_pos ht
  simpa only [inv_one, Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos ht, ENNReal.rpow_one] using h

end Chebyshev

section NormedChebyshev

variable {E : Type*} [NormedAddCommGroup E]

/-- **Chebyshev/Markov inequality in Lorentz form** for `AEStronglyMeasurable` `E`-valued
functions: `eLorentzNorm f p ∞ μ ≤ eLpNorm f p μ`. -/
theorem eLorentzNorm_top_right_le_eLpNorm {f : X → E} (hf : AEStronglyMeasurable f μ)
    (p : ℝ≥0∞) : eLorentzNorm f p ∞ μ ≤ eLpNorm f p μ :=
  (eLorentzNorm_top_right_le_same f p μ).trans_eq (eLorentzNorm_same_eq_eLpNorm hf p)

/-- **Sharp Chebyshev/Markov bound** for `0 < p < ∞` on `AEStronglyMeasurable` `E`-valued
functions: `t * f*(t)^p ≤ ∫ ‖f x‖ₑ^p dμ(x)`. -/
theorem chebyshev_decreasingRearrangement_rpow {f : X → E} (hf : AEStronglyMeasurable f μ)
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ENNReal.ofReal t * (μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
  lintegral_rpow_ge_mul_decreasingRearrangement hf.eNorm hp t

/-- **Sharp `L^p` rearrangement bound** for `0 < p < ∞` and `t > 0`:
`f*(t) ≤ t^{-1/p} * eLpNorm f p μ`. -/
theorem decreasingRearrangement_le_rpow_neg_mul_eLpNorm {f : X → E}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (‖f ·‖ₑ) t ≤
      ENNReal.ofReal (t ^ (-p⁻¹)) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, one_div]
  exact decreasingRearrangement_le_rpow_neg_mul_lintegral hf.eNorm hp ht

/-- **Sharp `L¹` Chebyshev/Markov bound** (`p = 1`, `θ = 1/2, q = 2`) for `E`-valued functions:
`t * f*(t) ≤ ∫ ‖f x‖ₑ dμ(x)` and `f*(t) ≤ t⁻¹ * eLpNorm f 1 μ` for `t > 0`. -/
theorem chebyshev_decreasingRearrangement_one {f : X → E} (hf : AEStronglyMeasurable f μ)
    (t : ℝ) :
    ENNReal.ofReal t * μ.decreasingRearrangement (‖f ·‖ₑ) t ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  simpa only [ENNReal.rpow_one] using chebyshev_decreasingRearrangement_rpow hf one_pos t

theorem decreasingRearrangement_le_inv_mul_eLpNorm_one {f : X → E} (hf : AEStronglyMeasurable f μ)
    {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (‖f ·‖ₑ) t ≤ (ENNReal.ofReal t)⁻¹ * eLpNorm f 1 μ := by
  have h := decreasingRearrangement_le_rpow_neg_mul_eLpNorm hf one_pos ht
  simpa only [ENNReal.ofReal_one, inv_one, Real.rpow_neg_one,
    ENNReal.ofReal_inv_of_pos ht] using h

end NormedChebyshev

end BilateralAndChebyshev

end Papers.arxiv_2405_09775
