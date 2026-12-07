module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.ExtensionTheorem4
public import Papers.arxiv_2404_00078.SheetIETErgodicity

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Flat Edge Representation and Uniform Return for Circle Rotations (`eq6.3`–`eq6.7`)

This module formalizes the foundational discretization setup in Section 6 (`eq6.3`–`eq6.7`) of
`arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **Circle rotation projection and flat `[0, s)` representation (`eq6.3`–`eq6.6`)**:
  `projModOne`, `circleRot`, `circleRotInv`, `ergodic_circleRot`, `sheetFlatEquiv`,
  `flatDissipativeEdgeMap`, `flatProjModOne`, and `flatProjModOne_flatDissipativeEdgeMap`.
- **Uniform return and exact skyscraper partition (`eq6.7`)**:
  `circleRot_uniform_hitting_of_Ioo`, `circleRot_uniform_hitting_of_interior_nonempty`,
  `circleRot_eq6_7_exact`, and `returnLevelSet_circleRot_isFiniteIntervalUnion`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section DiscreteSheetMapAndCircleRot

/-- Modulo-`1` vertical coordinate projection `π : Sq × ℝ → ℝ`. -/
def projModOne {Sq : Type*} (q : Sq × ℝ) : ℝ := q.2

lemma projModOne_def {Sq : Type*} (q : Sq × ℝ) : projModOne q = q.2 := by rfl

@[simp]
lemma projModOne_apply {Sq : Type*} (q : Sq × ℝ) : projModOne q = q.2 := by rfl

/-- Circle rotation `g_α(y) = Int.fract (y + α)` on `[0, 1)`. -/
noncomputable def circleRot (α y : ℝ) : ℝ := Int.fract (y + α)

lemma circleRot_def (α y : ℝ) : circleRot α y = Int.fract (y + α) := by rfl

lemma circleRot_mem_Ico (α y : ℝ) : circleRot α y ∈ Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma circleRot_iterate_mem_Ico (α : ℝ) :
    ∀ n : ℕ, ∀ {y : ℝ}, y ∈ Ico 0 1 → (circleRot α)^[n] y ∈ Ico 0 1
  | 0, _, hy => hy
  | _ + 1, _, _ => by rw [Function.iterate_succ_apply']; exact circleRot_mem_Ico α _

lemma measurable_circleRot (α : ℝ) : Measurable (circleRot α) :=
  measurable_fract.comp (measurable_id.add_const α)

/-- Inverse circle rotation `g_α⁻¹(y) = Int.fract (y - α)` on `[0, 1)`. -/
noncomputable def circleRotInv (α y : ℝ) : ℝ := Int.fract (y - α)

lemma circleRotInv_def (α y : ℝ) : circleRotInv α y = Int.fract (y - α) := by rfl

lemma circleRotInv_mem_Ico (α y : ℝ) : circleRotInv α y ∈ Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma circleRotInv_iterate_mem_Ico (α : ℝ) :
    ∀ n : ℕ, ∀ {y : ℝ}, y ∈ Ico 0 1 → (circleRotInv α)^[n] y ∈ Ico 0 1
  | 0, _, hy => hy
  | _ + 1, _, _ => by rw [Function.iterate_succ_apply']; exact circleRotInv_mem_Ico α _

lemma circleRotInv_circleRot (α : ℝ) {y : ℝ} (hy : y ∈ Ico 0 1) :
    circleRotInv α (circleRot α y) = y := by
  have h := congrArg Prod.snd
    (origamiEdgeInv_origamiEdgeMap Dynamics.Origami.trivial α (p := ((), y)) hy)
  simpa [origamiEdgeInv_def, origamiEdgeMap_def, circleRotInv_def, circleRot_def] using h

lemma circleRot_circleRotInv (α : ℝ) {y : ℝ} (hy : y ∈ Ico 0 1) :
    circleRot α (circleRotInv α y) = y := by
  have h := congrArg Prod.snd
    (origamiEdgeMap_origamiEdgeInv Dynamics.Origami.trivial α (p := ((), y)) hy)
  simpa [origamiEdgeInv_def, origamiEdgeMap_def, circleRotInv_def, circleRot_def] using h

lemma circleRotInv_iterate_circleRot_iterate (α : ℝ) :
    ∀ n : ℕ, ∀ {y : ℝ}, y ∈ Ico 0 1 → (circleRotInv α)^[n] ((circleRot α)^[n] y) = y
  | 0, _, _ => rfl
  | n + 1, y, hy => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      circleRotInv_circleRot α (circleRot_iterate_mem_Ico α n hy),
      circleRotInv_iterate_circleRot_iterate α n hy]

lemma circleRot_iterate_circleRotInv_iterate (α : ℝ) :
    ∀ n : ℕ, ∀ {y : ℝ}, y ∈ Ico 0 1 → (circleRot α)^[n] ((circleRotInv α)^[n] y) = y
  | 0, _, _ => rfl
  | n + 1, y, hy => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      circleRot_circleRotInv α (circleRotInv_iterate_mem_Ico α n hy),
      circleRot_iterate_circleRotInv_iterate α n hy]

lemma circleRot_injOn_Ico (α : ℝ) : Set.InjOn (circleRot α) (Ico 0 1) :=
  fun _ hx _ hy h ↦ by
    rw [← circleRotInv_circleRot α hx, h, circleRotInv_circleRot α hy]

lemma circleRot_iterate_injOn_Ico (α : ℝ) (n : ℕ) :
    Set.InjOn ((circleRot α)^[n]) (Ico 0 1) :=
  fun _ hx _ hy h ↦ by
    rw [← circleRotInv_iterate_circleRot_iterate α n hx, h,
      circleRotInv_iterate_circleRot_iterate α n hy]

lemma circleRotInv_iterate_injOn_Ico (α : ℝ) (n : ℕ) :
    Set.InjOn ((circleRotInv α)^[n]) (Ico 0 1) :=
  fun _ hx _ hy h ↦ by
    rw [← circleRot_iterate_circleRotInv_iterate α n hx, h,
      circleRot_iterate_circleRotInv_iterate α n hy]

lemma circleRot_iterate_eq_fract (α : ℝ) (n : ℕ) {y : ℝ} (hy : y ∈ Ico 0 1) :
    (circleRot α)^[n] y = Int.fract (y + (n : ℝ) * α) := by
  induction n with
  | zero => simpa using (Int.fract_eq_self.mpr hy).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', circleRot_def, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, ← add_assoc, show Int.fract (y + (n : ℝ) * α) + α =
        y + (n : ℝ) * α + α + ((-⌊y + (n : ℝ) * α⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
      Int.fract_add_intCast]

lemma circleRotInv_iterate_eq_fract (α : ℝ) (n : ℕ) {y : ℝ} (hy : y ∈ Ico 0 1) :
    (circleRotInv α)^[n] y = Int.fract (y + (-(n : ℝ) * α)) := by
  induction n with
  | zero => simpa using (Int.fract_eq_self.mpr hy).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', circleRotInv_def, ih, Nat.cast_add, Nat.cast_one]
    have hadd : Int.fract (y + -(n : ℝ) * α) - α =
        y + -(((n : ℝ) + 1) * α) + ((-⌊y + -(n : ℝ) * α⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [hadd, Int.fract_add_intCast, neg_mul]

lemma circleRot_eq_origamiEdgeMap_trivial (α : ℝ) (y : ℝ) :
    circleRot α y = (origamiEdgeMap Dynamics.Origami.trivial α ((), y)).2 := by rfl

lemma circleRot_iterate_eq_origamiEdgeMap_trivial (α : ℝ) (n : ℕ) (y : ℝ) :
    (circleRot α)^[n] y = ((origamiEdgeMap Dynamics.Origami.trivial α)^[n] ((), y)).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      circleRot_eq_origamiEdgeMap_trivial, ih]

lemma circleRotInv_eq_origamiEdgeInv_trivial (α : ℝ) (y : ℝ) :
    circleRotInv α y = (origamiEdgeInv Dynamics.Origami.trivial α ((), y)).2 := by rfl

lemma circleRotInv_iterate_eq_origamiEdgeInv_trivial (α : ℝ) (n : ℕ) (y : ℝ) :
    (circleRotInv α)^[n] y = ((origamiEdgeInv Dynamics.Origami.trivial α)^[n] ((), y)).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      circleRotInv_eq_origamiEdgeInv_trivial, ih]

/-- Equation (6.6): `π ∘ f = g ∘ π`. -/
lemma projModOne_dissipativeEdgeMap {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (q : Sq × ℝ) :
    projModOne (P.dissipativeEdgeMap α q) = circleRot α (projModOne q) := by rfl

lemma projModOne_dissipativeEdgeMap_iterate {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (n : ℕ)
    (q : Sq × ℝ) :
    projModOne ((P.dissipativeEdgeMap α)^[n] q) = (circleRot α)^[n] (projModOne q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      projModOne_dissipativeEdgeMap P α, ih]

lemma dissipativeEdgeMap_iterate_snd_mem_Ico {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (n : ℕ) {q : Sq × ℝ} (hq : q.2 ∈ Ico 0 1) :
    ((P.dissipativeEdgeMap α)^[n] q).2 ∈ Ico 0 1 := by
  change projModOne ((P.dissipativeEdgeMap α)^[n] q) ∈ Ico 0 1
  rw [projModOne_dissipativeEdgeMap_iterate]
  exact circleRot_iterate_mem_Ico α n hq

lemma measurePreserving_circleRot (α : ℝ) :
    MeasurePreserving (circleRot α) (volume.restrict (Ico 0 1)) (volume.restrict (Ico 0 1)) :=
  measurePreserving_fract_add α

lemma measurePreserving_circleRotInv (α : ℝ) :
    MeasurePreserving (circleRotInv α)
      (volume.restrict (Ico 0 1)) (volume.restrict (Ico 0 1)) :=
  measurePreserving_fract_add (-α)

lemma ergodic_circleRot {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    Ergodic (circleRot α) (volume.restrict (Ico 0 1)) := by
  have heq : EqOn (circleRot α) (twoIntervalStep 1 (Int.fract α)) (Ico 0 1) := fun y hy ↦ by
    have h := congrArg Prod.snd
      (origamiEdgeMap_eq_twoInterval Dynamics.Origami.trivial hα0.le (c := ()) hy)
    simpa [circleRot_def, origamiEdgeMap_def] using h
  have hae : circleRot α =ᵐ[volume.restrict (Ico 0 1)] twoIntervalStep 1 (Int.fract α) :=
    (ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall heq)
  have herg := ergodic_twoIntervalStep (fract_pos_of_irrational hα) (Int.fract_lt_one α)
    (hα.sub_intCast ⌊α⌋)
  refine ⟨measurePreserving_circleRot α, ⟨fun s hs hpre ↦ ?_⟩⟩
  have hpre' : twoIntervalStep 1 (Int.fract α) ⁻¹' s =ᵐ[volume.restrict (Ico 0 1)] s := by
    filter_upwards [hae, hpre] with y hy hpy
    simpa [hy] using hpy
  exact herg.aeconst_set hs hpre'

section FlatEdgeRepresentation

/-- Measurable equivalence `(Sq × [0, 1)) ≃ᵐ [0, |Sq|)` via `Fintype.equivFin` and
`flatSheetEquiv`. -/
noncomputable def sheetFlatEquiv {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (_P : DissipativeSystem Sq) :
    (Sq × Ico (0 : ℝ) 1) ≃ᵐ Ico (0 : ℝ) (Fintype.card Sq : ℝ) :=
  let eqSq : Sq ≃ᵐ Fin (Fintype.card Sq) :=
    { toEquiv := Fintype.equivFin Sq
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  (eqSq.prodCongr (MeasurableEquiv.refl _)).trans (flatSheetEquiv (Fintype.card Sq))

lemma sheetFlatEquiv_apply {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (p : Sq × Ico (0 : ℝ) 1) :
    (sheetFlatEquiv P p : ℝ) = (Fintype.equivFin Sq p.1 : ℝ) + p.2.1 := by
  rw [sheetFlatEquiv, MeasurableEquiv.trans_apply, flatSheetEquiv_apply]
  have _ := P
  rfl

/-- Flattened `[0, s)` representation `f_α : [0, s) → [0, s)` (`eq6.3`) of `P.dissipativeEdgeMap α`.
-/
noncomputable def flatDissipativeEdgeMap {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α x : ℝ) : ℝ :=
  if hx : x ∈ Ico (0 : ℝ) (Fintype.card Sq : ℝ) then
    let q := (sheetFlatEquiv P).symm ⟨x, hx⟩
    let q' := P.dissipativeEdgeMap α (q.1, q.2.1)
    (sheetFlatEquiv P (q'.1, ⟨q'.2, Int.fract_nonneg _, Int.fract_lt_one _⟩) : ℝ)
  else x

lemma flatDissipativeEdgeMap_def {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α x : ℝ) :
    flatDissipativeEdgeMap P α x =
      if hx : x ∈ Ico (0 : ℝ) (Fintype.card Sq : ℝ) then
        let q := (sheetFlatEquiv P).symm ⟨x, hx⟩
        let q' := P.dissipativeEdgeMap α (q.1, q.2.1)
        (sheetFlatEquiv P (q'.1, ⟨q'.2, Int.fract_nonneg _, Int.fract_lt_one _⟩) : ℝ)
      else x := by rfl

lemma flatDissipativeEdgeMap_mapsTo {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α : ℝ) :
    MapsTo (flatDissipativeEdgeMap P α)
      (Ico (0 : ℝ) (Fintype.card Sq : ℝ))
      (Ico (0 : ℝ) (Fintype.card Sq : ℝ)) := fun x hx ↦ by
  rw [flatDissipativeEdgeMap_def]
  simp only [hx, ↓reduceDIte]
  exact (sheetFlatEquiv P _).2

/-- Flattened modulo-`1` projection `π(x) = Int.fract x` (`eq6.4`). -/
noncomputable def flatProjModOne (x : ℝ) : ℝ := Int.fract x

lemma flatProjModOne_def (x : ℝ) : flatProjModOne x = Int.fract x := by rfl

lemma flatProjModOne_sheetFlatEquiv {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq)
    (p : Sq × Ico (0 : ℝ) 1) :
    flatProjModOne (sheetFlatEquiv P p : ℝ) = p.2.1 := by
  rw [flatProjModOne_def, sheetFlatEquiv_apply P, add_comm,
    ← Int.cast_natCast (Fintype.equivFin Sq p.1 : ℕ),
    Int.fract_add_intCast, Int.fract_eq_self.mpr p.2.2]

/-- Conjugacy between `P.dissipativeEdgeMap α` and `flatDissipativeEdgeMap P α` via
`sheetFlatEquiv P`. -/
lemma flatDissipativeEdgeMap_conj {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α : ℝ)
    (p : Sq × Ico (0 : ℝ) 1) :
    flatDissipativeEdgeMap P α (sheetFlatEquiv P p : ℝ) =
      (sheetFlatEquiv P
        ((P.dissipativeEdgeMap α (p.1, p.2.1)).1,
          ⟨(P.dissipativeEdgeMap α (p.1, p.2.1)).2, Int.fract_nonneg _, Int.fract_lt_one _⟩) :
        ℝ) := by
  rw [flatDissipativeEdgeMap_def]
  simp only [(sheetFlatEquiv P p).2, ↓reduceDIte, (sheetFlatEquiv P).symm_apply_apply]

/-- Equation (6.6) on `[0, s)`: `flatProjModOne ∘ f_α = circleRot α ∘ flatProjModOne`. -/
lemma flatProjModOne_flatDissipativeEdgeMap {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (α : ℝ)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (Fintype.card Sq : ℝ)) :
    flatProjModOne (flatDissipativeEdgeMap P α x) = circleRot α (flatProjModOne x) := by
  let p := (sheetFlatEquiv P).symm ⟨x, hx⟩
  have hp : (sheetFlatEquiv P p : ℝ) = x :=
    congrArg Subtype.val ((sheetFlatEquiv P).apply_symm_apply ⟨x, hx⟩)
  rw [← hp, flatDissipativeEdgeMap_conj, flatProjModOne_sheetFlatEquiv,
    flatProjModOne_sheetFlatEquiv]
  exact projModOne_dissipativeEdgeMap P α (p.1, p.2.1)

end FlatEdgeRepresentation

section CircleRotUniformReturn

lemma exists_Ioo_of_interior_nonempty {S : Set ℝ} (hS : S ⊆ Ico 0 1)
    (hne : (interior S).Nonempty) :
    ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ Ioo 0 1 ∧ Ioo u v ⊆ S := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  have hsub : Ioo (y₀ - r / 2) (y₀ + r / 2) ⊆ S := fun y hy ↦ interior_subset <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hy.2, hr], by linarith [hy.1, hr]⟩
  have h01 : Ioo (y₀ - r / 2) (y₀ + r / 2) ⊆ Ioo 0 1 := by
    have hi := interior_mono (hsub.trans hS)
    rwa [interior_Ioo, interior_Ico] at hi
  exact ⟨y₀ - r / 2, y₀ + r / 2, by linarith, h01, hsub⟩

/-- Uniform hitting time `N* ≥ 1` and exact bijectivity of `inducedMap (circleRot α) S` when `S`
contains a nonempty open interval `Ioo u v ⊆ Ioo 0 1`. -/
theorem circleRot_uniform_hitting_of_Ioo {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    {S : Set ℝ} (hS : S ⊆ Ico 0 1) {u v : ℝ} (huv : u < v) (h01 : Ioo u v ⊆ Ioo 0 1)
    (hIoo : Ioo u v ⊆ S) :
    ∃ N_star : ℕ, 1 ≤ N_star ∧
      (∀ x ∈ Ico (0 : ℝ) 1,
        1 ≤ firstReturnTime (circleRot α) S x ∧
        firstReturnTime (circleRot α) S x ≤ N_star ∧
        (circleRot α)^[firstReturnTime (circleRot α) S x] x ∈ S) ∧
      BijOn (inducedMap (circleRot α) S) S S := by
  obtain ⟨N₁, hN₁⟩ := origamiEdgeMap_uniform_hitting_time Dynamics.Origami.trivial
    Dynamics.Origami.isConnected_trivial hα0 hα () huv h01
  obtain ⟨N₂, hN₂⟩ := origamiEdgeInv_uniform_hitting_time Dynamics.Origami.trivial
    Dynamics.Origami.isConnected_trivial hα0 hα () huv h01
  let N_star := max 1 (max N₁ N₂)
  have hfwd : ∀ x ∈ Ico (0 : ℝ) 1,
      1 ≤ firstReturnTime (circleRot α) S x ∧
      firstReturnTime (circleRot α) S x ≤ N_star ∧
      (circleRot α)^[firstReturnTime (circleRot α) S x] x ∈ S := by
    intro x hx
    obtain ⟨n, hn1, hnN₁, hhit⟩ := hN₁ () x hx
    have hhit' : (circleRot α)^[n] x ∈ S := by
      rw [circleRot_iterate_eq_origamiEdgeMap_trivial]; exact hIoo hhit.2
    have hsInf := Nat.sInf_mem (⟨n, hn1, hhit'⟩ :
      { k : ℕ | 1 ≤ k ∧ (circleRot α)^[k] x ∈ S }.Nonempty)
    exact ⟨hsInf.1, (Nat.sInf_le (s := { k : ℕ | 1 ≤ k ∧ (circleRot α)^[k] x ∈ S })
      ⟨hn1, hhit'⟩).trans (hnN₁.trans ((le_max_left _ _).trans (le_max_right _ _))), hsInf.2⟩
  have hinv : ∀ x ∈ Ico (0 : ℝ) 1,
      1 ≤ firstReturnTime (circleRotInv α) S x ∧
      firstReturnTime (circleRotInv α) S x ≤ N_star ∧
      (circleRotInv α)^[firstReturnTime (circleRotInv α) S x] x ∈ S := by
    intro x hx
    obtain ⟨m, hm1, hmN₂, hhit⟩ := hN₂ () x hx
    have hhit' : (circleRotInv α)^[m] x ∈ S := by
      rw [circleRotInv_iterate_eq_origamiEdgeInv_trivial]; exact hIoo hhit.2
    have hsInf := Nat.sInf_mem (⟨m, hm1, hhit'⟩ :
      { k : ℕ | 1 ≤ k ∧ (circleRotInv α)^[k] x ∈ S }.Nonempty)
    exact ⟨hsInf.1, (Nat.sInf_le (s := { k : ℕ | 1 ≤ k ∧ (circleRotInv α)^[k] x ∈ S })
      ⟨hm1, hhit'⟩).trans (hmN₂.trans ((le_max_right _ _).trans (le_max_right _ _))), hsInf.2⟩
  refine ⟨N_star, le_max_left _ _, hfwd, ?_⟩
  refine ⟨fun x hx ↦ inducedMap_def (circleRot α) S x ▸ (hfwd x (hS hx)).2.2,
    fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · let n₁ := firstReturnTime (circleRot α) S x₁
    let n₂ := firstReturnTime (circleRot α) S x₂
    have hn₁ : 1 ≤ n₁ := (hfwd x₁ (hS hx₁)).1
    have hn₂ : 1 ≤ n₂ := (hfwd x₂ (hS hx₂)).1
    change (circleRot α)^[n₁] x₁ = (circleRot α)^[n₂] x₂ at heq
    rcases lt_trichotomy n₁ n₂ with hlt | hne | hgt
    · have hsub : (circleRot α)^[n₂ - n₁] x₂ = x₁ := by
        have h := congrArg ((circleRotInv α)^[n₁]) heq
        rw [circleRotInv_iterate_circleRot_iterate α n₁ (hS hx₁),
          show n₂ = n₁ + (n₂ - n₁) from (Nat.add_sub_cancel' hlt.le).symm,
          Function.iterate_add_apply, circleRotInv_iterate_circleRot_iterate α n₁
            (circleRot_iterate_mem_Ico α _ (hS hx₂))] at h
        exact h.symm
      have hle : n₂ ≤ n₂ - n₁ := Nat.sInf_le (s := { k | 1 ≤ k ∧ (circleRot α)^[k] x₂ ∈ S })
        ⟨by omega, hsub.symm ▸ hx₁⟩
      omega
    · rw [← circleRotInv_iterate_circleRot_iterate α n₁ (hS hx₁), heq, ← hne,
        circleRotInv_iterate_circleRot_iterate α n₁ (hS hx₂)]
    · have hsub : (circleRot α)^[n₁ - n₂] x₁ = x₂ := by
        have h := congrArg ((circleRotInv α)^[n₂]) heq
        rw [circleRotInv_iterate_circleRot_iterate α n₂ (hS hx₂),
          show n₁ = n₂ + (n₁ - n₂) from (Nat.add_sub_cancel' hgt.le).symm,
          Function.iterate_add_apply, circleRotInv_iterate_circleRot_iterate α n₂
            (circleRot_iterate_mem_Ico α _ (hS hx₁))] at h
        exact h
      have hle : n₁ ≤ n₁ - n₂ := Nat.sInf_le (s := { k | 1 ≤ k ∧ (circleRot α)^[k] x₁ ∈ S })
        ⟨by omega, hsub ▸ hx₂⟩
      omega
  · have hyI := hS hy; have hk := hinv y hyI
    let k := firstReturnTime (circleRotInv α) S y
    let x := (circleRotInv α)^[k] y
    have hxS : x ∈ S := hk.2.2
    have hkx : (circleRot α)^[k] x = y := circleRot_iterate_circleRotInv_iterate α k hyI
    have hmin : ∀ j, 1 ≤ j → j < k → (circleRot α)^[j] x ∉ S := fun j hj1 hjk hmem ↦ by
      have hj_eq : (circleRot α)^[j] x = (circleRotInv α)^[k - j] y := by
        dsimp only [x]
        conv_lhs => rw [show k = j + (k - j) from (Nat.add_sub_cancel' hjk.le).symm]
        rw [Function.iterate_add_apply, circleRot_iterate_circleRotInv_iterate α j
          (circleRotInv_iterate_mem_Ico α _ hyI)]
      have hle : k ≤ k - j := Nat.sInf_le (s := { m | 1 ≤ m ∧ (circleRotInv α)^[m] y ∈ S })
        ⟨by omega, hj_eq ▸ hmem⟩
      omega
    have hfr : firstReturnTime (circleRot α) S x = k := by
      refine le_antisymm (Nat.sInf_le ⟨hk.1, hkx.symm ▸ hy⟩) ?_
      by_contra! hlt
      have hs := Nat.sInf_mem (⟨k, hk.1, hkx.symm ▸ hy⟩ :
        { m | 1 ≤ m ∧ (circleRot α)^[m] x ∈ S }.Nonempty)
      exact hmin _ hs.1 hlt hs.2
    exact ⟨x, hxS, by rw [inducedMap_def, hfr, hkx]⟩

/-- Uniform hitting time and exact bijectivity of `inducedMap (circleRot α) S` for any `S ⊆ [0, 1)`
with nonempty interior. -/
theorem circleRot_uniform_hitting_of_interior_nonempty {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    {S : Set ℝ} (hS : S ⊆ Ico 0 1) (hne : (interior S).Nonempty) :
    ∃ N_star : ℕ, 1 ≤ N_star ∧
      (∀ x ∈ Ico (0 : ℝ) 1,
        1 ≤ firstReturnTime (circleRot α) S x ∧
        firstReturnTime (circleRot α) S x ≤ N_star ∧
        (circleRot α)^[firstReturnTime (circleRot α) S x] x ∈ S) ∧
      BijOn (inducedMap (circleRot α) S) S S := by
  obtain ⟨u, v, huv, h01, hIoo⟩ := exists_Ioo_of_interior_nonempty hS hne
  exact circleRot_uniform_hitting_of_Ioo hα0 hα hS huv h01 hIoo

/-- Exact pairwise-disjoint skyscraper partition (`eq6.7`) of `[0, 1)` with zero exceptional points
under uniform return bound `N_star`. -/
theorem circleRot_eq6_7_exact {α : ℝ} {S : Set ℝ} (hS : S ⊆ Ico 0 1) {N_star : ℕ}
    (hfwd : ∀ x ∈ Ico (0 : ℝ) 1,
      1 ≤ firstReturnTime (circleRot α) S x ∧
      firstReturnTime (circleRot α) S x ≤ N_star ∧
      (circleRot α)^[firstReturnTime (circleRot α) S x] x ∈ S)
    (hsurj : SurjOn (inducedMap (circleRot α) S) S S) :
    (⋃ n ∈ Finset.Icc 1 N_star, ⋃ k ∈ Finset.Icc 1 n,
        (circleRot α)^[k] '' { x ∈ S | firstReturnTime (circleRot α) S x = n }) = Ico 0 1 ∧
      ∀ n₁ k₁ x₁ n₂ k₂ x₂,
        x₁ ∈ S → firstReturnTime (circleRot α) S x₁ = n₁ → 1 ≤ k₁ → k₁ ≤ n₁ →
        x₂ ∈ S → firstReturnTime (circleRot α) S x₂ = n₂ → 1 ≤ k₂ → k₂ ≤ n₂ →
        (circleRot α)^[k₁] x₁ = (circleRot α)^[k₂] x₂ →
        k₁ = k₂ ∧ x₁ = x₂ := by
  have hdisj : ∀ n₁ k₁ x₁ n₂ k₂ x₂,
      x₁ ∈ S → firstReturnTime (circleRot α) S x₁ = n₁ → 1 ≤ k₁ → k₁ ≤ n₁ →
      x₂ ∈ S → firstReturnTime (circleRot α) S x₂ = n₂ → 1 ≤ k₂ → k₂ ≤ n₂ →
      (circleRot α)^[k₁] x₁ = (circleRot α)^[k₂] x₂ →
      k₁ = k₂ ∧ x₁ = x₂ := by
    intro n₁ k₁ x₁ n₂ k₂ x₂ hx₁ hn₁ hk₁1 hk₁n hx₂ hn₂ hk₂1 hk₂n heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hsub : (circleRot α)^[k₂ - k₁] x₂ = x₁ := by
        have h := congrArg ((circleRotInv α)^[k₁]) heq
        rw [circleRotInv_iterate_circleRot_iterate α k₁ (hS hx₁),
          show k₂ = k₁ + (k₂ - k₁) from (Nat.add_sub_cancel' hlt.le).symm,
          Function.iterate_add_apply, circleRotInv_iterate_circleRot_iterate α k₁
            (circleRot_iterate_mem_Ico α _ (hS hx₂))] at h
        exact h.symm
      have hle : n₂ ≤ k₂ - k₁ := hn₂ ▸ Nat.sInf_le
        (s := { m | 1 ≤ m ∧ (circleRot α)^[m] x₂ ∈ S }) ⟨by omega, hsub.symm ▸ hx₁⟩
      omega
    · exact ⟨rfl, circleRot_iterate_injOn_Ico α k₁ (hS hx₁) (hS hx₂) heq⟩
    · have hsub : (circleRot α)^[k₁ - k₂] x₁ = x₂ := by
        have h := congrArg ((circleRotInv α)^[k₂]) heq
        rw [circleRotInv_iterate_circleRot_iterate α k₂ (hS hx₂),
          show k₁ = k₂ + (k₁ - k₂) from (Nat.add_sub_cancel' hgt.le).symm,
          Function.iterate_add_apply, circleRotInv_iterate_circleRot_iterate α k₂
            (circleRot_iterate_mem_Ico α _ (hS hx₁))] at h
        exact h
      have hle : n₁ ≤ k₁ - k₂ := hn₁ ▸ Nat.sInf_le
        (s := { m | 1 ≤ m ∧ (circleRot α)^[m] x₁ ∈ S }) ⟨by omega, hsub ▸ hx₂⟩
      omega
  refine ⟨Subset.antisymm ?_ ?_, hdisj⟩
  · refine iUnion₂_subset fun _ _ ↦ iUnion₂_subset fun k _ _ ⟨x, hx, hkx⟩ ↦
      hkx ▸ circleRot_iterate_mem_Ico α k (hS hx.1)
  · intro z hz
    let m := firstReturnTime (circleRot α) S z
    have hm := hfwd z hz
    let y := (circleRot α)^[m] z
    have hyS : y ∈ S := hm.2.2
    obtain ⟨x, hxS, hxy⟩ := hsurj hyS
    let n := firstReturnTime (circleRot α) S x
    have hn := hfwd x (hS hxS)
    change (circleRot α)^[n] x = y at hxy
    have hlt_or : m ≤ n := by
      by_contra! hnm
      have hback : (circleRot α)^[n] x = (circleRot α)^[m] z := hxy
      have hsub : (circleRot α)^[m - n] z = x := by
        have h := congrArg ((circleRotInv α)^[n]) hback
        rw [circleRotInv_iterate_circleRot_iterate α n (hS hxS),
          show m = n + (m - n) from (Nat.add_sub_cancel' hnm.le).symm,
          Function.iterate_add_apply, circleRotInv_iterate_circleRot_iterate α n
            (circleRot_iterate_mem_Ico α _ hz)] at h
        exact h.symm
      have hle : m ≤ m - n := Nat.sInf_le (s := { k | 1 ≤ k ∧ (circleRot α)^[k] z ∈ S })
        ⟨by omega, hsub.symm ▸ hxS⟩
      omega
    have hz_eq : (circleRot α)^[n - m] x = z := by
      have h := congrArg ((circleRotInv α)^[m]) hxy
      rw [show n = m + (n - m) from (Nat.add_sub_cancel' hlt_or).symm,
        Function.iterate_add_apply,
        circleRotInv_iterate_circleRot_iterate α m (circleRot_iterate_mem_Ico α _ (hS hxS)),
        circleRotInv_iterate_circleRot_iterate α m hz] at h
      exact h
    by_cases hmn : m = n
    · have hx_eq_z : x = z := by simpa [hmn] using hz_eq
      have hzS : z ∈ S := hx_eq_z ▸ hxS
      obtain ⟨w, hwS, hwz⟩ := hsurj hzS
      let n₀ := firstReturnTime (circleRot α) S w
      have hn₀ := hfwd w (hS hwS)
      exact mem_iUnion₂.mpr ⟨n₀, Finset.mem_Icc.mpr ⟨hn₀.1, hn₀.2.1⟩,
        mem_iUnion₂.mpr ⟨n₀, Finset.mem_Icc.mpr ⟨hn₀.1, le_rfl⟩, w, ⟨hwS, rfl⟩, hwz⟩⟩
    · refine mem_iUnion₂.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn.1, hn.2.1⟩,
        mem_iUnion₂.mpr ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, x, ⟨hxS, rfl⟩, hz_eq⟩⟩

lemma returnLevelSet_circleRot_isFiniteIntervalUnion {α : ℝ} {S : Set ℝ}
    (hS : IsFiniteIntervalUnion S) (n : ℕ) :
    IsFiniteIntervalUnion (returnLevelSet (circleRot α) S n) := by
  cases n with
  | zero =>
    rw [show returnLevelSet (circleRot α) S 0 = ∅ from by ext; simp [mem_returnLevelSet_iff]]
    exact IsFiniteIntervalUnion.empty
  | succ k =>
    have hpiece (m : ℕ) : IsFiniteIntervalUnion (S ∩ (circleRot α)^[m] ⁻¹' S) := by
      rw [show S ∩ (circleRot α)^[m] ⁻¹' S =
          S ∩ ((fun y : ℝ ↦ Int.fract (y + (m : ℝ) * α)) ⁻¹' S ∩ Ico 0 1) from by
        ext y; simp only [mem_inter_iff, mem_preimage]
        refine ⟨fun ⟨hyS, hmy⟩ ↦ ⟨hyS, ?_, hS.subset_Ico hyS⟩, fun ⟨hyS, hmy, _⟩ ↦ ⟨hyS, ?_⟩⟩
        · rwa [← circleRot_iterate_eq_fract α m (hS.subset_Ico hyS)]
        · rwa [circleRot_iterate_eq_fract α m (hS.subset_Ico hyS)]]
      exact hS.inter (preimage_fract_add_isFiniteIntervalUnion hS)
    have hset : returnLevelSet (circleRot α) S (k + 1) =
        (S ∩ (circleRot α)^[k + 1] ⁻¹' S) \
          ⋃ m ∈ Finset.Ico 1 (k + 1), (S ∩ (circleRot α)^[m] ⁻¹' S) := by
      ext y
      simp only [mem_returnLevelSet_iff, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_iUnion,
        Finset.mem_Ico, not_exists, not_and]
      exact ⟨fun ⟨_, h1, h2, hno⟩ ↦ ⟨⟨h1, h2⟩, fun m hm _ ↦ hno m hm.1 hm.2⟩,
        fun ⟨⟨h1, h2⟩, hno⟩ ↦ ⟨Nat.succ_pos k, h1, h2, fun m hm1 hmk hm ↦ hno m ⟨hm1, hmk⟩ h1 hm⟩⟩
    rw [hset]
    exact (hpiece (k + 1)).sdiff (IsFiniteIntervalUnion.biUnion_finset (Finset.Ico 1 (k + 1))
      fun m _ ↦ hpiece m)

end CircleRotUniformReturn

end DiscreteSheetMapAndCircleRot

end Papers.arxiv_2404_00078
