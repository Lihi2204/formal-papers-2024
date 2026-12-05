module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.AnalyticPerturbation
public import Papers.arxiv_2409_01651.RationalRealCircle
public import Papers.arxiv_2409_01651.SimpleDessinBound
public import Papers.arxiv_2409_01651.SimpleDessinReduction

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values

/-!
# Dessin Extraction and Odd-Rational Root Bound on `]0, 1[`

Packages the connected planar component `Φ.realComponentRG (Φ.srcEastDart 0)` of any
`Φ : RealHolomorphicCover` as a `CombinatorialDessin.{0}`, constructs the open unit interval
`(0, 1)` inside its real circle, and combines Lemma 3.3 (`exists_simpleWrt_of_dvd_special_degrees`)
and Proposition 4.3 (`card_rVertices_add_one_le_card_specialVertices_of_odd`) to prove the
odd-rational bound `# {x ∈ ]0, 1[ | x^(a/m) (1-x)^(b/m) P(x) - Q(x) = 0} ≤ deg P + deg Q + 2`
(`arXiv:2409.01651v1`, Section 3–4), under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Complex Equiv Equiv.Perm Filter Finset Function Metric Polynomial TauCeti
open TauCeti.RiemannSurface
open scoped OnePoint

private def sphereLabel (w : OnePoint ℂ) : Option DessinLabel := by
  classical
  exact if w = ((0 : ℂ) : OnePoint ℂ) then Option.some DessinLabel.p
  else if w = ∞ then Option.some DessinLabel.q
  else if w = ((1 : ℂ) : OnePoint ℂ) then Option.some DessinLabel.r
  else none

private theorem sphereLabel_zero : sphereLabel ((0 : ℂ) : OnePoint ℂ) = some .p := by
  classical simp [sphereLabel]

private theorem sphereLabel_infty : sphereLabel ∞ = some .q := by
  classical simp [sphereLabel]

private theorem sphereLabel_one : sphereLabel ((1 : ℂ) : OnePoint ℂ) = some .r := by
  classical
  have h10 : ((1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) :=
    fun h ↦ one_ne_zero (OnePoint.coe_injective h)
  simp [sphereLabel, h10]

private theorem sphereLabel_eq_some_p_iff (w : OnePoint ℂ) :
    sphereLabel w = some .p ↔ w = ((0 : ℂ) : OnePoint ℂ) := by
  classical
  dsimp only [sphereLabel]; split_ifs with h0 hinf h1
  · exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
  · exact ⟨(by intro h; cases h), fun h ↦ absurd h h0⟩
  · exact ⟨(by intro h; cases h), fun h ↦ absurd h h0⟩
  · exact ⟨(by intro h; cases h), fun h ↦ absurd h h0⟩

private theorem sphereLabel_eq_some_q_iff (w : OnePoint ℂ) :
    sphereLabel w = some .q ↔ w = ∞ := by
  classical
  dsimp only [sphereLabel]; split_ifs with h0 hinf h1
  · exact ⟨(by intro h; cases h), fun h ↦ absurd (h0.symm.trans h) (OnePoint.coe_ne_infty 0)⟩
  · exact ⟨fun _ ↦ hinf, fun _ ↦ rfl⟩
  · exact ⟨(by intro h; cases h), fun h ↦ absurd h hinf⟩
  · exact ⟨(by intro h; cases h), fun h ↦ absurd h hinf⟩

private theorem sphereLabel_eq_some_r_iff (w : OnePoint ℂ) :
    sphereLabel w = some .r ↔ w = ((1 : ℂ) : OnePoint ℂ) := by
  classical
  dsimp only [sphereLabel]; split_ifs with h0 hinf h1
  · exact ⟨(by intro h; cases h),
      fun h ↦ absurd (OnePoint.coe_injective (h.symm.trans h0)) one_ne_zero⟩
  · exact ⟨(by intro h; cases h),
      fun h ↦ absurd h.symm (by rw [hinf]; exact OnePoint.coe_ne_infty 1)⟩
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨(by intro h; cases h), fun h ↦ absurd h h1⟩

private theorem sphereLabel_conjProj (w : OnePoint ℂ) :
    sphereLabel (RealDessin.conjProj w) = sphereLabel w := by
  classical
  have hinj : Function.Injective RealDessin.conjProj := fun a b h ↦ by
    have := congrArg RealDessin.conjProj h
    simpa using this
  have h0 : RealDessin.conjProj w = ((0 : ℂ) : OnePoint ℂ) ↔ w = ((0 : ℂ) : OnePoint ℂ) := by
    have hc : RealDessin.conjProj ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      simp [RealDessin.conjProj_coe]
    simpa only [hc] using hinj.eq_iff (a := w) (b := ((0 : ℂ) : OnePoint ℂ))
  have hinf : RealDessin.conjProj w = ∞ ↔ w = ∞ := by
    simpa only [RealDessin.conjProj_infty] using hinj.eq_iff (a := w) (b := (∞ : OnePoint ℂ))
  have h1 : RealDessin.conjProj w = ((1 : ℂ) : OnePoint ℂ) ↔ w = ((1 : ℂ) : OnePoint ℂ) := by
    have hc : RealDessin.conjProj ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
      simp [RealDessin.conjProj_coe]
    simpa only [hc] using hinj.eq_iff (a := w) (b := ((1 : ℂ) : OnePoint ℂ))
  simp only [sphereLabel, h0, hinf, h1]

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

/-! ### 1. Vertex Target Projection, Labels, and Segment Types on `realComponentRG` -/

/-- Canonical injection from vertices of `Φ.realComponentRG (Φ.srcEastDart 0)` to `OnePoint ℂ`. -/
def vertexProj (v : (Φ.realComponentRG (Φ.srcEastDart 0)).Vertex) : OnePoint ℂ :=
  Quotient.lift
    (fun d : (Φ.realComponentRG (Φ.srcEastDart 0)).D ↦
      Φ.vertexTarget (Φ.slitSphereRG.vertexOf d.1.1))
    (fun d₁ d₂ h ↦ by
      have hv : (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf d₁ =
          (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf d₂ :=
        (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf_eq_vertexOf_iff.mpr h
      rw [Φ.realComponentRG_vertexOf_eq_iff] at hv
      exact congrArg Φ.vertexTarget hv)
    v

@[simp] theorem vertexProj_vertexOf (d : (Φ.realComponentRG (Φ.srcEastDart 0)).D) :
    Φ.vertexProj ((Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf d) =
      Φ.vertexTarget (Φ.slitSphereRG.vertexOf d.1.1) := by
  dsimp only [vertexProj]
  rfl

theorem vertexProj_injective : Function.Injective Φ.vertexProj := by
  intro v₁ v₂ h
  obtain ⟨d₁, rfl⟩ := (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf_surjective v₁
  obtain ⟨d₂, rfl⟩ := (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf_surjective v₂
  rw [vertexProj_vertexOf, vertexProj_vertexOf] at h
  exact (Φ.realComponentRG_vertexOf_eq_iff d₁ d₂).mpr (Φ.vertexTarget_injective h)

theorem vertexProj_conjD (d : (Φ.realComponentRG (Φ.srcEastDart 0)).D) :
    Φ.vertexProj ((Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf
        (Φ.realComponentConjD (Φ.slitConjD_srcEastDart 0) d)) =
      RealDessin.conjProj
        (Φ.vertexProj ((Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf d)) :=
  Φ.vertexTarget_slitConjD_of_isRealDart d.1.2

private def targetPerimEdgeType : TargetPerim Φ → ZMod 3
  | .real j => if j.1 ≤ Φ.zeroIdx.1 then 0 else if j.1 ≤ Φ.oneIdx.1 then 2 else 1
  | _ => 1

private theorem targetPerimEdgeType_real_zero : Φ.targetPerimEdgeType (.real 0) = 0 := by
  simp [targetPerimEdgeType]

private theorem targetPerimEdgeType_real_last :
    Φ.targetPerimEdgeType (.real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) = 1 := by
  have h0 : ¬ Φ.numRealVals ≤ Φ.zeroIdx.1 := by have := Φ.zeroIdx.2; omega
  have h1 : ¬ Φ.numRealVals ≤ Φ.oneIdx.1 := by have := Φ.oneIdx.2; omega
  simp [targetPerimEdgeType, h0, h1]

private theorem targetPerimEdgeType_real_succ_zeroIdx :
    Φ.targetPerimEdgeType
      (.real ⟨Φ.zeroIdx.1 + 1, Nat.add_lt_add_right Φ.zeroIdx.2 1⟩) = 2 := by
  have h0 : ¬ (Φ.zeroIdx.1 + 1 ≤ Φ.zeroIdx.1) := by omega
  have h1 : Φ.zeroIdx.1 + 1 ≤ Φ.oneIdx.1 := Φ.zeroIdx_lt_oneIdx
  simp [targetPerimEdgeType, h0, h1]

private theorem targetPerimEdgeType_real_zeroIdx :
    Φ.targetPerimEdgeType (.real ⟨Φ.zeroIdx.1, Nat.lt_succ_of_lt Φ.zeroIdx.2⟩) = 0 := by
  simp [targetPerimEdgeType]

private theorem targetPerimEdgeType_real_oneIdx :
    Φ.targetPerimEdgeType (.real ⟨Φ.oneIdx.1, Nat.lt_succ_of_lt Φ.oneIdx.2⟩) = 2 := by
  have h0 : ¬ (Φ.oneIdx.1 ≤ Φ.zeroIdx.1) := not_le.mpr Φ.zeroIdx_lt_oneIdx
  simp [targetPerimEdgeType, h0]

private theorem targetPerimEdgeType_real_succ_oneIdx :
    Φ.targetPerimEdgeType
      (.real ⟨Φ.oneIdx.1 + 1, Nat.add_lt_add_right Φ.oneIdx.2 1⟩) = 1 := by
  have h0 : ¬ (Φ.oneIdx.1 + 1 ≤ Φ.zeroIdx.1) := by
    have := Φ.zeroIdx_lt_oneIdx; exact not_le.mpr (by omega)
  have h1 : ¬ (Φ.oneIdx.1 + 1 ≤ Φ.oneIdx.1) := by omega
  simp [targetPerimEdgeType, h0, h1]

private theorem targetPerimEdgeType_real_eq_succ {m : Fin Φ.numRealVals}
    (hm0 : m ≠ Φ.zeroIdx) (hm1 : m ≠ Φ.oneIdx) :
    Φ.targetPerimEdgeType (.real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩) =
      Φ.targetPerimEdgeType (.real ⟨m.1, Nat.lt_succ_of_lt m.2⟩) := by
  have hne0 : m.1 ≠ Φ.zeroIdx.1 := fun h ↦ hm0 (Fin.ext h)
  have hne1 : m.1 ≠ Φ.oneIdx.1 := fun h ↦ hm1 (Fin.ext h)
  have hle0 : (m.1 + 1 ≤ Φ.zeroIdx.1) ↔ (m.1 ≤ Φ.zeroIdx.1) := by omega
  have hle1 : (m.1 + 1 ≤ Φ.oneIdx.1) ↔ (m.1 ≤ Φ.oneIdx.1) := by omega
  simp [targetPerimEdgeType, hle0, hle1]

private theorem realFullRG_facePerm_real_true_lt (s : Φ.Sheet) {j : Fin (Φ.numRealVals + 1)}
    (hj : j.1 < Φ.numRealVals) :
    ((realFullRG Φ).facePerm ⟨((true, s, .real j) : Φ.slitSphereRG.D), rfl⟩).1 =
      ((true, s, .real ⟨j.1 + 1, Nat.add_lt_add_right hj 1⟩) : Φ.slitSphereRG.D) := by
  let d₀ : Φ.slitSphereRG.D := (true, s, .real j)
  let x : (realFullRG Φ).D := ⟨d₀, rfl⟩
  change ((realFullRG Φ).facePerm x).1 = _
  rw [(realFullRG Φ).facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
  change ((Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true)⁻¹
    ((realFullRG Φ).edgeRev x)).1 = _
  rw [Equiv.Perm.inv_firstReturn]
  let y : {d : Φ.slitSphereRG.D // Φ.isRealDart d = true} := (realFullRG Φ).edgeRev x
  change ((Φ.slitSphereRG.rot⁻¹.firstReturn fun d ↦ Φ.isRealDart d = true) y).1 = _
  have h1 : Φ.slitSphereRG.rot⁻¹ = Φ.slitSphereRG.facePerm * Φ.slitSphereRG.edgeRev := by
    rw [Φ.slitSphereRG.facePerm_eq_rot_inv_mul_edgeRev, mul_assoc,
      Φ.slitSphereRG.edgeRev_mul_self, mul_one]
  have hr : Φ.isRealDart (Φ.slitSphereRG.rot⁻¹ y.1) = true := by
    rw [h1, Perm.mul_apply]
    change Φ.isRealDart (Φ.slitSphereRG.facePerm
      (Φ.slitSphereRG.edgeRev (Φ.slitSphereRG.edgeRev d₀))) = true
    rw [Φ.slitSphereRG.edgeRev_apply_apply, Φ.slitSphereRG_facePerm_eq]
    change Φ.isRealDart ((true, s, Φ.targetNext (.real j)) : Φ.slitSphereRG.D) = true
    rw [Φ.targetNext_real_lt hj]; rfl
  rw [Equiv.Perm.firstReturn_apply_of_apply _ _ hr]
  change Φ.slitSphereRG.rot⁻¹ y.1 = _
  rw [h1, Perm.mul_apply]
  change Φ.slitSphereRG.facePerm (Φ.slitSphereRG.edgeRev (Φ.slitSphereRG.edgeRev d₀)) = _
  rw [Φ.slitSphereRG.edgeRev_apply_apply, Φ.slitSphereRG_facePerm_eq]
  change ((true, s, Φ.targetNext (.real j)) : Φ.slitSphereRG.D) = _
  rw [Φ.targetNext_real_lt hj]

private theorem realFullRG_facePerm_real_false_pos (s : Φ.Sheet) {j : Fin (Φ.numRealVals + 1)}
    (hj : 0 < j.1) :
    ((realFullRG Φ).facePerm ⟨((false, s, .real j) : Φ.slitSphereRG.D), rfl⟩).1 =
      ((false, s, .real ⟨j.1 - 1, by omega⟩) : Φ.slitSphereRG.D) := by
  let d₀ : Φ.slitSphereRG.D := (false, s, .real j)
  let x : (realFullRG Φ).D := ⟨d₀, rfl⟩
  change ((realFullRG Φ).facePerm x).1 = _
  rw [(realFullRG Φ).facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
  change ((Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true)⁻¹
    ((realFullRG Φ).edgeRev x)).1 = _
  rw [Equiv.Perm.inv_firstReturn]
  let y : {d : Φ.slitSphereRG.D // Φ.isRealDart d = true} := (realFullRG Φ).edgeRev x
  change ((Φ.slitSphereRG.rot⁻¹.firstReturn fun d ↦ Φ.isRealDart d = true) y).1 = _
  have h1 : Φ.slitSphereRG.rot⁻¹ = Φ.slitSphereRG.facePerm * Φ.slitSphereRG.edgeRev := by
    rw [Φ.slitSphereRG.facePerm_eq_rot_inv_mul_edgeRev, mul_assoc,
      Φ.slitSphereRG.edgeRev_mul_self, mul_one]
  have hr : Φ.isRealDart (Φ.slitSphereRG.rot⁻¹ y.1) = true := by
    rw [h1, Perm.mul_apply]
    change Φ.isRealDart (Φ.slitSphereRG.facePerm
      (Φ.slitSphereRG.edgeRev (Φ.slitSphereRG.edgeRev d₀))) = true
    rw [Φ.slitSphereRG.edgeRev_apply_apply, Φ.slitSphereRG_facePerm_eq]
    change Φ.isRealDart ((false, s, Φ.targetNext⁻¹ (.real j)) : Φ.slitSphereRG.D) = true
    rw [Φ.targetNext_inv_real_pos hj]; rfl
  rw [Equiv.Perm.firstReturn_apply_of_apply _ _ hr]
  change Φ.slitSphereRG.rot⁻¹ y.1 = _
  rw [h1, Perm.mul_apply]
  change Φ.slitSphereRG.facePerm (Φ.slitSphereRG.edgeRev (Φ.slitSphereRG.edgeRev d₀)) = _
  rw [Φ.slitSphereRG.edgeRev_apply_apply, Φ.slitSphereRG_facePerm_eq]
  change ((false, s, Φ.targetNext⁻¹ (.real j)) : Φ.slitSphereRG.D) = _
  rw [Φ.targetNext_inv_real_pos hj]

/-! ### 2. `CombinatorialDessin` Instance and Real Unit Interval -/

/-- Combinatorial real dessin attached to the connected component of `Φ.srcEastDart 0` inside
`realFullRG Φ`. -/
def realComponentDessin : CombinatorialDessin.{0} where
  G := Φ.realComponentRG (Φ.srcEastDart 0)
  isPlanar := Φ.isPlanar_realComponentRG (Φ.srcEastDart 0)
  conjD := Φ.realComponentConjD (Φ.slitConjD_srcEastDart 0)
  conjD_involutive := Φ.realComponentConjD_involutive (Φ.slitConjD_srcEastDart 0)
  conjD_edgeRev := Φ.realComponentConjD_edgeRev (Φ.slitConjD_srcEastDart 0)
  conjD_rot := Φ.realComponentConjD_rot (Φ.slitConjD_srcEastDart 0)
  inUpper d := Φ.slitInUpper d.1.1
  inUpper_facePerm := Φ.realComponentRG_inUpper_facePerm
  inUpper_edgeRev_conjD d := Φ.slitInUpper_edgeRev_conjD d.1.1
  real_dart_iff d := by
    have hconj : Φ.realComponentConjD (Φ.slitConjD_srcEastDart 0) d = d ↔
        Φ.slitConjD d.1.1 = d.1.1 :=
      ⟨fun h ↦ congrArg (fun z : (Φ.realComponentRG (Φ.srcEastDart 0)).D ↦ z.1.1) h,
        fun h ↦ Subtype.ext (Subtype.ext h)⟩
    exact hconj.trans (Φ.slitRealDart_iff d.1.1)
  realEast_nonempty := ⟨Φ.liftSrcEastDart 0,
    Subtype.ext (Subtype.ext (Φ.slitConjD_srcEastDart 0)), Φ.slitInUpper_srcEastDart 0⟩
  realCircle d₁ d₂ hconj₁ hup₁ hconj₂ hup₂ := by
    obtain ⟨r₁, hr₁, _⟩ := Φ.eq_srcEastDart_of_slitConjD_of_slitInUpper d₁.1
      (congrArg (fun z : (Φ.realComponentRG (Φ.srcEastDart 0)).D ↦ z.1.1) hconj₁) hup₁
    obtain ⟨r₂, hr₂, _⟩ := Φ.eq_srcEastDart_of_slitConjD_of_slitInUpper d₂.1
      (congrArg (fun z : (Φ.realComponentRG (Φ.srcEastDart 0)).D ↦ z.1.1) hconj₂) hup₂
    obtain rfl : d₁ = Φ.liftSrcEastDart r₁ := Subtype.ext hr₁
    obtain rfl : d₂ = Φ.liftSrcEastDart r₂ := Subtype.ext hr₂
    let Step := fun a b : (Φ.realComponentRG (Φ.srcEastDart 0)).D ↦
      Φ.realComponentConjD (Φ.slitConjD_srcEastDart 0) a = a ∧
      Φ.slitInUpper a.1.1 = true ∧
      Φ.realComponentConjD (Φ.slitConjD_srcEastDart 0) b = b ∧
      Φ.slitInUpper b.1.1 = true ∧
      (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf
        ((Φ.realComponentRG (Φ.srcEastDart 0)).edgeRev a) =
        (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf b
    have hstep_succ (k : Fin Φ.numSrcCrits) :
        Step (Φ.liftSrcEastDart ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
          (Φ.liftSrcEastDart ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩) :=
      ⟨Subtype.ext (Subtype.ext (Φ.slitConjD_srcEastDart _)), Φ.slitInUpper_srcEastDart _,
        Subtype.ext (Subtype.ext (Φ.slitConjD_srcEastDart _)), Φ.slitInUpper_srcEastDart _,
        (Φ.realComponentRG_vertexOf_eq_iff _ _).mpr
          (Φ.slitSphereRG_vertexOf_edgeRev_srcEastDart_succ k)⟩
    have hstep_last : Step (Φ.liftSrcEastDart ⟨Φ.numSrcCrits, Nat.lt_add_one _⟩)
        (Φ.liftSrcEastDart 0) :=
      ⟨Subtype.ext (Subtype.ext (Φ.slitConjD_srcEastDart _)), Φ.slitInUpper_srcEastDart _,
        Subtype.ext (Subtype.ext (Φ.slitConjD_srcEastDart _)), Φ.slitInUpper_srcEastDart _,
        (Φ.realComponentRG_vertexOf_eq_iff _ _).mpr
          Φ.slitSphereRG_vertexOf_edgeRev_srcEastDart_last⟩
    have hfrom0 (m : ℕ) (hm : m < Φ.numSrcCrits + 1) :
        Relation.ReflTransGen Step (Φ.liftSrcEastDart 0) (Φ.liftSrcEastDart ⟨m, hm⟩) := by
      induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih => exact (ih (by omega)).tail (hstep_succ ⟨m, by omega⟩)
    have htolast (m : ℕ) (hm : m < Φ.numSrcCrits + 1) :
        Relation.ReflTransGen Step (Φ.liftSrcEastDart ⟨m, hm⟩)
          (Φ.liftSrcEastDart ⟨Φ.numSrcCrits, Nat.lt_add_one _⟩) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ Φ.numSrcCrits)
      induction d generalizing m with
      | zero =>
        obtain rfl : m = Φ.numSrcCrits := by omega
        exact Relation.ReflTransGen.refl
      | succ d ih =>
        have hlt : m < Φ.numSrcCrits := by omega
        exact Relation.ReflTransGen.head (hstep_succ ⟨m, hlt⟩)
          (ih (m + 1) (by omega) (by omega))
    exact ((htolast r₁.1 r₁.2).tail hstep_last).trans (hfrom0 r₂.1 r₂.2)
  isFwd d := !(d.1.1).1
  faceConsistent_isFwd :=
    ⟨Φ.realComponentRG_isFwd_edgeRev, Φ.realComponentRG_isFwd_facePerm⟩
  conjD_isFwd := Φ.realComponentRG_isFwd_conjD (Φ.slitConjD_srcEastDart 0)
  label v := sphereLabel (Φ.map (Φ.vertexProj v))
  conjD_label d := by
    rw [vertexProj_conjD, Φ.map_conjProj, sphereLabel_conjProj]
  edgeType d := Φ.targetPerimEdgeType d.1.1.2.2
  edgeType_edgeRev d := by
    have hreal := d.1.2
    obtain ⟨j, hj⟩ := (Φ.isRealDart_eq_true_iff d.1.1).mp hreal
    rcases hd : d.1.1 with ⟨b, s, t⟩
    rw [hd] at hj; dsimp only at hj; subst hj
    have hev : ((Φ.realComponentRG (Φ.srcEastDart 0)).edgeRev d).1.1 =
        ((!b, Φ.realGluePerm j s, .real j) : Φ.slitSphereRG.D) := by
      change Φ.slitEdgeRev d.1.1 = _; rw [hd]; rfl
    rw [hev]
  edgeType_conjD d := by
    obtain ⟨j, hj⟩ := (Φ.isRealDart_eq_true_iff d.1.1).mp d.1.2
    rcases hd : d.1.1 with ⟨b, s, t⟩
    rw [hd] at hj; dsimp only at hj; subst hj
    have hcd : (Φ.realComponentConjD (Φ.slitConjD_srcEastDart 0) d).1.1 =
        ((b, Φ.realGluePerm j s, .real j) : Φ.slitSphereRG.D) := by
      change Φ.slitConjD d.1.1 = _; rw [hd]; cases b <;> rfl
    rw [hcd]
  edgeType_label d L hL := by
    obtain ⟨j, hj⟩ := (Φ.isRealDart_eq_true_iff d.1.1).mp d.1.2
    rcases hd : d.1.1 with ⟨b, s, t⟩
    rw [hd] at hj; dsimp only at hj; subst hj
    have hv : Φ.vertexProj ((Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf d) =
        Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((b, s, .real j) : Φ.slitSphereRG.D)) := by
      rw [vertexProj_vertexOf, hd]
    cases b with
    | true =>
      by_cases h0 : j.1 = 0
      · have hm := (Φ.map_vertexTarget_realDart_true s j).1 h0
        rw [hv, hm, sphereLabel_infty] at hL
        obtain rfl := Option.some.inj hL.symm
        obtain rfl : j = 0 := Fin.ext h0
        simp only [Bool.not_true, DessinLabel.outEdgeType_q_false]
        exact targetPerimEdgeType_real_zero Φ
      · let m : Fin Φ.numRealVals := ⟨j.1 - 1, by omega⟩
        have hm_eq : j.1 = m.1 + 1 := by dsimp [m]; omega
        have hm := (Φ.map_vertexTarget_realDart_true s j).2 m hm_eq
        rw [hv, hm] at hL
        have hne_inf : (((Φ.realVal m).1 : ℂ) : OnePoint ℂ) ≠ ∞ := OnePoint.coe_ne_infty _
        by_cases hm0 : (Φ.realVal m).1 = 0
        · have hm_z : m = Φ.zeroIdx :=
            Φ.realVal.injective (Subtype.ext (hm0.trans Φ.realVal_zeroIdx.symm))
          rw [hm0, Complex.ofReal_zero, sphereLabel_zero] at hL
          obtain rfl := Option.some.inj hL.symm
          have hj_eq : j = ⟨Φ.zeroIdx.1 + 1, Nat.add_lt_add_right Φ.zeroIdx.2 1⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hj_eq]; simp only [Bool.not_true, DessinLabel.outEdgeType_p_false]
          exact targetPerimEdgeType_real_succ_zeroIdx Φ
        · by_cases hm1 : (Φ.realVal m).1 = 1
          · have hm_o : m = Φ.oneIdx :=
              Φ.realVal.injective (Subtype.ext (hm1.trans Φ.realVal_oneIdx.symm))
            rw [hm1, Complex.ofReal_one, sphereLabel_one] at hL
            obtain rfl := Option.some.inj hL.symm
            have hj_eq : j = ⟨Φ.oneIdx.1 + 1, Nat.add_lt_add_right Φ.oneIdx.2 1⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hj_eq]; simp only [Bool.not_true, DessinLabel.outEdgeType_r_false]
            exact targetPerimEdgeType_real_succ_oneIdx Φ
          · have hcz :
                (((Φ.realVal m).1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := fun h ↦
              hm0 (by simpa using congrArg Complex.re (OnePoint.coe_injective h))
            have hco :
                (((Φ.realVal m).1 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := fun h ↦
              hm1 (by simpa using congrArg Complex.re (OnePoint.coe_injective h))
            classical simp [sphereLabel, hcz, hne_inf, hco] at hL
    | false =>
      by_cases hK : j.1 < Φ.numRealVals
      · let m : Fin Φ.numRealVals := ⟨j.1, hK⟩
        have hm := (Φ.map_vertexTarget_realDart_false s j).1 m rfl
        rw [hv, hm] at hL
        have hne_inf : (((Φ.realVal m).1 : ℂ) : OnePoint ℂ) ≠ ∞ := OnePoint.coe_ne_infty _
        by_cases hm0 : (Φ.realVal m).1 = 0
        · have hm_z : m = Φ.zeroIdx :=
            Φ.realVal.injective (Subtype.ext (hm0.trans Φ.realVal_zeroIdx.symm))
          rw [hm0, Complex.ofReal_zero, sphereLabel_zero] at hL
          obtain rfl := Option.some.inj hL.symm
          have hj_eq : j = ⟨Φ.zeroIdx.1, Nat.lt_succ_of_lt Φ.zeroIdx.2⟩ :=
            Fin.ext (by dsimp only; rw [← hm_z])
          rw [hj_eq]; simp only [Bool.not_false, DessinLabel.outEdgeType_p_true]
          exact targetPerimEdgeType_real_zeroIdx Φ
        · by_cases hm1 : (Φ.realVal m).1 = 1
          · have hm_o : m = Φ.oneIdx :=
              Φ.realVal.injective (Subtype.ext (hm1.trans Φ.realVal_oneIdx.symm))
            rw [hm1, Complex.ofReal_one, sphereLabel_one] at hL
            obtain rfl := Option.some.inj hL.symm
            have hj_eq : j = ⟨Φ.oneIdx.1, Nat.lt_succ_of_lt Φ.oneIdx.2⟩ :=
              Fin.ext (by dsimp only; rw [← hm_o])
            rw [hj_eq]; simp only [Bool.not_false, DessinLabel.outEdgeType_r_true]
            exact targetPerimEdgeType_real_oneIdx Φ
          · have hcz :
                (((Φ.realVal m).1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := fun h ↦
              hm0 (by simpa using congrArg Complex.re (OnePoint.coe_injective h))
            have hco :
                (((Φ.realVal m).1 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := fun h ↦
              hm1 (by simpa using congrArg Complex.re (OnePoint.coe_injective h))
            classical simp [sphereLabel, hcz, hne_inf, hco] at hL
      · have hj_eq : j.1 = Φ.numRealVals := by have := j.2; omega
        have hm := (Φ.map_vertexTarget_realDart_false s j).2 hj_eq
        rw [hv, hm, sphereLabel_infty] at hL
        obtain rfl := Option.some.inj hL.symm
        obtain rfl : j = ⟨Φ.numRealVals, Nat.lt_add_one _⟩ := Fin.ext hj_eq
        simp only [Bool.not_false, DessinLabel.outEdgeType_q_true]
        exact targetPerimEdgeType_real_last Φ
  edgeType_unlabeled d hnone := by
    obtain ⟨j, hj⟩ := (Φ.isRealDart_eq_true_iff d.1.1).mp d.1.2
    rcases hd : d.1.1 with ⟨b, s, t⟩
    rw [hd] at hj; dsimp only at hj; subst hj
    have hv : Φ.vertexProj ((Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf d) =
        Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((b, s, .real j) : Φ.slitSphereRG.D)) := by
      rw [vertexProj_vertexOf, hd]
    have hrot_eq : (((Φ.realComponentRG (Φ.srcEastDart 0)).rot d).1).1 =
        (Φ.slitSphereRG.rot.firstReturn (fun x ↦ Φ.isRealDart x = true) d.1).1 :=
      congrArg Subtype.val ((realFullRG Φ).restrict_rot_apply _ _ _ d)
    cases b with
    | true =>
      by_cases h0 : j.1 = 0
      · have hm := (Φ.map_vertexTarget_realDart_true s j).1 h0
        rw [hv, hm, sphereLabel_infty] at hnone; cases hnone
      · let m : Fin Φ.numRealVals := ⟨j.1 - 1, by omega⟩
        have hm_eq : j.1 = m.1 + 1 := by dsimp [m]; omega
        have hm := (Φ.map_vertexTarget_realDart_true s j).2 m hm_eq
        rw [hv, hm] at hnone
        have hm0 : m ≠ Φ.zeroIdx := fun heq ↦ by
          rw [heq, Φ.realVal_zeroIdx, Complex.ofReal_zero, sphereLabel_zero] at hnone; cases hnone
        have hm1 : m ≠ Φ.oneIdx := fun heq ↦ by
          rw [heq, Φ.realVal_oneIdx, Complex.ofReal_one, sphereLabel_one] at hnone; cases hnone
        have hsrot : Φ.slitSphereRG.rot d.1.1 =
            ((false, Φ.realGluePerm ⟨j.1 - 1, by omega⟩ s,
              .real ⟨j.1 - 1, by omega⟩) : Φ.slitSphereRG.D) := by
          rw [hd]; exact Φ.slitSphereRG_rot_real_true_pos s (Nat.pos_of_ne_zero h0)
        have hfr : (Φ.slitSphereRG.rot.firstReturn (fun x ↦ Φ.isRealDart x = true) d.1).1 =
            Φ.slitSphereRG.rot d.1.1 :=
          congrArg Subtype.val
            (Equiv.Perm.firstReturn_apply_of_apply _ _ (by rw [hsrot]; rfl))
        rw [hrot_eq, hfr, hsrot]
        have hm_idx : (⟨j.1 - 1, by omega⟩ : Fin (Φ.numRealVals + 1)) =
            ⟨m.1, Nat.lt_succ_of_lt m.2⟩ := Fin.ext rfl
        have hj_eq : j = ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩ := Fin.ext hm_eq
        change Φ.targetPerimEdgeType (.real ⟨j.1 - 1, _⟩) = Φ.targetPerimEdgeType (.real j)
        rw [hm_idx, hj_eq]
        exact (targetPerimEdgeType_real_eq_succ Φ hm0 hm1).symm
    | false =>
      by_cases hK : j.1 < Φ.numRealVals
      · let m : Fin Φ.numRealVals := ⟨j.1, hK⟩
        have hm := (Φ.map_vertexTarget_realDart_false s j).1 m rfl
        rw [hv, hm] at hnone
        have hm0 : m ≠ Φ.zeroIdx := fun heq ↦ by
          rw [heq, Φ.realVal_zeroIdx, Complex.ofReal_zero, sphereLabel_zero] at hnone; cases hnone
        have hm1 : m ≠ Φ.oneIdx := fun heq ↦ by
          rw [heq, Φ.realVal_oneIdx, Complex.ofReal_one, sphereLabel_one] at hnone; cases hnone
        have hsrot : Φ.slitSphereRG.rot d.1.1 =
            ((true, Φ.realGluePerm ⟨j.1 + 1, Nat.add_lt_add_right hK 1⟩ s,
              .real ⟨j.1 + 1, Nat.add_lt_add_right hK 1⟩) : Φ.slitSphereRG.D) := by
          rw [hd]; exact Φ.slitSphereRG_rot_real_false_lt s hK
        have hfr : (Φ.slitSphereRG.rot.firstReturn (fun x ↦ Φ.isRealDart x = true) d.1).1 =
            Φ.slitSphereRG.rot d.1.1 :=
          congrArg Subtype.val
            (Equiv.Perm.firstReturn_apply_of_apply _ _ (by rw [hsrot]; rfl))
        rw [hrot_eq, hfr, hsrot]
        have hm_idx : (⟨j.1 + 1, Nat.add_lt_add_right hK 1⟩ : Fin (Φ.numRealVals + 1)) =
            ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩ := rfl
        have hj_eq : j = ⟨m.1, Nat.lt_succ_of_lt m.2⟩ := rfl
        change Φ.targetPerimEdgeType (.real ⟨j.1 + 1, _⟩) = Φ.targetPerimEdgeType (.real j)
        rw [hm_idx, hj_eq]
        exact targetPerimEdgeType_real_eq_succ Φ hm0 hm1
      · have hj_eq : j.1 = Φ.numRealVals := by have := j.2; omega
        have hm := (Φ.map_vertexTarget_realDart_false s j).2 hj_eq
        rw [hv, hm, sphereLabel_infty] at hnone; cases hnone
  face_has_labeled f := by
    let G := Φ.realComponentRG (Φ.srcEastDart 0)
    obtain ⟨d₀, hd₀⟩ := G.faceOf_surjective f
    obtain ⟨j₀, hj₀⟩ := (Φ.isRealDart_eq_true_iff d₀.1.1).mp d₀.1.2
    rcases hd_eq : d₀.1.1 with ⟨b, s, t⟩
    rw [hd_eq] at hj₀; dsimp only at hj₀; subst hj₀
    have hfp_pow (n : ℕ) (x : G.D) : G.faceOf ((G.facePerm ^ n) x) = G.faceOf x :=
      (G.faceOf_eq_faceOf_iff).mpr ⟨-(n : ℤ), by simp [← zpow_natCast]⟩
    have hv_fp (x : G.D) : G.vertexOf (G.facePerm x) = G.vertexOf (G.edgeRev x) := by
      rw [G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
      simpa using (G.vertexOf_rot (G.rot⁻¹ (G.edgeRev x))).symm
    cases b with
    | true =>
      have hwalk : ∀ (k : ℕ) (x : G.D) (j : Fin (Φ.numRealVals + 1)),
          x.1.1 = ((true, s, .real j) : Φ.slitSphereRG.D) → k = Φ.numRealVals - j.1 →
          ((G.facePerm ^ k) x).1.1 =
            ((true, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) := by
        intro k; induction k with
        | zero =>
          intro x j hx hk
          have hj_eq : j = ⟨Φ.numRealVals, Nat.lt_add_one _⟩ :=
            Fin.ext (show j.1 = Φ.numRealVals by have := j.2; omega)
          rw [pow_zero, Perm.one_apply, hx, hj_eq]
        | succ k ih =>
          intro x j hx hk
          have hj_lt : j.1 < Φ.numRealVals := by omega
          have hstep : (G.facePerm x).1.1 = ((true, s,
              .real ⟨j.1 + 1, Nat.add_lt_add_right hj_lt 1⟩) : Φ.slitSphereRG.D) := by
            have h1 : (G.facePerm x).1 = (realFullRG Φ).facePerm x.1 :=
              (realFullRG Φ).restrict_facePerm_apply _ _ _ x
            have hx_sub : x.1 = ⟨((true, s, .real j) : Φ.slitSphereRG.D), rfl⟩ := Subtype.ext hx
            rw [h1, hx_sub]
            exact Φ.realFullRG_facePerm_real_true_lt s hj_lt
          rw [pow_succ, Perm.mul_apply]
          exact ih (G.facePerm x) ⟨j.1 + 1, Nat.add_lt_add_right hj_lt 1⟩ hstep
            (by dsimp only; omega)
      let x₁ := (G.facePerm ^ (Φ.numRealVals - j₀.1)) d₀
      have hx₁ : x₁.1.1 =
          ((true, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) :=
        hwalk (Φ.numRealVals - j₀.1) d₀ j₀ hd_eq rfl
      refine ⟨G.facePerm x₁, (G.faceOf_facePerm x₁).trans ((hfp_pow _ d₀).trans hd₀), ?_⟩
      rw [hv_fp x₁]
      have hev : (G.edgeRev x₁).1.1 =
          ((false, Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ s,
            .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) := by
        change Φ.slitEdgeRev x₁.1.1 = _; rw [hx₁]; rfl
      have hm := (Φ.map_vertexTarget_realDart_false
        (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ s)
        ⟨Φ.numRealVals, Nat.lt_add_one _⟩).2 rfl
      change sphereLabel (Φ.map (Φ.vertexProj (G.vertexOf (G.edgeRev x₁)))) ≠ none
      rw [vertexProj_vertexOf, hev, hm, sphereLabel_infty]; simp
    | false =>
      have hwalk : ∀ (k : ℕ) (x : G.D) (j : Fin (Φ.numRealVals + 1)),
          x.1.1 = ((false, s, .real j) : Φ.slitSphereRG.D) → k = j.1 →
          ((G.facePerm ^ k) x).1.1 = ((false, s, .real 0) : Φ.slitSphereRG.D) := by
        intro k; induction k with
        | zero =>
          intro x j hx hk
          have hj_eq : j = 0 := Fin.ext hk.symm
          rw [pow_zero, Perm.one_apply, hx, hj_eq]
        | succ k ih =>
          intro x j hx hk
          have hj_pos : 0 < j.1 := by omega
          have hstep : (G.facePerm x).1.1 =
              ((false, s, .real ⟨j.1 - 1, by omega⟩) : Φ.slitSphereRG.D) := by
            have h1 : (G.facePerm x).1 = (realFullRG Φ).facePerm x.1 :=
              (realFullRG Φ).restrict_facePerm_apply _ _ _ x
            have hx_sub : x.1 = ⟨((false, s, .real j) : Φ.slitSphereRG.D), rfl⟩ := Subtype.ext hx
            rw [h1, hx_sub]
            exact Φ.realFullRG_facePerm_real_false_pos s hj_pos
          rw [pow_succ, Perm.mul_apply]
          exact ih (G.facePerm x) ⟨j.1 - 1, by omega⟩ hstep (by dsimp only; omega)
      let x₁ := (G.facePerm ^ j₀.1) d₀
      have hx₁ : x₁.1.1 = ((false, s, .real 0) : Φ.slitSphereRG.D) :=
        hwalk j₀.1 d₀ j₀ hd_eq rfl
      refine ⟨G.facePerm x₁, (G.faceOf_facePerm x₁).trans ((hfp_pow _ d₀).trans hd₀), ?_⟩
      rw [hv_fp x₁]
      have hev : (G.edgeRev x₁).1.1 =
          ((true, Φ.realGluePerm 0 s, .real 0) : Φ.slitSphereRG.D) := by
        change Φ.slitEdgeRev x₁.1.1 = _; rw [hx₁]; rfl
      have hm := (Φ.map_vertexTarget_realDart_true (Φ.realGluePerm 0 s) 0).1 rfl
      change sphereLabel (Φ.map (Φ.vertexProj (G.vertexOf (G.edgeRev x₁)))) ≠ none
      rw [vertexProj_vertexOf, hev, hm, sphereLabel_infty]; simp

private theorem vertexProj_vertexOf_liftSrcEastDart_succ (k : Fin Φ.numSrcCrits) :
    Φ.vertexProj ((Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf
        (Φ.liftSrcEastDart ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩)) =
      (((Φ.srcVal k).1 : ℝ) : ℂ) := by
  rw [vertexProj_vertexOf, Φ.liftSrcEastDart_val, Φ.vertexTarget_vertexOf_srcEastDart,
    Φ.srcLeftEndpoint_succ]

private theorem isRealVertex_vertexOf_liftSrcEastDart (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.realComponentDessin.IsRealVertex
      ((Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf (Φ.liftSrcEastDart r)) :=
  ⟨Φ.liftSrcEastDart r, Subtype.ext (Subtype.ext (Φ.slitConjD_srcEastDart r)), rfl⟩

private def eastVertChainList (start : ℕ) :
    ℕ → List (Φ.realComponentRG (Φ.srcEastDart 0)).Vertex
  | 0 => []
  | len + 1 =>
    if h : start < Φ.numSrcCrits then
      (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf
        (Φ.liftSrcEastDart ⟨start + 1, Nat.add_lt_add_right h 1⟩) ::
        eastVertChainList (start + 1) len
    else []

private theorem mem_eastVertChainList_iff (start len : ℕ) (hlen : start + len ≤ Φ.numSrcCrits)
    (v : (Φ.realComponentRG (Φ.srcEastDart 0)).Vertex) :
    v ∈ eastVertChainList Φ start len ↔
      ∃ k : Fin Φ.numSrcCrits, start ≤ k.1 ∧ k.1 < start + len ∧
        v = (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf
          (Φ.liftSrcEastDart ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩) := by
  induction len generalizing start with
  | zero =>
    simp only [eastVertChainList, List.not_mem_nil, false_iff, not_exists, not_and]
    intro k hk1 hk2; omega
  | succ len ih =>
    have hs : start < Φ.numSrcCrits := by omega
    rw [eastVertChainList, dite_eq_left hs, List.mem_cons, ih (start + 1) (by omega)]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨k, hk1, hk2, rfl⟩)
      · exact ⟨⟨start, hs⟩, le_rfl, Nat.lt_add_of_pos_right (Nat.succ_pos len), rfl⟩
      · exact ⟨k, by omega, by omega, rfl⟩
    · rintro ⟨k, hk1, hk2, rfl⟩
      by_cases hks : k.1 = start
      · left
        have hk_eq : k = ⟨start, hs⟩ := Fin.ext hks
        subst hk_eq; rfl
      · right; exact ⟨k, by omega, by omega, rfl⟩

private theorem eastVertChainList_nodup (start len : ℕ) (hlen : start + len ≤ Φ.numSrcCrits) :
    (eastVertChainList Φ start len).Nodup := by
  induction len generalizing start with
  | zero => simp [eastVertChainList]
  | succ len ih =>
    have hs : start < Φ.numSrcCrits := by omega
    rw [eastVertChainList, dite_eq_left hs, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih (start + 1) (by omega)⟩
    obtain ⟨k, hk1, _, heq⟩ :=
      (mem_eastVertChainList_iff Φ (start + 1) len (by omega) _).mp hmem
    have hv := congrArg Φ.vertexProj heq
    rw [vertexProj_vertexOf_liftSrcEastDart_succ Φ ⟨start, hs⟩,
      vertexProj_vertexOf_liftSrcEastDart_succ Φ k] at hv
    have hk_eq : (⟨start, hs⟩ : Fin Φ.numSrcCrits) = k :=
      Φ.srcVal.injective (Subtype.ext (Complex.ofReal_injective (OnePoint.coe_injective hv)))
    have hval := congrArg Fin.val hk_eq
    dsimp only at hval; omega

private theorem eastVertChainList_isChain (start len : ℕ) (hlen : start + len ≤ Φ.numSrcCrits) :
    (eastVertChainList Φ start len).IsChain Φ.realComponentDessin.NextRealVertex := by
  induction len generalizing start with
  | zero => rw [eastVertChainList]; exact List.IsChain.nil
  | succ len ih =>
    have hs : start < Φ.numSrcCrits := by omega
    rw [eastVertChainList, dite_eq_left hs]
    cases len with
    | zero => rw [eastVertChainList]; exact List.isChain_singleton _
    | succ len' =>
      have hs1 : start + 1 < Φ.numSrcCrits := by omega
      have hsub := ih (start + 1) (by omega)
      rw [eastVertChainList, dite_eq_left hs1] at hsub ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, hsub⟩
      refine ⟨Φ.liftSrcEastDart ⟨start + 1, Nat.add_lt_add_right hs 1⟩,
        Subtype.ext (Subtype.ext (Φ.slitConjD_srcEastDart _)),
        Φ.slitInUpper_srcEastDart _, rfl, ?_⟩
      exact (Φ.realComponentRG_vertexOf_eq_iff _ _).mpr
        (Φ.slitSphereRG_vertexOf_edgeRev_srcEastDart_succ ⟨start + 1, hs1⟩)

private def realUnitInterval : Φ.realComponentDessin.RealInterval where
  verts := eastVertChainList Φ (Φ.srcZeroIdx.1 + 1) (Φ.srcOneIdx.1 - (Φ.srcZeroIdx.1 + 1))
  all_real v hv := by
    have hlen : Φ.srcZeroIdx.1 + 1 + (Φ.srcOneIdx.1 - (Φ.srcZeroIdx.1 + 1)) ≤ Φ.numSrcCrits := by
      have := Φ.srcZeroIdx_lt_srcOneIdx; have := Φ.srcOneIdx.2; omega
    obtain ⟨k, _, _, rfl⟩ := (mem_eastVertChainList_iff Φ _ _ hlen v).mp hv
    exact Φ.isRealVertex_vertexOf_liftSrcEastDart _
  nodup := by
    have hlen : Φ.srcZeroIdx.1 + 1 + (Φ.srcOneIdx.1 - (Φ.srcZeroIdx.1 + 1)) ≤ Φ.numSrcCrits := by
      have := Φ.srcZeroIdx_lt_srcOneIdx; have := Φ.srcOneIdx.2; omega
    exact eastVertChainList_nodup Φ _ _ hlen
  isChain := by
    have hlen : Φ.srcZeroIdx.1 + 1 + (Φ.srcOneIdx.1 - (Φ.srcZeroIdx.1 + 1)) ≤ Φ.numSrcCrits := by
      have := Φ.srcZeroIdx_lt_srcOneIdx; have := Φ.srcOneIdx.2; omega
    exact eastVertChainList_isChain Φ _ _ hlen

private theorem mem_realUnitInterval_verts_iff (v : (Φ.realComponentRG (Φ.srcEastDart 0)).Vertex) :
    (v : Φ.realComponentDessin.G.Vertex) ∈ Φ.realUnitInterval.verts ↔
      ∃ k : Fin Φ.numSrcCrits, Φ.srcZeroIdx.1 < k.1 ∧ k.1 < Φ.srcOneIdx.1 ∧
        Φ.vertexProj v = (((Φ.srcVal k).1 : ℝ) : ℂ) := by
  have hlt := Φ.srcZeroIdx_lt_srcOneIdx
  have hlen : Φ.srcZeroIdx.1 + 1 + (Φ.srcOneIdx.1 - (Φ.srcZeroIdx.1 + 1)) ≤ Φ.numSrcCrits := by
    have := Φ.srcOneIdx.2; omega
  have hsum : Φ.srcZeroIdx.1 + 1 + (Φ.srcOneIdx.1 - (Φ.srcZeroIdx.1 + 1)) = Φ.srcOneIdx.1 := by
    change Φ.srcZeroIdx.1 < Φ.srcOneIdx.1 at hlt; omega
  have hv := mem_eastVertChainList_iff Φ (Φ.srcZeroIdx.1 + 1)
    (Φ.srcOneIdx.1 - (Φ.srcZeroIdx.1 + 1)) hlen v
  rw [hsum] at hv
  exact hv.trans ⟨fun ⟨k, hk1, hk2, hvk⟩ ↦
      ⟨k, by omega, hk2, hvk ▸ vertexProj_vertexOf_liftSrcEastDart_succ Φ k⟩,
    fun ⟨k, hk1, hk2, hvk⟩ ↦ ⟨k, by omega, hk2, Φ.vertexProj_injective
      (hvk.trans (vertexProj_vertexOf_liftSrcEastDart_succ Φ k).symm)⟩⟩

end RealHolomorphicCover

/-! ### 3. Odd-Rational Two-Term Bound on `]0, 1[` -/

private theorem isCoprime_X_sub_C_of_eval_ne_zero {R : Polynomial ℝ} {c : ℝ}
    (hRc : R.eval c ≠ 0) : IsCoprime (Polynomial.X - Polynomial.C c) R := by
  have hroot : (R - Polynomial.C (R.eval c)).IsRoot c := by simp [Polynomial.IsRoot]
  obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨-Polynomial.C (R.eval c)⁻¹ * T, Polynomial.C (R.eval c)⁻¹, ?_⟩
  calc -Polynomial.C (R.eval c)⁻¹ * T * (Polynomial.X - Polynomial.C c) +
        Polynomial.C (R.eval c)⁻¹ * R
    _ = Polynomial.C (R.eval c)⁻¹ * (R - (Polynomial.X - Polynomial.C c) * T) := by ring
    _ = Polynomial.C (R.eval c)⁻¹ * Polynomial.C (R.eval c) := by rw [← hT]; ring_nf
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hRc, Polynomial.C_1]

private theorem isCoprime_pow_dichotomy {p : Polynomial ℝ} (k₁ k₂ : ℕ) (hk : k₁ = 0 ∨ k₂ = 0) :
    IsCoprime (p ^ k₁) (p ^ k₂) := by
  rcases hk with rfl | rfl
  · simp [isCoprime_one_left]
  · simp [isCoprime_one_right]

private theorem rootMultiplicity_pow_eq {R : Polynomial ℂ} (hR : R ≠ 0) (z : ℂ) (m : ℕ) :
    (R ^ m).rootMultiplicity z = m * R.rootMultiplicity z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hR) hR),
      ih, Nat.succ_mul]

private theorem eval_twoTerm_pow_odd_rat {P Q : Polynomial ℝ} (hCop : IsCoprime P Q)
    {a b : ℤ} {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hz : twoTermFun P Q ((a : ℝ) / (m : ℝ)) ((b : ℝ) / (m : ℝ)) x = 0) :
    let A : Polynomial ℝ := Polynomial.X ^ a.toNat * (1 - Polynomial.X) ^ b.toNat * P ^ m
    let B : Polynomial ℝ := Polynomial.X ^ (-a).toNat * (1 - Polynomial.X) ^ (-b).toNat * Q ^ m
    B.eval x ≠ 0 ∧ A.eval x = B.eval x := by
  intro A B
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [twoTermFun_def] at hz
  have heq : x ^ ((a : ℝ) / (m : ℝ)) * (1 - x) ^ ((b : ℝ) / (m : ℝ)) * P.eval x = Q.eval x :=
    sub_eq_zero.mp hz
  have hpow := congrArg (fun t : ℝ ↦ t ^ m) heq
  rw [mul_pow, mul_pow] at hpow
  have hxp : (x ^ ((a : ℝ) / (m : ℝ))) ^ m = x ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, div_mul_cancel₀ _ hm_ne, Real.rpow_intCast]
  have hx1p : ((1 - x) ^ ((b : ℝ) / (m : ℝ))) ^ m = (1 - x) ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx1.le, div_mul_cancel₀ _ hm_ne, Real.rpow_intCast]
  rw [hxp, hx1p] at hpow
  have hzpow_split (u : ℝ) (hu : u ≠ 0) (k : ℤ) :
      u ^ k = u ^ k.toNat / u ^ (-k).toNat := by
    by_cases hk : 0 ≤ k
    · have h1 : (-k).toNat = 0 := Int.toNat_of_nonpos (neg_nonpos.mpr hk)
      have h2 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      rw [h1, pow_zero, div_one, ← zpow_natCast, h2]
    · have hk' : k ≤ 0 := (not_le.mp hk).le
      have h1 : k.toNat = 0 := Int.toNat_of_nonpos hk'
      have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (neg_nonneg.mpr hk')
      rw [h1, pow_zero, one_div, ← zpow_natCast, h2, zpow_neg, inv_inv]
  rw [hzpow_split x hx0.ne' a, hzpow_split (1 - x) hx1.ne' b] at hpow
  have hden : x ^ (-a).toNat * (1 - x) ^ (-b).toNat ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hx0.ne') (pow_ne_zero _ hx1.ne')
  have hAB : A.eval x = B.eval x := by
    dsimp only [A, B]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have hmul := congrArg (fun t : ℝ ↦ t * (x ^ (-a).toNat * (1 - x) ^ (-b).toNat)) hpow
    calc x ^ a.toNat * (1 - x) ^ b.toNat * P.eval x ^ m
      _ = (x ^ a.toNat / x ^ (-a).toNat * ((1 - x) ^ b.toNat / (1 - x) ^ (-b).toNat) *
          P.eval x ^ m) * (x ^ (-a).toNat * (1 - x) ^ (-b).toNat) := by
          field_simp [hx0.ne', hx1.ne']
      _ = Q.eval x ^ m * (x ^ (-a).toNat * (1 - x) ^ (-b).toNat) := hmul
      _ = x ^ (-a).toNat * (1 - x) ^ (-b).toNat * Q.eval x ^ m := by ring
  have hBx : B.eval x ≠ 0 := fun hB0 ↦ by
    have hA0 : A.eval x = 0 := hAB.trans hB0
    have hQ0 : Q.eval x = 0 := by
      dsimp only [B] at hB0
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X] at hB0
      rcases mul_eq_zero.mp hB0 with hden0 | hQm0
      · exact absurd hden0 hden
      · exact eq_zero_of_pow_eq_zero hQm0
    have hP0 : P.eval x = 0 := by
      dsimp only [A] at hA0
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X] at hA0
      rcases mul_eq_zero.mp hA0 with hnum0 | hPm0
      · exact absurd hnum0 (mul_ne_zero (pow_ne_zero _ hx0.ne') (pow_ne_zero _ hx1.ne'))
      · exact eq_zero_of_pow_eq_zero hPm0
    obtain ⟨u, v, huv⟩ := hCop
    have hev := congrArg (Polynomial.eval x) huv
    simp [hP0, hQ0] at hev
  exact ⟨hBx, hAB⟩

/-- **Odd-rational root bound (`\label{lem:to_simple}` + `\label{prp:interior_exterior}`):**
for coprime nonzero real polynomials `P, Q` nonvanishing at `0` and `1`, and odd integers `a, b`
and odd positive `m`, the equation `x^(a/m) (1-x)^(b/m) P(x) - Q(x) = 0` has at most
`P.natDegree + Q.natDegree + 2` distinct solutions in `]0, 1[`. -/
theorem ncard_odd_rational_twoTermFun_le {P Q : Polynomial ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hCop : IsCoprime P Q) (hP0 : P.eval 0 ≠ 0) (hP1 : P.eval 1 ≠ 0)
    (hQ0 : Q.eval 0 ≠ 0) (hQ1 : Q.eval 1 ≠ 0)
    {a b : ℤ} (ha : Odd a) (hb : Odd b) {m : ℕ} (hm : Odd m) :
    {x ∈ Set.Ioo (0 : ℝ) 1 |
      twoTermFun P Q ((a : ℝ) / (m : ℝ)) ((b : ℝ) / (m : ℝ)) x = 0}.ncard ≤
      P.natDegree + Q.natDegree + 2 := by
  classical
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hm
  let A : Polynomial ℝ := Polynomial.X ^ a.toNat * (1 - Polynomial.X) ^ b.toNat * P ^ m
  let B : Polynomial ℝ := Polynomial.X ^ (-a).toNat * (1 - Polynomial.X) ^ (-b).toNat * Q ^ m
  have h1subX : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have h1subXC : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (pow_ne_zero _ h1subX)) (pow_ne_zero _ hP)
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (pow_ne_zero _ h1subX)) (pow_ne_zero _ hQ)
  have ha_ne : a ≠ 0 := by rintro rfl; simp at ha
  have hb_ne : b ≠ 0 := by rintro rfl; simp at hb
  have hDeg : 1 ≤ max A.natDegree B.natDegree := by
    by_cases ha_pos : 0 < a
    · have h1 : (Polynomial.X ^ a.toNat : Polynomial ℝ).natDegree = a.toNat := by simp
      have h2 : (Polynomial.X ^ a.toNat : Polynomial ℝ) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
      have h3 : ((1 - Polynomial.X) ^ b.toNat * P ^ m : Polynomial ℝ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ h1subX) (pow_ne_zero _ hP)
      have hmul : A = Polynomial.X ^ a.toNat * ((1 - Polynomial.X) ^ b.toNat * P ^ m) := by
        dsimp only [A]; ring
      rw [hmul, Polynomial.natDegree_mul h2 h3, h1]
      exact le_max_of_le_left (by omega)
    · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha_ne
      have h1 : (Polynomial.X ^ (-a).toNat : Polynomial ℝ).natDegree = (-a).toNat := by simp
      have h2 : (Polynomial.X ^ (-a).toNat : Polynomial ℝ) ≠ 0 :=
        pow_ne_zero _ Polynomial.X_ne_zero
      have h3 : ((1 - Polynomial.X) ^ (-b).toNat * Q ^ m : Polynomial ℝ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ h1subX) (pow_ne_zero _ hQ)
      have hmul : B = Polynomial.X ^ (-a).toNat * ((1 - Polynomial.X) ^ (-b).toNat * Q ^ m) := by
        dsimp only [B]; ring
      rw [hmul, Polynomial.natDegree_mul h2 h3, h1]
      exact le_max_of_le_right (by omega)
  have hCop_X_1X : IsCoprime (Polynomial.X : Polynomial ℝ) (1 - Polynomial.X) :=
    ⟨1, 1, by ring⟩
  have hCop_X_Q : IsCoprime (Polynomial.X : Polynomial ℝ) Q := by
    simpa using isCoprime_X_sub_C_of_eval_ne_zero hQ0
  have hCop_P_X : IsCoprime P (Polynomial.X : Polynomial ℝ) := by
    simpa using (isCoprime_X_sub_C_of_eval_ne_zero hP0).symm
  have hCop_1X_Q : IsCoprime (1 - Polynomial.X : Polynomial ℝ) Q := by
    rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp]
    exact (isCoprime_X_sub_C_of_eval_ne_zero hQ1).neg_left
  have hCop_P_1X : IsCoprime P (1 - Polynomial.X : Polynomial ℝ) := by
    rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp]
    exact (isCoprime_X_sub_C_of_eval_ne_zero hP1).symm.neg_right
  have hCop_XX : IsCoprime (Polynomial.X ^ a.toNat : Polynomial ℝ) (Polynomial.X ^ (-a).toNat) :=
    isCoprime_pow_dichotomy a.toNat (-a).toNat (by omega)
  have hCop_1X1X : IsCoprime ((1 - Polynomial.X : Polynomial ℝ) ^ b.toNat)
      ((1 - Polynomial.X : Polynomial ℝ) ^ (-b).toNat) :=
    isCoprime_pow_dichotomy b.toNat (-b).toNat (by omega)
  have hCop_A1_B : IsCoprime (Polynomial.X ^ a.toNat : Polynomial ℝ) B := by
    dsimp only [B]
    exact (hCop_XX.mul_right (hCop_X_1X.pow_left.pow_right)).mul_right
      (hCop_X_Q.pow_left.pow_right)
  have hCop_A2_B : IsCoprime ((1 - Polynomial.X : Polynomial ℝ) ^ b.toNat) B := by
    dsimp only [B]
    exact ((hCop_X_1X.symm.pow_left.pow_right).mul_right hCop_1X1X).mul_right
      (hCop_1X_Q.pow_left.pow_right)
  have hCop_A3_B : IsCoprime (P ^ m) B := by
    dsimp only [B]
    exact ((hCop_P_X.pow_left.pow_right).mul_right
      (hCop_P_1X.pow_left.pow_right)).mul_right (hCop.pow_left.pow_right)
  have hCop_AB : IsCoprime A B := (hCop_A1_B.mul_left hCop_A2_B).mul_left hCop_A3_B
  let Φ := ratRealCover A B hA hB hCop_AB hDeg
  let Γ := Φ.realComponentDessin
  let J := Φ.realUnitInterval
  let S₀ : Finset (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞}
  let exc : Finset Γ.G.Vertex := Finset.univ.filter fun v ↦ Φ.vertexProj v ∈ S₀
  have hexc : ∀ v ∈ exc, Γ.IsRealVertex v ∧ v ∉ J.verts := fun v hv ↦ by
    have hvS := (Finset.mem_filter.mp hv).2
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hvS
    have hnotJ : v ∉ J.verts := fun hvJ ↦ by
      obtain ⟨k, hk1, hk2, hvk⟩ := (Φ.mem_realUnitInterval_verts_iff v).mp hvJ
      rcases hvS with h0 | h1 | hinf
      · have hre := congrArg Complex.re (OnePoint.coe_injective (hvk.symm.trans h0))
        simp only [Complex.ofReal_re] at hre
        have hk0 : k = Φ.srcZeroIdx :=
          Φ.srcVal.injective (Subtype.ext (hre.trans Φ.srcVal_srcZeroIdx.symm))
        omega
      · have hre := congrArg Complex.re (OnePoint.coe_injective (hvk.symm.trans h1))
        simp only [Complex.ofReal_re] at hre
        have hk1' : k = Φ.srcOneIdx :=
          Φ.srcVal.injective (Subtype.ext (hre.trans Φ.srcVal_srcOneIdx.symm))
        omega
      · exact OnePoint.coe_ne_infty _ (hvk.symm.trans hinf)
    refine ⟨?_, hnotJ⟩
    rcases hvS with h0 | h1 | hinf
    · let r₀ : Fin (Φ.numSrcCrits + 1) :=
        ⟨Φ.srcZeroIdx.1 + 1, Nat.add_lt_add_right Φ.srcZeroIdx.2 1⟩
      let v₀ : Γ.G.Vertex :=
        (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf (Φ.liftSrcEastDart r₀)
      have hv₀_eq : Φ.vertexProj v₀ = ((0 : ℂ) : OnePoint ℂ) := by
        have h := RealHolomorphicCover.vertexProj_vertexOf_liftSrcEastDart_succ Φ Φ.srcZeroIdx
        simpa [v₀, r₀] using h
      obtain rfl : v = v₀ := Φ.vertexProj_injective (h0.trans hv₀_eq.symm)
      exact Φ.isRealVertex_vertexOf_liftSrcEastDart r₀
    · let r₁ : Fin (Φ.numSrcCrits + 1) :=
        ⟨Φ.srcOneIdx.1 + 1, Nat.add_lt_add_right Φ.srcOneIdx.2 1⟩
      let v₁ : Γ.G.Vertex :=
        (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf (Φ.liftSrcEastDart r₁)
      have hv₁_eq : Φ.vertexProj v₁ = ((1 : ℂ) : OnePoint ℂ) := by
        have h := RealHolomorphicCover.vertexProj_vertexOf_liftSrcEastDart_succ Φ Φ.srcOneIdx
        simpa [v₁, r₁] using h
      obtain rfl : v = v₁ := Φ.vertexProj_injective (h1.trans hv₁_eq.symm)
      exact Φ.isRealVertex_vertexOf_liftSrcEastDart r₁
    · let v_inf : Γ.G.Vertex :=
        (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf (Φ.liftSrcEastDart 0)
      have hv_inf_eq : Φ.vertexProj v_inf = ∞ := by
        change Φ.vertexTarget (Φ.slitSphereRG.vertexOf (Φ.srcEastDart 0).1) = ∞
        rw [Φ.vertexTarget_vertexOf_srcEastDart, Φ.srcLeftEndpoint_zero]
      obtain rfl : v = v_inf := Φ.vertexProj_injective (hinf.trans hv_inf_eq.symm)
      exact Φ.isRealVertex_vertexOf_liftSrcEastDart 0
  have hnot_exc {v : Γ.G.Vertex} (hv : v ∉ exc) :
      ∃ z : ℂ, z ≠ 0 ∧ z ≠ 1 ∧ Φ.vertexProj v = (z : OnePoint ℂ) := by
    have hvS : Φ.vertexProj v ∉ S₀ := fun hm ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hvS
    obtain ⟨z, hz⟩ : ∃ z : ℂ, Φ.vertexProj v = (z : OnePoint ℂ) := by
      lift Φ.vertexProj v to ℂ using hvS.2.2 with z; exact ⟨z, rfl⟩
    exact ⟨z, fun hz0 ↦ hvS.1 (hz.trans (congrArg _ hz0)),
      fun hz1 ↦ hvS.2.1 (hz.trans (congrArg _ hz1)), hz⟩
  have hdeg_p {v : Γ.G.Vertex} (hv : v ∉ exc) (hp : Γ.label v = some DessinLabel.p) :
      ∃ z : ℂ, Φ.vertexProj v = (z : OnePoint ℂ) ∧ (complexifyPoly P).eval z = 0 ∧
        Γ.G.vertexDegree v = (2 * m) * (complexifyPoly P).rootMultiplicity z := by
    obtain ⟨z, hz0, hz1, hvz⟩ := hnot_exc hv
    have hm0 : Φ.map (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [← hvz]; exact (sphereLabel_eq_some_p_iff _).mp hp
    have hBz : (complexifyPoly B).eval z ≠ 0 := fun hB0 ↦ by
      have hm_inf := ratHolomorphicMap_coe_of_eq_zero hA hB hCop_AB hDeg hB0
      change Φ.map (z : OnePoint ℂ) = ∞ at hm_inf
      rw [hm0] at hm_inf
      exact OnePoint.coe_ne_infty _ hm_inf
    have hAz : (complexifyPoly A).eval z = 0 := by
      have hm_frac := ratHolomorphicMap_coe_of_ne_zero hA hB hCop_AB hDeg hBz
      change Φ.map (z : OnePoint ℂ) = _ at hm_frac
      rw [hm0] at hm_frac
      exact div_eq_zero_iff.mp (OnePoint.coe_injective hm_frac.symm) |>.resolve_right hBz
    have hcA : complexifyPoly A =
        Polynomial.X ^ a.toNat * (1 - Polynomial.X) ^ b.toNat * (complexifyPoly P) ^ m := by
      simp [A, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    have hx_ne : (Polynomial.X ^ a.toNat : Polynomial ℂ).eval z ≠ 0 := by simp [hz0]
    have h1x_ne : ((1 - Polynomial.X : Polynomial ℂ) ^ b.toNat).eval z ≠ 0 := by
      simp [sub_ne_zero.mpr hz1.symm]
    have hPz : (complexifyPoly P).eval z = 0 := by
      rw [hcA] at hAz
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X] at hAz
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hAz).resolve_left
        (mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (sub_ne_zero.mpr hz1.symm))))
    have hrm :
        (complexifyPoly A).rootMultiplicity z = m * (complexifyPoly P).rootMultiplicity z := by
      rw [hcA, Polynomial.rootMultiplicity_mul (mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ h1subXC))
          (pow_ne_zero _ (complexifyPoly_ne_zero hP))),
        Polynomial.rootMultiplicity_mul
          (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ h1subXC)),
        Polynomial.rootMultiplicity_eq_zero hx_ne,
        Polynomial.rootMultiplicity_eq_zero h1x_ne, zero_add, zero_add,
        rootMultiplicity_pow_eq (complexifyPoly_ne_zero hP) z m]
    obtain ⟨d, hd⟩ := Γ.G.vertexOf_surjective v
    have hvd := Φ.realComponentRG_vertexDegree_eq d
    change Γ.G.vertexDegree (Γ.G.vertexOf d) =
      2 * localMultiplicity Φ.map (Φ.vertexProj (Γ.G.vertexOf d)) at hvd
    rw [hd, hvz] at hvd
    have hmult := localMultiplicity_ratHolomorphicMap_of_num_zero hA hB hCop_AB hDeg hAz
    change localMultiplicity Φ.map (z : OnePoint ℂ) = _ at hmult
    rw [hmult, hrm] at hvd
    exact ⟨z, hvz, hPz, by rw [hvd]; ring⟩
  have hdeg_q {v : Γ.G.Vertex} (hv : v ∉ exc) (hq : Γ.label v = some DessinLabel.q) :
      ∃ z : ℂ, Φ.vertexProj v = (z : OnePoint ℂ) ∧ (complexifyPoly Q).eval z = 0 ∧
        Γ.G.vertexDegree v = (2 * m) * (complexifyPoly Q).rootMultiplicity z := by
    obtain ⟨z, hz0, hz1, hvz⟩ := hnot_exc hv
    have hm_inf : Φ.map (z : OnePoint ℂ) = ∞ := by
      rw [← hvz]; exact (sphereLabel_eq_some_q_iff _).mp hq
    have hBz : (complexifyPoly B).eval z = 0 := by_contra fun hBne ↦ by
      have hm_frac := ratHolomorphicMap_coe_of_ne_zero hA hB hCop_AB hDeg hBne
      change Φ.map (z : OnePoint ℂ) = _ at hm_frac
      rw [hm_inf] at hm_frac
      exact (OnePoint.coe_ne_infty _).symm hm_frac
    have hcB : complexifyPoly B =
        Polynomial.X ^ (-a).toNat * (1 - Polynomial.X) ^ (-b).toNat * (complexifyPoly Q) ^ m := by
      simp [B, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    have hx_ne : (Polynomial.X ^ (-a).toNat : Polynomial ℂ).eval z ≠ 0 := by simp [hz0]
    have h1x_ne : ((1 - Polynomial.X : Polynomial ℂ) ^ (-b).toNat).eval z ≠ 0 := by
      simp [sub_ne_zero.mpr hz1.symm]
    have hQz : (complexifyPoly Q).eval z = 0 := by
      rw [hcB] at hBz
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X] at hBz
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hBz).resolve_left
        (mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (sub_ne_zero.mpr hz1.symm))))
    have hrm :
        (complexifyPoly B).rootMultiplicity z = m * (complexifyPoly Q).rootMultiplicity z := by
      rw [hcB, Polynomial.rootMultiplicity_mul (mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ h1subXC))
          (pow_ne_zero _ (complexifyPoly_ne_zero hQ))),
        Polynomial.rootMultiplicity_mul
          (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ h1subXC)),
        Polynomial.rootMultiplicity_eq_zero hx_ne,
        Polynomial.rootMultiplicity_eq_zero h1x_ne, zero_add, zero_add,
        rootMultiplicity_pow_eq (complexifyPoly_ne_zero hQ) z m]
    obtain ⟨d, hd⟩ := Γ.G.vertexOf_surjective v
    have hvd := Φ.realComponentRG_vertexDegree_eq d
    change Γ.G.vertexDegree (Γ.G.vertexOf d) =
      2 * localMultiplicity Φ.map (Φ.vertexProj (Γ.G.vertexOf d)) at hvd
    rw [hd, hvz] at hvd
    have hmult := localMultiplicity_ratHolomorphicMap_of_denom_zero hA hB hCop_AB hDeg hBz
    change localMultiplicity Φ.map (z : OnePoint ℂ) = _ at hmult
    rw [hmult, hrm] at hvd
    exact ⟨z, hvz, hQz, by rw [hvd]; ring⟩
  have hdvd : ∀ v : Γ.G.Vertex, Γ.IsSpecial v → v ∉ exc → 2 * m ∣ Γ.G.vertexDegree v := by
    intro v hsp hv
    rcases hsp with hp | hq
    · obtain ⟨z, _, _, hdeg⟩ := hdeg_p hv hp; exact ⟨_, hdeg⟩
    · obtain ⟨z, _, _, hdeg⟩ := hdeg_q hv hq; exact ⟨_, hdeg⟩
  obtain ⟨Γ', J', hSimple', hr_le, _, hp_eq, hq_eq⟩ :=
    exists_simpleWrt_of_dvd_special_degrees Γ J exc m hm_pos hexc hdvd
  have hsum_div_le (R : Polynomial ℝ) (hR : R ≠ 0) (T : Finset Γ.G.Vertex)
      (hT : ∀ v ∈ T, ∃ z : ℂ, Φ.vertexProj v = (z : OnePoint ℂ) ∧
        (complexifyPoly R).eval z = 0 ∧
        Γ.G.vertexDegree v = (2 * m) * (complexifyPoly R).rootMultiplicity z) :
      (∑ v ∈ T, Γ.G.vertexDegree v / (2 * m)) ≤ R.natDegree := by
    choose zFun hzProj hzEval hzDeg using fun v : {v : Γ.G.Vertex // v ∈ T} ↦ hT v.1 v.2
    have hinj : Function.Injective zFun := fun v₁ v₂ heq ↦ Subtype.ext (Φ.vertexProj_injective
      ((hzProj v₁).trans ((congrArg ((↑) : ℂ → OnePoint ℂ) heq).trans (hzProj v₂).symm)))
    have hsub : ((Finset.univ : Finset {v : Γ.G.Vertex // v ∈ T}).image zFun) ⊆
        (complexifyPoly R).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (complexifyPoly_ne_zero hR),
        Polynomial.IsRoot.def]
      exact hzEval v
    calc ∑ v ∈ T, Γ.G.vertexDegree v / (2 * m)
      _ = ∑ v : {v : Γ.G.Vertex // v ∈ T}, Γ.G.vertexDegree v.1 / (2 * m) := by
          rw [← Finset.sum_attach T (fun v ↦ Γ.G.vertexDegree v / (2 * m)),
            Finset.univ_eq_attach]
      _ = ∑ v : {v : Γ.G.Vertex // v ∈ T}, (complexifyPoly R).rootMultiplicity (zFun v) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hzDeg v, Nat.mul_div_right _ (by omega)]
      _ = ∑ z ∈ (Finset.univ : Finset {v : Γ.G.Vertex // v ∈ T}).image zFun,
            (complexifyPoly R).rootMultiplicity z :=
          (Finset.sum_image (f := fun z ↦ (complexifyPoly R).rootMultiplicity z)
            (g := zFun) (s := Finset.univ) (fun _ _ _ _ h ↦ hinj h)).symm
      _ ≤ ∑ z ∈ (complexifyPoly R).roots.toFinset, (complexifyPoly R).rootMultiplicity z :=
          Finset.sum_le_sum_of_subset hsub
      _ = R.natDegree := by
          rw [sum_rootMultiplicity_eq_natDegree (complexifyPoly R), natDegree_complexifyPoly]
  have hp_sum_le : (∑ v ∈ Γ.labeledVertices .p \ exc, Γ.G.vertexDegree v / (2 * m)) ≤
      P.natDegree :=
    hsum_div_le P hP _ fun v hv ↦
      hdeg_p (Finset.mem_sdiff.mp hv).2 (Γ.mem_labeledVertices_iff .p v |>.mp
        (Finset.mem_sdiff.mp hv).1)
  have hq_sum_le : (∑ v ∈ Γ.labeledVertices .q \ exc, Γ.G.vertexDegree v / (2 * m)) ≤
      Q.natDegree :=
    hsum_div_le Q hQ _ fun v hv ↦
      hdeg_q (Finset.mem_sdiff.mp hv).2 (Γ.mem_labeledVertices_iff .q v |>.mp
        (Finset.mem_sdiff.mp hv).1)
  have hexc_sum_le : (exc.filter fun v ↦ Γ.label v = some DessinLabel.p).card +
      (exc.filter fun v ↦ Γ.label v = some DessinLabel.q).card ≤ 3 := by
    have hdisj : Disjoint (exc.filter fun v ↦ Γ.label v = some DessinLabel.p)
        (exc.filter fun v ↦ Γ.label v = some DessinLabel.q) := by
      rw [Finset.disjoint_left]; intro v hvp hvq
      have h1 := (Finset.mem_filter.mp hvp).2
      have h2 := (Finset.mem_filter.mp hvq).2
      rw [h1] at h2; cases h2
    have hsub : (exc.filter fun v ↦ Γ.label v = some DessinLabel.p) ∪
        (exc.filter fun v ↦ Γ.label v = some DessinLabel.q) ⊆ exc := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    have hcard_exc : exc.card ≤ 3 := by
      calc exc.card ≤ S₀.card := Finset.card_le_card_of_injOn Φ.vertexProj
            (fun v hv ↦ (Finset.mem_filter.mp hv).2)
            (fun _ _ _ _ h ↦ Φ.vertexProj_injective h)
        _ ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton ∞).le)))
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans hcard_exc
  have hsp_eq : Γ'.specialVertices.card =
      (Γ'.labeledVertices .p).card + (Γ'.labeledVertices .q).card := by
    have hdisj : Disjoint (Γ'.labeledVertices .p) (Γ'.labeledVertices .q) := by
      rw [Finset.disjoint_left]; intro v hp hq
      rw [Γ'.mem_labeledVertices_iff] at hp hq; rw [hp] at hq; cases hq
    have hunion : Γ'.specialVertices = Γ'.labeledVertices .p ∪ Γ'.labeledVertices .q := by
      ext v
      simp only [CombinatorialDessin.mem_specialVertices_iff, CombinatorialDessin.IsSpecial_def,
        Finset.mem_union, CombinatorialDessin.mem_labeledVertices_iff]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hprop43 := Γ'.card_rVertices_add_one_le_card_specialVertices_of_odd J' m hSimple' hm
  have hJr_le : J.rVertices.card ≤ P.natDegree + Q.natDegree + 2 := by
    rw [hsp_eq, hp_eq, hq_eq, Γ.weightedLabelCount_def, Γ.weightedLabelCount_def] at hprop43
    omega
  let Z : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 |
    twoTermFun P Q ((a : ℝ) / (m : ℝ)) ((b : ℝ) / (m : ℝ)) x = 0}
  have hZ_sub : Z ⊆ (fun v : Γ.G.Vertex ↦
      (OnePoint.affineChart (Φ.vertexProj v)).re) '' (J.rVertices : Set Γ.G.Vertex) := by
    intro x hx
    obtain ⟨hBx, hAB⟩ := eval_twoTerm_pow_odd_rat hCop hm_pos hx.1 hx.2
    have hmap1 : Φ.map ((x : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
      have hm := ratHolomorphicMap_real_of_ne_zero hA hB hCop_AB hDeg hBx
      change Φ.map ((x : ℂ) : OnePoint ℂ) = _ at hm
      rw [hm, hAB, div_self hBx, Complex.ofReal_one]
    have hx_src : x ∈ Φ.srcCritFinset :=
      (Φ.mem_srcCritFinset_iff x).mpr (Or.inr ⟨1, Φ.one_mem_realValueFinset, hmap1.symm⟩)
    let k : Fin Φ.numSrcCrits := Φ.srcVal.symm ⟨x, hx_src⟩
    have hxk : (Φ.srcVal k).1 = x :=
      congrArg Subtype.val (Φ.srcVal.apply_symm_apply ⟨x, hx_src⟩)
    have hk_gt : Φ.srcZeroIdx.1 < k.1 := by
      have hlt : Φ.srcZeroIdx < k := Φ.srcVal.lt_iff_lt.mp (by
        change (Φ.srcVal Φ.srcZeroIdx).1 < (Φ.srcVal k).1
        rw [Φ.srcVal_srcZeroIdx, hxk]; exact hx.1.1)
      exact hlt
    have hk_lt : k.1 < Φ.srcOneIdx.1 := by
      have hlt : k < Φ.srcOneIdx := Φ.srcVal.lt_iff_lt.mp (by
        change (Φ.srcVal k).1 < (Φ.srcVal Φ.srcOneIdx).1
        rw [Φ.srcVal_srcOneIdx, hxk]; exact hx.1.2)
      exact hlt
    let v : (Φ.realComponentRG (Φ.srcEastDart 0)).Vertex :=
      (Φ.realComponentRG (Φ.srcEastDart 0)).vertexOf
        (Φ.liftSrcEastDart ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩)
    have hv_proj : Φ.vertexProj v = ((x : ℂ) : OnePoint ℂ) := by
      rw [RealHolomorphicCover.vertexProj_vertexOf_liftSrcEastDart_succ Φ k, hxk]
    have hvJ : (v : Γ.G.Vertex) ∈ J.verts :=
      (Φ.mem_realUnitInterval_verts_iff v).mpr ⟨k, hk_gt, hk_lt, hv_proj.trans (by rw [hxk])⟩
    have hvL : Γ.label v = some DessinLabel.r := by
      change sphereLabel (Φ.map (Φ.vertexProj v)) = some DessinLabel.r
      rw [hv_proj, hmap1, sphereLabel_one]
    refine ⟨v, (CombinatorialDessin.RealInterval.mem_rVertices_iff J v).mpr ⟨hvJ, hvL⟩, ?_⟩
    dsimp only
    rw [hv_proj, OnePoint.affineChart_coe, Complex.ofReal_re]
  have him_fin : ((fun v : Γ.G.Vertex ↦
      (OnePoint.affineChart (Φ.vertexProj v)).re) '' (J.rVertices : Set Γ.G.Vertex)).Finite :=
    J.rVertices.finite_toSet.image _
  calc Z.ncard
    _ ≤ ((fun v : Γ.G.Vertex ↦
        (OnePoint.affineChart (Φ.vertexProj v)).re) '' (J.rVertices : Set Γ.G.Vertex)).ncard :=
        Set.ncard_le_ncard hZ_sub him_fin
    _ ≤ (J.rVertices : Set Γ.G.Vertex).ncard := Set.ncard_image_le J.rVertices.finite_toSet
    _ = J.rVertices.card := Set.ncard_coe_finset _
    _ ≤ P.natDegree + Q.natDegree + 2 := hJr_le

end Papers.arxiv_2409_01651
