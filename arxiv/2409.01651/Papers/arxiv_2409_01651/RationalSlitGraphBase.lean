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

public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import Papers.arxiv_2409_01651.HalfDessinEquiv
public import Papers.arxiv_2409_01651.RationalInftyMonodromy

/-!
# Slit-Sphere Ribbon Graph Construction and Local Monodromy Orbits

Defines `TargetPerim`, `targetNext`, `slitSphereRG Φ : TauCeti.RibbonGraph.{0}`, conjugation
`slitConjD`, upper indicator `slitInUpper`, real-dart predicate `isRealDart`, and local monodromy
orbit parametrizations (`realGlueLoop`, `realDartOf`, `infDartOf`) (`arXiv:2409.01651v1`,
Section 3), under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Complex Equiv Equiv.Perm Filter Finset Function Metric OnePoint Set Topology PaperLib TauCeti
open TauCeti.RiemannSurface

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

/-! ### 1. Target Perimeter and Cyclic Boundary Permutation -/

/-- Perimeter edge labels of `slitUpperSet`: `numRealVals + 1` real intervals followed (when
`0 < numSlits`) by right and left sides of each radial slit. -/
inductive TargetPerim (Φ : RealHolomorphicCover) : Type
  | real (j : Fin (Φ.numRealVals + 1))
  | slitRight (i : Fin Φ.numSlits)
  | slitLeft (i : Fin Φ.numSlits)
  deriving DecidableEq

/-- Canonical cyclic index equivalence between `TargetPerim Φ` and
`Fin (Φ.numRealVals + 2 * Φ.numSlits + 1)`. -/
@[expose] def targetValEquiv : TargetPerim Φ ≃ Fin (Φ.numRealVals + 2 * Φ.numSlits + 1) where
  toFun
    | .real j => ⟨j.1, by have := j.2; omega⟩
    | .slitRight i => ⟨Φ.numRealVals + 1 + 2 * (Φ.numSlits - 1 - i.1), by have := i.2; omega⟩
    | .slitLeft i => ⟨Φ.numRealVals + 2 + 2 * (Φ.numSlits - 1 - i.1), by have := i.2; omega⟩
  invFun m :=
    if hm : m.1 < Φ.numRealVals + 1 then .real ⟨m.1, hm⟩
    else
      let r := m.1 - (Φ.numRealVals + 1)
      let idx := Φ.numSlits - 1 - r / 2
      if r % 2 = 0 then .slitRight ⟨idx, by have := m.2; omega⟩
      else .slitLeft ⟨idx, by have := m.2; omega⟩
  left_inv t := by
    cases t with
    | real j => simp [j.2]
    | slitRight i =>
      have hi := i.2
      have h1 : ¬ (Φ.numRealVals + 1 + 2 * (Φ.numSlits - 1 - i.1) < Φ.numRealVals + 1) :=
        by omega
      simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, Nat.mul_mod_right, ↓reduceIte]
      exact congrArg TargetPerim.slitRight (Fin.ext (by dsimp only; omega))
    | slitLeft i =>
      have hi := i.2
      have h2 : ¬ (Φ.numRealVals + 2 + 2 * (Φ.numSlits - 1 - i.1) < Φ.numRealVals + 1) :=
        by omega
      have hm :
          (Φ.numRealVals + 2 + 2 * (Φ.numSlits - 1 - i.1) - (Φ.numRealVals + 1)) % 2 = 1 :=
        by omega
      simp only [h2, ↓reduceDIte, hm, one_ne_zero, ↓reduceIte]
      exact congrArg TargetPerim.slitLeft (Fin.ext (by dsimp only; omega))
  right_inv m := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact Fin.ext (by have := m.2; dsimp only; omega)
    · exact Fin.ext (by have := m.2; dsimp only; omega)

instance instFintypeTargetPerim : Fintype (TargetPerim Φ) :=
  Fintype.ofEquiv _ (targetValEquiv Φ).symm

theorem card_targetPerim :
    Fintype.card (TargetPerim Φ) = Φ.numRealVals + 1 + 2 * Φ.numSlits := by
  rw [Fintype.card_congr (targetValEquiv Φ), Fintype.card_fin]; omega

/-- Counterclockwise cyclic permutation along the boundary of `slitUpperSet`. -/
@[expose] def targetNext : Perm (TargetPerim Φ) :=
  (targetValEquiv Φ).symm.permCongr (finRotate (Φ.numRealVals + 2 * Φ.numSlits + 1))

private theorem targetNext_eq_of_val {a b : TargetPerim Φ}
    (h : (targetValEquiv Φ b).1 =
      ((targetValEquiv Φ a).1 + 1) % (Φ.numRealVals + 2 * Φ.numSlits + 1)) :
    Φ.targetNext a = b := by
  apply (targetValEquiv Φ).injective
  dsimp only [targetNext, Equiv.permCongr_apply, Equiv.symm_symm]
  rw [Equiv.apply_symm_apply]; apply Fin.ext
  rw [coe_finRotate (n := Φ.numRealVals + 2 * Φ.numSlits)]
  split_ifs with hlast
  · rw [hlast, Fin.val_last, Nat.mod_self] at h; exact h.symm
  · have : (targetValEquiv Φ a).1 ≠ Φ.numRealVals + 2 * Φ.numSlits :=
      fun h' ↦ hlast (Fin.ext h')
    have := (targetValEquiv Φ a).2; rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm

theorem targetNext_real_lt {j : Fin (Φ.numRealVals + 1)} (hj : j.1 < Φ.numRealVals) :
    Φ.targetNext (.real j) = .real ⟨j.1 + 1, Nat.add_lt_add_right hj 1⟩ :=
  targetNext_eq_of_val Φ (by
    change j.1 + 1 = (j.1 + 1) % _; exact (Nat.mod_eq_of_lt (by omega)).symm)

theorem targetNext_real_last_of_pos (hN : 0 < Φ.numSlits) :
    Φ.targetNext (.real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) =
      .slitRight ⟨Φ.numSlits - 1, Nat.sub_lt hN zero_lt_one⟩ :=
  targetNext_eq_of_val Φ (by
    simp only [targetValEquiv, Equiv.coe_fn_mk, Nat.sub_self, mul_zero, add_zero]
    exact (Nat.mod_eq_of_lt (by omega)).symm)

theorem targetNext_real_last_of_zero (hN : Φ.numSlits = 0) :
    Φ.targetNext (.real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) = .real 0 :=
  targetNext_eq_of_val Φ (by simp [targetValEquiv, hN])

@[simp] theorem targetNext_slitRight (i : Fin Φ.numSlits) :
    Φ.targetNext (.slitRight i) = .slitLeft i :=
  targetNext_eq_of_val Φ (by
    have hi := i.2; simp only [targetValEquiv, Equiv.coe_fn_mk]
    rw [Nat.mod_eq_of_lt (by omega)]; omega)

theorem targetNext_slitLeft_pos {i : Fin Φ.numSlits} (hi : 0 < i.1) :
    Φ.targetNext (.slitLeft i) = .slitRight ⟨i.1 - 1, by omega⟩ :=
  targetNext_eq_of_val Φ (by
    have hi2 := i.2; simp only [targetValEquiv, Equiv.coe_fn_mk]
    rw [Nat.mod_eq_of_lt (by omega)]; omega)

@[simp] theorem targetNext_slitLeft_zero (hN : 0 < Φ.numSlits) :
    Φ.targetNext (.slitLeft ⟨0, hN⟩) = .real 0 :=
  targetNext_eq_of_val Φ (by
    simp only [targetValEquiv, Equiv.coe_fn_mk, Fin.val_zero, tsub_zero]
    rw [show Φ.numRealVals + 2 + 2 * (Φ.numSlits - 1) + 1 =
      Φ.numRealVals + 2 * Φ.numSlits + 1 by omega, Nat.mod_self])

@[simp] theorem targetNext_inv_slitLeft (i : Fin Φ.numSlits) :
    Φ.targetNext⁻¹ (.slitLeft i) = .slitRight i :=
  Φ.targetNext.symm_apply_eq.mpr (Φ.targetNext_slitRight i).symm

theorem targetNext_inv_real_pos {j : Fin (Φ.numRealVals + 1)} (hj : 0 < j.1) :
    Φ.targetNext⁻¹ (.real j) = .real ⟨j.1 - 1, by omega⟩ :=
  Φ.targetNext.symm_apply_eq.mpr (by
    have h := Φ.targetNext_real_lt (j := ⟨j.1 - 1, by omega⟩) (by dsimp only; omega)
    rwa [show (⟨j.1 - 1 + 1, _⟩ : Fin (Φ.numRealVals + 1)) = j from
      Fin.ext (by dsimp only; omega), eq_comm] at h)

theorem targetNext_inv_real_zero_of_pos (hN : 0 < Φ.numSlits) :
    Φ.targetNext⁻¹ (.real 0) = .slitLeft ⟨0, hN⟩ :=
  Φ.targetNext.symm_apply_eq.mpr (Φ.targetNext_slitLeft_zero hN).symm

theorem targetNext_inv_real_zero_of_zero (hN : Φ.numSlits = 0) :
    Φ.targetNext⁻¹ (.real 0) = .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩ :=
  Φ.targetNext.symm_apply_eq.mpr (Φ.targetNext_real_last_of_zero hN).symm

theorem targetNext_inv_slitRight_lt {i : Fin Φ.numSlits} (hi : i.1 + 1 < Φ.numSlits) :
    Φ.targetNext⁻¹ (.slitRight i) = .slitLeft ⟨i.1 + 1, hi⟩ :=
  Φ.targetNext.symm_apply_eq.mpr (by
    simpa [Nat.add_sub_cancel] using (Φ.targetNext_slitLeft_pos (i := ⟨i.1 + 1, hi⟩)
      (Nat.succ_pos _)).symm)

theorem targetNext_inv_slitRight_last (hN : 0 < Φ.numSlits) :
    Φ.targetNext⁻¹ (.slitRight ⟨Φ.numSlits - 1, Nat.sub_lt hN zero_lt_one⟩) =
      .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩ :=
  Φ.targetNext.symm_apply_eq.mpr (Φ.targetNext_real_last_of_pos hN).symm

theorem targetNext_sameCycle (t₁ t₂ : TargetPerim Φ) : Φ.targetNext.SameCycle t₁ t₂ := by
  let n := Φ.numRealVals + 2 * Φ.numSlits + 1
  have hn : 2 ≤ n := by have := Φ.two_le_numRealVals; omega
  have hm (t : TargetPerim Φ) : targetValEquiv Φ t ∈ (finRotate n).support := by
    rw [support_finRotate_of_le hn]; exact Finset.mem_univ _
  have hsc := (isCycle_finRotate_of_le hn).sameCycle
    (mem_support.mp (hm t₁)) (mem_support.mp (hm t₂))
  simpa [targetNext] using
    (Equiv.Perm.sameCycle_permCongr (finRotate n) (targetValEquiv Φ).symm).mpr hsc

/-! ### 2. The Slit-Sphere Ribbon Graph, Conjugation, and Upper Indicator -/

/-- Face permutation on `Bool × Φ.Sheet × TargetPerim Φ`. -/
@[expose] def slitFacePerm : Perm (Bool × Φ.Sheet × TargetPerim Φ) where
  toFun p :=
    if p.1 then (true, p.2.1, Φ.targetNext p.2.2) else (false, p.2.1, Φ.targetNext⁻¹ p.2.2)
  invFun p :=
    if p.1 then (true, p.2.1, Φ.targetNext⁻¹ p.2.2) else (false, p.2.1, Φ.targetNext p.2.2)
  left_inv p := by rcases p with ⟨b, _⟩; cases b <;> simp
  right_inv p := by rcases p with ⟨b, _⟩; cases b <;> simp

/-- Underlying edge-reversal function on `Bool × Φ.Sheet × TargetPerim Φ`. -/
@[expose] def slitEdgeRevFun :
    Bool × Φ.Sheet × TargetPerim Φ → Bool × Φ.Sheet × TargetPerim Φ
  | (b, s, .real j) => (!b, Φ.realGluePerm j s, .real j)
  | (b, s, .slitRight i) => (b, Φ.slitGluePerm i s, .slitLeft i)
  | (b, s, .slitLeft i) => (b, (Φ.slitGluePerm i)⁻¹ s, .slitRight i)

/-- Edge-reversal involution on `Bool × Φ.Sheet × TargetPerim Φ`. -/
@[expose] def slitEdgeRev : Perm (Bool × Φ.Sheet × TargetPerim Φ) where
  toFun := slitEdgeRevFun Φ
  invFun := slitEdgeRevFun Φ
  left_inv p := by
    rcases p with ⟨b, s, t⟩
    cases t <;> [cases b <;> simp [slitEdgeRevFun]; simp [slitEdgeRevFun]; simp [slitEdgeRevFun]]
  right_inv p := by
    rcases p with ⟨b, s, t⟩
    cases t <;> [cases b <;> simp [slitEdgeRevFun]; simp [slitEdgeRevFun]; simp [slitEdgeRevFun]]

private theorem slitEdgeRev_mul_self : Φ.slitEdgeRev * Φ.slitEdgeRev = 1 :=
  Equiv.ext Φ.slitEdgeRev.left_inv

@[simp] theorem slitEdgeRev_real (b : Bool) (s : Φ.Sheet) (j : Fin (Φ.numRealVals + 1)) :
    Φ.slitEdgeRev (b, s, .real j) = (!b, Φ.realGluePerm j s, .real j) := rfl

@[simp] theorem slitEdgeRev_slitRight (b : Bool) (s : Φ.Sheet) (i : Fin Φ.numSlits) :
    Φ.slitEdgeRev (b, s, .slitRight i) = (b, Φ.slitGluePerm i s, .slitLeft i) := rfl

@[simp] theorem slitEdgeRev_slitLeft (b : Bool) (s : Φ.Sheet) (i : Fin Φ.numSlits) :
    Φ.slitEdgeRev (b, s, .slitLeft i) = (b, (Φ.slitGluePerm i)⁻¹ s, .slitRight i) := rfl

/-- The finite slit-sphere ribbon graph associated to `Φ : RealHolomorphicCover`. -/
@[expose] def slitSphereRG : RibbonGraph.{0} where
  D := Bool × Φ.Sheet × TargetPerim Φ
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Φ.slitEdgeRev * Φ.slitFacePerm⁻¹
  edgeRev := Φ.slitEdgeRev
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    refine ⟨Φ.slitEdgeRev.left_inv, fun ⟨b, s, t⟩ h ↦ ?_⟩
    cases t <;> [cases b <;> simp [slitEdgeRev, slitEdgeRevFun] at h;
      simp [slitEdgeRev, slitEdgeRevFun] at h; simp [slitEdgeRev, slitEdgeRevFun] at h]

theorem slitSphereRG_rot_mk (b : Bool) (s : Φ.Sheet) (t : TargetPerim Φ) :
    Φ.slitSphereRG.rot ((b, s, t) : Φ.slitSphereRG.D) =
      ((Φ.slitEdgeRev (Φ.slitFacePerm⁻¹ (b, s, t)) : Bool × Φ.Sheet × TargetPerim Φ) :
        Φ.slitSphereRG.D) := rfl

theorem slitSphereRG_facePerm_eq : Φ.slitSphereRG.facePerm = Φ.slitFacePerm := by
  rw [RibbonGraph.facePerm_def]
  change (Φ.slitEdgeRev * (Φ.slitEdgeRev * Φ.slitFacePerm⁻¹))⁻¹ = _
  rw [← mul_assoc, slitEdgeRev_mul_self, one_mul, inv_inv]

theorem slitSphereRG_D_def : Φ.slitSphereRG.D = (Bool × Φ.Sheet × TargetPerim Φ) := rfl

theorem slitSphereRG_rot_apply (d : Φ.slitSphereRG.D) :
    Φ.slitSphereRG.rot d = Φ.slitSphereRG.edgeRev (Φ.slitSphereRG.facePerm⁻¹ d) := by
  rw [Φ.slitSphereRG.facePerm_eq_rot_inv_mul_edgeRev, mul_inv_rev, inv_inv,
    Φ.slitSphereRG.edgeRev_inv, Perm.mul_apply, ← Perm.mul_apply,
    Φ.slitSphereRG.edgeRev_mul_self, Perm.one_apply]

theorem slitSphereRG_edgeCount :
    Φ.slitSphereRG.edgeCount = Fintype.card Φ.Sheet * (Φ.numRealVals + 1 + 2 * Φ.numSlits) := by
  have h2 := Φ.slitSphereRG.two_mul_edgeCount
  have hcard : Fintype.card Φ.slitSphereRG.D =
      2 * (Fintype.card Φ.Sheet * (Φ.numRealVals + 1 + 2 * Φ.numSlits)) := by
    change Fintype.card (Bool × Φ.Sheet × TargetPerim Φ) = _
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, Φ.card_targetPerim]
  omega

theorem slitSphereRG_faceOf_eq_iff (b₁ b₂ : Bool) (s₁ s₂ : Φ.Sheet) (t₁ t₂ : TargetPerim Φ) :
    Φ.slitSphereRG.faceOf ((b₁, s₁, t₁) : Φ.slitSphereRG.D) =
      Φ.slitSphereRG.faceOf ((b₂, s₂, t₂) : Φ.slitSphereRG.D) ↔ b₁ = b₂ ∧ s₁ = s₂ := by
  have hface := @RibbonGraph.faceOf_eq_faceOf_iff Φ.slitSphereRG
    ((b₁, s₁, t₁) : Φ.slitSphereRG.D) ((b₂, s₂, t₂) : Φ.slitSphereRG.D)
  refine hface.trans ?_
  have hsc : Φ.slitSphereRG.facePerm.SameCycle ((b₁, s₁, t₁) : Φ.slitSphereRG.D)
      ((b₂, s₂, t₂) : Φ.slitSphereRG.D) ↔
      Φ.slitFacePerm.SameCycle (b₁, s₁, t₁) (b₂, s₂, t₂) := by
    refine exists_congr fun k ↦ ?_
    have hk := congrArg
      (fun τ : Perm Φ.slitSphereRG.D ↦ (τ ^ k) ((b₁, s₁, t₁) : Φ.slitSphereRG.D))
      Φ.slitSphereRG_facePerm_eq
    exact (iff_of_eq (congrArg (· = ((b₂, s₂, t₂) : Φ.slitSphereRG.D)) hk)).trans Iff.rfl
  rw [hsc]
  have h1 (p : Bool × Φ.Sheet × TargetPerim Φ) : (Φ.slitFacePerm p).1 = p.1 := by
    rcases p with ⟨b, _, _⟩; cases b <;> rfl
  have h2 (p : Bool × Φ.Sheet × TargetPerim Φ) : (Φ.slitFacePerm p).2.1 = p.2.1 := by
    rcases p with ⟨b, _, _⟩; cases b <;> rfl
  refine ⟨fun h ↦ ⟨eq_of_sameCycle (f := fun p : Bool × Φ.Sheet × TargetPerim Φ ↦ p.1) h1 h,
    eq_of_sameCycle (f := fun p : Bool × Φ.Sheet × TargetPerim Φ ↦ p.2.1) h2 h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; obtain ⟨k, hk⟩ := Φ.targetNext_sameCycle t₁ t₂; cases b₁ with
  | false =>
    refine ⟨-k, ?_⟩; rw [zpow_neg, ← inv_zpow]
    exact (semiconj_zpow (g := fun t : TargetPerim Φ ↦ ((false, s₁, t) : Bool × _))
      (fun _ ↦ rfl) k t₁).symm.trans (by rw [hk])
  | true =>
    exact ⟨k, (semiconj_zpow (g := fun t : TargetPerim Φ ↦ ((true, s₁, t) : Bool × _))
      (fun _ ↦ rfl) k t₁).symm.trans (by rw [hk])⟩

theorem slitSphereRG_faceCount : Φ.slitSphereRG.faceCount = 2 * Fintype.card Φ.Sheet := by
  rw [RibbonGraph.faceCount_def]
  have heq : Fintype.card (Bool × Φ.Sheet) = Fintype.card Φ.slitSphereRG.Face :=
    Fintype.card_congr (Equiv.ofBijective
      (fun p : Bool × Φ.Sheet ↦ Φ.slitSphereRG.faceOf ((p.1, p.2, .real 0) : Φ.slitSphereRG.D))
      ⟨fun ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h ↦ by
        rcases (Φ.slitSphereRG_faceOf_eq_iff b₁ b₂ s₁ s₂ (.real 0) (.real 0)).mp h with
          ⟨rfl, rfl⟩
        rfl,
       fun f ↦ let ⟨d, hd⟩ := Φ.slitSphereRG.faceOf_surjective f
        ⟨(d.1, d.2.1), hd ▸
          (Φ.slitSphereRG_faceOf_eq_iff d.1 d.1 d.2.1 d.2.1 (.real 0) d.2.2).mpr ⟨rfl, rfl⟩⟩⟩)
  rw [← heq, Fintype.card_prod, Fintype.card_bool]

/-- Bool-sheet flip permutation on `Bool × Φ.Sheet × TargetPerim Φ`. -/
@[expose] def flipB : Perm (Bool × Φ.Sheet × TargetPerim Φ) where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv p := by rcases p with ⟨b, _⟩; cases b <;> rfl
  right_inv p := by rcases p with ⟨b, _⟩; cases b <;> rfl

/-- Complex conjugation involution on darts of `slitSphereRG Φ`. -/
@[expose] def slitConjD : Perm Φ.slitSphereRG.D :=
  (Φ.slitEdgeRev * Φ.flipB : Perm (Bool × Φ.Sheet × TargetPerim Φ))

theorem slitConjD_def :
    Φ.slitConjD = (Φ.slitEdgeRev * Φ.flipB : Perm (Bool × Φ.Sheet × TargetPerim Φ)) := rfl

private theorem slitEdgeRev_comm_flipB :
    Φ.slitEdgeRev * Φ.flipB = Φ.flipB * Φ.slitEdgeRev :=
  Equiv.ext fun ⟨b, s, t⟩ ↦ by cases t <;> cases b <;> rfl

theorem slitConjD_involutive : Function.Involutive Φ.slitConjD := fun p ↦ by
  let q : Bool × Φ.Sheet × TargetPerim Φ := p
  have hsq : Φ.slitEdgeRev * Φ.flipB * (Φ.slitEdgeRev * Φ.flipB) = 1 := by
    rw [mul_assoc Φ.slitEdgeRev, ← mul_assoc Φ.flipB, ← slitEdgeRev_comm_flipB,
      mul_assoc Φ.slitEdgeRev Φ.flipB Φ.flipB, ← mul_assoc Φ.slitEdgeRev,
      slitEdgeRev_mul_self, one_mul]
    exact Equiv.ext fun ⟨b, _⟩ ↦ by cases b <;> rfl
  exact congrArg (fun τ : Perm _ ↦ τ q) hsq

theorem slitConjD_edgeRev (d : Φ.slitSphereRG.D) :
    Φ.slitConjD (Φ.slitSphereRG.edgeRev d) = Φ.slitSphereRG.edgeRev (Φ.slitConjD d) := by
  let q : Bool × Φ.Sheet × TargetPerim Φ := d
  change (Φ.slitEdgeRev * Φ.flipB * Φ.slitEdgeRev) q =
    (Φ.slitEdgeRev * (Φ.slitEdgeRev * Φ.flipB)) q
  rw [mul_assoc Φ.slitEdgeRev, ← slitEdgeRev_comm_flipB, ← mul_assoc]

theorem slitConjD_rot (d : Φ.slitSphereRG.D) :
    Φ.slitConjD (Φ.slitSphereRG.rot d) = Φ.slitSphereRG.rot⁻¹ (Φ.slitConjD d) := by
  let q : Bool × Φ.Sheet × TargetPerim Φ := d
  have he_inv : Φ.slitEdgeRev⁻¹ = Φ.slitEdgeRev :=
    inv_eq_iff_mul_eq_one.mpr (slitEdgeRev_mul_self Φ)
  have hmul : Φ.slitEdgeRev * Φ.flipB * (Φ.slitEdgeRev * Φ.slitFacePerm⁻¹) =
      (Φ.slitEdgeRev * Φ.slitFacePerm⁻¹)⁻¹ * (Φ.slitEdgeRev * Φ.flipB) := by
    calc Φ.slitEdgeRev * Φ.flipB * (Φ.slitEdgeRev * Φ.slitFacePerm⁻¹)
        = (Φ.flipB * Φ.slitEdgeRev) * (Φ.slitEdgeRev * Φ.slitFacePerm⁻¹) := by
            rw [slitEdgeRev_comm_flipB]
      _ = Φ.flipB * ((Φ.slitEdgeRev * Φ.slitEdgeRev) * Φ.slitFacePerm⁻¹) := by
            simp only [mul_assoc]
      _ = Φ.flipB * Φ.slitFacePerm⁻¹ := by rw [slitEdgeRev_mul_self, one_mul]
      _ = Φ.slitFacePerm * Φ.flipB := Equiv.ext fun ⟨b, s, t⟩ ↦ by cases b <;> rfl
      _ = Φ.slitFacePerm * ((Φ.slitEdgeRev * Φ.slitEdgeRev) * Φ.flipB) := by
            rw [slitEdgeRev_mul_self, one_mul]
      _ = (Φ.slitEdgeRev * Φ.slitFacePerm⁻¹)⁻¹ * (Φ.slitEdgeRev * Φ.flipB) := by
            rw [mul_inv_rev, inv_inv, he_inv]; simp only [mul_assoc]
  exact congrArg (fun τ : Perm _ ↦ τ q) hmul

/-- Source upper-hemisphere indicator of the left face of a dart in `slitSphereRG Φ`. -/
@[expose] def slitInUpper (d : Φ.slitSphereRG.D) : Bool :=
  if d.1 then Φ.inUpperSheet d.2.1 else !Φ.inUpperSheet d.2.1

theorem slitInUpper_def (d : Φ.slitSphereRG.D) :
    Φ.slitInUpper d = if d.1 then Φ.inUpperSheet d.2.1 else !Φ.inUpperSheet d.2.1 := rfl

@[simp] theorem slitInUpper_true (s : Φ.Sheet) (t : TargetPerim Φ) :
    Φ.slitInUpper ((true, s, t) : Φ.slitSphereRG.D) = Φ.inUpperSheet s := rfl

@[simp] theorem slitInUpper_false (s : Φ.Sheet) (t : TargetPerim Φ) :
    Φ.slitInUpper ((false, s, t) : Φ.slitSphereRG.D) = !Φ.inUpperSheet s := rfl

theorem slitInUpper_facePerm (d : Φ.slitSphereRG.D) :
    Φ.slitInUpper (Φ.slitSphereRG.facePerm d) = Φ.slitInUpper d := by
  rw [slitSphereRG_facePerm_eq]; rcases d with ⟨b, s, t⟩; cases b <;> rfl

theorem slitInUpper_edgeRev_conjD (d : Φ.slitSphereRG.D) :
    Φ.slitInUpper (Φ.slitSphereRG.edgeRev (Φ.slitConjD d)) = !Φ.slitInUpper d := by
  let q : Bool × Φ.Sheet × TargetPerim Φ := d
  change Φ.slitInUpper ((Φ.slitEdgeRev * (Φ.slitEdgeRev * Φ.flipB)) q) = !Φ.slitInUpper q
  rw [← mul_assoc, slitEdgeRev_mul_self, one_mul]
  rcases q with ⟨b, s, t⟩; cases b <;> simp [flipB, slitInUpper]

theorem slitRealDart_iff (d : Φ.slitSphereRG.D) :
    Φ.slitConjD d = d ↔ Φ.slitInUpper (Φ.slitSphereRG.edgeRev d) ≠ Φ.slitInUpper d := by
  obtain ⟨b, s, t, rfl⟩ : ∃ b s t, d = ((b, s, t) : Φ.slitSphereRG.D) := ⟨d.1, d.2.1, d.2.2, rfl⟩
  cases t with
  | real j =>
    have hlhs : (Φ.slitConjD ((b, s, .real j) : Φ.slitSphereRG.D) =
        ((b, s, .real j) : Φ.slitSphereRG.D)) ↔ Φ.realGluePerm j s = s := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hs := congrArg (fun x : Φ.slitSphereRG.D ↦ x.2.1) h
        cases b <;> exact hs
      · cases b <;> exact congrArg (fun x ↦ ((_, x, TargetPerim.real j) : Φ.slitSphereRG.D)) h
    have hiu1 : Φ.slitInUpper (Φ.slitSphereRG.edgeRev ((b, s, .real j) : Φ.slitSphereRG.D)) =
        if !b then Φ.inUpperSheet (Φ.realGluePerm j s) else !Φ.inUpperSheet (Φ.realGluePerm j s) :=
      rfl
    have hiu2 : Φ.slitInUpper ((b, s, .real j) : Φ.slitSphereRG.D) =
        if b then Φ.inUpperSheet s else !Φ.inUpperSheet s := rfl
    rw [hlhs, hiu1, hiu2, ← Φ.inUpperSheet_realGluePerm_eq_iff j s]
    cases b <;> cases Φ.inUpperSheet (Φ.realGluePerm j s) <;> cases Φ.inUpperSheet s <;> decide
  | slitRight i =>
    have hconj : Φ.slitConjD ((b, s, .slitRight i) : Φ.slitSphereRG.D) =
        ((!b, Φ.slitGluePerm i s, .slitLeft i) : Φ.slitSphereRG.D) := by cases b <;> rfl
    have hev : Φ.slitSphereRG.edgeRev ((b, s, .slitRight i) : Φ.slitSphereRG.D) =
        ((b, Φ.slitGluePerm i s, .slitLeft i) : Φ.slitSphereRG.D) := rfl
    rw [hconj, hev]
    have hiu : Φ.slitInUpper ((b, Φ.slitGluePerm i s, .slitLeft i) : Φ.slitSphereRG.D) =
        Φ.slitInUpper ((b, s, .slitRight i) : Φ.slitSphereRG.D) := by
      cases b <;> simp [slitInUpper, Φ.inUpperSheet_slitGluePerm]
    rw [hiu]
    refine iff_of_false (fun h ↦ ?_) (not_not.mpr rfl)
    have hb := congrArg (fun x : Φ.slitSphereRG.D ↦ x.1) h
    cases b <;> simp at hb
  | slitLeft i =>
    have hconj : Φ.slitConjD ((b, s, .slitLeft i) : Φ.slitSphereRG.D) =
        ((!b, (Φ.slitGluePerm i)⁻¹ s, .slitRight i) : Φ.slitSphereRG.D) := by cases b <;> rfl
    have hev : Φ.slitSphereRG.edgeRev ((b, s, .slitLeft i) : Φ.slitSphereRG.D) =
        ((b, (Φ.slitGluePerm i)⁻¹ s, .slitRight i) : Φ.slitSphereRG.D) := rfl
    rw [hconj, hev]
    have hinv : Φ.inUpperSheet ((Φ.slitGluePerm i)⁻¹ s) = Φ.inUpperSheet s := by
      have h := (Φ.inUpperSheet_slitGluePerm i ((Φ.slitGluePerm i)⁻¹ s)).symm
      rwa [Perm.inv_def, Equiv.apply_symm_apply] at h
    have hiu : Φ.slitInUpper ((b, (Φ.slitGluePerm i)⁻¹ s, .slitRight i) : Φ.slitSphereRG.D) =
        Φ.slitInUpper ((b, s, .slitLeft i) : Φ.slitSphereRG.D) := by
      cases b
      · rw [slitInUpper_false, slitInUpper_false, hinv]
      · rw [slitInUpper_true, slitInUpper_true, hinv]
    rw [hiu]
    refine iff_of_false (fun h ↦ ?_) (not_not.mpr rfl)
    have hb := congrArg (fun x : Φ.slitSphereRG.D ↦ x.1) h
    cases b <;> simp at hb

theorem slitConjD_eq_self_iff (b : Bool) (s : Φ.Sheet) (t : TargetPerim Φ) :
    Φ.slitConjD ((b, s, t) : Φ.slitSphereRG.D) = ((b, s, t) : Φ.slitSphereRG.D) ↔
      ∃ j : Fin (Φ.numRealVals + 1), t = .real j ∧ Φ.realGluePerm j s = s := by
  cases t with
  | real j =>
    have hconj : Φ.slitConjD ((b, s, .real j) : Φ.slitSphereRG.D) =
        ((b, Φ.realGluePerm j s, .real j) : Φ.slitSphereRG.D) := by cases b <;> rfl
    rw [hconj]
    exact ⟨fun h ↦ ⟨j, rfl, (Prod.mk.inj (Prod.mk.inj h).2).1⟩,
      fun ⟨_, hj, hs⟩ ↦ by cases hj; exact congrArg (fun x ↦ (b, x, TargetPerim.real j)) hs⟩
  | slitRight i =>
    have hconj : Φ.slitConjD ((b, s, .slitRight i) : Φ.slitSphereRG.D) =
        ((!b, Φ.slitGluePerm i s, .slitLeft i) : Φ.slitSphereRG.D) := by cases b <;> rfl
    rw [hconj]
    refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ by cases h⟩
    have hb := congrArg (fun x : Φ.slitSphereRG.D ↦ x.1) h
    cases b <;> simp at hb
  | slitLeft i =>
    have hconj : Φ.slitConjD ((b, s, .slitLeft i) : Φ.slitSphereRG.D) =
        ((!b, (Φ.slitGluePerm i)⁻¹ s, .slitRight i) : Φ.slitSphereRG.D) := by cases b <;> rfl
    rw [hconj]
    refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ by cases h⟩
    have hb := congrArg (fun x : Φ.slitSphereRG.D ↦ x.1) h
    cases b <;> simp at hb

/-- Predicate identifying the non-slit (real) darts of `slitSphereRG Φ`. -/
@[expose] def isRealDart (d : Φ.slitSphereRG.D) : Bool :=
  match d.2.2 with | .real _ => true | _ => false

theorem isRealDart_def (d : Φ.slitSphereRG.D) :
    Φ.isRealDart d = match d.2.2 with | .real _ => true | _ => false := rfl

theorem isRealDart_eq_true_iff (d : Φ.slitSphereRG.D) :
    Φ.isRealDart d = true ↔ ∃ j : Fin (Φ.numRealVals + 1), d.2.2 = .real j := by
  cases h : d.2.2 <;> simp [isRealDart, h]

@[simp] theorem isRealDart_real (b : Bool) (s : Φ.Sheet) (j : Fin (Φ.numRealVals + 1)) :
    Φ.isRealDart ((b, s, .real j) : Φ.slitSphereRG.D) = true := rfl
@[simp] theorem isRealDart_slitRight (b : Bool) (s : Φ.Sheet) (i : Fin Φ.numSlits) :
    Φ.isRealDart ((b, s, .slitRight i) : Φ.slitSphereRG.D) = false := rfl
@[simp] theorem isRealDart_slitLeft (b : Bool) (s : Φ.Sheet) (i : Fin Φ.numSlits) :
    Φ.isRealDart ((b, s, .slitLeft i) : Φ.slitSphereRG.D) = false := rfl

@[simp] theorem isRealDart_edgeRev (d : Φ.slitSphereRG.D) :
    Φ.isRealDart (Φ.slitSphereRG.edgeRev d) = Φ.isRealDart d := by
  obtain ⟨b, s, t, rfl⟩ : ∃ b s t, d = ((b, s, t) : Φ.slitSphereRG.D) := ⟨d.1, d.2.1, d.2.2, rfl⟩
  cases t <;> rfl

@[simp] theorem isRealDart_conjD (d : Φ.slitSphereRG.D) :
    Φ.isRealDart (Φ.slitConjD d) = Φ.isRealDart d := by
  obtain ⟨b, s, t, rfl⟩ : ∃ b s t, d = ((b, s, t) : Φ.slitSphereRG.D) := ⟨d.1, d.2.1, d.2.2, rfl⟩
  cases t <;> cases b <;> rfl

/-! ### 3. Local Monodromy Loops and Real-Dart First-Return Orbits -/

theorem minimalPeriod_of_fin {α β : Type} [Finite α] [Finite β] (σ : Perm α)
    (τ : Perm β) (c : ℕ) (hc : 0 < c) (f : α → Fin c → β)
    (hf_inj : ∀ a₁ a₂ k₁ k₂, f a₁ k₁ = f a₂ k₂ → a₁ = a₂ ∧ k₁ = k₂)
    (hstep : ∀ a (k : Fin c), τ (f a k) =
      if h : k.1 + 1 < c then f a ⟨k.1 + 1, h⟩ else f (σ a) ⟨0, hc⟩) :
    (∀ a₁ a₂ k₁ k₂, τ.SameCycle (f a₁ k₁) (f a₂ k₂) ↔ σ.SameCycle a₁ a₂) ∧
      (∀ a, Function.minimalPeriod τ (f a ⟨0, hc⟩) = c * Function.minimalPeriod σ a) := by
  have h2 (m : ℕ) (hm : m < c) (x : α) : (τ ^ m) (f x ⟨0, hc⟩) = f x ⟨m, hm⟩ := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih (Nat.lt_of_succ_lt hm), hstep]; simp [hm]
  have h1 (n : ℕ) (a : α) : (τ ^ (c * n)) (f a ⟨0, hc⟩) = f ((σ ^ n) a) ⟨0, hc⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show c * (n + 1) = 1 + (c - 1 + c * n) by rw [mul_add, mul_one]; omega, pow_add,
        Perm.mul_apply, pow_add, Perm.mul_apply, ih, h2 (c - 1) (by omega), pow_one, hstep,
        dite_eq_right (by dsimp only; omega), pow_succ', Perm.mul_apply]
  have hrun (n : ℕ) (r : Fin c) (a : α) :
      (τ ^ (c * n + r.1)) (f a ⟨0, hc⟩) = f ((σ ^ n) a) r := by
    rw [add_comm (c * n) r.1, pow_add, Perm.mul_apply, h1 n a, h2 r.1 r.2]
  have hsc : ∀ a₁ a₂ k₁ k₂, τ.SameCycle (f a₁ k₁) (f a₂ k₂) ↔ σ.SameCycle a₁ a₂ := by
    intro a₁ a₂ k₁ k₂
    have h0 (a : α) (k : Fin c) : τ.SameCycle (f a ⟨0, hc⟩) (f a k) :=
      ⟨(k.1 : ℤ), by rw [zpow_natCast]; simpa using hrun 0 k a⟩
    suffices hs : ∀ a₁ a₂, τ.SameCycle (f a₁ ⟨0, hc⟩) (f a₂ ⟨0, hc⟩) ↔ σ.SameCycle a₁ a₂ from
      ⟨fun h ↦ (hs a₁ a₂).mp ((h0 a₁ k₁).trans (h.trans (h0 a₂ k₂).symm)),
       fun h ↦ (h0 a₁ k₁).symm.trans (((hs a₁ a₂).mpr h).trans (h0 a₂ k₂))⟩
    intro a₁ a₂; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨m, -, hm⟩ :=
        h.exists_pos_pow_eq_of_mem_periodicPts (σ := τ) (τ.injective.mem_periodicPts _)
      rw [show m = c * (m / c) + m % c from (Nat.div_add_mod m c).symm] at hm
      obtain ⟨ha, _⟩ := hf_inj _ _ _ _ ((hrun (m / c) ⟨m % c, Nat.mod_lt m hc⟩ a₁).symm.trans hm)
      exact ⟨(m / c : ℕ), by rw [zpow_natCast]; exact ha⟩
    · obtain ⟨n, -, hn⟩ :=
        h.exists_pos_pow_eq_of_mem_periodicPts (σ := σ) (σ.injective.mem_periodicPts _)
      exact ⟨(c * n : ℕ), by rw [zpow_natCast]; simpa [hn] using hrun n ⟨0, hc⟩ a₁⟩
  refine ⟨hsc, fun a ↦ ?_⟩
  let pσ := Function.minimalPeriod σ a
  obtain ⟨m₀, hm₀, hm₀_pt⟩ := σ.injective.mem_periodicPts a
  have hper : Function.IsPeriodicPt τ (c * pσ) (f a ⟨0, hc⟩) := by
    change (τ ^ (c * pσ)) (f a ⟨0, hc⟩) = f a ⟨0, hc⟩; rw [← Nat.add_zero (c * pσ)]
    exact (hrun pσ ⟨0, hc⟩ a).trans (congrArg (fun x ↦ f x ⟨0, hc⟩)
      (Function.isPeriodicPt_minimalPeriod σ a))
  refine Nat.le_antisymm (Nat.le_of_dvd (Nat.mul_pos hc (hm₀_pt.minimalPeriod_pos hm₀))
    hper.minimalPeriod_dvd) ?_
  let pτ := Function.minimalPeriod τ (f a ⟨0, hc⟩)
  have hpτ_eq : (τ ^ pτ) (f a ⟨0, hc⟩) = f a ⟨0, hc⟩ := Function.isPeriodicPt_minimalPeriod τ _
  have hdiv : pτ = c * (pτ / c) + pτ % c := (Nat.div_add_mod pτ c).symm
  rw [hdiv] at hpτ_eq
  obtain ⟨ha, hk⟩ := hf_inj _ _ _ _
    ((hrun (pτ / c) ⟨pτ % c, Nat.mod_lt pτ hc⟩ a).symm.trans hpτ_eq)
  have hmod : pτ % c = 0 := congrArg Fin.val hk
  have hpτ_pos : 0 < pτ := hper.minimalPeriod_pos (Nat.mul_pos hc (hm₀_pt.minimalPeriod_pos hm₀))
  have hq_pos : 0 < pτ / c := Nat.pos_of_ne_zero fun hq0 ↦ by
    rw [hq0, mul_zero, zero_add, hmod] at hdiv; exact hpτ_pos.ne' hdiv
  exact (Nat.mul_le_mul_left c (Nat.le_of_dvd hq_pos (Function.IsPeriodicPt.minimalPeriod_dvd ha))
    ).trans_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod))

/-- Sheet monodromy loop around the finite real branch value `Φ.realVal m`. -/
@[expose] def realGlueLoop (m : Fin Φ.numRealVals) : Perm Φ.Sheet :=
  Φ.realGluePerm ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩ *
    Φ.realGluePerm ⟨m.1, Nat.lt_succ_of_lt m.2⟩

theorem realGlueLoop_spec (m : Fin Φ.numRealVals) :
    let ym : ℝ := (Φ.realVal m).1
    let jL : Fin (Φ.numRealVals + 1) := ⟨m.1, Nat.lt_succ_of_lt m.2⟩
    let jR : Fin (Φ.numRealVals + 1) := ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩
    ∃ orig : Φ.Sheet → {p : OnePoint ℂ // Φ.map p = ((ym : ℂ) : OnePoint ℂ)},
      Function.Surjective orig ∧
      (∀ s₁ s₂ : Φ.Sheet, (realGlueLoop Φ m).SameCycle s₁ s₂ ↔ orig s₁ = orig s₂) ∧
      (∀ s : Φ.Sheet,
        Function.minimalPeriod (realGlueLoop Φ m) s = localMultiplicity Φ.map (orig s).1) ∧
      (∀ (s : Φ.Sheet) (g : ℝ → OnePoint ℂ),
        (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : ym + r ∈ Φ.realIntervalSet jR,
          g r = Φ.liftRealStrip jR s ⟨((ym + r : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
        Tendsto g (𝓝[>] 0) (𝓝 (orig s).1)) ∧
      (∀ (s : Φ.Sheet) (g : ℝ → OnePoint ℂ),
        (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : ym - r ∈ Φ.realIntervalSet jL,
          g r = Φ.liftRealStrip jL s ⟨((ym - r : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
        Tendsto g (𝓝[>] 0) (𝓝 (orig s).1)) := by
  intro ym jL jR
  obtain ⟨F⟩ := Φ.nonempty_powerChartFamily ((ym : ℂ) : OnePoint ℂ)
    (IsManifold.subset_maximalAtlas (Or.inl rfl)) (by simp)
  let gapL : ℝ := if _ : 0 < m.1 then ym - (Φ.realVal ⟨m.1 - 1, by omega⟩).1 else 1
  let gapR : ℝ :=
    if _ : m.1 + 1 < Φ.numRealVals then (Φ.realVal ⟨m.1 + 1, by assumption⟩).1 - ym else 1
  have hgapL : 0 < gapL := by
    dsimp only [gapL]; split_ifs
    · exact sub_pos.mpr (Φ.realVal.strictMono (Fin.mk_lt_mk.mpr (by omega)))
    · norm_num
  have hgapR : 0 < gapR := by
    dsimp only [gapR]; split_ifs
    · exact sub_pos.mpr (Φ.realVal.strictMono (Fin.mk_lt_mk.mpr (by omega)))
    · norm_num
  let ρ : ℝ := min (F.δ / 2) (min (Φ.baseIm / 2) (min (gapL / 2) (gapR / 2)))
  have hρ0 : 0 < ρ := lt_min (half_pos F.hδ)
    (lt_min (half_pos Φ.baseIm_pos) (lt_min (half_pos hgapL) (half_pos hgapR)))
  have hρ : ρ < F.δ := (min_le_left _ _).trans_lt (half_lt_self F.hδ)
  have hρ_im : ρ < Φ.baseIm :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self Φ.baseIm_pos)
  have hρ_L : ρ < gapL :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt
      (half_lt_self hgapL)
  have hρ_R : ρ < gapR :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self hgapR)
  have hmemR {r : ℝ} (hr0 : 0 < r) (hr : r ≤ ρ) : ym + r ∈ Φ.realIntervalSet jR := by
    have hr_gap : r < gapR := hr.trans_lt hρ_R
    rw [Φ.realIntervalSet_def]; dsimp only [jR]; rw [dite_eq_right (Nat.succ_ne_zero m.1)]
    by_cases hK : m.1 + 1 < Φ.numRealVals
    · rw [dite_eq_left hK]; dsimp only [gapR] at hr_gap; rw [dite_eq_left hK] at hr_gap
      exact ⟨by simp only [Nat.add_sub_cancel]; linarith, by linarith⟩
    · rw [dite_eq_right hK]
      rw [Set.mem_Ioi, show (⟨Φ.numRealVals - 1, by have := Φ.two_le_numRealVals; omega⟩ :
        Fin Φ.numRealVals) = m from Fin.ext (by dsimp only; have := m.2; omega)]
      linarith
  have hmemL {r : ℝ} (hr0 : 0 < r) (hr : r ≤ ρ) : ym - r ∈ Φ.realIntervalSet jL := by
    have hr_gap : r < gapL := hr.trans_lt hρ_L
    rw [Φ.realIntervalSet_def]; dsimp only [jL]; by_cases h0 : m.1 = 0
    · rw [dite_eq_left h0, Set.mem_Iio,
        ← (Fin.ext h0 : m = ⟨0, by have := Φ.two_le_numRealVals; omega⟩)]
      linarith
    · rw [dite_eq_right h0, dite_eq_left m.2]; dsimp only [gapL] at hr_gap
      rw [dite_eq_left (Nat.pos_of_ne_zero h0)] at hr_gap
      exact ⟨by linarith, by simp only [Fin.eta]; linarith⟩
  let w (t : ℝ) : ℂ := (ym : ℂ) + (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hw_cont : Continuous w := continuous_const.add (continuous_const.mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have htc (t : ℝ) : Φ.targetCircle F ρ 0 t = (w t : OnePoint ℂ) := by simp [targetCircle_def, w]
  have hw_re (t : ℝ) : (w t).re = ym + ρ * Real.cos t := by simp [w, Complex.exp_ofReal_mul_I_re]
  have hw_im (t : ℝ) : (w t).im = ρ * Real.sin t := by simp [w, Complex.exp_ofReal_mul_I_im]
  have hw_im_abs (t : ℝ) : |(w t).im| < Φ.baseIm := by
    rw [hw_im, abs_mul, abs_of_pos hρ0]
    exact (mul_le_of_le_one_right hρ0.le (Real.abs_sin_le_one t)).trans_lt hρ_im
  have hw_stripR {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 4)) : w t ∈ Φ.realStrip jR :=
    ⟨hw_re t ▸ hmemR (mul_pos hρ0 (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩))
      (mul_le_of_le_one_right hρ0.le (Real.cos_le_one t)), hw_im_abs t⟩
  have hw_upper {t : ℝ} (ht : t ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) :
      w t ∈ Φ.slitUpperSet := by
    refine ⟨?_, fun hm ↦ ?_⟩
    · change 0 < (w t).im
      rw [hw_im]; exact mul_pos hρ0 (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos]))
    rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩
    linarith [(Φ.raySlope_of_mem_slitRay hi).1, (abs_lt.mp (hw_im_abs t)).2]
  have hw_stripL {t : ℝ} (ht : t ∈ Set.Icc (3 * Real.pi / 4) Real.pi) :
      w t ∈ Φ.realStrip jL := by
    have hre_eq : (w t).re = ym - ρ * Real.cos (Real.pi - t) := by
      rw [hw_re, Real.cos_pi_sub]; ring
    exact ⟨hre_eq ▸ hmemL (mul_pos hρ0 (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1, Real.pi_pos]⟩))
      (mul_le_of_le_one_right hρ0.le (Real.cos_le_one (Real.pi - t))), hw_im_abs t⟩
  have hReg_up (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) :
      Φ.targetCircle F ρ 0 t ∉ Φ.map.branchValues := by
    rw [htc]; by_cases h1 : t ≤ Real.pi / 4
    · exact Φ.realStrip_notMem_branchValues (hw_stripR ⟨ht.1, h1⟩)
    · by_cases h2 : t ≤ 3 * Real.pi / 4
      · exact Φ.slitUpperSet_notMem_branchValues (hw_upper ⟨(not_le.mp h1).le, h2⟩)
      · exact Φ.realStrip_notMem_branchValues (hw_stripL ⟨(not_le.mp h2).le, ht.2⟩)
  have hw0_eq : w 0 = ((ym + ρ : ℝ) : ℂ) := by simp [w]
  have hwpi_eq : w Real.pi = ((ym - ρ : ℝ) : ℂ) := by
    dsimp only [w]; rw [Complex.exp_pi_mul_I]; push_cast; ring
  have hw0_mem : w 0 ∈ Φ.realStrip jR := hw_stripR ⟨le_rfl, by positivity⟩
  have hReg0 : Φ.targetCircle F ρ 0 0 ∉ Φ.map.branchValues := hReg_up 0 ⟨le_rfl, Real.pi_pos.le⟩
  let E₀ : Φ.Sheet ≃ {p : OnePoint ℂ // Φ.map p = Φ.targetCircle F ρ 0 0} :=
    (Φ.realStripEquiv jR ⟨w 0, hw0_mem⟩).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [htc 0])
  let u_of (s : Φ.Sheet) : Φ.LoopIdx ((ym : ℂ) : OnePoint ℂ) :=
    (Φ.loopStartEquiv F hρ0 hρ 0 hReg0).symm (E₀ s)
  have hu0 (s : Φ.Sheet) :
      Φ.liftCircle F ρ 0 (u_of s) 0 = Φ.liftRealStrip jR s ⟨w 0, hw0_mem⟩ := by
    have hv := congrArg Subtype.val ((Φ.loopStartEquiv F hρ0 hρ 0 hReg0).apply_symm_apply (E₀ s))
    rw [Φ.loopStartEquiv_apply_val] at hv
    exact hv.trans (Φ.realStripEquiv_apply_val jR ⟨w 0, hw0_mem⟩ s)
  have hpi_val (s : Φ.Sheet) : Φ.liftCircle F ρ 0 (u_of s) Real.pi =
      Φ.liftRealStrip jL s ⟨((ym - ρ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem (hmemL hρ0 le_rfl)⟩ := by
    have hs1 := Φ.liftCircle_step_chart F hρ0 hρ 0 (u_of s) (a := 0) (b := Real.pi / 4)
      (by positivity) (fun _ hz ↦ Φ.realStrip_notMem_branchValues hz)
      (Φ.liftRealStrip jR s) (Φ.map_liftRealStrip jR s) hw_cont htc (fun _ ht ↦ hw_stripR ht)
      (hu0 s)
    have him1 : 0 < (w (Real.pi / 4)).im := by
      rw [hw_im]; exact mul_pos hρ0 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by linarith [Real.pi_pos]))
    have hs2 := Φ.liftCircle_step_chart F hρ0 hρ 0 (u_of s) (a := Real.pi / 4)
      (b := 3 * Real.pi / 4) (by linarith [Real.pi_pos])
      (fun _ hz ↦ Φ.slitUpperSet_notMem_branchValues hz) (Φ.secUpper s) (Φ.map_secUpper s)
      hw_cont htc (fun _ ht ↦ hw_upper ht) (hs1.trans (Φ.liftRealStrip_eq_secUpper jR s _ him1))
    have him2 : 0 < (w (3 * Real.pi / 4)).im := by
      rw [hw_im]; exact mul_pos hρ0 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by linarith [Real.pi_pos]))
    have hs3 := Φ.liftCircle_step_chart F hρ0 hρ 0 (u_of s) (a := 3 * Real.pi / 4) (b := Real.pi)
      (by linarith [Real.pi_pos]) (fun _ hz ↦ Φ.realStrip_notMem_branchValues hz)
      (Φ.liftRealStrip jL s) (Φ.map_liftRealStrip jL s) hw_cont htc (fun _ ht ↦ hw_stripL ht)
      (hs2.trans (Φ.liftRealStrip_eq_secUpper jL s _ him2).symm)
    exact hs3.trans (congrArg (Φ.liftRealStrip jL s) (Subtype.ext hwpi_eq))
  have hconj_tc (t : ℝ) :
      RealDessin.conjProj (Φ.targetCircle F ρ 0 (2 * Real.pi - t)) = Φ.targetCircle F ρ 0 t := by
    rw [htc, htc, RealDessin.conjProj_coe]; congr 1; dsimp only [w]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
    congr 2; rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨-1, ?_⟩; push_cast; ring
  have hloop (s : Φ.Sheet) :
      Φ.liftCircle F ρ 0 (u_of s) (2 * Real.pi) = (E₀ (realGlueLoop Φ m s)).1 := by
    have h2pi := Φ.liftCircle_two_pi_of_conj_pi F hρ0 hρ 0 hReg_up hconj_tc
      (u_of s) (u_of (Φ.realGluePerm jL s)) (by
        rw [hpi_val, hpi_val]
        simpa using Φ.conjProj_liftRealStrip jL s
          ⟨((ym - ρ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem (hmemL hρ0 le_rfl)⟩)
    rw [h2pi, hu0]
    have hc0 :=
      Φ.conjProj_liftRealStrip jR (Φ.realGluePerm jR (Φ.realGluePerm jL s)) ⟨w 0, hw0_mem⟩
    rw [Φ.realGluePerm_apply_apply] at hc0
    have hw0_conj : (⟨starRingEnd ℂ (w 0), Φ.conj_mem_realStrip hw0_mem⟩ : Φ.realStrip jR) =
        ⟨w 0, hw0_mem⟩ := Subtype.ext (by simp [hw0_eq])
    rw [hw0_conj] at hc0
    exact hc0.symm ▸ (Φ.realStripEquiv_apply_val jR ⟨w 0, hw0_mem⟩ _).symm
  obtain ⟨_, _, hsurj, hsc, hmp⟩ := Φ.monodromy_package F hρ0 hρ 0 hReg0 E₀ (realGlueLoop Φ m) hloop
  have hrad_gen (t_ang : ℝ) (u : Φ.LoopIdx ((ym : ℂ) : OnePoint ℂ))
      (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) (x_rad : ℝ → ℝ) (hx_cont : Continuous x_rad)
      (hx_mem : ∀ r ∈ Set.Ioc 0 ρ, x_rad r ∈ Φ.realIntervalSet j)
      (hmap_rad : ∀ r : ℝ,
        ((ym : ℂ) + (r : ℂ) * Complex.exp ((((0 + t_ang) : ℝ) : ℂ) * Complex.I)) = (x_rad r : ℂ))
      (hend : Φ.liftRealStrip j s ⟨(x_rad ρ : ℂ), Φ.coe_mem_realStrip_of_mem
        (hx_mem ρ ⟨hρ0, le_rfl⟩)⟩ = Φ.liftCircle F ρ 0 u t_ang) {g : ℝ → OnePoint ℂ}
      (hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : x_rad r ∈ Φ.realIntervalSet j,
        g r = Φ.liftRealStrip j s ⟨(x_rad r : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) :
      Tendsto g (𝓝[>] 0) (𝓝 u.1.1) := by
    let g₀ (r : ℝ) : OnePoint ℂ := if hr : r ∈ Set.Ioc 0 ρ then
        Φ.liftRealStrip j s ⟨(x_rad r : ℂ), Φ.coe_mem_realStrip_of_mem (hx_mem r hr)⟩ else ∞
    have hg₀_cont : ContinuousOn g₀ (Set.Ioc 0 ρ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((Φ.liftRealStrip j s).continuous.comp (Continuous.subtype_mk
        (Complex.continuous_ofReal.comp (hx_cont.comp continuous_subtype_val)) _)).congr
        fun r ↦ by
          dsimp only [Function.comp_apply, Set.domRestrict_apply, g₀]; rw [dite_eq_left r.2]
    have htend₀ := Φ.tendsto_radial_of_liftCircle F hρ0 hρ 0 t_ang u hg₀_cont
      (fun r hr ↦ by
        rw [OnePoint.affineChart_coe, OnePoint.affineChart_symm_apply, hmap_rad r]
        exact Φ.realStrip_notMem_branchValues (Φ.coe_mem_realStrip_of_mem (hx_mem r hr)))
      (fun r hr ↦ by
        simp only [g₀, hr, ↓reduceDIte, Φ.map_liftRealStrip]
        rw [OnePoint.affineChart_coe, OnePoint.affineChart_symm_apply, hmap_rad r])
      (by simp only [g₀, Set.mem_Ioc, hρ0, le_rfl, and_self, ↓reduceDIte, hend])
    refine htend₀.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hρ0, hg] with r hr ⟨_, hgr⟩
    simp only [g₀, hr, ↓reduceDIte, hgr]
  refine ⟨fun s ↦ (u_of s).1, hsurj, hsc, hmp, fun s g hg ↦ ?_, fun s g hg ↦ ?_⟩
  · exact hrad_gen 0 (u_of s) jR s (fun r ↦ ym + r) (continuous_const.add continuous_id)
      (fun r hr ↦ hmemR hr.1 hr.2) (fun _ ↦ by simp)
      ((congrArg (Φ.liftRealStrip jR s) (Subtype.ext hw0_eq.symm)).trans (hu0 s).symm) hg
  · exact hrad_gen Real.pi (u_of s) jL s (fun r ↦ ym - r) (continuous_const.sub continuous_id)
      (fun r hr ↦ hmemL hr.1 hr.2)
      (fun _ ↦ by rw [zero_add, Complex.exp_pi_mul_I]; push_cast; ring) (hpi_val s).symm hg

/-- Canonical dart pair `(k : Fin 2)` around `Φ.realVal m` on sheet `s` in `slitSphereRG Φ`. -/
@[expose] def realDartOf (m : Fin Φ.numRealVals) (s : Φ.Sheet) (k : Fin 2) : Φ.slitSphereRG.D :=
  if k.1 = 0 then ((true, s, .real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩) : Φ.slitSphereRG.D)
  else ((false, Φ.realGluePerm ⟨m.1, Nat.lt_succ_of_lt m.2⟩ s,
    .real ⟨m.1, Nat.lt_succ_of_lt m.2⟩) : Φ.slitSphereRG.D)

theorem realDartOf_def (m : Fin Φ.numRealVals) (s : Φ.Sheet) (k : Fin 2) :
    realDartOf Φ m s k =
      if k.1 = 0 then ((true, s, .real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩) : Φ.slitSphereRG.D)
      else ((false, Φ.realGluePerm ⟨m.1, Nat.lt_succ_of_lt m.2⟩ s,
        .real ⟨m.1, Nat.lt_succ_of_lt m.2⟩) : Φ.slitSphereRG.D) := rfl

theorem realDartOf_inj (m : Fin Φ.numRealVals) (s₁ s₂ : Φ.Sheet) (k₁ k₂ : Fin 2)
    (h : realDartOf Φ m s₁ k₁ = realDartOf Φ m s₂ k₂) : s₁ = s₂ ∧ k₁ = k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp only [realDartOf, ↓reduceIte, one_ne_zero] at h
  · exact ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, rfl⟩
  · cases (Prod.mk.inj h).1
  · cases (Prod.mk.inj h).1
  · exact ⟨(Φ.realGluePerm _).injective (Prod.mk.inj (Prod.mk.inj h).2).1, rfl⟩

theorem realDartOf_step (m : Fin Φ.numRealVals) (s : Φ.Sheet) (k : Fin 2) :
    Φ.slitSphereRG.rot (realDartOf Φ m s k) =
      if h : k.1 + 1 < 2 then realDartOf Φ m s ⟨k.1 + 1, h⟩
      else realDartOf Φ m (realGlueLoop Φ m s) ⟨0, by norm_num⟩ := by
  fin_cases k
  · rw [dite_eq_left (by norm_num : 0 + 1 < 2)]
    dsimp only [realDartOf]; simp only [↓reduceIte]
    rw [slitSphereRG_rot_mk]
    change ((Φ.slitEdgeRev (true, s,
      Φ.targetNext⁻¹ (.real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩)) : Bool × _) :
      Φ.slitSphereRG.D) = _
    rw [Φ.targetNext_inv_real_pos (Nat.succ_pos m.1)]; rfl
  · rw [dite_eq_right (lt_irrefl 2)]
    dsimp only [realDartOf]; simp only [one_ne_zero, ↓reduceIte]
    rw [slitSphereRG_rot_mk]
    change ((Φ.slitEdgeRev (false, Φ.realGluePerm ⟨m.1, Nat.lt_succ_of_lt m.2⟩ s,
      Φ.targetNext (.real ⟨m.1, Nat.lt_succ_of_lt m.2⟩)) : Bool × _) : Φ.slitSphereRG.D) = _
    rw [Φ.targetNext_real_lt m.2]; rfl

theorem slitSphereRG_rot_real_true_pos (s : Φ.Sheet) {j : Fin (Φ.numRealVals + 1)}
    (hj : 0 < j.1) :
    Φ.slitSphereRG.rot ((true, s, .real j) : Φ.slitSphereRG.D) =
      ((false, Φ.realGluePerm ⟨j.1 - 1, by omega⟩ s, .real ⟨j.1 - 1, by omega⟩) :
        Φ.slitSphereRG.D) := by
  rw [slitSphereRG_rot_mk]
  change ((Φ.slitEdgeRev (true, s, Φ.targetNext⁻¹ (.real j)) : Bool × _) : Φ.slitSphereRG.D) = _
  rw [Φ.targetNext_inv_real_pos hj]; rfl

theorem slitSphereRG_rot_real_false_lt (s : Φ.Sheet) {j : Fin (Φ.numRealVals + 1)}
    (hj : j.1 < Φ.numRealVals) :
    Φ.slitSphereRG.rot ((false, s, .real j) : Φ.slitSphereRG.D) =
      ((true, Φ.realGluePerm ⟨j.1 + 1, Nat.add_lt_add_right hj 1⟩ s,
        .real ⟨j.1 + 1, Nat.add_lt_add_right hj 1⟩) : Φ.slitSphereRG.D) := by
  rw [slitSphereRG_rot_mk]
  change ((Φ.slitEdgeRev (false, s, Φ.targetNext (.real j)) : Bool × _) : Φ.slitSphereRG.D) = _
  rw [Φ.targetNext_real_lt hj]; rfl

/-- Cumulative inverse slit-gluing permutation prefix across the first `n` upper slits. -/
@[expose] def slitPrefInv : ℕ → Perm Φ.Sheet
  | 0 => 1
  | n + 1 =>
    if hn : n < Φ.numSlits then (Φ.slitGluePerm ⟨n, hn⟩)⁻¹ * slitPrefInv n else slitPrefInv n

/-- Cumulative slit-gluing permutation suffix starting from slit index `k`. -/
@[expose] def slitSuffix (k : ℕ) : Perm Φ.Sheet :=
  ((List.finRange Φ.numSlits).drop k).foldr (fun i acc ↦ Φ.slitGluePerm i * acc) 1

private theorem slitSuffix_step {i : ℕ} (hi : i < Φ.numSlits) :
    slitSuffix Φ i = Φ.slitGluePerm ⟨i, hi⟩ * slitSuffix Φ (i + 1) := by
  have hdrop : (List.finRange Φ.numSlits).drop i =
      ⟨i, hi⟩ :: (List.finRange Φ.numSlits).drop (i + 1) := by
    rw [← List.getElem_cons_drop (by simp [hi]), List.getElem_finRange]; rfl
  dsimp only [slitSuffix]; rw [hdrop, List.foldr_cons]

private theorem slitPrefInv_numSlits : slitPrefInv Φ Φ.numSlits = Φ.slitProd⁻¹ := by
  have hinv : ∀ k ≤ Φ.numSlits, (slitPrefInv Φ k)⁻¹ * slitSuffix Φ k = Φ.slitProd := fun k hk ↦ by
    induction k with
    | zero => simp [slitPrefInv, slitSuffix, slitProd_def]
    | succ k ih =>
      have hk_lt : k < Φ.numSlits := Nat.lt_of_succ_le hk
      have hpref : slitPrefInv Φ (k + 1) = (Φ.slitGluePerm ⟨k, hk_lt⟩)⁻¹ * slitPrefInv Φ k := by
        dsimp only [slitPrefInv]; rw [dite_eq_left hk_lt]
      rw [hpref, mul_inv_rev, inv_inv, mul_assoc, ← slitSuffix_step Φ hk_lt]; exact ih hk_lt.le
  have hN := hinv Φ.numSlits le_rfl
  have hsufN : slitSuffix Φ Φ.numSlits = 1 := by
    dsimp only [slitSuffix]; rw [List.drop_eq_nil_of_le (by simp), List.foldr_nil]
  rw [hsufN, mul_one] at hN; exact inv_eq_iff_eq_inv.mp hN

/-- Canonical cyclically indexed dart around `∞` on sheet `s` in `slitSphereRG Φ`. -/
@[expose] def infDartOf (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2)) : Φ.slitSphereRG.D :=
  if _ : k.1 = 0 then ((true, s, .real 0) : Φ.slitSphereRG.D)
  else if hkR : k.1 ≤ Φ.numSlits then
    ((true, slitPrefInv Φ k.1 s, .slitRight ⟨k.1 - 1, by omega⟩) : Φ.slitSphereRG.D)
  else if _ : k.1 = Φ.numSlits + 1 then
    ((false, Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s),
      .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D)
  else
    let i := 2 * Φ.numSlits + 1 - k.1
    ((false, slitSuffix Φ i (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s)),
      .slitLeft ⟨i, by have := k.2; omega⟩) : Φ.slitSphereRG.D)

theorem infDartOf_def (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2)) :
    infDartOf Φ s k =
      if _ : k.1 = 0 then ((true, s, .real 0) : Φ.slitSphereRG.D)
      else if _ : k.1 ≤ Φ.numSlits then
        ((true, slitPrefInv Φ k.1 s, .slitRight ⟨k.1 - 1, by omega⟩) : Φ.slitSphereRG.D)
      else if _ : k.1 = Φ.numSlits + 1 then
        ((false, Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s),
          .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D)
      else
        let i := 2 * Φ.numSlits + 1 - k.1
        ((false, slitSuffix Φ i (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s)),
          .slitLeft ⟨i, by have := k.2; omega⟩) : Φ.slitSphereRG.D) := rfl

theorem infDartOf_zero (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2)) (hk : k.1 = 0) :
    infDartOf Φ s k = ((true, s, .real 0) : Φ.slitSphereRG.D) :=
  dite_eq_left (α := Bool × Φ.Sheet × TargetPerim Φ) hk

theorem infDartOf_slitRight (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2))
    (hk0 : k.1 ≠ 0) (hkR : k.1 ≤ Φ.numSlits) :
    infDartOf Φ s k =
      ((true, slitPrefInv Φ k.1 s, .slitRight ⟨k.1 - 1, by omega⟩) : Φ.slitSphereRG.D) :=
  (dite_eq_right (α := Bool × Φ.Sheet × TargetPerim Φ) hk0).trans
    (dite_eq_left (α := Bool × Φ.Sheet × TargetPerim Φ) hkR)

theorem infDartOf_mid (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2))
    (hkM : k.1 = Φ.numSlits + 1) :
    infDartOf Φ s k =
      ((false, Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s),
        .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) := by
  have hk0 : k.1 ≠ 0 := by omega
  have hkR : ¬ k.1 ≤ Φ.numSlits := by omega
  exact (dite_eq_right (α := Bool × Φ.Sheet × TargetPerim Φ) hk0).trans
    ((dite_eq_right (α := Bool × Φ.Sheet × TargetPerim Φ) hkR).trans
      (dite_eq_left (α := Bool × Φ.Sheet × TargetPerim Φ) hkM))

theorem infDartOf_slitLeft (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2))
    (hkL : Φ.numSlits + 1 < k.1) :
    infDartOf Φ s k =
      ((false, slitSuffix Φ (2 * Φ.numSlits + 1 - k.1)
          (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s)),
        .slitLeft ⟨2 * Φ.numSlits + 1 - k.1, by have := k.2; omega⟩) : Φ.slitSphereRG.D) := by
  have hk0 : k.1 ≠ 0 := by omega
  have hkR : ¬ k.1 ≤ Φ.numSlits := by omega
  have hkM : k.1 ≠ Φ.numSlits + 1 := by omega
  exact (dite_eq_right (α := Bool × Φ.Sheet × TargetPerim Φ) hk0).trans
    ((dite_eq_right (α := Bool × Φ.Sheet × TargetPerim Φ) hkR).trans
      (dite_eq_right (α := Bool × Φ.Sheet × TargetPerim Φ) hkM))

private theorem infDartOf_fst_eq (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2)) :
    (infDartOf Φ s k).1 = decide (k.1 ≤ Φ.numSlits) := by
  by_cases h0 : k.1 = 0
  · rw [infDartOf_zero Φ s k h0]; exact (decide_eq_true (by omega)).symm
  · by_cases hR : k.1 ≤ Φ.numSlits
    · rw [infDartOf_slitRight Φ s k h0 hR]; exact (decide_eq_true hR).symm
    · by_cases hM : k.1 = Φ.numSlits + 1
      · rw [infDartOf_mid Φ s k hM]; exact (decide_eq_false hR).symm
      · rw [infDartOf_slitLeft Φ s k (by omega)]; exact (decide_eq_false hR).symm

private theorem infDartOf_isReal (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2)) :
    Φ.isRealDart (infDartOf Φ s k) = decide (k.1 = 0 ∨ k.1 = Φ.numSlits + 1) := by
  by_cases h0 : k.1 = 0
  · rw [infDartOf_zero Φ s k h0, isRealDart_real]; exact (decide_eq_true (Or.inl h0)).symm
  · by_cases hR : k.1 ≤ Φ.numSlits
    · rw [infDartOf_slitRight Φ s k h0 hR, isRealDart_slitRight]
      exact (decide_eq_false (by omega)).symm
    · by_cases hM : k.1 = Φ.numSlits + 1
      · rw [infDartOf_mid Φ s k hM, isRealDart_real]; exact (decide_eq_true (Or.inr hM)).symm
      · rw [infDartOf_slitLeft Φ s k (by omega), isRealDart_slitLeft]
        exact (decide_eq_false (by omega)).symm

theorem infDartOf_inj (s₁ s₂ : Φ.Sheet) (k₁ k₂ : Fin (2 * Φ.numSlits + 2))
    (h : infDartOf Φ s₁ k₁ = infDartOf Φ s₂ k₂) : s₁ = s₂ ∧ k₁ = k₂ := by
  have hfst : k₁.1 ≤ Φ.numSlits ↔ k₂.1 ≤ Φ.numSlits := by
    have h1 := congrArg (fun d : Φ.slitSphereRG.D ↦ d.1) h
    rw [infDartOf_fst_eq, infDartOf_fst_eq] at h1
    simpa only [decide_eq_decide] using h1
  have hreal : (k₁.1 = 0 ∨ k₁.1 = Φ.numSlits + 1) ↔ (k₂.1 = 0 ∨ k₂.1 = Φ.numSlits + 1) := by
    have h1 := congrArg Φ.isRealDart h
    rw [infDartOf_isReal, infDartOf_isReal] at h1
    simpa only [decide_eq_decide] using h1
  by_cases h01 : k₁.1 = 0
  · have h02 : k₂.1 = 0 := by
      have h1 := hfst.mp (by omega)
      have h2 := hreal.mp (Or.inl h01)
      omega
    rw [infDartOf_zero Φ s₁ k₁ h01, infDartOf_zero Φ s₂ k₂ h02] at h
    exact ⟨congrArg (fun d : Φ.slitSphereRG.D ↦ d.2.1) h, Fin.ext (h01.trans h02.symm)⟩
  · by_cases hR1 : k₁.1 ≤ Φ.numSlits
    · have hR2 : k₂.1 ≤ Φ.numSlits := hfst.mp hR1
      have h02 : k₂.1 ≠ 0 := fun hc ↦ by have := hreal.mpr (Or.inl hc); omega
      rw [infDartOf_slitRight Φ s₁ k₁ h01 hR1, infDartOf_slitRight Φ s₂ k₂ h02 hR2] at h
      have hi := Fin.mk.inj (TargetPerim.slitRight.inj
        (congrArg (fun d : Φ.slitSphereRG.D ↦ d.2.2) h))
      have hkeq : k₁ = k₂ := Fin.ext (by omega)
      subst hkeq
      exact ⟨(slitPrefInv Φ k₁.1).injective (congrArg (fun d : Φ.slitSphereRG.D ↦ d.2.1) h), rfl⟩
    · have hR2 : ¬ k₂.1 ≤ Φ.numSlits := mt hfst.mpr hR1
      by_cases hM1 : k₁.1 = Φ.numSlits + 1
      · have hM2 : k₂.1 = Φ.numSlits + 1 := by have := hreal.mp (Or.inr hM1); omega
        rw [infDartOf_mid Φ s₁ k₁ hM1, infDartOf_mid Φ s₂ k₂ hM2] at h
        have hs := congrArg (fun d : Φ.slitSphereRG.D ↦ d.2.1) h
        exact ⟨Φ.slitProd⁻¹.injective ((Φ.realGluePerm _).injective hs),
          Fin.ext (hM1.trans hM2.symm)⟩
      · have hL1 : Φ.numSlits + 1 < k₁.1 := by omega
        have hM2 : k₂.1 ≠ Φ.numSlits + 1 := fun hc ↦ by have := hreal.mpr (Or.inr hc); omega
        have hL2 : Φ.numSlits + 1 < k₂.1 := by omega
        rw [infDartOf_slitLeft Φ s₁ k₁ hL1, infDartOf_slitLeft Φ s₂ k₂ hL2] at h
        have hi := Fin.mk.inj (TargetPerim.slitLeft.inj
          (congrArg (fun d : Φ.slitSphereRG.D ↦ d.2.2) h))
        have hkeq : k₁ = k₂ := Fin.ext (by have := k₁.2; have := k₂.2; omega)
        subst hkeq
        have hs := congrArg (fun d : Φ.slitSphereRG.D ↦ d.2.1) h
        exact ⟨Φ.slitProd⁻¹.injective ((Φ.realGluePerm _).injective
          ((slitSuffix Φ _).injective hs)), rfl⟩

theorem infDartOf_step (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2)) :
    Φ.slitSphereRG.rot (infDartOf Φ s k) =
      if h : k.1 + 1 < 2 * Φ.numSlits + 2 then infDartOf Φ s ⟨k.1 + 1, h⟩
      else infDartOf Φ (Φ.inftyMonodromy s) 0 := by
  have hsp0 (hN : Φ.numSlits = 0) : Φ.slitProd = 1 := by
    rw [Φ.slitProd_def, show List.finRange Φ.numSlits = [] by simp [hN], List.foldr_nil]
  by_cases h0 : k.1 = 0
  · rw [infDartOf_zero Φ s k h0, slitSphereRG_rot_mk]
    change ((Φ.slitEdgeRev (true, s, Φ.targetNext⁻¹ (.real 0)) : Bool × _) : Φ.slitSphereRG.D) = _
    by_cases hN : 0 < Φ.numSlits
    · rw [dite_eq_left (by omega : k.1 + 1 < 2 * Φ.numSlits + 2),
        infDartOf_slitRight Φ s ⟨k.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
        Φ.targetNext_inv_real_zero_of_pos hN, slitEdgeRev_slitLeft]
      have hp1 : slitPrefInv Φ (⟨k.1 + 1, by omega⟩ : Fin (2 * Φ.numSlits + 2)).1 =
          (Φ.slitGluePerm ⟨0, hN⟩)⁻¹ * 1 := by
        change slitPrefInv Φ (k.1 + 1) = _
        rw [h0]; dsimp only [slitPrefInv]; rw [dite_eq_left hN]
      rw [hp1, Perm.mul_apply, Perm.one_apply]
      exact congrArg (fun idx ↦
          ((true, (Φ.slitGluePerm ⟨0, hN⟩)⁻¹ s, TargetPerim.slitRight idx) : Φ.slitSphereRG.D))
        (Fin.ext (by dsimp only; omega))
    · have hN0 : Φ.numSlits = 0 := by omega
      rw [dite_eq_left (by omega : k.1 + 1 < 2 * Φ.numSlits + 2),
        infDartOf_mid Φ s ⟨k.1 + 1, by omega⟩ (by dsimp only; omega),
        Φ.targetNext_inv_real_zero_of_zero hN0, slitEdgeRev_real, hsp0 hN0, inv_one, Perm.one_apply]
      rfl
  · by_cases hR : k.1 ≤ Φ.numSlits
    · rw [infDartOf_slitRight Φ s k h0 hR, slitSphereRG_rot_mk]
      change ((Φ.slitEdgeRev (true, slitPrefInv Φ k.1 s,
        Φ.targetNext⁻¹ (.slitRight ⟨k.1 - 1, _⟩)) : Bool × _) : Φ.slitSphereRG.D) = _
      rw [dite_eq_left (by omega : k.1 + 1 < 2 * Φ.numSlits + 2)]
      by_cases hkN : k.1 < Φ.numSlits
      · have hkN' : (⟨k.1 - 1, by omega⟩ : Fin Φ.numSlits).1 + 1 < Φ.numSlits := by
          dsimp only; omega
        rw [infDartOf_slitRight Φ s ⟨k.1 + 1, by omega⟩ (by dsimp only; omega)
            (by dsimp only; omega),
          Φ.targetNext_inv_slitRight_lt hkN', slitEdgeRev_slitLeft]
        have hp : slitPrefInv Φ (⟨k.1 + 1, by omega⟩ : Fin (2 * Φ.numSlits + 2)).1 =
            (Φ.slitGluePerm ⟨k.1, hkN⟩)⁻¹ * slitPrefInv Φ k.1 := by
          change slitPrefInv Φ (k.1 + 1) = _
          dsimp only [slitPrefInv]; rw [dite_eq_left hkN]
        rw [hp, Perm.mul_apply]
        refine congrArg₂ (fun (a : Φ.Sheet) (b : Fin Φ.numSlits) ↦
            ((true, a, TargetPerim.slitRight b) : Φ.slitSphereRG.D)) ?_ ?_
        · exact congrArg (fun i ↦ (Φ.slitGluePerm i)⁻¹ (slitPrefInv Φ k.1 s))
            (Fin.ext (by dsimp only; omega))
        · exact Fin.ext (by dsimp only; omega)
      · have hkeq : k.1 = Φ.numSlits := by omega
        rw [infDartOf_mid Φ s ⟨k.1 + 1, by omega⟩ (by dsimp only; omega)]
        have hrl : (⟨k.1 - 1, by omega⟩ : Fin Φ.numSlits) =
            ⟨Φ.numSlits - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
        rw [hrl, Φ.targetNext_inv_slitRight_last (by omega), slitEdgeRev_real, hkeq,
          slitPrefInv_numSlits]
        rfl
    · by_cases hM : k.1 = Φ.numSlits + 1
      · rw [infDartOf_mid Φ s k hM, slitSphereRG_rot_mk]
        change ((Φ.slitEdgeRev (false, Φ.realGluePerm ⟨Φ.numRealVals, _⟩ (Φ.slitProd⁻¹ s),
          Φ.targetNext (.real ⟨Φ.numRealVals, Nat.lt_add_one _⟩)) : Bool × _) :
            Φ.slitSphereRG.D) = _
        by_cases hN : 0 < Φ.numSlits
        · rw [dite_eq_left (by omega : k.1 + 1 < 2 * Φ.numSlits + 2),
            infDartOf_slitLeft Φ s ⟨k.1 + 1, by omega⟩ (by dsimp only; omega),
            Φ.targetNext_real_last_of_pos hN, slitEdgeRev_slitRight]
          let j : Fin Φ.numSlits := ⟨Φ.numSlits - 1, Nat.sub_lt hN zero_lt_one⟩
          have hsuf1 : slitSuffix Φ (j.1 + 1) = 1 := by
            dsimp only [slitSuffix]
            rw [List.drop_eq_nil_of_le (by simp [j]; omega), List.foldr_nil]
          refine congrArg₂ (fun (a : Φ.Sheet) (b : Fin Φ.numSlits) ↦
              ((false, a, TargetPerim.slitLeft b) : Φ.slitSphereRG.D)) ?_ ?_
          · change Φ.slitGluePerm j _ =
              slitSuffix Φ
                (2 * Φ.numSlits + 1 - (⟨k.1 + 1, by omega⟩ : Fin (2 * Φ.numSlits + 2)).1) _
            have hsub : 2 * Φ.numSlits + 1 -
                (⟨k.1 + 1, by omega⟩ : Fin (2 * Φ.numSlits + 2)).1 = j.1 := by
              dsimp only [j]; omega
            rw [hsub, slitSuffix_step Φ j.2, hsuf1, mul_one]
          · exact Fin.ext (by dsimp only; omega)
        · have hN0 : Φ.numSlits = 0 := by omega
          rw [dite_eq_right (by omega : ¬ k.1 + 1 < 2 * Φ.numSlits + 2),
            infDartOf_zero Φ (Φ.inftyMonodromy s) 0 rfl,
            Φ.targetNext_real_last_of_zero hN0, slitEdgeRev_real, Φ.inftyMonodromy_def, hsp0 hN0,
            mul_one, inv_one, mul_one, Perm.mul_apply]
          rfl
      · have hL : Φ.numSlits + 1 < k.1 := by omega
        rw [infDartOf_slitLeft Φ s k hL, slitSphereRG_rot_mk]
        change ((Φ.slitEdgeRev (false, slitSuffix Φ (2 * Φ.numSlits + 1 - k.1) _,
          Φ.targetNext (.slitLeft ⟨2 * Φ.numSlits + 1 - k.1, _⟩)) : Bool × _) :
            Φ.slitSphereRG.D) = _
        by_cases hk_lt : k.1 + 1 < 2 * Φ.numSlits + 2
        · have hi_pos : 0 < (⟨2 * Φ.numSlits + 1 - k.1, by have := k.2; omega⟩ :
              Fin Φ.numSlits).1 := by dsimp only; omega
          rw [dite_eq_left hk_lt, infDartOf_slitLeft Φ s ⟨k.1 + 1, hk_lt⟩ (by dsimp only; omega),
            Φ.targetNext_slitLeft_pos hi_pos, slitEdgeRev_slitRight]
          let j : Fin Φ.numSlits := ⟨2 * Φ.numSlits + 1 - (k.1 + 1), by have := k.2; omega⟩
          refine congrArg₂ (fun (a : Φ.Sheet) (b : Fin Φ.numSlits) ↦
              ((false, a, TargetPerim.slitLeft b) : Φ.slitSphereRG.D)) ?_ ?_
          · change Φ.slitGluePerm ⟨(⟨2 * Φ.numSlits + 1 - k.1, _⟩ : Fin Φ.numSlits).1 - 1, _⟩
                (slitSuffix Φ (2 * Φ.numSlits + 1 - k.1) _) =
              slitSuffix Φ
                (2 * Φ.numSlits + 1 - (⟨k.1 + 1, hk_lt⟩ : Fin (2 * Φ.numSlits + 2)).1) _
            have hjeq : (⟨(⟨2 * Φ.numSlits + 1 - k.1, by have := k.2; omega⟩ :
                Fin Φ.numSlits).1 - 1, by dsimp only; omega⟩ : Fin Φ.numSlits) = j :=
              Fin.ext (by dsimp only [j]; omega)
            have hsub : 2 * Φ.numSlits + 1 -
                (⟨k.1 + 1, hk_lt⟩ : Fin (2 * Φ.numSlits + 2)).1 = j.1 := rfl
            rw [hjeq, hsub, slitSuffix_step Φ j.2,
              show j.1 + 1 = 2 * Φ.numSlits + 1 - k.1 by dsimp only [j]; omega, Perm.mul_apply]
          · exact Fin.ext (by dsimp only; omega)
        · have hkeq : k.1 = 2 * Φ.numSlits + 1 := by have := k.2; omega
          have hN : 0 < Φ.numSlits := by omega
          have hsub0 : 2 * Φ.numSlits + 1 - k.1 = 0 := by omega
          have hzero : (⟨2 * Φ.numSlits + 1 - k.1, by have := k.2; omega⟩ : Fin Φ.numSlits) =
              ⟨0, hN⟩ := Fin.ext (by dsimp only; exact hsub0)
          rw [dite_eq_right hk_lt, infDartOf_zero Φ (Φ.inftyMonodromy s) 0 rfl,
            hzero, Φ.targetNext_slitLeft_zero hN, slitEdgeRev_real, hsub0,
            show slitSuffix Φ 0 = Φ.slitProd by simp [slitSuffix, slitProd_def],
            Φ.inftyMonodromy_def]
          rfl

private theorem infDartOf_pow_add (s : Φ.Sheet) (k n : ℕ) (m : Fin (2 * Φ.numSlits + 2))
    (hm : k + n = m.1) :
    (Φ.slitSphereRG.rot ^ n) (infDartOf Φ s ⟨k, by have := m.2; omega⟩) = infDartOf Φ s m := by
  induction n generalizing m with
  | zero => exact congrArg (infDartOf Φ s) (Fin.ext (by simpa using hm))
  | succ n ih =>
    have hkn : k + n < 2 * Φ.numSlits + 2 := by have := m.2; omega
    rw [pow_succ', Perm.mul_apply, ih ⟨k + n, hkn⟩ rfl, infDartOf_step,
      dite_eq_left (by dsimp only; omega)]
    exact congrArg (infDartOf Φ s) (Fin.ext (by dsimp only; omega))

theorem firstReturn_isRealDart_true_zero (s : Φ.Sheet) :
    (Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true)
        ⟨((true, s, .real 0) : Φ.slitSphereRG.D), rfl⟩ =
      ⟨((false, Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s),
        .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D), rfl⟩ := by
  have hx0 : infDartOf Φ s ⟨0, Nat.succ_pos _⟩ = ((true, s, .real 0) : Φ.slitSphereRG.D) :=
    infDartOf_zero Φ s ⟨0, Nat.succ_pos _⟩ rfl
  have hlast : infDartOf Φ s ⟨Φ.numSlits + 1, by omega⟩ =
      ((false, Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s),
        .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) :=
    infDartOf_mid Φ s ⟨Φ.numSlits + 1, by omega⟩ rfl
  let x₀ : {d : Φ.slitSphereRG.D // Φ.isRealDart d = true} :=
    ⟨((true, s, .real 0) : Φ.slitSphereRG.D), rfl⟩
  have htime : Φ.slitSphereRG.rot.firstReturnTime (fun d ↦ Φ.isRealDart d = true) x₀ =
      Φ.numSlits + 1 := by
    rw [Equiv.Perm.firstReturnTime_eq_iff]; refine ⟨Nat.succ_pos _, ?_, fun k hk0 hk ↦ ?_⟩
    · change Φ.isRealDart ((Φ.slitSphereRG.rot ^ (Φ.numSlits + 1)) x₀.1) = true
      rw [show x₀.1 = infDartOf Φ s ⟨0, Nat.succ_pos _⟩ from hx0.symm,
        infDartOf_pow_add Φ s 0 (Φ.numSlits + 1) ⟨Φ.numSlits + 1, by omega⟩ (zero_add _), hlast]
      rfl
    · change ¬ Φ.isRealDart ((Φ.slitSphereRG.rot ^ k) x₀.1) = true
      rw [show x₀.1 = infDartOf Φ s ⟨0, Nat.succ_pos _⟩ from hx0.symm,
        infDartOf_pow_add Φ s 0 k ⟨k, by omega⟩ (zero_add _), infDartOf_isReal]
      simp only [decide_eq_true_eq]; omega
  apply Subtype.ext
  change (Φ.slitSphereRG.rot ^ (Φ.slitSphereRG.rot.firstReturnTime _ x₀)) x₀.1 = _
  rw [htime, show x₀.1 = infDartOf Φ s ⟨0, Nat.succ_pos _⟩ from hx0.symm,
    infDartOf_pow_add Φ s 0 (Φ.numSlits + 1) ⟨Φ.numSlits + 1, by omega⟩ (zero_add _), hlast]

theorem firstReturn_isRealDart_false_last (s : Φ.Sheet) :
    (Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true)
        ⟨((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D), rfl⟩ =
      ⟨((true, Φ.realGluePerm 0 (Φ.slitProd s), .real 0) : Φ.slitSphereRG.D), rfl⟩ := by
  let s₀ := Φ.slitProd (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ s)
  have hs_val : infDartOf Φ s₀ ⟨Φ.numSlits + 1, by omega⟩ =
      ((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) := by
    rw [infDartOf_mid Φ s₀ ⟨Φ.numSlits + 1, by omega⟩ rfl]
    simp [s₀, Perm.inv_def]; rfl
  let x₀ : {d : Φ.slitSphereRG.D // Φ.isRealDart d = true} :=
    ⟨((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D), rfl⟩
  have hwrap : (Φ.slitSphereRG.rot ^ (Φ.numSlits + 1)) x₀.1 =
      ((true, Φ.inftyMonodromy s₀, .real 0) : Φ.slitSphereRG.D) := by
    change (Φ.slitSphereRG.rot ^ (Φ.numSlits + 1))
      ((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D) = _
    rw [← hs_val, show (Φ.slitSphereRG.rot ^ (Φ.numSlits + 1)) =
        Φ.slitSphereRG.rot * (Φ.slitSphereRG.rot ^ Φ.numSlits) from by rw [pow_succ'],
      Perm.mul_apply,
      infDartOf_pow_add Φ s₀ (Φ.numSlits + 1) Φ.numSlits ⟨2 * Φ.numSlits + 1, by omega⟩
        (by dsimp only; omega),
      infDartOf_step, dite_eq_right (by dsimp only; omega),
      infDartOf_zero Φ (Φ.inftyMonodromy s₀) 0 rfl]
  have hinf_eq : Φ.inftyMonodromy s₀ = Φ.realGluePerm 0 (Φ.slitProd s) := by
    rw [Φ.inftyMonodromy_def]; dsimp only [s₀]
    rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply,
      Φ.realGluePerm_apply_apply]
  have htime : Φ.slitSphereRG.rot.firstReturnTime (fun d ↦ Φ.isRealDart d = true) x₀ =
      Φ.numSlits + 1 := by
    rw [Equiv.Perm.firstReturnTime_eq_iff]; refine ⟨Nat.succ_pos _, ?_, fun k hk0 hk ↦ ?_⟩
    · change Φ.isRealDart ((Φ.slitSphereRG.rot ^ (Φ.numSlits + 1)) x₀.1) = true
      rw [hwrap]; rfl
    · change ¬ Φ.isRealDart ((Φ.slitSphereRG.rot ^ k)
        ((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D)) = true
      rw [← hs_val, infDartOf_pow_add Φ s₀ (Φ.numSlits + 1) k
        ⟨Φ.numSlits + 1 + k, by omega⟩ rfl, infDartOf_isReal]
      simp only [decide_eq_true_eq]; omega
  apply Subtype.ext
  change (Φ.slitSphereRG.rot ^ (Φ.slitSphereRG.rot.firstReturnTime _ x₀)) x₀.1 = _
  rw [htime, hwrap, hinf_eq]

end RealHolomorphicCover

end Papers.arxiv_2409_01651
