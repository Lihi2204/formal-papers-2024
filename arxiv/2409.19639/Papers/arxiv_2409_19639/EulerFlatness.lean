module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.KacWard.CycleSign
public import Papers.arxiv_2409_19639.SpectralConnection

import Mathlib.Analysis.Complex.Arg
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler-Angle Frame Transport and Vertex-Link Spinor Flatness (`3d.tex` §§2.4–2.5)

This module proves the 3D frame-transport and flatness steps of Theorem 1.1 of Lis
(`arXiv:2409.19639`):

1. **3D Frame Transport (`frame_transport_upsilonEdge`)**: Under the double cover
   `su2ToSO3 : SU(2) → SO(3)`, each edge matrix `upsilonEdge decomp e` transports the 3D
   orthonormal face frame `(frameVec e.fst, n e.fst ⨯₃ frameVec e.fst, n e.fst)` to that of
   `e.snd`. Consequently, every closed dual walk has `su2ToSO3`-holonomy `1`, so its `SU(2)`
   holonomy lies in `{1, -1}` (central and self-inverse).
2. **Exact Vertex-Link Spinor Holonomy (`walkHolonomy_vertexLinkDualWalk_eq`)**: Lifting
   `Φ.vertexLinkDualWalk` into a simple closed cycle in `dualSubGraph Φ k` and applying the
   turning-tangent theorem (`SimpleGraph.Walk.IsCycle.sum_turningAngle_eq`) proves that the `SU(2)`
   holonomy around vertex `v` equals `TauCeti.SU2.torusHom (-1) * fanHolonomy (vertexFan Φ ho x v)`.
3. **Flatness and Kernel Dimension (`isFlatConnection_upsilonEdge_of_forall_fanHolonomy_eq_neg_one`,
   `finrank_ker_one_sub_subdividedLambda_eq_two`)**: Whenever every vertex fan has spinor holonomy
   `-1`, `upsilonEdge decomp` is flat and `finrank ℂ (ker (1 - Λ)) = 2`.
-/

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph

public section

universe u w

/-! ### Section 1: 3D Frame Transport (`3d.tex` §2.4) -/

section FrameTransport

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

private theorem cross_cross_orth_left {a b : Fin 3 → ℝ}
    (ha : a ⬝ᵥ a = 1) (hab : a ⬝ᵥ b = 0) : a ⨯₃ (a ⨯₃ b) = -b := by
  rw [cross_cross_eq_smul_sub_smul', hab, ha]; simp

private theorem cross_dot_self_eq_one {a b : Fin 3 → ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 1 := by
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm, hab]
  rw [cross_dot_cross, ha, hb, hab, hba]; ring

private theorem rotate_inv_plane {a r r' : Fin 3 → ℝ}
    (ha : a ⬝ᵥ a = 1) (har : a ⬝ᵥ r = 0) (γ : ℝ)
    (h : r' = Real.cos γ • r + Real.sin γ • (a ⨯₃ r)) :
    r = Real.cos γ • r' - Real.sin γ • (a ⨯₃ r') := by
  have hcr : a ⨯₃ r' = (-Real.sin γ) • r + Real.cos γ • (a ⨯₃ r) := by
    rw [h, map_add, map_smul, map_smul, cross_cross_orth_left ha har, smul_neg, neg_smul]
    abel
  rw [hcr, h, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
  have hcs : Real.cos γ * Real.cos γ + Real.sin γ * Real.sin γ = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq γ
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -r i * hcs

private theorem dualDartAxisVec_unit_orth
    (iso : FaceIsometryData Φ htri ho x n) (hori : IsOrientedImmersion Φ htri ho x n)
    (e : Φ.dualGraph.Dart) :
    let r' := dualDartAxisVec Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e
    r' ⬝ᵥ r' = 1 ∧ r' ⬝ᵥ n e.fst = 0 ∧ r' ⬝ᵥ n e.snd = 0 := by
  have hfr := isFramedImmersion_iff.mp (iso.isFramedImmersion hori)
  have hf1 := hfr.2 e.fst
  have hf2 := hfr.2 e.snd
  have hn1 : n e.fst ⬝ᵥ n e.fst = 1 := hori.dot_self_normal e.fst
  have hr'1 := iso.dualDartAxisVec_eq_rotate_frameVec hori hsd e
  have hr'2 := iso.dualDartAxisVec_eq_rotate_frameVec hori hsd e.symm
  have hcross1 : (n e.fst ⨯₃ iso.frameVec e.fst) ⬝ᵥ (n e.fst ⨯₃ iso.frameVec e.fst) = 1 :=
    cross_dot_self_eq_one hn1 hf1.1 hf1.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hr'1]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hf1.1, hcross1, dot_cross_self, dotProduct_comm (n e.fst ⨯₃ iso.frameVec e.fst)]
    linarith [Real.cos_sq_add_sin_sq (iso.betaAngle hsd e - π / 2)]
  · rw [hr'1]
    simp [dotProduct_comm _ (n e.fst), hf1.2, dot_self_cross]
  · have hsym := dualDartAxisVec_symm Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e
    have hneg : dualDartAxisVec Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e =
        -dualDartAxisVec Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x e.symm := by
      rw [hsym, neg_neg]
    rw [hneg, neg_dotProduct, hr'2]
    simp [dotProduct_comm _ (n e.snd), hf2.2, dot_self_cross]

/-- **3D Face-Frame Transport (`3d.tex` §2.4, `\eqref{eq:exdec}`–`\eqref{eq:intseq}`)**:
Under `su2ToSO3 : SU(2) → SO(3)`, the edge transition matrix `upsilonEdge decomp e` transports the
right-handed 3D face frame of `e.fst` to the face frame of `e.snd`. -/
theorem frame_transport_upsilonEdge
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (e : Φ.dualGraph.Dart) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (decomp.toFaceIsometry.frameVec e.fst) (n e.fst ⨯₃ decomp.toFaceIsometry.frameVec e.fst) *
      (EuclideanGeometry.su2ToSO3 (upsilonEdge decomp e) : Matrix (Fin 3) (Fin 3) ℝ) =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (decomp.toFaceIsometry.frameVec e.snd)
        (n e.snd ⨯₃ decomp.toFaceIsometry.frameVec e.snd) := by
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  set iso := decomp.toFaceIsometry
  set r' := dualDartAxisVec Φ hstr ho hsd x e
  set β₁ := iso.betaAngle hsd e
  set β₂ := iso.betaAngle hsd e.symm
  set α := decomp.alphaAngle e
  have hfr := isFramedImmersion_iff.mp (iso.isFramedImmersion hori)
  have hf1 := hfr.2 e.fst
  have hf2 := hfr.2 e.snd
  have hn1 : n e.fst ⬝ᵥ n e.fst = 1 := hori.dot_self_normal e.fst
  have hn2 : n e.snd ⬝ᵥ n e.snd = 1 := hori.dot_self_normal e.snd
  obtain ⟨hr'_unit, hr'n1, hr'n2⟩ := dualDartAxisVec_unit_orth iso hori e
  have hr'1 : r' = Real.cos (β₁ - π / 2) • iso.frameVec e.fst +
      Real.sin (β₁ - π / 2) • (n e.fst ⨯₃ iso.frameVec e.fst) :=
    iso.dualDartAxisVec_eq_rotate_frameVec hori hsd e
  have hn' : n e.snd =
      Real.cos (dihedralAngle Φ hstr ho hsd x n e) • n e.fst +
        Real.sin (dihedralAngle Φ hstr ho hsd x n e) • (r' ⨯₃ n e.fst) := by
    rw [dihedralAngle_def]
    exact EuclideanGeometry.eq_cos_smul_add_sin_smul_cross_of_orientedDihedralAngle
      hr'_unit hn1 hn2 hr'n1 hr'n2
  have hrot2 : iso.frameVec e.snd =
      (-Real.cos (β₂ - π / 2)) • r' + Real.sin (β₂ - π / 2) • (n e.snd ⨯₃ r') := by
    have hsym := dualDartAxisVec_symm Φ hstr ho hsd x e
    have h2 : -r' = Real.cos (β₂ - π / 2) • iso.frameVec e.snd +
        Real.sin (β₂ - π / 2) • (n e.snd ⨯₃ iso.frameVec e.snd) := by
      rw [← hsym]; exact iso.dualDartAxisVec_eq_rotate_frameVec hori hsd e.symm
    have hinv := rotate_inv_plane hn2 hf2.2 (β₂ - π / 2) h2
    rw [hinv, map_neg, smul_neg, smul_neg, sub_neg_eq_add, neg_smul]
  have hexp_phi : Complex.exp (Complex.I * ((π / 2 - α - β₁ : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * ((π / 2 - β₂ : ℝ) : ℂ)) := by
    have hsub := decomp.exp_I_mul_betaAngle_sub_symm hori e
    have hmul := congrArg (fun z ↦ -Complex.exp (Complex.I * ((π / 2 - β₁ : ℝ) : ℂ)) * z) hsub
    simp only [neg_mul, mul_neg, neg_neg, ← Complex.exp_add] at hmul
    have h1 : Complex.I * ((π / 2 - β₁ : ℝ) : ℂ) + Complex.I * ((β₁ - β₂ : ℝ) : ℂ) =
        Complex.I * ((π / 2 - β₂ : ℝ) : ℂ) := by push_cast; ring
    have h2 : Complex.I * ((π / 2 - β₁ : ℝ) : ℂ) + -(Complex.I * (α : ℂ)) =
        Complex.I * ((π / 2 - α - β₁ : ℝ) : ℂ) := by push_cast; ring
    change -Complex.exp (Complex.I * ((π / 2 - β₁ : ℝ) : ℂ) + Complex.I * ((β₁ - β₂ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((π / 2 - β₁ : ℝ) : ℂ) + -(Complex.I * (α : ℂ))) at hmul
    rw [h1, h2] at hmul
    exact hmul.symm
  have hcos_eq : Real.cos (π / 2 - α - β₁) = -Real.cos (β₂ - π / 2) := by
    have hre := congrArg Complex.re hexp_phi
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.neg_re,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      show π / 2 - β₂ = -(β₂ - π / 2) by ring, Real.cos_neg] at hre
    exact hre
  have hsin_eq : Real.sin (π / 2 - α - β₁) = Real.sin (β₂ - π / 2) := by
    have him := congrArg Complex.im hexp_phi
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Complex.neg_im,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
      show π / 2 - β₂ = -(β₂ - π / 2) by ring, Real.sin_neg, neg_neg] at him
    exact him
  have hr'' : iso.frameVec e.snd =
      Real.cos (π / 2 - α - β₁) • r' + Real.sin (π / 2 - α - β₁) • (n e.snd ⨯₃ r') := by
    rw [hcos_eq, hsin_eq]; exact hrot2
  rw [upsilonEdge_def]
  exact EuclideanGeometry.ofFrame_mul_su2ToSO3_euler hn1 hf1.1 hf1.2 hr'1 hn' hr''

private theorem frame_transport_walkHolonomy
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) {a b : Φ.Face} (p : Φ.dualGraph.Walk a b) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (decomp.toFaceIsometry.frameVec a) (n a ⨯₃ decomp.toFaceIsometry.frameVec a) *
      (EuclideanGeometry.su2ToSO3 (SimpleGraph.walkHolonomy (upsilonEdge decomp) p) :
        Matrix (Fin 3) (Fin 3) ℝ) =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (decomp.toFaceIsometry.frameVec b) (n b ⨯₃ decomp.toFaceIsometry.frameVec b) := by
  induction p with
  | nil => simp [SimpleGraph.walkHolonomy_nil]
  | cons h p ih =>
    rw [SimpleGraph.walkHolonomy_cons, map_mul, Submonoid.coe_mul, ← Matrix.mul_assoc,
      frame_transport_upsilonEdge decomp hori ⟨(_, _), h⟩, ih]

/-- For every closed walk `p` in `Φ.dualGraph`, the projected `SO(3)` holonomy of
`upsilonEdge decomp` is the identity. -/
theorem su2ToSO3_walkHolonomy_closed_eq_one
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) {u : Φ.Face} (p : Φ.dualGraph.Walk u u) :
    EuclideanGeometry.su2ToSO3 (SimpleGraph.walkHolonomy (upsilonEdge decomp) p) = 1 := by
  have htr := frame_transport_walkHolonomy decomp hori p
  have hfr := isFramedImmersion_iff.mp (decomp.toFaceIsometry.isFramedImmersion hori)
  have hf := hfr.2 u
  have hn : n u ⬝ᵥ n u = 1 := hori.dot_self_normal u
  have hcr : (n u ⨯₃ decomp.toFaceIsometry.frameVec u) ⬝ᵥ
      (n u ⨯₃ decomp.toFaceIsometry.frameVec u) = 1 :=
    cross_dot_self_eq_one hn hf.1 hf.2
  set F : Matrix (Fin 3) (Fin 3) ℝ :=
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
      (decomp.toFaceIsometry.frameVec u) (n u ⨯₃ decomp.toFaceIsometry.frameVec u)
  have hF_orth : Fᵀ * F = 1 := by
    have hmem : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨hf.1, hcr, dot_cross_self _ _⟩
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hmem.1
  apply Subtype.ext
  calc (EuclideanGeometry.su2ToSO3 (SimpleGraph.walkHolonomy (upsilonEdge decomp) p) :
          Matrix (Fin 3) (Fin 3) ℝ)
      = (Fᵀ * F) * (EuclideanGeometry.su2ToSO3
          (SimpleGraph.walkHolonomy (upsilonEdge decomp) p) : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [hF_orth, Matrix.one_mul]
    _ = Fᵀ * (F * (EuclideanGeometry.su2ToSO3
          (SimpleGraph.walkHolonomy (upsilonEdge decomp) p) : Matrix (Fin 3) (Fin 3) ℝ)) :=
        Matrix.mul_assoc _ _ _
    _ = Fᵀ * F := by rw [htr]
    _ = 1 := hF_orth

/-- Every closed dual walk has `SU(2)` holonomy in `{1, -1}`. -/
theorem walkHolonomy_closed_eq_one_or_neg_one
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) {u : Φ.Face} (p : Φ.dualGraph.Walk u u) :
    SimpleGraph.walkHolonomy (upsilonEdge decomp) p = 1 ∨
      SimpleGraph.walkHolonomy (upsilonEdge decomp) p = TauCeti.SU2.torusHom (-1) :=
  (EuclideanGeometry.su2ToSO3_eq_one_iff _).mp
    (su2ToSO3_walkHolonomy_closed_eq_one decomp hori p)

end FrameTransport

/-! ### Section 2: Vertex-Link Subdivided Cycle and Turning-Angle Decomposition -/

section VertexLinkCycle

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

private theorem torusHom_neg_one_mul_self :
    TauCeti.SU2.torusHom (-1) * TauCeti.SU2.torusHom (-1) = 1 := by
  rw [← map_mul]; simp

private theorem torusHom_neg_one_central (g : TauCeti.SU2) :
    TauCeti.SU2.torusHom (-1) * g = g * TauCeti.SU2.torusHom (-1) := by
  have hneg : (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    rw [TauCeti.SU2.coe_torusHom]; ext i j; fin_cases i <;> fin_cases j <;> simp
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hneg, neg_mul, mul_neg, Matrix.one_mul, Matrix.mul_one]

private theorem su2_central_self_inv_of_one_or_neg_one {g : TauCeti.SU2}
    (hg : g = 1 ∨ g = TauCeti.SU2.torusHom (-1)) :
    (∀ h : TauCeti.SU2, g * h = h * g) ∧ g⁻¹ = g := by
  rcases hg with rfl | rfl
  · exact ⟨fun h ↦ by simp, inv_one⟩
  · exact ⟨torusHom_neg_one_central, inv_eq_of_mul_eq_one_right torusHom_neg_one_mul_self⟩

private theorem upsilonZ_two_pi_int (m : ℤ) :
    EuclideanGeometry.upsilonZ (2 * π * (m : ℝ)) = (TauCeti.SU2.torusHom (-1)) ^ m := by
  induction m using Int.induction_on with
  | zero => simp [EuclideanGeometry.upsilonZ_zero]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, EuclideanGeometry.upsilonZ_add, ih,
      EuclideanGeometry.upsilonZ_two_pi, ← _root_.zpow_add_one]
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one, sub_eq_add_neg,
      EuclideanGeometry.upsilonZ_add, ih, EuclideanGeometry.upsilonZ_neg,
      EuclideanGeometry.upsilonZ_two_pi, ← _root_.zpow_sub_one]

private noncomputable def revLinkDualDart (Φ : G.SurfaceEmbedding.{u, w}) (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (v : V)
    (m : Fin (Φ.linkLen v)) : Φ.dualGraph.Dart :=
  ((Φ.dualDartEquiv hstr ho hsd).symm (vertexLinkRevDart Φ ho v m)).symm

private theorem revLinkDualDart_snd (hstr : Φ.IsStrong) (v : V) (m : Fin (Φ.linkLen v)) :
    (revLinkDualDart Φ hstr ho hsd v m).snd =
      Φ.faceOfDart ho (vertexLinkRevDart Φ ho v m) := by
  simp [revLinkDualDart, Φ.dualDartEquiv_symm_fst]

private theorem revLinkDualDart_fst (hstr : Φ.IsStrong) (v : V) (m : Fin (Φ.linkLen v)) :
    (revLinkDualDart Φ hstr ho hsd v m).fst =
      Φ.faceOfDart ho (vertexLinkRevDart Φ ho v ((finRotate (Φ.linkLen v)).symm m)) := by
  simp [revLinkDualDart, Φ.dualDartEquiv_symm_snd, faceOfDart_vertexLinkRevDart_symm]

private theorem revLinkDualDart_fst_finRotate (hstr : Φ.IsStrong) (v : V)
    (m : Fin (Φ.linkLen v)) :
    (revLinkDualDart Φ hstr ho hsd v (finRotate (Φ.linkLen v) m)).fst =
      (revLinkDualDart Φ hstr ho hsd v m).snd := by
  rw [revLinkDualDart_fst, Equiv.symm_apply_apply, revLinkDualDart_snd]

private theorem revLinkFace_injective (hstr : Φ.IsStrong) (v : V) :
    Function.Injective (fun m : Fin (Φ.linkLen v) ↦
      Φ.faceOfDart ho (vertexLinkRevDart Φ ho v m)) := by
  intro m₁ m₂ hface
  dsimp only at hface
  set d₁ := vertexLinkRevDart Φ ho v m₁
  set d₂ := vertexLinkRevDart Φ ho v m₂
  rcases h1eq : Φ.cornerOfDart ho d₁ with ⟨(f₁ : Φ.Face), (i₁ : Fin (Φ.sides f₁))⟩
  rcases h2eq : Φ.cornerOfDart ho d₂ with ⟨(f₂ : Φ.Face), (i₂ : Fin (Φ.sides f₂))⟩
  have hf1 : Φ.faceOfDart ho d₁ = f₁ := by rw [Φ.faceOfDart_def, h1eq]
  have hf2 : Φ.faceOfDart ho d₂ = f₂ := by rw [Φ.faceOfDart_def, h2eq]
  have hf : f₁ = f₂ := hf1.symm.trans (hface.trans hf2)
  subst hf
  have hs1 : Φ.side f₁ i₁ = d₁ := by
    have h := Φ.side_cornerOfDart ho d₁
    change Φ.side (Φ.cornerOfDart ho d₁).1 (Φ.cornerOfDart ho d₁).2 = d₁ at h
    generalize Φ.cornerOfDart ho d₁ = c at h h1eq
    subst h1eq
    exact h
  have hs2 : Φ.side f₁ i₂ = d₂ := by
    have h := Φ.side_cornerOfDart ho d₂
    change Φ.side (Φ.cornerOfDart ho d₂).1 (Φ.cornerOfDart ho d₂).2 = d₂ at h
    generalize Φ.cornerOfDart ho d₂ = c at h h2eq
    subst h2eq
    exact h
  have hv1 : Φ.faceVertex f₁ i₁ = v := by
    rw [Φ.faceVertex_def, hs1]; exact vertexLinkRevDart_fst Φ ho v m₁
  have hv2 : Φ.faceVertex f₁ i₂ = v := by
    rw [Φ.faceVertex_def, hs2]; exact vertexLinkRevDart_fst Φ ho v m₂
  have hidx : i₁ = i₂ := (Φ.isStrong_iff.mp hstr f₁).2 (hv1.trans hv2.symm)
  have hd : d₁ = d₂ := by rw [← hs1, hidx, hs2]
  have hd' : Φ.vertexLinkDart ho v (-m₁) = Φ.vertexLinkDart ho v (-m₂) := by
    simpa [d₁, d₂, vertexLinkRevDart_def] using hd
  have hbij := (Φ.vertexLinkDart_bijective ho v).1
  exact neg_injective (hbij (Subtype.ext hd'))

private theorem revLinkDualDart_edge_injective (hstr : Φ.IsStrong) (v : V) :
    Function.Injective (fun m : Fin (Φ.linkLen v) ↦ (revLinkDualDart Φ hstr ho hsd v m).edge) := by
  intro m₁ m₂ hedge
  have h3 : 3 ≤ Φ.linkLen v := Φ.three_le_linkLen hstr ho hsd v
  change s((revLinkDualDart Φ hstr ho hsd v m₁).fst, (revLinkDualDart Φ hstr ho hsd v m₁).snd) =
    s((revLinkDualDart Φ hstr ho hsd v m₂).fst, (revLinkDualDart Φ hstr ho hsd v m₂).snd) at hedge
  rw [Sym2.eq_iff] at hedge
  rcases hedge with ⟨_, h2⟩ | ⟨h1, h2⟩
  · rw [revLinkDualDart_snd, revLinkDualDart_snd] at h2
    exact revLinkFace_injective hstr v h2
  · rw [revLinkDualDart_fst, revLinkDualDart_snd] at h1
    rw [revLinkDualDart_snd, revLinkDualDart_fst] at h2
    have hm1 : (finRotate (Φ.linkLen v)).symm m₁ = m₂ := revLinkFace_injective hstr v h1
    have hm2 : m₁ = (finRotate (Φ.linkLen v)).symm m₂ := revLinkFace_injective hstr v h2
    have hrot1 : finRotate (Φ.linkLen v) m₁ = m₂ := by rw [hm2, Equiv.apply_symm_apply]
    have hrot2 : finRotate (Φ.linkLen v) m₂ = m₁ := by rw [← hm1, Equiv.apply_symm_apply]
    have hrot : finRotate (Φ.linkLen v) (finRotate (Φ.linkLen v) m₁) = m₁ := by
      rw [hrot1, hrot2]
    have hval : (m₁.1 + 2) % Φ.linkLen v = m₁.1 := by
      have hv := congrArg Fin.val hrot
      have : NeZero (Φ.linkLen v) := ⟨by omega⟩
      have h1val : (1 : Fin (Φ.linkLen v)).1 = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      simp only [finRotate_apply, Fin.val_add, h1val] at hv
      have hmod : ((m₁.1 + 1) % Φ.linkLen v + 1) % Φ.linkLen v = (m₁.1 + 2) % Φ.linkLen v := by
        have h := (Nat.mod_modEq (m₁.1 + 1) (Φ.linkLen v)).add_right 1
        rw [Nat.ModEq, Nat.add_assoc] at h
        exact h
      rw [hmod] at hv
      exact hv
    by_cases hlt : m₁.1 + 2 < Φ.linkLen v
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : (m₁.1 + 2) % Φ.linkLen v = m₁.1 + 2 - Φ.linkLen v := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hval; omega

private theorem dualDartAxisVec_revLinkDualDart (hstr : Φ.IsStrong) (v : V)
    (m : Fin (Φ.linkLen v)) :
    dualDartAxisVec Φ hstr ho hsd x (revLinkDualDart Φ hstr ho hsd v m) =
      vertexFan Φ ho x v m := by
  rw [revLinkDualDart, dualDartAxisVec_symm, dualDartAxisVec_def, Equiv.apply_symm_apply,
    vertexFan_def]
  set d := vertexLinkRevDart Φ ho v m
  have hfst : d.fst = v := vertexLinkRevDart_fst Φ ho v m
  dsimp only
  rw [hfst, ← neg_sub (x d.snd) (x v), neg_dotProduct, dotProduct_neg, neg_neg, smul_neg, neg_neg]

private theorem dihedralAngle_revLinkDualDart (hori : IsOrientedImmersion Φ htri ho x n) (v : V)
    (m : Fin (Φ.linkLen v)) :
    dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n
        (revLinkDualDart Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd v m) =
      EuclideanGeometry.fanDihedral (vertexFan Φ ho x v) m := by
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  rw [dihedralAngle_def, dualDartAxisVec_revLinkDualDart hstr v m, revLinkDualDart_fst hstr v m,
    revLinkDualDart_snd hstr v m, ← hori.fanNormal_vertexFan v, ← hori.fanNormal_vertexFan v,
    EuclideanGeometry.fanDihedral_def]

private theorem armVertex_eq_inl_fst (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)} (h0 : r.1 = 0) :
    SubdividedPlanarDecomposition.armVertex (k := k) e r = Sum.inl e.fst := by
  rw [SubdividedPlanarDecomposition.armVertex_def]; simp [h0]

private theorem armVertex_eq_inr_self (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (h1 : 0 < r.1) (h2 : r.1 ≤ k + 1) :
    SubdividedPlanarDecomposition.armVertex (k := k) e r =
      Sum.inr (e, ⟨r.1 - 1, by omega⟩) := by
  rw [SubdividedPlanarDecomposition.armVertex_def]
  split_ifs <;> first | omega | rfl

private theorem armVertex_eq_inr_symm (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (h1 : k + 1 < r.1) (h2 : r.1 < 2 * k + 3) :
    SubdividedPlanarDecomposition.armVertex (k := k) e r =
      Sum.inr (e.symm, ⟨2 * k + 2 - r.1, by omega⟩) := by
  rw [SubdividedPlanarDecomposition.armVertex_def]
  split_ifs <;> first | omega | rfl

private theorem armVertex_eq_inl_snd (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (hlast : r.1 = 2 * k + 3) :
    SubdividedPlanarDecomposition.armVertex (k := k) e r = Sum.inl e.snd := by
  rw [SubdividedPlanarDecomposition.armVertex_def]
  split_ifs <;> first | omega | rfl

/-- Walk in `dualSubGraph Φ k` traversing subdivided arm `e` in `2 * k + 3` steps. -/
private def armWalkSeg (e : Φ.dualGraph.Dart) :
    (m : ℕ) → (hm : m ≤ 2 * k + 3) →
      (dualSubGraph Φ k).Walk
        (SubdividedPlanarDecomposition.armVertex (k := k) e ⟨0, by omega⟩)
        (SubdividedPlanarDecomposition.armVertex (k := k) e ⟨m, by omega⟩)
  | 0, _ => .nil
  | m + 1, hm =>
    (armWalkSeg e m (by omega)).concat
      (SubdividedPlanarDecomposition.armVertex_adj (k := k) e ⟨m, by omega⟩)

private theorem length_armWalkSeg (e : Φ.dualGraph.Dart) (m : ℕ) (hm : m ≤ 2 * k + 3) :
    (armWalkSeg (k := k) e m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [armWalkSeg, Walk.length_concat, ih (by omega)]

private theorem getVert_armWalkSeg (e : Φ.dualGraph.Dart) (m : ℕ) (hm : m ≤ 2 * k + 3)
    (i : ℕ) (hi : i ≤ m) :
    (armWalkSeg (k := k) e m hm).getVert i =
      SubdividedPlanarDecomposition.armVertex (k := k) e ⟨i, by omega⟩ := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ m ih =>
    rw [armWalkSeg, Walk.concat_eq_append, Walk.getVert_append, length_armWalkSeg]
    split_ifs with him
    · exact ih (by omega) (by omega)
    · rcases (by omega : i = m ∨ i = m + 1) with rfl | rfl
      · simp
      · simp

private def armWalk (e : Φ.dualGraph.Dart) :
    (dualSubGraph Φ k).Walk (Sum.inl e.fst) (Sum.inl e.snd) :=
  (armWalkSeg (k := k) e (2 * k + 3) le_rfl).copy
    (armVertex_eq_inl_fst e rfl)
    (armVertex_eq_inl_snd e rfl)

private theorem length_armWalk (e : Φ.dualGraph.Dart) :
    (armWalk (k := k) e).length = 2 * k + 3 := by
  rw [armWalk, Walk.length_copy, length_armWalkSeg]

private theorem getVert_armWalk (e : Φ.dualGraph.Dart) (i : ℕ) (hi : i ≤ 2 * k + 3) :
    (armWalk (k := k) e).getVert i =
      SubdividedPlanarDecomposition.armVertex (k := k) e ⟨i, by omega⟩ := by
  rw [armWalk, Walk.getVert_copy]
  exact getVert_armWalkSeg e (2 * k + 3) le_rfl i hi

/-- Concatenate the first `m` subdivided arms of the reversed vertex link around `v`. -/
private noncomputable def vertexLinkSubWalkSeg (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (v : V) :
    (m : ℕ) → (hm : m ≤ Φ.linkLen v) →
      (dualSubGraph Φ k).Walk
        (Sum.inl (revLinkDualDart Φ hstr ho hsd v 0).fst)
        (Sum.inl (revLinkDualDart Φ hstr ho hsd v
          ⟨m % Φ.linkLen v, Nat.mod_lt _ (Φ.linkLen_pos v)⟩).fst)
  | 0, _ => .nil
  | m + 1, hm =>
    have hlt : m < Φ.linkLen v := by omega
    have hmod : m % Φ.linkLen v = m := Nat.mod_eq_of_lt hlt
    have hnext : (revLinkDualDart Φ hstr ho hsd v ⟨m, hlt⟩).snd =
        (revLinkDualDart Φ hstr ho hsd v
          ⟨(m + 1) % Φ.linkLen v, Nat.mod_lt _ (Φ.linkLen_pos v)⟩).fst := by
      have hrot : finRotate (Φ.linkLen v) ⟨m, hlt⟩ =
          ⟨(m + 1) % Φ.linkLen v, Nat.mod_lt _ (Φ.linkLen_pos v)⟩ := by
        ext; simp [finRotate_apply, Fin.val_add]
      rw [← hrot, revLinkDualDart_fst_finRotate hstr v]
    (vertexLinkSubWalkSeg hstr ho hsd v m (by omega)).append
      ((armWalk (k := k) (revLinkDualDart Φ hstr ho hsd v ⟨m, hlt⟩)).copy
        (by simp [hmod]) (congrArg Sum.inl hnext))

private theorem length_vertexLinkSubWalkSeg (hstr : Φ.IsStrong) (v : V) (m : ℕ)
    (hm : m ≤ Φ.linkLen v) :
    (vertexLinkSubWalkSeg (k := k) hstr ho hsd v m hm).length = m * (2 * k + 3) := by
  induction m with
  | zero => simp [vertexLinkSubWalkSeg]
  | succ m ih =>
    rw [vertexLinkSubWalkSeg, Walk.length_append, Walk.length_copy, length_armWalk, ih (by omega)]
    ring

private theorem getVert_vertexLinkSubWalkSeg (hstr : Φ.IsStrong) (v : V) (m : ℕ)
    (hm : m ≤ Φ.linkLen v) (q r : ℕ) (hq : q < m) (hr : r ≤ 2 * k + 3) :
    (vertexLinkSubWalkSeg (k := k) hstr ho hsd v m hm).getVert (q * (2 * k + 3) + r) =
      SubdividedPlanarDecomposition.armVertex (k := k)
        (revLinkDualDart Φ hstr ho hsd v ⟨q, by omega⟩) ⟨r, by omega⟩ := by
  induction m with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ m ih =>
    rw [vertexLinkSubWalkSeg, Walk.getVert_append, length_vertexLinkSubWalkSeg]
    split_ifs with hlt
    · exact ih (by omega) (by nlinarith)
    · by_cases hqm : q < m
      · have hle : m * (2 * k + 3) ≤ q * (2 * k + 3) + r := Nat.le_of_not_lt hlt
        have hmul1 : (q + 1) * (2 * k + 3) ≤ m * (2 * k + 3) :=
          Nat.mul_le_mul_right (2 * k + 3) hqm
        have hmul2 : (q + 1) * (2 * k + 3) = q * (2 * k + 3) + (2 * k + 3) := by ring
        have hmeq : m * (2 * k + 3) = q * (2 * k + 3) + r := by omega
        have hr_eq : r = 2 * k + 3 := by omega
        have hq_eq : q + 1 = m ∧ r = 2 * k + 3 :=
          ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * k + 3) (by omega), hr_eq⟩
        have hsub0 : q * (2 * k + 3) + r - m * (2 * k + 3) = 0 := by omega
        rw [hsub0, Walk.getVert_copy, getVert_armWalk _ 0 (by omega),
          armVertex_eq_inl_fst _ rfl, armVertex_eq_inl_snd _ hq_eq.2]
        have hrot : finRotate (Φ.linkLen v) ⟨q, by omega⟩ = ⟨m, by omega⟩ := by
          ext; simp [finRotate_apply, Fin.val_add, hq_eq.1,
            Nat.mod_eq_of_lt (by omega : m < Φ.linkLen v)]
        rw [← hrot, revLinkDualDart_fst_finRotate hstr v]
      · obtain rfl : q = m := by omega
        rw [Nat.add_sub_cancel_left, Walk.getVert_copy]
        exact getVert_armWalk _ r hr

private noncomputable def subdividedVertexLinkWalk (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (v : V) :
    (dualSubGraph Φ k).Walk
      (Sum.inl (revLinkDualDart Φ hstr ho hsd v 0).fst)
      (Sum.inl (revLinkDualDart Φ hstr ho hsd v 0).fst) :=
  (vertexLinkSubWalkSeg (k := k) hstr ho hsd v (Φ.linkLen v) le_rfl).copy rfl
    (by
      apply congrArg (fun a ↦ Sum.inl (revLinkDualDart Φ hstr ho hsd v a).fst)
      ext; simp)

private theorem length_subdividedVertexLinkWalk (hstr : Φ.IsStrong) (v : V) :
    (subdividedVertexLinkWalk (k := k) hstr ho hsd v).length = Φ.linkLen v * (2 * k + 3) := by
  rw [subdividedVertexLinkWalk, Walk.length_copy, length_vertexLinkSubWalkSeg]

private theorem getVert_subdividedVertexLinkWalk (hstr : Φ.IsStrong) (v : V)
    (q r : ℕ) (hq : q < Φ.linkLen v) (hr : r ≤ 2 * k + 3) :
    (subdividedVertexLinkWalk (k := k) hstr ho hsd v).getVert (q * (2 * k + 3) + r) =
      SubdividedPlanarDecomposition.armVertex (k := k)
        (revLinkDualDart Φ hstr ho hsd v ⟨q, hq⟩) ⟨r, by omega⟩ := by
  rw [subdividedVertexLinkWalk, Walk.getVert_copy]
  exact getVert_vertexLinkSubWalkSeg hstr v (Φ.linkLen v) le_rfl q r hq hr

private theorem armVertex_eq_inr_of_pos_lt (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (hr1 : 0 < r.1) (hr2 : r.1 < 2 * k + 3) :
    ∃ (e' : Φ.dualGraph.Dart) (j : Fin (k + 1)),
      SubdividedPlanarDecomposition.armVertex (k := k) e r = Sum.inr (e', j) ∧
        e'.edge = e.edge ∧
        ((r.1 ≤ k + 1 ∧ e' = e ∧ j.1 = r.1 - 1) ∨
          (k + 1 < r.1 ∧ e' = e.symm ∧ j.1 = 2 * k + 2 - r.1)) := by
  by_cases hmid : r.1 ≤ k + 1
  · refine ⟨e, ⟨r.1 - 1, by omega⟩, armVertex_eq_inr_self e hr1 hmid, rfl,
      Or.inl ⟨hmid, rfl, rfl⟩⟩
  · refine ⟨e.symm, ⟨2 * k + 2 - r.1, by omega⟩,
      armVertex_eq_inr_symm e (by omega) hr2,
      Dart.edge_symm e, Or.inr ⟨by omega, rfl, rfl⟩⟩

private theorem isCycle_subdividedVertexLinkWalk (hstr : Φ.IsStrong) (v : V) :
    (subdividedVertexLinkWalk (k := k) hstr ho hsd v).IsCycle := by
  set p := subdividedVertexLinkWalk (k := k) hstr ho hsd v
  have hL : 3 ≤ Φ.linkLen v := Φ.three_le_linkLen hstr ho hsd v
  have hlen : p.length = Φ.linkLen v * (2 * k + 3) := length_subdividedVertexLinkWalk hstr v
  have hp3 : 3 ≤ p.length := by rw [hlen]; nlinarith
  have htail_len : p.support.tail.length = p.length := by simp [Walk.length_support]
  have hget_tail : ∀ (j : ℕ) (hj : j < p.length),
      p.support.tail[j]'(by omega) = p.getVert (j + 1) := fun j hj ↦ by
    rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem p (by omega)]
  have hnodup : p.support.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    dsimp only at heq
    have hi1' : i₁ < p.length := by omega
    have hi2' : i₂ < p.length := by omega
    rw [hget_tail i₁ hi1', hget_tail i₂ hi2'] at heq
    have h1 : ∀ (j : ℕ) (hj : j < p.length),
        ∃ q r : ℕ, q < Φ.linkLen v ∧ 1 ≤ r ∧ r ≤ 2 * k + 3 ∧ j + 1 = q * (2 * k + 3) + r := by
      intro j hj
      refine ⟨j / (2 * k + 3), j % (2 * k + 3) + 1, ?_, by omega, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      · have := Nat.mod_lt j (by omega : 0 < 2 * k + 3); omega
      · have hdm := Nat.div_add_mod j (2 * k + 3)
        rw [Nat.mul_comm] at hdm
        omega
    obtain ⟨q₁, r₁, hq1, hr1a, hr1b, hj1⟩ := h1 i₁ hi1'
    obtain ⟨q₂, r₂, hq2, hr2a, hr2b, hj2⟩ := h1 i₂ hi2'
    rw [hj1, hj2, getVert_subdividedVertexLinkWalk hstr v q₁ r₁ hq1 hr1b,
      getVert_subdividedVertexLinkWalk hstr v q₂ r₂ hq2 hr2b] at heq
    by_cases hlast1 : r₁ = 2 * k + 3
    · rw [armVertex_eq_inl_snd _ hlast1] at heq
      by_cases hlast2 : r₂ = 2 * k + 3
      · rw [armVertex_eq_inl_snd _ hlast2] at heq
        have hsnd := Sum.inl.inj heq
        rw [revLinkDualDart_snd, revLinkDualDart_snd] at hsnd
        have hq : (⟨q₁, hq1⟩ : Fin (Φ.linkLen v)) = ⟨q₂, hq2⟩ := revLinkFace_injective hstr v hsnd
        obtain rfl : q₁ = q₂ := congrArg Fin.val hq
        ext; dsimp only; linarith
      · obtain ⟨e', j', h2', -, -⟩ :=
          armVertex_eq_inr_of_pos_lt (k := k) (revLinkDualDart Φ hstr ho hsd v ⟨q₂, hq2⟩)
            (r := ⟨r₂, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        rw [h2'] at heq; exact absurd heq Sum.inl_ne_inr
    · obtain ⟨e₁, j₁, h1', hedge1, hcases1⟩ :=
        armVertex_eq_inr_of_pos_lt (k := k) (revLinkDualDart Φ hstr ho hsd v ⟨q₁, hq1⟩)
          (r := ⟨r₁, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      rw [h1'] at heq
      by_cases hlast2 : r₂ = 2 * k + 3
      · rw [armVertex_eq_inl_snd _ hlast2] at heq
        exact absurd heq Sum.inr_ne_inl
      · obtain ⟨e₂, j₂, h2', hedge2, hcases2⟩ :=
          armVertex_eq_inr_of_pos_lt (k := k) (revLinkDualDart Φ hstr ho hsd v ⟨q₂, hq2⟩)
            (r := ⟨r₂, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        rw [h2'] at heq
        have hpair := Sum.inr.inj heq
        have he12 : e₁ = e₂ := congrArg Prod.fst hpair
        have hj12 : j₁ = j₂ := congrArg Prod.snd hpair
        have hq : (⟨q₁, hq1⟩ : Fin (Φ.linkLen v)) = ⟨q₂, hq2⟩ :=
          revLinkDualDart_edge_injective hstr v
            (hedge1.symm.trans ((congrArg Dart.edge he12).trans hedge2))
        obtain rfl : q₁ = q₂ := congrArg Fin.val hq
        have hne_symm : revLinkDualDart Φ hstr ho hsd v ⟨q₁, hq1⟩ ≠
            (revLinkDualDart Φ hstr ho hsd v ⟨q₁, hq1⟩).symm :=
          (Dart.symm_ne _).symm
        rcases hcases1 with ⟨_, rfl, hrj1⟩ | ⟨_, rfl, hrj1⟩ <;>
          rcases hcases2 with ⟨_, rfl, hrj2⟩ | ⟨_, rfl, hrj2⟩
        · have hr12 : r₁ = r₂ := by
            dsimp only at hrj1 hrj2; have := congrArg Fin.val hj12; omega
          ext; dsimp only; linarith
        · exact absurd he12 hne_symm
        · exact absurd he12.symm hne_symm
        · have hr12 : r₁ = r₂ := by
            dsimp only at hrj1 hrj2; have := congrArg Fin.val hj12; omega
          ext; dsimp only; linarith
  have hget_inj : ∀ {a b : ℕ}, 1 ≤ a → a ≤ p.length → 1 ≤ b → b ≤ p.length →
      p.getVert a = p.getVert b → a = b := by
    intro a b ha1 ha2 hb1 hb2 hab
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hidx : (⟨a - 1, by omega⟩ : Fin p.support.tail.length) = ⟨b - 1, by omega⟩ := by
      apply hinj
      dsimp only
      rw [hget_tail (a - 1) (by omega), hget_tail (b - 1) (by omega),
        show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
      exact hab
    have hval := congrArg Fin.val hidx
    dsimp only at hval
    omega
  have htrail : p.IsTrail := by
    rw [Walk.isTrail_def, List.nodup_iff_injective_getElem]
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hedge
    dsimp only at hedge
    have helen : p.edges.length = p.length := Walk.length_edges p
    have hi1' : i₁ < p.length := by omega
    have hi2' : i₂ < p.length := by omega
    have hedge_at : ∀ (j : ℕ) (hj : j < p.edges.length),
        p.edges[j] = s(p.getVert j, p.getVert (j + 1)) := fun j hj ↦ by
      rw [Walk.getVert_eq_support_getElem p (by omega),
        Walk.getVert_eq_support_getElem p (by omega)]
      simp only [Walk.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail]
    rw [hedge_at i₁ hi₁, hedge_at i₂ hi₂, Sym2.eq_iff] at hedge
    rcases hedge with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have := hget_inj (by omega) (by omega) (by omega) (by omega) h2
      ext; dsimp only; omega
    · by_cases hi10 : i₁ = 0
      · subst hi10
        have h0eq : p.getVert 0 = p.getVert p.length := by
          rw [Walk.getVert_zero, Walk.getVert_length]
        rw [h0eq] at h1
        have hp1 := hget_inj (by omega) (by omega) (by omega) (by omega) h1
        by_cases hi20 : i₂ = 0
        · ext; dsimp only; omega
        · have hp2 := hget_inj (by omega) (by omega) (by omega) (by omega) h2
          omega
      · have hp1 := hget_inj (by omega) (by omega) (by omega) (by omega) h1
        by_cases hi20 : i₂ = 0
        · subst hi20
          have h0eq : p.getVert 0 = p.getVert p.length := by
            rw [Walk.getVert_zero, Walk.getVert_length]
          rw [h0eq] at h2
          have hp2 := hget_inj (by omega) (by omega) (by omega) (by omega) h2
          omega
        · have hp2 := hget_inj (by omega) (by omega) (by omega) (by omega) h2
          omega
  exact (Walk.isCycle_def p).mpr ⟨htrail, fun hnil ↦ by
    have h0 : p.length = 0 := by rw [hnil]; rfl
    have hpos : 0 < p.length := by rw [hlen]; nlinarith
    omega, hnodup⟩

private theorem face_turn_turningAngle
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (v : V) (m : Fin (Φ.linkLen v)) :
    let hstr := (Φ.isTriangulation_iff.mp htri).1
    let q := revLinkDualDart Φ hstr ho hsd v
    SimpleGraph.turningAngle decomp.vertexPos
        (SubdividedPlanarDecomposition.armDart (k := k) (q m) (Fin.last (2 * k + 2)))
        (SubdividedPlanarDecomposition.armDart (k := k) (q (finRotate (Φ.linkLen v) m)) 0) =
      -EuclideanGeometry.fanAngle (vertexFan Φ ho x v) m := by
  dsimp only
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  set iso := decomp.toFaceIsometry
  set q := revLinkDualDart Φ hstr ho hsd v
  set r := vertexFan Φ ho x v
  set m' := finRotate (Φ.linkLen v) m
  set u := (q m).snd
  have hu_fst : (q m').fst = u := revLinkDualDart_fst_finRotate hstr v m
  set d_in := SubdividedPlanarDecomposition.armDart (k := k) (q m) (Fin.last (2 * k + 2))
  set d_out := SubdividedPlanarDecomposition.armDart (k := k) (q m') 0
  have hd_in_vec : decomp.vertexPos d_in.snd - decomp.vertexPos d_in.fst =
      -(iso.zPort hsd (q m).symm - iso.zFace u) := by
    simp only [d_in, SubdividedPlanarDecomposition.armDart_last, decomp.vertexPos_inl,
      decomp.vertexPos_inr, decomp.zBridge_zero]
    ring
  have hd_out_vec : decomp.vertexPos d_out.snd - decomp.vertexPos d_out.fst =
      iso.zPort hsd (q m') - iso.zFace u := by
    simp only [d_out, SubdividedPlanarDecomposition.armDart_zero, decomp.vertexPos_inl,
      decomp.vertexPos_inr, decomp.zBridge_zero, hu_fst]
    rfl
  obtain ⟨_, _, h1, hh1_pos, hvec1, _⟩ := iso.zPort_mem_openSegment_and_spoke hori hsd (q m).symm
  obtain ⟨_, _, h2, hh2_pos, hvec2, _⟩ := iso.zPort_mem_openSegment_and_spoke hori hsd (q m')
  change iso.zPort hsd (q m).symm - iso.zFace u = _ at hvec1
  rw [hu_fst] at hvec2
  have hratio : (decomp.vertexPos d_out.snd - decomp.vertexPos d_out.fst) /
      (decomp.vertexPos d_in.snd - decomp.vertexPos d_in.fst) =
      ((h2 / h1 : ℝ) : ℂ) *
        (-Complex.exp (Complex.I * ((iso.betaAngle hsd (q m') -
          iso.betaAngle hsd (q m).symm : ℝ) : ℂ))) := by
    rw [hd_in_vec, hd_out_vec, hvec1, hvec2]
    have hh1_ne : (h1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh1_pos.ne'
    have hexp_ne : Complex.exp (Complex.I * (iso.betaAngle hsd (q m).symm : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [Complex.ofReal_div]
    field_simp [hh1_ne, hexp_ne, hI_ne]
    rw [show Complex.I * ((iso.betaAngle hsd (q m') - iso.betaAngle hsd (q m).symm : ℝ) : ℂ) =
      Complex.I * (iso.betaAngle hsd (q m') : ℂ) -
        Complex.I * (iso.betaAngle hsd (q m).symm : ℂ) by push_cast; ring, Complex.exp_sub]
    field_simp [hexp_ne]
  have hdot_rot :
      -Complex.exp (Complex.I * ((iso.betaAngle hsd (q m') -
        iso.betaAngle hsd (q m).symm : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-EuclideanGeometry.fanAngle r m : ℝ) : ℂ)) := by
    have hrm := dualDartAxisVec_revLinkDualDart (ho := ho) (hsd := hsd) (x := x) hstr v m
    have hrm' := dualDartAxisVec_revLinkDualDart (ho := ho) (hsd := hsd) (x := x) hstr v m'
    have hneg_rm : dualDartAxisVec Φ hstr ho hsd x (q m).symm = -r m := by
      rw [dualDartAxisVec_symm, hrm]
    have ha1 := iso.dualDartAxisVec_eq_rotate_frameVec hori hsd (q m).symm
    have ha2 := iso.dualDartAxisVec_eq_rotate_frameVec hori hsd (q m')
    change _ = Real.cos (iso.betaAngle hsd (q m).symm - π / 2) • iso.frameVec u +
      Real.sin (iso.betaAngle hsd (q m).symm - π / 2) • (n u ⨯₃ iso.frameVec u) at ha1
    rw [hu_fst] at ha2
    rw [hneg_rm] at ha1; rw [hrm'] at ha2
    change r m' = _ at ha2
    have hrm_eq : r m =
        -Real.cos (iso.betaAngle hsd (q m).symm - π / 2) • iso.frameVec u +
          (-Real.sin (iso.betaAngle hsd (q m).symm - π / 2)) • (n u ⨯₃ iso.frameVec u) := by
      have := congrArg Neg.neg ha1; simp only [neg_neg, neg_add, ← neg_smul] at this; exact this
    have hfr := (isFramedImmersion_iff.mp (iso.isFramedImmersion hori)).2 u
    have hn_u : n u ⬝ᵥ n u = 1 := hori.dot_self_normal u
    have hcross_u : (n u ⨯₃ iso.frameVec u) ⬝ᵥ (n u ⨯₃ iso.frameVec u) = 1 :=
      cross_dot_self_eq_one hn_u hfr.1 hfr.2
    have hrot_fan := EuclideanGeometry.unitVecCrossNorm_rotate_formula
      (hori.vertexFan_dot_self v m) (hori.vertexFan_dot_self v m')
      (hori.vertexFan_cross_ne_zero v m)
    dsimp only at hrot_fan
    have hnu_eq : EuclideanGeometry.unitVecCrossNorm (r m) (r m') = n u := by
      rw [← EuclideanGeometry.fanNormal_def, hori.fanNormal_vertexFan v m,
        ← revLinkDualDart_snd hstr]
    rw [hnu_eq, ← EuclideanGeometry.fanAngle_def] at hrot_fan
    change r m' = Real.cos (-EuclideanGeometry.fanAngle r m) • r m +
      Real.sin (-EuclideanGeometry.fanAngle r m) • (n u ⨯₃ r m) at hrot_fan
    have hdot_eq : r m ⬝ᵥ r m' = Real.cos (EuclideanGeometry.fanAngle r m) := by
      rw [EuclideanGeometry.fanAngle_def, Real.cos_arccos]
      · have h1 : r m ⬝ᵥ r m = 1 := hori.vertexFan_dot_self v m
        have h2 : r m' ⬝ᵥ r m' = 1 := hori.vertexFan_dot_self v m'
        have hsq : 0 ≤ (r m + r m') ⬝ᵥ (r m + r m') :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        simp only [add_dotProduct, dotProduct_add, h1, h2, dotProduct_comm (r m') (r m)] at hsq
        linarith
      · have h1 : r m ⬝ᵥ r m = 1 := hori.vertexFan_dot_self v m
        have h2 : r m' ⬝ᵥ r m' = 1 := hori.vertexFan_dot_self v m'
        have hsq : 0 ≤ (r m - r m') ⬝ᵥ (r m - r m') :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        simp only [sub_dotProduct, dotProduct_sub, h1, h2, dotProduct_comm (r m') (r m)] at hsq
        linarith
    have hsin_eq : (n u ⨯₃ r m) ⬝ᵥ r m' = -Real.sin (EuclideanGeometry.fanAngle r m) := by
      have hnu_rm : n u ⬝ᵥ r m = 0 := by
        rw [← hnu_eq]
        exact (dotProduct_comm _ _).trans (EuclideanGeometry.dot_left_unitVecCrossNorm _ _)
      have hcr_norm : (n u ⨯₃ r m) ⬝ᵥ (n u ⨯₃ r m) = 1 :=
        cross_dot_self_eq_one hn_u (hori.vertexFan_dot_self v m) hnu_rm
      rw [hrot_fan, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_comm (n u ⨯₃ r m) (r m), dot_cross_self, hcr_norm]
      simp
    have hre_calc : -Real.cos (iso.betaAngle hsd (q m') - iso.betaAngle hsd (q m).symm) =
        Real.cos (-EuclideanGeometry.fanAngle r m) := by
      rw [Real.cos_neg, ← hdot_eq, hrm_eq, ha2]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hfr.1, hcross_u, dot_cross_self, dotProduct_comm (n u ⨯₃ iso.frameVec u) (iso.frameVec u),
        mul_zero, add_zero, zero_add, mul_one]
      have hcs := Real.cos_sub (iso.betaAngle hsd (q m') - π / 2)
        (iso.betaAngle hsd (q m).symm - π / 2)
      rw [show (iso.betaAngle hsd (q m') - π / 2) - (iso.betaAngle hsd (q m).symm - π / 2) =
        iso.betaAngle hsd (q m') - iso.betaAngle hsd (q m).symm by ring] at hcs
      linarith
    have him_calc : -Real.sin (iso.betaAngle hsd (q m') - iso.betaAngle hsd (q m).symm) =
        Real.sin (-EuclideanGeometry.fanAngle r m) := by
      rw [Real.sin_neg, ← hsin_eq]
      have hcr_rm : n u ⨯₃ r m =
          Real.sin (iso.betaAngle hsd (q m).symm - π / 2) • iso.frameVec u +
            (-Real.cos (iso.betaAngle hsd (q m).symm - π / 2)) • (n u ⨯₃ iso.frameVec u) := by
        rw [hrm_eq, map_add, map_smul, map_smul, cross_cross_orth_left hn_u hfr.2]
        simp only [smul_neg, neg_smul, neg_neg, add_comm]
      rw [hcr_rm, ha2]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hfr.1, hcross_u, dot_cross_self, dotProduct_comm (n u ⨯₃ iso.frameVec u) (iso.frameVec u),
        mul_zero, add_zero, zero_add, mul_one]
      have hsn := Real.sin_sub (iso.betaAngle hsd (q m') - π / 2)
        (iso.betaAngle hsd (q m).symm - π / 2)
      rw [show (iso.betaAngle hsd (q m') - π / 2) - (iso.betaAngle hsd (q m).symm - π / 2) =
        iso.betaAngle hsd (q m') - iso.betaAngle hsd (q m).symm by ring] at hsn
      linarith
    apply Complex.ext
    · rw [Complex.neg_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
        mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      exact hre_calc
    · rw [Complex.neg_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
        mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      exact him_calc
  have hdot_pos : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < w ⬝ᵥ w := fun w hw ↦ by
    by_contra hle; push Not at hle
    have h0 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 0 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hle
    apply hw; ext i; fin_cases i <;>
      simpa using (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)] : w _ = 0)
  have hfan_pos : 0 < EuclideanGeometry.fanAngle r m := by
    rw [EuclideanGeometry.fanAngle_def]
    refine Real.arccos_pos.mpr ?_
    have h1 : r m ⬝ᵥ r m = 1 := hori.vertexFan_dot_self v m
    have h2 : r m' ⬝ᵥ r m' = 1 := hori.vertexFan_dot_self v m'
    have hnc : r m ⨯₃ r m' ≠ 0 := hori.vertexFan_cross_ne_zero v m
    have hne : r m ≠ r m' := fun heq ↦ hnc (by rw [heq, cross_self])
    have hpos : 0 < (r m - r m') ⬝ᵥ (r m - r m') := hdot_pos _ (sub_ne_zero.mpr hne)
    simp only [sub_dotProduct, dotProduct_sub, h1, h2, dotProduct_comm (r m') (r m)] at hpos
    linarith
  have hfan_lt_pi : EuclideanGeometry.fanAngle r m < π := by
    rw [EuclideanGeometry.fanAngle_def]
    refine Real.arccos_lt_pi.mpr ?_
    have h1 : r m ⬝ᵥ r m = 1 := hori.vertexFan_dot_self v m
    have h2 : r m' ⬝ᵥ r m' = 1 := hori.vertexFan_dot_self v m'
    have hnc : r m ⨯₃ r m' ≠ 0 := hori.vertexFan_cross_ne_zero v m
    have hne : r m ≠ -r m' := fun heq ↦ hnc (by rw [heq]; simp)
    have hpos : 0 < (r m + r m') ⬝ᵥ (r m + r m') :=
      hdot_pos _ (fun h ↦ hne (eq_neg_of_add_eq_zero_left h))
    simp only [add_dotProduct, dotProduct_add, h1, h2, dotProduct_comm (r m') (r m)] at hpos
    linarith
  rw [SimpleGraph.turningAngle_def, hratio, hdot_rot,
    Complex.arg_real_mul _ (div_pos hh2_pos hh1_pos),
    mul_comm Complex.I, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self (by positivity : (0 : ℝ) < 2 * π)).mpr ⟨by linarith, by linarith⟩

private theorem sum_alpha_sub_fanAngle_eq_pm_two_pi
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (v : V) :
    let hstr := (Φ.isTriangulation_iff.mp htri).1
    let q := revLinkDualDart Φ hstr ho hsd v
    (∑ m : Fin (Φ.linkLen v),
      (decomp.alphaAngle (q m) - EuclideanGeometry.fanAngle (vertexFan Φ ho x v) m)) = 2 * π ∨
    (∑ m : Fin (Φ.linkLen v),
      (decomp.alphaAngle (q m) - EuclideanGeometry.fanAngle (vertexFan Φ ho x v) m)) =
      -(2 * π) := by
  dsimp only
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  set q := revLinkDualDart Φ hstr ho hsd v
  set p := subdividedVertexLinkWalk (k := k) hstr ho hsd v
  have hc : p.IsCycle := isCycle_subdividedVertexLinkWalk hstr v
  have hsum := hc.sum_turningAngle_eq decomp.isStraightLinePlanar_vertexPos
  have hlen : p.length = Φ.linkLen v * (2 * k + 3) := length_subdividedVertexLinkWalk hstr v
  have hp_gt1 : 1 < p.length := by
    have hL := Φ.three_le_linkLen hstr ho hsd v
    rw [hlen]; nlinarith
  have hfin_rot_val : ∀ (a : Fin p.length),
      (finRotate p.length a).1 = (a.1 + 1) % p.length := fun a ↦ by
    have : NeZero p.length := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one']
    simp [Nat.mod_eq_of_lt hp_gt1]
  have hdart : ∀ (m : Fin (Φ.linkLen v)) (j : Fin (2 * k + 3)),
      hc.dartAt ⟨m.1 * (2 * k + 3) + j.1, by rw [hlen]; nlinarith [m.isLt, j.isLt]⟩ =
        SubdividedPlanarDecomposition.armDart (k := k) (q m) j := by
    intro m j
    apply Dart.ext
    refine Prod.ext ?_ ?_
    · rw [hc.dartAt_fst, getVert_subdividedVertexLinkWalk hstr v m.1 j.1 m.isLt (by omega),
        SubdividedPlanarDecomposition.armDart_def]
      rfl
    · rw [hc.dartAt_snd, SubdividedPlanarDecomposition.armDart_def]
      by_cases hlast : j.1 + 1 < 2 * k + 3
      · have hlt_len : m.1 * (2 * k + 3) + j.1 + 1 < p.length := by
          rw [hlen]; nlinarith [m.isLt, hlast]
        have hrot : (finRotate p.length
            ⟨m.1 * (2 * k + 3) + j.1, by rw [hlen]; nlinarith [m.isLt, j.isLt]⟩).1 =
            m.1 * (2 * k + 3) + (j.1 + 1) := by
          rw [hfin_rot_val, Nat.mod_eq_of_lt hlt_len]
          omega
        rw [hrot, getVert_subdividedVertexLinkWalk hstr v m.1 (j.1 + 1) m.isLt (by omega)]
        rfl
      · obtain hj_eq : j.1 = 2 * k + 2 := by omega
        have hrot_mod : (finRotate p.length
            ⟨m.1 * (2 * k + 3) + j.1, by rw [hlen]; nlinarith [m.isLt, j.isLt]⟩).1 =
            ((m.1 + 1) % Φ.linkLen v) * (2 * k + 3) + 0 := by
          rw [hfin_rot_val]
          dsimp only
          by_cases hm_last : m.1 + 1 < Φ.linkLen v
          · have hlt_len : m.1 * (2 * k + 3) + j.1 + 1 < p.length := by
              rw [hlen]; nlinarith [hm_last]
            rw [Nat.mod_eq_of_lt hm_last, Nat.mod_eq_of_lt hlt_len]
            nlinarith [hj_eq]
          · have hm_eq : m.1 + 1 = Φ.linkLen v := by omega
            have htot : m.1 * (2 * k + 3) + j.1 + 1 = p.length := by
              rw [hlen]; nlinarith [hm_eq, hj_eq]
            rw [hm_eq, Nat.mod_self, zero_mul, add_zero, htot, Nat.mod_self]
        rw [hrot_mod, getVert_subdividedVertexLinkWalk hstr v ((m.1 + 1) % Φ.linkLen v) 0
          (Nat.mod_lt _ (Φ.linkLen_pos v)) (by omega), armVertex_eq_inl_fst _ rfl]
        have hrot_m : (⟨(m.1 + 1) % Φ.linkLen v, Nat.mod_lt _ (Φ.linkLen_pos v)⟩ :
            Fin (Φ.linkLen v)) = finRotate (Φ.linkLen v) m := by
          ext; simp [finRotate_apply, Fin.val_add]
        rw [hrot_m, revLinkDualDart_fst_finRotate hstr v m]
        exact (armVertex_eq_inl_snd (k := k) (q m) (r := j.succ) (by simp [hj_eq])).symm
  have heq_sum :
      (∑ i : Fin p.length, SimpleGraph.turningAngle decomp.vertexPos
        (hc.dartAt i) (hc.dartAt (finRotate p.length i))) =
      ∑ m : Fin (Φ.linkLen v),
        (decomp.alphaAngle (q m) - EuclideanGeometry.fanAngle (vertexFan Φ ho x v) m) := by
    let eIdx : Fin (Φ.linkLen v) × Fin (2 * k + 3) ≃ Fin p.length :=
      (finProdFinEquiv).trans (finCongr hlen.symm)
    rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    have hinner :
        (∑ j : Fin (2 * k + 2), SimpleGraph.turningAngle decomp.vertexPos
          (hc.dartAt (eIdx (m, j.castSucc)))
          (hc.dartAt (finRotate p.length (eIdx (m, j.castSucc))))) =
        decomp.alphaAngle (q m) := by
      rw [SubdividedPlanarDecomposition.alphaAngle_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he1 : eIdx (m, j.castSucc) =
          ⟨m.1 * (2 * k + 3) + j.1, by rw [hlen]; nlinarith [m.isLt, j.isLt]⟩ := by
        ext; simp [eIdx, finProdFinEquiv]; ring
      have hlt_len : m.1 * (2 * k + 3) + j.1 + 1 < p.length := by
        rw [hlen]; nlinarith [m.isLt, j.isLt]
      have he2 : finRotate p.length (eIdx (m, j.castSucc)) =
          ⟨m.1 * (2 * k + 3) + (j.1 + 1), by rw [hlen]; nlinarith [m.isLt, j.isLt]⟩ := by
        ext
        rw [he1, hfin_rot_val]
        dsimp only
        rw [Nat.mod_eq_of_lt hlt_len]
        omega
      have hd1 := hdart m j.castSucc
      have hd2 := hdart m j.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at hd1 hd2
      rw [he2, he1, hd1, hd2]
    have hlast :
        SimpleGraph.turningAngle decomp.vertexPos
          (hc.dartAt (eIdx (m, Fin.last (2 * k + 2))))
          (hc.dartAt (finRotate p.length (eIdx (m, Fin.last (2 * k + 2))))) =
        -EuclideanGeometry.fanAngle (vertexFan Φ ho x v) m := by
      have he1 : eIdx (m, Fin.last (2 * k + 2)) =
          ⟨m.1 * (2 * k + 3) + (2 * k + 2), by rw [hlen]; nlinarith [m.isLt]⟩ := by
        ext; simp [eIdx, finProdFinEquiv]; ring
      have he2 : finRotate p.length (eIdx (m, Fin.last (2 * k + 2))) =
          ⟨(finRotate (Φ.linkLen v) m).1 * (2 * k + 3) + 0,
            by rw [hlen]; nlinarith [(finRotate (Φ.linkLen v) m).isLt]⟩ := by
        ext
        rw [he1, hfin_rot_val]
        simp only [finRotate_apply, Fin.val_add]
        have hLgt1 : 1 < Φ.linkLen v := by have := Φ.three_le_linkLen hstr ho hsd v; omega
        have h1val : (1 : Fin (Φ.linkLen v)).1 = 1 := by
          have : NeZero (Φ.linkLen v) := ⟨by omega⟩
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt hLgt1
        rw [h1val]
        by_cases hm : m.1 + 1 < Φ.linkLen v
        · have hlt_len : m.1 * (2 * k + 3) + (2 * k + 2) + 1 < p.length := by
            rw [hlen]; nlinarith [hm]
          rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hlt_len]; ring
        · have hm_eq : m.1 + 1 = Φ.linkLen v := by omega
          have htot : m.1 * (2 * k + 3) + (2 * k + 2) + 1 = p.length := by rw [hlen]; nlinarith
          rw [hm_eq, Nat.mod_self, zero_mul, add_zero, htot, Nat.mod_self]
      have hd1 := hdart m (Fin.last (2 * k + 2))
      have hd2 := hdart (finRotate (Φ.linkLen v) m) 0
      simp only [Fin.val_last, Fin.val_zero] at hd1 hd2
      rw [he2, he1, hd1, hd2]
      exact face_turn_turningAngle decomp hori v m
    rw [hinner, hlast, sub_eq_add_neg]
  rw [← heq_sum]
  exact hsum

end VertexLinkCycle

/-! ### Section 3: Exact Vertex-Link Holonomy, Flatness, and Kernel Dimension -/

section FlatnessAndMain

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

private theorem foldl_conj_shift {H : Type*} [Group H] {L : ℕ} [NeZero L]
    (g a b : Fin L → H) :
    ((List.finRange L).foldl (fun acc m ↦ acc * (g m * a m * b m)) 1) * g 0 =
      g 0 * ((List.finRange L).foldl
        (fun acc m ↦ acc * (a m * (b m * g (finRotate L m)))) 1) := by
  have hL : 0 < L := NeZero.pos L
  have hstep : ∀ (t : ℕ) (ht : t ≤ L),
      (((List.finRange L).take t).foldl (fun acc m ↦ acc * (g m * a m * b m)) 1) *
          g ⟨t % L, Nat.mod_lt _ hL⟩ =
        g 0 * (((List.finRange L).take t).foldl
          (fun acc m ↦ acc * (a m * (b m * g (finRotate L m)))) 1) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hlt : t < L := by omega
      have htake : (List.finRange L).take (t + 1) =
          (List.finRange L).take t ++ [⟨t, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hlt])]
        simp
      have hmod : t % L = t := Nat.mod_eq_of_lt hlt
      have hrot : finRotate L ⟨t, hlt⟩ = ⟨(t + 1) % L, Nat.mod_lt _ hL⟩ := by
        ext; simp [finRotate_apply, Fin.val_add]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ← hrot]
      have hprev := ih (by omega)
      simp only [hmod] at hprev
      calc _ = ((((List.finRange L).take t).foldl (fun acc m ↦ acc * (g m * a m * b m)) 1) *
              g ⟨t, hlt⟩) * (a ⟨t, hlt⟩ * (b ⟨t, hlt⟩ * g (finRotate L ⟨t, hlt⟩))) := by
            group
        _ = (g 0 * (((List.finRange L).take t).foldl
              (fun acc m ↦ acc * (a m * (b m * g (finRotate L m)))) 1)) *
              (a ⟨t, hlt⟩ * (b ⟨t, hlt⟩ * g (finRotate L ⟨t, hlt⟩))) := by
            rw [hprev]
        _ = _ := by group
  have hfinal := hstep L le_rfl
  rw [List.take_of_length_le (by simp)] at hfinal
  simpa [Nat.mod_self] using hfinal

private theorem foldl_mul_central {H : Type*} [Group H] {α : Type*}
    (s z : α → H) (hz : ∀ a x, z a * x = x * z a) (l : List α) :
    l.foldl (fun acc a ↦ acc * (s a * z a)) 1 =
      (l.map z).prod * l.foldl (fun acc a ↦ acc * s a) 1 := by
  have hgen : ∀ (init : H),
      l.foldl (fun acc a ↦ acc * (s a * z a)) init =
        (l.map z).prod * l.foldl (fun acc a ↦ acc * s a) init := by
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      rw [List.foldl_cons, List.foldl_cons, List.map_cons, List.prod_cons, ih]
      have hpull : ∀ (m : List α) (x y : H),
          m.foldl (fun acc b ↦ acc * s b) (x * y) =
            x * m.foldl (fun acc b ↦ acc * s b) y := by
        intro m
        induction m with
        | nil => intro x y; rfl
        | cons b bs ihb => intro x y; rw [List.foldl_cons, List.foldl_cons, mul_assoc, ihb]
      rw [← mul_assoc init (s a) (z a), ← hz a (init * s a), hpull tl (z a) (init * s a)]
      have hcomm : (tl.map z).prod * z a = z a * (tl.map z).prod := by
        exact (hz a (tl.map z).prod).symm
      rw [← mul_assoc, hcomm, mul_assoc]
  exact hgen 1

private theorem walkHolonomy_vertexLinkDualWalk_eq_foldl
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (v : V) :
    SimpleGraph.walkHolonomy (upsilonEdge decomp)
        (Φ.vertexLinkDualWalk (Φ.isTriangulation_iff.mp htri).1 ho hsd v) =
      (List.finRange (Φ.linkLen v)).foldl
        (fun acc m ↦ acc * upsilonEdge decomp
          (revLinkDualDart Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd v m)) 1 := by
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  set p := Φ.vertexLinkDualWalk hstr ho hsd v
  set L := Φ.linkLen v
  have hL3 : 3 ≤ L := Φ.three_le_linkLen hstr ho hsd v
  have hrev_hol : SimpleGraph.walkHolonomy (upsilonEdge decomp) p =
      SimpleGraph.walkHolonomy (upsilonEdge decomp) p.reverse := by
    rw [SimpleGraph.walkHolonomy_reverse (isGraphConnection_upsilonEdge decomp hori)]
    exact (su2_central_self_inv_of_one_or_neg_one
      (walkHolonomy_closed_eq_one_or_neg_one decomp hori p)).2.symm
  change SimpleGraph.walkHolonomy (upsilonEdge decomp) p = _
  rw [hrev_hol, SimpleGraph.walkHolonomy_eq_prod_map_darts]
  have hdarts : p.reverse.darts =
      List.ofFn (fun m : Fin L ↦ revLinkDualDart Φ hstr ho hsd v (finRotate L m)) := by
    rw [Walk.darts_reverse, Φ.darts_vertexLinkDualWalk hstr ho hsd v]
    refine List.ext_getElem (by simp [L]) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
    simp only [revLinkDualDart, vertexLinkRevDart_def]
    refine congrArg (fun m ↦ ((Φ.dualDartEquiv hstr ho hsd).symm (Φ.vertexLinkDart ho v m)).symm) ?_
    ext
    have hi_lt : i < L := by simpa using hi2
    have : NeZero L := ⟨by omega⟩
    have h1val : (1 : Fin L).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    simp only [Fin.val_neg', finRotate_apply, Fin.val_add, h1val, List.length_map,
      List.length_ofFn]
    by_cases hlast : i + 1 < L
    · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega : L - (i + 1) < L)]
      omega
    · have hi_eq : i + 1 = L := by omega
      rw [hi_eq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      omega
  rw [hdarts, List.map_ofFn]
  set f : Fin L → TauCeti.SU2 := fun m ↦ upsilonEdge decomp (revLinkDualDart Φ hstr ho hsd v m)
  have hfold_eq : (List.finRange L).foldl (fun acc m ↦ acc * f m) 1 = (List.ofFn f).prod := by
    rw [List.prod_eq_foldl, List.ofFn_eq_map, List.foldl_map]
  rw [hfold_eq]
  have hshift : (List.ofFn (f ∘ finRotate L)).prod =
      (f 0)⁻¹ * (List.ofFn f).prod * f 0 := by
    have h1 : List.ofFn f =
        f 0 :: List.ofFn (fun j : Fin (L - 1) ↦ f ⟨j.1 + 1, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      cases i with
      | zero => simp
      | succ i => simp
    have h2 : List.ofFn (f ∘ finRotate L) =
        List.ofFn (fun j : Fin (L - 1) ↦ f ⟨j.1 + 1, by omega⟩) ++ [f 0] := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_append, List.length_ofFn]
      split_ifs with hi
      · congr 1; ext
        simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt (by omega : i + 1 < L)]
      · have hi_eq : i = L - 1 := by simp at hi1; omega
        simp only [hi_eq, Nat.sub_self, List.getElem_singleton]
        congr 1; ext
        simp [finRotate_apply, Fin.val_add, show L - 1 + 1 = L by omega]
    rw [h1, h2, List.prod_cons, List.prod_append, List.prod_singleton]
    group
  change (List.ofFn (f ∘ finRotate L)).prod = (List.ofFn f).prod
  have hcent : ∀ g : TauCeti.SU2, (List.ofFn (f ∘ finRotate L)).prod * g =
      g * (List.ofFn (f ∘ finRotate L)).prod := by
    have heq' : (List.ofFn (f ∘ finRotate L)).prod =
        SimpleGraph.walkHolonomy (upsilonEdge decomp) p.reverse := by
      rw [SimpleGraph.walkHolonomy_eq_prod_map_darts, hdarts, List.map_ofFn]
      rfl
    rw [heq', ← hrev_hol]
    exact (su2_central_self_inv_of_one_or_neg_one
      (walkHolonomy_closed_eq_one_or_neg_one decomp hori p)).1
  have hprod_eq : (List.ofFn f).prod = (f 0) * (List.ofFn (f ∘ finRotate L)).prod * (f 0)⁻¹ := by
    rw [hshift]; group
  rw [hprod_eq, ← hcent (f 0), mul_assoc, mul_inv_cancel, mul_one]

/-- **Exact Vertex-Link Spinor Holonomy (`3d.tex` §2.5)**: For any subdivided planar decomposition
of an oriented immersion, the `SU(2)` holonomy around the dual cycle of primal vertex `v` equals
`(-1) * fanHolonomy (vertexFan Φ ho x v)`. -/
theorem walkHolonomy_vertexLinkDualWalk_eq
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (v : V) :
    SimpleGraph.walkHolonomy (upsilonEdge decomp)
        (Φ.vertexLinkDualWalk (Φ.isTriangulation_iff.mp htri).1 ho hsd v) =
      TauCeti.SU2.torusHom (-1) *
        EuclideanGeometry.fanHolonomy (vertexFan Φ ho x v) := by
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  set L := Φ.linkLen v
  set q := revLinkDualDart Φ hstr ho hsd v
  set r := vertexFan Φ ho x v
  set iso := decomp.toFaceIsometry
  rw [walkHolonomy_vertexLinkDualWalk_eq_foldl decomp hori v]
  set g : Fin L → TauCeti.SU2 := fun m ↦
    EuclideanGeometry.upsilonZ (iso.betaAngle hsd (q m) - π / 2)
  set a : Fin L → TauCeti.SU2 := fun m ↦
    EuclideanGeometry.upsilonX (EuclideanGeometry.fanDihedral r m)
  set b : Fin L → TauCeti.SU2 := fun m ↦
    EuclideanGeometry.upsilonZ (π / 2 - decomp.alphaAngle (q m) - iso.betaAngle hsd (q m))
  have hstep_eq : ∀ m : Fin L, upsilonEdge decomp (q m) = g m * a m * b m := fun m ↦ by
    rw [upsilonEdge_def, dihedralAngle_revLinkDualDart hori v m]
  change (List.finRange L).foldl (fun acc m ↦ acc * upsilonEdge decomp (q m)) 1 = _
  simp_rw [hstep_eq]
  set P := (List.finRange L).foldl (fun acc m ↦ acc * (g m * a m * b m)) 1
  have hP_cent : P * g 0 = g 0 * P := by
    have hP_eq : P = SimpleGraph.walkHolonomy (upsilonEdge decomp)
        (Φ.vertexLinkDualWalk hstr ho hsd v) := by
      rw [walkHolonomy_vertexLinkDualWalk_eq_foldl decomp hori v]
      change P = (List.finRange L).foldl (fun acc m ↦ acc * upsilonEdge decomp (q m)) 1
      simp_rw [hstep_eq]
      rfl
    rw [hP_eq]
    exact (su2_central_self_inv_of_one_or_neg_one
      (walkHolonomy_closed_eq_one_or_neg_one decomp hori _)).1 (g 0)
  have hshift := foldl_conj_shift g a b
  rw [hP_cent] at hshift
  have hP_val : P = (List.finRange L).foldl
      (fun acc m ↦ acc * (a m * (b m * g (finRotate L m)))) 1 :=
    mul_left_cancel hshift
  rw [hP_val]
  set γ : Fin L → ℝ := fun m ↦
    iso.betaAngle hsd (q (finRotate L m)) - iso.betaAngle hsd (q m) - decomp.alphaAngle (q m)
  have hbg : ∀ m : Fin L, b m * g (finRotate L m) = EuclideanGeometry.upsilonZ (γ m) := fun m ↦ by
    dsimp only [b, g, γ]
    rw [← EuclideanGeometry.upsilonZ_add]
    congr 1; ring
  have hk_exists : ∀ m : Fin L, ∃ z : ℤ,
      γ m = -EuclideanGeometry.fanAngle r m + 2 * π * (z : ℝ) := by
    intro m
    have hturn := face_turn_turningAngle decomp hori v m
    have hexp_turn : Complex.exp (Complex.I * ((γ m : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-EuclideanGeometry.fanAngle r m : ℝ) : ℂ)) := by
      have hsub := decomp.exp_I_mul_betaAngle_sub_symm hori (q m)
      have hface_exp : -Complex.exp (Complex.I * ((iso.betaAngle hsd (q (finRotate L m)) -
          iso.betaAngle hsd (q m).symm : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-EuclideanGeometry.fanAngle r m : ℝ) : ℂ)) := by
        have harg : SimpleGraph.turningAngle decomp.vertexPos
            (SubdividedPlanarDecomposition.armDart (k := k) (q m) (Fin.last (2 * k + 2)))
            (SubdividedPlanarDecomposition.armDart (k := k) (q (finRotate L m)) 0) =
            -EuclideanGeometry.fanAngle r m := hturn
        rw [← harg, SimpleGraph.turningAngle_def]
        set d_in := SubdividedPlanarDecomposition.armDart (k := k) (q m) (Fin.last (2 * k + 2))
        set d_out := SubdividedPlanarDecomposition.armDart (k := k) (q (finRotate L m)) 0
        have hu_fst : (q (finRotate L m)).fst = (q m).snd :=
          revLinkDualDart_fst_finRotate hstr v m
        obtain ⟨_, _, h1, hh1_pos, hvec1, _⟩ :=
          iso.zPort_mem_openSegment_and_spoke hori hsd (q m).symm
        change iso.zPort hsd (q m).symm - iso.zFace (q m).snd = _ at hvec1
        obtain ⟨_, _, h2, hh2_pos, hvec2, _⟩ :=
          iso.zPort_mem_openSegment_and_spoke hori hsd (q (finRotate L m))
        rw [hu_fst] at hvec2
        have hvec_in : decomp.vertexPos d_in.snd - decomp.vertexPos d_in.fst =
            -(iso.zPort hsd (q m).symm - iso.zFace (q m).snd) := by
          simp only [d_in, SubdividedPlanarDecomposition.armDart_last, decomp.vertexPos_inl,
            decomp.vertexPos_inr, decomp.zBridge_zero]
          ring
        have hvec_out : decomp.vertexPos d_out.snd - decomp.vertexPos d_out.fst =
            iso.zPort hsd (q (finRotate L m)) - iso.zFace (q m).snd := by
          simp only [d_out, SubdividedPlanarDecomposition.armDart_zero, decomp.vertexPos_inl,
            decomp.vertexPos_inr, decomp.zBridge_zero, hu_fst]
          rfl
        have hrat : (decomp.vertexPos d_out.snd - decomp.vertexPos d_out.fst) /
            (decomp.vertexPos d_in.snd - decomp.vertexPos d_in.fst) =
            ((h2 / h1 : ℝ) : ℂ) *
              (-Complex.exp (Complex.I * ((iso.betaAngle hsd (q (finRotate L m)) -
                iso.betaAngle hsd (q m).symm : ℝ) : ℂ))) := by
          rw [hvec_in, hvec_out, hvec1, hvec2, Complex.ofReal_div]
          have hh1_ne : (h1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh1_pos.ne'
          have hexp_ne : Complex.exp (Complex.I * (iso.betaAngle hsd (q m).symm : ℂ)) ≠ 0 :=
            Complex.exp_ne_zero _
          field_simp [hh1_ne, hexp_ne, Complex.I_ne_zero]
          rw [show Complex.I * ((iso.betaAngle hsd (q (finRotate L m)) -
              iso.betaAngle hsd (q m).symm : ℝ) : ℂ) =
            Complex.I * (iso.betaAngle hsd (q (finRotate L m)) : ℂ) -
              Complex.I * (iso.betaAngle hsd (q m).symm : ℂ) by push_cast; ring,
            Complex.exp_sub]
          field_simp [hexp_ne]
        rw [hrat, Complex.arg_real_mul _ (div_pos hh2_pos hh1_pos)]
        set z := -Complex.exp (Complex.I * ((iso.betaAngle hsd (q (finRotate L m)) -
          iso.betaAngle hsd (q m).symm : ℝ) : ℂ))
        have hznorm : ‖z‖ = 1 := by
          dsimp only [z]
          rw [norm_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        have hmul_arg := Complex.norm_mul_exp_arg_mul_I z
        rw [hznorm, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at hmul_arg
        exact hmul_arg.symm
      rw [← hface_exp]
      have hprod : Complex.exp (Complex.I * ((iso.betaAngle hsd (q (finRotate L m)) -
          iso.betaAngle hsd (q m).symm : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((iso.betaAngle hsd (q (finRotate L m)) -
            iso.betaAngle hsd (q m) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((iso.betaAngle hsd (q m) -
            iso.betaAngle hsd (q m).symm : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hprod, hsub, mul_neg, neg_neg, ← Complex.exp_add]
      congr 1; dsimp only [γ]; push_cast; ring
    have hdiff := Complex.exp_eq_exp_iff_exists_int.mp hexp_turn
    obtain ⟨z, hz⟩ := hdiff
    refine ⟨z, ?_⟩
    have hre : (γ m : ℂ) = (-EuclideanGeometry.fanAngle r m : ℂ) + 2 * (π : ℂ) * (z : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      push_cast at hz ⊢
      linear_combination hz
    exact Complex.ofReal_injective (by push_cast; exact hre)
  choose kz hkz using hk_exists
  have hfactor : ∀ m : Fin L,
      a m * (b m * g (finRotate L m)) =
        EuclideanGeometry.fanStep r m * (TauCeti.SU2.torusHom (-1)) ^ (kz m) := fun m ↦ by
    rw [hbg m, hkz m, EuclideanGeometry.upsilonZ_add, upsilonZ_two_pi_int, ← mul_assoc,
      EuclideanGeometry.fanStep_def]
  simp_rw [hfactor]
  have hcent_z : ∀ (m : Fin L) (h : TauCeti.SU2),
      (TauCeti.SU2.torusHom (-1)) ^ (kz m) * h =
        h * (TauCeti.SU2.torusHom (-1)) ^ (kz m) := by
    intro m h
    rcases Int.even_or_odd (kz m) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : (TauCeti.SU2.torusHom (-1)) ^ (kz m) = 1 := by
        rw [ht, ← two_mul, _root_.zpow_mul, zpow_two, torusHom_neg_one_mul_self, _root_.one_zpow]
      rw [h1, one_mul, mul_one]
    · have h1 : (TauCeti.SU2.torusHom (-1)) ^ (kz m) = TauCeti.SU2.torusHom (-1) := by
        rw [ht, _root_.zpow_add, _root_.zpow_mul, zpow_two, torusHom_neg_one_mul_self,
          _root_.one_zpow, one_mul, zpow_one]
      rw [h1]; exact torusHom_neg_one_central h
  rw [foldl_mul_central (EuclideanGeometry.fanStep r)
    (fun m ↦ (TauCeti.SU2.torusHom (-1)) ^ (kz m)) hcent_z (List.finRange L),
    ← EuclideanGeometry.fanHolonomy_def]
  congr 1
  have hprod_z : ((List.finRange L).map (fun m ↦ (TauCeti.SU2.torusHom (-1)) ^ (kz m))).prod =
      (TauCeti.SU2.torusHom (-1)) ^ (∑ m : Fin L, kz m) := by
    have hgen : ∀ (l : List (Fin L)),
        (l.map (fun m ↦ (TauCeti.SU2.torusHom (-1)) ^ (kz m))).prod =
          (TauCeti.SU2.torusHom (-1)) ^ (l.map kz).sum := by
      intro l
      induction l with
      | nil => simp
      | cons m tl ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih, _root_.zpow_add]
    have hfinRange_sum : ∀ (n : ℕ) (f : Fin n → ℤ),
        ((List.finRange n).map f).sum = ∑ m : Fin n, f m := by
      intro n
      induction n with
      | zero => intro f; simp
      | succ n ih =>
        intro f
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
          Fin.sum_univ_succ, ih (f ∘ Fin.succ)]
        rfl
    rw [hgen, hfinRange_sum L kz]
  rw [hprod_z]
  have hsum_kz : (∑ m : Fin L, kz m) = 1 ∨ (∑ m : Fin L, kz m) = -1 := by
    have hsum_real : 2 * π * ((∑ m : Fin L, kz m : ℤ) : ℝ) =
        -(∑ m : Fin L, (decomp.alphaAngle (q m) - EuclideanGeometry.fanAngle r m)) := by
      have htel : ∑ m : Fin L, (iso.betaAngle hsd (q (finRotate L m)) -
          iso.betaAngle hsd (q m)) = 0 := by
        rw [Finset.sum_sub_distrib,
          Equiv.sum_comp (finRotate L) (fun m ↦ iso.betaAngle hsd (q m)), sub_self]
      have hadd : ∑ m : Fin L, (γ m + EuclideanGeometry.fanAngle r m) =
          ∑ m : Fin L, (2 * π * (kz m : ℝ)) :=
        Finset.sum_congr rfl fun m _ ↦ by linarith [hkz m]
      rw [← Finset.mul_sum, ← Int.cast_sum] at hadd
      rw [← hadd]
      have hrew : ∑ m : Fin L, (γ m + EuclideanGeometry.fanAngle r m) =
          (∑ m : Fin L, (iso.betaAngle hsd (q (finRotate L m)) -
            iso.betaAngle hsd (q m))) -
          ∑ m : Fin L, (decomp.alphaAngle (q m) - EuclideanGeometry.fanAngle r m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [γ]; ring
      rw [hrew, htel, zero_sub]
    have hpi_ne : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rcases sum_alpha_sub_fanAngle_eq_pm_two_pi decomp hori v with hpos | hneg
    · right
      rw [hpos] at hsum_real
      have h1 : ((∑ m : Fin L, kz m : ℤ) : ℝ) = -1 := by
        apply mul_left_cancel₀ hpi_ne; linarith
      exact Int.cast_injective (α := ℝ) (by rw [Int.cast_neg, Int.cast_one]; exact h1)
    · left
      rw [hneg] at hsum_real
      have h1 : ((∑ m : Fin L, kz m : ℤ) : ℝ) = 1 := by
        apply mul_left_cancel₀ hpi_ne; linarith
      exact Int.cast_injective (α := ℝ) (by rw [Int.cast_one]; exact h1)
  rcases hsum_kz with h1 | hm1
  · rw [h1, zpow_one]
  · rw [hm1, _root_.zpow_neg_one]
    exact (su2_central_self_inv_of_one_or_neg_one (Or.inr rfl)).2

/-- **Flatness of `upsilonEdge` (`3d.tex` §2.5)**: Whenever every vertex fan of an oriented
immersion of a planar triangulation has spherical spinor holonomy `-1`, the `SU(2)` connection
`upsilonEdge decomp` is flat. -/
theorem isFlatConnection_upsilonEdge_of_forall_fanHolonomy_eq_neg_one
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hχ : Φ.eulerChar = 2) (hori : IsOrientedImmersion Φ htri ho x n)
    (hhol : ∀ v : V, EuclideanGeometry.fanHolonomy (vertexFan Φ ho x v) =
      TauCeti.SU2.torusHom (-1)) :
    SimpleGraph.IsFlatConnection Φ.dualGraph (upsilonEdge decomp) := by
  refine Φ.isFlatConnection_of_forall_vertexLink_holonomy_eq_one
    (Φ.isTriangulation_iff.mp htri).1 ho hχ hsd
    (isGraphConnection_upsilonEdge decomp hori) fun v ↦ ?_
  rw [walkHolonomy_vertexLinkDualWalk_eq decomp hori v, hhol v, torusHom_neg_one_mul_self]

/-- **Kernel Dimension 2**: Under the flatness hypothesis, the eigenspace `ker(1 - Λ)` of the
subdivided Kac–Ward matrix has complex dimension `2`. -/
theorem finrank_ker_one_sub_subdividedLambda_eq_two
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hχ : Φ.eulerChar = 2) (hori : IsOrientedImmersion Φ htri ho x n)
    (hhol : ∀ v : V, EuclideanGeometry.fanHolonomy (vertexFan Φ ho x v) =
      TauCeti.SU2.torusHom (-1)) :
    Module.finrank ℂ (LinearMap.ker (1 - subdividedLambda decomp).mulVecLin) = 2 := by
  have hflat := isFlatConnection_upsilonEdge_of_forall_fanHolonomy_eq_neg_one decomp hχ hori hhol
  obtain ⟨u₀⟩ := Φ.dualGraph_connected.nonempty
  rw [(kerOneSubLambdaEquivSpinorOfFlat decomp hori Φ.dualGraph_connected hflat u₀).finrank_eq,
    Module.finrank_fin_fun]

end FlatnessAndMain

end

end Papers.arxiv_2409_19639
