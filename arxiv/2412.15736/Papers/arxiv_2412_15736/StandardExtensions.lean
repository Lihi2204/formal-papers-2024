module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "Distribution-Free
   Normal Modal Logics", arXiv:2412.15736 (v1), https://arxiv.org/abs/2412.15736v1, DOI:
   https://doi.org/10.3390/logics3020003. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15736.RefinedKFrames
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# Frames for the Standard Extensions of `K^→_{□◇}`

Frame correspondence and soundness for the standard modal axioms `(D)`, `(T□)`, `(T◇)`, `(S4□)`,
`(S4◇)`, `(B)`, and `(S5)` in distribution-free modal frames from Section 5 of Chrysafis Hartonas,
*Distribution-Free Normal Modal Logics* (`arXiv:2412.15736v1`).

## Main definitions and results

* `ModalFrame.AxiomFD`, `ModalFrame.IsDFrame`, `ModalFrame.IsKDFrame`, `d_lemma`, `d_prop`,
  `satisfiesD_of_isDFrame`, `soundness_D_modal`: D-frames and soundness for `(D)`.
* `boxOp_le_self_iff_refl_rBoxDoublePrime`, `le_diaOp_self_iff_refl_rDiaDoublePrime`,
  `boxOp_le_boxOp_boxOp_iff_trans_rBoxDoublePrime`,
  `diaOp_diaOp_le_diaOp_iff_trans_rDiaDoublePrime`, `reflexive_transitive_prop`:
  double-dual reflexivity and transitivity correspondence for `(T)` and `(S4)`.
* `reflexive_box`, `transitive_box`, `reflexive_diamond`, `transitive_diamond`,
  `reflexive_rBox_iff_rBoxPrime_le_upv`, `reflexive_rDia_iff_rDiaPrime_inv_le_upv`:
  five-way equivalences for reflexive/transitive frames and Conradie–Palmigiano RS-frame comparison.
* `ModalFrame.AxiomFB`, `ModalFrame.IsBFrame`, `ModalFrame.IsKBFrame`, `b_prop_in_frames`,
  `axiomFB_iff_galoisConnection`, `satisfiesB_of_isBFrame`, `soundness_B_modal`:
  B-frames, residuated box/diamond, and soundness for `(B)`.
* `ModalFrame.AxiomFS5`, `ModalFrame.IsS5Frame`, `ModalFrame.IsKS5Frame`, `five_lemma`,
  `five_prop`, `five_prop_dual`, `satisfiesS5_of_isS5Frame`, `soundness_S5_modal`:
  S5-frames and soundness for `(S5)`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_15736

universe u

/-! ### Section 5.1: D-frames (`D lemma` and `D-prop`) -/

namespace ModalFrame

section DFrames
variable (F : ModalFrame.{u})

/-- Frame axiom `(FD)` for seriality: `∀ x ∈ Z₁, S^{11}_□ x ⊆ R_◇ x`. -/
def AxiomFD : Prop :=
  ∀ x z : F.Z₁, F.S11Box z x → F.RDia z x

theorem axiomFD_def :
    F.AxiomFD = ∀ x z : F.Z₁, F.S11Box z x → F.RDia z x := by
  exact propext Iff.rfl

theorem axiomFD_iff :
    F.AxiomFD ↔ ∀ x z : F.Z₁, F.S11Box z x → F.RDia z x := Iff.rfl

/-- Set-inclusion form of axiom `(FD)`: `∀ x, {z | z S^{11}_□ x} ⊆ {z | z R_◇ x}`. -/
theorem axiomFD_iff_subset :
    F.AxiomFD ↔ ∀ x : F.Z₁, {z : F.Z₁ | F.S11Box z x} ⊆ {z : F.Z₁ | F.RDia z x} := Iff.rfl

/-- A D-frame is a refined frame satisfying axiom `(FD)`. -/
def IsDFrame : Prop := F.IsRefinedFrame ∧ F.AxiomFD
theorem isDFrame_iff : F.IsDFrame ↔ F.IsRefinedFrame ∧ F.AxiomFD := Iff.rfl
/-- Projection to `IsRefinedFrame` from `IsDFrame`. -/
theorem IsDFrame.isRefined {F : ModalFrame.{u}} (hD : F.IsDFrame) : F.IsRefinedFrame := hD.1
/-- Projection to `AxiomFD` from `IsDFrame`. -/
theorem IsDFrame.axiomFD {F : ModalFrame.{u}} (hD : F.IsDFrame) : F.AxiomFD := hD.2

/-- A KD-frame is a K-frame satisfying axiom `(FD)`. -/
def IsKDFrame : Prop := F.IsKFrame ∧ F.AxiomFD
theorem isKDFrame_iff : F.IsKDFrame ↔ F.IsKFrame ∧ F.AxiomFD := Iff.rfl
/-- Projection to `IsKFrame` from `IsKDFrame`. -/
theorem IsKDFrame.isKFrame {F : ModalFrame.{u}} (h : F.IsKDFrame) : F.IsKFrame := h.1
/-- Projection to `IsDFrame` from `IsKDFrame`. -/
theorem IsKDFrame.isDFrame {F : ModalFrame.{u}} (h : F.IsKDFrame) : F.IsDFrame :=
  ⟨h.1.isRefined, h.2⟩

/-- Point-operator form of `(FD)`: `∀ x ∈ Z₁, ◊ x ⪯ ⊟ x`. -/
theorem axiomFD_iff_ptDia_le_ptBox₁ (h : F.IsPreRefinedFrame) (h5 : F.AxiomF5) :
    F.AxiomFD ↔ ∀ x : F.Z₁, F.le₁ (F.ptDia h x) (F.ptBox₁ h5 x) := by
  rw [axiomFD_iff]
  refine ⟨fun hFD x => (F.rDia_iff_le₁_ptDia h _ x).mp (hFD x _ (F.s11Box_ptBox₁_self h5 x)),
    fun hle x z hz => ?_⟩
  rw [F.rDia_iff_le₁_ptDia h]
  exact F.le₁_trans (hle x) ((F.s11Box_iff_le₁_ptBox₁ h5 z x).mp hz)

/-- Relational-point form of `(FD)`: `∀ x ∈ Z₁, (⊟ x) R_◇ x`. -/
theorem axiomFD_iff_rDia_ptBox₁ (h : F.IsPreRefinedFrame) (h5 : F.AxiomF5) :
    F.AxiomFD ↔ ∀ x : F.Z₁, F.RDia (F.ptBox₁ h5 x) x := by
  rw [F.axiomFD_iff_ptDia_le_ptBox₁ h h5]
  exact forall_congr' fun x => (F.rDia_iff_le₁_ptDia h (F.ptBox₁ h5 x) x).symm

/-- Principal-closed powerset inclusion form of `(FD)`: `∀ x, ⊞ (Γ x) ⊆ ◇_◇ (Γ x)`. -/
theorem axiomFD_iff_boxOp_gamma₁_subset_diaImgOp (h : F.IsPreRefinedFrame) (h5 : F.AxiomF5) :
    F.AxiomFD ↔
      ∀ x : F.Z₁, (F.boxOp (F.gamma₁ x)).extent ⊆ F.diaImgOp (F.gamma₁ x).extent := by
  rw [F.axiomFD_iff_subset]
  refine forall_congr' fun x => ?_
  rw [F.boxOp_gamma₁_eq h5 x, F.setOf_s11Box_eq_extent_gamma₁ h5 x,
    F.diaImgOp_gamma₁_eq h x, F.setOf_rDia_eq_extent_gamma₁ h x]

/-- Principal-closed Galois inclusion form of `(FD)`: `∀ x, ⊞ (Γ x) ≤ ⟐ (Γ x)`. -/
theorem axiomFD_iff_boxOp_gamma₁_le_diaOp_gamma₁ (h : F.IsPreRefinedFrame) (h5 : F.AxiomF5) :
    F.AxiomFD ↔ ∀ x : F.Z₁, F.boxOp (F.gamma₁ x) ≤ F.diaOp (F.gamma₁ x) := by
  rw [F.axiomFD_iff_ptDia_le_ptBox₁ h h5]
  refine forall_congr' fun x => ?_
  rw [F.boxOp_gamma₁_eq h5 x, F.diaOp_gamma₁_eq h x, PolarityFrame.gamma₁_le_gamma₁_iff]

end DFrames

end ModalFrame

/-- Lemma `D lemma`: in a refined frame, axiom `(FD)` is equivalent to `∀ x, ◊ x ⪯ ⊟ x`,
to `∀ x, (⊟ x) R_◇ x`, and to `∀ x, ⊞ (Γ x) ⊆ ◇_◇ (Γ x)`. -/
theorem d_lemma {F : ModalFrame.{u}} (hr : F.IsRefinedFrame) :
    List.TFAE [
      F.AxiomFD,
      ∀ x : F.Z₁, F.le₁ (F.ptDia hr.isPreRefined x) (F.ptBox₁ hr.axiomF5 x),
      ∀ x : F.Z₁, F.RDia (F.ptBox₁ hr.axiomF5 x) x,
      ∀ x : F.Z₁, (F.boxOp (F.gamma₁ x)).extent ⊆ F.diaImgOp (F.gamma₁ x).extent
    ] := by
  tfae_have 1 ↔ 2 := F.axiomFD_iff_ptDia_le_ptBox₁ hr.isPreRefined hr.axiomF5
  tfae_have 1 ↔ 3 := F.axiomFD_iff_rDia_ptBox₁ hr.isPreRefined hr.axiomF5
  tfae_have 1 ↔ 4 := F.axiomFD_iff_boxOp_gamma₁_subset_diaImgOp hr.isPreRefined hr.axiomF5
  tfae_finish

/-- Proposition `D-prop`: in any D-frame, `⊞ A ≤ ⟐ A` for every stable set `A`. -/
theorem d_prop {F : ModalFrame.{u}} (hD : F.IsDFrame) (A : StableSet F.toPolarityFrame) :
    F.boxOp A ≤ F.diaOp A := by
  have hr := hD.isRefined
  have h4 := (F.axiomFD_iff_boxOp_gamma₁_le_diaOp_gamma₁ hr.isPreRefined hr.axiomF5).mp hD.axiomFD
  calc
    F.boxOp A = ⨆ x ∈ A.extent, F.boxOp (F.gamma₁ x) := by
      rw [F.axiomF6_iff_boxOp_eq_lowerBox.mp hr.axiomF6 A, F.lowerBox_apply]
      simp only [ModalFrame.lowerBoxGamma_apply]
    _ ≤ ⨆ x ∈ A.extent, F.diaOp (F.gamma₁ x) := iSup₂_mono fun x _ => h4 x
    _ = F.diaOp (⨆ x ∈ A.extent, F.gamma₁ x) := by simp only [F.diaOp_iSup]
    _ = F.diaOp A := by rw [← F.toPolarityFrame.eq_biSup_gamma₁ A]

/-- On any refined frame, axiom `(FD)` holds if and only if `⊞ A ≤ ⟐ A` for all stable sets. -/
theorem axiomFD_iff_boxOp_le_diaOp {F : ModalFrame.{u}} (hr : F.IsRefinedFrame) :
    F.AxiomFD ↔ ∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ F.diaOp A :=
  ⟨fun hFD A => d_prop ⟨hr, hFD⟩ A,
    fun h => (F.axiomFD_iff_boxOp_gamma₁_le_diaOp_gamma₁ hr.isPreRefined hr.axiomF5).mpr
      fun x => h (F.gamma₁ x)⟩

/-- The full complex implicative modal lattice of any D-frame satisfies algebraic axiom `(D)`. -/
theorem satisfiesD_of_isDFrame {F : ModalFrame.{u}} (hD : F.IsDFrame) :
    @SatisfiesD (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice := by
  let _ := F.toImplicativeModalLattice; rw [satisfiesD_iff]; intro A
  rw [← F.boxOp_apply, ← F.diaOp_apply]
  exact d_prop hD A

/-- Every D-frame validates the syntactic `(D)` axiom `□p₀ ⊢ ◇p₀`. -/
theorem valid_axD_of_isDFrame {F : ModalFrame.{u}} (hD : F.IsDFrame) :
    ∀ s ∈ axD, ValidSequentInModalFrame F s.1 s.2 := by
  intro s hs
  rw [validSequentInModalFrame_iff_validSequentInAlg, ← F.toImplicativeModalLattice_toNLE]
  exact (@valid_axD_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice).mpr
    (satisfiesD_of_isDFrame hD) s hs

/-- Soundness of `Λ^→_{□◇} + (D)` in D-frames. -/
theorem soundness_D_modal {F : ModalFrame.{u}} (hD : F.IsDFrame)
    {φ ψ : ModalFormula} (h : Derives modalSimType axD φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (valid_axD_of_isDFrame hD) h

/-- Soundness of `KD^→_{□◇} = Λ^→_{□◇} + (K) + (D)` in KD-frames. -/
theorem soundness_KD_modal {F : ModalFrame.{u}} (hKD : F.IsKDFrame)
    {φ ψ : ModalFormula} (h : Derives modalSimType (axK ∪ axD) φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (fun s hs => by
    rcases hs with hs | hs
    · exact valid_axK_of_isKFrame hKD.isKFrame s hs
    · exact valid_axD_of_isDFrame hKD.isDFrame s hs) h

/-! ### Section 5.2: Axioms `T`, `S4`, and reflexive/transitive frames -/

section ReflexiveTransitive
variable (F : ModalFrame.{u})

/-- On any modal frame, `⊞ A ≤ A` for all stable sets `A` iff `R''_□` is reflexive. -/
theorem boxOp_le_self_iff_refl_rBoxDoublePrime :
    (∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ A) ↔ ∀ x : F.Z₁, F.RBoxDoublePrime x x := by
  constructor
  · intro hT x
    rw [F.RBoxDoublePrime_iff]
    intro v hxv
    have hx : x ∈ (F.boxOp (F.open₁ v)).extent :=
      (F.mem_boxOp_iff (F.open₁ v) x).mpr fun z hxz =>
        (F.mem_open₁_iff v z).mpr ((F.RBoxDoublePrime_iff x z).mp hxz v hxv)
    exact (F.mem_open₁_iff v x).mp (Concept.extent_subset_extent_iff.mpr (hT (F.open₁ v)) hx)
  · intro hrefl A
    rw [← Concept.extent_subset_extent_iff]
    intro x hx
    exact (F.mem_boxOp_iff A x).mp hx x (hrefl x)

/-- On any modal frame, `A ≤ ⟐ A` for all stable sets `A` iff `R''_◇` is reflexive. -/
theorem le_diaOp_self_iff_refl_rDiaDoublePrime :
    (∀ A : StableSet F.toPolarityFrame, A ≤ F.diaOp A) ↔ ∀ y : F.ZDual, F.RDiaDoublePrime y y := by
  constructor
  · intro hT y
    rw [F.RDiaDoublePrime_iff]
    intro z hyz
    have hy : y ∈ (F.diaOp (F.gamma₁ z)).intent :=
      (F.mem_intent_diaOp_iff (F.gamma₁ z) y).mpr fun v hyv =>
        (F.mem_intent_gamma₁_iff z v).mpr ((F.RDiaDoublePrime_iff y v).mp hyv z hyz)
    exact (F.mem_intent_gamma₁_iff z y).mp
      (Concept.intent_subset_intent_iff.mpr (hT (F.gamma₁ z)) hy)
  · intro hrefl A
    rw [← Concept.intent_subset_intent_iff]
    intro y hy
    exact (F.mem_intent_diaOp_iff A y).mp hy y (hrefl y)

/-- On any modal frame, `⊞ A ≤ ⊞ (⊞ A)` for all stable sets `A` iff `R''_□` is transitive. -/
theorem boxOp_le_boxOp_boxOp_iff_trans_rBoxDoublePrime :
    (∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ F.boxOp (F.boxOp A)) ↔
      ∀ x u z : F.Z₁, F.RBoxDoublePrime x u → F.RBoxDoublePrime u z → F.RBoxDoublePrime x z := by
  constructor
  · intro h4 x u z hxu huz
    rw [F.RBoxDoublePrime_iff]
    intro v hxv
    have hx : x ∈ (F.boxOp (F.open₁ v)).extent :=
      (F.mem_boxOp_iff (F.open₁ v) x).mpr fun w hxw =>
        (F.mem_open₁_iff v w).mpr ((F.RBoxDoublePrime_iff x w).mp hxw v hxv)
    have hx2 : x ∈ (F.boxOp (F.boxOp (F.open₁ v))).extent :=
      Concept.extent_subset_extent_iff.mpr (h4 (F.open₁ v)) hx
    have hu : u ∈ (F.boxOp (F.open₁ v)).extent := (F.mem_boxOp_iff _ x).mp hx2 u hxu
    exact (F.mem_open₁_iff v z).mp ((F.mem_boxOp_iff _ u).mp hu z huz)
  · intro htrans A
    rw [← Concept.extent_subset_extent_iff]
    intro x hx
    rw [F.mem_boxOp_iff]
    intro u hxu
    rw [F.mem_boxOp_iff]
    intro z huz
    exact (F.mem_boxOp_iff A x).mp hx z (htrans x u z hxu huz)

/-- On any modal frame, `⟐ (⟐ A) ≤ ⟐ A` for all stable sets `A` iff `R''_◇` is transitive. -/
theorem diaOp_diaOp_le_diaOp_iff_trans_rDiaDoublePrime :
    (∀ A : StableSet F.toPolarityFrame, F.diaOp (F.diaOp A) ≤ F.diaOp A) ↔
      ∀ y v w : F.ZDual,
        F.RDiaDoublePrime y v → F.RDiaDoublePrime v w → F.RDiaDoublePrime y w := by
  constructor
  · intro h4 y v w hyv hvw
    rw [F.RDiaDoublePrime_iff]
    intro z hyz
    have hy : y ∈ (F.diaOp (F.gamma₁ z)).intent :=
      (F.mem_intent_diaOp_iff (F.gamma₁ z) y).mpr fun t hyt =>
        (F.mem_intent_gamma₁_iff z t).mpr ((F.RDiaDoublePrime_iff y t).mp hyt z hyz)
    have hy2 : y ∈ (F.diaOp (F.diaOp (F.gamma₁ z))).intent :=
      Concept.intent_subset_intent_iff.mpr (h4 (F.gamma₁ z)) hy
    have hv : v ∈ (F.diaOp (F.gamma₁ z)).intent := (F.mem_intent_diaOp_iff _ y).mp hy2 v hyv
    exact (F.mem_intent_gamma₁_iff z w).mp ((F.mem_intent_diaOp_iff _ v).mp hv w hvw)
  · intro htrans A
    rw [← Concept.intent_subset_intent_iff]
    intro y hy
    rw [F.mem_intent_diaOp_iff]
    intro v hyv
    rw [F.mem_intent_diaOp_iff]
    intro w hvw
    exact (F.mem_intent_diaOp_iff A y).mp hy w (htrans y v w hyv hvw)

/-- Proposition `reflexive/transitive prop`: in `𝒢(Z₁)`, `⊞, ⟐` satisfy the T-axioms iff
`R''_□, R''_◇` are reflexive, and satisfy the S4-axioms iff `R''_□, R''_◇` are transitive. -/
theorem reflexive_transitive_prop :
    (((∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ A) ∧
      (∀ A : StableSet F.toPolarityFrame, A ≤ F.diaOp A)) ↔
      ((∀ x : F.Z₁, F.RBoxDoublePrime x x) ∧ (∀ y : F.ZDual, F.RDiaDoublePrime y y))) ∧
    (((∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ F.boxOp (F.boxOp A)) ∧
      (∀ A : StableSet F.toPolarityFrame, F.diaOp (F.diaOp A) ≤ F.diaOp A)) ↔
      ((∀ x u z : F.Z₁,
          F.RBoxDoublePrime x u → F.RBoxDoublePrime u z → F.RBoxDoublePrime x z) ∧
       (∀ y v w : F.ZDual,
          F.RDiaDoublePrime y v → F.RDiaDoublePrime v w → F.RDiaDoublePrime y w))) :=
  ⟨and_congr (boxOp_le_self_iff_refl_rBoxDoublePrime F) (le_diaOp_self_iff_refl_rDiaDoublePrime F),
   and_congr (boxOp_le_boxOp_boxOp_iff_trans_rBoxDoublePrime F)
     (diaOp_diaOp_le_diaOp_iff_trans_rDiaDoublePrime F)⟩

/-- Proposition `reflexive box`: in a frame satisfying `(F1)`–`(F4)`, five equivalent
characterizations of the reflexivity axiom `(T□)`. -/
theorem reflexive_box (h : F.IsPreRefinedFrame) :
    List.TFAE [
      ∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ A,
      ∀ y : F.ZDual, F.boxOp (F.open₁ y) ≤ F.open₁ y,
      ∀ y : F.ZDual, F.leDual (F.ptBoxDual h y) y,
      ∀ y : F.ZDual, F.RBox y y,
      ∀ x : F.Z₁, F.RBoxDoublePrime x x
    ] := by
  tfae_have 1 → 2 := fun h1 y => h1 (F.open₁ y)
  tfae_have 2 → 3 := fun h2 y => by
    have hy := h2 y
    rwa [F.boxOp_open₁_eq h, PolarityFrame.open₁_le_open₁_iff] at hy
  tfae_have 3 → 4 := fun h3 y => (F.rBox_iff_leDual_ptBoxDual h y y).mpr (h3 y)
  tfae_have 4 → 5 := fun h4 x => (F.RBoxDoublePrime_iff x x).mpr fun v hxv =>
    (F.RBoxPrime_iff x v).mp hxv v (h4 v)
  tfae_have 5 → 1 := (boxOp_le_self_iff_refl_rBoxDoublePrime F).mpr
  tfae_finish

/-- Proposition `transitive box`: in a frame satisfying `(F1)`–`(F4)`, five equivalent
characterizations of the transitivity axiom `(S4□)`. -/
theorem transitive_box (h : F.IsPreRefinedFrame) :
    List.TFAE [
      ∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ F.boxOp (F.boxOp A),
      ∀ y : F.ZDual, F.boxOp (F.open₁ y) ≤ F.boxOp (F.boxOp (F.open₁ y)),
      ∀ y : F.ZDual, F.leDual (F.ptBoxDual h y) (F.ptBoxDual h (F.ptBoxDual h y)),
      ∀ y v w : F.ZDual, F.RBox y v → F.RBox v w → F.RBox y w,
      ∀ x u z : F.Z₁, F.RBoxDoublePrime x u → F.RBoxDoublePrime u z → F.RBoxDoublePrime x z
    ] := by
  tfae_have 1 → 2 := fun h1 y => h1 (F.open₁ y)
  tfae_have 2 → 3 := fun h2 y => by
    have hy := h2 y
    rwa [F.boxOp_open₁_eq h, F.boxOp_open₁_eq h, PolarityFrame.open₁_le_open₁_iff] at hy
  tfae_have 3 → 4 := fun h3 y v w hyv hvw => by
    rw [F.rBox_iff_leDual_ptBoxDual h] at hyv hvw ⊢
    exact F.leDual_trans (h3 w) (F.leDual_trans (F.ptBoxDual_mono h hvw) hyv)
  tfae_have 4 → 3 := fun h4 y =>
    (F.rBox_iff_leDual_ptBoxDual h _ y).mp <|
      h4 _ _ _ (F.rBox_ptBoxDual_self h (F.ptBoxDual h y)) (F.rBox_ptBoxDual_self h y)
  tfae_have 3 → 5 := fun h3 x u z hxu huz => (F.RBoxDoublePrime_iff x z).mpr fun v hxv => by
    have hxv' : F.upv x (F.ptBoxDual h v) := (F.rBoxPrime_iff_upv_ptBoxDual h x v).mp hxv
    have hx2 : F.RBoxPrime x (F.ptBoxDual h v) :=
      (F.rBoxPrime_iff_upv_ptBoxDual h x _).mpr (F.upv_mono (F.le₁_refl x) (h3 v) hxv')
    have huv : F.RBoxPrime u v :=
      (F.rBoxPrime_iff_upv_ptBoxDual h u v).mpr ((F.RBoxDoublePrime_iff x u).mp hxu _ hx2)
    exact (F.RBoxDoublePrime_iff u z).mp huz v huv
  tfae_have 5 → 1 := (boxOp_le_boxOp_boxOp_iff_trans_rBoxDoublePrime F).mpr
  tfae_finish

/-- Proposition `reflexive diamond`: in a frame satisfying `(F1)`–`(F4)`, five equivalent
characterizations of the reflexivity axiom `(T◇)`. -/
theorem reflexive_diamond (h : F.IsPreRefinedFrame) :
    List.TFAE [
      ∀ A : StableSet F.toPolarityFrame, A ≤ F.diaOp A,
      ∀ x : F.Z₁, F.gamma₁ x ≤ F.diaOp (F.gamma₁ x),
      ∀ x : F.Z₁, F.le₁ (F.ptDia h x) x,
      ∀ x : F.Z₁, F.RDia x x,
      ∀ y : F.ZDual, F.RDiaDoublePrime y y
    ] := by
  tfae_have 1 → 2 := fun h1 x => h1 (F.gamma₁ x)
  tfae_have 2 → 3 := fun h2 x => by
    have hx := h2 x
    rwa [F.diaOp_gamma₁_eq h, PolarityFrame.gamma₁_le_gamma₁_iff] at hx
  tfae_have 3 → 4 := fun h3 x => (F.rDia_iff_le₁_ptDia h x x).mpr (h3 x)
  tfae_have 4 → 5 := fun h4 y => (F.RDiaDoublePrime_iff y y).mpr fun z hyz =>
    (F.RDiaPrime_iff y z).mp hyz z (h4 z)
  tfae_have 5 → 1 := (le_diaOp_self_iff_refl_rDiaDoublePrime F).mpr
  tfae_finish

/-- Proposition `transitive diamond`: in a frame satisfying `(F1)`–`(F4)`, five equivalent
characterizations of the transitivity axiom `(S4◇)`. -/
theorem transitive_diamond (h : F.IsPreRefinedFrame) :
    List.TFAE [
      ∀ A : StableSet F.toPolarityFrame, F.diaOp (F.diaOp A) ≤ F.diaOp A,
      ∀ x : F.Z₁, F.diaOp (F.diaOp (F.gamma₁ x)) ≤ F.diaOp (F.gamma₁ x),
      ∀ x : F.Z₁, F.le₁ (F.ptDia h x) (F.ptDia h (F.ptDia h x)),
      ∀ z w x : F.Z₁, F.RDia z w → F.RDia w x → F.RDia z x,
      ∀ y v w : F.ZDual,
        F.RDiaDoublePrime y v → F.RDiaDoublePrime v w → F.RDiaDoublePrime y w
    ] := by
  tfae_have 1 → 2 := fun h1 x => h1 (F.gamma₁ x)
  tfae_have 2 → 3 := fun h2 x => by
    have hx := h2 x
    rwa [F.diaOp_gamma₁_eq h, F.diaOp_gamma₁_eq h, PolarityFrame.gamma₁_le_gamma₁_iff] at hx
  tfae_have 3 → 4 := fun h3 z w x hzw hwx => by
    rw [F.rDia_iff_le₁_ptDia h] at hzw hwx ⊢
    exact F.le₁_trans (h3 x) (F.le₁_trans (F.ptDia_mono h hwx) hzw)
  tfae_have 4 → 3 := fun h4 x =>
    (F.rDia_iff_le₁_ptDia h _ x).mp <|
      h4 _ _ _ (F.rDia_ptDia_self h (F.ptDia h x)) (F.rDia_ptDia_self h x)
  tfae_have 3 → 5 := fun h3 y v w hyv hvw => (F.RDiaDoublePrime_iff y w).mpr fun z hyz => by
    have hyz' : F.upv (F.ptDia h z) y := (F.rDiaPrime_iff_upv_ptDia h y z).mp hyz
    have hy2 : F.RDiaPrime y (F.ptDia h z) :=
      (F.rDiaPrime_iff_upv_ptDia h y _).mpr (F.upv_mono (h3 z) (F.leDual_refl y) hyz')
    have hvz : F.RDiaPrime v z :=
      (F.rDiaPrime_iff_upv_ptDia h v z).mpr ((F.RDiaDoublePrime_iff y v).mp hyv _ hy2)
    exact (F.RDiaDoublePrime_iff v w).mp hvw z hvz
  tfae_have 5 → 1 := (diaOp_diaOp_le_diaOp_iff_trans_rDiaDoublePrime F).mpr
  tfae_finish

/-- Remark `conradie-palmiziano rem`: in a pre-refined frame, `R_□` is reflexive iff
`R'_□ ⊆ ⊥`. -/
theorem reflexive_rBox_iff_rBoxPrime_le_upv (h : F.IsPreRefinedFrame) :
    (∀ y : F.ZDual, F.RBox y y) ↔ ∀ (x : F.Z₁) (y : F.ZDual), F.RBoxPrime x y → F.upv x y := by
  refine ((reflexive_box F h).out 4 3).trans ?_
  refine ⟨fun hle x y hxy => F.upv_mono (F.le₁_refl x) (hle y)
      ((F.rBoxPrime_iff_upv_ptBoxDual h x y).mp hxy),
    fun hsub y => (F.leDual_iff _ y).mpr fun x hx =>
      hsub x y ((F.rBoxPrime_iff_upv_ptBoxDual h x y).mpr hx)⟩

/-- Remark `conradie-palmiziano rem`: in a pre-refined frame, `R_◇` is reflexive iff
`(R'_◇)⁻¹ ⊆ ⊥`. -/
theorem reflexive_rDia_iff_rDiaPrime_inv_le_upv (h : F.IsPreRefinedFrame) :
    (∀ x : F.Z₁, F.RDia x x) ↔ ∀ (x : F.Z₁) (y : F.ZDual), F.RDiaPrime y x → F.upv x y := by
  refine ((reflexive_diamond F h).out 4 3).trans ?_
  refine ⟨fun hle x y hyx => F.upv_mono (hle x) (F.leDual_refl y)
      ((F.rDiaPrime_iff_upv_ptDia h y x).mp hyx),
    fun hsub x => (F.le₁_iff _ x).mpr fun y hy =>
      hsub x y ((F.rDiaPrime_iff_upv_ptDia h y x).mpr hy)⟩

/-- Pairwise equivalence from `reflexive_box`: reflexivity of `R_□` iff `⊞ A ≤ A`. -/
theorem reflexive_rBox_iff_boxOp_le (h : F.IsPreRefinedFrame) :
    (∀ y : F.ZDual, F.RBox y y) ↔ ∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ A :=
  (reflexive_box F h).out 4 1

/-- Pairwise equivalence from `transitive_box`: transitivity of `R_□` iff `⊞ A ≤ ⊞ (⊞ A)`. -/
theorem transitive_rBox_iff_boxOp_le_boxOp_boxOp (h : F.IsPreRefinedFrame) :
    (∀ y v w : F.ZDual, F.RBox y v → F.RBox v w → F.RBox y w) ↔
      ∀ A : StableSet F.toPolarityFrame, F.boxOp A ≤ F.boxOp (F.boxOp A) :=
  (transitive_box F h).out 4 1

/-- Pairwise equivalence from `reflexive_diamond`: reflexivity of `R_◇` iff `A ≤ ⟐ A`. -/
theorem reflexive_rDia_iff_le_diaOp (h : F.IsPreRefinedFrame) :
    (∀ x : F.Z₁, F.RDia x x) ↔ ∀ A : StableSet F.toPolarityFrame, A ≤ F.diaOp A :=
  (reflexive_diamond F h).out 4 1

/-- Pairwise equivalence from `transitive_diamond`: transitivity of `R_◇` iff `⟐ (⟐ A) ≤ ⟐ A`. -/
theorem transitive_rDia_iff_diaOp_diaOp_le_diaOp (h : F.IsPreRefinedFrame) :
    (∀ z w x : F.Z₁, F.RDia z w → F.RDia w x → F.RDia z x) ↔
      ∀ A : StableSet F.toPolarityFrame, F.diaOp (F.diaOp A) ≤ F.diaOp A :=
  (transitive_diamond F h).out 4 1

end ReflexiveTransitive

namespace ModalFrame

/-- A T-frame is a pre-refined frame whose relations `R_□` and `R_◇` are reflexive. -/
def IsTFrame (F : ModalFrame.{u}) : Prop :=
  F.IsPreRefinedFrame ∧ (∀ y : F.ZDual, F.RBox y y) ∧ (∀ x : F.Z₁, F.RDia x x)
theorem isTFrame_iff (F : ModalFrame.{u}) :
    F.IsTFrame ↔
      F.IsPreRefinedFrame ∧ (∀ y : F.ZDual, F.RBox y y) ∧ (∀ x : F.Z₁, F.RDia x x) := Iff.rfl

/-- An S4-frame is a pre-refined frame whose relations `R_□` and `R_◇` are transitive. -/
def IsS4Frame (F : ModalFrame.{u}) : Prop :=
  F.IsPreRefinedFrame ∧
    (∀ y v w : F.ZDual, F.RBox y v → F.RBox v w → F.RBox y w) ∧
    (∀ z w x : F.Z₁, F.RDia z w → F.RDia w x → F.RDia z x)
theorem isS4Frame_iff (F : ModalFrame.{u}) :
    F.IsS4Frame ↔
      F.IsPreRefinedFrame ∧
        (∀ y v w : F.ZDual, F.RBox y v → F.RBox v w → F.RBox y w) ∧
        (∀ z w x : F.Z₁, F.RDia z w → F.RDia w x → F.RDia z x) := Iff.rfl

/-- A KT-frame is a K-frame whose relations `R_□` and `R_◇` are reflexive. -/
def IsKTFrame (F : ModalFrame.{u}) : Prop :=
  F.IsKFrame ∧ (∀ y : F.ZDual, F.RBox y y) ∧ (∀ x : F.Z₁, F.RDia x x)
theorem isKTFrame_iff (F : ModalFrame.{u}) :
    F.IsKTFrame ↔
      F.IsKFrame ∧ (∀ y : F.ZDual, F.RBox y y) ∧ (∀ x : F.Z₁, F.RDia x x) := Iff.rfl

/-- A KS4-frame is a K-frame whose relations `R_□` and `R_◇` are transitive. -/
def IsKS4Frame (F : ModalFrame.{u}) : Prop :=
  F.IsKFrame ∧
    (∀ y v w : F.ZDual, F.RBox y v → F.RBox v w → F.RBox y w) ∧
    (∀ z w x : F.Z₁, F.RDia z w → F.RDia w x → F.RDia z x)
theorem isKS4Frame_iff (F : ModalFrame.{u}) :
    F.IsKS4Frame ↔
      F.IsKFrame ∧
        (∀ y v w : F.ZDual, F.RBox y v → F.RBox v w → F.RBox y w) ∧
        (∀ z w x : F.Z₁, F.RDia z w → F.RDia w x → F.RDia z x) := Iff.rfl

end ModalFrame

/-- Frame validity of `(T□)` is equivalent to reflexivity of `R''_□`. -/
theorem valid_axTBox_iff_refl_rBoxDoublePrime (F : ModalFrame.{u}) :
    (∀ s ∈ axTBox, ValidSequentInModalFrame F s.1 s.2) ↔ ∀ x : F.Z₁, F.RBoxDoublePrime x x := by
  have hiff := @valid_axTBox_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice
  rw [F.toImplicativeModalLattice_toNLE] at hiff
  simp only [validSequentInModalFrame_iff_validSequentInAlg]
  rw [hiff, satisfiesTBox_iff]
  simpa only [← F.boxOp_apply] using boxOp_le_self_iff_refl_rBoxDoublePrime F

/-- Frame validity of `(T◇)` is equivalent to reflexivity of `R''_◇`. -/
theorem valid_axTDia_iff_refl_rDiaDoublePrime (F : ModalFrame.{u}) :
    (∀ s ∈ axTDia, ValidSequentInModalFrame F s.1 s.2) ↔ ∀ y : F.ZDual, F.RDiaDoublePrime y y := by
  have hiff := @valid_axTDia_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice
  rw [F.toImplicativeModalLattice_toNLE] at hiff
  simp only [validSequentInModalFrame_iff_validSequentInAlg]
  rw [hiff, satisfiesTDia_iff]
  simpa only [← F.diaOp_apply] using le_diaOp_self_iff_refl_rDiaDoublePrime F

/-- Frame validity of `(S4□)` is equivalent to transitivity of `R''_□`. -/
theorem valid_axS4Box_iff_trans_rBoxDoublePrime (F : ModalFrame.{u}) :
    (∀ s ∈ axS4Box, ValidSequentInModalFrame F s.1 s.2) ↔
      ∀ x u z : F.Z₁, F.RBoxDoublePrime x u → F.RBoxDoublePrime u z → F.RBoxDoublePrime x z := by
  have hiff := @valid_axS4Box_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice
  rw [F.toImplicativeModalLattice_toNLE] at hiff
  simp only [validSequentInModalFrame_iff_validSequentInAlg]
  rw [hiff, satisfiesS4Box_iff]
  simpa only [← F.boxOp_apply] using boxOp_le_boxOp_boxOp_iff_trans_rBoxDoublePrime F

/-- Frame validity of `(S4◇)` is equivalent to transitivity of `R''_◇`. -/
theorem valid_axS4Dia_iff_trans_rDiaDoublePrime (F : ModalFrame.{u}) :
    (∀ s ∈ axS4Dia, ValidSequentInModalFrame F s.1 s.2) ↔
      ∀ y v w : F.ZDual,
        F.RDiaDoublePrime y v → F.RDiaDoublePrime v w → F.RDiaDoublePrime y w := by
  have hiff := @valid_axS4Dia_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice
  rw [F.toImplicativeModalLattice_toNLE] at hiff
  simp only [validSequentInModalFrame_iff_validSequentInAlg]
  rw [hiff, satisfiesS4Dia_iff]
  simpa only [← F.diaOp_apply] using diaOp_diaOp_le_diaOp_iff_trans_rDiaDoublePrime F

/-- Soundness of `Λ^→_{□◇} + (T□) + (T◇)` in T-frames. -/
theorem soundness_T_modal {F : ModalFrame.{u}} (hT : F.IsTFrame)
    {φ ψ : ModalFormula} (h : Derives modalSimType (axTBox ∪ axTDia) φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (fun s hs => by
    rcases hs with hs | hs
    · exact (valid_axTBox_iff_refl_rBoxDoublePrime F).mpr
        (((reflexive_box F hT.1).out 4 5).mp hT.2.1) s hs
    · exact (valid_axTDia_iff_refl_rDiaDoublePrime F).mpr
        (((reflexive_diamond F hT.1).out 4 5).mp hT.2.2) s hs) h

/-- Soundness of `Λ^→_{□◇} + (S4□) + (S4◇)` in S4-frames. -/
theorem soundness_S4_modal {F : ModalFrame.{u}} (h4 : F.IsS4Frame)
    {φ ψ : ModalFormula} (h : Derives modalSimType (axS4Box ∪ axS4Dia) φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (fun s hs => by
    rcases hs with hs | hs
    · exact (valid_axS4Box_iff_trans_rBoxDoublePrime F).mpr
        (((transitive_box F h4.1).out 4 5).mp h4.2.1) s hs
    · exact (valid_axS4Dia_iff_trans_rDiaDoublePrime F).mpr
        (((transitive_diamond F h4.1).out 4 5).mp h4.2.2) s hs) h

/-! ### Section 5.3: Axiom `B` and residuated box/diamond -/

namespace ModalFrame

section BFrames
variable (F : ModalFrame.{u})

/-- Frame axiom `(FB)` for symmetry/residuation: `R'_◇ = (R'_□)⁻¹`. -/
def AxiomFB : Prop :=
  ∀ (x : F.Z₁) (y : F.ZDual), F.RBoxPrime x y ↔ F.RDiaPrime y x

theorem axiomFB_def :
    F.AxiomFB = ∀ (x : F.Z₁) (y : F.ZDual), F.RBoxPrime x y ↔ F.RDiaPrime y x := by
  exact propext Iff.rfl

theorem axiomFB_iff :
    F.AxiomFB ↔ ∀ (x : F.Z₁) (y : F.ZDual), F.RBoxPrime x y ↔ F.RDiaPrime y x := Iff.rfl

/-- Point-operator form of `(FB)`: `∀ x ∈ Z₁, ∀ y ∈ Z∂, x ⊥ ⊟ y ↔ ◊ x ⊥ y`. -/
theorem axiomFB_iff_upv_ptBoxDual_iff_ptDia (h : F.IsPreRefinedFrame) :
    F.AxiomFB ↔ ∀ (x : F.Z₁) (y : F.ZDual), F.upv x (F.ptBoxDual h y) ↔ F.upv (F.ptDia h x) y := by
  simp only [axiomFB_iff, F.rBoxPrime_iff_upv_ptBoxDual h, F.rDiaPrime_iff_upv_ptDia h]

/-- Intermediate-structure form of `(FB)`:
`∀ x ∈ Z₁, ∀ y ∈ Z∂, Γ x ≤ {⊟ y}' ↔ Γ (◊ x) ≤ {y}'`. -/
theorem axiomFB_iff_intermediate (h : F.IsPreRefinedFrame) :
    F.AxiomFB ↔
      ∀ (x : F.Z₁) (y : F.ZDual),
        F.gamma₁ x ≤ F.open₁ (F.ptBoxDual h y) ↔ F.gamma₁ (F.ptDia h x) ≤ F.open₁ y := by
  rw [F.axiomFB_iff_upv_ptBoxDual_iff_ptDia h]
  simp only [PolarityFrame.gamma₁_le_open₁_iff]

/-- A B-frame is a pre-refined frame satisfying axiom `(FB)`. -/
def IsBFrame : Prop := F.IsPreRefinedFrame ∧ F.AxiomFB
theorem isBFrame_iff : F.IsBFrame ↔ F.IsPreRefinedFrame ∧ F.AxiomFB := Iff.rfl
/-- Projection to `IsPreRefinedFrame` from `IsBFrame`. -/
theorem IsBFrame.isPreRefined {F : ModalFrame.{u}} (hB : F.IsBFrame) : F.IsPreRefinedFrame := hB.1
/-- Projection to `AxiomFB` from `IsBFrame`. -/
theorem IsBFrame.axiomFB {F : ModalFrame.{u}} (hB : F.IsBFrame) : F.AxiomFB := hB.2

/-- A KB-frame is a K-frame satisfying axiom `(FB)`. -/
def IsKBFrame : Prop := F.IsKFrame ∧ F.AxiomFB
theorem isKBFrame_iff : F.IsKBFrame ↔ F.IsKFrame ∧ F.AxiomFB := Iff.rfl
/-- Projection to `IsKFrame` from `IsKBFrame`. -/
theorem IsKBFrame.isKFrame {F : ModalFrame.{u}} (h : F.IsKBFrame) : F.IsKFrame := h.1
/-- Projection to `IsBFrame` from `IsKBFrame`. -/
theorem IsKBFrame.isBFrame {F : ModalFrame.{u}} (h : F.IsKBFrame) : F.IsBFrame :=
  ⟨h.1.isRefined.isPreRefined, h.2⟩

end BFrames

end ModalFrame

/-- Proposition `B prop in frames`: in a frame satisfying `(F1)`–`(F4)` and `(FB)`,
`⟐` and `⊞` form a residuated pair (Galois connection): `⟐ A ≤ C ↔ A ≤ ⊞ C`. -/
theorem b_prop_in_frames {F : ModalFrame.{u}} (h : F.IsPreRefinedFrame) (hB : F.AxiomFB)
    (A C : StableSet F.toPolarityFrame) :
    A ≤ F.boxOp C ↔ F.diaOp A ≤ C := by
  have hFB := (F.axiomFB_iff_upv_ptBoxDual_iff_ptDia h).mp hB
  have hLHS : A ≤ F.boxOp C ↔
      ∀ x ∈ A.extent, ∀ y ∈ C.intent, F.upv x (F.ptBoxDual h y) := by
    rw [F.boxOp_eq_biInf_ptBoxDual h C, le_iInf₂_iff]
    constructor
    · intro hle x hx y hy
      exact (F.mem_open₁_iff _ x).mp (Concept.extent_subset_extent_iff.mpr (hle y hy) hx)
    · intro hupv y hy
      rw [← Concept.extent_subset_extent_iff]
      exact fun x hx => (F.mem_open₁_iff _ x).mpr (hupv x hx y hy)
  have hRHS : F.diaOp A ≤ C ↔
      ∀ x ∈ A.extent, ∀ y ∈ C.intent, F.upv (F.ptDia h x) y := by
    rw [F.diaOp_eq_biSup_ptDia h A, iSup₂_le_iff]
    refine forall₂_congr fun x _ => ?_
    rw [PolarityFrame.gamma₁_le_iff, ← C.lowerPolar_intent, mem_lowerPolar_iff]
  rw [hLHS, hRHS]
  exact forall₂_congr fun x _ => forall₂_congr fun y _ => hFB x y

/-- In a pre-refined frame, `(FB)` holds if and only if `GaloisConnection F.diaOp F.boxOp`. -/
theorem axiomFB_iff_galoisConnection {F : ModalFrame.{u}} (h : F.IsPreRefinedFrame) :
    F.AxiomFB ↔ GaloisConnection F.diaOp F.boxOp := by
  constructor
  · intro hB A C
    exact (b_prop_in_frames h hB A C).symm
  · intro hgc
    rw [F.axiomFB_iff_intermediate h]
    intro x y
    simpa only [F.boxOp_open₁_eq h, F.diaOp_gamma₁_eq h] using
      (hgc (F.gamma₁ x) (F.open₁ y)).symm

/-- The full complex implicative modal lattice of any B-frame satisfies algebraic axiom `(B)`. -/
theorem satisfiesB_of_isBFrame {F : ModalFrame.{u}} (hB : F.IsBFrame) :
    @SatisfiesB (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice := by
  let _ := F.toImplicativeModalLattice
  rw [satisfiesB_iff_galoisConnection]
  intro A C
  rw [← F.diaOp_apply, ← F.boxOp_apply]
  exact (b_prop_in_frames hB.isPreRefined hB.axiomFB A C).symm

/-- Every B-frame validates the syntactic `(B)` axioms `p₀ ⊢ □◇p₀` and `◇□p₀ ⊢ p₀`. -/
theorem valid_axB_of_isBFrame {F : ModalFrame.{u}} (hB : F.IsBFrame) :
    ∀ s ∈ axB, ValidSequentInModalFrame F s.1 s.2 := by
  intro s hs
  rw [validSequentInModalFrame_iff_validSequentInAlg, ← F.toImplicativeModalLattice_toNLE]
  exact (@valid_axB_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice).mpr
    (satisfiesB_of_isBFrame hB) s hs

/-- Soundness of `Λ^→_{□◇} + (B)` in B-frames. -/
theorem soundness_B_modal {F : ModalFrame.{u}} (hB : F.IsBFrame)
    {φ ψ : ModalFormula} (h : Derives modalSimType axB φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (valid_axB_of_isBFrame hB) h

/-- Soundness of `KB^→_{□◇} = Λ^→_{□◇} + (K) + (B)` in KB-frames. -/
theorem soundness_KB_modal {F : ModalFrame.{u}} (hKB : F.IsKBFrame)
    {φ ψ : ModalFormula} (h : Derives modalSimType (axK ∪ axB) φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (fun s hs => by
    rcases hs with hs | hs
    · exact valid_axK_of_isKFrame hKB.isKFrame s hs
    · exact valid_axB_of_isBFrame hKB.isBFrame s hs) h

/-! ### Section 5.4: S5-frames (`5lemma` and `5Prop`) -/

namespace ModalFrame

section S5Frames
variable (F : ModalFrame.{u})

/-- Frame axiom `(FS5)` on a refined frame:
`∀ x ∈ Z₁, (◊ x) R''_□ ⊆ R^{11}_◇ x ∧ R^{11}_◇ (⊟ x) ⊆ S^{11}_□ x`. -/
def AxiomFS5 (hr : F.IsRefinedFrame) : Prop :=
  ∀ x : F.Z₁,
    (∀ z : F.Z₁, F.RBoxDoublePrime (F.ptDia hr.isPreRefined x) z → F.RDia z x) ∧
    (∀ z : F.Z₁, F.RDia z (F.ptBox₁ hr.axiomF5 x) → F.S11Box z x)

theorem axiomFS5_iff (hr : F.IsRefinedFrame) :
    F.AxiomFS5 hr ↔
      ∀ x : F.Z₁,
        (∀ z : F.Z₁, F.RBoxDoublePrime (F.ptDia hr.isPreRefined x) z → F.RDia z x) ∧
        (∀ z : F.Z₁, F.RDia z (F.ptBox₁ hr.axiomF5 x) → F.S11Box z x) := Iff.rfl

/-- First conjunct of `(FS5)` in `S^{11}_□` form: `(◊ x) S^{11}_□ (◊ x)`. -/
theorem axiomFS5_first_iff_s11Box (hr : F.IsRefinedFrame) (x : F.Z₁) :
    (∀ z : F.Z₁, F.RBoxDoublePrime (F.ptDia hr.isPreRefined x) z → F.RDia z x) ↔
      F.S11Box (F.ptDia hr.isPreRefined x) (F.ptDia hr.isPreRefined x) := by
  rw [F.S11Box_iff]
  exact forall_congr' fun z => imp_congr_right fun _ =>
    F.rDia_iff_le₁_ptDia hr.isPreRefined z x

/-- Point-inequality characterization of `(FS5)`:
`∀ x ∈ Z₁, ⊟ (◊ x) ⪯ ◊ x ∧ ⊟ x ⪯ ◊ (⊟ x)`. -/
theorem axiomFS5_iff_point_ineqs (hr : F.IsRefinedFrame) :
    F.AxiomFS5 hr ↔
      ∀ x : F.Z₁,
        F.le₁ (F.ptBox₁ hr.axiomF5 (F.ptDia hr.isPreRefined x)) (F.ptDia hr.isPreRefined x) ∧
        F.le₁ (F.ptBox₁ hr.axiomF5 x) (F.ptDia hr.isPreRefined (F.ptBox₁ hr.axiomF5 x)) := by
  rw [axiomFS5_iff]
  refine forall_congr' fun x => and_congr ?_ ?_
  · rw [F.axiomFS5_first_iff_s11Box hr x, F.s11Box_iff_le₁_ptBox₁ hr.axiomF5]
  · constructor
    · intro h
      exact (F.s11Box_iff_le₁_ptBox₁ hr.axiomF5 _ x).mp
        (h _ (F.rDia_ptDia_self hr.isPreRefined (F.ptBox₁ hr.axiomF5 x)))
    · intro hle z hz
      rw [F.s11Box_iff_le₁_ptBox₁ hr.axiomF5]
      exact F.le₁_trans hle ((F.rDia_iff_le₁_ptDia hr.isPreRefined z _).mp hz)

/-- An S5-frame is a refined frame satisfying axiom `(FS5)`. -/
def IsS5Frame : Prop := ∃ hr : F.IsRefinedFrame, F.AxiomFS5 hr
theorem isS5Frame_iff : F.IsS5Frame ↔ ∃ hr : F.IsRefinedFrame, F.AxiomFS5 hr := Iff.rfl
/-- Projection to `IsRefinedFrame` from `IsS5Frame`. -/
theorem IsS5Frame.isRefined {F : ModalFrame.{u}} (h5 : F.IsS5Frame) : F.IsRefinedFrame := h5.1
/-- Projection to `AxiomFS5` from `IsS5Frame`. -/
theorem IsS5Frame.axiomFS5 {F : ModalFrame.{u}} (h5 : F.IsS5Frame) :
    F.AxiomFS5 h5.isRefined := h5.2

/-- A KS5-frame is a K-frame satisfying axiom `(FS5)`. -/
def IsKS5Frame : Prop := ∃ hK : F.IsKFrame, F.AxiomFS5 hK.isRefined
theorem isKS5Frame_iff : F.IsKS5Frame ↔ ∃ hK : F.IsKFrame, F.AxiomFS5 hK.isRefined := Iff.rfl
/-- Projection to `IsKFrame` from `IsKS5Frame`. -/
theorem IsKS5Frame.isKFrame {F : ModalFrame.{u}} (h : F.IsKS5Frame) : F.IsKFrame := h.1
/-- Projection to `IsS5Frame` from `IsKS5Frame`. -/
theorem IsKS5Frame.isS5Frame {F : ModalFrame.{u}} (h : F.IsKS5Frame) : F.IsS5Frame :=
  ⟨h.1.isRefined, h.2⟩

end S5Frames

end ModalFrame

/-- Lemma `5lemma`: in a refined frame, if `x ∈ A`, then `⊟ (◊ x) ∈ ⊞ (⟐ A)`. -/
theorem five_lemma {F : ModalFrame.{u}} (hr : F.IsRefinedFrame)
    (A : StableSet F.toPolarityFrame) {x : F.Z₁} (hx : x ∈ A.extent) :
    F.ptBox₁ hr.axiomF5 (F.ptDia hr.isPreRefined x) ∈ (F.boxOp (F.diaOp A)).extent := by
  have hmono : F.boxOp (F.diaOp (F.gamma₁ x)) ≤ F.boxOp (F.diaOp A) :=
    F.boxOp_mono (F.diaOp_mono ((F.gamma₁_le_iff x A).mpr hx))
  have hmem : F.ptBox₁ hr.axiomF5 (F.ptDia hr.isPreRefined x) ∈
      (F.boxOp (F.diaOp (F.gamma₁ x))).extent := by
    rw [F.diaOp_gamma₁_eq hr.isPreRefined, F.boxOp_gamma₁_eq hr.axiomF5]
    exact F.mem_self_gamma₁ _
  exact Concept.extent_subset_extent_iff.mpr hmono hmem

/-- Proposition `5Prop`: in an S5-frame, `⟐ A ≤ ⊞ (⟐ A)` for every stable set `A`. -/
theorem five_prop {F : ModalFrame.{u}} (h5 : F.IsS5Frame) (A : StableSet F.toPolarityFrame) :
    F.diaOp A ≤ F.boxOp (F.diaOp A) := by
  have hr := h5.isRefined
  have hpts := (F.axiomFS5_iff_point_ineqs hr).mp h5.axiomFS5
  conv_lhs => rw [F.diaOp_eq_biSup_ptDia hr.isPreRefined A]
  rw [iSup₂_le_iff]
  intro x hx
  rw [PolarityFrame.gamma₁_le_iff]
  exact F.mem_extent_of_sortLe (s := .one)
    ((F.sortLe_one _ _).mpr (hpts x).1) (five_lemma hr A hx)

/-- Dual half of Proposition `5Prop`: in an S5-frame, `⟐ (⊞ A) ≤ ⊞ A` for every stable set
`A`. -/
theorem five_prop_dual {F : ModalFrame.{u}} (h5 : F.IsS5Frame) (A : StableSet F.toPolarityFrame) :
    F.diaOp (F.boxOp A) ≤ F.boxOp A := by
  have hr := h5.isRefined
  have hpts := (F.axiomFS5_iff_point_ineqs hr).mp h5.axiomFS5
  calc
    F.diaOp (F.boxOp A)
      = F.diaOp (⨆ x ∈ A.extent, F.gamma₁ (F.ptBox₁ hr.axiomF5 x)) := by
          rw [F.boxOp_eq_biSup_ptBox₁ hr A]
    _ = ⨆ x ∈ A.extent, F.gamma₁ (F.ptDia hr.isPreRefined (F.ptBox₁ hr.axiomF5 x)) := by
          simp only [F.diaOp_iSup, F.diaOp_gamma₁_eq hr.isPreRefined]
    _ ≤ ⨆ x ∈ A.extent, F.gamma₁ (F.ptBox₁ hr.axiomF5 x) :=
          iSup₂_mono fun x _ => (PolarityFrame.gamma₁_le_gamma₁_iff _ _ _).mpr (hpts x).2
    _ = F.boxOp A := (F.boxOp_eq_biSup_ptBox₁ hr A).symm

/-- On any refined frame, `(FS5)` holds iff the full complex algebra satisfies both S5 laws. -/
theorem axiomFS5_iff_s5_laws {F : ModalFrame.{u}} (hr : F.IsRefinedFrame) :
    F.AxiomFS5 hr ↔
      (∀ A : StableSet F.toPolarityFrame, F.diaOp A ≤ F.boxOp (F.diaOp A)) ∧
      (∀ A : StableSet F.toPolarityFrame, F.diaOp (F.boxOp A) ≤ F.boxOp A) := by
  constructor
  · intro h5
    exact ⟨five_prop ⟨hr, h5⟩, five_prop_dual ⟨hr, h5⟩⟩
  · rintro ⟨h1, h2⟩
    rw [F.axiomFS5_iff_point_ineqs hr]
    intro x
    constructor
    · have hx := h1 (F.gamma₁ x)
      rwa [F.diaOp_gamma₁_eq hr.isPreRefined, F.boxOp_gamma₁_eq hr.axiomF5,
        PolarityFrame.gamma₁_le_gamma₁_iff] at hx
    · have hx := h2 (F.gamma₁ x)
      rwa [F.boxOp_gamma₁_eq hr.axiomF5, F.diaOp_gamma₁_eq hr.isPreRefined,
        PolarityFrame.gamma₁_le_gamma₁_iff] at hx

/-- The full complex implicative modal lattice of any S5-frame satisfies algebraic axiom `(S5)`. -/
theorem satisfiesS5_of_isS5Frame {F : ModalFrame.{u}} (h5 : F.IsS5Frame) :
    @SatisfiesS5 (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice := by
  let _ := F.toImplicativeModalLattice
  rw [satisfiesS5_iff]
  refine ⟨fun A => ?_, fun A => ?_⟩
  · rw [← F.diaOp_apply, ← F.boxOp_apply]; exact five_prop h5 A
  · rw [← F.diaOp_apply, ← F.boxOp_apply]; exact five_prop_dual h5 A

/-- Every S5-frame validates the syntactic `(S5)` axioms `◇p₀ ⊢ □◇p₀` and `◇□p₀ ⊢ □p₀`. -/
theorem valid_axS5_of_isS5Frame {F : ModalFrame.{u}} (h5 : F.IsS5Frame) :
    ∀ s ∈ axS5, ValidSequentInModalFrame F s.1 s.2 := by
  intro s hs
  rw [validSequentInModalFrame_iff_validSequentInAlg, ← F.toImplicativeModalLattice_toNLE]
  exact (@valid_axS5_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice).mpr
    (satisfiesS5_of_isS5Frame h5) s hs

/-- Soundness of `Λ^→_{□◇} + (S5)` in S5-frames. -/
theorem soundness_S5_modal {F : ModalFrame.{u}} (h5 : F.IsS5Frame)
    {φ ψ : ModalFormula} (h : Derives modalSimType axS5 φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (valid_axS5_of_isS5Frame h5) h

/-- Soundness of `KS5^→_{□◇} = Λ^→_{□◇} + (K) + (S5)` in KS5-frames. -/
theorem soundness_KS5_modal {F : ModalFrame.{u}} (hKS5 : F.IsKS5Frame)
    {φ ψ : ModalFormula} (h : Derives modalSimType (axK ∪ axS5) φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (fun s hs => by
    rcases hs with hs | hs
    · exact valid_axK_of_isKFrame hKS5.isKFrame s hs
    · exact valid_axS5_of_isS5Frame hKS5.isS5Frame s hs) h

end Papers.arxiv_2412_15736
