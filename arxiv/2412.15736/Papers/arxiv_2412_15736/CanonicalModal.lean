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

public import Papers.arxiv_2412_15736.StandardExtensions
public import Papers.arxiv_2412_15736.DistributiveHeyting

/-!
# Canonical Modal Frames, Canonicity of Standard Axioms, and Completeness

Specialization of the canonical frame construction to implicative modal lattices (axioms
`(F1)`–`(F6)` and canonical point operators), canonicity of the axioms `(K)`, `(D)`, `(T□)`,
`(T◇)`, `(S4□)`, `(S4◇)`, `(B)`, and `(S5)`, relational soundness and completeness for the
corresponding distribution-free modal logics, and a non-distributive joint non-vacuity witness on
`M₃` from Section 6 of Chrysafis Hartonas, *Distribution-Free Normal Modal Logics*
(`arXiv:2412.15736v1`).

## Main definitions and results

* `canonicalModalFrame`, `canonicalPtBoxDual`, `canonicalPtDia`, `canonicalPtImp`,
  `canonicalPtBox₁`: canonical modal frame and canonical point operators of an implicative modal
  lattice `L`.
* `canonicalModalFrame_isPreRefinedFrame`, `canonicalModalFrame_s11Box_iff`,
  `canonicalModalFrame_axiomF5`, `canonicalModalFrame_axiomF6`,
  `canonicalModalFrame_isRefinedFrame`: every canonical modal frame satisfies `(F1)`–`(F6)`.
* `canonicalModalFrame_isKFrame_of_satisfiesK`, `canonicity_K`,
  `canonicalModalFrame_isDFrame_of_satisfiesD`, `canonicity_D`,
  `canonicity_T_S4_subset`, `canonicalModalFrame_isBFrame_of_satisfiesB`, `canonicity_B`,
  `canonicalModalFrame_isS5Frame_of_satisfiesS5`, `canonicity_S5`: canonicity of all standard
  modal axioms.
* `completeness_modal_of_canonical`, `sound_and_complete_fusion_refinedFrames`,
  `sound_and_complete_K_frames`, `sound_and_complete_D_frames`, `sound_and_complete_KD_frames`,
  `sound_and_complete_T_frames`, `sound_and_complete_KT_frames`, `sound_and_complete_S4_frames`,
  `sound_and_complete_KS4_frames`, `sound_and_complete_B_frames`, `sound_and_complete_KB_frames`,
  `sound_and_complete_S5_frames`, `sound_and_complete_KS5_frames`,
  `sound_and_complete_T_S4_subset`: relational soundness and completeness theorems.
* `exists_nondistrib_joint_modal_frame`: concrete non-distributive, non-Heyting polarity frame
  (canonical frame of `M₃`) jointly inhabiting `Refined`, `K`, `KD`, `KT`, `KS4`, `KB`, and `KS5`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_15736

universe u

/-! ### Section 6.1: Canonical modal frame, point operators, and axioms `(F1)`–`(F6)` -/

section CanonicalModalFrame
variable (L : Type u) [Lattice L] [BoundedOrder L] [ImplicativeModalLattice L]

/-- The canonical modal frame `L_+` of an implicative modal lattice `L`. -/
abbrev canonicalModalFrame : ModalFrame.{u} :=
  @canonicalNLEFrame ModalOp modalSimType L _ _ (ImplicativeModalLattice.toNLE L)

/-- Canonical dual-sort box point operator `⊟ : Idl(L) → Idl(L)`:
`⊟ y = ⋁ {y_{□ a} | a ∈ y}`. -/
def canonicalPtBoxDual (y : Order.Ideal L) : Order.Ideal L :=
  @canonicalPtOp ModalOp modalSimType L _ _ (ImplicativeModalLattice.toNLE L) .box (fun _ => y)

/-- Canonical diamond point operator `◊ : Filt(L) → Filt(L)`:
`◊ x = ⋁ {x_{◇ a} | a ∈ x}`. -/
def canonicalPtDia (x : Order.PFilter L) : Order.PFilter L :=
  @canonicalPtOp ModalOp modalSimType L _ _ (ImplicativeModalLattice.toNLE L) .dia (fun _ => x)

/-- Canonical implication point operator `▷ : Filt(L) × Idl(L) → Idl(L)`:
`x ▷ y = ⋁ {y_{a → b} | a ∈ x, b ∈ y}`. -/
def canonicalPtImp (x : Order.PFilter L) (y : Order.Ideal L) : Order.Ideal L :=
  @canonicalPtOp ModalOp modalSimType L _ _ (ImplicativeModalLattice.toNLE L) .imp
    (impArgs (canonicalPolarityFrame L) x y)

/-- Canonical first-sort box point operator `⊟ : Filt(L) → Filt(L)`:
`⊟ x = ⋁ {x_{□ a} | a ∈ x}`. -/
def canonicalPtBox₁ (x : Order.PFilter L) : Order.PFilter L :=
  Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
    (F := {e : L | ∃ a ∈ x, ImplicativeModalLattice.box a ≤ e})
    ⟨⊤, ⊤, Order.PFilter.top_mem, by simp⟩
    (fun e₁ ⟨a₁, ha₁, hle₁⟩ e₂ ⟨a₂, ha₂, hle₂⟩ =>
      ⟨e₁ ⊓ e₂, ⟨a₁ ⊓ a₂, Order.PFilter.inf_mem ha₁ ha₂, by
        rw [ImplicativeModalLattice.box_inf]; exact inf_le_inf hle₁ hle₂⟩,
        inf_le_left, inf_le_right⟩)
    (fun hle ⟨a, ha, hba⟩ => ⟨a, ha, le_trans hba hle⟩)

/-- Exact membership characterization of `canonicalPtBoxDual`: `e ∈ ⊟ y ↔ ∃ a ∈ y, e ≤ □ a`. -/
theorem mem_canonicalPtBoxDual_iff (y : Order.Ideal L) (e : L) :
    e ∈ canonicalPtBoxDual L y ↔ ∃ a ∈ y, e ≤ ImplicativeModalLattice.box a := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [← memSortCarrier_dual, canonicalPtBoxDual]
  refine (mem_canonicalPtOp_iff modalSimType L .box (fun _ => y) e).trans ?_
  refine ⟨fun ⟨a, ha, hle⟩ => ⟨a 0, (memSortCarrier_dual _ _).mp (ha 0),
      (SortSign.le_dual _ _).mp hle⟩,
    fun ⟨a, ha, hle⟩ => ⟨fun _ => a, fun _ => (memSortCarrier_dual _ _).mpr ha,
      (SortSign.le_dual _ _).mpr hle⟩⟩

/-- Join characterization of `canonicalPtBoxDual`: `⊟ y = ⨆ a ∈ y, y_{□ a}`. -/
theorem canonicalPtBoxDual_eq_biSup (y : Order.Ideal L) :
    canonicalPtBoxDual L y =
      ⨆ a ∈ (y : Set L), Order.Ideal.principal (ImplicativeModalLattice.box a) := by
  apply le_antisymm
  · intro e he
    obtain ⟨a, ha, hle⟩ := (mem_canonicalPtBoxDual_iff L y e).mp he
    have hsub : Order.Ideal.principal (ImplicativeModalLattice.box a) ≤
        ⨆ b ∈ (y : Set L), Order.Ideal.principal (ImplicativeModalLattice.box b) :=
      le_iSup₂_of_le a ha le_rfl
    exact hsub (Order.Ideal.mem_principal.mpr hle)
  · refine iSup₂_le fun a ha => Order.Ideal.principal_le_iff.mpr ?_
    exact (mem_canonicalPtBoxDual_iff L y _).mpr ⟨a, ha, le_rfl⟩

/-- Exact membership characterization of `canonicalPtDia`: `e ∈ ◊ x ↔ ∃ a ∈ x, ◇ a ≤ e`. -/
theorem mem_canonicalPtDia_iff (x : Order.PFilter L) (e : L) :
    e ∈ canonicalPtDia L x ↔ ∃ a ∈ x, ImplicativeModalLattice.dia a ≤ e := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [← memSortCarrier_one, canonicalPtDia]
  refine (mem_canonicalPtOp_iff modalSimType L .dia (fun _ => x) e).trans ?_
  refine ⟨fun ⟨a, ha, hle⟩ => ⟨a 0, (memSortCarrier_one _ _).mp (ha 0), hle⟩,
    fun ⟨a, ha, hle⟩ => ⟨fun _ => a, fun _ => (memSortCarrier_one _ _).mpr ha, hle⟩⟩

/-- Supremum characterization of `canonicalPtDia`: `◊ x` is the least filter above all `x_{◇ a}`
for `a ∈ x`. -/
theorem isLUB_canonicalPtDia (x : Order.PFilter L) :
    IsLUB ((fun a => Order.PFilter.principal (ImplicativeModalLattice.dia a)) '' (x : Set L))
      (canonicalPtDia L x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Order.PFilter.principal_le_iff.mpr ((mem_canonicalPtDia_iff L x _).mpr ⟨a, ha, le_rfl⟩)
  · intro z hz e he
    obtain ⟨a, ha, hle⟩ := (mem_canonicalPtDia_iff L x e).mp he
    exact Order.PFilter.mem_of_le hle
      (Order.PFilter.principal_le_iff.mp (hz ⟨a, ha, rfl⟩))

/-- Exact membership characterization of `canonicalPtImp`:
`e ∈ x ▷ y ↔ ∃ a ∈ x, ∃ b ∈ y, e ≤ a → b`. -/
theorem mem_canonicalPtImp_iff (x : Order.PFilter L) (y : Order.Ideal L) (e : L) :
    e ∈ canonicalPtImp L x y ↔ ∃ a ∈ x, ∃ b ∈ y, e ≤ ImplicativeLattice.imp a b := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [← memSortCarrier_dual, canonicalPtImp]
  refine (mem_canonicalPtOp_iff modalSimType L .imp
    (impArgs (canonicalPolarityFrame L) x y) e).trans ?_
  constructor
  · rintro ⟨a, ha, hle⟩
    exact ⟨a 0, (memSortCarrier_one _ _).mp (ha 0), a 1, (memSortCarrier_dual _ _).mp (ha 1),
      (SortSign.le_dual _ _).mp hle⟩
  · rintro ⟨a, ha, b, hb, hle⟩
    refine ⟨fun i => if i = 0 then a else b, fun ⟨k, _⟩ => ?_, (SortSign.le_dual _ _).mpr hle⟩
    match k with
    | 0 => exact (memSortCarrier_one _ _).mpr ha
    | 1 => exact (memSortCarrier_dual _ _).mpr hb

/-- Join characterization of `canonicalPtImp`: `x ▷ y = ⨆ a ∈ x, ⨆ b ∈ y, y_{a → b}`. -/
theorem canonicalPtImp_eq_biSup (x : Order.PFilter L) (y : Order.Ideal L) :
    canonicalPtImp L x y =
      ⨆ a ∈ (x : Set L), ⨆ b ∈ (y : Set L), Order.Ideal.principal (ImplicativeLattice.imp a b) := by
  apply le_antisymm
  · intro e he
    obtain ⟨a, ha, b, hb, hle⟩ := (mem_canonicalPtImp_iff L x y e).mp he
    have hsub : Order.Ideal.principal (ImplicativeLattice.imp a b) ≤
        ⨆ a' ∈ (x : Set L), ⨆ b' ∈ (y : Set L),
          Order.Ideal.principal (ImplicativeLattice.imp a' b') :=
      le_iSup₂_of_le a ha (le_iSup₂_of_le b hb le_rfl)
    exact hsub (Order.Ideal.mem_principal.mpr hle)
  · refine iSup₂_le fun a ha => iSup₂_le fun b hb => Order.Ideal.principal_le_iff.mpr ?_
    exact (mem_canonicalPtImp_iff L x y _).mpr ⟨a, ha, b, hb, le_rfl⟩

/-- Exact membership characterization of `canonicalPtBox₁`: `e ∈ ⊟ x ↔ ∃ a ∈ x, □ a ≤ e`. -/
theorem mem_canonicalPtBox₁_iff (x : Order.PFilter L) (e : L) :
    e ∈ canonicalPtBox₁ L x ↔ ∃ a ∈ x, ImplicativeModalLattice.box a ≤ e := Iff.rfl

/-- Supremum characterization of `canonicalPtBox₁`: `⊟ x` is the least filter above all `x_{□ a}`
for `a ∈ x`. -/
theorem isLUB_canonicalPtBox₁ (x : Order.PFilter L) :
    IsLUB ((fun a => Order.PFilter.principal (ImplicativeModalLattice.box a)) '' (x : Set L))
      (canonicalPtBox₁ L x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Order.PFilter.principal_le_iff.mpr ((mem_canonicalPtBox₁_iff L x _).mpr ⟨a, ha, le_rfl⟩)
  · intro z hz e he
    obtain ⟨a, ha, hle⟩ := (mem_canonicalPtBox₁_iff L x e).mp he
    exact Order.PFilter.mem_of_le hle
      (Order.PFilter.principal_le_iff.mp (hz ⟨a, ha, rfl⟩))

/-- `canonicalPtBoxDual` on a principal ideal: `⊟ y_a = y_{□ a}`. -/
theorem canonicalPtBoxDual_principal (a : L) :
    canonicalPtBoxDual L (Order.Ideal.principal a) =
      Order.Ideal.principal (ImplicativeModalLattice.box a) := by
  ext e
  simp only [SetLike.mem_coe]
  rw [mem_canonicalPtBoxDual_iff, Order.Ideal.mem_principal]
  exact ⟨fun ⟨b, hba, heb⟩ => le_trans heb (ImplicativeModalLattice.box_mono
      (Order.Ideal.mem_principal.mp hba)),
    fun he => ⟨a, Order.Ideal.mem_principal_self, he⟩⟩

/-- `canonicalPtDia` on a principal filter: `◊ x_a = x_{◇ a}`. -/
theorem canonicalPtDia_principal (a : L) :
    canonicalPtDia L (Order.PFilter.principal a) =
      Order.PFilter.principal (ImplicativeModalLattice.dia a) := by
  ext e
  simp only [SetLike.mem_coe]
  rw [mem_canonicalPtDia_iff, Order.PFilter.mem_principal]
  exact ⟨fun ⟨b, hab, hbe⟩ => le_trans (ImplicativeModalLattice.dia_mono
      (Order.PFilter.mem_principal.mp hab)) hbe,
    fun he => ⟨a, Order.PFilter.mem_principal.mpr le_rfl, he⟩⟩

/-- `canonicalPtImp` on principal elements: `x_a ▷ y_b = y_{a → b}`. -/
theorem canonicalPtImp_principal (a b : L) :
    canonicalPtImp L (Order.PFilter.principal a) (Order.Ideal.principal b) =
      Order.Ideal.principal (ImplicativeLattice.imp a b) := by
  ext e
  simp only [SetLike.mem_coe]
  rw [mem_canonicalPtImp_iff, Order.Ideal.mem_principal]
  exact ⟨fun ⟨a', ha', b', hb', hle⟩ => le_trans hle (ImplicativeLattice.imp_mono
      (Order.PFilter.mem_principal.mp ha') (Order.Ideal.mem_principal.mp hb')),
    fun he => ⟨a, Order.PFilter.mem_principal.mpr le_rfl, b, Order.Ideal.mem_principal_self, he⟩⟩

/-- `canonicalPtBox₁` on a principal filter: `⊟ x_a = x_{□ a}`. -/
theorem canonicalPtBox₁_principal (a : L) :
    canonicalPtBox₁ L (Order.PFilter.principal a) =
      Order.PFilter.principal (ImplicativeModalLattice.box a) := by
  ext e
  simp only [SetLike.mem_coe]
  rw [mem_canonicalPtBox₁_iff, Order.PFilter.mem_principal]
  exact ⟨fun ⟨b, hab, hbe⟩ => le_trans (ImplicativeModalLattice.box_mono
      (Order.PFilter.mem_principal.mp hab)) hbe,
    fun he => ⟨a, Order.PFilter.mem_principal.mpr le_rfl, he⟩⟩

/-- Canonical `R_□` characterization: `y R_□ v ↔ ⊟ v ≤ y`. -/
theorem canonicalModalFrame_rBox_iff (y v : Order.Ideal L) :
    (canonicalModalFrame L).RBox y v ↔ canonicalPtBoxDual L v ≤ y := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [ModalFrame.RBox_iff]
  exact ((canonicalRel_iff_sortLe_canonicalPtOp modalSimType L .box y (fun _ => v)).trans
    (PolarityFrame.sortLe_dual (canonicalPolarityFrame L) _ y)).trans
    (canonicalPolarityFrame_leDual_iff L _ y)

/-- Canonical `R_◇` characterization: `z R_◇ x ↔ ◊ x ≤ z`. -/
theorem canonicalModalFrame_rDia_iff (z x : Order.PFilter L) :
    (canonicalModalFrame L).RDia z x ↔ canonicalPtDia L x ≤ z := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [ModalFrame.RDia_iff]
  exact ((canonicalRel_iff_sortLe_canonicalPtOp modalSimType L .dia z (fun _ => x)).trans
    (PolarityFrame.sortLe_one (canonicalPolarityFrame L) _ z)).trans
    (canonicalPolarityFrame_le₁_iff L _ z)

/-- Canonical `T` characterization: `y T x v ↔ x ▷ v ≤ y`. -/
theorem canonicalModalFrame_tImp_iff (y : Order.Ideal L) (x : Order.PFilter L)
    (v : Order.Ideal L) :
    (canonicalModalFrame L).TImp y x v ↔ canonicalPtImp L x v ≤ y := by
  let _ := ImplicativeModalLattice.toNLE L
  rw [ModalFrame.TImp_iff]
  exact ((canonicalRel_iff_sortLe_canonicalPtOp modalSimType L .imp y
    (impArgs (canonicalPolarityFrame L) x v)).trans
    (PolarityFrame.sortLe_dual (canonicalPolarityFrame L) _ y)).trans
    (canonicalPolarityFrame_leDual_iff L _ y)

/-- The canonical modal frame satisfies axiom `(F2)`. -/
theorem canonicalModalFrame_axiomF2 : (canonicalModalFrame L).AxiomF2 := by
  let _ := ImplicativeModalLattice.toNLE L
  exact (ModalFrame.axiomF2_iff_rel (canonicalModalFrame L)).mpr fun j _ _ _ _ hw hu hrel =>
    canonicalRel_mono_anti modalSimType L j hw hu hrel

/-- The canonical modal frame satisfies axiom `(F3)`. -/
theorem canonicalModalFrame_axiomF3 : (canonicalModalFrame L).AxiomF3 := by
  rw [ModalFrame.axiomF3_iff]
  refine ⟨fun v => ⟨canonicalPtBoxDual L v, fun y =>
      (canonicalModalFrame_rBox_iff L y v).trans (canonicalPolarityFrame_leDual_iff L _ y).symm⟩,
    fun x => ⟨canonicalPtDia L x, fun z =>
      (canonicalModalFrame_rDia_iff L z x).trans (canonicalPolarityFrame_le₁_iff L _ z).symm⟩,
    fun x v => ⟨canonicalPtImp L x v, fun y =>
      (canonicalModalFrame_tImp_iff L y x v).trans
        (canonicalPolarityFrame_leDual_iff L _ y).symm⟩⟩

/-- The canonical modal frame is pre-refined (satisfies `(F1)`–`(F4)`). -/
theorem canonicalModalFrame_isPreRefinedFrame : (canonicalModalFrame L).IsPreRefinedFrame :=
  (canonicalModalFrame L).isPreRefinedFrame_iff.mpr
    ⟨canonicalModalFrame_axiomF2 L, canonicalModalFrame_axiomF3 L⟩

/-- Identification of the frame point operator `ptBoxDual` on `canonicalModalFrame L`. -/
theorem canonicalModalFrame_ptBoxDual_eq (h : (canonicalModalFrame L).IsPreRefinedFrame)
    (y : Order.Ideal L) :
    (canonicalModalFrame L).ptBoxDual h y = canonicalPtBoxDual L y :=
  ((canonicalModalFrame L).ptBoxDual_eq_iff h y _).mpr fun v =>
    (canonicalModalFrame_rBox_iff L v y).trans (canonicalPolarityFrame_leDual_iff L _ v).symm

/-- Identification of the frame point operator `ptDia` on `canonicalModalFrame L`. -/
theorem canonicalModalFrame_ptDia_eq (h : (canonicalModalFrame L).IsPreRefinedFrame)
    (x : Order.PFilter L) :
    (canonicalModalFrame L).ptDia h x = canonicalPtDia L x :=
  ((canonicalModalFrame L).ptDia_eq_iff h x _).mpr fun z =>
    (canonicalModalFrame_rDia_iff L z x).trans (canonicalPolarityFrame_le₁_iff L _ z).symm

/-- Identification of the frame point operator `ptImp` on `canonicalModalFrame L`. -/
theorem canonicalModalFrame_ptImp_eq (h : (canonicalModalFrame L).IsPreRefinedFrame)
    (x : Order.PFilter L) (y : Order.Ideal L) :
    (canonicalModalFrame L).ptImp h x y = canonicalPtImp L x y :=
  ((canonicalModalFrame L).ptImp_eq_iff h x y _).mpr fun v =>
    (canonicalModalFrame_tImp_iff L v x y).trans (canonicalPolarityFrame_leDual_iff L _ v).symm

/-- Characterization of `S^{11}_□` in the canonical modal frame (Section 6.1):
`z S^{11}_□ x ↔ ⊟ x ≤ z`. -/
theorem canonicalModalFrame_s11Box_iff (z x : Order.PFilter L) :
    (canonicalModalFrame L).S11Box z x ↔ canonicalPtBox₁ L x ≤ z := by
  have hpre := canonicalModalFrame_isPreRefinedFrame L
  have hbox : (canonicalModalFrame L).S11Box z x ↔ ∀ y : Order.Ideal L,
      (canonicalPolarityFrame L).upv x y →
        (canonicalPolarityFrame L).upv z (canonicalPtBoxDual L y) := by
    rw [(canonicalModalFrame L).s11Box_iff_mem_boxOp_gamma₁,
      (canonicalModalFrame L).boxOp_eq_biInf_ptBoxDual hpre, Concept.extent_iInf]
    simp only [Set.mem_iInter, Concept.extent_iInf]
    refine forall_congr' fun y => imp_congr
      (PolarityFrame.mem_intent_gamma₁_iff (canonicalPolarityFrame L) x y) ?_
    rw [PolarityFrame.mem_open₁_iff, canonicalModalFrame_ptBoxDual_eq L hpre]
  rw [hbox]
  constructor
  · intro h e he
    obtain ⟨a, hax, hle⟩ := (mem_canonicalPtBox₁_iff L x e).mp he
    have hx : (canonicalPolarityFrame L).upv x (Order.Ideal.principal a) :=
      (canonicalPolarityFrame_upv_iff L x _).mpr ⟨a, hax, Order.Ideal.mem_principal_self⟩
    have hz := h (Order.Ideal.principal a) hx
    rw [canonicalPtBoxDual_principal, canonicalPolarityFrame_upv_iff] at hz
    obtain ⟨b, hbz, hba⟩ := hz
    exact Order.PFilter.mem_of_le (le_trans (Order.Ideal.mem_principal.mp hba) hle) hbz
  · intro hsub y hxy
    obtain ⟨a, hax, hay⟩ := (canonicalPolarityFrame_upv_iff L x y).mp hxy
    refine (canonicalPolarityFrame_upv_iff L z _).mpr ⟨ImplicativeModalLattice.box a, ?_, ?_⟩
    · exact hsub ((mem_canonicalPtBox₁_iff L x _).mpr ⟨a, hax, le_rfl⟩)
    · exact (mem_canonicalPtBoxDual_iff L y _).mpr ⟨a, hay, le_rfl⟩

/-- The canonical modal frame satisfies axiom `(F5)`. -/
theorem canonicalModalFrame_axiomF5 : (canonicalModalFrame L).AxiomF5 := by
  rw [ModalFrame.axiomF5_iff]
  intro x
  exact ⟨canonicalPtBox₁ L x, fun z =>
    (canonicalModalFrame_s11Box_iff L z x).trans (canonicalPolarityFrame_le₁_iff L _ z).symm⟩

/-- Identification of the frame point operator `ptBox₁` on `canonicalModalFrame L`. -/
theorem canonicalModalFrame_ptBox₁_eq (h5 : (canonicalModalFrame L).AxiomF5)
    (x : Order.PFilter L) :
    (canonicalModalFrame L).ptBox₁ h5 x = canonicalPtBox₁ L x :=
  ((canonicalModalFrame L).ptBox₁_eq_iff h5 x _).mpr fun z =>
    (canonicalModalFrame_s11Box_iff L z x).trans (canonicalPolarityFrame_le₁_iff L _ z).symm

/-- The canonical modal frame satisfies axiom `(F6)` (`⊞^u A ≤ ⊞^ℓ A`, i.e., `□^π = □^σ`). -/
theorem canonicalModalFrame_axiomF6 : (canonicalModalFrame L).AxiomF6 := by
  have hpre := canonicalModalFrame_isPreRefinedFrame L
  have h5 := canonicalModalFrame_axiomF5 L
  rw [(canonicalModalFrame L).axiomF6_iff_upperBox_le_lowerBox]
  intro A
  rw [ModalFrame.upperBox_apply, (canonicalModalFrame L).lowerBox_eq_biSup_ptBox₁ h5,
    ← Concept.extent_subset_extent_iff]
  intro z hz
  have hz' : ∀ y ∈ A.intent, ∃ b ∈ y, ImplicativeModalLattice.box b ∈ z := by
    rw [(canonicalModalFrame L).boxOp_eq_biInf_ptBoxDual hpre, Concept.extent_iInf] at hz
    simp only [Set.mem_iInter, Concept.extent_iInf] at hz
    intro y hy
    have hy' : (canonicalPolarityFrame L).upv z (canonicalPtBoxDual L y) := by
      rw [← canonicalModalFrame_ptBoxDual_eq L hpre y]
      exact (PolarityFrame.mem_open₁_iff (canonicalPolarityFrame L) _ z).mp (hz y hy)
    obtain ⟨e, hez, hey⟩ := (canonicalPolarityFrame_upv_iff L z _).mp hy'
    obtain ⟨b, hby, heb⟩ := (mem_canonicalPtBoxDual_iff L y e).mp hey
    exact ⟨b, hby, Order.PFilter.mem_of_le heb hez⟩
  let Fz : Order.PFilter L := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
    (F := {b : L | ImplicativeModalLattice.box b ∈ z})
    ⟨⊤, by
      change ImplicativeModalLattice.box (⊤ : L) ∈ z
      rw [ImplicativeModalLattice.box_top]; exact Order.PFilter.top_mem⟩
    (fun b₁ hb₁ b₂ hb₂ => ⟨b₁ ⊓ b₂, by
      change ImplicativeModalLattice.box (b₁ ⊓ b₂) ∈ z
      rw [ImplicativeModalLattice.box_inf]; exact Order.PFilter.inf_mem hb₁ hb₂,
      inf_le_left, inf_le_right⟩)
    (fun hle hb => Order.PFilter.mem_of_le (ImplicativeModalLattice.box_mono hle) hb)
  have hFz_mem : Fz ∈ A.extent := by
    rw [← A.lowerPolar_intent, mem_lowerPolar_iff]
    intro y hy
    obtain ⟨b, hby, hbz⟩ := hz' y hy
    exact (canonicalPolarityFrame_upv_iff L Fz y).mpr ⟨b, hbz, hby⟩
  have hFz_le : (canonicalModalFrame L).gamma₁ ((canonicalModalFrame L).ptBox₁ h5 Fz) ≤
      ⨆ x ∈ A.extent, (canonicalModalFrame L).gamma₁ ((canonicalModalFrame L).ptBox₁ h5 x) :=
    le_iSup₂_of_le Fz hFz_mem le_rfl
  refine Concept.extent_subset_extent_iff.mpr hFz_le ?_
  rw [PolarityFrame.mem_gamma₁_iff, canonicalPolarityFrame_le₁_iff,
    canonicalModalFrame_ptBox₁_eq L h5]
  intro e he
  obtain ⟨b, hbFz, hbe⟩ := (mem_canonicalPtBox₁_iff L Fz e).mp he
  exact Order.PFilter.mem_of_le hbe hbFz

/-- Theorem (Section 6.1): the canonical modal frame of any implicative modal lattice is a
refined frame (satisfies `(F1)`–`(F6)`). -/
theorem canonicalModalFrame_isRefinedFrame : (canonicalModalFrame L).IsRefinedFrame :=
  (canonicalModalFrame L).isRefinedFrame_iff.mpr
    ⟨canonicalModalFrame_isPreRefinedFrame L, canonicalModalFrame_axiomF5 L,
      canonicalModalFrame_axiomF6 L⟩

/-- Representation homomorphism for `◇` on `canonicalModalFrame L`: `⟐ (ζ₁ a) = ζ₁ (◇ a)`. -/
theorem canonicalModalFrame_diaOp_zeta₁ (a : L) :
    (canonicalModalFrame L).diaOp (zeta₁ L a) = zeta₁ L (ImplicativeModalLattice.dia a) := by
  have hpre := canonicalModalFrame_isPreRefinedFrame L
  rw [zeta₁_apply, (canonicalModalFrame L).diaOp_gamma₁_eq hpre,
    canonicalModalFrame_ptDia_eq L hpre, canonicalPtDia_principal, ← zeta₁_apply]

/-- Representation homomorphism for `□` on `canonicalModalFrame L`: `⊞ (ζ₁ a) = ζ₁ (□ a)`. -/
theorem canonicalModalFrame_boxOp_zeta₁ (a : L) :
    (canonicalModalFrame L).boxOp (zeta₁ L a) = zeta₁ L (ImplicativeModalLattice.box a) := by
  have h5 := canonicalModalFrame_axiomF5 L
  rw [zeta₁_apply, (canonicalModalFrame L).boxOp_gamma₁_eq h5,
    canonicalModalFrame_ptBox₁_eq L h5, canonicalPtBox₁_principal, ← zeta₁_apply]

/-- Representation homomorphism for `→` on `canonicalModalFrame L`:
`ζ₁ a ⇒ ζ₁ b = ζ₁ (a → b)`. -/
theorem canonicalModalFrame_impOp_zeta₁ (a b : L) :
    (canonicalModalFrame L).impOp (zeta₁ L a) (zeta₁ L b) =
      zeta₁ L (ImplicativeLattice.imp a b) := by
  have hpre := canonicalModalFrame_isPreRefinedFrame L
  rw [zeta₁_apply, zeta₁_eq_open₁, (canonicalModalFrame L).impOp_gamma₁_open₁_eq hpre,
    canonicalModalFrame_ptImp_eq L hpre, canonicalPtImp_principal, ← zeta₁_eq_open₁]

/-! ### Section 6.2: Canonicity of the `K`, `D`, `T`, `S4`, `B`, and `S5` axioms -/

/-- Proposition (Canonicity of the K-Axiom): point inequality `⊟ (x ▷ y) ≤ (⊟ x) ▷ (⊟ y)`
in the canonical frame of an implicative modal lattice satisfying `(K)`. -/
theorem canonicalPtBoxDual_ptImp_le_of_satisfiesK (hK : SatisfiesK L)
    (x : Order.PFilter L) (y : Order.Ideal L) :
    canonicalPtBoxDual L (canonicalPtImp L x y) ≤
      canonicalPtImp L (canonicalPtBox₁ L x) (canonicalPtBoxDual L y) := by
  intro e he
  obtain ⟨c, hc, hec⟩ := (mem_canonicalPtBoxDual_iff L _ e).mp he
  obtain ⟨a, hax, b, hby, hcab⟩ := (mem_canonicalPtImp_iff L x y c).mp hc
  have hle : e ≤ ImplicativeLattice.imp (ImplicativeModalLattice.box a)
      (ImplicativeModalLattice.box b) :=
    le_trans hec (le_trans (ImplicativeModalLattice.box_mono hcab)
      ((satisfiesK_iff L).mp hK a b))
  exact (mem_canonicalPtImp_iff L _ _ e).mpr
    ⟨ImplicativeModalLattice.box a, (mem_canonicalPtBox₁_iff L x _).mpr ⟨a, hax, le_rfl⟩,
     ImplicativeModalLattice.box b, (mem_canonicalPtBoxDual_iff L y _).mpr ⟨b, hby, le_rfl⟩, hle⟩

/-- Proposition (Canonicity of the K-Axiom): if `L` satisfies `(K)`, then `(FK)` holds in
`canonicalModalFrame L`. -/
theorem canonicalModalFrame_axiomFK_of_satisfiesK (hK : SatisfiesK L) :
    (canonicalModalFrame L).AxiomFK (canonicalModalFrame_isRefinedFrame L) := by
  have hr := canonicalModalFrame_isRefinedFrame L
  rw [(canonicalModalFrame L).axiomFK_iff_ptBoxDual_ptImp_le hr]
  intro x y
  rw [canonicalPolarityFrame_leDual_iff,
    canonicalModalFrame_ptBoxDual_eq L hr.isPreRefined,
    canonicalModalFrame_ptImp_eq L hr.isPreRefined,
    canonicalModalFrame_ptImp_eq L hr.isPreRefined,
    canonicalModalFrame_ptBox₁_eq L hr.axiomF5,
    canonicalModalFrame_ptBoxDual_eq L hr.isPreRefined]
  exact canonicalPtBoxDual_ptImp_le_of_satisfiesK L hK x y

/-- In the canonical frame, `(FK)` is equivalent to the intermediate K-inclusion
`⊞ (Γ x ⇒ {y}') ≤ ⊞ (Γ x) ⇒ ⊞ ({y}')` for every filter `x` and ideal `y`. -/
theorem canonicalModalFrame_axiomFK_iff_intermediate_K :
    (canonicalModalFrame L).AxiomFK (canonicalModalFrame_isRefinedFrame L) ↔
      ∀ (x : Order.PFilter L) (y : Order.Ideal L),
        (canonicalModalFrame L).boxOp ((canonicalModalFrame L).impOp
          ((canonicalModalFrame L).gamma₁ x) ((canonicalModalFrame L).open₁ y)) ≤
          (canonicalModalFrame L).impOp
            ((canonicalModalFrame L).boxOp ((canonicalModalFrame L).gamma₁ x))
            ((canonicalModalFrame L).boxOp ((canonicalModalFrame L).open₁ y)) :=
  (canonicalModalFrame L).axiomFK_iff_intermediate_K (canonicalModalFrame_isRefinedFrame L)

/-- If `L` satisfies `(K)`, its canonical modal frame is a K-frame. -/
theorem canonicalModalFrame_isKFrame_of_satisfiesK (hK : SatisfiesK L) :
    (canonicalModalFrame L).IsKFrame :=
  (canonicalModalFrame L).isKFrame_iff.mpr
    ⟨canonicalModalFrame_isRefinedFrame L, canonicalModalFrame_axiomFK_of_satisfiesK L hK⟩

/-- Canonicity of `(K)`: if `L` satisfies `(K)`, its full complex canonical extension
`((L)_+)⁺` satisfies `(K)`. -/
theorem canonicity_K (hK : SatisfiesK L) :
    @SatisfiesK (StableSet (canonicalPolarityFrame L)) _ _
      (canonicalModalFrame L).toImplicativeModalLattice :=
  satisfiesK_of_isKFrame (canonicalModalFrame_isKFrame_of_satisfiesK L hK)

/-- Proposition (Canonicity of the D-Axiom): point inequality `◊ x ≤ ⊟ x` in the canonical frame
when `L` satisfies `(D)`. -/
theorem canonicalPtDia_le_canonicalPtBox₁_of_satisfiesD (hD : SatisfiesD L)
    (x : Order.PFilter L) :
    canonicalPtDia L x ≤ canonicalPtBox₁ L x := by
  intro e he
  obtain ⟨a, hax, hle⟩ := (mem_canonicalPtDia_iff L x e).mp he
  exact (mem_canonicalPtBox₁_iff L x e).mpr
    ⟨a, hax, le_trans ((satisfiesD_iff L).mp hD a) hle⟩

/-- Proposition (Canonicity of the D-Axiom): if `L` satisfies `(D)`, its canonical modal frame is
a D-frame. -/
theorem canonicalModalFrame_isDFrame_of_satisfiesD (hD : SatisfiesD L) :
    (canonicalModalFrame L).IsDFrame := by
  have hr := canonicalModalFrame_isRefinedFrame L
  rw [ModalFrame.isDFrame_iff]
  refine ⟨hr, ((canonicalModalFrame L).axiomFD_iff_ptDia_le_ptBox₁ hr.isPreRefined
    hr.axiomF5).mpr fun x => ?_⟩
  rw [canonicalPolarityFrame_le₁_iff, canonicalModalFrame_ptDia_eq L hr.isPreRefined,
    canonicalModalFrame_ptBox₁_eq L hr.axiomF5]
  exact canonicalPtDia_le_canonicalPtBox₁_of_satisfiesD L hD x

/-- Canonicity of `(D)`: if `L` satisfies `(D)`, its canonical extension satisfies `(D)`. -/
theorem canonicity_D (hD : SatisfiesD L) :
    @SatisfiesD (StableSet (canonicalPolarityFrame L)) _ _
      (canonicalModalFrame L).toImplicativeModalLattice :=
  satisfiesD_of_isDFrame (canonicalModalFrame_isDFrame_of_satisfiesD L hD)

/-- Proposition `T4 prop canonical` (case `T◇`): `◊ x ≤ x` in the canonical frame. -/
theorem canonicalPtDia_le_self_of_satisfiesTDia (h : SatisfiesTDia L) (x : Order.PFilter L) :
    canonicalPtDia L x ≤ x := by
  intro e he
  obtain ⟨a, hax, hle⟩ := (mem_canonicalPtDia_iff L x e).mp he
  exact Order.PFilter.mem_of_le (le_trans ((satisfiesTDia_iff L).mp h a) hle) hax

/-- If `L` satisfies `(T◇)`, then `R_◇` is reflexive in `canonicalModalFrame L`. -/
theorem canonicalModalFrame_refl_rDia_of_satisfiesTDia (h : SatisfiesTDia L) :
    ∀ x : Order.PFilter L, (canonicalModalFrame L).RDia x x := fun x =>
  (canonicalModalFrame_rDia_iff L x x).mpr (canonicalPtDia_le_self_of_satisfiesTDia L h x)

/-- Proposition `T4 prop canonical` (case `S4◇`): `◊ x ≤ ◊ (◊ x)` in the canonical frame. -/
theorem canonicalPtDia_le_ptDia_ptDia_of_satisfiesS4Dia (h : SatisfiesS4Dia L)
    (x : Order.PFilter L) :
    canonicalPtDia L x ≤ canonicalPtDia L (canonicalPtDia L x) := by
  intro e he
  obtain ⟨a, hax, hle⟩ := (mem_canonicalPtDia_iff L x e).mp he
  exact (mem_canonicalPtDia_iff L _ e).mpr
    ⟨ImplicativeModalLattice.dia a, (mem_canonicalPtDia_iff L x _).mpr ⟨a, hax, le_rfl⟩,
     le_trans ((satisfiesS4Dia_iff L).mp h a) hle⟩

/-- If `L` satisfies `(S4◇)`, then `R_◇` is transitive in `canonicalModalFrame L`. -/
theorem canonicalModalFrame_trans_rDia_of_satisfiesS4Dia (h : SatisfiesS4Dia L) :
    ∀ z w x : Order.PFilter L,
      (canonicalModalFrame L).RDia z w → (canonicalModalFrame L).RDia w x →
        (canonicalModalFrame L).RDia z x := by
  have hpre := canonicalModalFrame_isPreRefinedFrame L
  refine ((transitive_diamond (canonicalModalFrame L) hpre).out 3 4).mp fun x => ?_
  rw [canonicalPolarityFrame_le₁_iff, canonicalModalFrame_ptDia_eq L hpre,
    canonicalModalFrame_ptDia_eq L hpre]
  exact canonicalPtDia_le_ptDia_ptDia_of_satisfiesS4Dia L h x

/-- Proposition `T4 prop canonical` (case `T□`): `⊟ y ≤ y` in the canonical frame. -/
theorem canonicalPtBoxDual_le_self_of_satisfiesTBox (h : SatisfiesTBox L) (y : Order.Ideal L) :
    canonicalPtBoxDual L y ≤ y := by
  intro e he
  obtain ⟨a, hay, hle⟩ := (mem_canonicalPtBoxDual_iff L y e).mp he
  exact y.lower (le_trans hle ((satisfiesTBox_iff L).mp h a)) hay

/-- If `L` satisfies `(T□)`, then `R_□` is reflexive in `canonicalModalFrame L`. -/
theorem canonicalModalFrame_refl_rBox_of_satisfiesTBox (h : SatisfiesTBox L) :
    ∀ y : Order.Ideal L, (canonicalModalFrame L).RBox y y := fun y =>
  (canonicalModalFrame_rBox_iff L y y).mpr (canonicalPtBoxDual_le_self_of_satisfiesTBox L h y)

/-- Proposition `T4 prop canonical` (case `S4□`): `⊟ y ≤ ⊟ (⊟ y)` in the canonical frame. -/
theorem canonicalPtBoxDual_le_ptBoxDual_ptBoxDual_of_satisfiesS4Box (h : SatisfiesS4Box L)
    (y : Order.Ideal L) :
    canonicalPtBoxDual L y ≤ canonicalPtBoxDual L (canonicalPtBoxDual L y) := by
  intro e he
  obtain ⟨a, hay, hle⟩ := (mem_canonicalPtBoxDual_iff L y e).mp he
  exact (mem_canonicalPtBoxDual_iff L _ e).mpr
    ⟨ImplicativeModalLattice.box a, (mem_canonicalPtBoxDual_iff L y _).mpr ⟨a, hay, le_rfl⟩,
     le_trans hle ((satisfiesS4Box_iff L).mp h a)⟩

/-- If `L` satisfies `(S4□)`, then `R_□` is transitive in `canonicalModalFrame L`. -/
theorem canonicalModalFrame_trans_rBox_of_satisfiesS4Box (h : SatisfiesS4Box L) :
    ∀ y v w : Order.Ideal L,
      (canonicalModalFrame L).RBox y v → (canonicalModalFrame L).RBox v w →
        (canonicalModalFrame L).RBox y w := by
  have hpre := canonicalModalFrame_isPreRefinedFrame L
  refine ((transitive_box (canonicalModalFrame L) hpre).out 3 4).mp fun y => ?_
  rw [canonicalPolarityFrame_leDual_iff, canonicalModalFrame_ptBoxDual_eq L hpre,
    canonicalModalFrame_ptBoxDual_eq L hpre]
  exact canonicalPtBoxDual_le_ptBoxDual_ptBoxDual_of_satisfiesS4Box L h y

/-- If `L` satisfies `(T□)` and `(T◇)`, its canonical modal frame is a T-frame. -/
theorem canonicalModalFrame_isTFrame_of_satisfiesT (hB : SatisfiesTBox L) (hD : SatisfiesTDia L) :
    (canonicalModalFrame L).IsTFrame :=
  (canonicalModalFrame L).isTFrame_iff.mpr
    ⟨canonicalModalFrame_isPreRefinedFrame L,
      canonicalModalFrame_refl_rBox_of_satisfiesTBox L hB,
      canonicalModalFrame_refl_rDia_of_satisfiesTDia L hD⟩

/-- If `L` satisfies `(S4□)` and `(S4◇)`, its canonical modal frame is an S4-frame. -/
theorem canonicalModalFrame_isS4Frame_of_satisfiesS4
    (hB : SatisfiesS4Box L) (hD : SatisfiesS4Dia L) :
    (canonicalModalFrame L).IsS4Frame :=
  (canonicalModalFrame L).isS4Frame_iff.mpr
    ⟨canonicalModalFrame_isPreRefinedFrame L,
      canonicalModalFrame_trans_rBox_of_satisfiesS4Box L hB,
      canonicalModalFrame_trans_rDia_of_satisfiesS4Dia L hD⟩

/-- Proposition `T4 prop canonical`: for any subset `Δ ⊆ (T□) ∪ (T◇) ∪ (S4□) ∪ (S4◇)`, if `L`
validates `Δ`, then its canonical modal frame validates `Δ`. -/
theorem canonicity_T_S4_subset {Δ : Set (ModalFormula × ModalFormula)}
    (hsub : Δ ⊆ axTBox ∪ axTDia ∪ axS4Box ∪ axS4Dia)
    (hvalid : ∀ s ∈ Δ,
      @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) :
    ∀ s ∈ Δ, ValidSequentInModalFrame (canonicalModalFrame L) s.1 s.2 := by
  have hpre := canonicalModalFrame_isPreRefinedFrame L
  intro s hs
  have hmem := hsub hs
  rcases hmem with ((h | h) | h) | h
  · have hT : SatisfiesTBox L := (valid_axTBox_iff L).mp fun t ht => by
      have hts : t = s := by
        rw [axTBox_def] at ht h
        exact (Set.mem_singleton_iff.mp ht).trans (Set.mem_singleton_iff.mp h).symm
      exact hts ▸ hvalid s hs
    exact (valid_axTBox_iff_refl_rBoxDoublePrime (canonicalModalFrame L)).mpr
      (((reflexive_box (canonicalModalFrame L) hpre).out 4 5).mp
        (canonicalModalFrame_refl_rBox_of_satisfiesTBox L hT)) s h
  · have hT : SatisfiesTDia L := (valid_axTDia_iff L).mp fun t ht => by
      have hts : t = s := by
        rw [axTDia_def] at ht h
        exact (Set.mem_singleton_iff.mp ht).trans (Set.mem_singleton_iff.mp h).symm
      exact hts ▸ hvalid s hs
    exact (valid_axTDia_iff_refl_rDiaDoublePrime (canonicalModalFrame L)).mpr
      (((reflexive_diamond (canonicalModalFrame L) hpre).out 4 5).mp
        (canonicalModalFrame_refl_rDia_of_satisfiesTDia L hT)) s h
  · have h4 : SatisfiesS4Box L := (valid_axS4Box_iff L).mp fun t ht => by
      have hts : t = s := by
        rw [axS4Box_def] at ht h
        exact (Set.mem_singleton_iff.mp ht).trans (Set.mem_singleton_iff.mp h).symm
      exact hts ▸ hvalid s hs
    exact (valid_axS4Box_iff_trans_rBoxDoublePrime (canonicalModalFrame L)).mpr
      (((transitive_box (canonicalModalFrame L) hpre).out 4 5).mp
        (canonicalModalFrame_trans_rBox_of_satisfiesS4Box L h4)) s h
  · have h4 : SatisfiesS4Dia L := (valid_axS4Dia_iff L).mp fun t ht => by
      have hts : t = s := by
        rw [axS4Dia_def] at ht h
        exact (Set.mem_singleton_iff.mp ht).trans (Set.mem_singleton_iff.mp h).symm
      exact hts ▸ hvalid s hs
    exact (valid_axS4Dia_iff_trans_rDiaDoublePrime (canonicalModalFrame L)).mpr
      (((transitive_diamond (canonicalModalFrame L) hpre).out 4 5).mp
        (canonicalModalFrame_trans_rDia_of_satisfiesS4Dia L h4)) s h

/-- Proposition (Canonicity of the B-Axioms): if `L` satisfies `(B)`, then `(FB)` holds in
`canonicalModalFrame L`. -/
theorem canonicalModalFrame_axiomFB_of_satisfiesB (hB : SatisfiesB L) :
    (canonicalModalFrame L).AxiomFB := by
  have hpre := canonicalModalFrame_isPreRefinedFrame L
  have hgc := (satisfiesB_iff_galoisConnection L).mp hB
  rw [(canonicalModalFrame L).axiomFB_iff_upv_ptBoxDual_iff_ptDia hpre]
  intro x y
  rw [canonicalModalFrame_ptBoxDual_eq L hpre, canonicalModalFrame_ptDia_eq L hpre,
    canonicalPolarityFrame_upv_iff, canonicalPolarityFrame_upv_iff]
  constructor
  · rintro ⟨e, hex, hey⟩
    obtain ⟨a, hay, hea⟩ := (mem_canonicalPtBoxDual_iff L y e).mp hey
    exact ⟨a, (mem_canonicalPtDia_iff L x a).mpr ⟨e, hex, (hgc e a).mpr hea⟩, hay⟩
  · rintro ⟨a, hax, hay⟩
    obtain ⟨e, hex, hea⟩ := (mem_canonicalPtDia_iff L x a).mp hax
    exact ⟨e, hex, (mem_canonicalPtBoxDual_iff L y e).mpr ⟨a, hay, (hgc e a).mp hea⟩⟩

/-- If `L` satisfies `(B)`, its canonical modal frame is a B-frame. -/
theorem canonicalModalFrame_isBFrame_of_satisfiesB (hB : SatisfiesB L) :
    (canonicalModalFrame L).IsBFrame :=
  (canonicalModalFrame L).isBFrame_iff.mpr
    ⟨canonicalModalFrame_isPreRefinedFrame L, canonicalModalFrame_axiomFB_of_satisfiesB L hB⟩

/-- Canonicity of `(B)`: if `L` satisfies `(B)`, its canonical extension satisfies `(B)`. -/
theorem canonicity_B (hB : SatisfiesB L) :
    @SatisfiesB (StableSet (canonicalPolarityFrame L)) _ _
      (canonicalModalFrame L).toImplicativeModalLattice :=
  satisfiesB_of_isBFrame (canonicalModalFrame_isBFrame_of_satisfiesB L hB)

/-- Proposition (Canonicity of Axiom S5): point inequalities `⊟ (◊ x) ≤ ◊ x` and
`⊟ x ≤ ◊ (⊟ x)` in the canonical frame when `L` satisfies `(S5)`. -/
theorem canonicalModalFrame_s5_point_ineqs_of_satisfiesS5 (h5 : SatisfiesS5 L)
    (x : Order.PFilter L) :
    canonicalPtBox₁ L (canonicalPtDia L x) ≤ canonicalPtDia L x ∧
      canonicalPtBox₁ L x ≤ canonicalPtDia L (canonicalPtBox₁ L x) := by
  rcases (satisfiesS5_iff L).mp h5 with ⟨h5a, h5b⟩
  constructor
  · intro e he
    obtain ⟨c, hc, hce⟩ := (mem_canonicalPtBox₁_iff L _ e).mp he
    obtain ⟨a, hax, hac⟩ := (mem_canonicalPtDia_iff L x c).mp hc
    exact (mem_canonicalPtDia_iff L x e).mpr
      ⟨a, hax, le_trans (h5a a) (le_trans (ImplicativeModalLattice.box_mono hac) hce)⟩
  · intro e he
    obtain ⟨a, hax, hae⟩ := (mem_canonicalPtBox₁_iff L x e).mp he
    exact (mem_canonicalPtDia_iff L _ e).mpr
      ⟨ImplicativeModalLattice.box a, (mem_canonicalPtBox₁_iff L x _).mpr ⟨a, hax, le_rfl⟩,
       le_trans (h5b a) hae⟩

/-- Proposition (Canonicity of Axiom S5): if `L` satisfies `(S5)`, then `(FS5)` holds in
`canonicalModalFrame L`. -/
theorem canonicalModalFrame_axiomFS5_of_satisfiesS5 (h5 : SatisfiesS5 L) :
    (canonicalModalFrame L).AxiomFS5 (canonicalModalFrame_isRefinedFrame L) := by
  have hr := canonicalModalFrame_isRefinedFrame L
  rw [(canonicalModalFrame L).axiomFS5_iff_point_ineqs hr]
  intro x
  simp only [canonicalPolarityFrame_le₁_iff, canonicalModalFrame_ptBox₁_eq L hr.axiomF5,
    canonicalModalFrame_ptDia_eq L hr.isPreRefined]
  exact canonicalModalFrame_s5_point_ineqs_of_satisfiesS5 L h5 x

/-- If `L` satisfies `(S5)`, its canonical modal frame is an S5-frame. -/
theorem canonicalModalFrame_isS5Frame_of_satisfiesS5 (h5 : SatisfiesS5 L) :
    (canonicalModalFrame L).IsS5Frame :=
  (canonicalModalFrame L).isS5Frame_iff.mpr
    ⟨canonicalModalFrame_isRefinedFrame L, canonicalModalFrame_axiomFS5_of_satisfiesS5 L h5⟩

/-- Canonicity of `(S5)`: if `L` satisfies `(S5)`, its canonical extension satisfies `(S5)`. -/
theorem canonicity_S5 (h5 : SatisfiesS5 L) :
    @SatisfiesS5 (StableSet (canonicalPolarityFrame L)) _ _
      (canonicalModalFrame L).toImplicativeModalLattice :=
  satisfiesS5_of_isS5Frame (canonicalModalFrame_isS5Frame_of_satisfiesS5 L h5)

end CanonicalModalFrame

/-! ### Universe-lifted implicative modal lattices and relational completeness -/

private structure ULiftIML (L : Type 0) : Type u where
  down : L

private instance {L : Type 0} [Lattice L] : Lattice (ULiftIML.{u} L) where
  le a b := a.down ≤ b.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm a b h₁ h₂ := by cases a; cases b; exact congrArg ULiftIML.mk (le_antisymm h₁ h₂)
  sup a b := ⟨a.down ⊔ b.down⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf a b := ⟨a.down ⊓ b.down⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

private instance {L : Type 0} [Lattice L] [BoundedOrder L] : BoundedOrder (ULiftIML.{u} L) where
  top := ⟨⊤⟩
  bot := ⟨⊥⟩
  le_top _ := le_top
  bot_le _ := bot_le

private instance {L : Type 0} [Lattice L] [BoundedOrder L] [ImplicativeModalLattice L] :
    ImplicativeModalLattice (ULiftIML.{u} L) where
  imp a b := ⟨ImplicativeLattice.imp a.down b.down⟩
  imp_sup_left a b c := congrArg ULiftIML.mk (ImplicativeLattice.imp_sup_left a.down b.down c.down)
  imp_inf_right a b c :=
    congrArg ULiftIML.mk (ImplicativeLattice.imp_inf_right a.down b.down c.down)
  bot_imp a := congrArg ULiftIML.mk (ImplicativeLattice.bot_imp a.down)
  imp_top a := congrArg ULiftIML.mk (ImplicativeLattice.imp_top a.down)
  box a := ⟨ImplicativeModalLattice.box a.down⟩
  dia a := ⟨ImplicativeModalLattice.dia a.down⟩
  box_inf a b := congrArg ULiftIML.mk (ImplicativeModalLattice.box_inf a.down b.down)
  box_top := congrArg ULiftIML.mk ImplicativeModalLattice.box_top
  dia_sup a b := congrArg ULiftIML.mk (ImplicativeModalLattice.dia_sup a.down b.down)
  dia_bot := congrArg ULiftIML.mk ImplicativeModalLattice.dia_bot

private theorem ULiftIML.down_sup {L : Type 0} [Lattice L] (a b : ULiftIML.{u} L) :
    (a ⊔ b).down = a.down ⊔ b.down := rfl
private theorem ULiftIML.down_inf {L : Type 0} [Lattice L] (a b : ULiftIML.{u} L) :
    (a ⊓ b).down = a.down ⊓ b.down := rfl
private theorem ULiftIML.down_top {L : Type 0} [Lattice L] [BoundedOrder L] :
    (⊤ : ULiftIML.{u} L).down = ⊤ := rfl
private theorem ULiftIML.down_bot {L : Type 0} [Lattice L] [BoundedOrder L] :
    (⊥ : ULiftIML.{u} L).down = ⊥ := rfl

private theorem eval_uLiftIML_of_nle {L : Type 0} [Lattice L] [BoundedOrder L]
    [inst : NormalLatticeExpansion modalSimType L]
    (v : ℕ → ULiftIML.{u} L) (φ : ModalFormula) :
    (@Formula.eval _ _ _ _ _
      (@ImplicativeModalLattice.toNLE (ULiftIML.{u} L) _ _
        (@instImplicativeModalLatticeULiftIML L _ _
          (NormalLatticeExpansion.toImplicativeModalLattice L)))
      v φ).down = @Formula.eval _ _ _ _ _ inst (fun n => (v n).down) φ := by
  let _ : ImplicativeModalLattice L := NormalLatticeExpansion.toImplicativeModalLattice L
  let _ : NormalLatticeExpansion modalSimType (ULiftIML.{u} L) :=
    ImplicativeModalLattice.toNLE (ULiftIML.{u} L)
  induction φ with
  | var _ => simp
  | top => simp [ULiftIML.down_top]
  | bot => simp [ULiftIML.down_bot]
  | and _ _ ih₁ ih₂ => simp [ULiftIML.down_inf, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ULiftIML.down_sup, ih₁, ih₂]
  | op j args ih =>
    simp only [Formula.eval_op]
    cases j
    · change inst.op .dia (fun _ => (Formula.eval v (args 0)).down) =
        inst.op .dia (fun k => @Formula.eval _ _ _ _ _ inst (fun n => (v n).down) (args k))
      congr 1; funext k; rw [Subsingleton.elim k 0, ih 0]
    · change inst.op .box (fun _ => (Formula.eval v (args 0)).down) =
        inst.op .box (fun k => @Formula.eval _ _ _ _ _ inst (fun n => (v n).down) (args k))
      congr 1; funext k; rw [Subsingleton.elim k 0, ih 0]
    · change inst.op .imp (fun i =>
        if i = 0 then (Formula.eval v (args 0)).down else (Formula.eval v (args 1)).down) =
        inst.op .imp (fun k => @Formula.eval _ _ _ _ _ inst (fun n => (v n).down) (args k))
      congr 1; funext ⟨k, _⟩
      match k with
      | 0 => exact ih 0
      | 1 => exact ih 1

/-- Generic relational completeness via the canonical modal frame of the Lindenbaum–Tarski
algebra: if every implicative modal lattice validating `Γ` has its canonical frame in `P`, then
`Derives modalSimType Γ` is complete with respect to `P`. -/
theorem completeness_modal_of_canonical {Γ : Set (ModalFormula × ModalFormula)}
    {P : ModalFrame.{u} → Prop}
    (hcan : ∀ (L : Type u) [Lattice L] [BoundedOrder L] [ImplicativeModalLattice L],
      (∀ s ∈ Γ, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2) →
        P (canonicalModalFrame L))
    {φ ψ : ModalFormula}
    (h : ∀ F : ModalFrame.{u}, P F → ValidSequentInModalFrame F φ ψ) :
    Derives modalSimType Γ φ ψ := by
  let L₀ := LindenbaumAlg modalSimType Γ
  let _ : ImplicativeModalLattice L₀ := NormalLatticeExpansion.toImplicativeModalLattice L₀
  let L := ULiftIML.{u} L₀
  let _ : NormalLatticeExpansion modalSimType L := ImplicativeModalLattice.toNLE L
  have hΓL : ∀ s ∈ Γ, @ValidSequentInAlg _ _ L _ _ (ImplicativeModalLattice.toNLE L) s.1 s.2 := by
    intro s hs
    rw [validSequentInAlg_iff]; intro v
    change (s.1.eval v).down ≤ (s.2.eval v).down
    rw [eval_uLiftIML_of_nle, eval_uLiftIML_of_nle]
    exact (validSequentInAlg_iff L₀ s.1 s.2).mp (lindenbaumAlg_valid_axiom hs) (fun n => (v n).down)
  let F : ModalFrame.{u} := canonicalModalFrame L
  have hvalid : ValidSequentInModalFrame F φ ψ := h F (hcan L hΓL)
  let vL : ℕ → L := fun n => ⟨lindenbaumVal modalSimType Γ n⟩
  let M : ModalModel F := ⟨fun n => zeta₁ L (vL n)⟩
  have hle : M.interp φ ≤ M.interp ψ :=
    (validSequentInModalModel_iff_le M φ ψ).mp ((validSequentInModalFrame_iff F φ ψ).mp hvalid M)
  rw [eval_canonicalNLEFrame_zeta₁ vL φ, eval_canonicalNLEFrame_zeta₁ vL ψ,
    (zeta₁ L).le_iff_le] at hle
  change (φ.eval vL).down ≤ (ψ.eval vL).down at hle
  rw [eval_uLiftIML_of_nle, eval_uLiftIML_of_nle] at hle
  have hv_eq : (fun n => (vL n).down) = lindenbaumVal modalSimType Γ := rfl
  rwa [hv_eq, eval_lindenbaumVal, eval_lindenbaumVal, LindenbaumAlg.mk_le_mk_iff] at hle

/-- Soundness and completeness of the minimal fusion logic `Λ^→_{□◇}` with respect to all
refined modal frames. -/
theorem sound_and_complete_fusion_refinedFrames (φ ψ : ModalFormula) :
    Derives modalSimType ∅ φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsRefinedFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h F _ => soundness_fusion_modal F h,
   completeness_modal_of_canonical (fun L _ _ _ _ => canonicalModalFrame_isRefinedFrame L)⟩

/-- Soundness and completeness of `K^→_{□◇}` with respect to K-frames. -/
theorem sound_and_complete_K_frames (φ ψ : ModalFormula) :
    Derives modalSimType axK φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsKFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ hK => soundness_K_modal hK h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     canonicalModalFrame_isKFrame_of_satisfiesK L ((valid_axK_iff L).mp hΓ)⟩

/-- Soundness and completeness of `Λ^→_{□◇} + (D)` with respect to D-frames. -/
theorem sound_and_complete_D_frames (φ ψ : ModalFormula) :
    Derives modalSimType axD φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsDFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ hD => soundness_D_modal hD h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     canonicalModalFrame_isDFrame_of_satisfiesD L ((valid_axD_iff L).mp hΓ)⟩

/-- Soundness and completeness of `KD^→_{□◇}` with respect to KD-frames. -/
theorem sound_and_complete_KD_frames (φ ψ : ModalFormula) :
    Derives modalSimType (axK ∪ axD) φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsKDFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ hKD => soundness_KD_modal hKD h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     (canonicalModalFrame L).isKDFrame_iff.mpr
       ⟨canonicalModalFrame_isKFrame_of_satisfiesK L
          ((valid_axK_iff L).mp fun s hs => hΓ s (Or.inl hs)),
        (canonicalModalFrame_isDFrame_of_satisfiesD L
          ((valid_axD_iff L).mp fun s hs => hΓ s (Or.inr hs))).axiomFD⟩⟩

/-- Soundness and completeness of `Λ^→_{□◇} + (T□) + (T◇)` with respect to T-frames. -/
theorem sound_and_complete_T_frames (φ ψ : ModalFormula) :
    Derives modalSimType (axTBox ∪ axTDia) φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsTFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ hT => soundness_T_modal hT h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     canonicalModalFrame_isTFrame_of_satisfiesT L
       ((valid_axTBox_iff L).mp fun s hs => hΓ s (Or.inl hs))
       ((valid_axTDia_iff L).mp fun s hs => hΓ s (Or.inr hs))⟩

/-- Soundness and completeness of `KT^→_{□◇}` with respect to KT-frames. -/
theorem sound_and_complete_KT_frames (φ ψ : ModalFormula) :
    Derives modalSimType (axK ∪ (axTBox ∪ axTDia)) φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsKTFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h F hKT => by
      rcases (F.isKTFrame_iff).mp hKT with ⟨hK, hRB, hRD⟩
      exact soundness_modal_ext F (fun s hs => by
        rcases hs with hs | hs | hs
        · exact valid_axK_of_isKFrame hK s hs
        · exact (valid_axTBox_iff_refl_rBoxDoublePrime F).mpr
            (((reflexive_box F hK.isRefined.isPreRefined).out 4 5).mp hRB) s hs
        · exact (valid_axTDia_iff_refl_rDiaDoublePrime F).mpr
            (((reflexive_diamond F hK.isRefined.isPreRefined).out 4 5).mp hRD) s hs) h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     (canonicalModalFrame L).isKTFrame_iff.mpr
       ⟨canonicalModalFrame_isKFrame_of_satisfiesK L
          ((valid_axK_iff L).mp fun s hs => hΓ s (Or.inl hs)),
        canonicalModalFrame_refl_rBox_of_satisfiesTBox L
          ((valid_axTBox_iff L).mp fun s hs => hΓ s (Or.inr (Or.inl hs))),
        canonicalModalFrame_refl_rDia_of_satisfiesTDia L
          ((valid_axTDia_iff L).mp fun s hs => hΓ s (Or.inr (Or.inr hs)))⟩⟩

/-- Soundness and completeness of `Λ^→_{□◇} + (S4□) + (S4◇)` with respect to S4-frames. -/
theorem sound_and_complete_S4_frames (φ ψ : ModalFormula) :
    Derives modalSimType (axS4Box ∪ axS4Dia) φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsS4Frame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ h4 => soundness_S4_modal h4 h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     canonicalModalFrame_isS4Frame_of_satisfiesS4 L
       ((valid_axS4Box_iff L).mp fun s hs => hΓ s (Or.inl hs))
       ((valid_axS4Dia_iff L).mp fun s hs => hΓ s (Or.inr hs))⟩

/-- Soundness and completeness of `KS4^→_{□◇}` with respect to KS4-frames. -/
theorem sound_and_complete_KS4_frames (φ ψ : ModalFormula) :
    Derives modalSimType (axK ∪ (axS4Box ∪ axS4Dia)) φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsKS4Frame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h F hKS4 => by
      rcases (F.isKS4Frame_iff).mp hKS4 with ⟨hK, hTB, hTD⟩
      exact soundness_modal_ext F (fun s hs => by
        rcases hs with hs | hs | hs
        · exact valid_axK_of_isKFrame hK s hs
        · exact (valid_axS4Box_iff_trans_rBoxDoublePrime F).mpr
            (((transitive_box F hK.isRefined.isPreRefined).out 4 5).mp hTB) s hs
        · exact (valid_axS4Dia_iff_trans_rDiaDoublePrime F).mpr
            (((transitive_diamond F hK.isRefined.isPreRefined).out 4 5).mp hTD) s hs) h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     (canonicalModalFrame L).isKS4Frame_iff.mpr
       ⟨canonicalModalFrame_isKFrame_of_satisfiesK L
          ((valid_axK_iff L).mp fun s hs => hΓ s (Or.inl hs)),
        canonicalModalFrame_trans_rBox_of_satisfiesS4Box L
          ((valid_axS4Box_iff L).mp fun s hs => hΓ s (Or.inr (Or.inl hs))),
        canonicalModalFrame_trans_rDia_of_satisfiesS4Dia L
          ((valid_axS4Dia_iff L).mp fun s hs => hΓ s (Or.inr (Or.inr hs)))⟩⟩

/-- Soundness and completeness of `Λ^→_{□◇} + (B)` with respect to B-frames. -/
theorem sound_and_complete_B_frames (φ ψ : ModalFormula) :
    Derives modalSimType axB φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsBFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ hB => soundness_B_modal hB h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     canonicalModalFrame_isBFrame_of_satisfiesB L ((valid_axB_iff L).mp hΓ)⟩

/-- Soundness and completeness of `KB^→_{□◇}` with respect to KB-frames. -/
theorem sound_and_complete_KB_frames (φ ψ : ModalFormula) :
    Derives modalSimType (axK ∪ axB) φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsKBFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ hKB => soundness_KB_modal hKB h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     (canonicalModalFrame L).isKBFrame_iff.mpr
       ⟨canonicalModalFrame_isKFrame_of_satisfiesK L
          ((valid_axK_iff L).mp fun s hs => hΓ s (Or.inl hs)),
        canonicalModalFrame_axiomFB_of_satisfiesB L
          ((valid_axB_iff L).mp fun s hs => hΓ s (Or.inr hs))⟩⟩

/-- Soundness and completeness of `Λ^→_{□◇} + (S5)` with respect to S5-frames. -/
theorem sound_and_complete_S5_frames (φ ψ : ModalFormula) :
    Derives modalSimType axS5 φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsS5Frame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ h5 => soundness_S5_modal h5 h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     canonicalModalFrame_isS5Frame_of_satisfiesS5 L ((valid_axS5_iff L).mp hΓ)⟩

/-- Soundness and completeness of `KS5^→_{□◇}` with respect to KS5-frames. -/
theorem sound_and_complete_KS5_frames (φ ψ : ModalFormula) :
    Derives modalSimType (axK ∪ axS5) φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsKS5Frame → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h _ hKS5 => soundness_KS5_modal hKS5 h,
   completeness_modal_of_canonical fun L _ _ _ hΓ =>
     (canonicalModalFrame L).isKS5Frame_iff.mpr
       ⟨canonicalModalFrame_isKFrame_of_satisfiesK L
          ((valid_axK_iff L).mp fun s hs => hΓ s (Or.inl hs)),
        canonicalModalFrame_axiomFS5_of_satisfiesS5 L
          ((valid_axS5_iff L).mp fun s hs => hΓ s (Or.inr hs))⟩⟩

/-- Soundness and completeness for any subset `Δ ⊆ (T□) ∪ (T◇) ∪ (S4□) ∪ (S4◇)` with respect to
refined frames validating `Δ`. -/
theorem sound_and_complete_T_S4_subset {Δ : Set (ModalFormula × ModalFormula)}
    (hsub : Δ ⊆ axTBox ∪ axTDia ∪ axS4Box ∪ axS4Dia) (φ ψ : ModalFormula) :
    Derives modalSimType Δ φ ψ ↔
      ∀ F : ModalFrame.{u}, F.IsRefinedFrame →
        (∀ s ∈ Δ, ValidSequentInModalFrame F s.1 s.2) → ValidSequentInModalFrame F φ ψ :=
  ⟨fun h F _ hΔ => soundness_modal_ext F hΔ h,
   fun h => completeness_modal_of_canonical
     (P := fun F => F.IsRefinedFrame ∧ ∀ s ∈ Δ, ValidSequentInModalFrame F s.1 s.2)
     (fun L _ _ _ hΓ =>
       ⟨canonicalModalFrame_isRefinedFrame L, canonicity_T_S4_subset L hsub hΓ⟩)
     (fun F hF => h F hF.1 hF.2)⟩

/-! ### Non-distributive intended-domain joint non-vacuity witness (`M₃`) -/

/-- Joint non-vacuity witness: in every universe `u`, the canonical modal frame of the
non-distributive five-element diamond lattice `M₃` simultaneously satisfies `IsRefinedFrame`,
`IsKFrame`, `IsKDFrame`, `IsKTFrame`, `IsKS4Frame`, `IsKBFrame`, and `IsKS5Frame`, while its
full complex algebra is strictly non-distributive and non-Heyting. -/
theorem exists_nondistrib_joint_modal_frame :
    ∃ F : ModalFrame.{u},
      F.IsRefinedFrame ∧ F.IsKFrame ∧ F.IsKDFrame ∧ F.IsKTFrame ∧
        F.IsKS4Frame ∧ F.IsKBFrame ∧ F.IsKS5Frame ∧
        (¬ ∀ A B C : StableSet F.toPolarityFrame, A ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ (A ⊓ C)) ∧
        ¬ F.IsHeytingFrame := by
  let L := ULiftIML.{u} DiamondM3
  let F : ModalFrame.{u} := canonicalModalFrame L
  have ⟨hK0, hD0, hTB0, hTD0, hB0, h4B0, h4D0, h50⟩ := diamondM3_satisfies_all
  have hK : SatisfiesK L :=
    (satisfiesK_iff L).mpr fun a b => (satisfiesK_iff DiamondM3).mp hK0 a.down b.down
  have hD : SatisfiesD L :=
    (satisfiesD_iff L).mpr fun a => (satisfiesD_iff DiamondM3).mp hD0 a.down
  have hTB : SatisfiesTBox L :=
    (satisfiesTBox_iff L).mpr fun a => (satisfiesTBox_iff DiamondM3).mp hTB0 a.down
  have hTD : SatisfiesTDia L :=
    (satisfiesTDia_iff L).mpr fun a => (satisfiesTDia_iff DiamondM3).mp hTD0 a.down
  have hB : SatisfiesB L :=
    (satisfiesB_iff L).mpr ⟨fun a => ((satisfiesB_iff DiamondM3).mp hB0).1 a.down,
      fun a => ((satisfiesB_iff DiamondM3).mp hB0).2 a.down⟩
  have h4B : SatisfiesS4Box L :=
    (satisfiesS4Box_iff L).mpr fun a => (satisfiesS4Box_iff DiamondM3).mp h4B0 a.down
  have h4D : SatisfiesS4Dia L :=
    (satisfiesS4Dia_iff L).mpr fun a => (satisfiesS4Dia_iff DiamondM3).mp h4D0 a.down
  have h5 : SatisfiesS5 L :=
    (satisfiesS5_iff L).mpr ⟨fun a => ((satisfiesS5_iff DiamondM3).mp h50).1 a.down,
      fun a => ((satisfiesS5_iff DiamondM3).mp h50).2 a.down⟩
  have hRef : F.IsRefinedFrame := canonicalModalFrame_isRefinedFrame L
  have hKF : F.IsKFrame := canonicalModalFrame_isKFrame_of_satisfiesK L hK
  have hDF : F.IsDFrame := canonicalModalFrame_isDFrame_of_satisfiesD L hD
  have hTF : F.IsTFrame := canonicalModalFrame_isTFrame_of_satisfiesT L hTB hTD
  have h4F : F.IsS4Frame := canonicalModalFrame_isS4Frame_of_satisfiesS4 L h4B h4D
  have hBF : F.IsBFrame := canonicalModalFrame_isBFrame_of_satisfiesB L hB
  have h5F : F.IsS5Frame := canonicalModalFrame_isS5Frame_of_satisfiesS5 L h5
  have hNonDist : ¬ ∀ A B C : StableSet F.toPolarityFrame,
      A ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ (A ⊓ C) := by
    intro hdist
    have hle := hdist (zeta₁ L ⟨.a⟩) (zeta₁ L ⟨.b⟩) (zeta₁ L ⟨.c⟩)
    rw [← BoundedLatticeEmb.map_sup, ← BoundedLatticeEmb.map_inf,
      ← BoundedLatticeEmb.map_inf, ← BoundedLatticeEmb.map_inf,
      ← BoundedLatticeEmb.map_sup, (zeta₁ L).le_iff_le] at hle
    exact not_distrib_diamondM3 (le_antisymm hle le_inf_sup)
  have hNonHeyt : ¬ F.IsHeytingFrame := by
    intro hH
    let _ := F.toCompleteHeytingAlgebra hH
    exact hNonDist fun A B C => le_of_eq (inf_sup_left A B C)
  exact ⟨F, hRef, hKF,
    F.isKDFrame_iff.mpr ⟨hKF, hDF.axiomFD⟩,
    F.isKTFrame_iff.mpr ⟨hKF, (F.isTFrame_iff.mp hTF).2.1, (F.isTFrame_iff.mp hTF).2.2⟩,
    F.isKS4Frame_iff.mpr ⟨hKF, (F.isS4Frame_iff.mp h4F).2.1, (F.isS4Frame_iff.mp h4F).2.2⟩,
    F.isKBFrame_iff.mpr ⟨hKF, hBF.axiomFB⟩,
    F.isKS5Frame_iff.mpr ⟨hKF, h5F.axiomFS5⟩,
    hNonDist, hNonHeyt⟩

end Papers.arxiv_2412_15736
