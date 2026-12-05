module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Abreu, Javier Bracho, "Harmonic
   curves and the beauty of Projective Geometry", arXiv:2410.16667 (v1),
   https://arxiv.org/abs/2410.16667. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16667.Polarity2D
public import Papers.arxiv_2410_16667.CircleModels
public import Papers.arxiv_2410_16667.FieldAndQuaternionModels
public import Papers.arxiv_2410_16667.PappusEquipal

/-!
# Hyperbolic Geometry of Harmonic Curves, Conic Sections, and Ground-Field Commutativity

Formalizes the Beltrami–Klein hyperbolic geometry of a harmonic curve, Theorem `thm:HypHar`
($\mathrm{Hyp}(2) \cong \mathrm{Har}(1)$), well-definedness of $\mathrm{Har}(1)$, the
conic-section characterization of the Euclidean unit circle and its perspective projections, and
the equivalence of Pappus' theorem and the Equipal Axiom with commutativity of the ground division
ring (with the real quaternion counterexample) from Abreu and Bracho (`arXiv:2410.16667v1`,
`HarmonicCurves.tex`). All declarations are proved using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_16667

open scoped LinearAlgebra.Projectivization

section HyperbolicLines

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- A line in `π` is a hyperbolic line with respect to `harmonicCurve π Q` if it joins two
distinct points of `harmonicCurve π Q`. -/
def IsHyperbolicLine (π : Plane P L) (Q : Quadrangle π) (q : L) : Prop :=
  ∃ (A B : P) (hAB : A ≠ B),
    A ∈ harmonicCurve π Q ∧ B ∈ harmonicCurve π Q ∧ q = join (L := L) hAB

/-- Definitional unfolding of `IsHyperbolicLine`. -/
lemma isHyperbolicLine_def (π : Plane P L) (Q : Quadrangle π) (q : L) :
    IsHyperbolicLine π Q q = ∃ (A B : P) (hAB : A ≠ B),
      A ∈ harmonicCurve π Q ∧ B ∈ harmonicCurve π Q ∧ q = join (L := L) hAB := by
  unfold IsHyperbolicLine; rfl

/-- Characterization of `IsHyperbolicLine`. -/
@[simp] lemma isHyperbolicLine_iff {π : Plane P L} {Q : Quadrangle π} {q : L} :
    IsHyperbolicLine π Q q ↔ ∃ (A B : P) (hAB : A ≠ B),
      A ∈ harmonicCurve π Q ∧ B ∈ harmonicCurve π Q ∧ q = join (L := L) hAB :=
  (isHyperbolicLine_def π Q q).to_iff

/-- Every hyperbolic line with respect to `harmonicCurve π Q` lies in the plane `π`. -/
lemma IsHyperbolicLine.lineInPlane {π : Plane P L} {Q : Quadrangle π} {q : L}
    (hq : IsHyperbolicLine π Q q) : LineInPlane q π :=
  let ⟨_, _, hAB, hA, hB, hq_eq⟩ := hq
  hq_eq ▸ Plane.join_mem (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB

private lemma planeHarmonicReflection_congr {π : Plane P L} {C₁ C₂ X₁ X₂ : P} {m₁ m₂ : L}
    (hC₁ : C₁ ∈ π) (hm₁ : LineInPlane m₁ π) (hCm₁ : C₁ ∉ m₁)
    (hC₂ : C₂ ∈ π) (hm₂ : LineInPlane m₂ π) (hCm₂ : C₂ ∉ m₂)
    (hC : C₁ = C₂) (hm : m₁ = m₂) (hX : X₁ = X₂) :
    planeHarmonicReflection hC₁ hm₁ hCm₁ X₁ = planeHarmonicReflection hC₂ hm₂ hCm₂ X₂ := by
  subst hC hm hX; rfl

private lemma lineHarmonicReflectionPerm_congr {l : L} {A₁ B₁ A₂ B₂ : P}
    (h₁ : A₁ ≠ B₁) (hA₁ : A₁ ∈ l) (hB₁ : B₁ ∈ l) (h₂ : A₂ ≠ B₂) (hA₂ : A₂ ∈ l) (hB₂ : B₂ ∈ l)
    (hA : A₁ = A₂) (hB : B₁ = B₂) :
    lineHarmonicReflectionPerm h₁ hA₁ hB₁ = lineHarmonicReflectionPerm h₂ hA₂ hB₂ := by
  subst hA hB; rfl

private lemma harmonicGroup2_collinear_iff {π : Plane P L} {g : Equiv.Perm (PlanePoint π)}
    (hg : g ∈ HarmonicGroup2 π) :
    ∀ (p q r : PlanePoint π),
      Collinear (L := L) (g p).1 (g q).1 (g r).1 ↔ Collinear (L := L) p.1 q.1 r.1 := by
  rw [harmonicGroup2_def] at hg
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ (p q r : PlanePoint π),
      Collinear (L := L) (g p).1 (g q).1 (g r).1 ↔ Collinear (L := L) p.1 q.1 r.1)
    ?_ (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ _ hx hy p q r ↦ (hx _ _ _).trans (hy p q r))
    (fun x _ hx p q r ↦ by
      rw [Equiv.Perm.inv_def]
      simpa only [Equiv.apply_symm_apply] using (hx (x.symm p) (x.symm q) (x.symm r)).symm) hg
  rintro _ ⟨C, m, hCπ, hmπ, hCm, rfl⟩ p q r
  simp only [planeHarmonicReflectionPerm_apply]
  refine ⟨fun h ↦ ?_, planeHarmonicReflection_collinear hCπ hmπ hCm p.2 q.2 r.2⟩
  have h' := planeHarmonicReflection_collinear hCπ hmπ hCm
    (planeHarmonicReflection_mem_plane hCπ hmπ hCm p.2)
    (planeHarmonicReflection_mem_plane hCπ hmπ hCm q.2)
    (planeHarmonicReflection_mem_plane hCπ hmπ hCm r.2) h
  rwa [planeHarmonicReflection_involutive, planeHarmonicReflection_involutive,
    planeHarmonicReflection_involutive] at h'

private noncomputable def permCongrMulEquiv {α β : Type*} (e : α ≃ β) :
    Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' f g := by ext b; simp [Equiv.permCongr_apply]

private lemma subgroupMap_permCongr_eq_harmonicGroup1 {p : P → Prop} {l : L}
    (e : {Z : P // p Z} ≃ {X' : P // X' ∈ l})
    (gen : ∀ {A B : P}, A ≠ B → p A → p B → Equiv.Perm {Z : P // p Z})
    (hconj : ∀ {A B : P} (hAB : A ≠ B) (hA : p A) (hB : p B),
      Equiv.permCongr e (gen hAB hA hB) = lineHarmonicReflectionPerm
        (fun h ↦ hAB (congrArg Subtype.val (e.injective (Subtype.ext h))))
        (e ⟨A, hA⟩).2 (e ⟨B, hB⟩).2) :
    Subgroup.map (permCongrMulEquiv e).toMonoidHom
      (Subgroup.closure {g | ∃ (A B : P) (hAB : A ≠ B) (hA : p A) (hB : p B),
        g = gen hAB hA hB}) = HarmonicGroup1 l := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨A, B, hAB, hA, hB, rfl⟩
    change Equiv.permCongr e (gen hAB hA hB) ∈ HarmonicGroup1 l
    rw [hconj hAB hA hB]; exact lineHarmonicReflectionPerm_mem_harmonicGroup1 _ _ _
  · rw [harmonicGroup1_def, Subgroup.closure_le]
    rintro _ ⟨A', B', hA'B', hA', hB', rfl⟩
    let A := e.symm ⟨A', hA'⟩; let B := e.symm ⟨B', hB'⟩
    have hAB : A.1 ≠ B.1 := fun h ↦ hA'B' (by
      simpa only [A, B, Equiv.apply_symm_apply] using
        congrArg (fun Z ↦ (e Z : P)) (Subtype.ext h : A = B))
    refine ⟨gen hAB A.2 B.2, Subgroup.subset_closure ⟨A.1, B.1, hAB, A.2, B.2, rfl⟩, ?_⟩
    change Equiv.permCongr e (gen hAB A.2 B.2) = _
    rw [hconj hAB A.2 B.2]
    exact lineHarmonicReflectionPerm_congr _ _ _ _ _ _
      (congrArg Subtype.val (e.apply_symm_apply ⟨A', hA'⟩))
      (congrArg Subtype.val (e.apply_symm_apply ⟨B', hB'⟩))

end HyperbolicLines

section HyperbolicGeometry

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L] [NonFano P L] [EquipalAxiom P L]

private lemma mem_polarLine2D_comm {π : Plane P L} (Q : Quadrangle π) {X Y : P}
    (hX : X ∈ π) (hY : Y ∈ π) : Y ∈ polarLine2D π Q hX ↔ X ∈ polarLine2D π Q hY := by
  simpa only [harmonicCurvePolarityIso_pointEquiv_apply, Configuration.Dual.ofDual_toDual,
    mem_planeLine_iff] using
    (isPolarity_harmonicCurvePolarityIso π Q).mem_pointEquiv_comm (p := ⟨X, hX⟩) (q := ⟨Y, hY⟩)

private lemma polarLine2D_polarPoint2D {π : Plane P L} (Q : Quadrangle π) {l : L}
    (hl : LineInPlane l π) : polarLine2D π Q (polarPoint2D_mem_plane π Q hl) = l := by
  have h := congrArg (fun m : Configuration.Dual (PlaneLine π) ↦
    (Configuration.Dual.ofDual m : PlaneLine π).1)
    ((isPolarity_harmonicCurvePolarityIso π Q).pointEquiv_lineEquiv ⟨l, hl⟩)
  rw [harmonicCurvePolarityIso_lineEquiv_apply] at h
  change (Configuration.Dual.ofDual ((harmonicCurvePolarityIso π Q).pointEquiv
    ⟨polarPoint2D π Q hl, polarPoint2D_mem_plane π Q hl⟩) : PlaneLine π).1 = l at h
  rwa [harmonicCurvePolarityIso_pointEquiv_apply] at h

private lemma polarPoint2D_polarLine2D {π : Plane P L} (Q : Quadrangle π) {X : P}
    (hX : X ∈ π) : polarPoint2D π Q (polarLine2D_in_plane π Q hX) = X := by
  have h := congrArg (fun p : Configuration.Dual (PlanePoint π) ↦
    (Configuration.Dual.ofDual p : PlanePoint π).1)
    (Configuration.isPolarity_iff.mp (isPolarity_harmonicCurvePolarityIso π Q) ⟨X, hX⟩)
  rw [harmonicCurvePolarityIso_pointEquiv_apply] at h
  change (Configuration.Dual.ofDual ((harmonicCurvePolarityIso π Q).lineEquiv
    ⟨polarLine2D π Q hX, polarLine2D_in_plane π Q hX⟩) : PlanePoint π).1 = X at h
  rwa [harmonicCurvePolarityIso_lineEquiv_apply] at h

private lemma polarLine2D_inj {π : Plane P L} (Q : Quadrangle π) {X Y : P}
    (hX : X ∈ π) (hY : Y ∈ π) (heq : polarLine2D π Q hX = polarLine2D π Q hY) : X = Y := by
  simpa only [polarPoint2D_polarLine2D] using congrArg (fun m : PlaneLine π ↦ polarPoint2D π Q m.2)
    (Subtype.ext heq : (⟨polarLine2D π Q hX, polarLine2D_in_plane π Q hX⟩ : PlaneLine π) =
      ⟨polarLine2D π Q hY, polarLine2D_in_plane π Q hY⟩)

/-- Distinct points in `π` have distinct polar lines with respect to `harmonicCurve π Q`. -/
lemma polarLine2D_ne_of_ne {π : Plane P L} (Q : Quadrangle π) {X Y : P}
    (hX : X ∈ π) (hY : Y ∈ π) (hne : X ≠ Y) : polarLine2D π Q hX ≠ polarLine2D π Q hY :=
  fun h ↦ hne (polarLine2D_inj Q hX hY h)

private lemma eq_of_mem_polarLine2D {π : Plane P L} (Q : Quadrangle π) {A W : P}
    (hA : A ∈ harmonicCurve π Q) (hW : W ∈ harmonicCurve π Q)
    (hWa : W ∈ polarLine2D π Q (harmonicCurve_subset_plane hA)) : W = A := by
  let _ := Plane.projectivePlane π; have hpol := isPolarity_harmonicCurvePolarityIso π Q
  have habs : ∀ {Z : P} (hZ : Z ∈ harmonicCurve π Q), Configuration.IsAbsolutePoint
      (harmonicCurvePolarityIso π Q) ⟨Z, harmonicCurve_subset_plane hZ⟩ := fun {Z} hZ ↦ by
    change ⟨Z, _⟩ ∈ Configuration.Dual.ofDual ((harmonicCurvePolarityIso π Q).pointEquiv ⟨Z, _⟩)
    rw [harmonicCurvePolarityIso_pointEquiv_apply]
    exact (mem_polarLine2D_self_iff π Q (harmonicCurve_subset_plane hZ)).mpr hZ
  have hWa' : ⟨W, harmonicCurve_subset_plane hW⟩ ∈ Configuration.Dual.ofDual
      ((harmonicCurvePolarityIso π Q).pointEquiv ⟨A, harmonicCurve_subset_plane hA⟩) := by
    rw [harmonicCurvePolarityIso_pointEquiv_apply]; exact hWa
  exact congrArg Subtype.val ((hpol.existsUnique_absolutePoint_mem
    (hpol.isAbsoluteLine_pointEquiv_iff.mpr (habs hA))).unique ⟨hWa', habs hW⟩ ⟨habs hA, habs hA⟩)

/-- The pole of the chord joining two distinct points of `harmonicCurve π Q` does not lie on the
chord. -/
lemma polarPoint2D_not_mem_join_of_mem_harmonicCurve {π : Plane P L} (Q : Quadrangle π)
    {A B : P} (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    polarPoint2D π Q (Plane.join_mem (harmonicCurve_subset_plane hA)
      (harmonicCurve_subset_plane hB) hAB) ∉ join (L := L) hAB := fun hmem ↦ by
  have hAπ := harmonicCurve_subset_plane hA; have hBπ := harmonicCurve_subset_plane hB
  let hqπ := Plane.join_mem hAπ hBπ hAB
  let Q₀ := polarPoint2D π Q hqπ; have hQ₀π := polarPoint2D_mem_plane π Q hqπ
  have hpol_Q₀ := polarLine2D_polarPoint2D Q hqπ
  have hQ₀C : Q₀ ∈ harmonicCurve π Q := (mem_polarLine2D_self_iff π Q hQ₀π).mp (hpol_Q₀.symm ▸ hmem)
  exact hAB ((eq_of_mem_polarLine2D Q hA hQ₀C
    ((mem_polarLine2D_comm Q hAπ hQ₀π).mpr (hpol_Q₀.symm ▸ mem_join_left hAB))).symm.trans
    (eq_of_mem_polarLine2D Q hB hQ₀C
      ((mem_polarLine2D_comm Q hBπ hQ₀π).mpr (hpol_Q₀.symm ▸ mem_join_right hAB))))

/-- The pole of a hyperbolic line does not lie on that line. -/
lemma IsHyperbolicLine.polarPoint2D_not_mem {π : Plane P L} {Q : Quadrangle π} {q : L}
    (hq : IsHyperbolicLine π Q q) : polarPoint2D π Q hq.lineInPlane ∉ q := by
  obtain ⟨_, _, hAB, hA, hB, rfl⟩ := hq
  exact polarPoint2D_not_mem_join_of_mem_harmonicCurve Q hAB hA hB

/-- The hyperbolic reflection across the hyperbolic line `A ∨ B` (`A ≠ B` on `harmonicCurve π Q`),
defined as the planar harmonic reflection centered at its pole with mirror `A ∨ B`. -/
noncomputable def hyperbolicReflection {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) : P → P :=
  let hqπ := Plane.join_mem (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB
  planeHarmonicReflection (polarPoint2D_mem_plane π Q hqπ) hqπ
    (polarPoint2D_not_mem_join_of_mem_harmonicCurve Q hAB hA hB)

/-- Definitional unfolding of `hyperbolicReflection`. -/
lemma hyperbolicReflection_def {π : Plane P L} (Q : Quadrangle π) {A B : P} (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    hyperbolicReflection Q hAB hA hB =
      planeHarmonicReflection (polarPoint2D_mem_plane π Q (Plane.join_mem
          (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB))
        (Plane.join_mem (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB)
        (polarPoint2D_not_mem_join_of_mem_harmonicCurve Q hAB hA hB) := by
  unfold hyperbolicReflection; rfl

/-- Every hyperbolic reflection is an involution on `P`. -/
lemma hyperbolicReflection_involutive {π : Plane P L} (Q : Quadrangle π) {A B : P} (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) (X : P) :
    hyperbolicReflection Q hAB hA hB (hyperbolicReflection Q hAB hA hB X) = X := by
  rw [hyperbolicReflection_def]; exact planeHarmonicReflection_involutive _ _ _ X

/-- Every hyperbolic reflection preserves the ambient plane `π`. -/
lemma hyperbolicReflection_mem_plane {π : Plane P L} (Q : Quadrangle π) {A B : P} (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) {X : P} (hX : X ∈ π) :
    hyperbolicReflection Q hAB hA hB X ∈ π := by
  rw [hyperbolicReflection_def]; exact planeHarmonicReflection_mem_plane _ _ _ hX

/-- Every hyperbolic reflection fixes the left endpoint `A` of its axis `A ∨ B`. -/
@[simp] lemma hyperbolicReflection_apply_left {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    hyperbolicReflection Q hAB hA hB A = A := by
  rw [hyperbolicReflection_def]; exact planeHarmonicReflection_of_mem_mirror _ _ _ (mem_join_left _)

/-- Every hyperbolic reflection fixes the right endpoint `B` of its axis `A ∨ B`. -/
@[simp] lemma hyperbolicReflection_apply_right {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    hyperbolicReflection Q hAB hA hB B = B := by
  rw [hyperbolicReflection_def]
  exact planeHarmonicReflection_of_mem_mirror _ _ _ (mem_join_right _)

/-- Swapping the two ideal endpoints `A, B` of a hyperbolic line leaves its reflection unchanged. -/
lemma hyperbolicReflection_symm {π : Plane P L} (Q : Quadrangle π) {A B : P} (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) (X : P) :
    hyperbolicReflection Q hAB.symm hB hA X = hyperbolicReflection Q hAB hA hB X := by
  rw [hyperbolicReflection_def, hyperbolicReflection_def]
  have hq : join (L := L) hAB.symm = join (L := L) hAB := join_comm hAB.symm
  exact planeHarmonicReflection_congr _ _ _ _ _ _
    (congrArg (fun m : PlaneLine π ↦ polarPoint2D π Q m.2)
      (Subtype.ext hq : (⟨_, Plane.join_mem (harmonicCurve_subset_plane hB)
        (harmonicCurve_subset_plane hA) hAB.symm⟩ : PlaneLine π) =
        ⟨_, Plane.join_mem (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB⟩))
    hq rfl

/-- Every hyperbolic reflection leaves `harmonicCurve π Q` invariant. -/
theorem hyperbolicReflection_mem_harmonicCurve_iff {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) {X : P} (hX : X ∈ π) :
    hyperbolicReflection Q hAB hA hB X ∈ harmonicCurve π Q ↔ X ∈ harmonicCurve π Q := by
  let hqπ := Plane.join_mem (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB
  let Q₀ := polarPoint2D π Q hqπ; have hQ₀π := polarPoint2D_mem_plane π Q hqπ
  have hpol := polarLine2D_polarPoint2D Q hqπ
  have hQ₀_not := polarPoint2D_not_mem_join_of_mem_harmonicCurve Q hAB hA hB
  obtain ⟨hQ₀x, hiff⟩ := planeHarmonicReflection_mem_harmonicCurve_iff π Q hQ₀π (fun h ↦ by
    have hm := (mem_polarLine2D_self_iff π Q hQ₀π).mpr h; rw [hpol] at hm; exact hQ₀_not hm)
  rw [hyperbolicReflection_def, planeHarmonicReflection_mirror_congr hQ₀π hqπ hQ₀_not
    (polarLine2D_in_plane π Q hQ₀π) hQ₀x hpol.symm X]
  exact hiff X hX

/-- The hyperbolic reflection across `A ∨ B` as a permutation of `PlanePoint π`. -/
noncomputable def hyperbolicReflectionPerm {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    Equiv.Perm (PlanePoint π) :=
  let hqπ := Plane.join_mem (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB
  planeHarmonicReflectionPerm (polarPoint2D_mem_plane π Q hqπ) hqπ
    (polarPoint2D_not_mem_join_of_mem_harmonicCurve Q hAB hA hB)

/-- Definitional unfolding of `hyperbolicReflectionPerm`. -/
lemma hyperbolicReflectionPerm_def {π : Plane P L} (Q : Quadrangle π) {A B : P} (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    hyperbolicReflectionPerm Q hAB hA hB =
      planeHarmonicReflectionPerm (polarPoint2D_mem_plane π Q (Plane.join_mem
          (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB))
        (Plane.join_mem (harmonicCurve_subset_plane hA) (harmonicCurve_subset_plane hB) hAB)
        (polarPoint2D_not_mem_join_of_mem_harmonicCurve Q hAB hA hB) := by
  unfold hyperbolicReflectionPerm; rfl

/-- Evaluation of `hyperbolicReflectionPerm` on a point of `π`. -/
@[simp] lemma hyperbolicReflectionPerm_apply {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) (X : PlanePoint π) :
    (hyperbolicReflectionPerm Q hAB hA hB X : P) = hyperbolicReflection Q hAB hA hB X.1 := by
  rw [hyperbolicReflectionPerm_def, hyperbolicReflection_def]
  exact planeHarmonicReflectionPerm_apply _ _ _ X

/-- Every hyperbolic reflection permutation belongs to `HarmonicGroup2`. -/
lemma hyperbolicReflectionPerm_mem_harmonicGroup2 {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    hyperbolicReflectionPerm Q hAB hA hB ∈ HarmonicGroup2 π := by
  rw [hyperbolicReflectionPerm_def]; exact planeHarmonicReflectionPerm_mem_harmonicGroup2 _ _ _

/-- The restriction of a hyperbolic reflection across `A ∨ B` to `harmonicCurve π Q`. -/
noncomputable def hyperbolicReflectionOnCurve {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    Equiv.Perm {Z : P // Z ∈ harmonicCurve π Q} :=
  let f : {Z : P // Z ∈ harmonicCurve π Q} → {Z : P // Z ∈ harmonicCurve π Q} := fun Z ↦
    ⟨hyperbolicReflection Q hAB hA hB Z.1,
      (hyperbolicReflection_mem_harmonicCurve_iff Q hAB hA hB (harmonicCurve_subset_plane Z.2)).mpr
        Z.2⟩
  ⟨f, f, fun Z ↦ Subtype.ext (hyperbolicReflection_involutive Q hAB hA hB Z.1),
    fun Z ↦ Subtype.ext (hyperbolicReflection_involutive Q hAB hA hB Z.1)⟩

/-- Definitional unfolding of `hyperbolicReflectionOnCurve`. -/
lemma hyperbolicReflectionOnCurve_def {π : Plane P L} (Q : Quadrangle π) {A B : P} (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    (hyperbolicReflectionOnCurve Q hAB hA hB :
        {Z : P // Z ∈ harmonicCurve π Q} → {Z : P // Z ∈ harmonicCurve π Q}) =
      fun Z ↦ ⟨hyperbolicReflection Q hAB hA hB Z.1,
        (hyperbolicReflection_mem_harmonicCurve_iff Q hAB hA hB
          (harmonicCurve_subset_plane Z.2)).mpr Z.2⟩ := by unfold hyperbolicReflectionOnCurve; rfl

/-- Evaluation of `hyperbolicReflectionOnCurve`. -/
@[simp] lemma hyperbolicReflectionOnCurve_apply {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q)
    (Z : {Z : P // Z ∈ harmonicCurve π Q}) :
    (hyperbolicReflectionOnCurve Q hAB hA hB Z : P) = hyperbolicReflection Q hAB hA hB Z.1 := by
  unfold hyperbolicReflectionOnCurve; rfl

/-- The hyperbolic group generated by all hyperbolic reflections of `harmonicCurve π Q`. -/
noncomputable def HyperbolicGroup (π : Plane P L) (Q : Quadrangle π) :
    Subgroup (Equiv.Perm (PlanePoint π)) :=
  Subgroup.closure {g | ∃ (A B : P) (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q),
    g = hyperbolicReflectionPerm Q hAB hA hB}

/-- Definitional unfolding of `HyperbolicGroup`. -/
lemma hyperbolicGroup_def (π : Plane P L) (Q : Quadrangle π) :
    HyperbolicGroup π Q = Subgroup.closure {g | ∃ (A B : P) (hAB : A ≠ B)
      (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q),
      g = hyperbolicReflectionPerm Q hAB hA hB} := by unfold HyperbolicGroup; rfl

/-- Every hyperbolic reflection permutation belongs to `HyperbolicGroup π Q`. -/
lemma hyperbolicReflectionPerm_mem_hyperbolicGroup {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    hyperbolicReflectionPerm Q hAB hA hB ∈ HyperbolicGroup π Q :=
  Subgroup.subset_closure ⟨A, B, hAB, hA, hB, rfl⟩

/-- The hyperbolic group of a harmonic curve is a subgroup of the planar harmonic group. -/
theorem hyperbolicGroup_le_harmonicGroup2 (π : Plane P L) (Q : Quadrangle π) :
    HyperbolicGroup π Q ≤ HarmonicGroup2 π := by
  rw [hyperbolicGroup_def, Subgroup.closure_le]
  rintro g ⟨A, B, hAB, hA, hB, rfl⟩; exact hyperbolicReflectionPerm_mem_harmonicGroup2 Q hAB hA hB

/-- The hyperbolic group acting on the ideal boundary `harmonicCurve π Q`. -/
noncomputable def HyperbolicGroupOnCurve (π : Plane P L) (Q : Quadrangle π) :
    Subgroup (Equiv.Perm {Z : P // Z ∈ harmonicCurve π Q}) :=
  Subgroup.closure {g | ∃ (A B : P) (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q),
    g = hyperbolicReflectionOnCurve Q hAB hA hB}

/-- Definitional unfolding of `HyperbolicGroupOnCurve`. -/
lemma hyperbolicGroupOnCurve_def (π : Plane P L) (Q : Quadrangle π) :
    HyperbolicGroupOnCurve π Q = Subgroup.closure {g | ∃ (A B : P) (hAB : A ≠ B)
      (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q),
      g = hyperbolicReflectionOnCurve Q hAB hA hB} := by unfold HyperbolicGroupOnCurve; rfl

/-- Every restricted hyperbolic reflection belongs to `HyperbolicGroupOnCurve π Q`. -/
lemma hyperbolicReflectionOnCurve_mem_hyperbolicGroupOnCurve {π : Plane P L} (Q : Quadrangle π)
    {A B : P} (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    hyperbolicReflectionOnCurve Q hAB hA hB ∈ HyperbolicGroupOnCurve π Q :=
  Subgroup.subset_closure ⟨A, B, hAB, hA, hB, rfl⟩

/-- Faithfulness of the planar harmonic group on a harmonic curve: any element of
`HarmonicGroup2 π` fixing every point of `harmonicCurve π Q` is the identity on `π`. -/
theorem eq_one_of_fixes_harmonicCurve {π : Plane P L} (Q : Quadrangle π)
    {g : Equiv.Perm (PlanePoint π)} (hg : g ∈ HarmonicGroup2 π)
    (hfix : ∀ (Z : P) (hZ : Z ∈ harmonicCurve π Q),
      (g ⟨Z, harmonicCurve_subset_plane hZ⟩ : P) = Z) : g = 1 := by
  have hcol := harmonicGroup2_collinear_iff hg
  have hline_fix : ∀ {A Y : P} (hA : A ∈ harmonicCurve π Q) (hY : Y ∈ π) (hYA : Y ≠ A),
      (g ⟨Y, hY⟩ : P) ∈ join (L := L) hYA := fun {A Y} hA hY hYA ↦ by
    have hAπ := harmonicCurve_subset_plane hA
    by_cases htan : join (L := L) hYA = polarLine2D π Q hAπ
    · have hYt : Y ∈ polarLine2D π Q hAπ := htan ▸ mem_join_left hYA
      rw [htan]; by_contra hgY_nt
      have hgY_ne_A : (g ⟨Y, hY⟩ : P) ≠ A :=
        fun h ↦ hYA (congrArg Subtype.val (g.injective (Subtype.ext (h.trans (hfix A hA).symm))))
      let l := join (L := L) hgY_ne_A
      have hl_ne_tan : l ≠ polarLine2D π Q hAπ := fun h ↦ hgY_nt (h ▸ mem_join_left hgY_ne_A)
      obtain ⟨B, ⟨hBC, hBA, hBl⟩, _⟩ := exists_second_point_of_ne_polarLine2D Q hA
        (Plane.join_mem (g ⟨Y, hY⟩).2 hAπ hgY_ne_A) (mem_join_right hgY_ne_A) hl_ne_tan
      obtain ⟨m, hAm, hBm, hYm⟩ := (hcol ⟨A, hAπ⟩ ⟨B, harmonicCurve_subset_plane hBC⟩ ⟨Y, hY⟩).mp
        (by rw [hfix A hA, hfix B hBC]; exact ⟨l, mem_join_right _, hBl, mem_join_left _⟩)
      have hml : m = l := line_eq_of_two_mem hBA.symm hAm hBm (mem_join_right hgY_ne_A) hBl
      exact hl_ne_tan (line_eq_of_two_mem hYA (hml ▸ hYm) (mem_join_right hgY_ne_A) hYt
        ((mem_polarLine2D_self_iff π Q hAπ).mpr hA))
    · obtain ⟨B, ⟨hBC, hBA, hBl⟩, _⟩ := exists_second_point_of_ne_polarLine2D Q hA
        (Plane.join_mem hY hAπ hYA) (mem_join_right hYA) htan
      obtain ⟨m, hAm, hBm, hgYm⟩ := (hcol ⟨A, hAπ⟩ ⟨B, harmonicCurve_subset_plane hBC⟩ ⟨Y, hY⟩).mpr
        ⟨join (L := L) hYA, mem_join_right hYA, hBl, mem_join_left hYA⟩
      exact (line_eq_of_two_mem hBA.symm ((hfix A hA) ▸ hAm) ((hfix B hBC) ▸ hBm)
        (mem_join_right hYA) hBl) ▸ hgYm
  ext ⟨X, hXπ⟩; change (g ⟨X, hXπ⟩ : P) = X
  by_cases hXC : X ∈ harmonicCurve π Q; · exact hfix X hXC
  have hXA : X ≠ Q.vA := fun h ↦ hXC (h ▸ vA_mem_harmonicCurve Q)
  let l₁ := join (L := L) hXA
  have ⟨V, hVC, hV_not⟩ : ∃ V, V ∈ harmonicCurve π Q ∧ V ∉ l₁ := by
    by_cases hC_in : Q.vC ∈ l₁
    · exact ⟨Q.vB, vB_mem_harmonicCurve Q,
        fun hB_in ↦ Q.generalPosition.1 ⟨l₁, mem_join_right hXA, hC_in, hB_in⟩⟩
    · exact ⟨Q.vC, vC_mem_harmonicCurve Q, hC_in⟩
  have hXV : X ≠ V := fun h ↦ hV_not (h ▸ mem_join_left hXA)
  have hl₁₂ : l₁ ≠ join (L := L) hXV := fun h ↦ hV_not (h ▸ mem_join_right hXV)
  exact Configuration.PartialLinear.eq_of_ne_line hl₁₂
    (hline_fix (vA_mem_harmonicCurve Q) hXπ hXA) (mem_join_left hXA)
    (hline_fix hVC hXπ hXV) (mem_join_left hXV)

private lemma hyperbolicGroup_mem_harmonicCurve_iff {π : Plane P L} (Q : Quadrangle π)
    {g : Equiv.Perm (PlanePoint π)} (hg : g ∈ HyperbolicGroup π Q) :
    ∀ p : PlanePoint π, (g p).1 ∈ harmonicCurve π Q ↔ p.1 ∈ harmonicCurve π Q := by
  refine Subgroup.closure_induction
    (p := fun g _ ↦ ∀ p : PlanePoint π, (g p).1 ∈ harmonicCurve π Q ↔ p.1 ∈ harmonicCurve π Q)
    ?_ (fun _ ↦ Iff.rfl) (fun _ _ _ _ hx hy p ↦ (hx _).trans (hy p))
    (fun x _ hx p ↦ by rw [Equiv.Perm.inv_def]; simpa only [Equiv.apply_symm_apply] using
      (hx (x.symm p)).symm) hg
  rintro _ ⟨A, B, hAB, hA, hB, rfl⟩ p
  rw [hyperbolicReflectionPerm_apply]
  exact hyperbolicReflection_mem_harmonicCurve_iff Q hAB hA hB p.2

private noncomputable def restrictHyperbolicToCurve {π : Plane P L} (Q : Quadrangle π) :
    HyperbolicGroup π Q →* Equiv.Perm {Z : P // Z ∈ harmonicCurve π Q} where
  toFun g :=
    { toFun := fun Z ↦ ⟨(g.1 ⟨Z.1, harmonicCurve_subset_plane Z.2⟩).1,
        (hyperbolicGroup_mem_harmonicCurve_iff Q g.2 _).mpr Z.2⟩
      invFun := fun Z ↦ ⟨(g.1.symm ⟨Z.1, harmonicCurve_subset_plane Z.2⟩).1,
        (hyperbolicGroup_mem_harmonicCurve_iff Q (inv_mem g.2) _).mpr Z.2⟩
      left_inv := fun Z ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (g.1.symm_apply_apply ⟨Z.1, _⟩))
      right_inv := fun Z ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (g.1.apply_symm_apply ⟨Z.1, _⟩)) }
  map_one' := by ext Z; rfl
  map_mul' _ _ := by ext Z; rfl

private lemma restrictHyperbolicToCurve_mem {π : Plane P L} (Q : Quadrangle π)
    (g : HyperbolicGroup π Q) : restrictHyperbolicToCurve Q g ∈ HyperbolicGroupOnCurve π Q := by
  obtain ⟨g, hg⟩ := g
  refine Subgroup.closure_induction
    (p := fun g hg ↦ restrictHyperbolicToCurve Q ⟨g, hg⟩ ∈ HyperbolicGroupOnCurve π Q)
    ?_ (one_mem _) (fun _ _ _ _ ↦ mul_mem) (fun _ _ ↦ inv_mem) hg
  rintro _ ⟨A, B, hAB, hA, hB, rfl⟩
  have heq : restrictHyperbolicToCurve Q ⟨hyperbolicReflectionPerm Q hAB hA hB,
      hyperbolicReflectionPerm_mem_hyperbolicGroup Q hAB hA hB⟩ =
      hyperbolicReflectionOnCurve Q hAB hA hB := by
    ext Z; exact hyperbolicReflectionPerm_apply Q hAB hA hB ⟨Z.1, harmonicCurve_subset_plane Z.2⟩
  rw [heq]; exact hyperbolicReflectionOnCurve_mem_hyperbolicGroupOnCurve Q hAB hA hB

/-- Restriction to `harmonicCurve π Q` gives `HyperbolicGroup π Q ≃* HyperbolicGroupOnCurve π Q`. -/
noncomputable def hyperbolicGroup_mulEquiv_onCurve (π : Plane P L) (Q : Quadrangle π) :
    HyperbolicGroup π Q ≃* HyperbolicGroupOnCurve π Q :=
  MulEquiv.ofBijective ((restrictHyperbolicToCurve Q).codRestrict (HyperbolicGroupOnCurve π Q)
      (restrictHyperbolicToCurve_mem Q))
    ⟨fun g₁ g₂ heq ↦ by
      have h2 : restrictHyperbolicToCurve Q g₁ = restrictHyperbolicToCurve Q g₂ :=
        congrArg Subtype.val heq
      have h1 : restrictHyperbolicToCurve Q (g₁ * g₂⁻¹) = 1 := by
        rw [map_mul, map_inv, h2, mul_inv_cancel]
      exact mul_inv_eq_one.mp (Subtype.ext (eq_one_of_fixes_harmonicCurve Q
        (hyperbolicGroup_le_harmonicGroup2 π Q (g₁ * g₂⁻¹).2) (fun Z hZ ↦
          congrArg (fun f : Equiv.Perm {W : P // W ∈ harmonicCurve π Q} ↦ (f ⟨Z, hZ⟩ : P)) h1))),
    fun ⟨h, hh⟩ ↦ Subgroup.closure_induction
      (p := fun h hh ↦ ∃ g : HyperbolicGroup π Q, (restrictHyperbolicToCurve Q).codRestrict
        (HyperbolicGroupOnCurve π Q) (restrictHyperbolicToCurve_mem Q) g = ⟨h, hh⟩)
      (by rintro _ ⟨A, B, hAB, hA, hB, rfl⟩
          refine ⟨⟨hyperbolicReflectionPerm Q hAB hA hB,
            hyperbolicReflectionPerm_mem_hyperbolicGroup Q hAB hA hB⟩, Subtype.ext ?_⟩
          ext Z; exact hyperbolicReflectionPerm_apply Q hAB hA hB ⟨Z.1, _⟩)
      ⟨1, map_one _⟩
      (fun _ _ _ _ ⟨g₁, h1⟩ ⟨g₂, h2⟩ ↦ ⟨g₁ * g₂, by rw [map_mul, h1, h2]; rfl⟩)
      (fun _ _ ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [map_inv, hg]; rfl⟩) hh⟩

/-- Evaluation of `hyperbolicGroup_mulEquiv_onCurve` on a point of `harmonicCurve π Q`. -/
@[simp] lemma hyperbolicGroup_mulEquiv_onCurve_apply (π : Plane P L) (Q : Quadrangle π)
    (g : HyperbolicGroup π Q) (Z : {Z : P // Z ∈ harmonicCurve π Q}) :
    ((hyperbolicGroup_mulEquiv_onCurve π Q g).1 Z : P) =
      (g.1 ⟨Z.1, harmonicCurve_subset_plane Z.2⟩ : P) := by
        unfold hyperbolicGroup_mulEquiv_onCurve; rfl

/-- Two hyperbolic lines `q₁, q₂` are perpendicular if the pole of `q₁` lies on `q₂`. -/
def PerpendicularHyperbolicLines (π : Plane P L) (Q : Quadrangle π) (q₁ q₂ : L) : Prop :=
  ∃ hq₁ : IsHyperbolicLine π Q q₁, IsHyperbolicLine π Q q₂ ∧ polarPoint2D π Q hq₁.lineInPlane ∈ q₂

/-- Definitional unfolding of `PerpendicularHyperbolicLines`. -/
lemma perpendicularHyperbolicLines_def (π : Plane P L) (Q : Quadrangle π) (q₁ q₂ : L) :
    PerpendicularHyperbolicLines π Q q₁ q₂ = ∃ hq₁ : IsHyperbolicLine π Q q₁,
      IsHyperbolicLine π Q q₂ ∧ polarPoint2D π Q hq₁.lineInPlane ∈ q₂ := by
  unfold PerpendicularHyperbolicLines; rfl

/-- Perpendicularity of hyperbolic lines is symmetric. -/
theorem perpendicularHyperbolicLines_symm {π : Plane P L} {Q : Quadrangle π} {q₁ q₂ : L}
    (h : PerpendicularHyperbolicLines π Q q₁ q₂) : PerpendicularHyperbolicLines π Q q₂ q₁ := by
  obtain ⟨hq₁, hq₂, hmem⟩ := h; refine ⟨hq₂, hq₁, ?_⟩
  have h2 := (mem_polarLine2D_comm Q (polarPoint2D_mem_plane π Q hq₂.lineInPlane)
    (polarPoint2D_mem_plane π Q hq₁.lineInPlane)).mp (by rwa [polarLine2D_polarPoint2D])
  rwa [polarLine2D_polarPoint2D] at h2

/-- An inscribed quadrangle generates `harmonicCurve π Q` iff its diagonals are perpendicular. -/
theorem isGeneratingQuadrangle_iff_perpendicular {π : Plane P L} (Q Q' : Quadrangle π)
    (hA : Q'.vA ∈ harmonicCurve π Q) (hC : Q'.vC ∈ harmonicCurve π Q)
    (hB : Q'.vB ∈ harmonicCurve π Q) (hD : Q'.vD ∈ harmonicCurve π Q) :
    harmonicCurve π Q' = harmonicCurve π Q ↔
      PerpendicularHyperbolicLines π Q Q'.diagAB Q'.diagCD := by
  rw [isGeneratingQuadrangle_iff Q Q' hA hC hB hD, perpendicularHyperbolicLines_def]
  exact ⟨fun h ↦ ⟨⟨Q'.vA, Q'.vB, Q'.vA_ne_vB, hA, hB, Q'.diagAB_def⟩,
    ⟨Q'.vC, Q'.vD, Q'.vC_ne_vD, hC, hD, Q'.diagCD_def⟩, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

end HyperbolicGeometry

section TangentialMapAndHypHar

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L] [NonFano P L] [EquipalAxiom P L]

private noncomputable def tangentialMapFun {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) (Z : {Z : P // Z ∈ harmonicCurve π Q}) :
    {X' : P // X' ∈ polarLine2D π Q (harmonicCurve_subset_plane hT)} := by
  classical
  exact
    let hTπ := harmonicCurve_subset_plane hT
    if hZT : Z.1 = T then ⟨T, (mem_polarLine2D_self_iff π Q hTπ).mpr hT⟩
    else ⟨meetPoint (polarLine2D_ne_of_ne Q hTπ (harmonicCurve_subset_plane Z.2) (Ne.symm hZT))
      (Plane.lines_meet (polarLine2D_in_plane π Q hTπ)
        (polarLine2D_in_plane π Q (harmonicCurve_subset_plane Z.2))), meetPoint_mem_left _ _⟩

private noncomputable def tangentialMapInvFun {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q)
    (X' : {X' : P // X' ∈ polarLine2D π Q (harmonicCurve_subset_plane hT)}) :
    {Z : P // Z ∈ harmonicCurve π Q} := by
  classical
  exact
    let hTπ := harmonicCurve_subset_plane hT
    if hX'T : X'.1 = T then ⟨T, hT⟩
    else
      let hX'π : X'.1 ∈ π := polarLine2D_in_plane π Q hTπ X'.1 X'.2
      let hEx := exists_second_point_of_ne_polarLine2D Q hT (polarLine2D_in_plane π Q hX'π)
        ((mem_polarLine2D_comm Q hTπ hX'π).mp X'.2) (polarLine2D_ne_of_ne Q hX'π hTπ hX'T)
      ⟨hEx.choose, hEx.choose_spec.1.1⟩

/-- The tangential map pairing points of `harmonicCurve π Q` bijectively with points of the tangent
line `t` at a chosen point `T ∈ harmonicCurve π Q`: it fixes `T` and sends every `Z ≠ T` to the
intersection of `t` with the tangent line at `Z`. -/
noncomputable def tangentialMap {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) :
    {Z : P // Z ∈ harmonicCurve π Q} ≃
      {X' : P // X' ∈ polarLine2D π Q (harmonicCurve_subset_plane hT)} where
  toFun := tangentialMapFun Q hT
  invFun := tangentialMapInvFun Q hT
  left_inv Z := by
    classical
    unfold tangentialMapFun tangentialMapInvFun
    have hTπ := harmonicCurve_subset_plane hT; have htπ := polarLine2D_in_plane π Q hTπ
    by_cases hZT : Z.1 = T
    · simp only [hZT, ↓reduceDIte]; exact Subtype.ext hZT.symm
    · have hne := polarLine2D_ne_of_ne Q hTπ (harmonicCurve_subset_plane Z.2) (Ne.symm hZT)
      let X' := meetPoint hne (Plane.lines_meet htπ
        (polarLine2D_in_plane π Q (harmonicCurve_subset_plane Z.2)))
      have hX'T : X' ≠ T := fun h ↦ hZT (eq_of_mem_polarLine2D Q Z.2 hT
        (h ▸ meetPoint_mem_right hne _)).symm
      have hX'π : X' ∈ π := htπ X' (meetPoint_mem_left hne _)
      have hEx := exists_second_point_of_ne_polarLine2D Q hT (polarLine2D_in_plane π Q hX'π)
        ((mem_polarLine2D_comm Q hTπ hX'π).mp (meetPoint_mem_left hne _))
        (polarLine2D_ne_of_ne Q hX'π hTπ hX'T)
      have hZx' : Z.1 ∈ polarLine2D π Q hX'π :=
        (mem_polarLine2D_comm Q (harmonicCurve_subset_plane Z.2) hX'π).mp
          (meetPoint_mem_right hne _)
      simp only [hZT, ↓reduceDIte]; change (if h : X' = T then ⟨T, hT⟩ else _) = Z
      simp only [hX'T, ↓reduceDIte]
      exact Subtype.ext (hEx.unique hEx.choose_spec.1 ⟨Z.2, hZT, hZx'⟩)
  right_inv X' := by
    classical
    unfold tangentialMapFun tangentialMapInvFun
    have hTπ := harmonicCurve_subset_plane hT; have htπ := polarLine2D_in_plane π Q hTπ
    by_cases hX'T : X'.1 = T
    · simp only [hX'T, ↓reduceDIte]; exact Subtype.ext hX'T.symm
    · have hX'π : X'.1 ∈ π := htπ X'.1 X'.2
      have hEx := exists_second_point_of_ne_polarLine2D Q hT (polarLine2D_in_plane π Q hX'π)
        ((mem_polarLine2D_comm Q hTπ hX'π).mp X'.2) (polarLine2D_ne_of_ne Q hX'π hTπ hX'T)
      have hZT := hEx.choose_spec.1.2.1; have hZπ := harmonicCurve_subset_plane hEx.choose_spec.1.1
      have hX'z := (mem_polarLine2D_comm Q hX'π hZπ).mp hEx.choose_spec.1.2.2
      simp only [hX'T, ↓reduceDIte]; change (if h : hEx.choose = T then _ else _) = X'
      simp only [hZT, ↓reduceDIte]
      exact Subtype.ext (meetPoint_eq_of_mem (polarLine2D_ne_of_ne Q hTπ hZπ hZT.symm)
        (Plane.lines_meet htπ (polarLine2D_in_plane π Q hZπ)) X'.2 hX'z)

/-- The tangential map at `T` fixes `T`. -/
@[simp] lemma tangentialMap_self {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) : (tangentialMap Q hT ⟨T, hT⟩ : P) = T := by
  change (tangentialMapFun Q hT ⟨T, hT⟩ : P) = T; unfold tangentialMapFun; simp only [↓reduceDIte]

/-- For `Z ≠ T`, the tangential map sends `Z` to the intersection of the tangent at `T` with the
tangent at `Z`. -/
lemma tangentialMap_apply_of_ne {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZT : Z ≠ T) :
    (tangentialMap Q hT ⟨Z, hZ⟩ : P) =
      meetPoint (polarLine2D_ne_of_ne Q (harmonicCurve_subset_plane hT)
        (harmonicCurve_subset_plane hZ) hZT.symm)
        (Plane.lines_meet (polarLine2D_in_plane π Q (harmonicCurve_subset_plane hT))
          (polarLine2D_in_plane π Q (harmonicCurve_subset_plane hZ))) := by
  change (tangentialMapFun Q hT ⟨Z, hZ⟩ : P) = _; unfold tangentialMapFun
  simp only [hZT, ↓reduceDIte]

/-- Definitional characterization of `tangentialMap`. -/
lemma tangentialMap_def {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) (Z : {Z : P // Z ∈ harmonicCurve π Q}) :
    (tangentialMap Q hT Z : P) =
      @dite _ (Z.1 = T) (Classical.propDecidable _) (fun _ ↦ T) (fun hZT ↦
        meetPoint (polarLine2D_ne_of_ne Q (harmonicCurve_subset_plane hT)
          (harmonicCurve_subset_plane Z.2) (Ne.symm hZT))
          (Plane.lines_meet (polarLine2D_in_plane π Q (harmonicCurve_subset_plane hT))
            (polarLine2D_in_plane π Q (harmonicCurve_subset_plane Z.2)))) := by
  by_cases hZT : Z.1 = T
  · rw [dite_eq_left hZT, show Z = ⟨T, hT⟩ from Subtype.ext hZT, tangentialMap_self]
  · rw [dite_eq_right hZT]; exact tangentialMap_apply_of_ne Q hT Z.2 hZT

/-- The inverse of the tangential map at `T` fixes `T`. -/
@[simp] lemma tangentialMap_symm_self {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) :
    ((tangentialMap Q hT).symm
      ⟨T, (mem_polarLine2D_self_iff π Q (harmonicCurve_subset_plane hT)).mpr hT⟩ : P) = T :=
  congrArg Subtype.val ((tangentialMap Q hT).symm_apply_eq.mpr
    (Subtype.ext (tangentialMap_self Q hT) : tangentialMap Q hT ⟨T, hT⟩ = _).symm)

/-- For `X' ∈ t \ {T}`, the inverse tangential map returns the unique second point of
`harmonicCurve π Q` on the polar line of `X'`. -/
lemma tangentialMap_symm_apply_of_ne {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q)
    {X' : P} (hX' : X' ∈ polarLine2D π Q (harmonicCurve_subset_plane hT)) (hX'T : X' ≠ T) :
    let Z := ((tangentialMap Q hT).symm ⟨X', hX'⟩ : P)
    Z ∈ harmonicCurve π Q ∧ Z ≠ T ∧
      Z ∈ polarLine2D π Q (polarLine2D_in_plane π Q (harmonicCurve_subset_plane hT) X' hX') := by
  let Zsub := (tangentialMap Q hT).symm ⟨X', hX'⟩
  have happly : (tangentialMap Q hT Zsub : P) = X' :=
    congrArg Subtype.val ((tangentialMap Q hT).apply_symm_apply ⟨X', hX'⟩)
  have hZT : Zsub.1 ≠ T := fun h ↦ hX'T (by
    rw [show Zsub = ⟨T, hT⟩ from Subtype.ext h, tangentialMap_self] at happly; exact happly.symm)
  have hX'z : X' ∈ polarLine2D π Q (harmonicCurve_subset_plane Zsub.2) := by
    rw [← happly, tangentialMap_apply_of_ne Q hT Zsub.2 hZT]; exact meetPoint_mem_right _ _
  exact ⟨Zsub.2, hZT, (mem_polarLine2D_comm Q (harmonicCurve_subset_plane Zsub.2)
    (polarLine2D_in_plane π Q (harmonicCurve_subset_plane hT) X' hX')).mp hX'z⟩

private lemma tangentialMap_mem_polarLine2D {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) (Z : {Z : P // Z ∈ harmonicCurve π Q}) :
    (tangentialMap Q hT Z : P) ∈ polarLine2D π Q (harmonicCurve_subset_plane Z.2) := by
  by_cases hZT : Z.1 = T
  · rw [show Z = ⟨T, hT⟩ from Subtype.ext hZT, tangentialMap_self]
    exact (mem_polarLine2D_self_iff π Q (harmonicCurve_subset_plane hT)).mpr hT
  · rw [tangentialMap_apply_of_ne Q hT Z.2 hZT]; exact meetPoint_mem_right _ _

private lemma eq_tangentialMap_of_mem {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZT : Z ≠ T)
    {W : P} (hWt : W ∈ polarLine2D π Q (harmonicCurve_subset_plane hT))
    (hWz : W ∈ polarLine2D π Q (harmonicCurve_subset_plane hZ)) :
    W = (tangentialMap Q hT ⟨Z, hZ⟩ : P) := by
  rw [tangentialMap_apply_of_ne Q hT hZ hZT]; exact (meetPoint_eq_of_mem _ _ hWt hWz).symm

private lemma quadrangle_tangents_eq_polarLine2D {π : Plane P L} {Q Q' : Quadrangle π}
    (heq : harmonicCurve π Q' = harmonicCurve π Q)
    {A C₀ B D : P} (hA : A ∈ harmonicCurve π Q) (hC : C₀ ∈ harmonicCurve π Q)
    (hB : B ∈ harmonicCurve π Q) (hD : D ∈ harmonicCurve π Q)
    (hQ'A : Q'.vA = A) (hQ'C : Q'.vC = C₀) (hQ'B : Q'.vB = B) (hQ'D : Q'.vD = D) :
    Q'.tangentA = polarLine2D π Q (harmonicCurve_subset_plane hA) ∧
    Q'.tangentC = polarLine2D π Q (harmonicCurve_subset_plane hC) ∧
    Q'.tangentB = polarLine2D π Q (harmonicCurve_subset_plane hB) ∧
    Q'.tangentD = polarLine2D π Q (harmonicCurve_subset_plane hD) := by
  obtain ⟨_, hpol_eq, _, _⟩ := polarLine2D_eq_of_harmonicCurve_eq heq
  exact ⟨by have h := polarLine2D_of_mem_harmonicCurve Q' (vA_mem_harmonicCurve Q')
            rw [dualityEquiv_vA] at h; rw [← h, hpol_eq Q'.vA Q'.vA_mem]; congr 1,
         by have h := polarLine2D_of_mem_harmonicCurve Q' (vC_mem_harmonicCurve Q')
            rw [dualityEquiv_vC] at h; rw [← h, hpol_eq Q'.vC Q'.vC_mem]; congr 1,
         by have h := polarLine2D_of_mem_harmonicCurve Q' (vB_mem_harmonicCurve Q')
            rw [dualityEquiv_vB] at h; rw [← h, hpol_eq Q'.vB Q'.vB_mem]; congr 1,
         by have h := polarLine2D_of_mem_harmonicCurve Q' (vD_mem_harmonicCurve Q')
            rw [dualityEquiv_vD] at h; rw [← h, hpol_eq Q'.vD Q'.vD_mem]; congr 1⟩

private lemma tangentialMap_conj_case_T_eq_left {π : Plane P L} (Q : Quadrangle π) {A B X : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q)
    (hX : X ∈ harmonicCurve π Q) (hXA : X ≠ A) (hXB : X ≠ B) :
    let A' := tangentialMap Q hA ⟨A, hA⟩; let B' := tangentialMap Q hA ⟨B, hB⟩
    let X' := tangentialMap Q hA ⟨X, hX⟩
    let D' := tangentialMap Q hA (hyperbolicReflectionOnCurve Q hAB hA hB ⟨X, hX⟩)
    IsHarmonicSet (L := L) A'.1 X'.1 B'.1 D'.1 := by
  intro A' B' X' D'
  have hAπ := harmonicCurve_subset_plane hA; have hBπ := harmonicCurve_subset_plane hB
  have hXπ := harmonicCurve_subset_plane hX
  let t := polarLine2D π Q hAπ; have htπ := polarLine2D_in_plane π Q hAπ
  let q := join (L := L) hAB; have hqπ : LineInPlane q π := Plane.join_mem hAπ hBπ hAB
  let Q₀ := polarPoint2D π Q hqπ; have hQ₀π := polarPoint2D_mem_plane π Q hqπ
  have hpol_Q₀ := polarLine2D_polarPoint2D Q hqπ
  have hQ₀_not := polarPoint2D_not_mem_join_of_mem_harmonicCurve Q hAB hA hB
  have hQ₀n : Q₀ ∉ harmonicCurve π Q := fun h ↦ by
    have hm := (mem_polarLine2D_self_iff π Q hQ₀π).mpr h; rw [hpol_Q₀] at hm; exact hQ₀_not hm
  have hQ₀t : Q₀ ∈ t := (mem_polarLine2D_comm Q hAπ hQ₀π).mpr (hpol_Q₀.symm ▸ mem_join_left hAB)
  have hB'_eq : B'.1 = Q₀ := (eq_tangentialMap_of_mem Q hA hB hAB.symm hQ₀t
    ((mem_polarLine2D_comm Q hBπ hQ₀π).mpr (hpol_Q₀.symm ▸ mem_join_right hAB))).symm
  let D := hyperbolicReflection Q hAB hA hB X
  have hDC : D ∈ harmonicCurve π Q :=
    (hyperbolicReflection_mem_harmonicCurve_iff Q hAB hA hB hXπ).mpr hX
  have hDA : D ≠ A := fun h ↦ hXA (by
    have h1 := congrArg (hyperbolicReflection Q hAB hA hB) h
    rwa [hyperbolicReflection_involutive, hyperbolicReflection_apply_left] at h1)
  have hX'_ne_Q₀ : X'.1 ≠ Q₀ := fun h ↦ hXB
    (congrArg Subtype.val ((tangentialMap Q hA).injective (Subtype.ext (h.trans hB'_eq.symm))))
  have hjt : join (L := L) hX'_ne_Q₀ = t := join_eq_of_mem hX'_ne_Q₀ X'.2 hQ₀t
  have hQ₀x : Q₀ ∉ polarLine2D π Q hQ₀π := hpol_Q₀.symm ▸ hQ₀_not
  have hpol_D : polarLine2D π Q (harmonicCurve_subset_plane hDC) =
      planeHarmonicReflectionLine hQ₀π hqπ hQ₀_not (polarLine2D_in_plane π Q hXπ) := by
    have hD_eq : D = planeHarmonicReflection hQ₀π (polarLine2D_in_plane π Q hQ₀π) hQ₀x X := by
      dsimp only [D]; rw [hyperbolicReflection_def]
      exact planeHarmonicReflection_mirror_congr hQ₀π hqπ hQ₀_not _ hQ₀x hpol_Q₀.symm X
    have h2 : polarLine2D π Q (harmonicCurve_subset_plane hDC) =
        polarLine2D π Q (planeHarmonicReflection_mem_plane hQ₀π (polarLine2D_in_plane π Q hQ₀π)
          hQ₀x hXπ) := by congr 1
    rw [h2, polarLine2D_planeHarmonicReflection Q hQ₀π hQ₀n hQ₀x hXπ]
    refine (eq_planeHarmonicReflectionLine_iff hQ₀π hqπ hQ₀_not (polarLine2D_in_plane π Q hXπ)).mpr
      ⟨planeHarmonicReflectionLine_in_plane hQ₀π _ hQ₀x _, fun W hWπ ↦ ?_⟩
    rw [planeHarmonicReflection_mirror_congr hQ₀π hqπ hQ₀_not _ hQ₀x hpol_Q₀.symm W]
    exact (mem_planeHarmonicReflectionLine_iff hQ₀π _ hQ₀x _ hWπ).symm
  have hD'_eq : D'.1 = planeHarmonicReflection hQ₀π hqπ hQ₀_not X'.1 :=
    (eq_tangentialMap_of_mem Q hA hDC hDA
      (show planeHarmonicReflection hQ₀π hqπ hQ₀_not X'.1 ∈ t from
        hjt ▸ planeHarmonicReflection_mem_join hQ₀π hqπ hQ₀_not (htπ X'.1 X'.2) hX'_ne_Q₀)
      (hpol_D ▸ (mem_planeHarmonicReflectionLine_iff hQ₀π hqπ hQ₀_not
        (polarLine2D_in_plane π Q hXπ) (htπ X'.1 X'.2)).mpr
        (tangentialMap_mem_polarLine2D Q hA ⟨X, hX⟩))).symm
  rw [show A'.1 = A from tangentialMap_self Q hA, hB'_eq, hD'_eq]
  exact isHarmonicSet_swap_first_pair.mp (planeHarmonicReflection_isHarmonicSet hQ₀π hqπ hQ₀_not
    (htπ X'.1 X'.2) hX'_ne_Q₀ (hjt.symm ▸ (mem_polarLine2D_self_iff π Q hAπ).mpr hA)
    (mem_join_left hAB))

private lemma tangentialMap_conj_case_X_eq_T {π : Plane P L} (Q : Quadrangle π) {T A B : P}
    (hT : T ∈ harmonicCurve π Q) (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q)
    (hB : B ∈ harmonicCurve π Q) (hTA : T ≠ A) (hTB : T ≠ B) :
    let A' := tangentialMap Q hT ⟨A, hA⟩; let B' := tangentialMap Q hT ⟨B, hB⟩
    let T' := tangentialMap Q hT ⟨T, hT⟩
    let D' := tangentialMap Q hT (hyperbolicReflectionOnCurve Q hAB hA hB ⟨T, hT⟩)
    IsHarmonicSet (L := L) A'.1 T'.1 B'.1 D'.1 := by
  intro A' B' T' D'
  obtain ⟨Q', hQ'A, hQ'C, hQ'B, hQ'D, hQ'hc⟩ :=
    exists_generatingQuadrangle_of_three Q hTA.symm hAB hTB hA hT hB
  have hDC := (hyperbolicReflectionOnCurve Q hAB hA hB ⟨T, hT⟩).2
  have hQ'D_eq : Q'.vD = (hyperbolicReflectionOnCurve Q hAB hA hB ⟨T, hT⟩).1 := by
    rw [hQ'D, hyperbolicReflectionOnCurve_apply, hyperbolicReflection_def]
  obtain ⟨hta, htc, htb, htd⟩ :=
    quadrangle_tangents_eq_polarLine2D hQ'hc hA hT hB hDC hQ'A hQ'C hQ'B hQ'D_eq
  have hDT : (hyperbolicReflectionOnCurve Q hAB hA hB ⟨T, hT⟩).1 ≠ T := by
    rw [← hQ'D_eq, ← hQ'C]; exact Q'.vC_ne_vD.symm
  have hD'_eq : D'.1 = Q'.tangentMeetCD :=
    (eq_tangentialMap_of_mem Q hT hDC hDT (htc ▸ Q'.tangentMeetCD_mem_tangentC)
      (htd ▸ Q'.tangentMeetCD_mem_tangentD)).symm
  have hOA_eq : join (L := L) (fun h : Q'.tangentMeetAB = Q'.vA ↦
      Q'.tangentMeetAB_not_mem_diagAB (h ▸ Q'.vA_mem_diagAB)) = Q'.tangentA :=
    join_eq_of_mem _ Q'.tangentMeetAB_mem_tangentA Q'.vA_mem_tangentA
  have hOB_eq : join (L := L) (fun h : Q'.tangentMeetAB = Q'.vB ↦
      Q'.tangentMeetAB_not_mem_diagAB (h ▸ Q'.vB_mem_diagAB)) = Q'.tangentB :=
    join_eq_of_mem _ Q'.tangentMeetAB_mem_tangentB Q'.vB_mem_tangentB
  have hOcen_eq : join (L := L) (fun h : Q'.tangentMeetAB = Q'.center ↦
      Q'.tangentMeetAB_not_mem_diagAB (h ▸ Q'.center_mem_diagAB)) = Q'.diagCD :=
    join_eq_of_mem _ Q'.tangentMeetAB_mem_diagCD Q'.center_mem_diagCD
  rw [(tangentialMap_self Q hT).trans hQ'C.symm, hD'_eq]
  exact centralProj_preserves_harmonicSet Q'.diagAB_in_plane Q'.tangentC_in_plane
    Q'.tangentMeetAB_mem_plane Q'.tangentMeetAB_not_mem_diagAB Q'.tangentMeetAB_not_mem_tangentC
    Q'.vA_mem_diagAB Q'.center_mem_diagAB Q'.vB_mem_diagAB Q'.tangentMeetCD_mem_diagAB
    (htc.symm ▸ A'.2) Q'.vC_mem_tangentC (htc.symm ▸ B'.2) Q'.tangentMeetCD_mem_tangentC
    (hOA_eq.symm ▸ hta.symm ▸ tangentialMap_mem_polarLine2D Q hT ⟨A, hA⟩)
    (hOcen_eq.symm ▸ Q'.vC_mem_diagCD)
    (hOB_eq.symm ▸ htb.symm ▸ tangentialMap_mem_polarLine2D Q hT ⟨B, hB⟩) (mem_join_right _)
    Q'.isHarmonicSet_tangentMeetCD

/-- Under the tangential map at `T ∈ harmonicCurve π Q`, every hyperbolic reflection across `A ∨ B`
is conjugated to the 1-dimensional harmonic reflection on the tangent line `t` fixing `A'` and
`B'`. -/
theorem tangentialMap_conj_hyperbolicReflection {π : Plane P L} (Q : Quadrangle π) {T : P}
    (hT : T ∈ harmonicCurve π Q) {A B : P} (hAB : A ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    let A' := tangentialMap Q hT ⟨A, hA⟩
    let B' := tangentialMap Q hT ⟨B, hB⟩
    have hA'B' : A'.1 ≠ B'.1 := fun h ↦ hAB (congrArg Subtype.val
      ((tangentialMap Q hT).injective (Subtype.ext h)))
    Equiv.permCongr (tangentialMap Q hT) (hyperbolicReflectionOnCurve Q hAB hA hB) =
      lineHarmonicReflectionPerm hA'B' A'.2 B'.2 := by
  intro A' B' hA'B'; ext X'
  change (tangentialMap Q hT (hyperbolicReflectionOnCurve Q hAB hA hB
    ((tangentialMap Q hT).symm X')) : P) = (lineHarmonicReflectionPerm hA'B' A'.2 B'.2 X' : P)
  rw [lineHarmonicReflectionPerm_apply,
    eq_lineHarmonicReflection_iff hA'B' ((join_eq_of_mem hA'B' A'.2 B'.2).symm ▸ X'.2)]
  let X := (tangentialMap Q hT).symm X'
  rw [((tangentialMap Q hT).apply_symm_apply X').symm]; simp only [Equiv.symm_apply_apply]
  let D := hyperbolicReflectionOnCurve Q hAB hA hB X
  change IsHarmonicSet (L := L) A'.1 (tangentialMap Q hT X).1 B'.1 (tangentialMap Q hT D).1
  by_cases hXA : X.1 = A
  · rw [show X = ⟨A, hA⟩ from Subtype.ext hXA, show D = ⟨A, hA⟩ from Subtype.ext (by
      change hyperbolicReflection Q hAB hA hB X.1 = A; rw [hXA, hyperbolicReflection_apply_left])]
    exact isHarmonicSet_left hA'B'
  by_cases hXB : X.1 = B
  · rw [show X = ⟨B, hB⟩ from Subtype.ext hXB, show D = ⟨B, hB⟩ from Subtype.ext (by
      change hyperbolicReflection Q hAB hA hB X.1 = B; rw [hXB, hyperbolicReflection_apply_right])]
    exact isHarmonicSet_right hA'B'
  by_cases hTA : T = A
  · subst hTA; exact tangentialMap_conj_case_T_eq_left Q hAB hA hB X.2 hXA hXB
  by_cases hTB : T = B
  · subst hTB
    have hsym := tangentialMap_conj_case_T_eq_left Q hAB.symm hB hA X.2 hXB hXA
    rw [show hyperbolicReflectionOnCurve Q hAB.symm hB hA X = D from
      Subtype.ext (hyperbolicReflection_symm Q hAB hA hB X.1)] at hsym
    exact isHarmonicSet_swap_first_pair.mp hsym
  by_cases hXT : X.1 = T
  · have hX_sub : X = ⟨T, hT⟩ := Subtype.ext hXT
    rw [show D = hyperbolicReflectionOnCurve Q hAB hA hB ⟨T, hT⟩ from by
      dsimp only [D]; rw [hX_sub], hX_sub]
    exact tangentialMap_conj_case_X_eq_T Q hT hAB hA hB hTA hTB
  by_cases hDT : D.1 = T
  · have hX_eq : X = hyperbolicReflectionOnCurve Q hAB hA hB ⟨T, hT⟩ := Subtype.ext (by
      have h1 := congrArg (hyperbolicReflection Q hAB hA hB) hDT
      change hyperbolicReflection Q hAB hA hB (hyperbolicReflection Q hAB hA hB X.1) = _ at h1
      rwa [hyperbolicReflection_involutive] at h1)
    rw [hX_eq, show D = ⟨T, hT⟩ from Subtype.ext hDT]
    exact isHarmonicSet_swap_second_pair.mp (tangentialMap_conj_case_X_eq_T Q hT hAB hA hB hTA hTB)
  · obtain ⟨Q'', hQ''A, hQ''C, hQ''B, hQ''D, hQ''hc⟩ :=
      exists_generatingQuadrangle_of_three Q (Ne.symm hXA) hAB hXB hA X.2 hB
    obtain ⟨_, _, _, hbun_eq⟩ := polarLine2D_eq_of_harmonicCurve_eq hQ''hc
    have hD_eq : Q''.vD = D.1 := by
      rw [hQ''D]; change _ = hyperbolicReflection Q hAB hA hB X.1; rw [hyperbolicReflection_def]
    obtain ⟨hta, htc, htb, htd⟩ :=
      quadrangle_tangents_eq_polarLine2D hQ''hc hA X.2 hB D.2 hQ''A hQ''C hQ''B hD_eq
    let t := polarLine2D π Q (harmonicCurve_subset_plane hT)
    have ht_bun : t ∈ harmonicBundle π Q''.tangentQuadrilateral := by
      rw [← mem_tangentBundle_iff, hbun_eq,
        show t = (dualityEquiv π Q ⟨T, hT⟩ : L) from polarLine2D_of_mem_harmonicCurve Q hT]
      exact (dualityEquiv π Q ⟨T, hT⟩).2
    obtain ⟨htπ, ht_cases⟩ := (mem_harmonicBundle_iff).mp ht_bun
    have hneA : t ≠ Q''.tangentQuadrilateral.sA :=
      (Q''.tangentQuadrilateral_sA.trans hta).symm ▸ polarLine2D_ne_of_ne Q _ _ hTA
    have hneC : t ≠ Q''.tangentQuadrilateral.sC :=
      (Q''.tangentQuadrilateral_sC.trans htc).symm ▸ polarLine2D_ne_of_ne Q _ _ (Ne.symm hXT)
    have hneB : t ≠ Q''.tangentQuadrilateral.sB :=
      (Q''.tangentQuadrilateral_sB.trans htb).symm ▸ polarLine2D_ne_of_ne Q _ _ hTB
    have hneD : t ≠ Q''.tangentQuadrilateral.sD :=
      (Q''.tangentQuadrilateral_sD.trans htd).symm ▸ polarLine2D_ne_of_ne Q _ _ (Ne.symm hDT)
    have hharm := ((((ht_cases.resolve_left hneA).resolve_left hneC).resolve_left
      hneB).resolve_left hneD) hneA hneC hneB hneD
    have hm : ∀ {s : L} (hs : LineInPlane s π) {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZT : Z ≠ T)
        (hsp : s = polarLine2D π Q (harmonicCurve_subset_plane hZ)) (hne : t ≠ s),
        meetPoint hne (Plane.lines_meet htπ hs) = (tangentialMap Q hT ⟨Z, hZ⟩ : P) :=
      fun {_} hs {_} hZ hZT hsp hne ↦ eq_tangentialMap_of_mem Q hT hZ hZT (meetPoint_mem_left _ _)
        (hsp ▸ meetPoint_mem_right hne _)
    rwa [hm Q''.tangentQuadrilateral.sA_in_plane hA (Ne.symm hTA)
        (Q''.tangentQuadrilateral_sA.trans hta) hneA,
      hm Q''.tangentQuadrilateral.sC_in_plane X.2 hXT
        (Q''.tangentQuadrilateral_sC.trans htc) hneC,
      hm Q''.tangentQuadrilateral.sB_in_plane hB (Ne.symm hTB)
        (Q''.tangentQuadrilateral_sB.trans htb) hneB,
      hm Q''.tangentQuadrilateral.sD_in_plane D.2 hDT
        (Q''.tangentQuadrilateral_sD.trans htd) hneD] at hharm

/-- The hyperbolic group of any harmonic curve is isomorphic to the one-dimensional harmonic group
of any of its tangent lines (`Hyp(2) ≅ Har(1)`). -/
noncomputable def hyperbolicGroup_mulEquiv_harmonicGroup1 {π : Plane P L} (Q : Quadrangle π)
    {T : P} (hT : T ∈ harmonicCurve π Q) :
    HyperbolicGroup π Q ≃* HarmonicGroup1 (polarLine2D π Q (harmonicCurve_subset_plane hT)) := by
  let e := tangentialMap Q hT; let φ := permCongrMulEquiv e
  have hmap : Subgroup.map φ.toMonoidHom (HyperbolicGroupOnCurve π Q) =
      HarmonicGroup1 (polarLine2D π Q (harmonicCurve_subset_plane hT)) := by
    rw [hyperbolicGroupOnCurve_def]
    exact subgroupMap_permCongr_eq_harmonicGroup1 e (fun hAB hA hB ↦
      hyperbolicReflectionOnCurve Q hAB hA hB) (fun hAB hA hB ↦
        tangentialMap_conj_hyperbolicReflection Q hT hAB hA hB)
  exact (hyperbolicGroup_mulEquiv_onCurve π Q).trans
    ((MulEquiv.subgroupMap φ (HyperbolicGroupOnCurve π Q)).trans (MulEquiv.subgroupCongr hmap))

end TangentialMapAndHypHar

section HarmonicGroup1WellDefined

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private noncomputable def centralProjFun {π : Plane P L} {l₁ l₂ : L}
    (hl₁ : LineInPlane l₁ π) (hl₂ : LineInPlane l₂ π)
    {O : P} (hOπ : O ∈ π) (hOl₁ : O ∉ l₁) (hOl₂ : O ∉ l₂)
    (X : {X : P // X ∈ l₁}) : {Y : P // Y ∈ l₂} :=
  let hOX : O ≠ X.1 := fun h ↦ hOl₁ (h ▸ X.2)
  have hjl₂ : join (L := L) hOX ≠ l₂ := fun h ↦ hOl₂ (h ▸ mem_join_left hOX)
  ⟨meetPoint hjl₂ (Plane.lines_meet (Plane.join_mem hOπ (hl₁ X.1 X.2) hOX) hl₂),
    meetPoint_mem_right hjl₂ _⟩

private lemma centralProjFun_inv {π : Plane P L} {l₁ l₂ : L}
    (hl₁ : LineInPlane l₁ π) (hl₂ : LineInPlane l₂ π)
    {O : P} (hOπ : O ∈ π) (hOl₁ : O ∉ l₁) (hOl₂ : O ∉ l₂) (X : {X : P // X ∈ l₁}) :
    centralProjFun hl₂ hl₁ hOπ hOl₂ hOl₁ (centralProjFun hl₁ hl₂ hOπ hOl₁ hOl₂ X) = X := by
  refine Subtype.ext ?_; unfold centralProjFun; dsimp only
  have hOX : O ≠ X.1 := fun h ↦ hOl₁ (h ▸ X.2)
  have hjl₂ : join (L := L) hOX ≠ l₂ := fun h ↦ hOl₂ (h ▸ mem_join_left hOX)
  let Y := meetPoint hjl₂ (Plane.lines_meet (Plane.join_mem hOπ (hl₁ X.1 X.2) hOX) hl₂)
  have hOY : O ≠ Y := fun h ↦ hOl₂ (h ▸ meetPoint_mem_right hjl₂ _)
  have hjl₁ : join (L := L) hOY ≠ l₁ := fun h ↦ hOl₁ (h ▸ mem_join_left hOY)
  have hjeq := join_eq_of_mem hOY (mem_join_left hOX) (meetPoint_mem_left hjl₂ _)
  exact meetPoint_eq_of_mem hjl₁
    (Plane.lines_meet (Plane.join_mem hOπ (hl₂ Y (meetPoint_mem_right hjl₂ _)) hOY) hl₁)
    (by rw [hjeq]; exact mem_join_right hOX) X.2

private noncomputable def centralProjEquiv {π : Plane P L} {l₁ l₂ : L}
    (hl₁ : LineInPlane l₁ π) (hl₂ : LineInPlane l₂ π)
    {O : P} (hOπ : O ∈ π) (hOl₁ : O ∉ l₁) (hOl₂ : O ∉ l₂) :
    {X : P // X ∈ l₁} ≃ {Y : P // Y ∈ l₂} :=
  ⟨centralProjFun hl₁ hl₂ hOπ hOl₁ hOl₂, centralProjFun hl₂ hl₁ hOπ hOl₂ hOl₁,
    centralProjFun_inv hl₁ hl₂ hOπ hOl₁ hOl₂, centralProjFun_inv hl₂ hl₁ hOπ hOl₂ hOl₁⟩

private lemma centralProjEquiv_mem_join {π : Plane P L} {l₁ l₂ : L}
    (hl₁ : LineInPlane l₁ π) (hl₂ : LineInPlane l₂ π)
    {O : P} (hOπ : O ∈ π) (hOl₁ : O ∉ l₁) (hOl₂ : O ∉ l₂) (X : {X : P // X ∈ l₁}) :
    (centralProjEquiv hl₁ hl₂ hOπ hOl₁ hOl₂ X : P) ∈
      join (L := L) (fun h : O = X.1 ↦ hOl₁ (h ▸ X.2)) := by
  change (centralProjFun hl₁ hl₂ hOπ hOl₁ hOl₂ X : P) ∈ _
  unfold centralProjFun; dsimp only; exact meetPoint_mem_left _ _

private lemma centralProjEquiv_conj_reflection {π : Plane P L} {l₁ l₂ : L}
    (hl₁ : LineInPlane l₁ π) (hl₂ : LineInPlane l₂ π)
    {O : P} (hOπ : O ∈ π) (hOl₁ : O ∉ l₁) (hOl₂ : O ∉ l₂)
    {A B : P} (hAB : A ≠ B) (hA : A ∈ l₁) (hB : B ∈ l₁) :
    let e := centralProjEquiv hl₁ hl₂ hOπ hOl₁ hOl₂
    let A' := e ⟨A, hA⟩; let B' := e ⟨B, hB⟩
    have hA'B' : A'.1 ≠ B'.1 := fun h ↦ hAB (congrArg Subtype.val (e.injective (Subtype.ext h)))
    Equiv.permCongr e (lineHarmonicReflectionPerm hAB hA hB) =
      lineHarmonicReflectionPerm hA'B' A'.2 B'.2 := by
  intro e A' B' hA'B'; ext Y
  change (e (lineHarmonicReflectionPerm hAB hA hB (e.symm Y)) : P) =
    (lineHarmonicReflectionPerm hA'B' A'.2 B'.2 Y : P)
  rw [lineHarmonicReflectionPerm_apply,
    eq_lineHarmonicReflection_iff hA'B' ((join_eq_of_mem hA'B' A'.2 B'.2).symm ▸ Y.2)]
  let X := e.symm Y; rw [(e.apply_symm_apply Y).symm]; simp only [Equiv.symm_apply_apply]
  let D := lineHarmonicReflectionPerm hAB hA hB X
  exact centralProj_preserves_harmonicSet hl₁ hl₂ hOπ hOl₁ hOl₂
    hA X.2 hB D.2 A'.2 (e X).2 B'.2 (e D).2
    (centralProjEquiv_mem_join hl₁ hl₂ hOπ hOl₁ hOl₂ ⟨A, hA⟩)
    (centralProjEquiv_mem_join hl₁ hl₂ hOπ hOl₁ hOl₂ X)
    (centralProjEquiv_mem_join hl₁ hl₂ hOπ hOl₁ hOl₂ ⟨B, hB⟩)
    (centralProjEquiv_mem_join hl₁ hl₂ hOπ hOl₁ hOl₂ D)
    (by simpa only [D, lineHarmonicReflectionPerm_apply] using
      isHarmonicSet_lineHarmonicReflection hAB ((join_eq_of_mem hAB hA hB).symm ▸ X.2))

private noncomputable def harmonicGroup1_mulEquiv_of_linesMeet {l₁ l₂ : L}
    (hm : LinesMeet (P := P) l₁ l₂) : HarmonicGroup1 l₁ ≃* HarmonicGroup1 l₂ := by
  classical
  by_cases heq : l₁ = l₂
  · subst heq; exact MulEquiv.refl _
  · let π := planeOfIntersectingLines heq hm
    have hl₁ := left_lineInPlane_planeOfIntersectingLines heq hm
    have hl₂ := right_lineInPlane_planeOfIntersectingLines heq hm
    have hE₁ := exists_point_on_line_ne (P := P) l₁ (meetPoint heq hm)
    have hE₂ := exists_point_on_line_ne (P := P) l₂ (meetPoint heq hm)
    let A₁ := hE₁.choose; have hA₁l₁ : A₁ ∈ l₁ := hE₁.choose_spec.1
    have hA₁M : A₁ ≠ meetPoint heq hm := hE₁.choose_spec.2
    let A₂ := hE₂.choose; have hA₂l₂ : A₂ ∈ l₂ := hE₂.choose_spec.1
    have hA₂M : A₂ ≠ meetPoint heq hm := hE₂.choose_spec.2
    have hA₁A₂ : A₁ ≠ A₂ := fun h ↦
      hA₁M ((eq_meetPoint_iff heq hm).mpr ⟨hA₁l₁, by rw [h]; exact hA₂l₂⟩)
    have hE₃ := exists_third_point_on_line (P := P) (join (L := L) hA₁A₂) A₁ A₂
    let O := hE₃.choose; have hO_line : O ∈ join (L := L) hA₁A₂ := hE₃.choose_spec.1
    have hOπ : O ∈ π := Plane.join_mem (hl₁ A₁ hA₁l₁) (hl₂ A₂ hA₂l₂) hA₁A₂ O hO_line
    have hOl₁ : O ∉ l₁ := fun h ↦ hA₂M ((eq_meetPoint_iff heq hm).mpr
      ⟨(line_eq_of_two_mem hE₃.choose_spec.2.1 hO_line (mem_join_left hA₁A₂) h hA₁l₁) ▸
        mem_join_right hA₁A₂, hA₂l₂⟩)
    have hOl₂ : O ∉ l₂ := fun h ↦ hA₁M ((eq_meetPoint_iff heq hm).mpr
      ⟨hA₁l₁, (line_eq_of_two_mem hE₃.choose_spec.2.2 hO_line (mem_join_right hA₁A₂) h hA₂l₂) ▸
        mem_join_left hA₁A₂⟩)
    let e := centralProjEquiv hl₁ hl₂ hOπ hOl₁ hOl₂; let φ := permCongrMulEquiv e
    have hmap : Subgroup.map φ.toMonoidHom (HarmonicGroup1 l₁) = HarmonicGroup1 l₂ := by
      rw [harmonicGroup1_def]
      exact subgroupMap_permCongr_eq_harmonicGroup1 e (fun hAB hA hB ↦
        lineHarmonicReflectionPerm hAB hA hB) (fun hAB hA hB ↦
          centralProjEquiv_conj_reflection hl₁ hl₂ hOπ hOl₁ hOl₂ hAB hA hB)
    exact (MulEquiv.subgroupMap φ (HarmonicGroup1 l₁)).trans (MulEquiv.subgroupCongr hmap)

/-- The one-dimensional harmonic group `HarmonicGroup1 l` is independent of the choice of line
`l` in 3-dimensional projective space up to group isomorphism. -/
noncomputable def harmonicGroup1_mulEquiv (l₁ l₂ : L) :
    HarmonicGroup1 l₁ ≃* HarmonicGroup1 l₂ := by
  classical
  by_cases hm : LinesMeet (P := P) l₁ l₂
  · exact harmonicGroup1_mulEquiv_of_linesMeet hm
  · have hA₁ := ProjectiveSpace.three_points_on_line (P := P) l₁
    have hA₂ := ProjectiveSpace.three_points_on_line (P := P) l₂
    have hA₁_mem : hA₁.choose ∈ l₁ := hA₁.choose_spec.choose_spec.choose_spec.2.2.2.1
    have hA₂_mem : hA₂.choose ∈ l₂ := hA₂.choose_spec.choose_spec.choose_spec.2.2.2.1
    have hA₁A₂ : hA₁.choose ≠ hA₂.choose := fun h ↦ hm ⟨hA₁.choose, hA₁_mem, h ▸ hA₂_mem⟩
    exact (harmonicGroup1_mulEquiv_of_linesMeet ⟨hA₁.choose, hA₁_mem, mem_join_left hA₁A₂⟩).trans
      (harmonicGroup1_mulEquiv_of_linesMeet ⟨hA₂.choose, mem_join_right hA₁A₂, hA₂_mem⟩)

end HarmonicGroup1WellDefined

section CircleAndConicSections

/-- Every point of the projective unit circle lies in the coordinate plane `coordPlane ℝ`. -/
lemma unitCircleSet_subset_coordPlane {Z : ProjPoint ℝ} (hZ : Z ∈ unitCircleSet) :
    Z ∈ coordPlane ℝ := by
  obtain ⟨x, y, z, hv4, rfl, _⟩ := hZ
  have hv3 : (![x, y, z] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ hv4 (by
    ext i; fin_cases i <;> [exact congr_fun h0 0; exact congr_fun h0 1; exact congr_fun h0 2; rfl])
  have heq : Projectivization.mk ℝ ![x, y, z, 0] hv4 =
      coordPlanePoint (Projectivization.mk ℝ ![x, y, z] hv3) := by
    simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
  rw [heq]; exact coordPlanePoint_mem_coordPlane _

/-- The projective unit circle in `coordPlane ℝ` coincides with the harmonic curve generated by
its inscribed square `unitCircleQuadrangle`. -/
theorem unitCircleSet_eq_harmonicCurve :
    unitCircleSet = harmonicCurve (coordPlane ℝ) unitCircleQuadrangle := by
  ext Z; rw [mem_harmonicCurve_iff]
  simp only [unitCircleQuadrangle_vA, unitCircleQuadrangle_vC, unitCircleQuadrangle_vB,
    unitCircleQuadrangle_vD]
  refine ⟨fun hZ ↦ ⟨unitCircleSet_subset_coordPlane hZ, ?_⟩, ?_⟩
  · by_cases hZA : Z = unitCircleVA; · exact Or.inl hZA
    by_cases hZC : Z = unitCircleVC; · exact Or.inr (Or.inl hZC)
    by_cases hZB : Z = unitCircleVB; · exact Or.inr (Or.inr (Or.inl hZB))
    by_cases hZD : Z = unitCircleVD; · exact Or.inr (Or.inr (Or.inr (Or.inl hZD)))
    exact Or.inr (Or.inr (Or.inr (Or.inr fun h1 h2 h3 h4 ↦
      (unitCircle_is_harmonic_pencil_locus (unitCircleSet_subset_coordPlane hZ) h1 h2 h3 h4).mp
        hZ)))
  · rintro ⟨hZπ, rfl | rfl | rfl | rfl | hp⟩
    · exact unitCircleVA_mem_unitCircleSet
    · exact unitCircleVC_mem_unitCircleSet
    · exact unitCircleVB_mem_unitCircleSet
    · exact unitCircleVD_mem_unitCircleSet
    · by_cases hZA : Z = unitCircleVA; · exact hZA ▸ unitCircleVA_mem_unitCircleSet
      by_cases hZC : Z = unitCircleVC; · exact hZC ▸ unitCircleVC_mem_unitCircleSet
      by_cases hZB : Z = unitCircleVB; · exact hZB ▸ unitCircleVB_mem_unitCircleSet
      by_cases hZD : Z = unitCircleVD; · exact hZD ▸ unitCircleVD_mem_unitCircleSet
      exact (unitCircle_is_harmonic_pencil_locus hZπ hZA hZC hZB hZD).mpr (hp hZA hZC hZB hZD)

/-- A Euclidean point `p ∈ ℝ²` maps into the harmonic curve of the inscribed square iff `p` lies
on the unit circle `Metric.sphere 0 1`. -/
theorem affinePlaneEmbed_mem_harmonicCurve_iff (p : EuclideanSpace ℝ (Fin 2)) :
    affinePlaneEmbed p ∈ harmonicCurve (coordPlane ℝ) unitCircleQuadrangle ↔
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [← unitCircleSet_eq_harmonicCurve]; exact affinePlaneEmbed_mem_unitCircleSet_iff p

/-- Every perspective projection of the projective unit circle from a center `O ∉ coordPlane ℝ`
onto another plane `π` (`O ∉ π`) is a harmonic curve (a classical conic section). -/
theorem perspImage_unitCircle_is_harmonicCurve {π : Plane (ProjPoint ℝ) (ProjLine ℝ)}
    {O : ProjPoint ℝ} (hO₁ : O ∉ coordPlane ℝ) (hO₂ : O ∉ π) :
    {Z' : ProjPoint ℝ | ∃ (Z : ProjPoint ℝ) (hZ : Z ∈ unitCircleSet),
      Z' = perspPoint hO₁ hO₂ (unitCircleSet_subset_coordPlane hZ)} =
      harmonicCurve π (perspQuadrangle hO₁ hO₂ unitCircleQuadrangle) := by
  rw [← perspPoint_image_harmonicCurve hO₁ hO₂ unitCircleQuadrangle]
  ext Z'; exact ⟨fun ⟨Z, hZ, h⟩ ↦ ⟨Z, unitCircleSet_eq_harmonicCurve ▸ hZ, h⟩,
    fun ⟨Z, hZ, h⟩ ↦ ⟨Z, unitCircleSet_eq_harmonicCurve.symm ▸ hZ, h⟩⟩

end CircleAndConicSections

section GroundFieldCommutativity

/-- In any 3-dimensional projective space, `PappusHolds` and `PappusAxiom` are equivalent. -/
theorem pappusHolds_iff_pappusAxiom {P L : Type*} [Membership P L] [ProjectiveSpace3D P L] :
    PappusHolds P L ↔ PappusAxiom P L := by
  constructor
  · intro hp
    refine ⟨fun {π a₀ b₀} ha₀ hb₀ hab₀ {B₁ B₂ B₃ A₁ A₂ A₃} hB₁ hB₁O hB₂ hB₂O hB₃ hB₃O hB₁₂ hB₁₃ hB₂₃
        hA₁ hA₁O hA₂ hA₂O hA₃ hA₃O hA₁₂ hA₁₃ hA₂₃ ↦ ?_⟩
    have hnb : ∀ {B : P}, B ∈ a₀ → B ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀) → B ∉ b₀ :=
      fun hBa hBO hBb ↦ hBO ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr ⟨hBa, hBb⟩)
    have hna : ∀ {A : P}, A ∈ b₀ → A ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀) → A ∉ a₀ :=
      fun hAb hAO hAa ↦ hAO ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr ⟨hAa, hAb⟩)
    exact hp π a₀ b₀ ha₀ hb₀ hab₀ B₁ B₂ B₃ A₁ A₂ A₃ hB₁ hB₂ hB₃ (hnb hB₁ hB₁O) (hnb hB₂ hB₂O)
      (hnb hB₃ hB₃O) hB₁₂ hB₁₃ hB₂₃ hA₁ hA₂ hA₃ (hna hA₁ hA₁O) (hna hA₂ hA₂O) (hna hA₃ hA₃O) hA₁₂
      hA₁₃ hA₂₃ (mem_join_left _) (mem_join_right _) (mem_join_left _) (mem_join_right _)
      (mem_join_left _) (mem_join_right _) (mem_join_left _) (mem_join_right _) (mem_join_left _)
      (mem_join_right _) (mem_join_left _) (mem_join_right _) _ _ _
      (pappusPoint_mem_left _ _ _ _ _ _ _ _ _ _ _) (pappusPoint_mem_right _ _ _ _ _ _ _ _ _ _ _)
      (pappusPoint_mem_left _ _ _ _ _ _ _ _ _ _ _) (pappusPoint_mem_right _ _ _ _ _ _ _ _ _ _ _)
      (pappusPoint_mem_left _ _ _ _ _ _ _ _ _ _ _) (pappusPoint_mem_right _ _ _ _ _ _ _ _ _ _ _)
  · intro hp π a₀ b₀ ha₀ hb₀ hab₀ B₁ B₂ B₃ A₁ A₂ A₃ hB₁ hB₂ hB₃ hB₁nb hB₂nb hB₃nb hB₁₂ hB₁₃ hB₂₃
      hA₁ hA₂ hA₃ hA₁na hA₂na hA₃na hA₁₂ hA₁₃ hA₂₃ _ _ _ _ _ _ hA₂_23 hB₃_23 hA₃_32 hB₂_32 hA₃_31
      hB₁_31 hA₁_13 hB₃_13 hA₁_12 hB₂_12 hA₂_21 hB₁_21 P₁ P₂ P₃ hP₁_23 hP₁_32 hP₂_31 hP₂_13
      hP₃_12 hP₃_21
    have hBO : ∀ {B : P}, B ∉ b₀ → B ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀) :=
      fun hBnb h ↦ hBnb (h ▸ meetPoint_mem_right hab₀ _)
    have hAO : ∀ {A : P}, A ∉ a₀ → A ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀) :=
      fun hAna h ↦ hAna (h ▸ meetPoint_mem_left hab₀ _)
    have hP_eq : ∀ {Ai Aj Bi Bj Qpt : P}
        (hAi : Ai ∈ b₀) (hAiO : Ai ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
        (hAj : Aj ∈ b₀) (hAjO : Aj ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
        (hAij : Ai ≠ Aj) (hBi : Bi ∈ a₀) (hBj : Bj ∈ a₀)
        (hBjO : Bj ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) {m₁ m₂ : L},
        Ai ∈ m₁ → Bj ∈ m₁ → Aj ∈ m₂ → Bi ∈ m₂ → Qpt ∈ m₁ → Qpt ∈ m₂ →
        Qpt = pappusPoint ha₀ hb₀ hab₀ hAi hAiO hAj hAjO hAij hBi hBj hBjO := by
      intro Ai Aj Bi Bj Qpt hAi hAiO hAj hAjO hAij hBi hBj hBjO m₁ m₂ h1 h2 h3 h4 hQ1 hQ2
      have hm₁ : pappusSide ha₀ hb₀ hab₀ hAi hAiO hBj = m₁ :=
        join_eq_of_mem (pappus_point_ne ha₀ hb₀ hab₀ hAi hAiO hBj) h1 h2
      have hm₂ : pappusSide ha₀ hb₀ hab₀ hAj hAjO hBi = m₂ :=
        join_eq_of_mem (pappus_point_ne ha₀ hb₀ hab₀ hAj hAjO hBi) h3 h4
      exact (meetPoint_eq_of_mem (pappusSide_ne ha₀ hb₀ hab₀ hAi hAiO hAj hAjO hAij hBi hBj hBjO)
        _ (hm₁.symm ▸ hQ1) (hm₂.symm ▸ hQ2)).symm
    rw [hP_eq hA₂ (hAO hA₂na) hA₃ (hAO hA₃na) hA₂₃ hB₂ hB₃ (hBO hB₃nb) hA₂_23 hB₃_23 hA₃_32 hB₂_32
        hP₁_23 hP₁_32,
      hP_eq hA₃ (hAO hA₃na) hA₁ (hAO hA₁na) (Ne.symm hA₁₃) hB₃ hB₁ (hBO hB₁nb) hA₃_31 hB₁_31
        hA₁_13 hB₃_13 hP₂_31 hP₂_13,
      hP_eq hA₁ (hAO hA₁na) hA₂ (hAO hA₂na) hA₁₂ hB₁ hB₂ (hBO hB₂nb) hA₁_12 hB₂_12 hA₂_21 hB₁_21
        hP₃_12 hP₃_21]
    exact hp.pappus ha₀ hb₀ hab₀ hB₁ (hBO hB₁nb) hB₂ (hBO hB₂nb) hB₃ (hBO hB₃nb) hB₁₂ hB₁₃ hB₂₃
      hA₁ (hAO hA₁na) hA₂ (hAO hA₂na) hA₃ (hAO hA₃na) hA₁₂ hA₁₃ hA₂₃

private lemma coordPlanePoint_mk_ne_of_coord {D : Type*} [DivisionRing D] {v₁ v₂ : Fin 3 → D}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (i j : Fin 3) (hi₁ : v₁ i = 1) (hi₂ : v₂ i = 1)
    (hj : v₁ j ≠ v₂ j) :
    coordPlanePoint (Projectivization.mk D v₁ hv₁) ≠
      coordPlanePoint (Projectivization.mk D v₂ hv₂) := fun h ↦ by
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff' D v₁ v₂ hv₁ hv₂).mp (coordPlanePoint_injective D h)
  have hci : c = 1 := by simpa [hi₁, hi₂] using congr_fun hc i
  exact hj (by simpa [hci] using (congr_fun hc j).symm)

private lemma projMk_mem_join_of_linComb {D : Type*} [DivisionRing D] {x y z : Fin 4 → D}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : Projectivization.mk D x hx ≠ Projectivization.mk D y hy) (a b : D)
    (hvec : z = a • x + b • y) : Projectivization.mk D z hz ∈ join (L := ProjLine D) hxy := by
  rw [join_eq_projLineOfPoints hxy, mem_projLineOfPoints_iff,
    ← Projectivization.Subspace.mem_submodule_iff _ hz, Projectivization.submodule_joinLine,
    Projectivization.submodule_mk, Projectivization.submodule_mk, hvec]
  exact Submodule.add_mem_sup
    (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩) (Submodule.mem_span_singleton.mpr ⟨b, rfl⟩)

private lemma projMk_not_mem_join_of_coord_zero {D : Type*} [DivisionRing D] {x y z : Fin 4 → D}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : Projectivization.mk D x hx ≠ Projectivization.mk D y hy) (k : Fin 4)
    (hxk : x k = 0) (hyk : y k = 0) (hzk : z k ≠ 0) :
    Projectivization.mk D z hz ∉ join (L := ProjLine D) hxy := fun hmem ↦ by
  rw [join_eq_projLineOfPoints hxy, mem_projLineOfPoints_iff,
    ← Projectivization.Subspace.mem_submodule_iff _ hz, Projectivization.submodule_joinLine,
    Projectivization.submodule_mk, Projectivization.submodule_mk] at hmem
  obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hk := congr_fun heq k; simp [hxk, hyk] at hk; exact hzk hk.symm

private lemma coordPappus_comm_of_pappusHolds {D : Type*} [DivisionRing D]
    (hpappus : PappusHolds (ProjPoint D) (ProjLine D)) (a b : D) : a * b = b * a := by
  by_cases ha0 : a = 0; · simp [ha0]
  by_cases ha1 : a = 1; · simp [ha1]
  by_cases hb0 : b = 0; · simp [hb0]
  by_cases hb1 : b = 1; · simp [hb1]
  let B₁ := coordPlanePoint (pappusB₁ D); let B₂ := coordPlanePoint (pappusB₂ D)
  let B₃ := coordPlanePoint (pappusB₃ a); let A₁ := coordPlanePoint (pappusA₁ D)
  let A₂ := coordPlanePoint (pappusA₂ D); let A₃ := coordPlanePoint (pappusA₃ b)
  have hB₁₂ : B₁ ≠ B₂ := coordPlanePoint_mk_ne_of_coord _ _ 0 2 rfl rfl zero_ne_one
  have hB₁₃ : B₁ ≠ B₃ := coordPlanePoint_mk_ne_of_coord _ _ 0 2 rfl rfl (Ne.symm ha0)
  have hB₂₃ : B₂ ≠ B₃ := coordPlanePoint_mk_ne_of_coord _ _ 0 2 rfl rfl (Ne.symm ha1)
  have hA₁₂ : A₁ ≠ A₂ := coordPlanePoint_mk_ne_of_coord _ _ 1 2 rfl rfl zero_ne_one
  have hA₁₃ : A₁ ≠ A₃ := coordPlanePoint_mk_ne_of_coord _ _ 1 2 rfl rfl (Ne.symm hb0)
  have hA₂₃ : A₂ ≠ A₃ := coordPlanePoint_mk_ne_of_coord _ _ 1 2 rfl rfl (Ne.symm hb1)
  let a₀ := join (L := ProjLine D) hB₁₂; let b₀ := join (L := ProjLine D) hA₁₂
  have hB₃_a₀ : B₃ ∈ a₀ :=
    projMk_mem_join_of_linComb _ _ _ hB₁₂ (1 - a) a (by funext k; fin_cases k <;> simp)
  have hA₃_b₀ : A₃ ∈ b₀ :=
    projMk_mem_join_of_linComb _ _ _ hA₁₂ (1 - b) b (by funext k; fin_cases k <;> simp)
  have hB₁_nb₀ : B₁ ∉ b₀ := projMk_not_mem_join_of_coord_zero _ _ _ hA₁₂ 0 rfl rfl one_ne_zero
  have hB₂_nb₀ : B₂ ∉ b₀ := projMk_not_mem_join_of_coord_zero _ _ _ hA₁₂ 0 rfl rfl one_ne_zero
  have hB₃_nb₀ : B₃ ∉ b₀ := projMk_not_mem_join_of_coord_zero _ _ _ hA₁₂ 0 rfl rfl one_ne_zero
  have hA₁_na₀ : A₁ ∉ a₀ := projMk_not_mem_join_of_coord_zero _ _ _ hB₁₂ 1 rfl rfl one_ne_zero
  have hA₂_na₀ : A₂ ∉ a₀ := projMk_not_mem_join_of_coord_zero _ _ _ hB₁₂ 1 rfl rfl one_ne_zero
  have hA₃_na₀ : A₃ ∉ a₀ := projMk_not_mem_join_of_coord_zero _ _ _ hB₁₂ 1 rfl rfl one_ne_zero
  have hA₂B₃ : A₂ ≠ B₃ := fun h ↦ hB₃_nb₀ (h ▸ mem_join_right hA₁₂)
  have hA₃B₂ : A₃ ≠ B₂ := fun h ↦ hB₂_nb₀ (h ▸ hA₃_b₀)
  have hA₃B₁ : A₃ ≠ B₁ := fun h ↦ hB₁_nb₀ (h ▸ hA₃_b₀)
  have hA₁B₃ : A₁ ≠ B₃ := fun h ↦ hB₃_nb₀ (h ▸ mem_join_left hA₁₂)
  have hA₁B₂ : A₁ ≠ B₂ := fun h ↦ hB₂_nb₀ (h ▸ mem_join_left hA₁₂)
  have hA₂B₁ : A₂ ≠ B₁ := fun h ↦ hB₁_nb₀ (h ▸ mem_join_right hA₁₂)
  exact (coordPappus_collinear_iff_comm hb0 ha1 hb1).mp
    (hpappus (coordPlane D) a₀ b₀
      (Plane.join_mem (coordPlanePoint_mem_coordPlane _) (coordPlanePoint_mem_coordPlane _) hB₁₂)
      (Plane.join_mem (coordPlanePoint_mem_coordPlane _) (coordPlanePoint_mem_coordPlane _) hA₁₂)
      (fun h ↦ hB₁_nb₀ (h ▸ mem_join_left hB₁₂)) B₁ B₂ B₃ A₁ A₂ A₃
      (mem_join_left hB₁₂) (mem_join_right hB₁₂) hB₃_a₀ hB₁_nb₀ hB₂_nb₀ hB₃_nb₀ hB₁₂ hB₁₃ hB₂₃
      (mem_join_left hA₁₂) (mem_join_right hA₁₂) hA₃_b₀ hA₁_na₀ hA₂_na₀ hA₃_na₀ hA₁₂ hA₁₃ hA₂₃
      (mem_join_left hA₂B₃) (mem_join_right hA₂B₃) (mem_join_left hA₃B₂) (mem_join_right hA₃B₂)
      (mem_join_left hA₃B₁) (mem_join_right hA₃B₁) (mem_join_left hA₁B₃) (mem_join_right hA₁B₃)
      (mem_join_left hA₁B₂) (mem_join_right hA₁B₂) (mem_join_left hA₂B₁) (mem_join_right hA₂B₁)
      (coordPlanePoint (pappusP₁ a b)) (coordPlanePoint (pappusP₂ a b))
      (coordPlanePoint (pappusP₃ D))
      (coordPlanePoint_mem_join_of_mem_joinLine hA₂B₃ (pappusP₁_mem_joinLines hb1).1)
      (coordPlanePoint_mem_join_of_mem_joinLine hA₃B₂ (pappusP₁_mem_joinLines hb1).2)
      (coordPlanePoint_mem_join_of_mem_joinLine hA₃B₁ (pappusP₂_mem_joinLines hb0).1)
      (coordPlanePoint_mem_join_of_mem_joinLine hA₁B₃ (pappusP₂_mem_joinLines hb0).2)
      (coordPlanePoint_mem_join_of_mem_joinLine hA₁B₂ (pappusP₃_mem_joinLines D).1)
      (coordPlanePoint_mem_join_of_mem_joinLine hA₂B₁ (pappusP₃_mem_joinLines D).2))

/-- Over a division ring `D`, Pappus' Theorem holds in `(ProjPoint D, ProjLine D)` iff `D` is
commutative. -/
theorem pappusHolds_projSpace_iff_comm {D : Type*} [DivisionRing D] :
    PappusHolds (ProjPoint D) (ProjLine D) ↔ ∀ a b : D, a * b = b * a :=
  ⟨coordPappus_comm_of_pappusHolds, fun hcomm ↦
    @projSpace_pappus_of_field D { (inferInstance : DivisionRing D) with mul_comm := hcomm }⟩

/-- Over a division ring `D`, `PappusAxiom` holds in `(ProjPoint D, ProjLine D)` iff `D` is
commutative. -/
theorem pappusAxiom_projSpace_iff_comm {D : Type*} [DivisionRing D] :
    PappusAxiom (ProjPoint D) (ProjLine D) ↔ ∀ a b : D, a * b = b * a :=
  pappusHolds_iff_pappusAxiom.symm.trans pappusHolds_projSpace_iff_comm

/-- Over a division ring `D`, `EquipalAxiom` holds in `(ProjPoint D, ProjLine D)` iff `D` is
commutative. -/
theorem equipalAxiom_projSpace_iff_comm {D : Type*} [DivisionRing D] :
    EquipalAxiom (ProjPoint D) (ProjLine D) ↔ ∀ a b : D, a * b = b * a :=
  equipal_iff_pappus.trans pappusAxiom_projSpace_iff_comm

private lemma exists_vec_not_mem_span_two_div {D : Type*} [DivisionRing D] (u w : Fin 4 → D) :
    ∃ e : Fin 4 → D, e ∉ Submodule.span D ({u, w} : Set (Fin 4 → D)) := by
  classical
  by_contra hall; push Not at hall
  have hle : Module.finrank D (Submodule.span D ({u, w} : Set (Fin 4 → D))) ≤
      ({u, w} : Set (Fin 4 → D)).toFinset.card := finrank_span_le_card _
  have hcard : ({u, w} : Set (Fin 4 → D)).toFinset.card ≤ 2 := by
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le u {w}).trans (by simp)
  rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at hle; omega

private lemma linearIndependent_three_div {D : Type*} [DivisionRing D] {u w e : Fin 4 → D}
    (huw : ∀ a b : D, a • u + b • w = 0 → a = 0 ∧ b = 0)
    (he : e ∉ Submodule.span D ({u, w} : Set (Fin 4 → D))) :
    ∀ a b c : D, a • u + b • w + c • e = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun a b c hlin ↦ by
  have hc : c = 0 := by
    by_contra hc0
    have h1 : c • e = (-a) • u + (-b) • w := by
      have hsub : c • e = (a • u + b • w + c • e) - (a • u + b • w) := by abel
      rwa [hlin, zero_sub, neg_add, ← neg_smul, ← neg_smul] at hsub
    have he_eq : e = (-c⁻¹ * a) • u + (-c⁻¹ * b) • w := by
      rw [← inv_smul_smul₀ hc0 e, h1, smul_add, smul_smul, smul_smul, mul_neg, mul_neg, neg_mul,
        neg_mul]
    exact he (he_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  rw [hc, zero_smul, add_zero] at hlin; obtain ⟨ha, hb⟩ := huw a b hlin; exact ⟨ha, hb, hc⟩

private lemma not_collinear_triple_div {D : Type*} [DivisionRing D] {u w e : Fin 4 → D}
    (hlin3 : ∀ a b c : D, a • u + b • w + c • e = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : D}
    (hv₁ : a₁ • u + b₁ • w + c₁ • e ≠ 0) (hv₂ : a₂ • u + b₂ • w + c₂ • e ≠ 0)
    (hv₃ : a₃ • u + b₃ • w + c₃ • e ≠ 0)
    (h12 : ∀ t : D, a₁ = t * a₂ → b₁ = t * b₂ → c₁ = t * c₂ → False)
    (h123 : ∀ s t : D,
      a₃ = s * a₁ + t * a₂ → b₃ = s * b₁ + t * b₂ → c₃ = s * c₁ + t * c₂ → False) :
    ¬ Collinear (L := ProjLine D) (Projectivization.mk D (a₁ • u + b₁ • w + c₁ • e) hv₁)
      (Projectivization.mk D (a₂ • u + b₂ • w + c₂ • e) hv₂)
      (Projectivization.mk D (a₃ • u + b₃ • w + c₃ • e) hv₃) := by
  rintro ⟨L, hL₁, hL₂, hL₃⟩
  let P₁ := Projectivization.mk D (a₁ • u + b₁ • w + c₁ • e) hv₁
  let P₂ := Projectivization.mk D (a₂ • u + b₂ • w + c₂ • e) hv₂
  by_cases hP₁₂ : P₁ = P₂
  · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' D _ _ hv₁ hv₂).mp hP₁₂
    obtain ⟨ha, hb, hc⟩ := hlin3 (a₁ - t * a₂) (b₁ - t * b₂) (c₁ - t * c₂) (by
      rw [sub_smul, sub_smul, sub_smul, ← smul_smul, ← smul_smul, ← smul_smul]
      have hsub := sub_eq_zero.mpr ht.symm; rw [smul_add, smul_add] at hsub
      rw [show a₁ • u - t • a₂ • u + (b₁ • w - t • b₂ • w) + (c₁ • e - t • c₂ • e) =
        (a₁ • u + b₁ • w + c₁ • e) - (t • a₂ • u + t • b₂ • w + t • c₂ • e) by abel, hsub])
    exact h12 t (sub_eq_zero.mp ha) (sub_eq_zero.mp hb) (sub_eq_zero.mp hc)
  · rw [projLine_unique_of_mem hP₁₂ hL₁ hL₂, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hv₃, Projectivization.submodule_joinLine,
      Projectivization.submodule_mk, Projectivization.submodule_mk] at hL₃
    obtain ⟨_, hvl, _, hvr, hsum⟩ := Submodule.mem_sup.mp hL₃
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hvl
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hvr
    obtain ⟨ha, hb, hc⟩ := hlin3 (s * a₁ + t * a₂ - a₃) (s * b₁ + t * b₂ - b₃)
      (s * c₁ + t * c₂ - c₃) (by
        rw [sub_smul, sub_smul, sub_smul, add_smul, add_smul, add_smul, ← smul_smul, ← smul_smul,
          ← smul_smul, ← smul_smul, ← smul_smul, ← smul_smul]
        have hsub := sub_eq_zero.mpr hsum; rw [smul_add, smul_add, smul_add, smul_add] at hsub
        rw [show s • a₁ • u + t • a₂ • u - a₃ • u + (s • b₁ • w + t • b₂ • w - b₃ • w) +
          (s • c₁ • e + t • c₂ • e - c₃ • e) =
          (s • a₁ • u + s • b₁ • w + s • c₁ • e + (t • a₂ • u + t • b₂ • w + t • c₂ • e)) -
          (a₃ • u + b₃ • w + c₃ • e) by abel, hsub])
    exact h123 s t (sub_eq_zero.mp ha).symm (sub_eq_zero.mp hb).symm (sub_eq_zero.mp hc).symm

private lemma isHarmonicSet_mk_add_sub_div {D : Type*} [DivisionRing D] {u w : Fin 4 → D}
    (hlin : ∀ a b : D, a • u + b • w = 0 → a = 0 ∧ b = 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (huw₁ : u + w ≠ 0) (huw₂ : u - w ≠ 0) :
    IsHarmonicSet (L := ProjLine D) (Projectivization.mk D u hu)
      (Projectivization.mk D (u + w) huw₁) (Projectivization.mk D w hw)
      (Projectivization.mk D (u - w) huw₂) := by
  let A := Projectivization.mk D u hu; let C := Projectivization.mk D (u + w) huw₁
  let B := Projectivization.mk D w hw; let Dpt := Projectivization.mk D (u - w) huw₂
  have hne : ∀ {x y : Fin 4 → D} (hx : x ≠ 0) (hy : y ≠ 0),
      (∀ c : D, c • y = x → False) → Projectivization.mk D x hx ≠ Projectivization.mk D y hy :=
    fun hx hy h heq ↦ let ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ hx hy).mp heq; h c hc
  have hAB : A ≠ B := hne hu hw fun c hc ↦ one_ne_zero (hlin 1 (-c) (by
    rw [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero]; exact hc.symm)).1
  have hCA : C ≠ A := hne huw₁ hu fun c hc ↦ one_ne_zero (hlin (1 - c) 1 (by
    rw [sub_smul, one_smul, one_smul, sub_add_eq_add_sub, sub_eq_zero]; exact hc.symm)).2
  have hCB : C ≠ B := hne huw₁ hw fun c hc ↦ one_ne_zero (hlin 1 (1 - c) (by
    rw [sub_smul, one_smul, one_smul, ← add_sub_assoc, sub_eq_zero]; exact hc.symm)).1
  have hDA : Dpt ≠ A := hne huw₂ hu fun c hc ↦ neg_ne_zero.mpr one_ne_zero (hlin (1 - c) (-1) (by
    rw [sub_smul, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_right_comm, sub_eq_zero]
    exact hc.symm)).2
  have hDB : Dpt ≠ B := hne huw₂ hw fun c hc ↦ one_ne_zero (hlin 1 (-1 - c) (by
    rw [sub_smul, one_smul, neg_one_smul,
      show u + (-w - c • w) = (u - w) - c • w by abel, sub_eq_zero]; exact hc.symm)).1
  have hC_mem : C ∈ join (L := ProjLine D) hAB :=
    projMk_mem_join_of_linComb hu hw huw₁ hAB 1 1 (by simp)
  have hD_mem : Dpt ∈ join (L := ProjLine D) hAB :=
    projMk_mem_join_of_linComb hu hw huw₂ hAB 1 (-1) (by simp [sub_eq_add_neg])
  obtain ⟨e, he_not_span⟩ := exists_vec_not_mem_span_two_div u w
  have hlin3 := linearIndependent_three_div hlin he_not_span
  have hqA_v : (0 : D) • u + (0 : D) • w + (1 : D) • e ≠ 0 :=
    fun h ↦ one_ne_zero (hlin3 0 0 1 h).2.2
  have hqC_v : (1 : D) • u + (0 : D) • w + (1 : D) • e ≠ 0 := fun h ↦ one_ne_zero (hlin3 1 0 1 h).1
  have hqB_v : (1 : D) • u + (1 : D) • w + (1 : D) • e ≠ 0 := fun h ↦ one_ne_zero (hlin3 1 1 1 h).1
  have hqD_v : (0 : D) • u + (1 : D) • w + (1 : D) • e ≠ 0 :=
    fun h ↦ one_ne_zero (hlin3 0 1 1 h).2.1
  let qA := Projectivization.mk D _ hqA_v; let qC := Projectivization.mk D _ hqC_v
  let qB := Projectivization.mk D _ hqB_v; let qD := Projectivization.mk D _ hqD_v
  have hqA_not_AB : qA ∉ join (L := ProjLine D) hAB := fun hmem ↦ by
    rw [join_eq_projLineOfPoints hAB, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hqA_v, Projectivization.submodule_joinLine,
      Projectivization.submodule_mk, Projectivization.submodule_mk] at hmem
    obtain ⟨_, hv₁, _, hv₂, heq⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    exact one_ne_zero (hlin3 (-α) (-β) 1 (by
      simp only [zero_smul, zero_add] at heq
      rw [neg_smul, neg_smul, ← neg_add, heq, neg_add_cancel])).2.2
  let π := planeOfLinePoint (join (L := ProjLine D) hAB) hqA_not_AB
  have hlπ := lineInPlane_planeOfLinePoint (join (L := ProjLine D) hAB) hqA_not_AB
  have hqAπ := point_mem_planeOfLinePoint (join (L := ProjLine D) hAB) hqA_not_AB
  have hqA_ne_A : qA ≠ A := fun h ↦ hqA_not_AB (by rw [h]; exact mem_join_left hAB)
  have hqA_ne_B : qA ≠ B := fun h ↦ hqA_not_AB (by rw [h]; exact mem_join_right hAB)
  have hqA_ne_C : qA ≠ C := fun h ↦ hqA_not_AB (by rw [h]; exact hC_mem)
  let Q : Quadrangle π := ⟨qA, qC, qB, qD, hqAπ,
    Plane.join_mem hqAπ (hlπ A (mem_join_left hAB)) hqA_ne_A qC
      (projMk_mem_join_of_linComb hqA_v hu hqC_v hqA_ne_A 1 1 (by simp [add_comm])),
    Plane.join_mem hqAπ (hlπ C hC_mem) hqA_ne_C qB
      (projMk_mem_join_of_linComb hqA_v huw₁ hqB_v hqA_ne_C 1 1 (by simp [add_comm])),
    Plane.join_mem hqAπ (hlπ B (mem_join_right hAB)) hqA_ne_B qD
      (projMk_mem_join_of_linComb hqA_v hw hqD_v hqA_ne_B 1 1 (by simp [add_comm])),
    ⟨not_collinear_triple_div hlin3 hqA_v hqC_v hqB_v
        (fun t ha _ hc ↦ one_ne_zero (α := D) (by simpa using hc.trans ha.symm))
        (fun _ _ _ hb _ ↦ by simp at hb),
      not_collinear_triple_div hlin3 hqA_v hqC_v hqD_v
        (fun t ha _ hc ↦ one_ne_zero (α := D) (by simpa using hc.trans ha.symm))
        (fun _ _ _ hb _ ↦ by simp at hb),
      not_collinear_triple_div hlin3 hqA_v hqB_v hqD_v
        (fun t ha _ hc ↦ one_ne_zero (α := D) (by simpa using hc.trans ha.symm))
        (fun _ t ha hb _ ↦ by have ht : t = 0 := by simpa using ha.symm
                              rw [ht] at hb; simp at hb),
      not_collinear_triple_div hlin3 hqC_v hqB_v hqD_v
        (fun t _ hb hc ↦ one_ne_zero (α := D) (by simpa using hc.trans hb.symm))
        (fun s t ha hb hc ↦ by
          have ht : t = 1 := by simpa using hb.symm
          have hs : s = 0 := add_right_cancel (b := (1 : D)) (by simpa [ht] using hc.symm)
          simp [hs, ht] at ha)⟩⟩
  exact ⟨hAB, join (L := ProjLine D) hAB, mem_join_left hAB, hC_mem, mem_join_right hAB, hD_mem,
    Or.inr (Or.inr ⟨hCA, hCB, hDA, hDB, π, Q, hlπ,
      meetPoint_eq_of_mem Q.sideAC_ne_sideBD _
        (projMk_mem_join_of_linComb hqA_v hqC_v hu Q.vA_ne_vC (-1) 1 (by simp))
        (projMk_mem_join_of_linComb hqB_v hqD_v hu Q.vB_ne_vD 1 (-1) (by simp; abel)),
      meetPoint_eq_of_mem Q.sideCB_ne_sideDA _
        (projMk_mem_join_of_linComb hqC_v hqB_v hw Q.vC_ne_vB (-1) 1 (by simp; abel))
        (projMk_mem_join_of_linComb hqD_v hqA_v hw Q.vD_ne_vA 1 (-1) (by simp)),
      Q.diagAB_def.symm ▸ projMk_mem_join_of_linComb hqA_v hqB_v huw₁ Q.vA_ne_vB (-1) 1 (by simp),
      Q.diagCD_def.symm ▸
        projMk_mem_join_of_linComb hqC_v hqD_v huw₂ Q.vC_ne_vD 1 (-1) (by simp; abel)⟩)⟩

/-- Over any division ring `D` with `2 ≠ 0`, `(ProjPoint D, ProjLine D)` satisfies `NonFano`. -/
theorem nonFano_projPoint_divisionRing (D : Type*) [DivisionRing D] [NeZero (2 : D)] :
    NonFano (ProjPoint D) (ProjLine D) where
  harmonicFourth_ne {A C B} hAB hC hCA hCB := by
    have hrep_mem : C.rep ∈ (D ∙ A.rep) ⊔ (D ∙ B.rep) := by
      have hC' : C ∈ projLineOfPoints hAB := (join_eq_projLineOfPoints hAB) ▸ hC
      rwa [mem_projLineOfPoints_iff, ← C.mk_rep,
        ← Projectivization.Subspace.mem_submodule_iff _ C.rep_ne_zero,
        Projectivization.submodule_joinLine, Projectivization.submodule_eq,
        Projectivization.submodule_eq] at hC'
    obtain ⟨_, hv₁, _, hv₂, hsum⟩ := Submodule.mem_sup.mp hrep_mem
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hα : α ≠ 0 := fun hα0 ↦ hCB (by
      rw [hα0, zero_smul, zero_add] at hsum; rw [← C.mk_rep, ← B.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' D _ _ C.rep_ne_zero B.rep_ne_zero).mpr ⟨β, hsum⟩)
    have hβ : β ≠ 0 := fun hβ0 ↦ hCA (by
      rw [hβ0, zero_smul, add_zero] at hsum; rw [← C.mk_rep, ← A.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' D _ _ C.rep_ne_zero A.rep_ne_zero).mpr ⟨α, hsum⟩)
    let u := α • A.rep; let w := β • B.rep
    have hu : u ≠ 0 := smul_ne_zero hα A.rep_ne_zero
    have hw : w ≠ 0 := smul_ne_zero hβ B.rep_ne_zero
    have hlin : ∀ a b : D, a • u + b • w = 0 → a = 0 ∧ b = 0 := fun a b hcomb ↦ by
      have ha : a = 0 := by
        by_contra ha0; apply hAB; rw [← A.mk_rep, ← B.mk_rep]
        refine (Projectivization.mk_eq_mk_iff' D _ _ A.rep_ne_zero B.rep_ne_zero).mpr
          ⟨-(a * α)⁻¹ * (b * β), ?_⟩
        have h1 : (a * α) • A.rep = (-(b * β)) • B.rep := by
          rw [eq_neg_of_add_eq_zero_left (by simpa only [u, w, smul_smul] using hcomb :
            (a * α) • A.rep + (b * β) • B.rep = 0), neg_smul]
        rw [neg_mul, ← mul_neg, ← smul_smul, ← h1, inv_smul_smul₀ (mul_ne_zero ha0 hα)]
      rw [ha, zero_smul, zero_add] at hcomb; exact ⟨ha, (smul_eq_zero.mp hcomb).resolve_right hw⟩
    have huw₁ : u + w ≠ 0 := by rw [hsum]; exact C.rep_ne_zero
    have huw₂ : u - w ≠ 0 := fun h0 ↦
      one_ne_zero (hlin 1 (-1) (by rw [one_smul, neg_one_smul, ← sub_eq_add_neg]; exact h0)).1
    have hmk : ∀ {X : ProjPoint D} {v : Fin 4 → D} (hv : v ≠ 0) {c : D}, c • X.rep = v →
        Projectivization.mk D v hv = X := fun {X} _ hv {c} h ↦ by
      conv_rhs => rw [← X.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' D _ _ hv X.rep_ne_zero).mpr ⟨c, h⟩
    have hC_mk : Projectivization.mk D (u + w) huw₁ = C :=
      hmk huw₁ (by rw [one_smul]; exact hsum.symm)
    have hharm := isHarmonicSet_mk_add_sub_div hlin hu hw huw₁ huw₂
    rw [hmk hu rfl, hmk hw rfl, hC_mk] at hharm
    rw [harmonicFourth_eq_of_isHarmonicSet hAB hC hharm, ← hC_mk]
    intro heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D (u - w) (u + w) huw₂ huw₁).mp heq
    obtain ⟨h1c, h2c⟩ := hlin (1 - c) (-1 - c) (by
      rw [sub_smul, sub_smul, one_smul, neg_one_smul]
      have hsub := sub_eq_zero.mpr hc.symm; rw [smul_add] at hsub
      calc u - c • u + (-w - c • w) = (u - w) - (c • u + c • w) := by abel
      _ = 0 := hsub)
    have h3 : (-1 : D) - 1 = 0 := (sub_eq_zero.mp h1c).symm ▸ h2c
    exact NeZero.ne (2 : D) (by
      simpa only [one_add_one_eq_two] using (show (1 : D) + 1 = 0 by
        calc (1 : D) + 1 = -((-1 : D) - 1) := by abel
        _ = 0 := by rw [h3, neg_zero]))

/-- The real quaternion projective 3-space satisfies the non-Fano axiom. -/
instance instNonFanoProjPointQuaternion :
    NonFano (ProjPoint (Quaternion ℝ)) (ProjLine (Quaternion ℝ)) :=
  have : NeZero (2 : Quaternion ℝ) := ⟨fun h ↦ by
    have hre := congr_arg QuaternionAlgebra.re (one_add_one_eq_two.trans h); simp at hre⟩
  nonFano_projPoint_divisionRing (Quaternion ℝ)

/-- Pappus' Axiom fails in the real quaternion projective 3-space. -/
theorem not_pappusAxiom_quaternion :
    ¬ PappusAxiom (ProjPoint (Quaternion ℝ)) (ProjLine (Quaternion ℝ)) :=
  fun h ↦ quaternionUnitI_mul_quaternionUnitJ_ne
    (pappusAxiom_projSpace_iff_comm.mp h quaternionUnitI quaternionUnitJ)

/-- The Equipal Axiom fails in the real quaternion projective 3-space, demonstrating the
independence of the Equipal Axiom from the remaining projective 3-space and non-Fano axioms. -/
theorem not_equipalAxiom_quaternion :
    ¬ EquipalAxiom (ProjPoint (Quaternion ℝ)) (ProjLine (Quaternion ℝ)) :=
  fun h ↦ not_pappusAxiom_quaternion (equipal_iff_pappus.mp h)

end GroundFieldCommutativity

end Papers.arxiv_2410_16667
