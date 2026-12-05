module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05368.HandleSurgery

import Mathlib.Data.Finset.Card

/-!
# White–Pisanski Handle-Link Splicing on Cartesian Products

Unified White–Pisanski handle-link splicing construction (`linkSpliceRot`) on Cartesian box
products `G □ H` for Marietta Galea and John Baptist Gauci, *"The minimum orientable genus of the
repeated Cartesian product of graphs"* (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`):

1. **Mirror-oriented base rotation** (`linkBasePerm`): assigns rotation `ρ` on fibers `(·, w)` with
   `col w = false` and mirror rotation `ρ⁻¹` on fibers with `col w = true`.
2. **Simultaneous handle-link splicing** (`linkAnchor`, `linkSpliceRot`): given pairwise disjoint
   vertex-exact face sets `linkFaces e` for darts `e` of a 2-colored factor `H`, splices all
   `H`-fiber handle darts into `(G □ H).Dart` to obtain a valid graph rotation system
   (`isGraphRotation_linkSpliceRot`) in which every handle face is a 4-cycle
   (`rotationFaceDegree_handleFourFace`), untouched faces preserve their degrees
   (`rotationFaceDegree_untouched`), and quadrilateral rotations lift to quadrilateral rotations
   (`isQuadRotation_linkSpliceRot`).
3. **Alternating half-handle and untouched face extraction** (`edgeHalfFaces`,
   `copyUntouchedFaces`, `vertexExactFaces_biUnion_edgeHalf_copyUntouched`): partitions the four
   quadrilateral faces on each handle into two opposite pairs using a 2-coloring of `G` and lifts
   untouched vertex-exact face families to build new vertex-exact quadrilateral face families on
   `G □ H`.

## Main declarations

* `Papers.arxiv_2405_05368.linkBasePerm`, `linkAnchor`, `linkSpliceRot`: copywise mirror-oriented
  rotation and unified handle-link splicing permutation on `(G □ H).Dart`.
* `Papers.arxiv_2405_05368.isGraphRotation_linkSpliceRot`,
  `Papers.arxiv_2405_05368.rotationFaceDegree_handleFourFace`,
  `Papers.arxiv_2405_05368.rotationFaceDegree_untouched`,
  `Papers.arxiv_2405_05368.isQuadRotation_linkSpliceRot`: graph rotation validity, handle 4-face
  structure, untouched face degree preservation, and preservation of quadrilateral rotations.
* `Papers.arxiv_2405_05368.edgeHalfFaces`, `copyUntouchedFaces`,
  `vertexExactFaces_biUnion_edgeHalf_copyUntouched`: disjointness, degree-4, and vertex-exactness
  theorems for alternating handle face sets and untouched fiber face sets.

## Source correspondence (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`)

* Section 3 (L249–308, White–Pisanski handle-link method in Lemma `\label{thm:genus2jCubeC2s}`
  and Theorem `\label{thm:mainResult}`): `linkSpliceRot`, `isQuadRotation_linkSpliceRot`,
  `edgeHalfFaces`, `vertexExactFaces_biUnion_edgeHalf_copyUntouched`.
* Section 4 (L320–365, path handle-link method with untouched end-fiber faces in Lemma
  `\label{cor:genusRepK2r2rP2s}` and Theorem `\label{thm:mainResult2}`): `copyUntouchedFaces`,
  `rotationFaceDegree_untouched`, `vertexExactFaces_biUnion_edgeHalf_copyUntouched`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_05368

open SimpleGraph Equiv Equiv.Perm

section LinkSplice

private lemma perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  Equiv.apply_symm_apply σ x

private lemma zpow_succ_apply {α : Type*} (σ : Perm α) (n : ℕ) (x : α) :
    (σ ^ ((n : ℤ) + 1)) x = σ ((σ ^ (n : ℤ)) x) := by
  rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]

private lemma zpow_pred_apply {α : Type*} (σ : Perm α) (n : ℕ) (x : α) :
    (σ ^ (-(n : ℤ) - 1)) x = σ⁻¹ ((σ ^ (-(n : ℤ))) x) := by
  rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]

private noncomputable abbrev bInl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (d : G.Dart) (w : W) := (boxProdDartEquiv G H).symm (Sum.inl (d, w))

private noncomputable abbrev bInr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (e : H.Dart) := (boxProdDartEquiv G H).symm (Sum.inr (v, e))

/-- Copywise rotation permutation on `G.Dart × W`, using `ρ` if `col w = false` else `ρ⁻¹`. -/
@[expose] def linkBasePerm {V W : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart)
    (col : W → Bool) : Perm (G.Dart × W) where
  toFun p := (if col p.2 then ρ⁻¹ p.1 else ρ p.1, p.2)
  invFun p := (if col p.2 then ρ p.1 else ρ⁻¹ p.1, p.2)
  left_inv p := by cases h : col p.2 <;> simp [h]
  right_inv p := by cases h : col p.2 <;> simp [h]

/-- Evaluation of `linkBasePerm`. -/
@[simp] theorem linkBasePerm_apply {V W : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart)
    (col : W → Bool) (p : G.Dart × W) :
    linkBasePerm ρ col p = (if col p.2 then ρ⁻¹ p.1 else ρ p.1, p.2) := rfl

/-- Evaluation of `(linkBasePerm ρ col).symm`. -/
@[simp] theorem linkBasePerm_symm_apply {V W : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart)
    (col : W → Bool) (p : G.Dart × W) :
    (linkBasePerm ρ col).symm p = (if col p.2 then ρ p.1 else ρ⁻¹ p.1, p.2) := rfl

/-- Evaluation of `(linkBasePerm ρ col)⁻¹`. -/
theorem linkBasePerm_inv_apply {V W : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart)
    (col : W → Bool) (p : G.Dart × W) :
    (linkBasePerm ρ col)⁻¹ p = (if col p.2 then ρ p.1 else ρ⁻¹ p.1, p.2) := rfl

private lemma linkBasePerm_zpow {V W : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart)
    (col : W → Bool) (k : ℤ) (d : G.Dart) (w : W) :
    (linkBasePerm ρ col ^ k) (d, w) = ((if col w then ρ ^ (-k) else ρ ^ k) d, w) := by
  cases hcw : col w <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_succ_apply, ih, linkBasePerm_apply]
      simp only [hcw, Bool.false_eq_true, ↓reduceIte, ← zpow_succ_apply]
    | pred n ih =>
      rw [zpow_pred_apply, ih, linkBasePerm_inv_apply]
      simp only [hcw, Bool.false_eq_true, ↓reduceIte, ← zpow_pred_apply]
  · induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_succ_apply, ih, linkBasePerm_apply,
        show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]
      simp only [hcw, ↓reduceIte, ← zpow_pred_apply]
    | pred n ih =>
      rw [zpow_pred_apply, ih, linkBasePerm_inv_apply,
        show -(-(n : ℤ) - 1) = (n : ℤ) + 1 by omega,
        show -(-(n : ℤ)) = (n : ℤ) by omega]
      simp only [hcw, ↓reduceIte, ← zpow_succ_apply]

private lemma col_snd_of_false {W : Type*} {H : SimpleGraph W} {col : W → Bool}
    (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂) {e : H.Dart} (he : col e.fst = false) :
    col e.snd = true := by
  have := hcol e.adj; rw [he] at this; cases h : col e.snd <;> simp_all

private lemma col_symm_fst_of_true {W : Type*} {H : SimpleGraph W} {col : W → Bool}
    (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂) {e : H.Dart} (he : col e.fst = true) :
    col e.symm.fst = false := by
  have := hcol e.adj; rw [he] at this; change col e.snd = false; cases h : col e.snd <;> simp_all

private noncomputable def copyDartEmb {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (col : W → Bool) (w : W) : G.Dart ↪ (G □ H).Dart :=
  ⟨fun x ↦ bInl G H (if col w then x.symm else x) w, fun _ _ h ↦ by
    have h' := (Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective h))).1
    cases hcw : col w <;> simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h' <;>
      [exact h'; exact Dart.symm_involutive.injective h']⟩

@[simp] private lemma copyDartEmb_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (col : W → Bool) (w : W) (x : G.Dart) :
    copyDartEmb col w x = bInl G H (if col w then x.symm else x) w := rfl

section LinkDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The unique outgoing dart at `v : V` belonging to `linkFaces e`. -/
noncomputable def linkDart {ρ : Perm G.Dart}
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e)) (v : V) (e : H.Dart) : G.Dart :=
  Classical.choose (hexact e v).exists

/-- The tail vertex of `linkDart` at `(v, e)` is `v`. -/
@[simp] theorem linkDart_fst {ρ : Perm G.Dart} {lf : H.Dart → Finset (RotationFace G ρ)}
    (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e)) (v : V) (e : H.Dart) :
    (linkDart lf hx v e).fst = v := (Classical.choose_spec (hx e v).exists).1

/-- The face of `linkDart` at `(v, e)` belongs to `lf e`. -/
theorem linkDart_mem {ρ : Perm G.Dart} {lf : H.Dart → Finset (RotationFace G ρ)}
    (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e)) (v : V) (e : H.Dart) :
    rotationFaceOf G ρ (linkDart lf hx v e) ∈ lf e := (Classical.choose_spec (hx e v).exists).2

/-- Uniqueness characterization of `linkDart`. -/
theorem linkDart_unique {ρ : Perm G.Dart} {lf : H.Dart → Finset (RotationFace G ρ)}
    (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e)) {d : G.Dart} {v : V} {e : H.Dart}
    (hfst : d.fst = v) (hmem : rotationFaceOf G ρ d ∈ lf e) : d = linkDart lf hx v e :=
  (hx e).unique_dart (hfst.trans (linkDart_fst hx v e).symm) hmem (linkDart_mem hx v e)

/-- Symmetry invariance of `linkDart` when `lf e.symm = lf e`. -/
theorem linkDart_symm {ρ : Perm G.Dart} {lf : H.Dart → Finset (RotationFace G ρ)}
    (hs : ∀ e : H.Dart, lf e.symm = lf e) (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e))
    (v : V) (e : H.Dart) : linkDart lf hx v e.symm = linkDart lf hx v e :=
  linkDart_unique hx (linkDart_fst hx v e.symm) (by rw [← hs e]; exact linkDart_mem hx v e.symm)

/-- Anchor embedding `V × H.Dart ↪ G.Dart × W` mapping `(v, e)` to the dart immediately before
the vertical handle dart `(v, e)` in the spliced rotation around `(v, e.fst)`. -/
noncomputable def linkAnchor (ρ : Perm G.Dart) (col : W → Bool)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e)) : V × H.Dart ↪ G.Dart × W where
  toFun p := (if col p.2.fst then ρ (linkDart linkFaces hexact p.1 p.2)
    else linkDart linkFaces hexact p.1 p.2, p.2.fst)
  inj' := fun ⟨v₁, e₁⟩ ⟨v₂, e₂⟩ h ↦ by
    have hfst : e₁.fst = e₂.fst := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h; dsimp only at h1; rw [← hfst] at h1
    have hld : linkDart linkFaces hexact v₁ e₁ = linkDart linkFaces hexact v₂ e₂ := by
      cases hcw : col e₁.fst <;> simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h1 <;>
        [exact h1; exact ρ.injective h1]
    have hv : v₁ = v₂ := by rw [← linkDart_fst hexact v₁ e₁, hld, linkDart_fst hexact v₂ e₂]
    have he : e₁ = e₂ := by
      by_contra hne; have hm₂ := linkDart_mem hexact v₂ e₂; rw [← hld] at hm₂
      exact (Finset.disjoint_left.mp (hdisj e₁ e₂ hfst hne) (linkDart_mem hexact v₁ e₁) hm₂).elim
    exact Prod.ext hv he

/-- Evaluation of `linkAnchor`. -/
@[simp] theorem linkAnchor_apply (ρ : Perm G.Dart) (col : W → Bool)
    (lf : H.Dart → Finset (RotationFace G ρ))
    (hd : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂))
    (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e)) (p : V × H.Dart) :
    linkAnchor ρ col lf hd hx p =
      (if col p.2.fst then ρ (linkDart lf hx p.1 p.2) else linkDart lf hx p.1 p.2, p.2.fst) := by
  rfl

/-- Unified White–Pisanski handle-link splicing rotation system on `(G □ H).Dart`. -/
noncomputable def linkSpliceRot (ρ : Perm G.Dart) (col : W → Bool)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e)) : Perm (G □ H).Dart :=
  (boxProdDartEquiv G H).symm.permCongr
    (multiSplicePerm (linkBasePerm ρ col) (linkAnchor ρ col linkFaces hdisj hexact))

/-- Definitional unfolding of `linkSpliceRot`. -/
theorem linkSpliceRot_def (ρ : Perm G.Dart) (col : W → Bool)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e)) :
    linkSpliceRot ρ col linkFaces hdisj hexact =
      (boxProdDartEquiv G H).symm.permCongr
        (multiSplicePerm (linkBasePerm ρ col) (linkAnchor ρ col linkFaces hdisj hexact)) := by
  rfl

private lemma lsr_inv_symm {ρ : Perm G.Dart} (col : W → Bool)
    (lf : H.Dart → Finset (RotationFace G ρ))
    (hd : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂))
    (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e)) (z : (G.Dart × W) ⊕ (V × H.Dart)) :
    (linkSpliceRot ρ col lf hd hx)⁻¹ ((boxProdDartEquiv G H).symm z) =
      (boxProdDartEquiv G H).symm
        ((multiSplicePerm (linkBasePerm ρ col) (linkAnchor ρ col lf hd hx)).symm z) :=
  permCongr_inv_apply (boxProdDartEquiv G H).symm _ z

private lemma lsr_untouched_step {ρ : Perm G.Dart} (col : W → Bool)
    (lf : H.Dart → Finset (RotationFace G ρ))
    (hd : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂))
    (hx : ∀ e : H.Dart, VertexExactFaces G ρ (lf e)) (w : W) (F₀ : RotationFace G ρ)
    (hF₀ : ∀ e : H.Dart, e.fst = w → F₀ ∉ lf e) (x : G.Dart)
    (hxf : rotationFaceOf G ρ x = F₀) :
    rotationFacePerm (G □ H) (linkSpliceRot ρ col lf hd hx) (copyDartEmb col w x) =
      copyDartEmb col w ((if col w then (rotationFacePerm G ρ)⁻¹ else rotationFacePerm G ρ) x) := by
  let σb := linkBasePerm ρ col; let anch := linkAnchor ρ col lf hd hx
  cases hcw : col w
  · have hno : ∀ b : V × H.Dart, σb (anch b) ≠ (x.symm, w) := fun ⟨v, e⟩ heq ↦ by
      have hew : e.fst = w := congrArg Prod.snd heq
      have hfst : ρ (linkDart lf hx v e) = x.symm := by
        simpa [σb, anch, hew, hcw] using congrArg Prod.fst heq
      have hld : linkDart lf hx v e = rotationFacePerm G ρ x := by
        rw [rotationFacePerm_apply, ← hfst]; simp
      apply hF₀ e hew; rw [← hxf, ← rotationFaceOf_facePerm G ρ x, ← hld]; exact linkDart_mem hx v e
    rw [rotationFacePerm_apply, copyDartEmb_apply,
      show (bInl G H (if col w then x.symm else x) w).symm = bInl G H x.symm w by simp [hcw],
      lsr_inv_symm, multiSplicePerm_symm_apply_inl σb anch hno]
    simp [σb, linkBasePerm_inv_apply, hcw, rotationFacePerm_apply]
  · have hno : ∀ b : V × H.Dart, σb (anch b) ≠ (x, w) := fun ⟨v, e⟩ heq ↦ by
      have hew : e.fst = w := congrArg Prod.snd heq
      have hld : linkDart lf hx v e = x := by
        simpa [σb, anch, hew, hcw] using congrArg Prod.fst heq
      apply hF₀ e hew; rw [← hxf, ← hld]; exact linkDart_mem hx v e
    rw [rotationFacePerm_apply, copyDartEmb_apply,
      show (bInl G H (if col w then x.symm else x) w).symm = bInl G H x w by simp [hcw],
      lsr_inv_symm, multiSplicePerm_symm_apply_inl σb anch hno]
    have h := perm_apply_inv (rotationFacePerm G ρ) x; rw [rotationFacePerm_apply] at h
    have h' : ((rotationFacePerm G ρ)⁻¹ x).symm = ρ x := by simpa using congrArg ρ h
    simp only [copyDartEmb_apply, σb, linkBasePerm_inv_apply, hcw, ↓reduceIte]
    exact congrArg (fun d ↦ bInl G H d w) h'.symm

/-- `linkSpliceRot` is a valid graph rotation system on `G □ H`. -/
theorem isGraphRotation_linkSpliceRot {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (col : W → Bool)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e)) :
    IsGraphRotation (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) := by
  let σb := linkBasePerm ρ col; let anch := linkAnchor ρ col linkFaces hdisj hexact
  have hσb : ∀ p₁ p₂ : G.Dart × W, σb.SameCycle p₁ p₂ ↔ p₁.1.fst = p₂.1.fst ∧ p₁.2 = p₂.2 := by
    rintro ⟨d₁, w₁⟩ ⟨d₂, w₂⟩; constructor
    · rintro ⟨k, hk⟩; rw [linkBasePerm_zpow, Prod.ext_iff] at hk
      refine ⟨(hρ d₁ d₂).mp ⟨if col w₁ then -k else k, ?_⟩, hk.2⟩
      cases hcw : col w₁ <;> simpa [hcw] using hk.1
    · rintro ⟨hfst, hw⟩; subst hw; obtain ⟨k, hk⟩ := (hρ d₁ d₂).mpr hfst
      refine ⟨if col w₁ then -k else k, ?_⟩; rw [linkBasePerm_zpow]
      cases hcw : col w₁ <;> simp [hk]
  have hproj : ∀ q : (G □ H).Dart,
      ((Sum.elim id anch (boxProdDartEquiv G H q)).1.fst,
        (Sum.elim id anch (boxProdDartEquiv G H q)).2) = q.fst := fun q ↦ by
    obtain ⟨⟨d, w⟩ | ⟨v, e⟩, rfl⟩ := (boxProdDartEquiv G H).symm.surjective q
    · simp
    · simp only [Equiv.apply_symm_apply, Sum.elim_inr, anch, linkAnchor_apply,
        boxProdDartEquiv_symm_inr_fst]; cases col e.fst <;> simp [hρ.fst_apply]
  intro q₁ q₂
  change ((boxProdDartEquiv G H).symm.permCongr (multiSplicePerm σb anch)).SameCycle q₁ q₂ ↔
    q₁.fst = q₂.fst
  rw [sameCycle_permCongr_iff_aux, Equiv.symm_symm, sameCycle_multiSplicePerm_iff, hσb]
  simp_rw [← hproj q₁, ← hproj q₂, Prod.ext_iff]

end LinkDefs

section LinkFaceOps

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (col : W → Bool)
  [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [DecidableRel (G □ H).Adj]

/-- Alternating half-handle face set for `e : H.Dart` (`col e.fst = false`), 2-coloring `cG`,
and parity bit `b : Bool`. -/
noncomputable def edgeHalfFaces [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    (e : H.Dart) (_he : col e.fst = false) (cG : G.Coloring (Fin 2)) (b : Bool) :
    Finset (RotationFace (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact)) :=
  ((Finset.univ : Finset G.Dart).filter fun d : G.Dart ↦
    rotationFaceOf G ρ d ∈ linkFaces e ∧ cG d.fst = (if b then 1 else 0)).image
    fun d ↦ rotationFaceOf (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) (bInl G H d e.fst)

/-- Definitional unfolding of `edgeHalfFaces`. -/
theorem edgeHalfFaces_def [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    (e : H.Dart) (he : col e.fst = false) (cG : G.Coloring (Fin 2)) (b : Bool) :
    edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b =
      ((Finset.univ : Finset G.Dart).filter fun d : G.Dart ↦
        rotationFaceOf G ρ d ∈ linkFaces e ∧ cG d.fst = (if b then 1 else 0)).image
        fun d ↦ rotationFaceOf (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact)
          ((boxProdDartEquiv G H).symm (Sum.inl (d, e.fst))) := by
  rfl

/-- Copy of a face set `S` of `(G, ρ)` lifted onto copy `w : W` of `(G □ H, linkSpliceRot)`. -/
noncomputable def copyUntouchedFaces [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    (w : W) (S : Finset (RotationFace G ρ)) :
    Finset (RotationFace (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact)) :=
  ((Finset.univ : Finset G.Dart).filter fun d : G.Dart ↦ rotationFaceOf G ρ d ∈ S).image
    fun d ↦ rotationFaceOf (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact)
      (bInl G H (if col w then d.symm else d) w)

/-- Definitional unfolding of `copyUntouchedFaces`. -/
theorem copyUntouchedFaces_def [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    (w : W) (S : Finset (RotationFace G ρ)) :
    copyUntouchedFaces col ρ linkFaces hdisj hexact w S =
      ((Finset.univ : Finset G.Dart).filter fun d : G.Dart ↦ rotationFaceOf G ρ d ∈ S).image
        fun d ↦ rotationFaceOf (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact)
          ((boxProdDartEquiv G H).symm (Sum.inl (if col w then d.symm else d, w))) := by
  rfl

/-- Every handle face of `linkSpliceRot` at `e : H.Dart` (`col e.fst = false`) and
`d : G.Dart` (`rotationFaceOf G ρ d ∈ linkFaces e`) is a 4-cycle of 4 distinct darts. -/
theorem rotationFaceDegree_handleFourFace {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hsymm : ∀ e : H.Dart, linkFaces e.symm = linkFaces e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {e : H.Dart} (he : col e.fst = false) {d : G.Dart} (hd : rotationFaceOf G ρ d ∈ linkFaces e) :
    let E := boxProdDartEquiv G H; let ρ' := linkSpliceRot ρ col linkFaces hdisj hexact
    let q₀ := E.symm (Sum.inl (d, e.fst)); let q₁ := E.symm (Sum.inr (d.snd, e))
    let q₂ := E.symm (Sum.inl (d.symm, e.snd)); let q₃ := E.symm (Sum.inr (d.fst, e.symm))
    rotationFaceDarts (G □ H) ρ' (rotationFaceOf (G □ H) ρ' q₀) = {q₀, q₁, q₂, q₃} ∧
      rotationFaceDegree (G □ H) ρ' (rotationFaceOf (G □ H) ρ' q₀) = 4 := by
  intro E ρ' q₀ q₁ q₂ q₃
  let σb := linkBasePerm ρ col; let anch := linkAnchor ρ col linkFaces hdisj hexact
  have he_snd : col e.snd = true := col_snd_of_false hcol he
  have hld1 : linkDart linkFaces hexact d.snd e = rotationFacePerm G ρ d :=
    (linkDart_unique hexact (rotationFacePerm_fst hρ d)
      (by rw [rotationFaceOf_facePerm]; exact hd)).symm
  have hld0 : linkDart linkFaces hexact d.fst e = d := (linkDart_unique hexact rfl hd).symm
  have h01 : rotationFacePerm (G □ H) ρ' q₀ = q₁ := by
    rw [rotationFacePerm_apply,
      show q₀.symm = E.symm (Sum.inl (d.symm, e.fst)) from by simp [q₀, E], lsr_inv_symm]
    refine congrArg E.symm (multiSplicePerm_symm_apply_inl_of_eq σb anch ?_)
    simp [σb, anch, he, hld1, rotationFacePerm_apply]
  have h12 : rotationFacePerm (G □ H) ρ' q₁ = q₂ := by
    rw [rotationFacePerm_apply,
      show q₁.symm = E.symm (Sum.inr (d.snd, e.symm)) from by simp [q₁, E],
      lsr_inv_symm, multiSplicePerm_symm_apply_inr]
    simp [he_snd, linkDart_symm hsymm hexact, hld1, rotationFacePerm_apply, q₂, E]
  have h23 : rotationFacePerm (G □ H) ρ' q₂ = q₃ := by
    rw [rotationFacePerm_apply, show q₂.symm = E.symm (Sum.inl (d, e.snd)) from by simp [q₂, E],
      lsr_inv_symm]
    refine congrArg E.symm (multiSplicePerm_symm_apply_inl_of_eq σb anch ?_)
    simp [σb, anch, he_snd, linkDart_symm hsymm hexact, hld0]
  have h30 : rotationFacePerm (G □ H) ρ' q₃ = q₀ := by
    rw [rotationFacePerm_apply, show q₃.symm = E.symm (Sum.inr (d.fst, e)) from by simp [q₃, E],
      lsr_inv_symm, multiSplicePerm_symm_apply_inr]
    simp [he, hld0, q₀, E]
  refine rotationFaceDarts_eq_of_four_cycle h01 h12 h23 h30
    (fun h ↦ by dsimp only [q₀, q₁] at h; cases E.symm.injective h)
    (fun h ↦ by dsimp only [q₀, q₂] at h
                exact e.fst_ne_snd (congrArg Prod.snd (Sum.inl.inj (E.symm.injective h))))
    (fun h ↦ by dsimp only [q₀, q₃] at h; cases E.symm.injective h)
    (fun h ↦ by dsimp only [q₁, q₂] at h; cases E.symm.injective h)
    (fun h ↦ by dsimp only [q₁, q₃] at h
                exact e.symm_ne (congrArg Prod.snd (Sum.inr.inj (E.symm.injective h))).symm)
    (fun h ↦ by dsimp only [q₂, q₃] at h; cases E.symm.injective h)

/-- An untouched face at `(d, w)` has the same face degree in `(G □ H, linkSpliceRot)`. -/
theorem rotationFaceDegree_untouched [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e)) {w : W} {d : G.Dart}
    (hd : ∀ e : H.Dart, e.fst = w →
      (if col w then rotationFaceOf G ρ d.symm else rotationFaceOf G ρ d) ∉ linkFaces e) :
    let ρ' := linkSpliceRot ρ col linkFaces hdisj hexact
    rotationFaceDegree (G □ H) ρ'
        (rotationFaceOf (G □ H) ρ' ((boxProdDartEquiv G H).symm (Sum.inl (d, w)))) =
      rotationFaceDegree G ρ
        (if col w then rotationFaceOf G ρ d.symm else rotationFaceOf G ρ d) := by
  let x₀ := if col w then d.symm else d
  have hx₀_rep : (if col w then x₀.symm else x₀) = d := by cases hcw : col w <;> simp [x₀, hcw]
  have hF₀ : ∀ e : H.Dart, e.fst = w → rotationFaceOf G ρ x₀ ∉ linkFaces e := fun e he ↦ by
    have := hd e he; cases hcw : col w <;> simpa [x₀, hcw] using this
  have hdeg := (face_degree_lift_of_step (copyDartEmb col w) (rotationFaceOf G ρ x₀) (col w)
    (lsr_untouched_step col linkFaces hdisj hexact w (rotationFaceOf G ρ x₀) hF₀) rfl).2
  change rotationFaceDegree (G □ H) _ (rotationFaceOf (G □ H) _
    (bInl G H (if col w then x₀.symm else x₀) w)) = _ at hdeg
  rw [hx₀_rep] at hdeg; cases hcw : col w <;> simpa [x₀, hcw] using hdeg

/-- If `(G, ρ)` is a quadrilateral rotation system, then `(G □ H, linkSpliceRot ...)` is too. -/
theorem isQuadRotation_linkSpliceRot [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hsymm : ∀ e : H.Dart, linkFaces e.symm = linkFaces e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e)) (hquad : IsQuadRotation G ρ) :
    IsQuadRotation (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) := by
  have hρ' := hquad.isGraphRotation; let ρ' := linkSpliceRot ρ col linkFaces hdisj hexact
  refine ⟨isGraphRotation_linkSpliceRot hρ' col linkFaces hdisj hexact, fun f ↦ ?_⟩
  obtain ⟨q, rfl⟩ := rotationFaceOf_surjective (G □ H) ρ' f
  rcases hq : boxProdDartEquiv G H q with ⟨d, w⟩ | ⟨v, e⟩
  · have hq' : q = bInl G H d w := (Equiv.eq_symm_apply (boxProdDartEquiv G H)).mpr hq
    let drep := if col w then d.symm else d
    by_cases hex : ∃ e : H.Dart, e.fst = w ∧ rotationFaceOf G ρ drep ∈ linkFaces e
    · obtain ⟨e, hew, hmem⟩ := hex
      subst w
      cases hcw : col e.fst
      · rw [hq']
        exact (rotationFaceDegree_handleFourFace col hρ' hcol linkFaces hsymm hdisj hexact hcw
          (by simpa [drep, hcw] using hmem)).2
      · obtain ⟨hdarts, h4⟩ := rotationFaceDegree_handleFourFace col hρ' hcol linkFaces hsymm
          hdisj hexact (col_symm_fst_of_true hcol hcw)
          (by rw [hsymm e]; simpa [drep, hcw] using hmem)
        have hm : q ∈ rotationFaceDarts (G □ H) ρ'
            (rotationFaceOf (G □ H) ρ' (bInl G H d.symm e.symm.fst)) := by
          rw [hdarts, hq', Dart.symm_symm, show e.symm.snd = e.fst from rfl]; simp
        rwa [← (mem_rotationFaceDarts_iff (G □ H) ρ').mp hm] at h4
    · push Not at hex
      have hex' : ∀ e : H.Dart, e.fst = w →
          (if col w then rotationFaceOf G ρ d.symm else rotationFaceOf G ρ d) ∉ linkFaces e :=
        fun e hew ↦ by have := hex e hew; cases hcw : col w <;> simpa [drep, hcw] using this
      rw [hq', rotationFaceDegree_untouched col ρ linkFaces hdisj hexact hex']
      cases hcw : col w <;> simp [hquad.faceDegree_eq_four]
  · have hq' : q = bInr G H v e := (Equiv.eq_symm_apply (boxProdDartEquiv G H)).mpr hq
    cases hce : col e.fst
    · let d := (rotationFacePerm G ρ)⁻¹ (linkDart linkFaces hexact v e)
      have hd : rotationFaceOf G ρ d ∈ linkFaces e := by
        dsimp only [d]; rw [← rotationFaceOf_facePerm G ρ, perm_apply_inv]
        exact linkDart_mem hexact v e
      have hdsnd : d.snd = v := by
        rw [← rotationFacePerm_fst hρ' d]; dsimp only [d]; rw [perm_apply_inv]
        exact linkDart_fst hexact v e
      obtain ⟨hdarts, h4⟩ := rotationFaceDegree_handleFourFace col hρ' hcol linkFaces hsymm
        hdisj hexact hce hd
      have hm : q ∈ rotationFaceDarts (G □ H) ρ'
          (rotationFaceOf (G □ H) ρ' (bInl G H d e.fst)) := by rw [hdarts, hq', hdsnd]; simp
      rwa [← (mem_rotationFaceDarts_iff (G □ H) ρ').mp hm] at h4
    · let d := linkDart linkFaces hexact v e.symm
      obtain ⟨hdarts, h4⟩ := rotationFaceDegree_handleFourFace col hρ' hcol linkFaces hsymm
        hdisj hexact (col_symm_fst_of_true hcol hce) (linkDart_mem hexact v e.symm)
      have hm : q ∈ rotationFaceDarts (G □ H) ρ'
          (rotationFaceOf (G □ H) ρ' (bInl G H d e.symm.fst)) := by
        rw [hdarts, hq', linkDart_fst hexact v e.symm, Dart.symm_symm]; simp
      rwa [← (mem_rotationFaceDarts_iff (G □ H) ρ').mp hm] at h4

private lemma mem_ehf_dart [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (lf : H.Dart → Finset (RotationFace G ρ)) (hsymm : ∀ e : H.Dart, lf e.symm = lf e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (lf e))
    {e : H.Dart} (he : col e.fst = false) (cG : G.Coloring (Fin 2)) (b : Bool) {q : (G □ H).Dart}
    (hq : rotationFaceOf (G □ H) (linkSpliceRot ρ col lf hdisj hexact) q ∈
      edgeHalfFaces col ρ lf hdisj hexact e he cG b) :
    ∃ d : G.Dart, rotationFaceOf G ρ d ∈ lf e ∧ cG d.fst = (if b then 1 else 0) ∧
      (q = bInl G H d e.fst ∨ q = bInr G H d.snd e ∨
        q = bInl G H d.symm e.snd ∨ q = bInr G H d.fst e.symm) := by
  obtain ⟨d, hd, hfeq⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  have hm := (mem_rotationFaceDarts_iff (G □ H) _).mpr hfeq.symm
  rw [(rotationFaceDegree_handleFourFace col hρ hcol lf hsymm hdisj hexact he hd.1).1] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact ⟨d, hd.1, hd.2, hm⟩

private lemma mem_cuf_dart [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (lf : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (lf e))
    {w : W} {S : Finset (RotationFace G ρ)}
    (hS_disj : ∀ e : H.Dart, e.fst = w → Disjoint S (lf e)) {q : (G □ H).Dart}
    (hq : rotationFaceOf (G □ H) (linkSpliceRot ρ col lf hdisj hexact) q ∈
      copyUntouchedFaces col ρ lf hdisj hexact w S) :
    ∃ y : G.Dart, rotationFaceOf G ρ y ∈ S ∧ q = bInl G H (if col w then y.symm else y) w := by
  obtain ⟨d, hd, hfeq⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  have hchar := (face_degree_lift_of_step (copyDartEmb col w) (rotationFaceOf G ρ d) (col w)
    (lsr_untouched_step col lf hdisj hexact w (rotationFaceOf G ρ d)
      fun e hew ↦ Finset.disjoint_left.mp (hS_disj e hew) hd) rfl).1 q
  obtain ⟨y, hy, rfl⟩ := hchar.mp hfeq.symm; exact ⟨y, hy ▸ hd, rfl⟩

/-- Every face in `edgeHalfFaces` has degree `4`. -/
theorem rotationFaceDegree_mem_edgeHalfFaces [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hsymm : ∀ e : H.Dart, linkFaces e.symm = linkFaces e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {e : H.Dart} (he : col e.fst = false) (cG : G.Coloring (Fin 2)) (b : Bool)
    {f : RotationFace (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact)}
    (hf : f ∈ edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b) :
    rotationFaceDegree (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) f = 4 := by
  obtain ⟨d, hd, hfeq⟩ := Finset.mem_image.mp hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd; rw [← hfeq]
  exact (rotationFaceDegree_handleFourFace col hρ hcol linkFaces hsymm hdisj hexact he hd.1).2

/-- Every face in `copyUntouchedFaces w S` has degree `4` when all faces in `S` have degree `4`. -/
theorem rotationFaceDegree_mem_copyUntouchedFaces [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {w : W} {S : Finset (RotationFace G ρ)}
    (hS_disj : ∀ e : H.Dart, e.fst = w → Disjoint S (linkFaces e))
    (h4 : ∀ f ∈ S, rotationFaceDegree G ρ f = 4)
    {f : RotationFace (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact)}
    (hf : f ∈ copyUntouchedFaces col ρ linkFaces hdisj hexact w S) :
    rotationFaceDegree (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) f = 4 := by
  obtain ⟨d, hd, hfeq⟩ := Finset.mem_image.mp hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  have hnot : ∀ e : H.Dart, e.fst = w →
      (if col w then rotationFaceOf G ρ (if col w then d.symm else d).symm
        else rotationFaceOf G ρ (if col w then d.symm else d)) ∉ linkFaces e := fun e hew ↦ by
    cases hcw : col w <;> simpa [hcw] using Finset.disjoint_left.mp (hS_disj e hew) hd
  rw [← hfeq, rotationFaceDegree_untouched col ρ linkFaces hdisj hexact hnot]
  cases col w <;> simp [h4 _ hd]

/-- The two alternating halves `edgeHalfFaces e he false` and `edgeHalfFaces e he true` are
disjoint. -/
theorem disjoint_edgeHalfFaces_false_true [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hsymm : ∀ e : H.Dart, linkFaces e.symm = linkFaces e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {e : H.Dart} (he : col e.fst = false) (cG : G.Coloring (Fin 2)) :
    Disjoint (edgeHalfFaces col ρ linkFaces hdisj hexact e he cG false)
      (edgeHalfFaces col ρ linkFaces hdisj hexact e he cG true) := by
  rw [Finset.disjoint_left]; intro f hfF hfT
  obtain ⟨_, hdT, hfeqT⟩ := Finset.mem_image.mp hfT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdT
  obtain ⟨_, _, hcF, hm⟩ := mem_ehf_dart col hρ hcol linkFaces hsymm hdisj hexact he cG
    false (hfeqT ▸ hfF)
  rcases hm with hm | hm | hm | hm
  · obtain ⟨rfl, _⟩ := Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective hm))
    exact absurd (by simpa [hcF] using hdT.2.symm : (1 : Fin 2) = 0) (by decide)
  · cases (boxProdDartEquiv G H).symm.injective hm
  · exact e.fst_ne_snd (Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective hm))).2
  · cases (boxProdDartEquiv G H).symm.injective hm

/-- `edgeHalfFaces` sets for distinct edge darts `e₁ ≠ e₂` are disjoint. -/
theorem disjoint_edgeHalfFaces_of_ne [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hsymm : ∀ e : H.Dart, linkFaces e.symm = linkFaces e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {e₁ e₂ : H.Dart} (he₁ : col e₁.fst = false) (he₂ : col e₂.fst = false)
    (hne : e₁ ≠ e₂) (cG : G.Coloring (Fin 2)) (b₁ b₂ : Bool) :
    Disjoint (edgeHalfFaces col ρ linkFaces hdisj hexact e₁ he₁ cG b₁)
      (edgeHalfFaces col ρ linkFaces hdisj hexact e₂ he₂ cG b₂) := by
  rw [Finset.disjoint_left]; intro f hf₁ hf₂
  obtain ⟨_, hd₂, hfeq₂⟩ := Finset.mem_image.mp hf₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₂
  obtain ⟨_, hmem₁, _, hm⟩ := mem_ehf_dart col hρ hcol linkFaces hsymm hdisj hexact he₁
    cG b₁ (hfeq₂ ▸ hf₁)
  rcases hm with hm | hm | hm | hm
  · obtain ⟨rfl, hfst⟩ := Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective hm))
    exact Finset.disjoint_left.mp (hdisj e₁ e₂ hfst.symm hne) hmem₁ hd₂.1
  · cases (boxProdDartEquiv G H).symm.injective hm
  · have hfst := (Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective hm))).2
    have hneq := hcol e₁.adj; rw [he₁, ← hfst, he₂] at hneq; exact hneq rfl
  · cases (boxProdDartEquiv G H).symm.injective hm

/-- `edgeHalfFaces` and `copyUntouchedFaces` are disjoint when `S` avoids `linkFaces` at `w`. -/
theorem disjoint_edgeHalfFaces_copyUntouchedFaces [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hsymm : ∀ e : H.Dart, linkFaces e.symm = linkFaces e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {e : H.Dart} (he : col e.fst = false) (cG : G.Coloring (Fin 2)) (b : Bool)
    {w : W} {S : Finset (RotationFace G ρ)}
    (hS_disj : ∀ e' : H.Dart, e'.fst = w → Disjoint S (linkFaces e')) :
    Disjoint (edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b)
      (copyUntouchedFaces col ρ linkFaces hdisj hexact w S) := by
  rw [Finset.disjoint_left]; intro f hfE hfW
  obtain ⟨_, hdW, hfeqW⟩ := Finset.mem_image.mp hfW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdW
  obtain ⟨_, hmemE, _, hm⟩ := mem_ehf_dart col hρ hcol linkFaces hsymm hdisj hexact he cG
    b (hfeqW ▸ hfE)
  rcases hm with hm | hm | hm | hm
  · obtain ⟨hd, hw⟩ := Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective hm))
    change w = e.fst at hw; have hcw : col w = false := by rw [hw]; exact he
    simp only [hcw, Bool.false_eq_true, ↓reduceIte] at hd; rw [hd] at hdW
    exact Finset.disjoint_left.mp (hS_disj e hw.symm) hdW hmemE
  · cases (boxProdDartEquiv G H).symm.injective hm
  · obtain ⟨hd, hw⟩ := Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective hm))
    change w = e.snd at hw; have hcw : col w = true := by rw [hw]; exact col_snd_of_false hcol he
    simp only [hcw, ↓reduceIte] at hd; rw [Dart.symm_involutive.injective hd] at hdW
    exact Finset.disjoint_left.mp (hS_disj e.symm hw.symm) hdW (by rwa [hsymm e])
  · cases (boxProdDartEquiv G H).symm.injective hm

/-- `copyUntouchedFaces` sets at distinct vertices `w₁ ≠ w₂` are disjoint. -/
theorem disjoint_copyUntouchedFaces_of_ne [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {w₁ w₂ : W} (hne : w₁ ≠ w₂) {S₁ S₂ : Finset (RotationFace G ρ)}
    (hS₁ : ∀ e : H.Dart, e.fst = w₁ → Disjoint S₁ (linkFaces e)) :
    Disjoint (copyUntouchedFaces col ρ linkFaces hdisj hexact w₁ S₁)
      (copyUntouchedFaces col ρ linkFaces hdisj hexact w₂ S₂) := by
  rw [Finset.disjoint_left]; intro f hf₁ hf₂
  obtain ⟨_, _, hfeq₂⟩ := Finset.mem_image.mp hf₂
  obtain ⟨_, _, hy⟩ := mem_cuf_dart col linkFaces hdisj hexact hS₁ (hfeq₂ ▸ hf₁)
  exact hne (Prod.ext_iff.mp (Sum.inl.inj ((boxProdDartEquiv G H).symm.injective hy))).2.symm

/-- Exact outgoing-dart characterization for `edgeHalfFaces`. -/
theorem edgeHalfFaces_dart_at_vertex [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hsymm : ∀ e : H.Dart, linkFaces e.symm = linkFaces e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {e : H.Dart} (he : col e.fst = false) (cG : G.Coloring (Fin 2)) (b : Bool) (v : V) (w : W) :
    (∀ q : (G □ H).Dart, q.fst = (v, w) →
      rotationFaceOf (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) q ∈
        edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b → w = e.fst ∨ w = e.snd) ∧
    (w = e.fst ∨ w = e.snd → ∃! q : (G □ H).Dart, q.fst = (v, w) ∧
      rotationFaceOf (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) q ∈
        edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b) := by
  let ρ' := linkSpliceRot ρ col linkFaces hdisj hexact; let valB : Fin 2 := if b then 1 else 0
  refine ⟨fun q hqf hqm ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨_, _, _, hm⟩ :=
      mem_ehf_dart col hρ hcol linkFaces hsymm hdisj hexact he cG b hqm
    rcases hm with rfl | rfl | rfl | rfl <;>
      simp only [boxProdDartEquiv_symm_inl_fst, boxProdDartEquiv_symm_inr_fst, Prod.ext_iff] at hqf
    · exact Or.inl hqf.2.symm
    · exact Or.inl hqf.2.symm
    · exact Or.inr hqf.2.symm
    · exact Or.inr hqf.2.symm
  · let d_v := linkDart linkFaces hexact v e
    have hd_v_fst : d_v.fst = v := linkDart_fst hexact v e
    have hd_v_mem : rotationFaceOf G ρ d_v ∈ linkFaces e := linkDart_mem hexact v e
    have hcanon : ∀ q : (G □ H).Dart, q.fst = (v, w) →
        rotationFaceOf (G □ H) ρ' q ∈ edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b →
        q = if cG v = valB then
          if w = e.fst then bInl G H d_v e.fst else bInr G H v e.symm
        else if w = e.fst then bInr G H v e
          else bInl G H ((rotationFacePerm G ρ)⁻¹ d_v).symm e.snd := fun q hqf hqm ↦ by
      obtain ⟨d, hd_mem, hc_d, hm⟩ :=
        mem_ehf_dart col hρ hcol linkFaces hsymm hdisj hexact he cG b hqm
      rcases hm with rfl | rfl | rfl | rfl
      · simp only [boxProdDartEquiv_symm_inl_fst, Prod.ext_iff] at hqf
        have h1 : cG v = valB := hqf.1 ▸ hc_d
        have h2 : d = d_v := linkDart_unique hexact hqf.1 hd_mem; simp [h1, hqf.2, h2]
      · simp only [boxProdDartEquiv_symm_inr_fst, Prod.ext_iff] at hqf
        have hne_c : cG v ≠ valB := fun hc ↦ cG.valid d.adj (by rw [hqf.1, hc, hc_d])
        simp [hne_c, hqf.2, hqf.1]
      · simp only [boxProdDartEquiv_symm_inl_fst, Prod.ext_iff] at hqf
        change d.snd = v ∧ e.snd = w at hqf
        have hne_c : cG v ≠ valB := fun hc ↦ cG.valid d.adj (by rw [hqf.1, hc, hc_d])
        have hstep : rotationFacePerm G ρ d = d_v := linkDart_unique hexact
          (by rw [rotationFacePerm_fst hρ d, hqf.1]) (by rw [rotationFaceOf_facePerm]; exact hd_mem)
        have hd_eq : d = (rotationFacePerm G ρ)⁻¹ d_v := (Equiv.eq_symm_apply _).mpr hstep
        simp [hne_c, hqf.2 ▸ e.snd_ne_fst, hd_eq, hqf.2]
      · simp only [boxProdDartEquiv_symm_inr_fst, Prod.ext_iff] at hqf
        change d.fst = v ∧ e.snd = w at hqf
        have h1 : cG v = valB := hqf.1 ▸ hc_d
        simp [h1, hqf.2 ▸ e.snd_ne_fst, hqf.1]
    have huniq : ∀ q₁ q₂ : (G □ H).Dart, q₁.fst = (v, w) →
        rotationFaceOf (G □ H) ρ' q₁ ∈ edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b →
        q₂.fst = (v, w) →
        rotationFaceOf (G □ H) ρ' q₂ ∈ edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b →
        q₁ = q₂ := fun q₁ q₂ h1f h1m h2f h2m ↦ by rw [hcanon q₁ h1f h1m, hcanon q₂ h2f h2m]
    by_cases hc : cG v = valB
    · have hmem_f : rotationFaceOf (G □ H) ρ' (bInl G H d_v e.fst) ∈
          edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b :=
        Finset.mem_image.mpr ⟨d_v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hd_v_mem, by rw [hd_v_fst, hc]⟩, rfl⟩
      rcases hw with rfl | rfl
      · exact ⟨_, ⟨by simp [hd_v_fst], hmem_f⟩,
          fun q ⟨hfst, hmem⟩ ↦ huniq q _ hfst hmem (by simp [hd_v_fst]) hmem_f⟩
      · have h4 := (rotationFaceDegree_handleFourFace col hρ hcol linkFaces hsymm hdisj hexact
          he hd_v_mem).1
        have hq₃ : rotationFaceOf (G □ H) ρ' (bInr G H v e.symm) =
            rotationFaceOf (G □ H) ρ' (bInl G H d_v e.fst) :=
          (mem_rotationFaceDarts_iff (G □ H) ρ').mp (by rw [h4, ← hd_v_fst]; simp)
        exact ⟨_, ⟨by simp, hq₃ ▸ hmem_f⟩,
          fun q ⟨hfst, hmem⟩ ↦ huniq q _ hfst hmem (by simp) (hq₃ ▸ hmem_f)⟩
    · let d_pre := (rotationFacePerm G ρ)⁻¹ d_v
      have hd_pre_mem : rotationFaceOf G ρ d_pre ∈ linkFaces e := by
        dsimp only [d_pre]; rw [← rotationFaceOf_facePerm G ρ, perm_apply_inv]; exact hd_v_mem
      have hd_pre_snd : d_pre.snd = v := by
        rw [← rotationFacePerm_fst hρ d_pre]
        dsimp only [d_pre]; rw [perm_apply_inv]; exact hd_v_fst
      have hc_pre : cG d_pre.fst = valB := by
        have hne_v : (cG d_pre.fst).val ≠ (cG v).val :=
          Fin.val_ne_of_ne (by simpa [hd_pre_snd] using cG.valid d_pre.adj)
        have hne_b : (cG v).val ≠ valB.val := Fin.val_ne_of_ne hc
        have hlt1 := (cG d_pre.fst).isLt; have hlt2 := (cG v).isLt
        apply Fin.ext; cases b <;> dsimp [valB] at hne_b ⊢ <;> omega
      have hmem_f : rotationFaceOf (G □ H) ρ' (bInl G H d_pre e.fst) ∈
          edgeHalfFaces col ρ linkFaces hdisj hexact e he cG b :=
        Finset.mem_image.mpr
          ⟨d_pre, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_pre_mem, hc_pre⟩, rfl⟩
      have h4 := (rotationFaceDegree_handleFourFace col hρ hcol linkFaces hsymm hdisj hexact
        he hd_pre_mem).1
      rcases hw with rfl | rfl
      · have hq₁ : rotationFaceOf (G □ H) ρ' (bInr G H v e) =
            rotationFaceOf (G □ H) ρ' (bInl G H d_pre e.fst) :=
          (mem_rotationFaceDarts_iff (G □ H) ρ').mp (by rw [h4, ← hd_pre_snd]; simp)
        exact ⟨_, ⟨by simp, hq₁ ▸ hmem_f⟩,
          fun q ⟨hfst, hmem⟩ ↦ huniq q _ hfst hmem (by simp) (hq₁ ▸ hmem_f)⟩
      · have hq₂ : rotationFaceOf (G □ H) ρ' (bInl G H d_pre.symm e.snd) =
            rotationFaceOf (G □ H) ρ' (bInl G H d_pre e.fst) :=
          (mem_rotationFaceDarts_iff (G □ H) ρ').mp (by rw [h4]; simp)
        exact ⟨_, ⟨by simp [hd_pre_snd], hq₂ ▸ hmem_f⟩,
          fun q ⟨hfst, hmem⟩ ↦ huniq q _ hfst hmem (by simp [hd_pre_snd]) (hq₂ ▸ hmem_f)⟩

/-- Exact outgoing-dart characterization for `copyUntouchedFaces`. -/
theorem copyUntouchedFaces_dart_at_vertex [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    {w : W} {S : Finset (RotationFace G ρ)}
    (hS : VertexExactFaces G ρ S) (hS_disj : ∀ e : H.Dart, e.fst = w → Disjoint S (linkFaces e))
    (v : V) (w' : W) :
    (∀ q : (G □ H).Dart, q.fst = (v, w') →
      rotationFaceOf (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) q ∈
        copyUntouchedFaces col ρ linkFaces hdisj hexact w S → w' = w) ∧
    (w' = w → ∃! q : (G □ H).Dart, q.fst = (v, w') ∧
      rotationFaceOf (G □ H) (linkSpliceRot ρ col linkFaces hdisj hexact) q ∈
        copyUntouchedFaces col ρ linkFaces hdisj hexact w S) := by
  refine ⟨fun q hqf hqm ↦ by
    obtain ⟨_, _, rfl⟩ := mem_cuf_dart col linkFaces hdisj hexact hS_disj hqm
    rw [boxProdDartEquiv_symm_inl_fst] at hqf
    exact (Prod.ext_iff.mp hqf).2.symm, fun hw ↦ ?_⟩
  subst w'; obtain ⟨d_v, ⟨hd_fst, hd_mem⟩, _⟩ := hS v; cases hcw : col w
  · refine ⟨bInl G H d_v w, ⟨by simp [hd_fst],
      Finset.mem_image.mpr ⟨d_v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_mem⟩,
        by simp [hcw]⟩⟩, fun q ⟨hqf, hqm⟩ ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_cuf_dart col linkFaces hdisj hexact hS_disj hqm
    simp only [hcw, Bool.false_eq_true, ↓reduceIte, boxProdDartEquiv_symm_inl_fst,
      Prod.ext_iff] at hqf
    rw [hS.unique_dart (hqf.1.trans hd_fst.symm) hy hd_mem, hcw]; simp
  · let y₀ := (rotationFacePerm G ρ)⁻¹ d_v
    have hy₀_mem : rotationFaceOf G ρ y₀ ∈ S := by
      dsimp only [y₀]; rw [← rotationFaceOf_facePerm G ρ, perm_apply_inv]; exact hd_mem
    have hy₀_snd : y₀.snd = v := by
      rw [← rotationFacePerm_fst hρ y₀]; dsimp only [y₀]; rw [perm_apply_inv]; exact hd_fst
    refine ⟨bInl G H y₀.symm w, ⟨by simp [hy₀_snd],
      Finset.mem_image.mpr ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀_mem⟩,
        by simp [hcw]⟩⟩, fun q ⟨hqf, hqm⟩ ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_cuf_dart col linkFaces hdisj hexact hS_disj hqm
    simp only [hcw, ↓reduceIte, boxProdDartEquiv_symm_inl_fst, Prod.ext_iff] at hqf
    have hrot_fst : (rotationFacePerm G ρ y).fst = v := by
      rw [rotationFacePerm_apply, hρ.fst_inv_apply]; exact hqf.1
    have hy' : y = y₀ := (Equiv.eq_symm_apply _).mpr
      (hS.unique_dart (hrot_fst.trans hd_fst.symm) (by rwa [rotationFaceOf_facePerm]) hd_mem)
    simp [hy', hcw]

/-- Combining `edgeHalfFaces` over a vertex-disjoint matching `E` and `copyUntouchedFaces` over
`W_untouched` covering `W` produces a `VertexExactFaces` family on `(G □ H, linkSpliceRot)`. -/
theorem vertexExactFaces_biUnion_edgeHalf_copyUntouched [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    (linkFaces : H.Dart → Finset (RotationFace G ρ))
    (hsymm : ∀ e : H.Dart, linkFaces e.symm = linkFaces e)
    (hdisj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (linkFaces e₁) (linkFaces e₂))
    (hexact : ∀ e : H.Dart, VertexExactFaces G ρ (linkFaces e))
    (E : Finset H.Dart) (hE_col : ∀ e ∈ E, col e.fst = false)
    (hE_disj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      Disjoint ({e₁.fst, e₁.snd} : Finset W) {e₂.fst, e₂.snd})
    (cG : G.Coloring (Fin 2)) (b : H.Dart → Bool) (W_untouched : Finset W)
    (hEW_disj : ∀ e ∈ E, e.fst ∉ W_untouched ∧ e.snd ∉ W_untouched)
    (S : W → Finset (RotationFace G ρ)) (hS_exact : ∀ w ∈ W_untouched, VertexExactFaces G ρ (S w))
    (hS_disj : ∀ w ∈ W_untouched, ∀ e : H.Dart, e.fst = w → Disjoint (S w) (linkFaces e))
    (hcover : ∀ w : W, (∃ e ∈ E, w = e.fst ∨ w = e.snd) ∨ w ∈ W_untouched) :
    let ρ' := linkSpliceRot ρ col linkFaces hdisj hexact
    let facesE := E.attach.biUnion fun e ↦
      edgeHalfFaces col ρ linkFaces hdisj hexact e.1 (hE_col e.1 e.2) cG (b e.1)
    let facesW := W_untouched.biUnion fun w ↦
      copyUntouchedFaces col ρ linkFaces hdisj hexact w (S w)
    VertexExactFaces (G □ H) ρ' (facesE ∪ facesW) := by
  intro ρ' facesE facesW ⟨v, w⟩
  have locate : ∀ q : (G □ H).Dart, q.fst = (v, w) →
      rotationFaceOf (G □ H) ρ' q ∈ facesE ∪ facesW →
      (∃ e ∈ E, ∃ he, (w = e.fst ∨ w = e.snd) ∧ rotationFaceOf (G □ H) ρ' q ∈
        edgeHalfFaces col ρ linkFaces hdisj hexact e he cG (b e)) ∨
      (w ∈ W_untouched ∧ rotationFaceOf (G □ H) ρ' q ∈
        copyUntouchedFaces col ρ linkFaces hdisj hexact w (S w)) := fun q hqf hqm ↦ by
    rcases Finset.mem_union.mp hqm with hmE | hmW
    · obtain ⟨⟨e, heE⟩, _, hme⟩ := Finset.mem_biUnion.mp hmE
      exact Or.inl ⟨e, heE, hE_col e heE, (edgeHalfFaces_dart_at_vertex col hρ hcol linkFaces hsymm
        hdisj hexact (hE_col e heE) cG (b e) v w).1 q hqf hme, hme⟩
    · obtain ⟨w', hw', hmw⟩ := Finset.mem_biUnion.mp hmW
      obtain rfl := (copyUntouchedFaces_dart_at_vertex col hρ linkFaces hdisj hexact
        (hS_exact w' hw') (hS_disj w' hw') v w).1 q hqf hmw
      exact Or.inr ⟨hw', hmw⟩
  have huniq : ∀ q₁ q₂ : (G □ H).Dart, q₁.fst = (v, w) →
      rotationFaceOf (G □ H) ρ' q₁ ∈ facesE ∪ facesW → q₂.fst = (v, w) →
      rotationFaceOf (G □ H) ρ' q₂ ∈ facesE ∪ facesW → q₁ = q₂ := fun q₁ q₂ h1f h1m h2f h2m ↦ by
    rcases locate q₁ h1f h1m with ⟨e₁, he₁, _, hw₁, hm₁⟩ | ⟨hw₁, hm₁⟩ <;>
      rcases locate q₂ h2f h2m with ⟨e₂, he₂, _, hw₂, hm₂⟩ | ⟨hw₂, hm₂⟩
    · have heq : e₁ = e₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hE_disj e₁ he₁ e₂ he₂ hne)
          (by simpa using hw₁ : w ∈ ({e₁.fst, e₁.snd} : Finset W))
          (by simpa using hw₂ : w ∈ ({e₂.fst, e₂.snd} : Finset W))
      subst heq
      obtain ⟨_, _, hq_u⟩ := (edgeHalfFaces_dart_at_vertex col hρ hcol linkFaces hsymm hdisj hexact
        (hE_col e₁ he₁) cG (b e₁) v w).2 hw₁
      exact (hq_u q₁ ⟨h1f, hm₁⟩).trans (hq_u q₂ ⟨h2f, hm₂⟩).symm
    · rcases hw₁ with rfl | rfl <;>
        [exact ((hEW_disj e₁ he₁).1 hw₂).elim; exact ((hEW_disj e₁ he₁).2 hw₂).elim]
    · rcases hw₂ with rfl | rfl <;>
        [exact ((hEW_disj e₂ he₂).1 hw₁).elim; exact ((hEW_disj e₂ he₂).2 hw₁).elim]
    · obtain ⟨_, _, hq_u⟩ := (copyUntouchedFaces_dart_at_vertex col hρ linkFaces hdisj hexact
        (hS_exact w hw₁) (hS_disj w hw₁) v w).2 rfl
      exact (hq_u q₁ ⟨h1f, hm₁⟩).trans (hq_u q₂ ⟨h2f, hm₂⟩).symm
  rcases hcover w with ⟨e, heE, hw⟩ | hw
  · obtain ⟨q, ⟨hqf, hqm⟩, _⟩ := (edgeHalfFaces_dart_at_vertex col hρ hcol linkFaces hsymm hdisj
      hexact (hE_col e heE) cG (b e) v w).2 hw
    have hmem : rotationFaceOf (G □ H) ρ' q ∈ facesE ∪ facesW := Finset.mem_union.mpr
      (Or.inl (Finset.mem_biUnion.mpr ⟨⟨e, heE⟩, Finset.mem_attach _ _, hqm⟩))
    exact ⟨q, ⟨hqf, hmem⟩, fun q' ⟨hq'f, hq'm⟩ ↦ huniq q' q hq'f hq'm hqf hmem⟩
  · obtain ⟨q, ⟨hqf, hqm⟩, _⟩ := (copyUntouchedFaces_dart_at_vertex col hρ linkFaces hdisj hexact
      (hS_exact w hw) (hS_disj w hw) v w).2 rfl
    have hmem : rotationFaceOf (G □ H) ρ' q ∈ facesE ∪ facesW := Finset.mem_union.mpr
      (Or.inr (Finset.mem_biUnion.mpr ⟨w, hw, hqm⟩))
    exact ⟨q, ⟨hqf, hmem⟩, fun q' ⟨hq'f, hq'm⟩ ↦ huniq q' q hq'f hq'm hqf hmem⟩

end LinkFaceOps

end LinkSplice

end Papers.arxiv_2405_05368
