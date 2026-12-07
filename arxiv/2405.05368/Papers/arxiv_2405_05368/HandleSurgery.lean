module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05368.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Handle Surgery, Vertex-Exact Face Sets, and Quadrilateral Embeddings

Foundational handle-addition surgery, vertex-exact face-set machinery, and 2-cell quadrilateral
embedding genus formulas for Marietta Galea and John Baptist Gauci, *"The minimum orientable genus
of the repeated Cartesian product of graphs"* (`arXiv:2405.05368v2`, `GaleaGauci-final-arxiv.tex`):

1. **Quadrilateral 2-cell embeddings** (`HasQuadEmbedding`, `graphGenus_eq_of_hasQuadEmbedding`):
   bundles connectedness, non-emptiness of the dart set, and existence of a quadrilateral rotation
   system, deriving the bipartite quadrilateral genus formula directly from `G.IsBipartite` and
   `HasQuadEmbedding G`.
2. **Vertex-exact face families and isomorphism transport** (`VertexExactFaces`, `isoDartEquiv`,
   `isoFaceEquiv`), **multi-anchor permutation splicing** (`multiSplicePerm`), and **Cartesian
   box-product dart decomposition** (`boxProdDartEquiv`).
3. **Four-edge handle addition** (`handleAddGraph`, `handleAddRot`, `additionalQuadFaces`):
   attaching a four-edge handle between two vertex-disjoint, non-adjacent quadrilateral faces yields
   a valid graph rotation system with two additional quadrilateral faces and increases the rotation
   genus by `1` when `G` is connected.

## Main declarations

* `Papers.arxiv_2405_05368.HasQuadEmbedding`, `graphGenus_eq_of_hasQuadEmbedding`: existence of
  an orientable 2-cell quadrilateral embedding and the resulting bipartite genus formula.
* `Papers.arxiv_2405_05368.permCongr_inv_apply`, `sameCycle_permCongr_iff_aux`,
  `rotationFaceDarts_eq_of_four_cycle`, `face_degree_lift_of_step`: permutation conjugation and
  facial 4-cycle / degree-lifting lemmas.
* `Papers.arxiv_2405_05368.VertexExactFaces`, `isoDartEquiv`, `isoFaceEquiv`: vertex-covering
  disjoint face families and transport of rotation faces along graph isomorphisms.
* `Papers.arxiv_2405_05368.multiSplicePerm`, `boxProdDartEquiv`: cycle splicing at injective
  anchors and dart decomposition of `G □ H`.
* `Papers.arxiv_2405_05368.handleAddGraph`, `handleAddRot`, `additionalQuadFaces`: four-edge
  handle surgery between two quadrilateral faces.

## Source correspondence (`arXiv:2405.05368v2`, `GaleaGauci-final-arxiv.tex`)

* Section 1 (L156): `HasQuadEmbedding`.
* Lemma `\label{thm:genus}` (L209–215): `graphGenus_eq_of_hasQuadEmbedding`.
* Lemma `\label{additionalQuadFaces}` (L240–246): `handleAddGraph`, `handleAddRot`,
  `additionalQuadFaces`.

## Formalization Notes

* Lemma `\label{thm:genus}` (L209–211) omits connectedness and `Nonempty G.Dart` (bundled into
  `HasQuadEmbedding`).
-/

public section

namespace Papers.arxiv_2405_05368

open SimpleGraph Equiv Equiv.Perm

section QuadEmbedding

/-- A finite graph `G` admits an orientable 2-cell quadrilateral embedding if `G` is connected,
has at least one dart, and admits a quadrilateral rotation system. -/
@[expose] def HasQuadEmbedding {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ Nonempty G.Dart ∧ ∃ ρ : Perm G.Dart, IsQuadRotation G ρ

/-- Definitional unfolding of `HasQuadEmbedding`. -/
theorem hasQuadEmbedding_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasQuadEmbedding G =
      (G.Connected ∧ Nonempty G.Dart ∧ ∃ ρ : Perm G.Dart, IsQuadRotation G ρ) := rfl

/-- Characterization of `HasQuadEmbedding`. -/
@[simp] theorem hasQuadEmbedding_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasQuadEmbedding G ↔
      G.Connected ∧ Nonempty G.Dart ∧ ∃ ρ : Perm G.Dart, IsQuadRotation G ρ := Iff.rfl

/-- Every finite bipartite graph admitting an orientable 2-cell quadrilateral embedding satisfies
`4 * G.graphGenus + 2 * Fintype.card V = 4 + G.edgeFinset.card` and
`(G.graphGenus : ℚ) = 1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2`. -/
theorem graphGenus_eq_of_hasQuadEmbedding {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hquad : HasQuadEmbedding G) :
    4 * G.graphGenus + 2 * Fintype.card V = 4 + G.edgeFinset.card ∧
      (G.graphGenus : ℚ) = 1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2 := by
  obtain ⟨hconn, hd, ρ, hρ⟩ := hquad
  have h := graphGenus_eq_of_isQuadRotation hconn hd hbip hρ
  exact ⟨h.1, h.2.2⟩

end QuadEmbedding

section Helpers

private lemma perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  Equiv.apply_symm_apply σ x

private lemma perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  Equiv.symm_apply_apply σ x

private lemma permCongr_one_aux {X Y : Type*} (e : X ≃ Y) : e.permCongr 1 = 1 :=
  Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]

private lemma permCongr_inv_aux {X Y : Type*} (e : X ≃ Y) (g : Perm X) :
    e.permCongr g⁻¹ = (e.permCongr g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← Equiv.permCongr_mul, mul_inv_cancel, permCongr_one_aux])

private lemma permCongr_zpow_aux {X Y : Type*} (e : X ≃ Y) (g : Perm X) (k : ℤ) :
    e.permCongr (g ^ k) = e.permCongr g ^ k := by
  induction k using Int.induction_on with
  | zero => simpa using permCongr_one_aux e
  | succ _ ih => rw [zpow_add, zpow_one, zpow_add, zpow_one, Equiv.permCongr_mul, ih]
  | pred _ ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
      Equiv.permCongr_mul, ih, permCongr_inv_aux]

/-- Evaluating the inverse of a conjugated permutation `e.permCongr σ` on `e x`. -/
theorem permCongr_inv_apply {X Y : Type*} (e : X ≃ Y) (σ : Perm X) (x : X) :
    (e.permCongr σ)⁻¹ (e x) = e (σ⁻¹ x) := by
  rw [← permCongr_inv_aux, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Cycle equivalence under `e.permCongr ρ` pulls back along `e.symm`. -/
theorem sameCycle_permCongr_iff_aux {X Y : Type*} (e : X ≃ Y) (ρ : Perm X) (a b : Y) :
    (e.permCongr ρ).SameCycle a b ↔ ρ.SameCycle (e.symm a) (e.symm b) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have hk' : (e.permCongr ρ ^ k) a = b := hk; rw [← permCongr_zpow_aux] at hk'
    simpa [Equiv.permCongr_apply] using congrArg e.symm hk'
  · rw [← permCongr_zpow_aux]; simpa [Equiv.permCongr_apply] using congrArg e hk

private lemma zpow_succ_apply {α : Type*} (σ : Perm α) (n : ℕ) (x : α) :
    (σ ^ ((n : ℤ) + 1)) x = σ ((σ ^ (n : ℤ)) x) := by
  rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]

private lemma zpow_pred_apply {α : Type*} (σ : Perm α) (n : ℕ) (x : α) :
    (σ ^ (-(n : ℤ) - 1)) x = σ⁻¹ ((σ ^ (-(n : ℤ))) x) := by
  rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]

/-- Four pairwise distinct darts forming a closed 4-step cycle under `rotationFacePerm G ρ`
constitute a face of degree `4` with dart set `{q₀, q₁, q₂, q₃}`. -/
theorem rotationFaceDarts_eq_of_four_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {q₀ q₁ q₂ q₃ : G.Dart}
    (h01 : rotationFacePerm G ρ q₀ = q₁) (h12 : rotationFacePerm G ρ q₁ = q₂)
    (h23 : rotationFacePerm G ρ q₂ = q₃) (h30 : rotationFacePerm G ρ q₃ = q₀)
    (h01ne : q₀ ≠ q₁) (h02ne : q₀ ≠ q₂) (h03ne : q₀ ≠ q₃)
    (h12ne : q₁ ≠ q₂) (h13ne : q₁ ≠ q₃) (h23ne : q₂ ≠ q₃) :
    rotationFaceDarts G ρ (rotationFaceOf G ρ q₀) = {q₀, q₁, q₂, q₃} ∧
      rotationFaceDegree G ρ (rotationFaceOf G ρ q₀) = 4 := by
  let φ := rotationFacePerm G ρ; let S : Finset G.Dart := {q₀, q₁, q₂, q₃}
  have hstep : ∀ x ∈ S, φ x ∈ S := fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [φ, h01, h12, h23, h30]
  have hstep_inv : ∀ x ∈ S, φ⁻¹ x ∈ S := fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by rw [← h30]; exact perm_inv_apply φ q₃)))
    · exact Or.inl (by rw [← h01]; exact perm_inv_apply φ q₀)
    · exact Or.inr (Or.inl (by rw [← h12]; exact perm_inv_apply φ q₁))
    · exact Or.inr (Or.inr (Or.inl (by rw [← h23]; exact perm_inv_apply φ q₂)))
  have hpow : ∀ k : ℤ, (φ ^ k) q₀ ∈ S := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp [S]
    | succ _ ih => rw [zpow_succ_apply]; exact hstep _ ih
    | pred _ ih => rw [zpow_pred_apply]; exact hstep_inv _ ih
  have hdarts : rotationFaceDarts G ρ (rotationFaceOf G ρ q₀) = S := by
    ext x; rw [mem_rotationFaceDarts_iff, rotationFaceOf_eq_iff, sameCycle_comm]
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ hpow k, fun hx ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SameCycle.refl φ _
    · exact ⟨1, by simpa using h01⟩
    · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add, zpow_one, Perm.mul_apply, h01, h12]⟩
    · exact ⟨3, by rw [show (3 : ℤ) = 1 + (1 + 1) by rfl, zpow_add, zpow_one, Perm.mul_apply,
        zpow_add, zpow_one, Perm.mul_apply, h01, h12, h23]⟩
  have hcard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [*]
  exact ⟨hdarts, by rw [rotationFaceDegree_def, hdarts, hcard]⟩

/-- An injective dart map `f` intertwining facial steps on a face `F₀` (either preserving or
reversing facial orientation according to `hinv`) identifies the lifted face orbit and preserves
its degree. -/
theorem face_degree_lift_of_step {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {ρ₁ : Perm G₁.Dart} {ρ₂ : Perm G₂.Dart}
    (f : G₁.Dart ↪ G₂.Dart) (F₀ : RotationFace G₁ ρ₁) (hinv : Bool)
    (hstep : ∀ x : G₁.Dart, rotationFaceOf G₁ ρ₁ x = F₀ → rotationFacePerm G₂ ρ₂ (f x) =
      f ((if hinv then (rotationFacePerm G₁ ρ₁)⁻¹ else rotationFacePerm G₁ ρ₁) x))
    {x₀ : G₁.Dart} (hx₀ : rotationFaceOf G₁ ρ₁ x₀ = F₀) :
    (∀ q : G₂.Dart, rotationFaceOf G₂ ρ₂ q = rotationFaceOf G₂ ρ₂ (f x₀) ↔
      ∃ y : G₁.Dart, rotationFaceOf G₁ ρ₁ y = F₀ ∧ f y = q) ∧
    rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (f x₀)) = rotationFaceDegree G₁ ρ₁ F₀ := by
  let φ₁ := rotationFacePerm G₁ ρ₁; let φ₂ := rotationFacePerm G₂ ρ₂
  let ψ : Perm G₁.Dart := if hinv then φ₁⁻¹ else φ₁
  have hψ_face : ∀ y, rotationFaceOf G₁ ρ₁ y = F₀ → rotationFaceOf G₁ ρ₁ (ψ y) = F₀ :=
    fun y hy ↦ by
      cases hinv
      · exact (rotationFaceOf_facePerm G₁ ρ₁ y).trans hy
      · rw [show ψ y = φ₁⁻¹ y from rfl, ← rotationFaceOf_facePerm G₁ ρ₁, perm_apply_inv]; exact hy
  have hψ_inv : ∀ y, rotationFaceOf G₁ ρ₁ y = F₀ → rotationFaceOf G₁ ρ₁ (ψ⁻¹ y) = F₀ :=
    fun y hy ↦ by
      cases hinv
      · rw [show ψ⁻¹ y = φ₁⁻¹ y from rfl, ← rotationFaceOf_facePerm G₁ ρ₁, perm_apply_inv]; exact hy
      · rw [show ψ⁻¹ y = φ₁ y from rfl]; exact (rotationFaceOf_facePerm G₁ ρ₁ y).trans hy
  have hpow : ∀ k : ℤ, (φ₂ ^ k) (f x₀) = f ((ψ ^ k) x₀) ∧ rotationFaceOf G₁ ρ₁ ((ψ ^ k) x₀) = F₀ :=
    fun k ↦ by
      induction k using Int.induction_on with
      | zero => exact ⟨rfl, hx₀⟩
      | succ n ih =>
        exact ⟨by rw [zpow_succ_apply, ih.1, hstep _ ih.2, ← zpow_succ_apply],
          by rw [zpow_succ_apply]; exact hψ_face _ ih.2⟩
      | pred n ih =>
        have hz' := hψ_inv _ ih.2
        have hst := (hstep _ hz').trans (congrArg f (perm_apply_inv ψ _))
        exact ⟨by rw [zpow_pred_apply, ih.1, ← hst, perm_inv_apply φ₂ _, ← zpow_pred_apply],
          by rw [zpow_pred_apply]; exact hz'⟩
  have hchar : ∀ q : G₂.Dart, rotationFaceOf G₂ ρ₂ q = rotationFaceOf G₂ ρ₂ (f x₀) ↔
      ∃ y : G₁.Dart, rotationFaceOf G₁ ρ₁ y = F₀ ∧ f y = q := fun q ↦ by
    rw [rotationFaceOf_eq_iff, sameCycle_comm]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨(ψ ^ k) x₀, (hpow k).2, (hpow k).1.symm.trans hk⟩, fun ⟨y, hy, hyq⟩ ↦ ?_⟩
    subst hyq; obtain ⟨k, hk⟩ := ((rotationFaceOf_eq_iff G₁ ρ₁).mp (hy.trans hx₀.symm)).symm
    have hk' : (ψ ^ (if hinv then -k else k)) x₀ = y := by
      cases hinv; · exact hk
      · rw [show ψ = φ₁⁻¹ from rfl, show (if true then -k else k) = -k from rfl,
          inv_zpow, zpow_neg, inv_inv, hk]
    exact ⟨if hinv then -k else k, (hpow _).1.trans (congrArg f hk')⟩
  refine ⟨hchar, ?_⟩
  rw [eq_comm, rotationFaceDegree_def, rotationFaceDegree_def]
  refine Finset.card_bij (fun y _ ↦ f y)
    (fun y hy ↦ (mem_rotationFaceDarts_iff G₂ ρ₂).mpr
      ((hchar (f y)).mpr ⟨y, (mem_rotationFaceDarts_iff G₁ ρ₁).mp hy, rfl⟩))
    (fun _ _ _ _ h ↦ f.injective h) (fun q hq ↦ by
      obtain ⟨y, hy, rfl⟩ := (hchar q).mp ((mem_rotationFaceDarts_iff G₂ ρ₂).mp hq)
      exact ⟨y, (mem_rotationFaceDarts_iff G₁ ρ₁).mpr hy, rfl⟩)

end Helpers

/-! ### 1. Vertex-Exact Face Sets and Isomorphism Transport -/

section VertexExact

/-- Every vertex `v : V` has a unique outgoing dart `d` (`d.fst = v`) on a face in `S`. -/
@[expose] def VertexExactFaces {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart)
    (S : Finset (RotationFace G ρ)) : Prop :=
  ∀ v : V, ∃! d : G.Dart, d.fst = v ∧ rotationFaceOf G ρ d ∈ S

/-- Definitional unfolding of `VertexExactFaces`. -/
theorem vertexExactFaces_def {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart)
    (S : Finset (RotationFace G ρ)) :
    VertexExactFaces G ρ S =
      (∀ v : V, ∃! d : G.Dart, d.fst = v ∧ rotationFaceOf G ρ d ∈ S) := rfl

/-- Characterization of `VertexExactFaces`. -/
@[simp] theorem vertexExactFaces_iff {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart)
    (S : Finset (RotationFace G ρ)) :
    VertexExactFaces G ρ S ↔
      ∀ v : V, ∃! d : G.Dart, d.fst = v ∧ rotationFaceOf G ρ d ∈ S := Iff.rfl

/-- Uniqueness of the outgoing dart at a vertex belonging to a vertex-exact face set. -/
theorem VertexExactFaces.unique_dart {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    {S : Finset (RotationFace G ρ)} (hS : VertexExactFaces G ρ S) {d₁ d₂ : G.Dart}
    (hfst : d₁.fst = d₂.fst) (hd₁ : rotationFaceOf G ρ d₁ ∈ S)
    (hd₂ : rotationFaceOf G ρ d₂ ∈ S) : d₁ = d₂ := by
  obtain ⟨_, _, huniq⟩ := hS d₁.fst
  exact (huniq d₁ ⟨rfl, hd₁⟩).trans (huniq d₂ ⟨hfst.symm, hd₂⟩).symm

/-- The sum of face degrees over a vertex-exact face set equals `|V|`. -/
theorem VertexExactFaces.sum_rotationFaceDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {S : Finset (RotationFace G ρ)}
    (hS : VertexExactFaces G ρ S) :
    ∑ f ∈ S, rotationFaceDegree G ρ f = Fintype.card V := by
  have hdisj : (S : Set (RotationFace G ρ)).PairwiseDisjoint (rotationFaceDarts G ρ) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hd₁ hd₂ ↦ by
      rw [mem_rotationFaceDarts_iff] at hd₁ hd₂; exact hne (hd₁.symm.trans hd₂)
  rw [show ∑ f ∈ S, rotationFaceDegree G ρ f = (S.biUnion (rotationFaceDarts G ρ)).card by
    simp only [rotationFaceDegree_def]; exact (Finset.card_biUnion hdisj).symm]
  refine Finset.card_bij (fun d _ ↦ d.fst) (fun _ _ ↦ Finset.mem_univ _) (fun _ hd₁ _ hd₂ hfst ↦ by
    obtain ⟨_, hf₁, hm₁⟩ := Finset.mem_biUnion.mp hd₁
    obtain ⟨_, hf₂, hm₂⟩ := Finset.mem_biUnion.mp hd₂; rw [mem_rotationFaceDarts_iff] at hm₁ hm₂
    exact hS.unique_dart hfst (hm₁.symm ▸ hf₁) (hm₂.symm ▸ hf₂)) (fun v _ ↦ by
    obtain ⟨d, ⟨hd1, hd2⟩, _⟩ := hS v
    exact ⟨d, Finset.mem_biUnion.mpr ⟨_, hd2, (mem_rotationFaceDarts_iff G ρ).mpr rfl⟩, hd1⟩)

/-- If every face in a vertex-exact face set `S` has degree `4`, then `4 * S.card = |V|`. -/
theorem VertexExactFaces.quad_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {S : Finset (RotationFace G ρ)}
    (hS : VertexExactFaces G ρ S) (h4 : ∀ f ∈ S, rotationFaceDegree G ρ f = 4) :
    4 * S.card = Fintype.card V := by
  have hsum := hS.sum_rotationFaceDegree
  rwa [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm] at hsum

/-- Any two distinct faces in a vertex-exact face set are vertex-disjoint on their dart tails. -/
theorem VertexExactFaces.vertex_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {S : Finset (RotationFace G ρ)}
    (hS : VertexExactFaces G ρ S) {f₁ f₂ : RotationFace G ρ}
    (hf₁ : f₁ ∈ S) (hf₂ : f₂ ∈ S) (hne : f₁ ≠ f₂) :
    Disjoint ((rotationFaceDarts G ρ f₁).image fun d : G.Dart ↦ d.fst)
      ((rotationFaceDarts G ρ f₂).image fun d : G.Dart ↦ d.fst) := by
  rw [Finset.disjoint_left]; intro _ hv₁ hv₂
  obtain ⟨_, hd₁, rfl⟩ := Finset.mem_image.mp hv₁
  obtain ⟨_, hd₂, hfst⟩ := Finset.mem_image.mp hv₂; rw [mem_rotationFaceDarts_iff] at hd₁ hd₂
  exact hne (hd₁.symm.trans ((congrArg (rotationFaceOf G ρ)
    (hS.unique_dart hfst.symm (hd₁.symm ▸ hf₁) (hd₂.symm ▸ hf₂))).trans hd₂))

end VertexExact

section VertexExactIso

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)

/-- Canonical equivalence on darts induced by a graph isomorphism `e : G₁ ≃g G₂`. -/
@[expose] def isoDartEquiv : G₁.Dart ≃ G₂.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
  left_inv _ := Dart.ext _ _ (by simp); right_inv _ := Dart.ext _ _ (by simp)

/-- Tail vertex of `isoDartEquiv e d`. -/
@[simp] theorem isoDartEquiv_apply_fst (d : G₁.Dart) : (isoDartEquiv e d).fst = e d.fst := rfl
/-- Head vertex of `isoDartEquiv e d`. -/
@[simp] theorem isoDartEquiv_apply_snd (d : G₁.Dart) : (isoDartEquiv e d).snd = e d.snd := rfl
/-- Tail vertex of `(isoDartEquiv e).symm d`. -/
@[simp] theorem isoDartEquiv_symm_apply_fst (d : G₂.Dart) :
    ((isoDartEquiv e).symm d).fst = e.symm d.fst := rfl
/-- Head vertex of `(isoDartEquiv e).symm d`. -/
@[simp] theorem isoDartEquiv_symm_apply_snd (d : G₂.Dart) :
    ((isoDartEquiv e).symm d).snd = e.symm d.snd := rfl
/-- Dart reversal commutes with `isoDartEquiv`. -/
@[simp] theorem isoDartEquiv_dartSymm (d : G₁.Dart) :
    isoDartEquiv e d.symm = (isoDartEquiv e d).symm := Dart.ext _ _ rfl

/-- Facial-cycle equivalence under graph isomorphism `e : G₁ ≃g G₂`. -/
theorem rotationFace_sameCycle_iso (ρ : Perm G₁.Dart) (d₁ d₂ : G₁.Dart) :
    (rotationFacePerm G₂ ((isoDartEquiv e).permCongr ρ)).SameCycle
        (isoDartEquiv e d₁) (isoDartEquiv e d₂) ↔ (rotationFacePerm G₁ ρ).SameCycle d₁ d₂ := by
  have hp : rotationFacePerm G₂ ((isoDartEquiv e).permCongr ρ) =
      (isoDartEquiv e).permCongr (rotationFacePerm G₁ ρ) := Equiv.ext fun d ↦ by
    rw [rotationFacePerm_apply, ← permCongr_inv_aux, Equiv.permCongr_apply, Equiv.permCongr_apply,
      rotationFacePerm_apply]
    exact congrArg (isoDartEquiv e) (congrArg (ρ⁻¹ : Perm G₁.Dart) (Dart.ext _ _ rfl))
  rw [hp, sameCycle_permCongr_iff_aux, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Transport of faces along a graph isomorphism `e : G₁ ≃g G₂`. -/
@[expose] def isoFaceEquiv (ρ : Perm G₁.Dart) :
    RotationFace G₁ ρ ≃ RotationFace G₂ ((isoDartEquiv e).permCongr ρ) where
  toFun := Quotient.map (isoDartEquiv e) fun _ _ h ↦ (rotationFace_sameCycle_iso e ρ _ _).mpr h
  invFun := Quotient.map (isoDartEquiv e).symm fun a b h ↦ by
    change (rotationFacePerm G₂ ((isoDartEquiv e).permCongr ρ)).SameCycle a b at h
    rw [← Equiv.apply_symm_apply (isoDartEquiv e) a, ← Equiv.apply_symm_apply (isoDartEquiv e) b]
      at h; exact (rotationFace_sameCycle_iso e ρ _ _).mp h
  left_inv q := Quotient.inductionOn q fun _ ↦
    (rotationFaceOf_eq_iff G₁ ρ).mpr (by rw [Equiv.symm_apply_apply])
  right_inv q := Quotient.inductionOn q fun _ ↦
    (rotationFaceOf_eq_iff G₂ _).mpr (by rw [Equiv.apply_symm_apply])

/-- Evaluation of `isoFaceEquiv` on `rotationFaceOf`. -/
@[simp] theorem isoFaceEquiv_rotationFaceOf (ρ : Perm G₁.Dart) (d : G₁.Dart) :
    isoFaceEquiv e ρ (rotationFaceOf G₁ ρ d) =
      rotationFaceOf G₂ ((isoDartEquiv e).permCongr ρ) (isoDartEquiv e d) := rfl

/-- Graph isomorphism preserves `IsGraphRotation`. -/
theorem isGraphRotation_iso {ρ : Perm G₁.Dart} (hρ : IsGraphRotation G₁ ρ) :
    IsGraphRotation G₂ ((isoDartEquiv e).permCongr ρ) := fun _ _ ↦ by
  rw [sameCycle_permCongr_iff_aux, hρ, isoDartEquiv_symm_apply_fst,
    isoDartEquiv_symm_apply_fst, e.symm.injective.eq_iff]

/-- Graph isomorphism preserves face degrees via `isoFaceEquiv`. -/
theorem rotationFaceDegree_isoFaceEquiv [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (ρ : Perm G₁.Dart) (f : RotationFace G₁ ρ) :
    rotationFaceDegree G₂ ((isoDartEquiv e).permCongr ρ) (isoFaceEquiv e ρ f) =
      rotationFaceDegree G₁ ρ f := by
  rw [rotationFaceDegree_def, rotationFaceDegree_def]
  refine Finset.card_bij (fun d _ ↦ (isoDartEquiv e).symm d) (fun d hd ↦ ?_)
    (fun _ _ _ _ h ↦ (isoDartEquiv e).symm.injective h) (fun d hd ↦ ?_)
  · rw [mem_rotationFaceDarts_iff] at hd ⊢
    exact (isoFaceEquiv e ρ).injective (by
      rw [isoFaceEquiv_rotationFaceOf, Equiv.apply_symm_apply]; exact hd)
  · rw [mem_rotationFaceDarts_iff] at hd; refine ⟨isoDartEquiv e d, ?_, Equiv.symm_apply_apply _ _⟩
    rw [mem_rotationFaceDarts_iff, ← hd, isoFaceEquiv_rotationFaceOf]

/-- Graph isomorphism preserves `IsQuadRotation`. -/
theorem isQuadRotation_iso [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {ρ : Perm G₁.Dart} (hquad : IsQuadRotation G₁ ρ) :
    IsQuadRotation G₂ ((isoDartEquiv e).permCongr ρ) := by
  refine ⟨isGraphRotation_iso e hquad.isGraphRotation, fun f ↦ ?_⟩
  obtain ⟨f₀, rfl⟩ := (isoFaceEquiv e ρ).surjective f
  rw [rotationFaceDegree_isoFaceEquiv]; exact hquad.faceDegree_eq_four f₀

/-- Transfer of `VertexExactFaces` along a graph isomorphism `e : G₁ ≃g G₂`. -/
theorem VertexExactFaces.iso [Fintype V₂] [DecidableEq V₂] [DecidableRel G₂.Adj] {ρ : Perm G₁.Dart}
    {S : Finset (RotationFace G₁ ρ)} (hS : VertexExactFaces G₁ ρ S) :
    VertexExactFaces G₂ ((isoDartEquiv e).permCongr ρ) (S.image (isoFaceEquiv e ρ)) := by
  intro v₂; obtain ⟨d₀, ⟨hd0fst, hd0mem⟩, hd0uniq⟩ := hS (e.symm v₂)
  refine ⟨isoDartEquiv e d₀, ⟨by simp [hd0fst], Finset.mem_image.mpr ⟨_, hd0mem, rfl⟩⟩,
    fun d ⟨hdfst, hdmem⟩ ↦ ?_⟩
  obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp hdmem
  have hpre : rotationFaceOf G₁ ρ ((isoDartEquiv e).symm d) ∈ S := by
    have h1 : isoFaceEquiv e ρ (rotationFaceOf G₁ ρ ((isoDartEquiv e).symm d)) =
        isoFaceEquiv e ρ f := by rw [isoFaceEquiv_rotationFaceOf, Equiv.apply_symm_apply, hfeq]
    rwa [(isoFaceEquiv e ρ).injective h1]
  exact (isoDartEquiv e).symm_apply_eq.mp (hd0uniq _ ⟨by simp [hdfst], hpre⟩)

end VertexExactIso

/-! ### 2. Multi-Anchor Permutation Splicing -/

section MultiSplice

variable {α β : Type*} (σ : Perm α) (anchor : β ↪ α)

/-- Insert each `b : β` immediately after `anchor b` in the cycle decomposition of `σ`. -/
noncomputable def multiSplicePerm : Perm (α ⊕ β) := by
  classical
  exact
    { toFun := Sum.elim (fun a ↦ if h : ∃ b, anchor b = a then Sum.inr h.choose else Sum.inl (σ a))
        (fun b ↦ Sum.inl (σ (anchor b)))
      invFun := Sum.elim
        (fun y ↦ if h : ∃ b, σ (anchor b) = y then Sum.inr h.choose else Sum.inl (σ⁻¹ y))
        (fun b ↦ Sum.inl (anchor b))
      left_inv := by
        rintro (a | b) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
        · split_ifs with h1
          · exact congrArg Sum.inl h1.choose_spec
          · dsimp only [Sum.elim_inl]; split_ifs with h2
            · exact (h1 ⟨h2.choose, σ.injective h2.choose_spec⟩).elim
            · simp
        · split_ifs with h' <;>
            [exact congrArg Sum.inr (anchor.injective (σ.injective h'.choose_spec));
             exact (h' ⟨b, rfl⟩).elim]
      right_inv := by
        rintro (y | b) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
        · split_ifs with h1
          · exact congrArg Sum.inl h1.choose_spec
          · dsimp only [Sum.elim_inl]; split_ifs with h2
            · exact (h1 ⟨h2.choose, by rw [h2.choose_spec]; simp⟩).elim
            · simp
        · split_ifs with h' <;>
            [exact congrArg Sum.inr (anchor.injective h'.choose_spec); exact (h' ⟨b, rfl⟩).elim] }

/-- Applying `multiSplicePerm` at an anchor point `Sum.inl (anchor b)` yields `Sum.inr b`. -/
@[simp] theorem multiSplicePerm_apply_anchor (b : β) :
    multiSplicePerm σ anchor (Sum.inl (anchor b)) = Sum.inr b := by
  classical
  change (if h' : ∃ b', anchor b' = anchor b then Sum.inr h'.choose else _) = Sum.inr b
  split_ifs with h' <;>
    [exact congrArg Sum.inr (anchor.injective h'.choose_spec); exact (h' ⟨b, rfl⟩).elim]

/-- Applying `multiSplicePerm` at a non-anchor `Sum.inl a` yields `Sum.inl (σ a)`. -/
theorem multiSplicePerm_apply_inl {a : α} (ha : ∀ b : β, anchor b ≠ a) :
    multiSplicePerm σ anchor (Sum.inl a) = Sum.inl (σ a) := by
  classical
  change (if h' : ∃ b, anchor b = a then Sum.inr h'.choose else Sum.inl (σ a)) = _
  split_ifs with h' <;> [exact (ha h'.choose h'.choose_spec).elim; rfl]

/-- Applying `multiSplicePerm` at `Sum.inr b` yields `Sum.inl (σ (anchor b))`. -/
@[simp] theorem multiSplicePerm_apply_inr (b : β) :
    multiSplicePerm σ anchor (Sum.inr b) = Sum.inl (σ (anchor b)) := by rfl

/-- Applying `(multiSplicePerm σ anchor).symm` at `Sum.inl (σ (anchor b))` gives `Sum.inr b`. -/
@[simp] theorem multiSplicePerm_symm_apply_anchor (b : β) :
    (multiSplicePerm σ anchor).symm (Sum.inl (σ (anchor b))) = Sum.inr b := by
  rw [← multiSplicePerm_apply_inr σ anchor b, Equiv.symm_apply_apply]

/-- Applying `(multiSplicePerm σ anchor).symm` at `Sum.inl y` when `σ (anchor b) = y`. -/
theorem multiSplicePerm_symm_apply_inl_of_eq {y : α} {b : β} (h : σ (anchor b) = y) :
    (multiSplicePerm σ anchor).symm (Sum.inl y) = Sum.inr b := by
  subst h; exact multiSplicePerm_symm_apply_anchor σ anchor b

/-- Applying `(multiSplicePerm σ anchor).symm` at `Sum.inl y` outside `σ (anchor ·)`. -/
theorem multiSplicePerm_symm_apply_inl {y : α} (hy : ∀ b : β, σ (anchor b) ≠ y) :
    (multiSplicePerm σ anchor).symm (Sum.inl y) = Sum.inl (σ⁻¹ y) := by
  classical
  change (if h' : ∃ b, σ (anchor b) = y then Sum.inr h'.choose else Sum.inl (σ⁻¹ y)) = _
  split_ifs with h' <;> [exact (hy h'.choose h'.choose_spec).elim; rfl]

/-- Applying `(multiSplicePerm σ anchor).symm` at `Sum.inr b` recovers `Sum.inl (anchor b)`. -/
@[simp] theorem multiSplicePerm_symm_apply_inr (b : β) :
    (multiSplicePerm σ anchor).symm (Sum.inr b) = Sum.inl (anchor b) := by rfl

/-- `multiSplicePerm σ anchor` has the same cycle partition as `σ`, projecting `inr b` to
`anchor b`. -/
theorem sameCycle_multiSplicePerm_iff (x y : α ⊕ β) :
    (multiSplicePerm σ anchor).SameCycle x y ↔
      σ.SameCycle (Sum.elim id anchor x) (Sum.elim id anchor y) := by
  let π := multiSplicePerm σ anchor; let f : α ⊕ β → α := Sum.elim id anchor
  have hstep : ∀ z : α ⊕ β, σ.SameCycle (f z) (f (π z)) := fun z ↦ by
    rcases z with a | b
    · by_cases h : ∃ b : β, anchor b = a
      · obtain ⟨b, rfl⟩ := h; simpa [π, f] using SameCycle.refl σ (anchor b)
      · push Not at h; change σ.SameCycle a (f (π (Sum.inl a)))
        rw [multiSplicePerm_apply_inl σ anchor h]; exact ⟨1, by simp [f]⟩
    · change σ.SameCycle (anchor b) (f (π (Sum.inr b)))
      rw [multiSplicePerm_apply_inr]; exact ⟨1, by simp [f]⟩
  have hfwd : ∀ (k : ℤ) (z : α ⊕ β), σ.SameCycle (f z) (f ((π ^ k) z)) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => exact fun _ ↦ SameCycle.refl _ _
    | succ _ ih =>
      exact fun z ↦ by rw [zpow_add, zpow_one, Perm.mul_apply]; exact (hstep z).trans (ih (π z))
    | pred _ ih =>
      intro z; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply]
      have hs := (hstep (π⁻¹ z)).symm; rw [show π (π⁻¹ z) = z from perm_apply_inv π z] at hs
      exact hs.trans (ih (π⁻¹ z))
  have hback_z : ∀ z : α ⊕ β, π.SameCycle z (Sum.inl (f z)) := fun z ↦ by
    rcases z with a | b <;> [exact SameCycle.refl _ _; exact ⟨-1, by simp [π, f]⟩]
  have hback_step : ∀ a : α, π.SameCycle (Sum.inl a) (Sum.inl (σ a)) := fun a ↦ by
    by_cases h : ∃ b : β, anchor b = a
    · obtain ⟨b, rfl⟩ := h
      exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add, zpow_one, Perm.mul_apply]; simp [π]⟩
    · push Not at h; exact ⟨1, by simp [π, multiSplicePerm_apply_inl σ anchor h]⟩
  have hback : ∀ (k : ℤ) (a : α), π.SameCycle (Sum.inl a) (Sum.inl ((σ ^ k) a)) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => exact fun _ ↦ SameCycle.refl _ _
    | succ _ ih =>
      exact fun a ↦ by rw [zpow_add, zpow_one, Perm.mul_apply]; exact (hback_step a).trans (ih _)
    | pred _ ih =>
      intro a; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply]
      have hs := (hback_step (σ⁻¹ a)).symm; rw [show σ (σ⁻¹ a) = a from perm_apply_inv σ a] at hs
      exact hs.trans (ih _)
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ hfwd k x, fun ⟨k, hk⟩ ↦ ?_⟩
  have hm : π.SameCycle (Sum.inl (f x)) (Sum.inl (f y)) := by
    change π.SameCycle (Sum.inl (Sum.elim id anchor x)) (Sum.inl (Sum.elim id anchor y))
    rw [← hk]; exact hback k (Sum.elim id anchor x)
  exact (hback_z x).trans (hm.trans (hback_z y).symm)

end MultiSplice

/-! ### 3. Darts of Cartesian Box Products -/

section BoxProdDart

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- Canonical decomposition of `(G □ H).Dart` into `(G.Dart × W) ⊕ (V × H.Dart)`. -/
noncomputable def boxProdDartEquiv : (G □ H).Dart ≃ (G.Dart × W) ⊕ (V × H.Dart) := by
  classical
  exact
    { toFun := fun d ↦
        if h : G.Adj d.fst.1 d.snd.1 then Sum.inl (⟨(d.fst.1, d.snd.1), h⟩, d.fst.2)
        else Sum.inr (d.fst.1, ⟨(d.fst.2, d.snd.2), by
          rcases boxProd_adj.mp d.adj with ⟨hG, _⟩ | ⟨hH, _⟩ <;> [exact (h hG).elim; exact hH]⟩)
      invFun := Sum.elim
        (fun p ↦ ⟨((p.1.fst, p.2), (p.1.snd, p.2)), boxProd_adj_left.mpr p.1.adj⟩)
        (fun p ↦ ⟨((p.1, p.2.fst), (p.1, p.2.snd)), boxProd_adj_right.mpr p.2.adj⟩)
      left_inv := fun d ↦ by
        rcases boxProd_adj.mp d.adj with ⟨hG, hw⟩ | ⟨hH, hv⟩
        · simp only [hG, ↓reduceDIte, Sum.elim_inl]
          exact Dart.ext _ _ (Prod.ext rfl (Prod.ext rfl hw))
        · have hn : ¬ G.Adj d.fst.1 d.snd.1 := fun hG ↦ hG.ne hv
          simp only [hn, ↓reduceDIte, Sum.elim_inr]
          exact Dart.ext _ _ (Prod.ext rfl (Prod.ext hv rfl))
      right_inv := by rintro (⟨d, w⟩ | ⟨v, e⟩) <;> [simp [d.adj]; simp] }

/-- Tail vertex of `(boxProdDartEquiv G H).symm (Sum.inl (d, w))`. -/
@[simp] theorem boxProdDartEquiv_symm_inl_fst (d : G.Dart) (w : W) :
    ((boxProdDartEquiv G H).symm (Sum.inl (d, w))).fst = (d.fst, w) := by rfl
/-- Head vertex of `(boxProdDartEquiv G H).symm (Sum.inl (d, w))`. -/
@[simp] theorem boxProdDartEquiv_symm_inl_snd (d : G.Dart) (w : W) :
    ((boxProdDartEquiv G H).symm (Sum.inl (d, w))).snd = (d.snd, w) := by rfl
/-- Tail vertex of `(boxProdDartEquiv G H).symm (Sum.inr (v, e))`. -/
@[simp] theorem boxProdDartEquiv_symm_inr_fst (v : V) (e : H.Dart) :
    ((boxProdDartEquiv G H).symm (Sum.inr (v, e))).fst = (v, e.fst) := by rfl
/-- Head vertex of `(boxProdDartEquiv G H).symm (Sum.inr (v, e))`. -/
@[simp] theorem boxProdDartEquiv_symm_inr_snd (v : V) (e : H.Dart) :
    ((boxProdDartEquiv G H).symm (Sum.inr (v, e))).snd = (v, e.snd) := by rfl
/-- Dart reversal of `(boxProdDartEquiv G H).symm (Sum.inl (d, w))`. -/
@[simp] theorem boxProdDartEquiv_symm_inl_symm (d : G.Dart) (w : W) :
    ((boxProdDartEquiv G H).symm (Sum.inl (d, w))).symm =
      (boxProdDartEquiv G H).symm (Sum.inl (d.symm, w)) := by exact Dart.ext _ _ rfl
/-- Dart reversal of `(boxProdDartEquiv G H).symm (Sum.inr (v, e))`. -/
@[simp] theorem boxProdDartEquiv_symm_inr_symm (v : V) (e : H.Dart) :
    ((boxProdDartEquiv G H).symm (Sum.inr (v, e))).symm =
      (boxProdDartEquiv G H).symm (Sum.inr (v, e.symm)) := by exact Dart.ext _ _ rfl

/-- Recovering `d.fst` from `boxProdDartEquiv G H d`. -/
@[simp] theorem boxProdDartEquiv_fst (d : (G □ H).Dart) :
    Sum.elim (fun p : G.Dart × W ↦ (p.1.fst, p.2))
      (fun p : V × H.Dart ↦ (p.1, p.2.fst)) (boxProdDartEquiv G H d) = d.fst := by
  obtain ⟨⟨a, b⟩ | ⟨a, b⟩, rfl⟩ := (boxProdDartEquiv G H).symm.surjective d <;> simp

/-- Dart reversal transported across `boxProdDartEquiv`. -/
@[simp] theorem boxProdDartEquiv_apply_dartSymm (d : (G □ H).Dart) :
    boxProdDartEquiv G H d.symm =
      Sum.map (Prod.map Dart.symm id) (Prod.map id Dart.symm) (boxProdDartEquiv G H d) := by
  obtain ⟨⟨a, b⟩ | ⟨a, b⟩, rfl⟩ := (boxProdDartEquiv G H).symm.surjective d <;>
    simp [Equiv.apply_symm_apply]

end BoxProdDart

/-! ### 4. Adding a Four-Edge Handle Between Two Quadrilateral Faces -/

section HandleAddition

/-- Graph obtained from `G` by adding the four handle edges `{s(v i, w i) | i : Fin 4}`. -/
@[expose] def handleAddGraph {V : Type*} (G : SimpleGraph V) (v w : Fin 4 → V) : SimpleGraph V :=
  G ⊔ fromEdgeSet {s(v 0, w 0), s(v 1, w 1), s(v 2, w 2), s(v 3, w 3)}

/-- Definitional expansion of `handleAddGraph`. -/
theorem handleAddGraph_def {V : Type*} (G : SimpleGraph V) (v w : Fin 4 → V) :
    handleAddGraph G v w =
      G ⊔ fromEdgeSet {s(v 0, w 0), s(v 1, w 1), s(v 2, w 2), s(v 3, w 3)} := rfl

/-- Adjacency characterization of `handleAddGraph`. -/
theorem handleAddGraph_adj {V : Type*} (G : SimpleGraph V) (v w : Fin 4 → V) (x y : V) :
    (handleAddGraph G v w).Adj x y ↔
      G.Adj x y ∨ (∃ i : Fin 4, s(x, y) = s(v i, w i)) ∧ x ≠ y := by
  simp only [handleAddGraph_def, sup_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨hmem, hne⟩); · exact Or.inl h
    · rcases hmem with h | h | h | h <;>
        [exact Or.inr ⟨⟨0, h⟩, hne⟩; exact Or.inr ⟨⟨1, h⟩, hne⟩;
         exact Or.inr ⟨⟨2, h⟩, hne⟩; exact Or.inr ⟨⟨3, h⟩, hne⟩]
  · rintro (h | ⟨⟨i, hi⟩, hne⟩); · exact Or.inl h
    · fin_cases i <;> simp [hi, hne]

/-- Decidable adjacency instance for `handleAddGraph`. -/
instance instDecidableRelHandleAddGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v w : Fin 4 → V) : DecidableRel (handleAddGraph G v w).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x y ∨ (∃ i : Fin 4, s(x, y) = s(v i, w i)) ∧ x ≠ y)
    (handleAddGraph_adj G v w x y).symm

private lemma handle_w_inj {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart} {e₀ : G.Dart}
    (hw_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) e₀).fst)) :
    Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst) :=
  fun _ _ hij ↦ sub_right_injective (hw_inj hij)

private lemma fourFace_step {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} {z₀ : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ z₀) = 4) (i : Fin 4) :
    rotationFacePerm G ρ ((rotationFacePerm G ρ ^ i.val) z₀) =
      (rotationFacePerm G ρ ^ (i + 1 : Fin 4).val) z₀ := by
  have hper : Function.minimalPeriod (rotationFacePerm G ρ) z₀ = 4 :=
    (rotationFaceDegree_eq_minimalPeriod G ρ z₀).symm.trans hdeg
  have h4 : (rotationFacePerm G ρ ^ 4) z₀ = z₀ := by
    have hiter :
        (rotationFacePerm G ρ)^[Function.minimalPeriod (rotationFacePerm G ρ) z₀] z₀ = z₀ :=
      Function.iterate_minimalPeriod
    rw [hper] at hiter
    simpa [Perm.coe_pow] using hiter
  fin_cases i
  · rfl
  · simp [pow_succ, Perm.mul_apply]
  · simp [pow_succ, Perm.mul_apply]
  · simpa [pow_succ, Perm.mul_apply] using h4

private lemma card_subtype_add_two_of_ne {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] {a₁ a₂ : α} (hne : a₁ ≠ a₂) (h1 : P a₁) (h2 : P a₂) :
    Fintype.card {a : α // P a} = Fintype.card {a : {a : α // a ≠ a₁ ∧ a ≠ a₂} // P a.1} + 2 := by
  let ψ : {a : {a : α // a ≠ a₁ ∧ a ≠ a₂} // P a.1} ⊕ Fin 2 ≃ {a : α // P a} :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1.1, x.2⟩) (fun i ↦ if i = 0 then ⟨a₁, h1⟩ else ⟨a₂, h2⟩)
      invFun := fun a ↦ if h₁ : a.1 = a₁ then Sum.inr 0
        else if h₂ : a.1 = a₂ then Sum.inr 1 else Sum.inl ⟨⟨a.1, h₁, h₂⟩, a.2⟩
      left_inv := by
        rintro (⟨⟨_, ha₁, ha₂⟩, _⟩ | i) <;> [simp [ha₁, ha₂]; fin_cases i <;> simp [hne.symm]]
      right_inv := fun ⟨_, _⟩ ↦ by
        dsimp only; split_ifs with h₁ h₂ <;> [subst h₁; subst h₂; skip] <;> rfl }
  simpa [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr ψ).symm

private lemma handleAdd_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : Fin 4 → V}
    (hv_inj : Function.Injective v) (hdj : ∀ i j : Fin 4, v i ≠ w j)
    (hnadj : ∀ i : Fin 4, ¬ G.Adj (v i) (w i)) :
    (handleAddGraph G v w).edgeFinset.card = G.edgeFinset.card + 4 := by
  let S_new : Finset (Sym2 V) := {s(v 0, w 0), s(v 1, w 1), s(v 2, w 2), s(v 3, w 3)}
  have hS_inj : Function.Injective (fun i : Fin 4 ↦ s(v i, w i)) := fun i j h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨hi, _⟩ | ⟨hi, _⟩ <;> [exact hv_inj hi; exact (hdj i j hi).elim]
  have hS_mem : ∀ s : Sym2 V, s ∈ S_new ↔ ∃ i : Fin 4, s = s(v i, w i) := fun s ↦ by
    simp only [S_new, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with h | h | h | h <;>
        [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩],
      fun ⟨i, hi⟩ ↦ by rw [hi]; fin_cases i <;> simp⟩
  have hE_eq : (handleAddGraph G v w).edgeFinset = G.edgeFinset ∪ S_new := by
    ext s; induction s using Sym2.inductionOn with | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, handleAddGraph_adj, Finset.mem_union, hS_mem]
    refine ⟨by rintro (h | ⟨⟨i, hi⟩, _⟩) <;> [exact Or.inl h; exact Or.inr ⟨i, hi⟩], ?_⟩
    rintro (h | ⟨i, hi⟩); · exact Or.inl h
    · exact Or.inr ⟨⟨i, hi⟩, fun hxy ↦ hdj i i ((Sym2.eq_iff.mp hi).elim
        (fun ⟨a, b⟩ ↦ a ▸ b ▸ hxy) (fun ⟨a, b⟩ ↦ (a ▸ b ▸ hxy).symm))⟩
  have hE_disj : Disjoint G.edgeFinset S_new := by
    rw [Finset.disjoint_left]; intro s hs hS; induction s using Sym2.inductionOn with | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet] at hs; obtain ⟨i, hi⟩ := (hS_mem _).mp hS
    exact hnadj i ((Sym2.eq_iff.mp hi).elim
      (fun ⟨a, b⟩ ↦ a ▸ b ▸ hs) (fun ⟨a, b⟩ ↦ (a ▸ b ▸ hs).symm))
  have hS_card : S_new.card = 4 := by
    rw [show S_new = Finset.univ.image (fun i : Fin 4 ↦ s(v i, w i)) by
        ext s; simp only [hS_mem, Finset.mem_image, Finset.mem_univ, true_and, eq_comm],
      Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
  rw [hE_eq, Finset.card_union_of_disjoint hE_disj, hS_card]

private noncomputable def handleAddDartEquiv {V : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart)
    {d₀ e₀ : G.Dart}
    (hv_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst))
    (hw_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) e₀).fst))
    (hdj : ∀ i j : Fin 4,
      ((rotationFacePerm G ρ ^ i.val) d₀).fst ≠ ((rotationFacePerm G ρ ^ j.val) e₀).fst)
    (hnadj : ∀ i : Fin 4, ¬ G.Adj ((rotationFacePerm G ρ ^ i.val) d₀).fst
      ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst) :
    let v : Fin 4 → V := fun i ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst
    let w : Fin 4 → V := fun i ↦ ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst
    (handleAddGraph G v w).Dart ≃ G.Dart ⊕ (Fin 4 ⊕ Fin 4) := by
  classical
  intro v w
  have hw_inj' := handle_w_inj hw_inj
  have hne_vw : ∀ i j : Fin 4, v i ≠ w j := fun i j ↦ hdj i (3 - j)
  let G' := handleAddGraph G v w
  have hadj_vw : ∀ i : Fin 4, G'.Adj (v i) (w i) := fun i ↦
    (handleAddGraph_adj G v w (v i) (w i)).mpr (Or.inr ⟨⟨i, rfl⟩, hne_vw i i⟩)
  have hex_wv : ∀ q : G'.Dart, ¬ G.Adj q.fst q.snd →
      (¬ ∃ i : Fin 4, q.toProd = (v i, w i)) → ∃ i : Fin 4, q.toProd = (w i, v i) := fun q h h1 ↦ by
    rcases (handleAddGraph_adj G v w q.fst q.snd).mp q.adj with hG | ⟨⟨i, hi⟩, _⟩
    · exact (h hG).elim
    · rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        [exact (h1 ⟨i, Prod.ext ha hb⟩).elim; exact ⟨i, Prod.ext ha hb⟩]
  exact
    { toFun := fun q ↦
        if h : G.Adj q.fst q.snd then Sum.inl ⟨(q.fst, q.snd), h⟩
        else if h1 : ∃ i : Fin 4, q.toProd = (v i, w i) then Sum.inr (Sum.inl h1.choose)
        else Sum.inr (Sum.inr (hex_wv q h h1).choose)
      invFun := Sum.elim
        (fun d ↦ ⟨(d.fst, d.snd), (handleAddGraph_adj G v w _ _).mpr (Or.inl d.adj)⟩)
        (Sum.elim (fun i ↦ ⟨(v i, w i), hadj_vw i⟩) (fun i ↦ ⟨(w i, v i), (hadj_vw i).symm⟩))
      left_inv := fun q ↦ by
        dsimp only; split_ifs with h h1 <;>
          [rfl; exact Dart.ext _ _ h1.choose_spec.symm;
           exact Dart.ext _ _ (hex_wv q h h1).choose_spec.symm]
      right_inv := by
        rintro (d | (i | i)) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
        · simp [d.adj]
        · split_ifs with hG h1 <;> [exact (hnadj i hG).elim;
            exact congrArg (Sum.inr ∘ Sum.inl) (hv_inj (congrArg Prod.fst h1.choose_spec).symm);
            exact (h1 ⟨i, rfl⟩).elim]
        · split_ifs with hG h1 <;> [exact (hnadj i hG.symm).elim;
            exact (hne_vw h1.choose i (congrArg Prod.fst h1.choose_spec).symm).elim;
            exact congrArg (Sum.inr ∘ Sum.inr) (hw_inj' (congrArg Prod.fst (hex_wv
              ⟨(w i, v i), (hadj_vw i).symm⟩ hG h1).choose_spec).symm)] }

private noncomputable def handleAddAnchor {V : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart)
    {d₀ e₀ : G.Dart}
    (hv_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst))
    (hw_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) e₀).fst))
    (hdj : ∀ i j : Fin 4,
      ((rotationFacePerm G ρ ^ i.val) d₀).fst ≠ ((rotationFacePerm G ρ ^ j.val) e₀).fst) :
    Fin 4 ⊕ Fin 4 ↪ G.Dart where
  toFun := Sum.elim (fun i ↦ (rotationFacePerm G ρ ^ i.val) d₀)
    (fun i ↦ (rotationFacePerm G ρ ^ (3 - i).val) e₀)
  inj' := by
    have hw := handle_w_inj hw_inj
    rintro (i | i) (j | j) h <;>
      [exact congrArg Sum.inl (hv_inj (congrArg (fun x : G.Dart ↦ x.fst) h));
       exact (hdj i (3 - j) (congrArg (fun x : G.Dart ↦ x.fst) h)).elim;
       exact (hdj j (3 - i) (congrArg (fun x : G.Dart ↦ x.fst) h).symm).elim;
       exact congrArg Sum.inr (hw (congrArg (fun x : G.Dart ↦ x.fst) h))]

private lemma handleAdd_cycle_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ρ : Perm G.Dart) {d₀ e₀ : G.Dart}
    (hdeg₁ : rotationFaceDegree G ρ (rotationFaceOf G ρ d₀) = 4)
    (hdeg₂ : rotationFaceDegree G ρ (rotationFaceOf G ρ e₀) = 4)
    (hv_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst))
    (hw_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) e₀).fst))
    (hdj : ∀ i j : Fin 4,
      ((rotationFacePerm G ρ ^ i.val) d₀).fst ≠ ((rotationFacePerm G ρ ^ j.val) e₀).fst)
    (hnadj : ∀ i : Fin 4, ¬ G.Adj ((rotationFacePerm G ρ ^ i.val) d₀).fst
      ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst) :
    let v := fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst
    let w := fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst
    let G' := handleAddGraph G v w; let E := handleAddDartEquiv ρ hv_inj hw_inj hdj hnadj
    let ρ' := E.symm.permCongr (multiSplicePerm ρ (handleAddAnchor ρ hv_inj hw_inj hdj))
    let d := fun i : Fin 4 ↦ (rotationFacePerm G ρ ^ i.val) d₀
    let e := fun i : Fin 4 ↦ (rotationFacePerm G ρ ^ i.val) e₀
    (∀ i : Fin 4,
      rotationFacePerm G' ρ' (E.symm (Sum.inl (d i))) = E.symm (Sum.inr (Sum.inl (i + 1))) ∧
      rotationFacePerm G' ρ' (E.symm (Sum.inr (Sum.inl (i + 1)))) =
        E.symm (Sum.inl (e (3 - (i + 1)))) ∧
      rotationFacePerm G' ρ' (E.symm (Sum.inl (e (3 - (i + 1))))) = E.symm (Sum.inr (Sum.inr i)) ∧
      rotationFacePerm G' ρ' (E.symm (Sum.inr (Sum.inr i))) = E.symm (Sum.inl (d i))) ∧
    (∀ d' : G.Dart, rotationFaceOf G ρ d' ≠ rotationFaceOf G ρ d₀ →
      rotationFaceOf G ρ d' ≠ rotationFaceOf G ρ e₀ →
      rotationFacePerm G' ρ' (E.symm (Sum.inl d')) =
        E.symm (Sum.inl (rotationFacePerm G ρ d'))) := by
  intro v w G' E ρ' d e
  let anch := handleAddAnchor ρ hv_inj hw_inj hdj; let σ' := multiSplicePerm ρ anch
  have hρ'_inv : ∀ z, ρ'⁻¹ (E.symm z) = E.symm (σ'⁻¹ z) := fun z ↦
    permCongr_inv_apply E.symm σ' z
  have hρ_d : ∀ i : Fin 4, ρ (d (i + 1)) = (d i).symm := fun i ↦ by
    simpa [d, rotationFacePerm_apply] using (congrArg ρ (fourFace_step hdeg₁ i)).symm
  have hρ_e : ∀ i : Fin 4, ρ (e (i + 1)) = (e i).symm := fun i ↦ by
    simpa [e, rotationFacePerm_apply] using (congrArg ρ (fourFace_step hdeg₂ i)).symm
  refine ⟨fun i ↦ ⟨?_, ?_, ?_, ?_⟩, fun d' hd1 hd2 ↦ ?_⟩
  · rw [rotationFacePerm_apply, show (E.symm (Sum.inl (d i))).symm = E.symm (Sum.inl (d i).symm)
      from Dart.ext _ _ rfl, hρ'_inv, ← hρ_d i]
    exact congrArg E.symm (multiSplicePerm_symm_apply_anchor ρ anch (Sum.inl (i + 1)))
  · rw [rotationFacePerm_apply, show (E.symm (Sum.inr (Sum.inl (i + 1)))).symm =
      E.symm (Sum.inr (Sum.inr (i + 1))) from Dart.ext _ _ rfl, hρ'_inv]
    exact congrArg E.symm (multiSplicePerm_symm_apply_inr ρ anch (Sum.inr (i + 1)))
  · rw [rotationFacePerm_apply, show (E.symm (Sum.inl (e (3 - (i + 1))))).symm =
      E.symm (Sum.inl (e (3 - (i + 1))).symm) from Dart.ext _ _ rfl, hρ'_inv, ← hρ_e (3 - (i + 1)),
      show (3 - (i + 1) : Fin 4) + 1 = 3 - i by fin_cases i <;> rfl]
    exact congrArg E.symm (multiSplicePerm_symm_apply_anchor ρ anch (Sum.inr i))
  · rw [rotationFacePerm_apply, show (E.symm (Sum.inr (Sum.inr i))).symm =
      E.symm (Sum.inr (Sum.inl i)) from Dart.ext _ _ rfl, hρ'_inv]
    exact congrArg E.symm (multiSplicePerm_symm_apply_inr ρ anch (Sum.inl i))
  · rw [rotationFacePerm_apply, show (E.symm (Sum.inl d')).symm = E.symm (Sum.inl d'.symm)
      from Dart.ext _ _ rfl, hρ'_inv]
    refine congrArg E.symm (multiSplicePerm_symm_apply_inl ρ anch fun b heq ↦ ?_)
    rcases b with i | i
    · change ρ (d i) = d'.symm at heq; rw [show d i = d ((i - 1) + 1) by simp, hρ_d (i - 1)] at heq
      apply hd1; rw [← Dart.symm_involutive.injective heq]
      exact (rotationFaceOf_eq_iff G ρ).mpr (sameCycle_comm.mp ⟨((i - 1).val : ℤ), by simp [d]⟩)
    · change ρ (e (3 - i)) = d'.symm at heq
      rw [show e (3 - i) = e ((3 - i - 1) + 1) by simp, hρ_e (3 - i - 1)] at heq
      apply hd2; rw [← Dart.symm_involutive.injective heq]
      exact (rotationFaceOf_eq_iff G ρ).mpr
        (sameCycle_comm.mp ⟨((3 - i - 1).val : ℤ), by simp [e]⟩)

/-- Spliced rotation system on `handleAddGraph` inserting `(v i → w i)` after `(φ ^ i) d₀` and
`(w i → v i)` after `(φ ^ (3 - i)) e₀`. -/
noncomputable def handleAddRot {V : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart) (d₀ e₀ : G.Dart)
    (hv_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst))
    (hw_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) e₀).fst))
    (hdj : ∀ i j : Fin 4,
      ((rotationFacePerm G ρ ^ i.val) d₀).fst ≠ ((rotationFacePerm G ρ ^ j.val) e₀).fst)
    (hnadj : ∀ i : Fin 4, ¬ G.Adj ((rotationFacePerm G ρ ^ i.val) d₀).fst
        ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst) :
    Perm (handleAddGraph G (fun i ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst)
      (fun i ↦ ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst)).Dart :=
  (handleAddDartEquiv ρ hv_inj hw_inj hdj hnadj).symm.permCongr
    (multiSplicePerm ρ (handleAddAnchor ρ hv_inj hw_inj hdj))

/-- Adding a four-edge handle between two vertex-disjoint non-adjacent quadrilateral faces of
`(G, ρ)` bounded by 4-cycles yields a graph rotation system with `2` more quadrilateral faces and
genus `rotationGenus G ρ + 1` when `G` is connected. -/
theorem additionalQuadFaces {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (d₀ e₀ : G.Dart)
    (hdeg₁ : rotationFaceDegree G ρ (rotationFaceOf G ρ d₀) = 4)
    (hdeg₂ : rotationFaceDegree G ρ (rotationFaceOf G ρ e₀) = 4)
    (hv_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst))
    (hw_inj : Function.Injective (fun i : Fin 4 ↦ ((rotationFacePerm G ρ ^ i.val) e₀).fst))
    (hdj : ∀ i j : Fin 4,
      ((rotationFacePerm G ρ ^ i.val) d₀).fst ≠ ((rotationFacePerm G ρ ^ j.val) e₀).fst)
    (hnadj : ∀ i : Fin 4, ¬ G.Adj ((rotationFacePerm G ρ ^ i.val) d₀).fst
        ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst) :
    let v : Fin 4 → V := fun i ↦ ((rotationFacePerm G ρ ^ i.val) d₀).fst
    let w : Fin 4 → V := fun i ↦ ((rotationFacePerm G ρ ^ (3 - i).val) e₀).fst
    let G' := handleAddGraph G v w
    let ρ' := handleAddRot ρ d₀ e₀ hv_inj hw_inj hdj hnadj
    IsGraphRotation G' ρ' ∧
      Fintype.card {f : RotationFace G' ρ' // rotationFaceDegree G' ρ' f = 4} =
        Fintype.card {f : RotationFace G ρ // rotationFaceDegree G ρ f = 4} + 2 ∧
      (G.Connected → rotationGenus G' ρ' = rotationGenus G ρ + 1) := by
  intro v w G' ρ'
  let φ := rotationFacePerm G ρ; let E := handleAddDartEquiv ρ hv_inj hw_inj hdj hnadj
  let anch := handleAddAnchor ρ hv_inj hw_inj hdj
  have hrot' : IsGraphRotation G' ρ' := fun q₁ q₂ ↦ by
    change (E.symm.permCongr (multiSplicePerm ρ anch)).SameCycle q₁ q₂ ↔ q₁.fst = q₂.fst
    rw [sameCycle_permCongr_iff_aux, Equiv.symm_symm, sameCycle_multiSplicePerm_iff, hρ]
    have hfst : ∀ q : G'.Dart, (Sum.elim id anch (E q)).fst = q.fst := fun q ↦ by
      obtain ⟨x, rfl⟩ := E.symm.surjective q; rw [Equiv.apply_symm_apply]
      rcases x with d | (i | i) <;> rfl
    rw [hfst q₁, hfst q₂]
  let d := fun i : Fin 4 ↦ (φ ^ i.val) d₀; let e := fun i : Fin 4 ↦ (φ ^ i.val) e₀
  obtain ⟨hcyc, huntouch⟩ := handleAdd_cycle_aux ρ hdeg₁ hdeg₂ hv_inj hw_inj hdj hnadj
  let F₁ := rotationFaceOf G ρ d₀; let F₂ := rotationFaceOf G ρ e₀
  have hF_mem : ∀ {z₀ : G.Dart} (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ z₀) = 4)
      {x : G.Dart}, rotationFaceOf G ρ x = rotationFaceOf G ρ z₀ →
      ∃ i : Fin 4, x = (φ ^ i.val) z₀ := fun {z₀} hdeg {x} hx ↦ by
    let k := (faceCycleEquiv G ρ z₀).symm ⟨x, hx⟩
    refine ⟨Fin.cast hdeg k, ?_⟩
    have hk : ↑(faceCycleEquiv G ρ z₀ k) = x :=
      congrArg Subtype.val ((faceCycleEquiv G ρ z₀).apply_symm_apply ⟨x, hx⟩)
    rw [← hk, faceCycleEquiv_apply]; rfl
  have hFne : F₁ ≠ F₂ := fun heq ↦ by
    obtain ⟨i, hi⟩ := hF_mem hdeg₁ heq.symm
    exact hdj i 0 (congrArg (fun x : G.Dart ↦ x.fst) hi.symm)
  have hQ_deg : ∀ i : Fin 4,
      rotationFaceDarts G' ρ' (rotationFaceOf G' ρ' (E.symm (Sum.inl (d i)))) =
        {E.symm (Sum.inl (d i)), E.symm (Sum.inr (Sum.inl (i + 1))),
          E.symm (Sum.inl (e (3 - (i + 1)))), E.symm (Sum.inr (Sum.inr i))} ∧
      rotationFaceDegree G' ρ' (rotationFaceOf G' ρ' (E.symm (Sum.inl (d i)))) = 4 := fun i ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hcyc i
    refine rotationFaceDarts_eq_of_four_cycle h1 h2 h3 h4 (fun h ↦ by cases E.symm.injective h)
      (fun h ↦ hdj i (3 - (i + 1)) (congrArg (fun x : G.Dart ↦ x.fst)
        (Sum.inl.inj (E.symm.injective h)))) (fun h ↦ by cases E.symm.injective h)
      (fun h ↦ by cases E.symm.injective h) (fun h ↦ by cases Sum.inr.inj (E.symm.injective h))
      (fun h ↦ by cases E.symm.injective h)
  let fInl : G.Dart ↪ G'.Dart :=
    ⟨fun x ↦ E.symm (Sum.inl x), fun _ _ h ↦ Sum.inl.inj (E.symm.injective h)⟩
  have hlift : ∀ F : {F : RotationFace G ρ // F ≠ F₁ ∧ F ≠ F₂},
      (∀ q : G'.Dart, rotationFaceOf G' ρ' q = rotationFaceOf G' ρ' (fInl F.1.out) ↔
        ∃ y : G.Dart, rotationFaceOf G ρ y = F.1 ∧ fInl y = q) ∧
      rotationFaceDegree G' ρ' (rotationFaceOf G' ρ' (fInl F.1.out)) =
        rotationFaceDegree G ρ F.1 := fun F ↦
    face_degree_lift_of_step fInl F.1 false
      (fun x hx ↦ huntouch x (hx ▸ F.2.1) (hx ▸ F.2.2)) (Quotient.out_eq F.1)
  let ψ : {F : RotationFace G ρ // F ≠ F₁ ∧ F ≠ F₂} ⊕ Fin 4 → RotationFace G' ρ' :=
    Sum.elim (fun F ↦ rotationFaceOf G' ρ' (fInl F.1.out))
      (fun i ↦ rotationFaceOf G' ρ' (E.symm (Sum.inl (d i))))
  have hψ_inj : Function.Injective ψ := by
    have hdisj_Q : ∀ (F : {F : RotationFace G ρ // F ≠ F₁ ∧ F ≠ F₂}) (j : Fin 4),
        ψ (Sum.inl F) ≠ ψ (Sum.inr j) := fun F j h ↦ by
      obtain ⟨y, hy, hy'⟩ := (hlift F).1 (E.symm (Sum.inl (d j))) |>.mp h.symm
      exact F.2.1 (by rw [← hy, fInl.injective hy']; dsimp only [d]
                      exact (rotationFaceOf_eq_iff G ρ).mpr
                        (sameCycle_comm.mp ⟨(j.val : ℤ), by simp [φ]⟩))
    rintro (F | i) (F' | j) h
    · obtain ⟨y, hy, hy'⟩ := (hlift F).1 (fInl F'.1.out) |>.mp h.symm
      refine congrArg Sum.inl (Subtype.ext ?_)
      rw [← hy, fInl.injective hy']; exact Quotient.out_eq _
    · exact (hdisj_Q F j h).elim
    · exact (hdisj_Q F' i h.symm).elim
    · have hm : E.symm (Sum.inl (d i)) ∈
          rotationFaceDarts G' ρ' (rotationFaceOf G' ρ' (E.symm (Sum.inl (d j)))) :=
        (mem_rotationFaceDarts_iff G' ρ').mpr h
      rw [(hQ_deg j).1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm
      · exact congrArg Sum.inr (hv_inj
          (congrArg (fun x : G.Dart ↦ x.fst) (Sum.inl.inj (E.symm.injective hm))))
      · cases E.symm.injective hm
      · exact (hdj i (3 - (j + 1)) (congrArg (fun x : G.Dart ↦ x.fst)
          (Sum.inl.inj (E.symm.injective hm)))).elim
      · cases E.symm.injective hm
  have hψ_surj : Function.Surjective ψ := fun f' ↦ by
    obtain ⟨q, rfl⟩ := rotationFaceOf_surjective G' ρ' f'
    rcases hx : E q with x | (j | i)
    · have hq : q = E.symm (Sum.inl x) := (Equiv.eq_symm_apply E).mpr hx
      by_cases h1 : rotationFaceOf G ρ x = F₁
      · obtain ⟨i, rfl⟩ := hF_mem hdeg₁ h1; exact ⟨Sum.inr i, by simp [ψ, d, hq]⟩
      · by_cases h2 : rotationFaceOf G ρ x = F₂
        · obtain ⟨j, hj⟩ := hF_mem hdeg₂ h2; let i : Fin 4 := 3 - j - 1
          have hm : E.symm (Sum.inl (e j)) ∈
              rotationFaceDarts G' ρ' (rotationFaceOf G' ρ' (E.symm (Sum.inl (d i)))) := by
            rw [(hQ_deg i).1, show (3 - (i + 1) : Fin 4) = j by fin_cases j <;> rfl]; simp [e]
          exact ⟨Sum.inr i, ((mem_rotationFaceDarts_iff G' ρ').mp hm).symm.trans
            (by simp [hq, hj, e])⟩
        · let F : {F : RotationFace G ρ // F ≠ F₁ ∧ F ≠ F₂} := ⟨rotationFaceOf G ρ x, h1, h2⟩
          exact ⟨Sum.inl F, ((hlift F).1 q).mpr ⟨x, rfl, hq.symm⟩ |>.symm⟩
    · have hm : q ∈ rotationFaceDarts G' ρ' (rotationFaceOf G' ρ' (E.symm (Sum.inl (d (j - 1))))) :=
        by rw [(hQ_deg (j - 1)).1, show q = E.symm (Sum.inr (Sum.inl ((j - 1) + 1))) by
          rw [sub_add_cancel]; exact (Equiv.eq_symm_apply E).mpr hx]; simp
      exact ⟨Sum.inr (j - 1), ((mem_rotationFaceDarts_iff G' ρ').mp hm).symm⟩
    · have hm : q ∈ rotationFaceDarts G' ρ' (rotationFaceOf G' ρ' (E.symm (Sum.inl (d i)))) := by
        rw [(hQ_deg i).1, (Equiv.eq_symm_apply E).mpr hx]; simp
      exact ⟨Sum.inr i, ((mem_rotationFaceDarts_iff G' ρ').mp hm).symm⟩
  let eFace := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  have hdeg_ψ : ∀ x, rotationFaceDegree G' ρ' (eFace x) =
      Sum.elim (fun F ↦ rotationFaceDegree G ρ F.1) (fun _ ↦ 4) x := by
    rintro (F | i) <;> [exact (hlift F).2; exact (hQ_deg i).2]
  let e4 : {F : {F : RotationFace G ρ // F ≠ F₁ ∧ F ≠ F₂} // rotationFaceDegree G ρ F.1 = 4} ⊕
      Fin 4 ≃ {f' : RotationFace G' ρ' // rotationFaceDegree G' ρ' f' = 4} :=
    { toFun := Sum.elim (fun F ↦ ⟨eFace (Sum.inl F.1), by rw [hdeg_ψ]; exact F.2⟩)
        (fun i ↦ ⟨eFace (Sum.inr i), by rw [hdeg_ψ]; rfl⟩)
      invFun := fun f' ↦ match hx : eFace.symm f'.1 with
        | Sum.inl F => Sum.inl ⟨F, by
            have h := congrArg (rotationFaceDegree G' ρ') (Equiv.apply_symm_apply eFace f'.1)
            rw [hx, hdeg_ψ] at h; exact h.trans f'.2⟩
        | Sum.inr i => Sum.inr i
      left_inv := by
        rintro (⟨F, _⟩ | i) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;>
          split <;> rename_i heq <;> rw [Equiv.symm_apply_apply] at heq <;> cases heq <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by
        dsimp only; split <;> rename_i heq <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;>
          exact Subtype.ext (by dsimp only; rw [← heq, Equiv.apply_symm_apply]) }
  refine ⟨hrot', ?_, fun hconn ↦ ?_⟩
  · have h4_split := card_subtype_add_two_of_ne (fun f ↦ rotationFaceDegree G ρ f = 4)
      hFne hdeg₁ hdeg₂
    have h4_eq : Fintype.card {f' : RotationFace G' ρ' // rotationFaceDegree G' ρ' f' = 4} =
        Fintype.card {F : {F // F ≠ F₁ ∧ F ≠ F₂} // rotationFaceDegree G ρ F.1 = 4} + 4 := by
      simpa [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr e4).symm
    omega
  · have hF_split := card_subtype_add_two_of_ne (fun _ : RotationFace G ρ ↦ True)
      hFne trivial trivial
    have hF_card1 : Fintype.card {a : RotationFace G ρ // True} =
        Fintype.card (RotationFace G ρ) :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial)
    have hF_card2 : Fintype.card {a : {a : RotationFace G ρ // a ≠ F₁ ∧ a ≠ F₂} // True} =
        Fintype.card {F : RotationFace G ρ // F ≠ F₁ ∧ F ≠ F₂} :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial)
    have hF_tot : Fintype.card (RotationFace G' ρ') =
        Fintype.card {F : RotationFace G ρ // F ≠ F₁ ∧ F ≠ F₂} + 4 := by
      simpa [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr eFace).symm
    have hF_eq : (Fintype.card (RotationFace G' ρ') : ℤ) =
        (Fintype.card (RotationFace G ρ) : ℤ) + 2 := by
      have : Fintype.card (RotationFace G' ρ') = Fintype.card (RotationFace G ρ) + 2 := by omega
      exact_mod_cast this
    have hE_card : (G'.edgeFinset.card : ℤ) = (G.edgeFinset.card : ℤ) + 4 := by
      exact_mod_cast handleAdd_edgeFinset_card
        hv_inj (fun i j ↦ hdj i (3 - j)) hnadj
    have hconn' : G'.Connected :=
      { preconnected := fun a b ↦ (hconn.preconnected a b).mono le_sup_left
        nonempty := hconn.nonempty }
    have heul := euler_formula_of_isGraphRotation hconn ⟨d₀⟩ hρ
    have heul' := euler_formula_of_isGraphRotation hconn' ⟨E.symm (Sum.inl d₀)⟩ hrot'
    omega

end HandleAddition

end Papers.arxiv_2405_05368
