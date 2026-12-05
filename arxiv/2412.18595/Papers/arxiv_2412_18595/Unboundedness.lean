module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import Papers.arxiv_2412_18595.OnePlanarDefs
public import Papers.arxiv_2412_18595.Subdivision
public import Papers.arxiv_2412_18595.VoltageGirth

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unbounded Basis Number of IC-Planar Cubic Graphs (Theorem 4.1)

This module completes the formalization of Section 4, Theorem 4.1 (`\label{notbounded}`,
`ml1p.tex` L680–693) of `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*) under
standard Lean axioms (importing Schmeichel's unbounded basis number theorem and vertex-splitting
degree reduction from `Papers.«arxiv-2412.18595».VoltageGirth`):

1. **General-Position Straight-Line Drawing and Crossing Subdivision into IC-Planar Graphs**
   (`ml1p.tex` L690–692):
   * `IsIteratedSubdivision`, `exists_isSimpleDrawing_segment_of_norm_eq_one`,
     `SubdividedVert`, and `exists_icPlanar_subdivision`.
2. **Theorem 4.1 (`\label{notbounded}`, `ml1p.tex` L682–684)**:
   * `exists_icPlanar_maxDegree_three_basisNumber_ge_nat` and
     `exists_icPlanar_maxDegree_three_basisNumber_ge`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4,
Theorem 4.1 `\label{notbounded}`, L680–693).

-/

public section

open Complex Function Metric Set SimpleGraph Topology
open scoped Sym2 unitInterval

namespace Papers.arxiv_2412_18595

universe u

/-! ### 1. Straight-Line Drawings and Crossing Subdivisions (`ml1p.tex` L690–692) -/

section CrossingSubdivision

/-- Reflexive-transitive closure of single-edge simple-graph subdivision up to graph isomorphism
within a universe `Type u`. -/
inductive IsIteratedSubdivision {V₁ : Type u} (G₁ : SimpleGraph V₁) :
    ∀ {V₂ : Type u}, SimpleGraph V₂ → Prop
  | of_iso {V₂ : Type u} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
      IsIteratedSubdivision G₁ G₂
  | step {V₂ V₃ : Type u} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
      {u v : V₂} (hprev : IsIteratedSubdivision G₁ G₂) (huv : G₂.Adj u v)
      (hiso : G₂.subdivideEdge s(u, v) ≃g G₃) :
      IsIteratedSubdivision G₁ G₃

/-- Transitivity of `IsIteratedSubdivision`. -/
theorem IsIteratedSubdivision.trans {V₁ V₂ V₃ : Type u} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (h12 : IsIteratedSubdivision G₁ G₂) (h23 : IsIteratedSubdivision G₂ G₃) :
    IsIteratedSubdivision G₁ G₃ := by
  induction h23 with
  | of_iso e =>
    cases h12 with
    | of_iso e' => exact .of_iso (e'.trans e)
    | step hprev huv hiso => exact .step hprev huv (hiso.trans e)
  | step _ huv hiso ih => exact .step ih huv hiso

/-- Single-edge subdivision preserves `basisNumber` across `IsIteratedSubdivision`. -/
theorem IsIteratedSubdivision.basisNumber_eq {V₁ V₂ : Type u} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h : IsIteratedSubdivision G₁ G₂) :
    basisNumber G₂ = basisNumber G₁ := by
  suffices ∀ {W : Type u} {H : SimpleGraph W}, IsIteratedSubdivision G₁ H →
      ∀ [Finite W], basisNumber H = basisNumber G₁ from this h
  intro W H hH
  induction hH with
  | of_iso e => intro _; exact (basisNumber_congr e).symm
  | @step V₂' _ _ _ _ _ _ huv hiso ih =>
    intro _
    have : Finite (V₂' ⊕ Unit) := Finite.of_equiv _ hiso.toEquiv.symm
    have _ : Finite V₂' := Finite.of_injective (Sum.inl : V₂' → V₂' ⊕ Unit) Sum.inl_injective
    rw [← basisNumber_congr hiso, basisNumber_subdivideEdge huv, ih]

private lemma subdivideEdge_adj_inl_inl_iff {V : Type u} (G : SimpleGraph V) (u v a b : V) :
    (G.subdivideEdge s(u, v)).Adj (Sum.inl a) (Sum.inl b) ↔
      s(a, b) ≠ s(u, v) ∧ G.Adj a b :=
  (G.subdivideEdge_adj_inl_inl s(u, v) a b).trans and_comm

private lemma subdivideEdge_adj_inl_inr_iff {V : Type u} (G : SimpleGraph V) (u v a : V) :
    (G.subdivideEdge s(u, v)).Adj (Sum.inl a) (Sum.inr ()) ↔ a = u ∨ a = v :=
  (G.subdivideEdge_adj_inl_inr s(u, v) a ()).trans Sym2.mem_iff

private lemma subdivideEdge_adj_inr_inl_iff {V : Type u} (G : SimpleGraph V) (u v b : V) :
    (G.subdivideEdge s(u, v)).Adj (Sum.inr ()) (Sum.inl b) ↔ b = u ∨ b = v :=
  (G.subdivideEdge_adj_inr_inl s(u, v) () b).trans Sym2.mem_iff

private lemma subdivideEdge_adj_inr_inr_iff {V : Type u} (G : SimpleGraph V) (u v : V) :
    (G.subdivideEdge s(u, v)).Adj (Sum.inr ()) (Sum.inr ()) ↔ False :=
  iff_false_intro (G.subdivideEdge_adj_inr_inr s(u, v) () ())

private lemma degree_subdivideEdge_inl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (a : V)
    [DecidableRel (G.subdivideEdge s(u, v)).Adj] :
    (G.subdivideEdge s(u, v)).degree (Sum.inl a) = G.degree a := by
  classical
  rw [← (G.subdivideEdge s(u, v)).card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun y _ ↦ match y with | .inl b => b | .inr () => if a = u then v else u)
    (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_) (fun b hb ↦ ?_)
  · have hadj := ((G.subdivideEdge s(u, v)).mem_neighborFinset _ _).mp hy
    rcases y with b | ⟨⟩
    · exact (G.mem_neighborFinset _ _).mpr ((subdivideEdge_adj_inl_inl_iff G u v a b).mp hadj).2
    · rcases (subdivideEdge_adj_inl_inr_iff G u v a).mp hadj with rfl | rfl
      · simpa using (G.mem_neighborFinset _ _).mpr huv
      · simpa [huv.ne.symm] using (G.mem_neighborFinset _ _).mpr huv.symm
  · have h₁ := ((G.subdivideEdge s(u, v)).mem_neighborFinset _ _).mp hy₁
    have h₂ := ((G.subdivideEdge s(u, v)).mem_neighborFinset _ _).mp hy₂
    rcases y₁ with b₁ | ⟨⟩ <;> rcases y₂ with b₂ | ⟨⟩
    · exact congrArg Sum.inl hEq
    · rw [subdivideEdge_adj_inl_inl_iff] at h₁
      rcases (subdivideEdge_adj_inl_inr_iff G u v a).mp h₂ with rfl | rfl
      · simp only [↓reduceIte] at hEq; exact (h₁.1 (hEq ▸ rfl)).elim
      · simp only [huv.ne.symm, ↓reduceIte] at hEq; exact (h₁.1 (hEq ▸ Sym2.eq_swap)).elim
    · rw [subdivideEdge_adj_inl_inl_iff] at h₂
      rcases (subdivideEdge_adj_inl_inr_iff G u v a).mp h₁ with rfl | rfl
      · simp only [↓reduceIte] at hEq; exact (h₂.1 (hEq ▸ rfl)).elim
      · simp only [huv.ne.symm, ↓reduceIte] at hEq; exact (h₂.1 (hEq ▸ Sym2.eq_swap)).elim
    · rfl
  · have hab : G.Adj a b := (G.mem_neighborFinset _ _).mp hb
    by_cases heq : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Sum.inr (), ((G.subdivideEdge s(a, b)).mem_neighborFinset _ _).mpr
          ((subdivideEdge_adj_inl_inr_iff G a b a).mpr (Or.inl rfl)), by simp⟩
      · exact ⟨Sum.inr (), ((G.subdivideEdge s(b, a)).mem_neighborFinset _ _).mpr
          ((subdivideEdge_adj_inl_inr_iff G b a a).mpr (Or.inr rfl)), by simp [huv.ne.symm]⟩
    · exact ⟨Sum.inl b, ((G.subdivideEdge s(u, v)).mem_neighborFinset _ _).mpr
        ((subdivideEdge_adj_inl_inl_iff G u v a b).mpr ⟨heq, hab⟩), rfl⟩

private lemma degree_subdivideEdge_inr {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.subdivideEdge s(u, v)).Adj] :
    (G.subdivideEdge s(u, v)).degree (Sum.inr ()) = 2 := by
  classical
  rw [← (G.subdivideEdge s(u, v)).card_neighborFinset_eq_degree]
  have hset : (G.subdivideEdge s(u, v)).neighborFinset (Sum.inr ()) =
      {Sum.inl u, Sum.inl v} := by
    ext y; rw [SimpleGraph.mem_neighborFinset]
    rcases y with b | ⟨⟩
    · rw [subdivideEdge_adj_inr_inl_iff]; simp
    · rw [subdivideEdge_adj_inr_inr_iff]; simp
  rw [hset, Finset.card_pair (fun h ↦ huv.ne (Sum.inl_injective h))]

private lemma maxDegree_subdivideEdge_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.subdivideEdge s(u, v)).Adj] (h2 : 2 ≤ G.maxDegree) :
    (G.subdivideEdge s(u, v)).maxDegree = G.maxDegree := by
  have _ : Nonempty V := ⟨u⟩
  apply le_antisymm
  · refine (G.subdivideEdge s(u, v)).maxDegree_le_of_forall_degree_le G.maxDegree fun y ↦ ?_
    rcases y with a | ⟨⟩
    · rw [degree_subdivideEdge_inl G huv a]; exact G.degree_le_maxDegree a
    · rw [degree_subdivideEdge_inr G huv]; exact h2
  · obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    rw [hw, ← degree_subdivideEdge_inl G huv w]
    exact (G.subdivideEdge s(u, v)).degree_le_maxDegree (Sum.inl w)

/-- If `2 ≤ G₁.maxDegree`, then every iterated subdivision `G₂` of `G₁` preserves `maxDegree`. -/
theorem IsIteratedSubdivision.maxDegree_eq {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : IsIteratedSubdivision G₁ G₂) (h2 : 2 ≤ G₁.maxDegree) :
    G₂.maxDegree = G₁.maxDegree := by
  suffices ∀ {W : Type u} {H : SimpleGraph W}, IsIteratedSubdivision G₁ H →
      ∀ [Fintype W] [DecidableRel H.Adj], H.maxDegree = G₁.maxDegree from this h
  intro W H hH
  induction hH with
  | of_iso e => intro _ _; exact e.symm.maxDegree_eq
  | @step V₂' _ _ _ _ _ _ huv hiso ih =>
    intro _ _
    classical
    have : Finite (V₂' ⊕ Unit) := Finite.of_equiv _ hiso.toEquiv.symm
    have : Finite V₂' := Finite.of_injective (Sum.inl : V₂' → V₂' ⊕ Unit) Sum.inl_injective
    let _ : Fintype V₂' := Fintype.ofFinite V₂'
    have hih := ih
    rw [← hiso.maxDegree_eq, maxDegree_subdivideEdge_eq _ huv (hih.symm ▸ h2), hih]

/-! #### General-position straight-line drawing on `S¹` -/

private lemma mem_segment_Ioo_iff (p q z : ℂ) :
    z ∈ _root_.Path.segment p q '' Ioo (0 : I) 1 ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q = z :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
      by rw [← h, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, h]⟩⟩

private lemma segment_Ioo_symm (p q : ℂ) :
    _root_.Path.segment p q '' Ioo (0 : I) 1 = _root_.Path.segment q p '' Ioo (0 : I) 1 := by
  ext z; simp only [mem_segment_Ioo_iff]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩ <;>
    rwa [sub_sub_cancel, add_comm]

private lemma segment_Ioo_eq_of_mk_eq {V : Type*} {ν : V → ℂ} {u v u' v' : V}
    (heq : s(u, v) = s(u', v')) :
    _root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1 =
      _root_.Path.segment (ν u') (ν v') '' Ioo (0 : I) 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_Ioo_symm (ν u) (ν v)

private lemma norm_sq_affine (p q : ℂ) (t : ℝ) :
    ‖(1 - t) • p + t • q‖ ^ 2 =
      (1 - t) * ‖p‖ ^ 2 + t * ‖q‖ ^ 2 - t * (1 - t) * ‖p - q‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_lt_one_affine {p q : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(1 - t) • p + t • q‖ < 1 := by
  have hdiff : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hpq)
  have htpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsq : ‖(1 - t) • p + t • q‖ ^ 2 < 1 := by rw [norm_sq_affine, hp, hq]; nlinarith
  nlinarith [norm_nonneg ((1 - t) • p + t • q)]

private lemma mem_pair_of_norm_one_affine {p q r : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hpq : p ≠ q)
    (hr_eq : (1 - t) • p + t • q = r) : r = p ∨ r = q := by
  have hdiff : ‖p - q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
  have hsq : t * (1 - t) * ‖p - q‖ ^ 2 = 0 := by
    have h := norm_sq_affine p q t; rw [hr_eq, hr, hp, hq] at h; linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hdiff) with rfl | h1
  · exact Or.inl (by simpa using hr_eq.symm)
  · exact Or.inr (by simpa [show t = 1 by linarith] using hr_eq.symm)

private lemma subsingleton_inter_segment_Ioo {V : Type*} {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ w, ‖ν w‖ = 1) {u₁ v₁ u₂ v₂ : V} (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ((_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1)).Subsingleton := by
  intro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩; by_contra hxy
  rcases (mem_segment_Ioo_iff (ν u₁) (ν v₁) x).mp hx₁ with ⟨a₁, -, hxa₁⟩
  rcases (mem_segment_Ioo_iff (ν u₁) (ν v₁) y).mp hy₁ with ⟨b₁, -, hyb₁⟩
  rcases (mem_segment_Ioo_iff (ν u₂) (ν v₂) x).mp hx₂ with ⟨a₂, -, hxa₂⟩
  rcases (mem_segment_Ioo_iff (ν u₂) (ν v₂) y).mp hy₂ with ⟨b₂, -, hyb₂⟩
  have hdiff₁ : y - x = (b₁ - a₁) • (ν v₁ - ν u₁) := by rw [← hxa₁, ← hyb₁]; module
  have hdiff₂ : y - x = (b₂ - a₂) • (ν v₂ - ν u₂) := by rw [← hxa₂, ← hyb₂]; module
  have hb₂a₂ : b₂ - a₂ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr (Ne.symm hxy) (by rw [hdiff₂, h0, zero_smul])
  let c : ℝ := (b₂ - a₂)⁻¹ * (b₁ - a₁)
  have hrel : ν v₂ - ν u₂ = c • (ν v₁ - ν u₁) := by
    have hsmul := congrArg (fun z ↦ (b₂ - a₂)⁻¹ • z) (hdiff₂.symm.trans hdiff₁)
    rw [smul_smul, inv_mul_cancel₀ hb₂a₂, one_smul, smul_smul] at hsmul; exact hsmul
  have hp₂ : (1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁ = ν u₂ := by
    have hx_eq : (1 - a₁) • ν u₁ + a₁ • ν v₁ = ν u₂ + a₂ • (c • (ν v₁ - ν u₁)) := by
      rw [← hrel]
      calc (1 - a₁) • ν u₁ + a₁ • ν v₁ = (1 - a₂) • ν u₂ + a₂ • ν v₂ := hxa₁.trans hxa₂.symm
        _ = ν u₂ + a₂ • (ν v₂ - ν u₂) := by module
    calc (1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁ =
        ((1 - a₁) • ν u₁ + a₁ • ν v₁) - a₂ • (c • (ν v₁ - ν u₁)) := by module
      _ = ν u₂ := by rw [hx_eq, add_sub_cancel_right]
  have hq₂ : (1 - (a₁ - (a₂ - 1) * c)) • ν u₁ + (a₁ - (a₂ - 1) * c) • ν v₁ = ν v₂ := by
    calc (1 - (a₁ - (a₂ - 1) * c)) • ν u₁ + (a₁ - (a₂ - 1) * c) • ν v₁ =
        ((1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁) + c • (ν v₁ - ν u₁) := by module
      _ = ν u₂ + (ν v₂ - ν u₂) := by rw [hp₂, ← hrel]
      _ = ν v₂ := add_sub_cancel _ _
  rcases mem_pair_of_norm_one_affine (hnorm u₁) (hnorm v₁) (hnorm u₂) (hν.ne huv₁) hp₂ with
    hu₂ | hu₂ <;> rcases mem_pair_of_norm_one_affine (hnorm u₁) (hnorm v₁) (hnorm v₂)
      (hν.ne huv₁) hq₂ with hv₂ | hv₂
  · exact huv₂ ((hν hu₂).trans (hν hv₂).symm)
  · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨(hν hu₂).symm, (hν hv₂).symm⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨(hν hv₂).symm, (hν hu₂).symm⟩))
  · exact huv₂ ((hν hu₂).trans (hν hv₂).symm)

private lemma eq_of_same_ray_unitCircle {p x : ℂ} (hp : ‖p‖ = 1) (hx : ‖x‖ < 1)
    {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (heq₁ : (1 - s₁) • p + s₁ • SimpleGraph.unitCirclePoint t₁ = x)
    (heq₂ : (1 - s₂) • p + s₂ • SimpleGraph.unitCirclePoint t₂ = x) : t₁ = t₂ := by
  have hpz₂ : p ≠ SimpleGraph.unitCirclePoint t₂ := fun h ↦ by
    rw [← h, ← add_smul, sub_add_cancel, one_smul] at heq₂
    rw [← heq₂, hp] at hx; exact lt_irrefl 1 hx
  have hz₁ : (1 - s₁⁻¹ * s₂) • p + (s₁⁻¹ * s₂) • SimpleGraph.unitCirclePoint t₂ =
      SimpleGraph.unitCirclePoint t₁ := by
    have hsub : s₁ • (SimpleGraph.unitCirclePoint t₁ - p) =
        s₂ • (SimpleGraph.unitCirclePoint t₂ - p) := by
      calc s₁ • (SimpleGraph.unitCirclePoint t₁ - p)
          = (1 - s₁) • p + s₁ • SimpleGraph.unitCirclePoint t₁ - p := by module
        _ = (1 - s₂) • p + s₂ • SimpleGraph.unitCirclePoint t₂ - p := by rw [heq₁, heq₂]
        _ = s₂ • (SimpleGraph.unitCirclePoint t₂ - p) := by module
    have hsmul := congrArg (fun z ↦ s₁⁻¹ • z) hsub
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs₁.1), one_smul, smul_smul] at hsmul
    calc (1 - s₁⁻¹ * s₂) • p + (s₁⁻¹ * s₂) • SimpleGraph.unitCirclePoint t₂
        = p + (s₁⁻¹ * s₂) • (SimpleGraph.unitCirclePoint t₂ - p) := by module
      _ = p + (SimpleGraph.unitCirclePoint t₁ - p) := by rw [← hsmul]
      _ = SimpleGraph.unitCirclePoint t₁ := add_sub_cancel _ _
  rcases mem_pair_of_norm_one_affine hp (SimpleGraph.norm_unitCirclePoint t₂)
      (SimpleGraph.norm_unitCirclePoint t₁) hpz₂ hz₁ with htp | htt
  · rw [htp, ← add_smul, sub_add_cancel, one_smul] at heq₁
    rw [← heq₁, hp] at hx; exact (lt_irrefl 1 hx).elim
  · exact SimpleGraph.unitCirclePoint_injective htt

private lemma fin_succ_pair_cases' {n : ℕ} {a b : Fin (n + 1)} (hab : a ≠ b) :
    (∃ i : Fin n, s(a, b) = s(i.castSucc, Fin.last n)) ∨
      ∃ i j : Fin n, i ≠ j ∧ s(a, b) = s(i.castSucc, j.castSucc) := by
  rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  · exact Or.inr ⟨i, j, fun h ↦ hab (congrArg Fin.castSucc h), rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨j, Sym2.eq_swap⟩
  · exact (hab rfl).elim

private def badRayUnitCircle {n : ℕ} (ν₀ : Fin n → ℂ)
    (q : Fin n × Fin n × Fin n × Fin n × Fin n) : Set ℝ :=
  {t : ℝ | q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2.1 ∧ s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2.1) ∧
    ∃ x ∈ (_root_.Path.segment (ν₀ q.1) (ν₀ q.2.1) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν₀ q.2.2.1) (ν₀ q.2.2.2.1) '' Ioo (0 : I) 1),
      ∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) • ν₀ q.2.2.2.2 + s • SimpleGraph.unitCirclePoint t = x}

private lemma exists_generalPosition_on_unitCircle :
    ∀ n : ℕ, ∃ ν : Fin n → ℂ, Injective ν ∧ (∀ i, ‖ν i‖ = 1) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : Fin n⦄, u₁ ≠ v₁ → u₂ ≠ v₂ → u₃ ≠ v₃ →
        s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν u₃) (ν v₃) '' Ioo (0 : I) 1) = ∅
  | 0 => ⟨Fin.elim0, injective_of_subsingleton _, fun i ↦ i.elim0, fun u₁ ↦ u₁.elim0⟩
  | n + 1 => by
    obtain ⟨ν₀, hν₀, hnorm₀, hno3⟩ := exists_generalPosition_on_unitCircle n
    have hbad₁ : (⋃ i : Fin n, {t : ℝ | SimpleGraph.unitCirclePoint t = ν₀ i}).Finite :=
      Set.finite_iUnion fun i ↦ Set.Subsingleton.finite fun _ ht₁ _ ht₂ ↦
        SimpleGraph.unitCirclePoint_injective (ht₁.trans ht₂.symm)
    have hbad₂ : (⋃ q : Fin n × Fin n × Fin n × Fin n × Fin n, badRayUnitCircle ν₀ q).Finite :=
      Set.finite_iUnion fun ⟨a₁, b₁, a₂, b₂, i⟩ ↦ Set.Subsingleton.finite fun _
          ⟨hab₁, hab₂, hne, x₁, hx₁, s₁, hs₁, heq₁⟩ _ ⟨_, _, _, x₂, hx₂, _, _, heq₂⟩ ↦ by
        rcases (mem_segment_Ioo_iff (ν₀ a₁) (ν₀ b₁) x₁).mp hx₁.1 with ⟨r, hr, rfl⟩
        exact eq_of_same_ray_unitCircle (hnorm₀ i)
          (norm_lt_one_affine (hnorm₀ a₁) (hnorm₀ b₁) (hν₀.ne hab₁) hr) hs₁ heq₁
          (subsingleton_inter_segment_Ioo hν₀ hnorm₀ hab₁ hab₂ hne hx₁ hx₂ ▸ heq₂)
    obtain ⟨t₀, -, ht₀⟩ := (Set.infinite_univ.sdiff (hbad₁.union hbad₂)).nonempty
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at ht₀
    let ν : Fin (n + 1) → ℂ := Fin.snoc ν₀ (SimpleGraph.unitCirclePoint t₀)
    have hnorm : ∀ i, ‖ν i‖ = 1 :=
      Fin.lastCases (by simp [ν]) fun i ↦ by simpa [ν] using hnorm₀ i
    have hν : Injective ν :=
      Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) fun j h ↦ (ht₀.1 j (by simpa [ν] using h)).elim)
        fun i ↦ Fin.lastCases (fun h ↦ (ht₀.1 i (by simpa [ν] using h.symm)).elim)
          fun j h ↦ congrArg Fin.castSucc (hν₀ (by simpa [ν] using h))
    have hsc : ∀ i : Fin n, ν i.castSucc = ν₀ i := fun i ↦ by simp [ν]
    have hsl : ν (Fin.last n) = SimpleGraph.unitCirclePoint t₀ := by simp [ν]
    have hD_top := (⊤ : SimpleGraph (Fin (n + 1))).isGoodDrawing_segment_of_norm_eq_one hν hnorm
    have h2last : ∀ {a b c d : Fin (n + 1)} {i j : Fin n} {x : ℂ},
        s(a, b) ≠ s(c, d) → s(a, b) = s(i.castSucc, Fin.last n) →
        s(c, d) = s(j.castSucc, Fin.last n) →
        x ∈ _root_.Path.segment (ν a) (ν b) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν c) (ν d) '' Ioo (0 : I) 1 → False := by
      intro a b c d i j x hne ha hb hx₁ hx₂
      have hab : a ≠ b := fun h ↦ by
        subst h
        exact Fin.castSucc_ne_last i (Sym2.mk_isDiag_iff.mp (ha ▸ Sym2.mk_isDiag_iff.mpr rfl))
      have hcd : c ≠ d := fun h ↦ by
        subst h
        exact Fin.castSucc_ne_last j (Sym2.mk_isDiag_iff.mp (hb ▸ Sym2.mk_isDiag_iff.mpr rfl))
      exact Set.disjoint_left.mp (hD_top.disjoint_image_Ioo_of_incident hab hcd hne
        ⟨Fin.last n, ha ▸ Sym2.mem_mk_right _ _, hb ▸ Sym2.mem_mk_right _ _⟩) hx₁ hx₂
    have hmk_ne : ∀ {a₁ b₁ a₂ b₂ : Fin n},
        s(a₁.castSucc, b₁.castSucc) ≠ s(a₂.castSucc, b₂.castSucc) → s(a₁, b₁) ≠ s(a₂, b₂) :=
      fun h hEq ↦ h (by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
    have h1last : ∀ {u₁ v₁ u₂ v₂ u₃ v₃ : Fin (n + 1)} {a₁ b₁ a₂ b₂ i : Fin n} {x : ℂ},
        a₁ ≠ b₁ → a₂ ≠ b₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        s(u₁, v₁) = s(a₁.castSucc, b₁.castSucc) → s(u₂, v₂) = s(a₂.castSucc, b₂.castSucc) →
        s(u₃, v₃) = s(i.castSucc, Fin.last n) →
        x ∈ _root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν u₃) (ν v₃) '' Ioo (0 : I) 1 → False := by
      intro u₁ v₁ u₂ v₂ u₃ v₃ a₁ b₁ a₂ b₂ i x hab₁ hab₂ hne he₁ he₂ he₃ hx₁ hx₂ hx₃
      rw [segment_Ioo_eq_of_mk_eq he₁, hsc, hsc] at hx₁
      rw [segment_Ioo_eq_of_mk_eq he₂, hsc, hsc] at hx₂
      rw [segment_Ioo_eq_of_mk_eq he₃, hsc, hsl, mem_segment_Ioo_iff] at hx₃
      exact ht₀.2 (a₁, b₁, a₂, b₂, i) ⟨hab₁, hab₂, hmk_ne (he₁ ▸ he₂ ▸ hne), x, ⟨hx₁, hx₂⟩, hx₃⟩
    refine ⟨ν, hν, hnorm, fun u₁ v₁ u₂ v₂ u₃ v₃ huv₁ huv₂ huv₃ h12 h13 h23 ↦ ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨⟨hx₁, hx₂⟩, hx₃⟩
    rcases fin_succ_pair_cases' huv₁ with ⟨i₁, he₁⟩ | ⟨a₁, b₁, hab₁, he₁⟩ <;>
      rcases fin_succ_pair_cases' huv₂ with ⟨i₂, he₂⟩ | ⟨a₂, b₂, hab₂, he₂⟩ <;>
      rcases fin_succ_pair_cases' huv₃ with ⟨i₃, he₃⟩ | ⟨a₃, b₃, hab₃, he₃⟩
    · exact h2last h12 he₁ he₂ hx₁ hx₂
    · exact h2last h12 he₁ he₂ hx₁ hx₂
    · exact h2last h13 he₁ he₃ hx₁ hx₃
    · exact h1last hab₂ hab₃ h23 he₂ he₃ he₁ hx₂ hx₃ hx₁
    · exact h2last h23 he₂ he₃ hx₂ hx₃
    · exact h1last hab₁ hab₃ h13 he₁ he₃ he₂ hx₁ hx₃ hx₂
    · exact h1last hab₁ hab₂ h12 he₁ he₂ he₃ hx₁ hx₂ hx₃
    · rw [segment_Ioo_eq_of_mk_eq he₁, hsc, hsc] at hx₁
      rw [segment_Ioo_eq_of_mk_eq he₂, hsc, hsc] at hx₂
      rw [segment_Ioo_eq_of_mk_eq he₃, hsc, hsc] at hx₃
      exact (hno3 hab₁ hab₂ hab₃ (hmk_ne (he₁ ▸ he₂ ▸ h12)) (hmk_ne (he₁ ▸ he₃ ▸ h13))
        (hmk_ne (he₂ ▸ he₃ ▸ h23))).subset ⟨⟨hx₁, hx₂⟩, hx₃⟩

/-- Every finite simple graph `G` admits a straight-line simple (general-position) drawing with
all vertices placed on the unit circle `S¹ ⊆ ℂ` (so every pair of edges meets in at most one
interior point, no vertex lies on an open chord, and no three chords share an interior point). -/
theorem exists_isSimpleDrawing_segment_of_norm_eq_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ ν : V → ℂ, (∀ v : V, ‖ν v‖ = 1) ∧
      G.IsSimpleDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  obtain ⟨ν₀, hν₀, hnorm₀, hno3⟩ := exists_generalPosition_on_unitCircle (Nat.card V)
  let ν : V → ℂ := ν₀ ∘ e
  have hν : Injective ν := hν₀.comp e.injective
  have hnorm : ∀ v, ‖ν v‖ = 1 := fun v ↦ hnorm₀ (e v)
  refine ⟨ν, hnorm, G.isGoodDrawing_segment_of_norm_eq_one hν hnorm,
    fun _ _ _ _ h₁ h₂ hne ↦ (subsingleton_inter_segment_Ioo hν hnorm h₁.ne h₂.ne hne).finite,
    fun _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
  have hmap : ∀ {a b c d : V}, s(a, b) ≠ s(c, d) → s(e a, e b) ≠ s(e c, e d) := fun h hEq ↦ h (by
    rcases Sym2.eq_iff.mp hEq with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [e.injective r1, e.injective r2]
    · rw [e.injective r1, e.injective r2, Sym2.eq_swap])
  exact hno3 (e.injective.ne h₁.ne) (e.injective.ne h₂.ne) (e.injective.ne h₃.ne)
    (hmap h12) (hmap h13) (hmap h23)

/-! #### Simultaneous subdivision of edges into an IC-plane straight-line drawing -/

private lemma exists_bracketing_points {m : ℕ} (t : Fin m → ℝ)
    (h01 : ∀ j : Fin m, t j ∈ Ioo (0 : ℝ) 1) (hmono : StrictMono t) :
    ∃ s : Fin (2 * m) → ℝ,
      StrictMono s ∧
      (∀ i : Fin (2 * m), s i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ j : Fin m,
        s ⟨2 * j.1, by omega⟩ < t j ∧ t j < s ⟨2 * j.1 + 1, by omega⟩) := by
  let s : Fin (2 * m) → ℝ := fun i ↦
    if heven : i.1 % 2 = 0 then
      let j : ℕ := i.1 / 2
      if hj : j = 0 then t ⟨0, by omega⟩ / 2
      else (t ⟨j - 1, by omega⟩ + 2 * t ⟨j, by omega⟩) / 3
    else
      let j : ℕ := i.1 / 2
      if hj : j + 1 = m then (t ⟨j, by omega⟩ + 1) / 2
      else (2 * t ⟨j, by omega⟩ + t ⟨j + 1, by omega⟩) / 3
  have hs_even0 : ∀ (h0 : 0 < m), s ⟨0, by omega⟩ = t ⟨0, h0⟩ / 2 := fun h0 ↦ by simp [s]
  have hs_even_succ : ∀ (j : ℕ) (hj : j + 1 < m),
      s ⟨2 * (j + 1), by omega⟩ = (t ⟨j, by omega⟩ + 2 * t ⟨j + 1, hj⟩) / 3 := fun j hj ↦ by
    have hmod : (2 * (j + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (j + 1)) / 2 = j + 1 := by omega
    simp only [s, hmod, ↓reduceDIte, hdiv, Nat.succ_ne_zero, Nat.add_sub_cancel]
  have hs_odd_lt : ∀ (j : ℕ) (hj : j + 1 < m),
      s ⟨2 * j + 1, by omega⟩ = (2 * t ⟨j, by omega⟩ + t ⟨j + 1, hj⟩) / 3 := fun j hj ↦ by
    have hmod : ¬ (2 * j + 1) % 2 = 0 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    have hne : j + 1 ≠ m := by omega
    simp only [s, hmod, ↓reduceDIte, hdiv, hne]
  have hs_odd_last : ∀ (j : ℕ) (hj : j + 1 = m),
      s ⟨2 * j + 1, by omega⟩ = (t ⟨j, by omega⟩ + 1) / 2 := fun j hj ↦ by
    have hmod : ¬ (2 * j + 1) % 2 = 0 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp only [s, hmod, ↓reduceDIte, hdiv, hj]
  have hbracket : ∀ j : Fin m,
      s ⟨2 * j.1, by omega⟩ < t j ∧ t j < s ⟨2 * j.1 + 1, by omega⟩ := by
    intro ⟨j, hj⟩; constructor
    · cases j with
      | zero =>
        change s ⟨0, by omega⟩ < t ⟨0, hj⟩
        rw [hs_even0 hj]; linarith [(h01 ⟨0, hj⟩).1]
      | succ j' =>
        rw [hs_even_succ j' hj]
        linarith [hmono (Fin.mk_lt_mk.mpr (show j' < j' + 1 by omega) :
          (⟨j', by omega⟩ : Fin m) < ⟨j' + 1, hj⟩)]
    · by_cases hlast : j + 1 = m
      · rw [hs_odd_last j hlast]; linarith [(h01 ⟨j, hj⟩).2]
      · have hj1 : j + 1 < m := by omega
        rw [hs_odd_lt j hj1]
        linarith [hmono (Fin.mk_lt_mk.mpr (show j < j + 1 by omega) :
          (⟨j, hj⟩ : Fin m) < ⟨j + 1, hj1⟩)]
  have hstep : ∀ k : ℕ, (hk : k + 1 < 2 * m) → s ⟨k, by omega⟩ < s ⟨k + 1, hk⟩ := by
    intro k hk
    by_cases hmod : k % 2 = 0
    · let j : ℕ := k / 2
      have hj : j < m := by omega
      have h1 : (⟨k, by omega⟩ : Fin (2 * m)) = ⟨2 * j, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨k + 1, hk⟩ : Fin (2 * m)) = ⟨2 * j + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1, h2]; exact (hbracket ⟨j, hj⟩).1.trans (hbracket ⟨j, hj⟩).2
    · let j : ℕ := k / 2
      have hj1 : j + 1 < m := by omega
      have h1 : (⟨k, by omega⟩ : Fin (2 * m)) = ⟨2 * j + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (⟨k + 1, hk⟩ : Fin (2 * m)) = ⟨2 * (j + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1, h2, hs_odd_lt j hj1, hs_even_succ j hj1]
      linarith [hmono (Fin.mk_lt_mk.mpr (show j < j + 1 by omega) :
        (⟨j, by omega⟩ : Fin m) < ⟨j + 1, hj1⟩)]
  have hchain : ∀ d a (ha : a + d < 2 * m), 0 < d → s ⟨a, by omega⟩ < s ⟨a + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro _ _ h; omega
    | succ d ih =>
      intro a ha _
      by_cases hd0 : d = 0
      · subst hd0; exact hstep a ha
      · exact (ih a (by omega) (by omega)).trans (hstep (a + d) (by omega))
  have hstrict : StrictMono s := fun ⟨a, ha⟩ ⟨b, hb⟩ hlt ↦ by
    have hlt' : a < b := hlt
    exact (hchain (b - a) a (by omega) (by omega)).trans_eq
      (congrArg s (Fin.ext (by dsimp only; omega)))
  refine ⟨s, hstrict, fun i ↦ ?_, hbracket⟩
  have hi := i.2
  have hm0 : 0 < m := by omega
  have hge0 : s ⟨0, by omega⟩ ≤ s i := hstrict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have hle_last : s i ≤ s ⟨2 * (m - 1) + 1, by omega⟩ :=
    hstrict.monotone (Fin.mk_le_mk.mpr (by omega))
  have h0_pos : 0 < s ⟨0, by omega⟩ := by rw [hs_even0 hm0]; linarith [(h01 ⟨0, hm0⟩).1]
  have hlast_lt : s ⟨2 * (m - 1) + 1, by omega⟩ < 1 := by
    rw [hs_odd_last (m - 1) (by omega)]; linarith [(h01 ⟨m - 1, by omega⟩).2]
  exact ⟨lt_of_lt_of_le h0_pos hge0, lt_of_le_of_lt hle_last hlast_lt⟩

/-- Vertex type for simultaneous edge subdivision of `G` with `k e` internal vertices on each
edge `e : G.edgeFinset`. -/
abbrev SubdividedVert {V : Type u} (G : SimpleGraph V) [Fintype G.edgeSet]
    (k : G.edgeFinset → ℕ) : Type u :=
  V ⊕ (Σ e : G.edgeFinset, Fin (k e))

private def multiSubdivideGraph {V : Type u} (G : SimpleGraph V) [Fintype G.edgeSet]
    (k : G.edgeFinset → ℕ) (ep : G.edgeFinset → V × V) :
    SimpleGraph (SubdividedVert G k) where
  Adj
    | .inl a, .inl b => ∃ h : G.Adj a b, k ⟨s(a, b), G.mem_edgeFinset.mpr h⟩ = 0
    | .inl a, .inr ⟨e, i⟩ => (i.1 = 0 ∧ a = (ep e).1) ∨ (i.1 + 1 = k e ∧ a = (ep e).2)
    | .inr ⟨e, i⟩, .inl b => (i.1 = 0 ∧ b = (ep e).1) ∨ (i.1 + 1 = k e ∧ b = (ep e).2)
    | .inr ⟨e₁, i⟩, .inr ⟨e₂, j⟩ => e₁ = e₂ ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
  symm := ⟨by
    rintro (a | ⟨e₁, i⟩) (b | ⟨e₂, j⟩) h
    · obtain ⟨hab, hk0⟩ := h
      refine ⟨hab.symm, ?_⟩
      have hedge : (⟨s(b, a), G.mem_edgeFinset.mpr hab.symm⟩ : G.edgeFinset) =
          ⟨s(a, b), G.mem_edgeFinset.mpr hab⟩ := Subtype.ext Sym2.eq_swap
      rwa [hedge]
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨e, i⟩) h
    · exact h.1.ne rfl
    · rcases h.2 with h1 | h1 <;> omega⟩

private def multiSubdivideGraph_zero_iso {V : Type u} (G : SimpleGraph V) [Fintype G.edgeSet]
    (ep : G.edgeFinset → V × V) :
    G ≃g multiSubdivideGraph G (fun _ ↦ 0) ep :=
  { toEquiv :=
      { toFun := Sum.inl
        invFun | .inl a => a | .inr ⟨_, i⟩ => Fin.elim0 i
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by rcases x with a | ⟨_, i⟩ <;> [rfl; exact Fin.elim0 i] }
    map_rel_iff' := fun {_ _} ↦ by simp [multiSubdivideGraph] }

private lemma multiSubdivideGraph_succ_iso {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : G.edgeFinset → ℕ) (ep : G.edgeFinset → V × V)
    (hep : ∀ e : G.edgeFinset, s((ep e).1, (ep e).2) = e.1) (e₀ : G.edgeFinset) :
    ∃ (lastLeft : SubdividedVert G k)
      (_ : (multiSubdivideGraph G k ep).Adj lastLeft (Sum.inl (ep e₀).2)),
      Nonempty ((multiSubdivideGraph G k ep).subdivideEdge s(lastLeft, Sum.inl (ep e₀).2) ≃g
        multiSubdivideGraph G (Function.update k e₀ (k e₀ + 1)) ep) := by
  let k' : G.edgeFinset → ℕ := Function.update k e₀ (k e₀ + 1)
  have hkle : ∀ e : G.edgeFinset, k e ≤ k' e := fun e ↦ by
    by_cases h : e = e₀ <;> [subst h; skip] <;> simp [k', *]
  have he₀_adj : G.Adj (ep e₀).1 (ep e₀).2 := by
    have := G.mem_edgeFinset.mp e₀.2; rwa [← hep e₀] at this
  let lastLeft : SubdividedVert G k :=
    if h : k e₀ = 0 then Sum.inl (ep e₀).1 else Sum.inr ⟨e₀, ⟨k e₀ - 1, by omega⟩⟩
  have hadj : (multiSubdivideGraph G k ep).Adj lastLeft (Sum.inl (ep e₀).2) := by
    by_cases h0 : k e₀ = 0
    · simp only [lastLeft, h0, ↓reduceDIte, multiSubdivideGraph]
      refine ⟨he₀_adj, ?_⟩
      have hedge : (⟨s((ep e₀).1, (ep e₀).2), G.mem_edgeFinset.mpr he₀_adj⟩ : G.edgeFinset) = e₀ :=
        Subtype.ext (hep e₀)
      rw [hedge]; exact h0
    · simp only [lastLeft, h0, ↓reduceDIte, multiSubdivideGraph]
      exact Or.inr ⟨by omega, trivial⟩
  let toV : SubdividedVert G k ⊕ Unit → SubdividedVert G k'
    | .inl (.inl a) => Sum.inl a
    | .inl (.inr ⟨e, i⟩) => Sum.inr ⟨e, ⟨i.1, lt_of_lt_of_le i.2 (hkle e)⟩⟩
    | .inr () => Sum.inr ⟨e₀, ⟨k e₀, by simp [k']⟩⟩
  let invV : SubdividedVert G k' → SubdividedVert G k ⊕ Unit
    | .inl a => Sum.inl (Sum.inl a)
    | .inr ⟨e, i⟩ => if h : i.1 < k e then Sum.inl (Sum.inr ⟨e, ⟨i.1, h⟩⟩) else Sum.inr ()
  have hleft : LeftInverse invV toV := by
    rintro ((a | ⟨e, i⟩) | ⟨⟩) <;> simp [toV, invV, *]
  have hright : RightInverse invV toV := by
    rintro (a | ⟨e, i⟩)
    · rfl
    · by_cases h : i.1 < k e
      · simp [invV, toV, h]
      · have he : e = e₀ := by
          by_contra hne
          have hi := i.2; simp only [k', Function.update_of_ne hne] at hi; exact h hi
        subst he
        have hi_eq : i.1 = k e := by
          have hi := i.2; simp only [k', Function.update_self] at hi; omega
        simp only [invV, h, ↓reduceDIte, toV]
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hi_eq.symm)))
  have hmap_core : ∀ x y : SubdividedVert G k ⊕ Unit,
      (multiSubdivideGraph G k' ep).Adj (toV x) (toV y) ↔
        ((multiSubdivideGraph G k ep).subdivideEdge s(lastLeft, Sum.inl (ep e₀).2)).Adj
          x y := by
    let hpair_inl : ∀ {a : V} {e : G.edgeFinset} {j : Fin (k e)},
        (multiSubdivideGraph G k' ep).Adj (Sum.inl a)
            (Sum.inr ⟨e, ⟨j.1, lt_of_lt_of_le j.2 (hkle e)⟩⟩) ↔
          ((multiSubdivideGraph G k ep).subdivideEdge s(lastLeft, Sum.inl (ep e₀).2)).Adj
            (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr ⟨e, j⟩)) := by
      intro a e j
      rw [subdivideEdge_adj_inl_inl_iff]
      simp only [multiSubdivideGraph]
      by_cases he : e = e₀
      · subst he
        have hk0 : k e ≠ 0 := by have := j.2; omega
        simp only [k', Function.update_self, lastLeft, hk0, ↓reduceDIte]
        constructor
        · rintro (⟨hj0, rfl⟩ | ⟨hjk, _⟩)
          · refine ⟨fun hsym ↦ ?_, Or.inl ⟨hj0, rfl⟩⟩
            rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact nomatch h1
            · exact he₀_adj.ne (Sum.inl_injective h1)
          · have := j.2; omega
        · rintro ⟨hne, (⟨hj0, rfl⟩ | ⟨hjk, rfl⟩)⟩
          · exact Or.inl ⟨hj0, rfl⟩
          · exfalso; apply hne
            have hjeq : j = ⟨k e - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hjeq]; exact Sym2.eq_swap
      · simp only [k', Function.update_of_ne he]
        constructor
        · intro h
          refine ⟨fun hsym ↦ ?_, h⟩
          rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact nomatch h2
          · by_cases hk0 : k e₀ = 0
            · simp only [lastLeft, hk0, ↓reduceDIte] at h2; exact nomatch h2
            · simp only [lastLeft, hk0, ↓reduceDIte] at h2
              exact he (congrArg Sigma.fst (Sum.inr_injective h2))
        · exact fun h ↦ h.2
    let hpair_unit_inl : ∀ a : V,
        (multiSubdivideGraph G k' ep).Adj (Sum.inl a) (Sum.inr ⟨e₀, ⟨k e₀, by simp [k']⟩⟩) ↔
          ((multiSubdivideGraph G k ep).subdivideEdge s(lastLeft, Sum.inl (ep e₀).2)).Adj
            (Sum.inl (Sum.inl a)) (Sum.inr ()) := by
      intro a
      rw [subdivideEdge_adj_inl_inr_iff]
      simp only [multiSubdivideGraph, k', Function.update_self, true_and, Sum.inl.injEq]
      by_cases hk0 : k e₀ = 0 <;> simp [lastLeft, hk0]
    let hpair_unit_inr : ∀ (e : G.edgeFinset) (i : Fin (k e)),
        (multiSubdivideGraph G k' ep).Adj (Sum.inr ⟨e, ⟨i.1, lt_of_lt_of_le i.2 (hkle e)⟩⟩)
            (Sum.inr ⟨e₀, ⟨k e₀, by simp [k']⟩⟩) ↔
          ((multiSubdivideGraph G k ep).subdivideEdge s(lastLeft, Sum.inl (ep e₀).2)).Adj
            (Sum.inl (Sum.inr ⟨e, i⟩)) (Sum.inr ()) := by
      intro e i
      rw [subdivideEdge_adj_inl_inr_iff]
      simp only [multiSubdivideGraph, reduceCtorEq, or_false]
      by_cases hk0 : k e₀ = 0
      · simp only [lastLeft, hk0, ↓reduceDIte, reduceCtorEq, iff_false, not_and]
        rintro rfl; have := i.2; omega
      · simp only [lastLeft, hk0, ↓reduceDIte, Sum.inr.injEq]
        constructor
        · rintro ⟨rfl, h1 | h2⟩
          · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · have := i.2; omega
        · intro hsig
          have he : e = e₀ := congrArg Sigma.fst hsig
          subst he
          have hi := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
          exact ⟨rfl, Or.inl (by have := congrArg Fin.val hi; dsimp only at this; omega)⟩
    intro x y
    rcases x with (a | ⟨e₁, i⟩) | ⟨⟩ <;> rcases y with (b | ⟨e₂, j⟩) | ⟨⟩
    · rw [subdivideEdge_adj_inl_inl_iff]
      simp only [toV, multiSubdivideGraph]
      constructor
      · rintro ⟨hab, hk'0⟩
        have hne_e : (⟨s(a, b), G.mem_edgeFinset.mpr hab⟩ : G.edgeFinset) ≠ e₀ := by
          intro h; rw [h] at hk'0; simp [k'] at hk'0
        rw [show k' ⟨s(a, b), G.mem_edgeFinset.mpr hab⟩ = k ⟨s(a, b), G.mem_edgeFinset.mpr hab⟩ from
          Function.update_of_ne hne_e _ _] at hk'0
        refine ⟨fun hsym ↦ ?_, hab, hk'0⟩
        by_cases hk0 : k e₀ = 0
        · simp only [lastLeft, hk0, ↓reduceDIte] at hsym
          apply hne_e; apply Subtype.ext; change s(a, b) = e₀.1; rw [← hep e₀]
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Sum.inl_injective h1, Sum.inl_injective h2]
          · rw [Sum.inl_injective h1, Sum.inl_injective h2, Sym2.eq_swap]
        · simp only [lastLeft, hk0, ↓reduceDIte] at hsym
          rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
      · rintro ⟨hne_sym, hab, hk_ab⟩
        have hne_e : (⟨s(a, b), G.mem_edgeFinset.mpr hab⟩ : G.edgeFinset) ≠ e₀ := by
          intro h
          have hk0 : k e₀ = 0 := h ▸ hk_ab
          apply hne_sym
          simp only [lastLeft, hk0, ↓reduceDIte]
          have h1 : s(a, b) = s((ep e₀).1, (ep e₀).2) :=
            (congrArg Subtype.val h).trans (hep e₀).symm
          simpa using congrArg (Sym2.map (Sum.inl : V → SubdividedVert G k)) h1
        exact ⟨hab, by rw [show k' _ = k _ from Function.update_of_ne hne_e _ _]; exact hk_ab⟩
    · exact hpair_inl
    · exact hpair_unit_inl a
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.subdivideEdge _ _)]
      exact hpair_inl
    · rw [subdivideEdge_adj_inl_inl_iff]
      simp only [toV, multiSubdivideGraph]
      constructor
      · intro h
        refine ⟨fun hsym ↦ ?_, h⟩
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch h
      · exact fun h ↦ h.2
    · exact hpair_unit_inr e₁ i
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.subdivideEdge _ _)]
      exact hpair_unit_inl b
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.subdivideEdge _ _)]
      exact hpair_unit_inr e₂ j
    · rw [subdivideEdge_adj_inr_inr_iff]
      simp [toV, multiSubdivideGraph]
  exact ⟨lastLeft, hadj, ⟨{ toEquiv := ⟨toV, invV, hleft, hright⟩, map_rel_iff' := hmap_core _ _ }⟩⟩

private lemma isIteratedSubdivision_multiSubdivideGraph_aux {V : Type u}
    (G : SimpleGraph V) [Fintype G.edgeSet] (ep : G.edgeFinset → V × V)
    (hep : ∀ e : G.edgeFinset, s((ep e).1, (ep e).2) = e.1) :
    ∀ (n : ℕ) (k : G.edgeFinset → ℕ), (∑ e : G.edgeFinset, k e) = n →
      IsIteratedSubdivision G (multiSubdivideGraph G k ep)
  | 0, k, hsum => by
    have hk0 : k = fun _ ↦ 0 := by
      ext e
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum e (Finset.mem_univ e)
    subst hk0
    exact .of_iso (multiSubdivideGraph_zero_iso G ep)
  | n + 1, k, hsum => by
    classical
    have hex : ∃ e₀ : G.edgeFinset, k e₀ ≠ 0 := by
      by_contra! hall
      have : (∑ e : G.edgeFinset, k e) = 0 := Finset.sum_eq_zero fun e _ ↦ hall e
      omega
    obtain ⟨e₀, he₀⟩ := hex
    let k₀ : G.edgeFinset → ℕ := Function.update k e₀ (k e₀ - 1)
    have hsum₀ : (∑ e : G.edgeFinset, k₀ e) = n := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e₀)]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e₀)] at hsum
      have hcongr : (∑ e ∈ Finset.univ.erase e₀, k₀ e) = ∑ e ∈ Finset.univ.erase e₀, k e :=
        Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (Finset.ne_of_mem_erase he) _ _
      rw [hcongr]; simp only [k₀, Function.update_self]; omega
    have hk_eq : Function.update k₀ e₀ (k₀ e₀ + 1) = k := by
      ext e
      by_cases h : e = e₀
      · subst h; simp only [k₀, Function.update_self]; omega
      · simp [k₀, h]
    obtain ⟨lastLeft, hadj, ⟨hiso⟩⟩ := multiSubdivideGraph_succ_iso G k₀ ep hep e₀
    rw [hk_eq] at hiso
    exact .step (isIteratedSubdivision_multiSubdivideGraph_aux G ep hep n k₀ hsum₀) hadj hiso

private lemma segment_subparam {a b : ℂ} {p q r : ℝ} :
    (1 - r) • ((1 - p) • a + p • b) + r • ((1 - q) • a + q • b) =
      (1 - ((1 - r) * p + r * q)) • a + ((1 - r) * p + r * q) • b := by
  module

private lemma segment_sub_Ioo_subset {a b : ℂ} {p q : ℝ} (hpq : p < q) :
    _root_.Path.segment ((1 - p) • a + p • b) ((1 - q) • a + q • b) '' Ioo (0 : I) 1 =
      (fun t : ℝ ↦ (1 - t) • a + t • b) '' Ioo p q := by
  ext z; rw [mem_segment_Ioo_iff]; constructor
  · rintro ⟨r, hr, hzr⟩
    rw [segment_subparam] at hzr
    refine ⟨(1 - r) * p + r * q, ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩, hzr⟩
  · rintro ⟨t, ht, hzt⟩
    let r : ℝ := (t - p) / (q - p)
    have hqp : 0 < q - p := sub_pos.mpr hpq
    refine ⟨r, ⟨div_pos (sub_pos.mpr ht.1) hqp, (div_lt_one hqp).mpr (by linarith [ht.2])⟩, ?_⟩
    rw [segment_subparam]
    have hlin : (1 - r) * p + r * q = t := by dsimp only [r]; field_simp [hqp.ne']; ring
    rw [hlin]; exact hzt

private lemma affine_inj {a b : ℂ} (hab : a ≠ b) :
    Injective (fun t : ℝ ↦ (1 - t) • a + t • b) := by
  intro s t hst
  have hdiff : (s - t) • (b - a) = 0 := by
    calc (s - t) • (b - a) = ((1 - s) • a + s • b) - ((1 - t) • a + t • b) := by module
      _ = 0 := sub_eq_zero.mpr hst
  rcases smul_eq_zero.mp hdiff with h0 | hba
  · linarith
  · exact (sub_ne_zero.mpr hab.symm hba).elim

/-- **Crossing subdivision into an IC-planar graph**: every finite simple graph `G'` admits an
iterated subdivision `G''` (in the same universe) that is IC-planar, preserves `basisNumber`, and
preserves `maxDegree` whenever `2 ≤ G'.maxDegree`. -/
theorem exists_icPlanar_subdivision {V' : Type u} [Fintype V']
    (G' : SimpleGraph V') [DecidableRel G'.Adj] :
    ∃ (V'' : Type u) (_ : Fintype V'') (_ : DecidableEq V'')
      (G'' : SimpleGraph V'') (_ : DecidableRel G''.Adj),
      IsIteratedSubdivision G' G'' ∧
      IsICPlanar G'' ∧
      basisNumber G'' = basisNumber G' ∧
      (2 ≤ G'.maxDegree → G''.maxDegree = G'.maxDegree) := by
  classical
  obtain ⟨ν, hnorm, hS⟩ := exists_isSimpleDrawing_segment_of_norm_eq_one G'
  have hν : Injective ν := hS.isGoodDrawing.injective_vertex
  have hex_ep : ∀ e : G'.edgeFinset, ∃ p : V' × V', s(p.1, p.2) = e.1 := fun ⟨e, _⟩ ↦ by
    induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩
  choose ep hep using hex_ep
  have hep_adj : ∀ e : G'.edgeFinset, G'.Adj (ep e).1 (ep e).2 := fun e ↦ by
    have := G'.mem_edgeFinset.mp e.2; rwa [← hep e] at this
  let segE : G'.edgeFinset → ℝ → ℂ := fun e t ↦ (1 - t) • ν (ep e).1 + t • ν (ep e).2
  have hsegE0 : ∀ e, segE e 0 = ν (ep e).1 := fun e ↦ by simp [segE]
  have hsegE1 : ∀ e, segE e 1 = ν (ep e).2 := fun e ↦ by simp [segE]
  have hsegE_inj : ∀ e : G'.edgeFinset, Injective (segE e) :=
    fun e ↦ affine_inj (hν.ne (hep_adj e).ne)
  have hsegE_Ioo : ∀ e : G'.edgeFinset,
      _root_.Path.segment (ν (ep e).1) (ν (ep e).2) '' Ioo (0 : I) 1 =
        segE e '' Ioo (0 : ℝ) 1 := fun e ↦ by ext z; rw [mem_segment_Ioo_iff]; rfl
  let crossParam : G'.edgeFinset → Set ℝ := fun e ↦
    {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
      ∃ e' : G'.edgeFinset, e' ≠ e ∧ segE e t ∈ segE e' '' Ioo (0 : ℝ) 1}
  have hcross_fin : ∀ e : G'.edgeFinset, (crossParam e).Finite := fun e ↦ by
    have hsub : crossParam e ⊆ ⋃ e' : G'.edgeFinset,
        {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ e' ≠ e ∧ segE e t ∈ segE e' '' Ioo (0 : ℝ) 1} := by
      rintro t ⟨ht, e', hne, hmem⟩; exact Set.mem_iUnion.mpr ⟨e', ht, hne, hmem⟩
    refine (Set.finite_iUnion fun e' ↦ ?_).subset hsub
    refine Set.Subsingleton.finite fun t₁ ⟨ht₁, hne, hm₁⟩ t₂ ⟨ht₂, _, hm₂⟩ ↦ ?_
    have hz₁ : segE e t₁ ∈ (_root_.Path.segment (ν (ep e).1) (ν (ep e).2) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν (ep e').1) (ν (ep e').2) '' Ioo (0 : I) 1) := by
      rw [hsegE_Ioo, hsegE_Ioo]; exact ⟨⟨t₁, ht₁, rfl⟩, hm₁⟩
    have hz₂ : segE e t₂ ∈ (_root_.Path.segment (ν (ep e).1) (ν (ep e).2) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν (ep e').1) (ν (ep e').2) '' Ioo (0 : I) 1) := by
      rw [hsegE_Ioo, hsegE_Ioo]; exact ⟨⟨t₂, ht₂, rfl⟩, hm₂⟩
    have hne_s : s((ep e).1, (ep e).2) ≠ s((ep e').1, (ep e').2) := by
      rw [hep e, hep e']; exact fun h ↦ hne (Subtype.ext h.symm)
    exact hsegE_inj e
      (subsingleton_inter_segment_Ioo hν hnorm (hep_adj e).ne (hep_adj e').ne hne_s hz₁ hz₂)
  let crossFinset : G'.edgeFinset → Finset ℝ := fun e ↦ (hcross_fin e).toFinset
  let m : G'.edgeFinset → ℕ := fun e ↦ (crossFinset e).card
  let emb : ∀ e : G'.edgeFinset, Fin (m e) ↪o ℝ := fun e ↦ (crossFinset e).orderEmbOfFin rfl
  have hbrack : ∀ e : G'.edgeFinset, ∃ s : Fin (2 * m e) → ℝ,
      StrictMono s ∧ (∀ i : Fin (2 * m e), s i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ j : Fin (m e),
        s ⟨2 * j.1, by omega⟩ < emb e j ∧ emb e j < s ⟨2 * j.1 + 1, by omega⟩) := fun e ↦
    exists_bracketing_points (emb e) (fun j ↦
      ((hcross_fin e).mem_toFinset.mp (Finset.orderEmbOfFin_mem (crossFinset e) rfl j)).1)
      (emb e).strictMono
  choose s hs_mono hs01 hs_emb using hbrack
  have hs_brack : ∀ (e : G'.edgeFinset) (t : ℝ), t ∈ crossParam e →
      ∃ j : Fin (m e), t = emb e j ∧
        s e ⟨2 * j.1, by omega⟩ < t ∧ t < s e ⟨2 * j.1 + 1, by omega⟩ := by
    intro e t ht
    have ht_range : t ∈ Set.range (emb e) := by
      rw [Finset.range_orderEmbOfFin]; exact (hcross_fin e).mem_toFinset.mpr ht
    obtain ⟨j, rfl⟩ := ht_range
    exact ⟨j, rfl, hs_emb e j⟩
  let V'' := SubdividedVert G' (fun e ↦ 2 * m e)
  let G'' : SimpleGraph V'' := multiSubdivideGraph G' (fun e ↦ 2 * m e) ep
  let ν'' : V'' → ℂ
    | .inl a => ν a
    | .inr ⟨e, i⟩ => segE e (s e i)
  let odd0 (e : G'.edgeFinset) (j : Fin (m e)) : V'' :=
    Sum.inr ⟨e, ⟨2 * j.1, by dsimp only; omega⟩⟩
  let odd1 (e : G'.edgeFinset) (j : Fin (m e)) : V'' :=
    Sum.inr ⟨e, ⟨2 * j.1 + 1, by dsimp only; omega⟩⟩
  have hnorm_inr_lt : ∀ (e : G'.edgeFinset) (i : Fin (2 * m e)), ‖segE e (s e i)‖ < 1 :=
    fun e i ↦ norm_lt_one_affine (hnorm (ep e).1) (hnorm (ep e).2) (hν.ne (hep_adj e).ne) (hs01 e i)
  have hbrack_not_cross : ∀ (e : G'.edgeFinset) (i : Fin (2 * m e)), s e i ∉ crossParam e := by
    intro e i hmem
    obtain ⟨j, _, hlo, hhi⟩ := hs_brack e (s e i) hmem
    have hlt1 : 2 * j.1 < i.1 := by
      by_contra! hle; exact not_lt_of_ge ((hs_mono e).monotone (Fin.mk_le_mk.mpr hle)) hlo
    have hlt2 : i.1 < 2 * j.1 + 1 := by
      by_contra! hle; exact not_lt_of_ge ((hs_mono e).monotone (Fin.mk_le_mk.mpr hle)) hhi
    omega
  let EdgeProp (x y : V'') : Prop :=
    ∃ (e : G'.edgeFinset) (p q : ℝ),
      0 ≤ p ∧ p < q ∧ q ≤ 1 ∧
      ({ν'' x, ν'' y} : Set ℂ) = {segE e p, segE e q} ∧
      _root_.Path.segment (ν'' x) (ν'' y) '' Ioo (0 : I) 1 = segE e '' Ioo p q ∧
      (∀ r : Fin (2 * m e), s e r ∉ Ioo p q) ∧
      ((Ioo p q ∩ crossParam e = ∅) ∨
        ∃ j : Fin (m e),
          p = s e ⟨2 * j.1, by omega⟩ ∧ q = s e ⟨2 * j.1 + 1, by omega⟩ ∧
          s(x, y) = s(odd0 e j, odd1 e j))
  have hedge_symm : ∀ {x y : V''}, EdgeProp x y → EdgeProp y x := by
    rintro x y ⟨e, p, q, hp0, hpq, hq1, hend, hseg, hnor, hcase⟩
    refine ⟨e, p, q, hp0, hpq, hq1, by rw [pair_comm, hend],
      by rw [segment_Ioo_symm, hseg], hnor, ?_⟩
    rcases hcase with h | ⟨j, hp, hq, hsym⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, hp, hq, Sym2.eq_swap.trans hsym⟩
  have hedge_inl_inr : ∀ {a : V'} {e : G'.edgeFinset} {j : Fin (2 * m e)},
      G''.Adj (Sum.inl a) (Sum.inr ⟨e, j⟩) → EdgeProp (Sum.inl a) (Sum.inr ⟨e, j⟩) := by
    intro a e j hxy
    rcases hxy with ⟨hj0, rfl⟩ | ⟨hjlast, rfl⟩
    · refine ⟨e, 0, s e j, le_rfl, (hs01 e j).1, (hs01 e j).2.le,
        by simp [ν'', hsegE0], ?_, fun r hr ↦ ?_, Or.inl ?_⟩
      · change _root_.Path.segment (ν (ep e).1) (segE e (s e j)) '' Ioo (0 : I) 1 = _
        rw [← hsegE0 e]; exact segment_sub_Ioo_subset (hs01 e j).1
      · linarith [(hs_mono e).monotone (Fin.mk_le_mk.mpr (by omega) : j ≤ r), hr.2]
      · rw [Set.eq_empty_iff_forall_notMem]; rintro t ⟨ht, hcr⟩
        obtain ⟨j₀, _, hlo, _⟩ := hs_brack e t hcr
        linarith [(hs_mono e).monotone (Fin.mk_le_mk.mpr (by omega) :
          j ≤ ⟨2 * j₀.1, by omega⟩), ht.2]
    · have hjlast' : j.1 + 1 = 2 * m e := hjlast
      refine ⟨e, s e j, 1, (hs01 e j).1.le, (hs01 e j).2, le_rfl,
        by simp [ν'', hsegE1, pair_comm], ?_, fun r hr ↦ ?_, Or.inl ?_⟩
      · change _root_.Path.segment (ν (ep e).2) (segE e (s e j)) '' Ioo (0 : I) 1 = _
        rw [segment_Ioo_symm, ← hsegE1 e]; exact segment_sub_Ioo_subset (hs01 e j).2
      · linarith [(hs_mono e).monotone (Fin.mk_le_mk.mpr (by omega) : r ≤ j), hr.1]
      · rw [Set.eq_empty_iff_forall_notMem]; rintro t ⟨ht, hcr⟩
        obtain ⟨j₀, _, _, hhi⟩ := hs_brack e t hcr
        linarith [(hs_mono e).monotone (Fin.mk_le_mk.mpr (by omega) :
          ⟨2 * j₀.1 + 1, by omega⟩ ≤ j), ht.1]
  have hedge_inr_lt : ∀ {e : G'.edgeFinset} {i j : Fin (2 * m e)}, i.1 + 1 = j.1 →
      EdgeProp (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, j⟩) := by
    intro e i j hlt
    have hij : s e i < s e j := hs_mono e (Fin.mk_lt_mk.mpr (by omega))
    refine ⟨e, s e i, s e j, (hs01 e i).1.le, hij, (hs01 e j).2.le, rfl,
      segment_sub_Ioo_subset hij, fun r hr ↦ ?_, ?_⟩
    · have h1 : i.1 < r.1 := by
        by_contra! hle; linarith [(hs_mono e).monotone (show r ≤ i from hle), hr.1]
      have h2 : r.1 < j.1 := by
        by_contra! hle; linarith [(hs_mono e).monotone (show j ≤ r from hle), hr.2]
      omega
    · by_cases heven : i.1 % 2 = 0
      · right
        refine ⟨⟨i.1 / 2, by omega⟩, ?_, ?_, ?_⟩
        · congr 1; exact Fin.ext (by dsimp only; omega)
        · congr 1; exact Fin.ext (by dsimp only; omega)
        · have hi_eq : i = ⟨2 * (i.1 / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          have hj_eq : j = ⟨2 * (i.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact congrArg₂ (fun x y ↦ s(x, y))
            (congrArg (fun x ↦ (Sum.inr ⟨e, x⟩ : V'')) hi_eq)
            (congrArg (fun y ↦ (Sum.inr ⟨e, y⟩ : V'')) hj_eq)
      · left
        rw [Set.eq_empty_iff_forall_notMem]; rintro t ⟨ht, hcr⟩
        obtain ⟨j₀, _, hlo, hhi⟩ := hs_brack e t hcr
        by_cases hle : 2 * j₀.1 + 1 ≤ i.1
        · linarith [(hs_mono e).monotone (show (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * m e)) ≤ i
            from hle), ht.1]
        · linarith [(hs_mono e).monotone (show j ≤ ⟨2 * j₀.1, by omega⟩
            from Fin.le_def.mpr (by dsimp only; omega)), ht.2]
  have hedge_info : ∀ {x y : V''}, G''.Adj x y → EdgeProp x y := by
    intro x y hxy
    rcases x with a | ⟨e₁, i⟩ <;> rcases y with b | ⟨e₂, j⟩
    · obtain ⟨hab, hk0⟩ := hxy
      let e : G'.edgeFinset := ⟨s(a, b), G'.mem_edgeFinset.mpr hab⟩
      have hm0 : m e = 0 := by have : 2 * m e = 0 := hk0; omega
      have hcross_emp : crossParam e = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; intro t ht
        exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨t, (hcross_fin e).mem_toFinset.mpr ht⟩)) hm0
      have hend : ({ν a, ν b} : Set ℂ) = {segE e 0, segE e 1} := by
        rw [hsegE0, hsegE1]
        rcases Sym2.eq_iff.mp (hep e).symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [rw [h1, h2]; rw [h1, h2, pair_comm]]
      refine ⟨e, 0, 1, le_rfl, zero_lt_one, le_rfl, hend, ?_, fun r ↦ Fin.elim0 (hk0 ▸ r),
        Or.inl (by simp [hcross_emp])⟩
      change _root_.Path.segment (ν a) (ν b) '' Ioo (0 : I) 1 = segE e '' Ioo 0 1
      rw [← hsegE_Ioo e]; exact segment_Ioo_eq_of_mk_eq (hep e).symm
    · exact hedge_inl_inr hxy
    · exact @hedge_symm (Sum.inl b) (Sum.inr ⟨e₁, i⟩) (hedge_inl_inr hxy.symm)
    · obtain ⟨rfl, hlt | hgt⟩ := hxy
      · exact hedge_inr_lt hlt
      · exact @hedge_symm (Sum.inr ⟨e₁, j⟩) (Sum.inr ⟨e₁, i⟩) (hedge_inr_lt hgt)
  have hν'' : Injective ν'' := by
    rintro (a | ⟨e₁, i⟩) (b | ⟨e₂, j⟩) hEq
    · exact congrArg Sum.inl (hν hEq)
    · exfalso; have h1 := hnorm a; have hlt := hnorm_inr_lt e₂ j
      change ν a = segE e₂ (s e₂ j) at hEq; rw [hEq] at h1; linarith
    · exfalso; have h1 := hnorm b; have hlt := hnorm_inr_lt e₁ i
      change segE e₁ (s e₁ i) = ν b at hEq; rw [← hEq] at h1; linarith
    · change segE e₁ (s e₁ i) = segE e₂ (s e₂ j) at hEq
      by_cases he : e₁ = e₂
      · subst he
        exact congrArg Sum.inr
          (Sigma.ext rfl (heq_of_eq ((hs_mono e₁).injective (hsegE_inj e₁ hEq))))
      · exfalso
        exact hbrack_not_cross e₁ i ⟨hs01 e₁ i, e₂, Ne.symm he, ⟨s e₂ j, hs01 e₂ j, hEq.symm⟩⟩
  have hno_vert_Ioo : ∀ {x y : V''}, G''.Adj x y → ∀ w : V'',
      ν'' w ∉ _root_.Path.segment (ν'' x) (ν'' y) '' Ioo (0 : I) 1 := by
    intro x y hxy w hw
    obtain ⟨e, p, q, hp0, _, hq1, _, hseg, hnor, _⟩ := hedge_info hxy
    obtain ⟨t, ht, hwt⟩ := (hseg ▸ hw : ν'' w ∈ segE e '' Ioo p q)
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hp0 ht.1, lt_of_lt_of_le ht.2 hq1⟩
    rcases w with c | ⟨e', r⟩
    · have h1 := hnorm c
      have hlt : ‖segE e t‖ < 1 :=
        norm_lt_one_affine (hnorm (ep e).1) (hnorm (ep e).2) (hν.ne (hep_adj e).ne) ht01
      change segE e t = ν c at hwt; rw [hwt, h1] at hlt; linarith
    · change segE e t = segE e' (s e' r) at hwt
      by_cases hee' : e' = e
      · rcases hee' with rfl; exact hnor r ((hsegE_inj e' hwt) ▸ ht)
      · exact hbrack_not_cross e' r ⟨hs01 e' r, e, Ne.symm hee', ⟨t, ht01, hwt⟩⟩
  have hdisj_same_edge : ∀ {x₁ y₁ x₂ y₂ : V''}, G''.Adj x₁ y₁ → G''.Adj x₂ y₂ →
      ∀ {e : G'.edgeFinset} {p₁ q₁ p₂ q₂ : ℝ}, s(x₁, y₁) ≠ s(x₂, y₂) →
        ({ν'' x₁, ν'' y₁} : Set ℂ) = {segE e p₁, segE e q₁} →
        ({ν'' x₂, ν'' y₂} : Set ℂ) = {segE e p₂, segE e q₂} →
        _root_.Path.segment (ν'' x₁) (ν'' y₁) '' Ioo (0 : I) 1 = segE e '' Ioo p₁ q₁ →
        _root_.Path.segment (ν'' x₂) (ν'' y₂) '' Ioo (0 : I) 1 = segE e '' Ioo p₂ q₂ →
        Disjoint (Ioo p₁ q₁) (Ioo p₂ q₂) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ e p₁ q₁ p₂ q₂ hne_s hend₁ hend₂ hseg₁ hseg₂
    have hnot_in : ∀ {x y : V''} {p q r : ℝ}, G''.Adj x y →
        _root_.Path.segment (ν'' x) (ν'' y) '' Ioo (0 : I) 1 = segE e '' Ioo p q →
        (∃ w : V'', ν'' w = segE e r) → r ∉ Ioo p q := by
      intro x y p q r hxy hseg ⟨w, hw⟩ hr; exact hno_vert_Ioo hxy w (hseg ▸ ⟨r, hr, hw.symm⟩)
    have hex_w : ∀ {x y : V''} {p q : ℝ}, ({ν'' x, ν'' y} : Set ℂ) = {segE e p, segE e q} →
        (∃ w, ν'' w = segE e p) ∧ (∃ w, ν'' w = segE e q) := by
      intro x y p q hpair; constructor
      · rcases (hpair.symm ▸ mem_insert _ _ : segE e p ∈ ({ν'' x, ν'' y} : Set ℂ)) with h | h <;>
          [exact ⟨x, h.symm⟩; exact ⟨y, h.symm⟩]
      · rcases (hpair.symm ▸ mem_insert_of_mem _ rfl : segE e q ∈ ({ν'' x, ν'' y} : Set ℂ)) with
          h | h <;> [exact ⟨x, h.symm⟩; exact ⟨y, h.symm⟩]
    rw [Set.disjoint_left]; intro t ht₁ ht₂
    have hp₁_not := hnot_in h₂ hseg₂ (hex_w hend₁).1
    have hq₁_not := hnot_in h₂ hseg₂ (hex_w hend₁).2
    have hp₂_not := hnot_in h₁ hseg₁ (hex_w hend₂).1
    have hq₂_not := hnot_in h₁ hseg₁ (hex_w hend₂).2
    have hp_eq : p₁ = p₂ := by
      by_cases hlt : p₁ < p₂
      · exact (hp₂_not ⟨hlt, lt_trans ht₂.1 ht₁.2⟩).elim
      · by_cases hgt : p₂ < p₁
        · exact (hp₁_not ⟨hgt, lt_trans ht₁.1 ht₂.2⟩).elim
        · linarith
    have hq_eq : q₁ = q₂ := by
      by_cases hlt : q₁ < q₂
      · exact (hq₁_not ⟨lt_trans ht₂.1 ht₁.2, hlt⟩).elim
      · by_cases hgt : q₂ < q₁
        · exact (hq₂_not ⟨lt_trans ht₁.1 ht₂.2, hgt⟩).elim
        · linarith
    have hpair_eq : ({ν'' x₁, ν'' y₁} : Set ℂ) = {ν'' x₂, ν'' y₂} := by
      rw [hend₁, hend₂, hp_eq, hq_eq]
    rcases (hpair_eq ▸ mem_insert _ _ : ν'' x₁ ∈ ({ν'' x₂, ν'' y₂} : Set ℂ)) with hx | hx <;>
      rcases (hpair_eq ▸ mem_insert_of_mem _ rfl : ν'' y₁ ∈ ({ν'' x₂, ν'' y₂} : Set ℂ)) with
        hy | hy
    · exact h₁.ne ((hν'' hx).trans (hν'' hy).symm)
    · exact hne_s (Sym2.eq_iff.mpr (Or.inl ⟨hν'' hx, hν'' hy⟩))
    · exact hne_s (Sym2.eq_iff.mpr (Or.inr ⟨hν'' hx, hν'' hy⟩))
    · exact h₁.ne ((hν'' hx).trans (hν'' hy).symm)
  have hcross_char : ∀ {x₁ y₁ x₂ y₂ : V''} {z : ℂ},
      G''.Adj x₁ y₁ → G''.Adj x₂ y₂ → s(x₁, y₁) ≠ s(x₂, y₂) →
      z ∈ (_root_.Path.segment (ν'' x₁) (ν'' y₁) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν'' x₂) (ν'' y₂) '' Ioo (0 : I) 1) →
      ∃ (e₁ e₂ : G'.edgeFinset) (j₁ : Fin (m e₁)) (j₂ : Fin (m e₂)),
        e₁ ≠ e₂ ∧ s(x₁, y₁) = s(odd0 e₁ j₁, odd1 e₁ j₁) ∧
        s(x₂, y₂) = s(odd0 e₂ j₂, odd1 e₂ j₂) ∧
        z = segE e₁ (emb e₁ j₁) ∧ z = segE e₂ (emb e₂ j₂) := by
    intro x₁ y₁ x₂ y₂ z h₁ h₂ hne_s hz
    obtain ⟨e₁, p₁, q₁, hp₁0, _, hq₁1, hend₁, hseg₁, _, hcase₁⟩ := hedge_info h₁
    obtain ⟨e₂, p₂, q₂, hp₂0, _, hq₂1, hend₂, hseg₂, _, hcase₂⟩ := hedge_info h₂
    obtain ⟨t₁, ht₁, hzt₁⟩ := (hseg₁ ▸ hz.1 : z ∈ segE e₁ '' Ioo p₁ q₁)
    obtain ⟨t₂, ht₂, hzt₂⟩ := (hseg₂ ▸ hz.2 : z ∈ segE e₂ '' Ioo p₂ q₂)
    have hene : e₁ ≠ e₂ := by
      rintro rfl
      have hdisj := hdisj_same_edge h₁ h₂ hne_s hend₁ hend₂ hseg₁ hseg₂
      exact Set.disjoint_left.mp hdisj ht₁ ((hsegE_inj e₁ (hzt₁.trans hzt₂.symm)) ▸ ht₂)
    have ht₁_cr : t₁ ∈ crossParam e₁ :=
      ⟨⟨lt_of_le_of_lt hp₁0 ht₁.1, lt_of_lt_of_le ht₁.2 hq₁1⟩, e₂, hene.symm,
        ⟨t₂, ⟨lt_of_le_of_lt hp₂0 ht₂.1, lt_of_lt_of_le ht₂.2 hq₂1⟩, hzt₂.trans hzt₁.symm⟩⟩
    have ht₂_cr : t₂ ∈ crossParam e₂ :=
      ⟨⟨lt_of_le_of_lt hp₂0 ht₂.1, lt_of_lt_of_le ht₂.2 hq₂1⟩, e₁, hene,
        ⟨t₁, ⟨lt_of_le_of_lt hp₁0 ht₁.1, lt_of_lt_of_le ht₁.2 hq₁1⟩, hzt₁.trans hzt₂.symm⟩⟩
    have huniq_idx : ∀ (e : G'.edgeFinset) (j : Fin (m e)) (t : ℝ),
        t ∈ crossParam e → t ∈ Ioo (s e ⟨2 * j.1, by omega⟩) (s e ⟨2 * j.1 + 1, by omega⟩) →
        t = emb e j := by
      intro e j t hcr ht
      obtain ⟨j', rfl, hlo, hhi⟩ := hs_brack e t hcr
      congr 1; apply Fin.ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [(hs_mono e).monotone (show (⟨2 * j'.1 + 1, by omega⟩ : Fin (2 * m e)) ≤
          ⟨2 * j.1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega)), ht.1]
      · linarith [(hs_mono e).monotone (show (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m e)) ≤
          ⟨2 * j'.1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega)), ht.2]
    rcases hcase₁ with hemp₁ | ⟨j₁, rfl, rfl, hs₁⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp hemp₁ t₁ ⟨ht₁, ht₁_cr⟩).elim
    · rcases hcase₂ with hemp₂ | ⟨j₂, rfl, rfl, hs₂⟩
      · exact (Set.eq_empty_iff_forall_notMem.mp hemp₂ t₂ ⟨ht₂, ht₂_cr⟩).elim
      · exact ⟨e₁, e₂, j₁, j₂, hene, hs₁, hs₂,
          (huniq_idx e₁ j₁ t₁ ht₁_cr ht₁ ▸ hzt₁).symm,
          (huniq_idx e₂ j₂ t₂ ht₂_cr ht₂ ▸ hzt₂).symm⟩
  have hinr_eq : ∀ {e₁ e₂ : G'.edgeFinset} {i₁ : Fin (2 * m e₁)} {i₂ : Fin (2 * m e₂)},
      (Sum.inr ⟨e₁, i₁⟩ : V'') = Sum.inr ⟨e₂, i₂⟩ → e₁ = e₂ ∧ i₁.1 = i₂.1 := by
    intro e₁ e₂ i₁ i₂ hEq
    have hsig := Sum.inr_injective hEq
    have he : e₁ = e₂ := congrArg Sigma.fst hsig
    subst he
    exact ⟨rfl, congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)⟩
  have hodd_inj : ∀ {e₁ e₂ : G'.edgeFinset} {j₁ : Fin (m e₁)} {j₂ : Fin (m e₂)},
      s(odd0 e₁ j₁, odd1 e₁ j₁) = s(odd0 e₂ j₂, odd1 e₂ j₂) → e₁ = e₂ ∧ j₁.1 = j₂.1 := by
    intro e₁ e₂ j₁ j₂ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · obtain ⟨rfl, hval⟩ := hinr_eq h1; dsimp only at hval; exact ⟨rfl, by omega⟩
    · obtain ⟨rfl, hval⟩ := hinr_eq h1; dsimp only at hval; omega
  have hS'' : G''.IsSimpleDrawing ν'' (fun x y _ ↦ _root_.Path.segment (ν'' x) (ν'' y)) := by
    refine ⟨⟨hν'', fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν''.ne h.ne),
      fun _ _ _ ↦ by dsimp only; rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
      fun _ _ h w ↦ hno_vert_Ioo h w, ?_⟩, ?_, ?_⟩
    · intro x₁ y₁ x₂ y₂ h₁ h₂ hne_s ⟨w, hw₁, hw₂⟩
      rw [Set.disjoint_left]; intro z hz₁ hz₂
      obtain ⟨e₁, e₂, j₁, j₂, hene, hs₁, hs₂, -, -⟩ := hcross_char h₁ h₂ hne_s ⟨hz₁, hz₂⟩
      rw [hs₁] at hw₁; rw [hs₂] at hw₂
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hw₂ with hEq | hEq <;> exact hene (hinr_eq hEq).1
    · intro x₁ y₁ x₂ y₂ h₁ h₂ hne_s
      refine Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ ↦ ?_
      obtain ⟨e₁, _, j₁, _, -, hs₁, -, hze₁, -⟩ := hcross_char h₁ h₂ hne_s hz₁
      obtain ⟨e₁', _, j₁', _, -, hs₁', -, hze₁', -⟩ := hcross_char h₁ h₂ hne_s hz₂
      obtain ⟨rfl, hj⟩ := hodd_inj (hs₁.symm.trans hs₁')
      rw [hze₁, hze₁', Fin.ext hj]
    · intro x₁ y₁ x₂ y₂ x₃ y₃ h₁ h₂ h₃ h12 h13 h23
      rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
      obtain ⟨e₁, e₂, j₁, j₂, h12e, hs₁, hs₂, hze₁, hze₂⟩ := hcross_char h₁ h₂ h12 ⟨hz₁, hz₂⟩
      obtain ⟨e₁', e₃, _, j₃, h13e, hs₁', hs₃, _, hze₃⟩ := hcross_char h₁ h₃ h13 ⟨hz₁, hz₃⟩
      obtain ⟨e₂', e₃', _, _, h23e, hs₂', hs₃', _, _⟩ := hcross_char h₂ h₃ h23 ⟨hz₂, hz₃⟩
      obtain ⟨rfl, _⟩ := hodd_inj (hs₁.symm.trans hs₁')
      obtain ⟨rfl, _⟩ := hodd_inj (hs₂.symm.trans hs₂')
      obtain ⟨rfl, _⟩ := hodd_inj (hs₃.symm.trans hs₃')
      have hne_s : ∀ {a b : G'.edgeFinset}, a ≠ b →
          s((ep a).1, (ep a).2) ≠ s((ep b).1, (ep b).2) := by
        intro a b hab h; exact hab (Subtype.ext (by rwa [hep a, hep b] at h))
      have hmem_seg : ∀ (e : G'.edgeFinset) (j : Fin (m e)),
          segE e (emb e j) ∈ _root_.Path.segment (ν (ep e).1) (ν (ep e).2) '' Ioo (0 : I) 1 :=
        fun e j ↦ by
          rw [hsegE_Ioo]
          exact ⟨emb e j, ((hcross_fin e).mem_toFinset.mp
            (Finset.orderEmbOfFin_mem (crossFinset e) rfl j)).1, rfl⟩
      exact Set.eq_empty_iff_forall_notMem.mp
        (hS.2.2 (hep_adj e₁) (hep_adj e₂) (hep_adj e₃) (hne_s h12e) (hne_s h13e) (hne_s h23e))
        z ⟨⟨hze₁ ▸ hmem_seg e₁ j₁, hze₂ ▸ hmem_seg e₂ j₂⟩, hze₃ ▸ hmem_seg e₃ j₃⟩
  have h1plane : IsOnePlaneDrawing G'' ν'' (fun x y _ ↦ _root_.Path.segment (ν'' x) (ν'' y)) := by
    refine isOnePlaneDrawing_segment hS'' fun x y hxy ↦ ?_
    rintro f₁ hf₁ f₂ hf₂
    have hf₁_cr : G''.EdgePairCrosses ν'' (fun a b _ ↦ _root_.Path.segment (ν'' a) (ν'' b))
        s(s(x, y), f₁) := hf₁
    have hf₂_cr : G''.EdgePairCrosses ν'' (fun a b _ ↦ _root_.Path.segment (ν'' a) (ν'' b))
        s(s(x, y), f₂) := hf₂
    have hf₁_mem : f₁ ∈ G''.edgeSet := IsCrossedEdge.mem_edgeSet ⟨s(x, y), Sym2.eq_swap ▸ hf₁_cr⟩
    have hf₂_mem : f₂ ∈ G''.edgeSet := IsCrossedEdge.mem_edgeSet ⟨s(x, y), Sym2.eq_swap ▸ hf₂_cr⟩
    induction f₁ using Sym2.ind with | _ a₁ b₁ =>
    induction f₂ using Sym2.ind with | _ a₂ b₂ =>
    have h₁ : G''.Adj a₁ b₁ := hf₁_mem; have h₂ : G''.Adj a₂ b₂ := hf₂_mem
    obtain ⟨hne₁, z₁, hz₁⟩ := (hS''.isGoodDrawing.edgePairCrosses_mk_iff hxy h₁).mp hf₁_cr
    obtain ⟨hne₂, z₂, hz₂⟩ := (hS''.isGoodDrawing.edgePairCrosses_mk_iff hxy h₂).mp hf₂_cr
    obtain ⟨e, _, j, _, -, hs_xy, -, hze, -⟩ := hcross_char hxy h₁ hne₁ hz₁
    obtain ⟨e', _, j', _, -, hs_xy', -, hze', -⟩ := hcross_char hxy h₂ hne₂ hz₂
    obtain ⟨rfl, hj_eq⟩ := hodd_inj (hs_xy.symm.trans hs_xy')
    have hz_eq : z₁ = z₂ := by rw [hze, hze', Fin.ext hj_eq]
    by_contra hne12
    exact Set.eq_empty_iff_forall_notMem.mp
      (hS''.2.2 hxy h₁ h₂ hne₁ hne₂ hne12) z₁ ⟨hz₁, hz_eq ▸ hz₂.2⟩
  have hIC : IsICPlaneDrawing G'' ν'' (fun x y _ ↦ _root_.Path.segment (ν'' x) (ν'' y)) := by
    refine ⟨h1plane, fun p₁ p₂ hp₁ hp₂ hne_p ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
    obtain ⟨f₁, hf₁p, hwf₁⟩ := hw₁; obtain ⟨f₂, hf₂p, hwf₂⟩ := hw₂
    have hodd_edge : ∀ {p : Sym2 (Sym2 V'')} {f : Sym2 V''},
        G''.EdgePairCrosses ν'' (fun a b _ ↦ _root_.Path.segment (ν'' a) (ν'' b)) p → f ∈ p →
        ∃ (e : G'.edgeFinset) (j : Fin (m e)), f = s(odd0 e j, odd1 e j) := by
      intro p f hp hfp
      obtain ⟨a, b, c, d, hab, hcd, rfl, hne, z, hz⟩ := hp
      obtain ⟨e₁, e₂, j₁, j₂, -, hs₁, hs₂, -, -⟩ := hcross_char hab hcd hne hz
      rcases Sym2.mem_iff.mp hfp with rfl | rfl <;> [exact ⟨e₁, j₁, hs₁⟩; exact ⟨e₂, j₂, hs₂⟩]
    obtain ⟨e₁, j₁, hf₁_eq⟩ := hodd_edge hp₁ hf₁p
    obtain ⟨e₂, j₂, hf₂_eq⟩ := hodd_edge hp₂ hf₂p
    have hf_eq : f₁ = f₂ := by
      rw [hf₁_eq] at hwf₁; rw [hf₂_eq] at hwf₂
      rcases Sym2.mem_iff.mp hwf₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hwf₂ with hEq | hEq <;>
        (obtain ⟨rfl, hval⟩ := hinr_eq hEq; dsimp only at hval
         first | omega | (rw [hf₁_eq, hf₂_eq, Fin.ext (by omega : j₁.1 = j₂.1)]))
    subst hf_eq
    obtain ⟨g₁, rfl⟩ := Sym2.mem_iff_exists.mp hf₁p; obtain ⟨g₂, rfl⟩ := Sym2.mem_iff_exists.mp hf₂p
    obtain ⟨z₁, hz₁, -⟩ := h1plane.existsUnique_crossingPoint hp₁
    obtain ⟨z₂, hz₂, -⟩ := h1plane.existsUnique_crossingPoint hp₂
    have hq₁ := (h1plane.existsUnique_partner_and_point ⟨g₁, hp₁⟩).choose_spec.2 (g₁, z₁)
      ⟨hp₁, fun a b c d hab hcd he₁ he₂ ↦ hz₁ hab hcd (by dsimp only at he₂; rw [he₁, he₂])⟩
    have hq₂ := (h1plane.existsUnique_partner_and_point ⟨g₁, hp₁⟩).choose_spec.2 (g₂, z₂)
      ⟨hp₂, fun a b c d hab hcd he₁ he₂ ↦ hz₂ hab hcd (by dsimp only at he₂; rw [he₁, he₂])⟩
    exact hne_p (congrArg (fun g ↦ s(f₁, g)) (congrArg Prod.fst (hq₁.trans hq₂.symm)))
  have hsub : IsIteratedSubdivision G' G'' :=
    isIteratedSubdivision_multiSubdivideGraph_aux G' ep hep
      (∑ e : G'.edgeFinset, 2 * m e) (fun e ↦ 2 * m e) rfl
  refine ⟨V'', inferInstance, inferInstance, G'', inferInstance,
    hsub, ⟨ν'', _, hIC⟩, hsub.basisNumber_eq, fun h2 ↦ hsub.maxDegree_eq h2⟩

end CrossingSubdivision

/-! ### 2. Theorem 4.1: Unbounded Basis Number of Cubic IC-Planar Graphs -/

section MainTheorem

/-- For every `ℓ : ℕ`, there exists a finite simple IC-planar (hence 1-planar) graph `G` with
`G.maxDegree = 3` and `ℓ ≤ basisNumber G`. -/
theorem exists_icPlanar_maxDegree_three_basisNumber_ge_nat (ℓ : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsICPlanar G ∧ IsOnePlanar G ∧ G.maxDegree = 3 ∧ ℓ ≤ basisNumber G := by
  obtain ⟨V₀, _, _, G₀, _, _, hbn₀⟩ := schmeichel_exists_basisNumber_ge (max ℓ 2)
  obtain ⟨V', _, _, G', _, _, hbn', hmax3⟩ := exists_maxDegree_le_three_basisNumber_ge G₀
  have hG'_max : G'.maxDegree = 3 := hmax3 ((le_max_right ℓ 2).trans hbn₀)
  obtain ⟨V'', _, _, G'', _, _, hIC, hbn'', hmax''⟩ := exists_icPlanar_subdivision G'
  exact ⟨V'', inferInstance, inferInstance, G'', inferInstance,
    hIC, hIC.isNICPlanar.isOnePlanar, by rw [hmax'' (by omega), hG'_max],
    by rw [hbn'']; exact ((le_max_left ℓ 2).trans hbn₀).trans hbn'⟩

/-- For every integer `ℓ : ℤ`, there exists a finite simple IC-planar (hence 1-planar) graph `G`
with maximum degree `G.maxDegree = 3` and basis number `ℓ ≤ (basisNumber G : ℤ)`. -/
theorem exists_icPlanar_maxDegree_three_basisNumber_ge (ℓ : ℤ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsICPlanar G ∧ IsOnePlanar G ∧ G.maxDegree = 3 ∧ ℓ ≤ (basisNumber G : ℤ) := by
  obtain ⟨V, _, _, G, _, hIC, h1P, hmax, hbn⟩ :=
    exists_icPlanar_maxDegree_three_basisNumber_ge_nat ℓ.toNat
  exact ⟨V, inferInstance, inferInstance, G, inferInstance, hIC, h1P, hmax,
    (Int.self_le_toNat ℓ).trans (Int.ofNat_le.mpr hbn)⟩

end MainTheorem

end Papers.arxiv_2412_18595
