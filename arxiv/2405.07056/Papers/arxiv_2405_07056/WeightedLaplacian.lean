module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_07056.PLaplacian
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Data.EReal.Basic

/-!
# Weighted Graph Laplacians, Bilinear Forms, and Constrained Equivalence

Formalizes the $(\mu,\nu)$-weighted Dirichlet graph Laplacian
(`\eqref{linear_weighted_eigenpairs}`), symmetric gradient and node bilinear forms, weighted
$2$-Rayleigh quotients, constrained $(\mu_f,\nu_f)$ equivalence (`\eqref{weighted_lap_eq}`), and
sphere/tangent-space coincidence (`Main.tex:352-466`) of Deidda–Segala–Putti (`arXiv:2405.07056`).
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2405_07056

/-! ### 1. Weighted Laplacian Operator, Bilinear Forms, and Rayleigh Quotients -/
section WeightedLaplacianOps
variable {V : Type*}
/-- Linear `μ`-weighted Dirichlet graph Laplacian `(Δ_μ f)(u)`
(`\eqref{linear_weighted_eigenpairs}`). -/
noncomputable def weightedLaplacian [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) (u : InternalNode B) : ℝ := ∑ v :
    V, if h : G.Adj u.1 v then
    μ ⟨s(u.1, v), G.mem_edgeSet.mpr h⟩ * (ω u.1 v) ^ 2 * (extendZero B f u.1 - extendZero B f v)
  else 0
lemma weightedLaplacian_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V
    → V → ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) (u : InternalNode B) : weightedLaplacian G
    B ω μ f u = ∑ v : V, if h : G.Adj u.1 v then μ ⟨s(u.1, v), G.mem_edgeSet.mpr h⟩ * (ω u.1 v) ^ 2
    * (extendZero B f u.1 - extendZero B f v) else 0 := by rfl
@[simp] lemma weightedLaplacian_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set
    V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) : weightedLaplacian G B ω μ 0 = 0 := by
  ext u; simp [weightedLaplacian_def]
lemma weightedLaplacian_add [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V
    → V → ℝ) (μ : G.edgeSet → ℝ) (f g : InternalNode B → ℝ) : weightedLaplacian G B ω μ (f + g) =
    weightedLaplacian G B ω μ f + weightedLaplacian G B ω μ g := by
  ext u; simp only [weightedLaplacian_def, Pi.add_apply, extendZero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
lemma weightedLaplacian_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V
    → V → ℝ) (μ : G.edgeSet → ℝ) (c : ℝ) (f : InternalNode B → ℝ) : weightedLaplacian G B ω μ (c •
    f) = c • weightedLaplacian G B ω μ f := by
  ext u; simp only [weightedLaplacian_def, Pi.smul_apply, smul_eq_mul, extendZero_smul,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
@[simp] lemma weightedLaplacian_neg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) : weightedLaplacian G B ω μ (-f) =
    -weightedLaplacian G B ω μ f := by
  have h := weightedLaplacian_smul G B ω μ (-1) f; rwa [neg_one_smul, neg_one_smul] at h
/-- Bundled linear map `f ↦ Δ_μ f` on `InternalNode B → ℝ`. -/
noncomputable def weightedLaplacianLinearMap [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) :
    (InternalNode B → ℝ) →ₗ[ℝ] (InternalNode B → ℝ) where
  toFun := weightedLaplacian G B ω μ
  map_add' := weightedLaplacian_add G B ω μ
  map_smul' := weightedLaplacian_smul G B ω μ
@[simp, grind =] lemma weightedLaplacianLinearMap_apply [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) :
    weightedLaplacianLinearMap G B ω μ f = weightedLaplacian G B ω μ f := by rfl
/-- Matrix-incidence formula `Δ_μ f = ∇ᵀ diag(μ) ∇ f` (`\eqref{linear_weighted_eigenpairs}`). -/
theorem weightedLaplacian_eq_orientedIncidence [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {D : Digraph
    V} (hD : D.IsOrientationOf G) [DecidableRel D.Adj] (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ)
    (u : InternalNode B) : weightedLaplacian G B ω μ f u = ((orientedIncidenceMatrix G B ω D)ᵀ *ᵥ
    fun e ↦ μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr (hD.adj_of_adj e.2)⟩ * (orientedIncidenceMatrix G
    B ω D *ᵥ f) e) u := by
  classical
  let Φ (x y : V) : ℝ := if h : G.Adj x y then
    μ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * (ω x y) ^ 2 * (extendZero B f x - extendZero B f y) else 0
  let A (x y : V) : ℝ := if D.Adj x y ∧ u.1 = y then Φ u.1 x else 0
  let C (x y : V) : ℝ := if D.Adj x y ∧ u.1 = x then Φ u.1 y else 0
  have hmat : ((orientedIncidenceMatrix G B ω D)ᵀ *ᵥ fun e ↦
        μ ⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr (hD.adj_of_adj e.2)⟩ *
          (orientedIncidenceMatrix G B ω D *ᵥ f) e) u = ∑ x : V, ∑ y : V, (A x y + C x y) := by
    rw [orientedIncidenceMatrix_mulVec_eq, Matrix.mulVec, dotProduct,
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _
        (fun q : V × V ↦ A q.1 q.2 + C q.1 q.2)
      (fun q hq ↦ by simp [A, C, show ¬ D.Adj q.1 q.2 from fun hadj ↦ hq ⟨⟨q, hadj⟩, rfl⟩])
      (fun e ↦ by
        have hadj : G.Adj e.1.1 e.1.2 := hD.adj_of_adj e.2
        simp only [Matrix.transpose_apply, orientedIncidenceMatrix_apply,
          orientedIncidence_apply_of_isOrientationOf hD, fullIncidence_apply, hadj, ↓reduceIte]
        rcases eq_or_ne u.1 e.1.2 with h1 | h1 <;> rcases eq_or_ne u.1 e.1.1 with h2 | h2
        · exact False.elim (G.ne_of_adj hadj (h2.symm.trans h1))
        · simp [A, C, Φ, e.2, h1, hadj.symm, (G.ne_of_adj hadj).symm,
            show (⟨s(e.1.1, e.1.2), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) =
              ⟨s(e.1.2, e.1.1), G.mem_edgeSet.mpr hadj.symm⟩ from Subtype.ext Sym2.eq_swap,
            hω e.1.1 e.1.2]; ring
        · simp [A, C, Φ, e.2, h2, hadj, G.ne_of_adj hadj]; ring
        · simp [A, C, h1, h2]), Fintype.sum_prod_type]
  have hA : (∑ x : V, ∑ y : V, A x y) = ∑ v : V, if D.Adj v u.1 then Φ u.1 v else 0 :=
    Finset.sum_congr rfl fun x _ ↦ (Finset.sum_eq_single_of_mem u.1 (Finset.mem_univ _)
      fun _ _ h ↦ by simp [A, h.symm]).trans (by simp [A])
  have hC : (∑ x : V, ∑ y : V, C x y) = ∑ v : V, if D.Adj u.1 v then Φ u.1 v else 0 :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ ↦ (Finset.sum_eq_single_of_mem u.1
      (Finset.mem_univ _) fun _ _ h ↦ by simp [C, h.symm]).trans (by simp [C]))
  rw [hmat]; simp_rw [Finset.sum_add_distrib]; rw [hA, hC, ← Finset.sum_add_distrib,
    weightedLaplacian_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; by_cases hadj : G.Adj u.1 v
  · rcases hD.adj_or_adj_of_adj hadj with h | h <;> simp [hadj, h, hD.isOriented.not_adj_symm h, Φ]
  · simp [hadj, show ¬ D.Adj u.1 v from fun h ↦ hadj (hD.adj_of_adj h),
      show ¬ D.Adj v u.1 from fun h ↦ hadj (hD.adj_of_adj h).symm]
private noncomputable def edgeGradBilinTerm {V : Type*} (G : SimpleGraph V) (B : Set V) (ω : V → V →
    ℝ) (f g : InternalNode B → ℝ) (e : G.edgeSet) : ℝ :=
  Sym2.lift ⟨fun x y ↦ ((ω x y + ω y x) / 2) ^ 2 *
    (extendZero B f x - extendZero B f y) * (extendZero B g x - extendZero B g y),
    fun x y ↦ by dsimp only; rw [add_comm (ω x y) (ω y x)]; ring⟩ e.1
private lemma edgeGradBilinTerm_comm {V : Type*} (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (f
    g : InternalNode B → ℝ) (e : G.edgeSet) : edgeGradBilinTerm G B ω f g e = edgeGradBilinTerm G B
    ω g f e := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ x y => simp [edgeGradBilinTerm]; ring
private lemma edgeGradBilinTerm_add_left {V : Type*} (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (f₁ f₂ g : InternalNode B → ℝ) (e : G.edgeSet) : edgeGradBilinTerm G B ω (f₁ + f₂) g e =
    edgeGradBilinTerm G B ω f₁ g e + edgeGradBilinTerm G B ω f₂ g e := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with
  | _ x y => simp only [edgeGradBilinTerm, Sym2.lift_mk, extendZero_add, Pi.add_apply]; ring
private lemma edgeGradBilinTerm_smul_left {V : Type*} (G : SimpleGraph V) (B : Set V) (ω : V → V →
    ℝ) (c : ℝ) (f g : InternalNode B → ℝ) (e : G.edgeSet) : edgeGradBilinTerm G B ω (c • f) g e = c
    * edgeGradBilinTerm G B ω f g e := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with
  | _ x y => simp only [edgeGradBilinTerm, Sym2.lift_mk, extendZero_smul, Pi.smul_apply,
      smul_eq_mul]; ring
/-- Symmetric edge-weighted gradient bilinear form `⟨μ ⊙ ∇ f, ∇ g⟩`. -/
noncomputable def weightedGradBilin [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) : LinearMap.BilinForm ℝ (InternalNode B → ℝ) :=
  LinearMap.mk₂ ℝ (fun f g ↦ ∑ e : G.edgeSet, μ e * edgeGradBilinTerm G B ω f g e)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [edgeGradBilinTerm_add_left]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [edgeGradBilinTerm_smul_left]; ring)
    (fun f g₁ g₂ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [
        edgeGradBilinTerm_comm G B ω f (g₁ + g₂), edgeGradBilinTerm_add_left,
        edgeGradBilinTerm_comm G B ω g₁ f, edgeGradBilinTerm_comm G B ω g₂ f]; ring)
    (fun c f g ↦ by
      rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [
        edgeGradBilinTerm_comm G B ω f (c • g), edgeGradBilinTerm_smul_left,
        edgeGradBilinTerm_comm G B ω g f]; ring)
lemma weightedGradBilin_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (f g : InternalNode B → ℝ) :
    weightedGradBilin G B ω μ f g = ∑ e : G.edgeSet, μ e * Sym2.lift ⟨fun x y ↦
      ((ω x y + ω y x) / 2) ^ 2 * (extendZero B f x - extendZero B f y) *
        (extendZero B g x - extendZero B g y),
      fun x y ↦ by dsimp only; rw [add_comm (ω x y) (ω y x)]; ring⟩ e.1 := by
  simp [weightedGradBilin, edgeGradBilinTerm]
lemma weightedGradBilin_isSymm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω :
    V → V → ℝ) (μ : G.edgeSet → ℝ) : (weightedGradBilin G B ω μ).IsSymm := ⟨fun f g ↦ by
  simp only [weightedGradBilin_def]
  exact Finset.sum_congr rfl fun e _ ↦ congrArg (μ e * ·) (edgeGradBilinTerm_comm G B ω f g e)⟩
lemma weightedGradBilin_self [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V
    → V → ℝ) (μ : G.edgeSet → ℝ) (f : InternalNode B → ℝ) : weightedGradBilin G B ω μ f f =
    weightedGradNormSq G B ω μ f := by
  rw [weightedGradBilin_def, weightedGradNormSq_def]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with
  | _ _ _ => simp only [edgeGradAbs_def, Sym2.lift_mk, sq_abs]; ring
lemma weightedGradBilin_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (B : Set V) (ω :
    V → V → ℝ) {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) (f : InternalNode B → ℝ) : 0 ≤
    weightedGradBilin G B ω μ f f := by
  rw [weightedGradBilin_self]; exact weightedGradNormSq_nonneg B ω hμ f
/-- Integration-by-parts identity pairing `weightedGradBilin` with `weightedLaplacian`. -/
theorem weightedGradBilin_eq_dotProduct_weightedLaplacian [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y =
    ω y x) (μ : G.edgeSet → ℝ) (f g : InternalNode B → ℝ) : weightedGradBilin G B ω μ f g = g ⬝ᵥ
    weightedLaplacian G B ω μ f := by
  classical
  let T (x y : V) : ℝ := if h : G.Adj x y then
    μ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * (ω x y) ^ 2 * (extendZero B f x - extendZero B f y) else 0
  have h1 : (g ⬝ᵥ weightedLaplacian G B ω μ f) = ∑ x : V, ∑ y : V, extendZero B g x * T x y := by
    rw [dotProduct, Fintype.sum_of_injective Subtype.val Subtype.val_injective _
      (fun x ↦ extendZero B g x * ∑ y : V, T x y) (fun x hx ↦ by
        simp [extendZero_apply_mem g (show x ∈ B from by by_contra h; exact hx ⟨⟨x, h⟩, rfl⟩)])
      (fun u ↦ by rw [extendZero_apply_coe, weightedLaplacian_def])]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
  have h2 : (g ⬝ᵥ weightedLaplacian G B ω μ f) = ∑ x : V, ∑ y : V, -(extendZero B g y * T x y) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [T]; split_ifs with hxy hyx hyx
    · rw [show (⟨s(y, x), G.mem_edgeSet.mpr hxy⟩ : G.edgeSet) = ⟨s(x, y), G.mem_edgeSet.mpr hyx⟩
        from Subtype.ext Sym2.eq_swap, hω y x]; ring
    · exact absurd hxy.symm hyx
    · exact absurd hyx.symm hxy
    · ring
  have hdart : (2 : ℝ) * weightedGradBilin G B ω μ f g =
      ∑ x : V, ∑ y : V, (extendZero B g x - extendZero B g y) * T x y := by
    let φ : G.Dart → G.edgeSet := fun d ↦ ⟨d.edge, G.mem_edgeSet.mpr d.edge_mem⟩
    let E (e : G.edgeSet) : ℝ := μ e * edgeGradBilinTerm G B ω f g e
    have hfib : (∑ d : G.Dart, E (φ d)) = (2 : ℝ) * weightedGradBilin G B ω μ f g := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), weightedGradBilin_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hcard : (Finset.univ.filter fun d : G.Dart ↦ φ d = e).card = 2 := by
        convert G.dart_edge_fiber_card e.1 e.2 using 2; ext d; simp [φ, Subtype.ext_iff]
      rw [Finset.sum_congr rfl (g := fun _ ↦ E e) fun d hd ↦ congrArg E (Finset.mem_filter.mp hd).2,
        Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]; rfl
    rw [← hfib, Fintype.sum_of_injective (fun d : G.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
      (fun d ↦ E (φ d)) (fun q ↦ (extendZero B g q.1 - extendZero B g q.2) * T q.1 q.2)
      (fun q hq ↦ by
        simp [T, show ¬ G.Adj q.1 q.2 from fun hadj ↦ hq ⟨⟨q, hadj⟩, rfl⟩]) (fun d ↦ by
        simp only [E, φ, edgeGradBilinTerm, T, d.adj, ↓reduceDIte, Dart.edge, Sym2.lift_mk,
          hω d.fst d.snd]; ring), Fintype.sum_prod_type]
  have hadd : (∑ x : V, ∑ y : V, extendZero B g x * T x y) +
      (∑ x : V, ∑ y : V, -(extendZero B g y * T x y)) =
      ∑ x : V, ∑ y : V, (extendZero B g x - extendZero B g y) * T x y := by
    simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
/-- Symmetric node-weighted bilinear form `⟨ν ⊙ f, g⟩`. -/
noncomputable def weightedNodeBilin [Fintype V] (B : Set V) (ν : InternalNode B → ℝ) :
    LinearMap.BilinForm ℝ (InternalNode B → ℝ) := by
  classical
  exact LinearMap.mk₂ ℝ (fun f g ↦ ∑ u : InternalNode B, ν u * f u * g u)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring)
lemma weightedNodeBilin_def [Fintype V] (B : Set V) (ν f g : InternalNode B → ℝ) : weightedNodeBilin
    B ν f g = (by classical exact ∑ u : InternalNode B, ν u * f u * g u) := by
  simp [weightedNodeBilin]
lemma weightedNodeBilin_eq_sum [Fintype V] (B : Set V) [Fintype (InternalNode B)] (ν f g :
    InternalNode B → ℝ) : weightedNodeBilin B ν f g = ∑ u : InternalNode B, ν u * f u * g u := by
  rw [weightedNodeBilin_def]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
lemma weightedNodeBilin_isSymm [Fintype V] (B : Set V) (ν : InternalNode B → ℝ) : (weightedNodeBilin
    B ν).IsSymm := ⟨fun _ _ ↦ by
  classical
  simp only [weightedNodeBilin_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
lemma weightedNodeBilin_self [Fintype V] (B : Set V) (ν f : InternalNode B → ℝ) : weightedNodeBilin
    B ν f f = weightedNodeNormSq B ν f := by
  classical
  rw [weightedNodeBilin_eq_sum, weightedNodeNormSq_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma dotProduct_mul_weight_eq {V : Type*} [Fintype V] (B : Set V) [Fintype (InternalNode
    B)] (ν f g : InternalNode B → ℝ) (c : ℝ) : f ⬝ᵥ (fun u ↦ c * ν u * g u) = c * weightedNodeBilin
    B ν f g := by
  simp only [dotProduct, weightedNodeBilin_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma mul_eq_zero_of_weightedNodeNormSq_eq_zero {V : Type*} [Fintype V] {B : Set V} {ν :
    InternalNode B → ℝ} (hν : IsNonnegNodeWeight B ν) {g : InternalNode B → ℝ} (h0 :
    weightedNodeNormSq B ν g = 0) (u : InternalNode B) : ν u * g u = 0 := by
  classical
  have hu := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
    mul_nonneg ((isNonnegNodeWeight_iff B ν).mp hν v) (sq_nonneg (g v))).mp
    ((weightedNodeNormSq_eq_sum B ν g).symm.trans h0) u (Finset.mem_univ u)
  rcases mul_eq_zero.mp hu with hν0 | hg2
  · rw [hν0, zero_mul]
  · rw [sq_eq_zero_iff.mp hg2, mul_zero]
lemma weightedNodeBilin_nonneg [Fintype V] {B : Set V} {ν : InternalNode B → ℝ} (hν :
    IsNonnegNodeWeight B ν) (f : InternalNode B → ℝ) : 0 ≤ weightedNodeBilin B ν f f := by
  rw [weightedNodeBilin_self]; exact weightedNodeNormSq_nonneg hν f
/-- Generalized `(μ, ν)`-weighted Laplacian eigenpair predicate
(`\eqref{linear_weighted_eigenpairs}`). -/
def IsWeightedLaplacianEigenpair [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω
    : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (lam : ℝ) (f : InternalNode B → ℝ) :
    Prop :=
  f ≠ 0 ∧ ∀ u : InternalNode B, weightedLaplacian G B ω μ f u = lam * ν u * f u
lemma isWeightedLaplacianEigenpair_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set
    V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (lam : ℝ) (f : InternalNode B →
    ℝ) : IsWeightedLaplacianEigenpair G B ω μ ν lam f = (f ≠ 0 ∧ ∀ u : InternalNode B,
    weightedLaplacian G B ω μ f u = lam * ν u * f u) := by rfl
@[simp, grind =] lemma isWeightedLaplacianEigenpair_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ)
    (lam : ℝ) (f : InternalNode B → ℝ) : IsWeightedLaplacianEigenpair G B ω μ ν lam f ↔ (f ≠ 0 ∧ ∀ u
    : InternalNode B, weightedLaplacian G B ω μ f u = lam * ν u * f u) := by rfl
lemma IsWeightedLaplacianEigenpair.ne_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B :
    Set V} {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode
    B → ℝ} (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) : f ≠ 0 := hf.1
lemma IsWeightedLaplacianEigenpair.eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set
    V} {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B →
    ℝ} (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) (u : InternalNode B) : weightedLaplacian
    G B ω μ f u = lam * ν u * f u := hf.2 u
lemma IsWeightedLaplacianEigenpair.smul [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B :
    Set V} {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode
    B → ℝ} (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) {c : ℝ} (hc : c ≠ 0) :
    IsWeightedLaplacianEigenpair G B ω μ ν lam (c • f) := by
  refine ⟨smul_ne_zero hc hf.ne_zero, fun u ↦ ?_⟩
  rw [weightedLaplacian_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hf.eq u]; ring
lemma IsWeightedLaplacianEigenpair.neg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set
    V} {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B →
    ℝ} (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) : IsWeightedLaplacianEigenpair G B ω μ ν
    lam (-f) := by
  simpa using hf.smul (c := -1) (by norm_num)
/-- Weighted 2-Rayleigh quotient `ℛ_{2,μ,ν}(f) = ‖∇ f‖_{2,μ}^2 / ‖f‖_{2,ν}^2`. -/
noncomputable def weightedRayleigh [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν f : InternalNode B → ℝ) : ℝ :=
  weightedGradNormSq G B ω μ f / weightedNodeNormSq B ν f
lemma weightedRayleigh_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V →
    V → ℝ) (μ : G.edgeSet → ℝ) (ν f : InternalNode B → ℝ) : weightedRayleigh G B ω μ ν f =
    weightedGradNormSq G B ω μ f / weightedNodeNormSq B ν f := by rfl
lemma weightedRayleigh_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V} {ω :
    V → V → ℝ} {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ} (hν :
    IsNonnegNodeWeight B ν) (f : InternalNode B → ℝ) : 0 ≤ weightedRayleigh G B ω μ ν f :=
  div_nonneg (weightedGradNormSq_nonneg B ω hμ f) (weightedNodeNormSq_nonneg hν f)
@[simp] lemma weightedRayleigh_neg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
    (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν f : InternalNode B → ℝ) : weightedRayleigh G B ω μ ν (-f)
    = weightedRayleigh G B ω μ ν f := by simp [weightedRayleigh_def]
lemma weightedRayleigh_smul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω : V
    → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) {c : ℝ} (hc : c ≠ 0) (f : InternalNode B →
    ℝ) : weightedRayleigh G B ω μ ν (c • f) = weightedRayleigh G B ω μ ν f := by
  rw [weightedRayleigh_def, weightedRayleigh_def, weightedGradNormSq_smul,
    weightedNodeNormSq_smul, mul_div_mul_left _ _ (sq_pos_of_ne_zero hc).ne']

theorem IsWeightedLaplacianEigenpair.weightedRayleigh_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Set V} {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet → ℝ}
    {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B → ℝ} (hf : IsWeightedLaplacianEigenpair G
    B ω μ ν lam f) (hnode : weightedNodeNormSq B ν f ≠ 0) : weightedRayleigh G B ω μ ν f = lam := by
  classical
  have hgrad : weightedGradNormSq G B ω μ f = lam * weightedNodeNormSq B ν f := by
    rw [← weightedGradBilin_self, weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
      dotProduct, weightedNodeNormSq_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hf.eq u]; ring
  rw [weightedRayleigh_def, hgrad, mul_div_cancel_right₀ _ hnode]
/-- Extended-real weighted 2-Rayleigh quotient taking `⊤` on `ker(diag(ν)) \ ker(Δ_μ)`. -/
noncomputable def weightedRayleighEReal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B :
    Set V) (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν f : InternalNode B → ℝ) : EReal :=
  if weightedNodeNormSq B ν f = 0 then
    if weightedGradNormSq G B ω μ f = 0 then 0 else ⊤
  else (weightedRayleigh G B ω μ ν f : EReal)
lemma weightedRayleighEReal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (ω
    : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν f : InternalNode B → ℝ) : weightedRayleighEReal G B ω μ ν f
    = if weightedNodeNormSq B ν f = 0 then if weightedGradNormSq G B ω μ f = 0 then 0 else ⊤ else
    (weightedRayleigh G B ω μ ν f : EReal) := by rfl

end WeightedLaplacianOps

/-! ### 2. Constrained `(μ, ν)` Equivalence and Sphere/Tangent Geometry -/
section ConstrainedEquivalence
variable {V : Type*}
/-- Edge measure `μ_f(e) = |∇ f(e)|^{p - 2}` induced by `f` (`\eqref{weighted_lap_eq}`). -/
noncomputable def inducedEdgeMeasure (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f :
    InternalNode B → ℝ) : G.edgeSet → ℝ := fun e ↦ (edgeGradAbs G B ω f e) ^ (p - 2)
lemma inducedEdgeMeasure_def (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (p : ℝ) (f :
    InternalNode B → ℝ) (e : G.edgeSet) : inducedEdgeMeasure G B ω p f e = (edgeGradAbs G B ω f e) ^
    (p - 2) := by rfl
lemma isNonnegEdgeMeasure_inducedEdgeMeasure (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ) (p : ℝ)
    (f : InternalNode B → ℝ) : IsNonnegEdgeMeasure G (inducedEdgeMeasure G B ω p f) :=
  (isNonnegEdgeMeasure_iff G _).mpr fun e ↦ Real.rpow_nonneg (edgeGradAbs_nonneg G B ω f e) _
/-- Internal-node weight `ν_f(u) = |f(u)|^{p - 2}` induced by `f` (`\eqref{weighted_lap_eq}`). -/
noncomputable def inducedNodeWeight (B : Set V) (p : ℝ) (f : InternalNode B → ℝ) : InternalNode B →
    ℝ := fun u ↦ |f u| ^ (p - 2)
lemma inducedNodeWeight_def (B : Set V) (p : ℝ) (f : InternalNode B → ℝ) (u : InternalNode B) :
    inducedNodeWeight B p f u = |f u| ^ (p - 2) := by rfl
lemma isNonnegNodeWeight_inducedNodeWeight (B : Set V) (p : ℝ) (f : InternalNode B → ℝ) :
    IsNonnegNodeWeight B (inducedNodeWeight B p f) :=
  (isNonnegNodeWeight_iff B _).mpr fun u ↦ Real.rpow_nonneg (abs_nonneg (f u)) _
/-- Pointwise equality `Δ_p f = Δ_{μ_f} f` (`\eqref{weighted_lap_eq}`). -/
theorem pLaplacian_eq_weightedLaplacian_induced [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) (p : ℝ) (f : InternalNode B → ℝ) (u :
    InternalNode B) : pLaplacian G B ω p f u = weightedLaplacian G B ω (inducedEdgeMeasure G B ω p
    f) f u := by
  rw [pLaplacian_def, weightedLaplacian_def]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hadj
  · rw [inducedEdgeMeasure_def, edgeGradAbs_mk_of_symm G B hω f (G.mem_edgeSet.mpr hadj),
      show extendZero B f v - extendZero B f u.1 = -(extendZero B f u.1 - extendZero B f v) by ring,
      mul_neg, abs_neg, WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring]; ring
  · rfl
/-- Constrained weighted-Laplacian characterization of $p$-Laplacian eigenpairs
(`\eqref{weighted_lap_eq}`). -/
theorem isPLaplacianEigenpair_iff_constrained_weightedLaplacian [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) (p : ℝ) {lam : ℝ}
    {f : InternalNode B → ℝ} : IsPLaplacianEigenpair G B ω p lam f ↔ ∃ (μ : G.edgeSet → ℝ) (ν :
    InternalNode B → ℝ), IsNonnegEdgeMeasure G μ ∧ IsNonnegNodeWeight B ν ∧
    IsWeightedLaplacianEigenpair G B ω μ ν lam f ∧ μ = inducedEdgeMeasure G B ω p f ∧ ν =
    inducedNodeWeight B p f := by
  refine ⟨fun hf ↦ ⟨_, _, isNonnegEdgeMeasure_inducedEdgeMeasure G B ω p f,
      isNonnegNodeWeight_inducedNodeWeight B p f, ⟨hf.ne_zero, fun u ↦ ?_⟩, rfl, rfl⟩, ?_⟩
  · rw [← pLaplacian_eq_weightedLaplacian_induced G B hω p, hf.eq u, inducedNodeWeight_def,
      WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring]; ring
  · rintro ⟨_, _, _, _, hwig, rfl, rfl⟩; rw [isPLaplacianEigenpair_iff]
    refine ⟨hwig.ne_zero, fun u ↦ ?_⟩
    rw [pLaplacian_eq_weightedLaplacian_induced G B hω p, hwig.eq u, inducedNodeWeight_def,
      WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring]; ring
lemma weightedNodeNormSq_inducedNodeWeight [Fintype V] (B : Set V) {p : ℝ} (hp : 0 < p) (f :
    InternalNode B → ℝ) : weightedNodeNormSq B (inducedNodeWeight B p f) f = nodeLpNormPow B p f :=
    by
  classical rw [weightedNodeNormSq_eq_sum, nodeLpNormPow_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [inducedNodeWeight_def]
  rcases eq_or_ne (f u) 0 with h0 | hne
  · simp [h0, Real.zero_rpow hp.ne']
  · rw [← sq_abs (f u), ← Real.rpow_two |f u|, ← Real.rpow_add (abs_pos.mpr hne)]; ring_nf
lemma nodeLpNormPow_eq_one_iff_weightedNodeNormSq_induced [Fintype V] (B : Set V) {p : ℝ} (hp : 0 <
    p) (f : InternalNode B → ℝ) : nodeLpNormPow B p f = 1 ↔ weightedNodeNormSq B (inducedNodeWeight
    B p f) f = 1 := by rw [weightedNodeNormSq_inducedNodeWeight B hp f]
lemma tangent_hyperplane_eq_weightedNodeBilin [Fintype V] (B : Set V) [Fintype (InternalNode B)] (p
    : ℝ) (f : InternalNode B → ℝ) : {ξ : InternalNode B → ℝ | ∑ u : InternalNode B, ξ u *
    WeightedGraph.signedPow (p - 1) (f u) = 0} = {ξ : InternalNode B → ℝ | weightedNodeBilin B
    (inducedNodeWeight B p f) f ξ = 0} := by
  ext ξ; simp only [Set.mem_ofPred_eq, weightedNodeBilin_eq_sum]
  refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun u _ ↦ ?_))
  rw [inducedNodeWeight_def, WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring]; ring

end ConstrainedEquivalence

end Papers.arxiv_2405_07056
