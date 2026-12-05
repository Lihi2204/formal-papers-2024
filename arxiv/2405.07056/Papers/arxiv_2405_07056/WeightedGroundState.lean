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


public import Papers.arxiv_2405_07056.WeightedSpectrum

/-!
# Weighted Laplacian Ground-State Identity and Support-Graph Simplicity

Formalizes the discrete ground-state Picone-type quadratic inequality, Corollary
`\label{Corollary_1st_eigenpair_laplacian}` (`Main.tex:930-945`), positive-support subgraph
$G_\mu$, and connected-support ground-state positivity and simplicity (`Main.tex:915-926`) of
Deidda–Segala–Putti (`arXiv:2405.07056`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_07056

/-! ### 4. Ground-State Identity and Connected Positive-Support Simplicity -/
section GroundStateAndSupport
variable {V : Type*}
private lemma edge_picone_quad_le {B : Set V} {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {f g : InternalNode B → ℝ} (hf_pos : ∀ u : InternalNode B, 0 < f u) (x y : V) :
    let h : InternalNode B → ℝ := fun u ↦ (g u) ^ 2 / f u
    ((ω x y + ω y x) / 2) ^ 2 * (extendZero B f x - extendZero B f y) *
        (extendZero B h x - extendZero B h y) ≤
      ((ω x y + ω y x) / 2 * (extendZero B g y - extendZero B g x)) ^ 2 := by
  intro h; let φ : InternalNode B → ℝ := fun u ↦ g u / f u
  rw [show ((ω x y + ω y x) / 2) ^ 2 = (ω x y) ^ 2 by rw [← hω x y]; ring,
    show ((ω x y + ω y x) / 2 * (extendZero B g y - extendZero B g x)) ^ 2 =
      (ω x y) ^ 2 * (extendZero B g x - extendZero B g y) ^ 2 by rw [← hω x y]; ring,
    mul_assoc (ω x y ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hrel : ∀ z : V, extendZero B h z = (extendZero B φ z) ^ 2 * extendZero B f z ∧
      extendZero B g z = extendZero B φ z * extendZero B f z ∧ 0 ≤ extendZero B f z := fun z ↦ by
    by_cases hz : z ∈ B
    · simp [hz]
    · simp only [extendZero_apply_notMem _ hz]; dsimp [φ, h]
      exact ⟨by field_simp [(hf_pos ⟨z, hz⟩).ne'], by field_simp [(hf_pos ⟨z, hz⟩).ne'],
        (hf_pos ⟨z, hz⟩).le⟩
  obtain ⟨hsq_x, hgx, hfx⟩ := hrel x; obtain ⟨hsq_y, hgy, hfy⟩ := hrel y
  rw [hsq_x, hsq_y, hgx, hgy]
  have hid : (extendZero B φ x * extendZero B f x - extendZero B φ y * extendZero B f y) ^ 2 -
      ((extendZero B φ x) ^ 2 * extendZero B f x - (extendZero B φ y) ^ 2 * extendZero B f y) *
        (extendZero B f x - extendZero B f y) =
      extendZero B f x * extendZero B f y * (extendZero B φ x - extendZero B φ y) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg hfx hfy) (sq_nonneg (extendZero B φ x - extendZero B φ y))]
private lemma edgeGradAbs_abs_sq_le (G : SimpleGraph V) (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x
    y = ω y x) (g : InternalNode B → ℝ) (e : G.edgeSet) : (edgeGradAbs G B ω (fun u ↦ |g u|) e) ^ 2
    ≤ (edgeGradAbs G B ω g e) ^ 2 := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with
  | _ x y =>
    rw [edgeGradAbs_mk_of_symm G B hω _ hs, edgeGradAbs_mk_of_symm G B hω g hs,
      sq_abs, sq_abs, mul_pow, mul_pow, ← extendZero_abs, ← extendZero_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hab := abs_abs_sub_abs_le (extendZero B g y) (extendZero B g x)
    nlinarith [abs_nonneg (|extendZero B g y| - |extendZero B g x|),
      abs_nonneg (extendZero B g y - extendZero B g x),
      sq_abs (|extendZero B g y| - |extendZero B g x|),
      sq_abs (extendZero B g y - extendZero B g x)]
/-- Discrete ground-state Picone-type inequality (`Main.tex:915-945`). -/
theorem mul_weightedNodeNormSq_le_weightedGradNormSq_of_pos_eigenpair [Fintype V] (G : SimpleGraph
    V) [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet →
    ℝ} (hμ : IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hf_pos : ∀ u : InternalNode B, 0 < f u)
    (g : InternalNode B → ℝ) : lam * weightedNodeNormSq B ν g ≤ weightedGradNormSq G B ω μ g := by
  classical
  let h : InternalNode B → ℝ := fun u ↦ (g u) ^ 2 / f u
  have hdot : lam * weightedNodeNormSq B ν g = h ⬝ᵥ weightedLaplacian G B ω μ f := by
    rw [dotProduct, weightedNodeNormSq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [hf.eq u]; dsimp [h]; field_simp [(hf_pos u).ne']
  rw [hdot, ← weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
    weightedGradBilin_def, weightedGradNormSq_def]
  refine Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left ?_ ((isNonnegEdgeMeasure_iff G μ).mp hμ e)
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk, edgeGradAbs_def, sq_abs]; exact edge_picone_quad_le hω hf_pos x y
/-- **Corollary `\label{Corollary_1st_eigenpair_laplacian}`** (`Main.tex:930-932`): any strictly
positive `(μ, ν)`-weighted Laplacian eigenpair `(lam, f)` has `lam = λ_{(μ,ν),0}`. -/
theorem weightedEigenvalue_zero_eq_of_pos_eigenpair [Fintype V] (G : SimpleGraph V) [DecidableRel
    G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ :
    G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight
    B ν) (hν_ne : ν ≠ 0) {lam : ℝ} {f : InternalNode B → ℝ} (hf : IsWeightedLaplacianEigenpair G B ω
    μ ν lam f) (hf_pos : ∀ u : InternalNode B, 0 < f u) : lam = weightedEigenvalue G B ω μ ν 0 := by
  have hfnorm_pos : 0 < weightedNodeNormSq B ν f := by
    obtain ⟨u₀, hu₀⟩ : ∃ u : InternalNode B, ν u ≠ 0 := by
      by_contra! hall; exact hν_ne (funext hall)
    exact (weightedNodeNormSq_eq_sum B ν f).trans_gt (Finset.sum_pos'
      (fun u _ ↦ mul_nonneg ((isNonnegNodeWeight_iff B ν).mp hν u) (sq_nonneg _))
      ⟨u₀, Finset.mem_univ u₀, mul_pos (lt_of_le_of_ne ((isNonnegNodeWeight_iff B ν).mp hν u₀)
        (Ne.symm hu₀)) (sq_pos_of_ne_zero (hf_pos u₀).ne')⟩)
  obtain ⟨f₀, _, _, hf₀_norm, hf₀_ray⟩ :=
    exists_minimizer_weightedEigenvalue_zero G B hω hμ hν hν_ne
  refine le_antisymm ?_ ((hf.weightedRayleigh_eq hω hfnorm_pos.ne').symm.trans_ge
    (weightedEigenvalue_zero_le_weightedRayleigh G B hω hμ hν hfnorm_pos))
  have h1 := mul_weightedNodeNormSq_le_weightedGradNormSq_of_pos_eigenpair G B hω hμ hf hf_pos f₀
  rw [weightedRayleigh_def, hf₀_norm, div_one] at hf₀_ray
  rw [hf₀_norm, mul_one, hf₀_ray] at h1; exact h1
/-- Positive-support subgraph `G_μ` obtained by retaining edges with `0 < μ e` (`Main.tex:917`). -/
def supportGraph (G : SimpleGraph V) (μ : G.edgeSet → ℝ) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, 0 < μ ⟨s(u, v), G.mem_edgeSet.mpr h⟩
  symm := ⟨fun _ _ ⟨h, hμ⟩ ↦ ⟨h.symm, by
    rwa [show (⟨s(_, _), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) =
      ⟨s(_, _), G.mem_edgeSet.mpr h⟩ from Subtype.ext Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩
@[simp, grind =] lemma supportGraph_adj (G : SimpleGraph V) (μ : G.edgeSet → ℝ) (u v : V) :
    (supportGraph G μ).Adj u v ↔ ∃ h : G.Adj u v, 0 < μ ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := by rfl
private lemma walk_imp {α : Type*} {H : SimpleGraph α} {P : α → Prop}
    (hstep : ∀ a b, H.Adj a b → P a → P b) {a b : α} (w : H.Walk a b) (ha : P a) : P b := by
  induction w with | nil => exact ha | cons hadj _ ih => exact ih (hstep _ _ hadj ha)
private lemma walk_iff {α : Type*} {H : SimpleGraph α} {P : α → Prop}
    (hstep : ∀ a b, H.Adj a b → (P a ↔ P b)) {a b : α} (w : H.Walk a b) : P a ↔ P b := by
  induction w with | nil => exact Iff.rfl | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
private lemma supportGraph_pos_eigenpair_of_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel
    G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) {μ : G.edgeSet → ℝ} (hμ :
    IsNonnegEdgeMeasure G μ) (hconn : IsDirichletConnected (supportGraph G μ) B) {ν : InternalNode B
    → ℝ} {lam : ℝ} {g : InternalNode B → ℝ} (hg_eig : IsWeightedLaplacianEigenpair G B ω μ ν lam g)
    (hg_nn : ∀ u, 0 ≤ g u) : ∀ u, 0 < g u := by
  have hprop : ∀ u v : InternalNode B,
      ((supportGraph G μ).induce Bᶜ).Adj u v → g u = 0 → g v = 0 := fun u v ⟨hadj, hμ_pos⟩ hu ↦ by
    have hadj' : G.Adj u.1 v.1 := hadj
    have hnonpos : ∀ w : V, (if h : G.Adj u.1 w then μ ⟨s(u.1, w), G.mem_edgeSet.mpr h⟩ *
        (ω u.1 w) ^ 2 * (extendZero B g u.1 - extendZero B g w) else 0) ≤ 0 := fun w ↦ by
      split_ifs with h
      · have hgw : 0 ≤ extendZero B g w := by
          by_cases hw : w ∈ B <;> [simp [hw]; exact (extendZero_apply_notMem g hw) ▸ hg_nn ⟨w, hw⟩]
        have hpos_prod := mul_nonneg (mul_nonneg
          ((isNonnegEdgeMeasure_iff G μ).mp hμ ⟨s(u.1, w), G.mem_edgeSet.mpr h⟩)
          (sq_nonneg (ω u.1 w))) hgw
        rw [extendZero_apply_coe, hu, zero_sub]; linarith
      · exact le_rfl
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ neg_nonneg.mpr (hnonpos w)).mp
      (by rw [Finset.sum_neg_distrib, (weightedLaplacian_def G B ω μ g u).symm, hg_eig.eq u, hu,
        mul_zero, neg_zero]) v.1 (Finset.mem_univ v.1)
    simp only [hadj', ↓reduceDIte, extendZero_apply_coe, hu, zero_sub, mul_neg, neg_eq_zero,
      mul_eq_zero, sq_eq_zero_iff] at hterm
    exact hterm.resolve_left (not_or.mpr ⟨hμ_pos.ne', (hω.pos hadj').ne'⟩)
  by_contra hnot; push Not at hnot; obtain ⟨u₀, hu₀⟩ := hnot
  apply hg_eig.ne_zero; ext u
  exact walk_imp hprop (hconn.reachable u₀ u).some (le_antisymm hu₀ (hg_nn u₀))
/-- Connected positive-support ground-state theorem (`Main.tex:917-925`). -/
theorem first_weightedEigenpair_of_isDirichletConnected_supportGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω :
    G.IsPosEdgeWeight ω) {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ) (hconn :
    IsDirichletConnected (supportGraph G μ) B) {ν : InternalNode B → ℝ} (hν : IsNonnegNodeWeight B
    ν) (hν_ne : ν ≠ 0) : degenerateKer G B ω μ ν = ⊥ ∧ weightedMultiplicity G B ω μ ν
    (weightedEigenvalue G B ω μ ν 0) = 1 ∧ ∃ f₁ : InternalNode B → ℝ, (∀ u : InternalNode B, 0 < f₁
    u) ∧ weightedNodeNormSq B ν f₁ = 1 ∧ IsWeightedLaplacianEigenpair G B ω μ ν (weightedEigenvalue
    G B ω μ ν 0) f₁ ∧ ∀ f : InternalNode B → ℝ, weightedLaplacian G B ω μ f = weightedEigenvalue G B
    ω μ ν 0 • (fun u ↦ ν u * f u) → ∃ c : ℝ, f = c • f₁ := by
  classical
  have hμ_nn : ∀ e, 0 ≤ μ e := (isNonnegEdgeMeasure_iff G μ).mp hμ
  have hker_bot : degenerateKer G B ω μ ν = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    have hgz0 : weightedGradNormSq G B ω μ z = 0 := by
      rw [← weightedGradBilin_self, weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω.symm]
      simp [dotProduct, ((mem_degenerateKer_iff G B ω μ ν z).mp hz).1]
    obtain ⟨u₀⟩ := hconn.nonempty
    have hconst : ∀ u : InternalNode B, z u = z u₀ := fun u ↦
      walk_imp (H := (supportGraph G μ).induce Bᶜ) (P := fun v ↦ z u = z v)
        (fun a b ⟨hG, hμp⟩ ha ↦ by
          have hG' : G.Adj a.1 b.1 := hG
          have he := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
            mul_nonneg (hμ_nn e) (sq_nonneg _)).mp
            ((weightedGradNormSq_def G B ω μ z).symm.trans hgz0)
            ⟨s(a.1, b.1), G.mem_edgeSet.mpr hG'⟩ (Finset.mem_univ _)
          rw [edgeGradAbs_mk_of_pos G B hω z hG', extendZero_apply_coe, extendZero_apply_coe] at he
          exact ha.trans (sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp
            (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hμp.ne'))).resolve_left
              (hω.pos hG').ne')))) (hconn.reachable u u₀).some rfl
    obtain ⟨u₁, hu₁⟩ : ∃ u : InternalNode B, ν u ≠ 0 := by
      by_contra! hall; exact hν_ne (funext hall)
    have h0 := ((mem_degenerateKer_iff G B ω μ ν z).mp hz).2 u₁; rw [hconst u₁] at h0
    ext u; rw [Pi.zero_apply, hconst u, (mul_eq_zero.mp h0).resolve_left hu₁]
  set lam₀ := weightedEigenvalue G B ω μ ν 0
  obtain ⟨f₀, _, hf₀_eig, hf₀_norm, hf₀_ray⟩ :=
    exists_minimizer_weightedEigenvalue_zero G B hω.symm hμ hν hν_ne
  have hray_eq : ∀ u_fn, weightedNodeNormSq B ν u_fn = 1 →
      weightedRayleigh G B ω μ ν u_fn = weightedGradNormSq G B ω μ u_fn := fun u_fn hn ↦
    (weightedRayleigh_def G B ω μ ν u_fn).trans (hn ▸ div_one _)
  have habs_le : ∀ g : InternalNode B → ℝ,
      weightedGradNormSq G B ω μ (fun u ↦ |g u|) ≤ weightedGradNormSq G B ω μ g := fun g ↦
    (weightedGradNormSq_def G B ω μ _).trans_le ((Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (edgeGradAbs_abs_sq_le G B hω.symm g e) (hμ_nn e)).trans_eq
      (weightedGradNormSq_def G B ω μ g).symm)
  have heig_of_ray : ∀ g : InternalNode B → ℝ, weightedNodeNormSq B ν g = 1 →
      weightedRayleigh G B ω μ ν g = lam₀ → IsWeightedLaplacianEigenpair G B ω μ ν lam₀ g := by
    intro g hgn hgray; rw [isWeightedLaplacianEigenpair_iff]
    refine ⟨fun h0 ↦ by rw [h0, weightedNodeNormSq_zero] at hgn; norm_num at hgn, fun u ↦ ?_⟩
    have hdiff : ∀ w : InternalNode B → ℝ,
        w ⬝ᵥ (weightedLaplacian G B ω μ g - fun u ↦ lam₀ * ν u * g u) = 0 := fun w ↦ by
      let A := w ⬝ᵥ weightedLaplacian G B ω μ g - lam₀ * weightedNodeBilin B ν g w
      let B' := weightedGradNormSq G B ω μ w - lam₀ * weightedNodeNormSq B ν w
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * B' := fun t ↦ by
        have hnn : 0 ≤ weightedGradNormSq G B ω μ (g + t • w) -
            lam₀ * weightedNodeNormSq B ν (g + t • w) := by
          by_cases htn : weightedNodeNormSq B ν (g + t • w) = 0
          · rw [htn, mul_zero, sub_zero]; exact weightedGradNormSq_nonneg B ω hμ _
          · have hpos := lt_of_le_of_ne (weightedNodeNormSq_nonneg hν _) (Ne.symm htn)
            have hle := weightedEigenvalue_zero_le_weightedRayleigh G B hω.symm hμ hν hpos
            rw [weightedRayleigh_def, le_div_iff₀ hpos] at hle; linarith
        have hself : ∀ x, x ⬝ᵥ weightedLaplacian G B ω μ x = weightedGradNormSq G B ω μ x :=
          fun x ↦ (weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω.symm μ x x).symm.trans
            (weightedGradBilin_self G B ω μ x)
        rw [← weightedGradBilin_self, ← weightedNodeBilin_self] at hnn
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          weightedNodeBilin_self, (weightedGradBilin_isSymm G B ω μ).eq w g,
          (weightedNodeBilin_isSymm B ν).eq w g,
          weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω.symm, hself] at hnn
        have h0' : weightedGradNormSq G B ω μ g - lam₀ * weightedNodeNormSq B ν g = 0 := by
          rw [hray_eq g hgn] at hgray; rw [hgn, mul_one]; exact sub_eq_zero.mpr hgray
        have hexp : weightedGradNormSq G B ω μ g + t * w ⬝ᵥ weightedLaplacian G B ω μ g +
            t * (w ⬝ᵥ weightedLaplacian G B ω μ g + t * weightedGradNormSq G B ω μ w) -
            lam₀ * (weightedNodeNormSq B ν g + t * weightedNodeBilin B ν g w +
              t * (weightedNodeBilin B ν g w + t * weightedNodeNormSq B ν w)) =
            (weightedGradNormSq G B ω μ g - lam₀ * weightedNodeNormSq B ν g) +
              (2 * t * A + t ^ 2 * B') := by dsimp [A, B']; ring
        linarith
      have hlin : A = 0 := by
        by_contra hA; have hp : (0 : ℝ) < |B'| + 1 := by positivity
        have hmul := mul_nonneg (hquad (-A / (|B'| + 1))) hp.le
        have hid : (2 * (-A / (|B'| + 1)) * A + (-A / (|B'| + 1)) ^ 2 * B') * (|B'| + 1) =
            -2 * A ^ 2 + A ^ 2 * (B' / (|B'| + 1)) := by field_simp [hp.ne']
        have hble := (div_le_one hp).mpr ((le_abs_self B').trans (by linarith))
        nlinarith [sq_pos_of_ne_zero hA]
      rw [dotProduct_sub, dotProduct_mul_weight_eq, (weightedNodeBilin_isSymm B ν).eq w g]
      exact hlin
    have hu := hdiff (Pi.single u 1)
    simp only [dotProduct, Pi.sub_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hu; exact sub_eq_zero.mp hu
  have habs_ray : ∀ u_fn, weightedNodeNormSq B ν u_fn = 1 →
      weightedRayleigh G B ω μ ν u_fn = lam₀ →
      weightedRayleigh G B ω μ ν (fun u ↦ |u_fn u|) = lam₀ := fun u_fn hn hr ↦
    le_antisymm ((hray_eq _ (by simpa using hn)).trans_le
      ((habs_le u_fn).trans_eq ((hray_eq u_fn hn).symm.trans hr)))
      (weightedEigenvalue_zero_le_weightedRayleigh G B hω.symm hμ hν (by simp [hn]))
  let f₁ : InternalNode B → ℝ := fun u ↦ |f₀ u|
  have hf₁_norm : weightedNodeNormSq B ν f₁ = 1 := by simpa [f₁] using hf₀_norm
  have hf₁_eig := heig_of_ray f₁ hf₁_norm (habs_ray f₀ hf₀_norm hf₀_ray)
  have hf₁_pos := supportGraph_pos_eigenpair_of_nonneg G B hω hμ hconn hf₁_eig fun u ↦ abs_nonneg _
  have huniq : ∀ f : InternalNode B → ℝ,
      weightedLaplacian G B ω μ f = lam₀ • (fun u ↦ ν u * f u) → ∃ c : ℝ, f = c • f₁ := by
    intro g hg_eq; by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    have hg_eig : IsWeightedLaplacianEigenpair G B ω μ ν lam₀ g :=
      (isWeightedLaplacianEigenpair_iff G B ω μ ν lam₀ g).mpr
        ⟨hg0, fun u ↦ by simpa [mul_assoc] using congrFun hg_eq u⟩
    have hgn_pos : 0 < weightedNodeNormSq B ν g := lt_of_le_of_ne (weightedNodeNormSq_nonneg hν g)
      fun h0 ↦ hg0 <| by
        have hnu0 := mul_eq_zero_of_weightedNodeNormSq_eq_zero hν h0.symm
        exact (Submodule.mem_bot ℝ).mp (hker_bot ▸ ((mem_degenerateKer_iff G B ω μ ν g).mpr
          ⟨fun u ↦ by rw [hg_eig.eq u, mul_assoc, hnu0 u, mul_zero], hnu0⟩))
    let α : ℝ := (weightedNodeNormSq B ν g) ^ (-(1 / 2 : ℝ))
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hgn_pos _; let g' : InternalNode B → ℝ := α • g
    have hg'_eig : IsWeightedLaplacianEigenpair G B ω μ ν lam₀ g' := hg_eig.smul hα_pos.ne'
    have hg'_norm : weightedNodeNormSq B ν g' = 1 := by
      rw [weightedNodeNormSq_smul, ← Real.rpow_natCast, ← Real.rpow_mul hgn_pos.le]; norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hgn_pos.ne']
    have hg'_ray := hg'_eig.weightedRayleigh_eq hω.symm (by rw [hg'_norm]; norm_num)
    let gabs : InternalNode B → ℝ := fun u ↦ |g' u|
    have hgabs_norm : weightedNodeNormSq B ν gabs = 1 := by simpa [gabs] using hg'_norm
    have hgabs_ray := habs_ray g' hg'_norm hg'_ray
    have hgabs_pos := supportGraph_pos_eigenpair_of_nonneg G B hω hμ hconn
      (heig_of_ray gabs hgabs_norm hgabs_ray) (fun u ↦ abs_nonneg (g' u))
    have hgrad_eq : weightedGradNormSq G B ω μ gabs = weightedGradNormSq G B ω μ g' := by
      rw [← hray_eq gabs hgabs_norm, ← hray_eq g' hg'_norm, hgabs_ray, hg'_ray]
    have hsame_sign : ∀ x y : InternalNode B,
        ((supportGraph G μ).induce Bᶜ).Adj x y → (0 < g' x ↔ 0 < g' y) := by
      intro x y ⟨hadj, hμ_pos⟩; have hadj' : G.Adj x.1 y.1 := hadj
      have he := (Finset.sum_eq_sum_iff_of_le fun e _ ↦
        mul_le_mul_of_nonneg_left (edgeGradAbs_abs_sq_le G B hω.symm g' e) (hμ_nn e)).mp
        ((weightedGradNormSq_def G B ω μ gabs).symm.trans
          (hgrad_eq.trans (weightedGradNormSq_def G B ω μ g')))
        ⟨s(x.1, y.1), G.mem_edgeSet.mpr hadj'⟩ (Finset.mem_univ _)
      have hsq := (mul_eq_mul_left_iff.mp he).resolve_right hμ_pos.ne'
      rw [edgeGradAbs_mk_of_pos G B hω _ hadj', edgeGradAbs_mk_of_pos G B hω g' hadj',
        extendZero_apply_coe, extendZero_apply_coe, extendZero_apply_coe, extendZero_apply_coe,
        mul_pow, mul_pow] at hsq
      have hsq' := mul_left_cancel₀ (pow_ne_zero 2 (hω.pos hadj').ne') hsq
      simp only [sq_abs] at hsq'
      have hprod : 0 ≤ g' x * g' y := by
        by_contra hneg; push Not at hneg
        have habs_mul : |g' x| * |g' y| = -(g' x * g' y) := by rw [← abs_mul, abs_of_neg hneg]
        nlinarith [sq_abs (g' x), sq_abs (g' y)]
      exact ⟨fun hx ↦ lt_of_le_of_ne (nonneg_of_mul_nonneg_right hprod hx)
          (abs_pos.mp (hgabs_pos y)).symm,
        fun hy ↦ lt_of_le_of_ne (nonneg_of_mul_nonneg_left hprod hy)
          (abs_pos.mp (hgabs_pos x)).symm⟩
    obtain ⟨u₀⟩ := hconn.nonempty
    have hsign_all : ∀ u, 0 < g' u ↔ 0 < g' u₀ := fun u ↦
      (walk_iff hsame_sign (hconn.reachable u₀ u).some).symm
    have hpos_smul : ∀ {h : InternalNode B → ℝ}, IsWeightedLaplacianEigenpair G B ω μ ν lam₀ h →
        (∀ u, 0 < h u) → ∃ c : ℝ, h = c • f₁ := by
      intro h hh_eig hh_pos
      have hgrad_h : weightedGradNormSq G B ω μ h = lam₀ * weightedNodeNormSq B ν h := by
        rw [← weightedGradBilin_self, weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω.symm,
          dotProduct, weightedNodeNormSq_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [hh_eig.eq u]; ring
      have hratio_edge : ∀ x y : InternalNode B,
          ((supportGraph G μ).induce Bᶜ).Adj x y → h x / f₁ x = h y / f₁ y := by
        intro x y ⟨hadj, hμ_pos⟩; let ψ : InternalNode B → ℝ := fun u ↦ (h u) ^ 2 / f₁ u
        have hadj' : G.Adj x.1 y.1 := hadj
        have hdot : lam₀ * weightedNodeNormSq B ν h = ψ ⬝ᵥ weightedLaplacian G B ω μ f₁ := by
          rw [dotProduct, weightedNodeNormSq_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [hf₁_eig.eq u]; dsimp [ψ]; field_simp [(hf₁_pos u).ne']
        have hsum_eq : (∑ e : G.edgeSet, μ e * Sym2.lift ⟨fun a b ↦ ((ω a b + ω b a) / 2) ^ 2 *
              (extendZero B f₁ a - extendZero B f₁ b) * (extendZero B ψ a - extendZero B ψ b),
              fun a b ↦ by dsimp only; rw [add_comm (ω a b) (ω b a)]; ring⟩ e.1) =
            ∑ e : G.edgeSet, μ e * (edgeGradAbs G B ω h e) ^ 2 := by
          rw [← weightedGradBilin_def,
            weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω.symm,
            ← hdot, ← hgrad_h, weightedGradNormSq_def]
        have he := (Finset.sum_eq_sum_iff_of_le fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_nn e)).mp
          hsum_eq ⟨s(x.1, y.1), G.mem_edgeSet.mpr hadj'⟩ (Finset.mem_univ _)
        · have he' := (mul_eq_mul_left_iff.mp he).resolve_right hμ_pos.ne'
          simp only [Sym2.lift_mk, edgeGradAbs_def, sq_abs] at he'; have hω_sym := hω.symm x.1 y.1
          rw [show ((ω x.1 y.1 + ω y.1 x.1) / 2) ^ 2 = (ω x.1 y.1) ^ 2 by rw [← hω_sym]; ring,
            show ((ω x.1 y.1 + ω y.1 x.1) / 2 * (extendZero B h y.1 - extendZero B h x.1)) ^ 2 =
              (ω x.1 y.1) ^ 2 * (extendZero B h x.1 - extendZero B h y.1) ^ 2 by
                rw [← hω_sym]; ring, mul_assoc (ω x.1 y.1 ^ 2)] at he'
          have he'' := mul_left_cancel₀ (pow_ne_zero 2 (hω.pos hadj').ne') he'
          simp only [extendZero_apply_coe] at he''
          have hmul := congrArg (f₁ x * f₁ y * ·) he''; dsimp [ψ] at hmul
          field_simp [(hf₁_pos x).ne', (hf₁_pos y).ne'] at hmul
          have hzero := sq_eq_zero_iff.mp (show (h x * f₁ y - h y * f₁ x) ^ 2 = 0 by
            linear_combination -hmul)
          rw [div_eq_div_iff (hf₁_pos x).ne' (hf₁_pos y).ne']; linarith
        · rcases e with ⟨s, _⟩; induction s using Sym2.ind with
          | _ a b => simp only [Sym2.lift_mk, edgeGradAbs_def, sq_abs]
                     exact edge_picone_quad_le hω.symm hf₁_pos a b
      refine ⟨h u₀ / f₁ u₀, ?_⟩; ext u
      have hr := walk_imp (P := fun v ↦ h u₀ / f₁ u₀ = h v / f₁ v)
        (fun a b hadj ha ↦ ha.trans (hratio_edge a b hadj)) (hconn.reachable u₀ u).some rfl
      rw [Pi.smul_apply, smul_eq_mul]; field_simp [(hf₁_pos u₀).ne', (hf₁_pos u).ne'] at hr ⊢
      linarith
    have hg_eq' : g = α⁻¹ • g' := by
      dsimp [g']; rw [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
    rcases lt_or_gt_of_ne (abs_pos.mp (hgabs_pos u₀)) with hu0_neg | hu0_pos
    · obtain ⟨c, hc⟩ := hpos_smul hg'_eig.neg fun u ↦ by
        rw [Pi.neg_apply, neg_pos]; by_contra hle; push Not at hle
        exact hu0_neg.not_gt ((hsign_all u).mp (lt_of_le_of_ne hle (abs_pos.mp (hgabs_pos u)).symm))
      exact ⟨-α⁻¹ * c, by
        rw [hg_eq', show g' = -(-g') by rw [neg_neg], hc, smul_neg, ← neg_smul, smul_smul]⟩
    · obtain ⟨c, hc⟩ := hpos_smul hg'_eig (fun u ↦ (hsign_all u).mpr hu0_pos)
      exact ⟨α⁻¹ * c, by rw [hg_eq', hc, smul_smul]⟩
  have hsp : weightedEigenspace G B ω μ ν lam₀ = Submodule.span ℝ {f₁} :=
    le_antisymm (fun g hg ↦ by
        have hg' := (mem_weightedEigenspace_iff G B ω μ ν lam₀ g).mp hg
        exact Submodule.mem_span_singleton.mpr
          ⟨(huniq g (by ext u; simpa [mul_assoc] using hg' u)).choose,
            (huniq g (by ext u; simpa [mul_assoc] using hg' u)).choose_spec.symm⟩)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((mem_weightedEigenspace_iff G B ω μ ν lam₀ f₁).mpr fun u ↦ by rw [hf₁_eig.eq u])))
  exact ⟨hker_bot, (weightedMultiplicity_def G B ω μ ν lam₀).trans
    (hsp ▸ finrank_span_singleton hf₁_eig.ne_zero), f₁, hf₁_pos, hf₁_norm, hf₁_eig, huniq⟩

end GroundStateAndSupport

end Papers.arxiv_2405_07056
