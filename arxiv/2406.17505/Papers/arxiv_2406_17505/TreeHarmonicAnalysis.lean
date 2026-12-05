module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import PaperLib.Probability.TreeHeatKernel.HelgasonFourier
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2406_17505.Joukowsky
public import Papers.arxiv_2406_17505.KestenMcKaySpectral
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Dist
public import TauCeti.Combinatorics.Graph.Serre.Tree

import PaperLib.GroupTheory.BassSerre.Axis
import PaperLib.Probability.TreeHeatKernel.Spherical
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Harmonic Analysis on Regular Trees and Kesten–McKay Unitary Equivalence

Section 5.3 of Gong, Li, and Liu (*Discrete trace formulas and holomorphic functional calculus for
the adjacency matrix of regular graphs*, `arXiv:2406.17505v3`) under standard Lean axioms:
1. Simple-graph tree to Serre-tree bridge (`simpleGraph_toSerreGraph_isTree`,
   `simpleGraph_toSerreGraph_dist`, `(q + 1)`-regular tree specializations).
2. Radial Hilbert space $\ell^2_S(\Gamma, o)$ (`l2Radial`, `radialVal`, `radialIndicator`,
   `l2Radial_norm_sq_eq_tsum_sphere`).
3. Horocycle transform and inversion (`horocycleTransform`, `horocycleTransform_inversion`).
4. Spherical transform and Theorem 5.5 (`sphericalTransform`,
   `sphericalTransform_eq_simpleGraph_sphericalTransform`,
   `chebyshevContourCoeff_one_eq_horocycleTransform`,
   `chebyshevContourCoeff_eq_sphericalTransform`,
   `chebyshevContourCoeff_eq_simpleGraph_sphericalTransform`).
5. Theorem 5.6 unitary equivalence `l2RadialToKestenMcKayLpEquiv` (prefactor $1$ on $r \ge 1$) and
   counterexample `theorem56_printed_prefactor_false` refuting $(1 + q^{-1})^{-1}$.
-/

public section

namespace Papers.arxiv_2406_17505

open Filter MeasureTheory Polynomial TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal ComplexConjugate

/-! ### 1. SimpleGraph Tree to SerreGraph Tree Bridge -/

section TreeBridge

private def serrePathOfWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → G.toSerreGraph.Path u v
  | _, _, .nil => .nil
  | _, _, .cons h w => (@Quiver.Hom.toPath G.toSerreGraph.V G.toSerreGraph.toQuiver _ _
      ⟨⟨(_, _), h⟩, rfl, rfl⟩).comp (serrePathOfWalk w)
termination_by _ _ w => w.length
decreasing_by rw [SimpleGraph.Walk.length_cons]; exact Nat.lt_succ_self _

private lemma length_serrePathOfWalk {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : (serrePathOfWalk w).length = w.length := by
  induction w with
  | nil => rw [serrePathOfWalk]; rfl
  | cons _ _ ih =>
    rw [serrePathOfWalk]; erw [Quiver.Path.length_comp, Quiver.Path.length_toPath, ih]
    rw [SimpleGraph.Walk.length_cons]; omega

private lemma simpleGraph_adj_of_serreHom {V : Type*} {G : SimpleGraph V}
    {a b : G.toSerreGraph.V} (e : @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver a b) :
    G.Adj a b := by
  rcases e with ⟨⟨⟨x, y⟩, hadj⟩, h1, h2⟩; change x = a at h1; change y = b at h2; subst h1 h2
  exact hadj

private def walkOfSerrePath {V : Type*} {G : SimpleGraph V} {u : V} :
    ∀ {v : V}, G.toSerreGraph.Path u v → G.Walk u v
  | _, .nil => .nil
  | _, .cons p e => (walkOfSerrePath p).concat (simpleGraph_adj_of_serreHom e)

private lemma length_walkOfSerrePath {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.toSerreGraph.Path u v) : (walkOfSerrePath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    dsimp [walkOfSerrePath]; erw [SimpleGraph.Walk.length_concat, ih]

private lemma edges_walkOfSerrePath_isChain {V : Type*} {G : SimpleGraph V} {u : V} :
    ∀ {v : V} (p : G.toSerreGraph.Path u v),
      Path.IsReduced G.toSerreGraph p → List.IsChain (· ≠ ·) (walkOfSerrePath p).edges
  | _, .nil, _ => List.isChain_nil
  | _, .cons .nil _, _ => List.isChain_singleton _
  | _, @Quiver.Path.cons _ _ _ b c (@Quiver.Path.cons _ _ _ a _ q f) e, hp => by
    have hsplit := (Path.isReduced_cons_cons G.toSerreGraph q f e).mp hp
    have ih := edges_walkOfSerrePath_isChain (q.cons f) hsplit.1
    dsimp [walkOfSerrePath] at ih ⊢
    erw [SimpleGraph.Walk.edges_concat] at ih ⊢; erw [SimpleGraph.Walk.edges_concat]
    have hne : s((a : V), (b : V)) ≠ s((b : V), (c : V)) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨hab, _⟩ | ⟨hac, _⟩
      · exact (simpleGraph_adj_of_serreHom f).ne hab
      · exact hsplit.2 (SimpleGraph.Dart.ext (e.1 : G.Dart) (f.1 : G.Dart).symm
          (Prod.ext (e.2.1.trans f.2.2.symm) (e.2.2.trans (hac.symm.trans f.2.1.symm))))
    simp only [List.concat_eq_append] at ih ⊢
    refine List.isChain_append.mpr ⟨ih, List.isChain_singleton _, fun x hx y hy => ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hx
    rw [Option.mem_some_iff] at hx; rw [List.head?_cons, Option.mem_some_iff] at hy
    subst hx hy; exact hne

/-- The Serre graph `G.toSerreGraph` of a simple-graph tree `G` is a `SerreGraph.IsTree`. -/
theorem simpleGraph_toSerreGraph_isTree {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) : G.toSerreGraph.IsTree := by
  rw [SerreGraph.isTree_iff, SerreGraph.connected_iff, SerreGraph.preconnected_iff,
    SerreGraph.isAcyclic_iff]
  refine ⟨⟨hT.connected.nonempty, fun a b => ⟨serrePathOfWalk (hT.connected a b).some⟩⟩,
    fun u p hp => by
      let u' : V := u
      let p' : G.toSerreGraph.Path u' u' := p
      refine Quiver.Path.eq_nil_of_length_zero p ((length_walkOfSerrePath p').symm.trans ?_)
      have hnil := SimpleGraph.Walk.isPath_iff_nil.mp
        ((hT.isAcyclic.isPath_iff_isChain _).mpr (edges_walkOfSerrePath_isChain p' hp))
      exact (congrArg SimpleGraph.Walk.length hnil.eq_copy_nil).trans (by simp)⟩

/-- Graph distance in `G.toSerreGraph` equals `G.dist` when `G` is a tree. -/
theorem simpleGraph_toSerreGraph_dist {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (u v : V) : G.toSerreGraph.dist u v = G.dist u v := by
  have hST := simpleGraph_toSerreGraph_isTree hT
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist u v
    exact (SerreGraph.dist_le_length _).trans ((length_serrePathOfWalk w).trans hw).le
  · exact (SimpleGraph.dist_le (walkOfSerrePath (hST.reducedPath u v))).trans
      ((length_walkOfSerrePath _).trans (hST.length_reducedPath_eq_dist u v)).le

/-- The Serre graph of `SimpleGraph.regularTreeGraph (q + 1)` is a Serre tree. -/
theorem regularTree_toSerreGraph_isTree (q : ℕ) :
    (SimpleGraph.regularTreeGraph (q + 1)).toSerreGraph.IsTree :=
  simpleGraph_toSerreGraph_isTree (SimpleGraph.isTree_regularTreeGraph (q + 1))

/-- The Serre graph of `SimpleGraph.regularTreeGraph (q + 1)` is `(q + 1)`-regular. -/
theorem regularTree_toSerreGraph_isRegular (q : ℕ) :
    IsRegular (SimpleGraph.regularTreeGraph (q + 1)).toSerreGraph (q + 1) :=
  SimpleGraph.isRegular_toSerreGraph (SimpleGraph.isRegularOfDegree_regularTreeGraph (q + 1))

end TreeBridge

/-! ### 2. Radial Hilbert Space $\ell^2_S(\Gamma, o)$ -/

section RadialSpace

/-- Radial subspace $\ell^2_S(\Gamma, o) \subseteq \ell^2(\Gamma)$ (`main.tex:763-764`). -/
def l2Radial (Γ : SerreGraph) (o : Γ.V) : Submodule ℂ (lp (fun _ : Γ.V ↦ ℂ) 2) where
  carrier := {f | ∀ u v : Γ.V, Γ.dist o u = Γ.dist o v → f u = f v}
  add_mem' hf hg u v huv := by simp [hf u v huv, hg u v huv]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf u v huv := by simp [hf u v huv]

/-- Definitional unfolding of `l2Radial`. -/
theorem l2Radial_def (Γ : SerreGraph) (o : Γ.V) :
    (l2Radial Γ o : Set (lp (fun _ : Γ.V ↦ ℂ) 2)) =
      {f | ∀ u v : Γ.V, Γ.dist o u = Γ.dist o v → f u = f v} := by unfold l2Radial; rfl

/-- Membership characterization for `l2Radial`. -/
theorem mem_l2Radial_iff {Γ : SerreGraph} {o : Γ.V} {f : lp (fun _ : Γ.V ↦ ℂ) 2} :
    f ∈ l2Radial Γ o ↔ ∀ u v : Γ.V, Γ.dist o u = Γ.dist o v → f u = f v := by
  rw [← SetLike.mem_coe, l2Radial_def]; exact Iff.rfl

/-- `l2Radial Γ o` is a closed subspace of $\ell^2(\Gamma)$. -/
theorem isClosed_l2Radial (Γ : SerreGraph) (o : Γ.V) :
    IsClosed (l2Radial Γ o : Set (lp (fun _ : Γ.V ↦ ℂ) 2)) := by
  have heq : (l2Radial Γ o : Set (lp (fun _ : Γ.V ↦ ℂ) 2)) =
      ⋂ p : {p : Γ.V × Γ.V // Γ.dist o p.1 = Γ.dist o p.2},
        (fun f : lp (fun _ : Γ.V ↦ ℂ) 2 ↦ f p.1.1 - f p.1.2) ⁻¹' {0} := by
    ext f; simp [mem_l2Radial_iff, Set.mem_iInter, sub_eq_zero]
  rw [heq]; exact isClosed_iInter fun p => isClosed_singleton.preimage
    ((lp.lipschitzWith_one_eval 2 p.1.1).continuous.sub
      (lp.lipschitzWith_one_eval 2 p.1.2).continuous)

/-- `l2Radial Γ o` is a complete inner product space. -/
theorem completeSpace_l2Radial (Γ : SerreGraph) (o : Γ.V) : CompleteSpace (l2Radial Γ o) :=
  (isClosed_l2Radial Γ o).completeSpace_coe

/-- Every sphere $S_r(o)$ is nonempty in a `(q + 1)`-regular tree with `1 ≤ q`. -/
theorem nonempty_sphere_of_isTree {Γ : SerreGraph} {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) (r : ℕ) : (sphere Γ o r).Nonempty := by
  refine Set.nonempty_of_ncard_ne_zero ?_
  rw [ncard_sphere_of_isTree hTree hReg o r]; split_ifs <;> positivity

private lemma ncard_sphere_pos {Γ : SerreGraph} {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) (r : ℕ) :
    0 < ((sphere Γ o r).ncard : ℝ) :=
  Nat.cast_pos.mpr
    ((nonempty_sphere_of_isTree hTree hReg hq o r).ncard_pos (finite_sphere hTree hReg o r))

/-- Common value of `f` on the sphere of radius `r` around `o` (or `0` if empty). -/
noncomputable def radialVal (Γ : SerreGraph) (o : Γ.V) (f : lp (fun _ : Γ.V ↦ ℂ) 2) (r : ℕ) :
    ℂ :=
  @dite _ (sphere Γ o r).Nonempty (Classical.propDecidable _) (fun h => f h.some) (fun _ => 0)

/-- Definitional unfolding of `radialVal`. -/
theorem radialVal_def (Γ : SerreGraph) (o : Γ.V) (f : lp (fun _ : Γ.V ↦ ℂ) 2) (r : ℕ) :
    radialVal Γ o f r = @dite _ (sphere Γ o r).Nonempty (Classical.propDecidable _)
      (fun h => f h.some) (fun _ => 0) := by unfold radialVal; rfl

/-- On `f ∈ l2Radial Γ o`, `f v = radialVal Γ o f r` whenever `Γ.dist o v = r`. -/
theorem radialVal_eq {Γ : SerreGraph} {o v : Γ.V} {f : lp (fun _ : Γ.V ↦ ℂ) 2} {r : ℕ}
    (hf : f ∈ l2Radial Γ o) (hv : Γ.dist o v = r) : f v = radialVal Γ o f r := by
  have hne : (sphere Γ o r).Nonempty := ⟨v, hv⟩
  rw [radialVal_def, dite_eq_left hne]
  exact (mem_l2Radial_iff.mp hf) v hne.some (hv.trans hne.some_mem.symm)

/-- The radial indicator $\mathbf{1}_{S_r(o)} \in \ell^2_S(\Gamma, o)$ of radius `r` at `o`. -/
noncomputable def radialIndicator (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (o : Γ.V) (r : ℕ) : l2Radial Γ o := by
  classical
  refine ⟨⟨fun v : Γ.V ↦ if v ∈ sphere Γ o r then (1 : ℂ) else 0, ?_⟩, ?_⟩
  · refine (memℓp_zero ((finite_sphere hTree hReg o r).subset fun v hv => ?_)).of_exponent_ge
      zero_le
    simpa [ne_eq, ite_eq_right_iff, one_ne_zero] using hv
  · exact mem_l2Radial_iff.mpr fun u v huv => by simp only [mem_sphere_iff, huv]

/-- Pointwise evaluation of `radialIndicator`. -/
@[simp] theorem radialIndicator_apply (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (o : Γ.V) (r : ℕ) (v : Γ.V) :
    ((radialIndicator Γ hTree hReg o r : lp (fun _ : Γ.V ↦ ℂ) 2) v) =
      if Γ.dist o v = r then 1 else 0 := by
  classical
  unfold radialIndicator; simp [mem_sphere_iff]

/-- Radial sphere value of `radialIndicator` when `1 ≤ q`. -/
@[simp] theorem radialVal_radialIndicator (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) (r s : ℕ) :
    radialVal Γ o (radialIndicator Γ hTree hReg o r : lp (fun _ : Γ.V ↦ ℂ) 2) s =
      if s = r then 1 else 0 := by
  obtain ⟨v, hv⟩ := nonempty_sphere_of_isTree hTree hReg hq o s
  rw [← radialVal_eq (radialIndicator Γ hTree hReg o r).2 hv, radialIndicator_apply,
    mem_sphere_iff.mp hv]

private lemma tsum_sphere_const {Γ : SerreGraph} {q : ℕ} {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (hTree : Γ.IsTree) (hReg : IsRegular Γ (q + 1))
    (o : Γ.V) (r : ℕ) {f : Γ.V → α} (c : α) (hf : ∀ v, Γ.dist o v = r → f v = c)
    (hf0 : ∀ v, Γ.dist o v ≠ r → f v = 0) :
    ∑' v : Γ.V, f v = (sphere Γ o r).ncard • c := by
  rw [tsum_eq_sum fun v hv => hf0 v (mt (finite_sphere hTree hReg o r).mem_toFinset.mpr hv),
    Finset.sum_congr rfl fun v hv => hf v ((finite_sphere hTree hReg o r).mem_toFinset.mp hv),
    Finset.sum_const, Set.ncard_eq_toFinset_card _ (finite_sphere hTree hReg o r)]

/-- Squared norm of `radialIndicator`. -/
theorem norm_sq_radialIndicator (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (o : Γ.V) (r : ℕ) :
    ‖radialIndicator Γ hTree hReg o r‖ ^ 2 = ((sphere Γ o r).ncard : ℝ) := by
  have hts := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (radialIndicator Γ hTree hReg o r : lp (fun _ : Γ.V ↦ ℂ) 2)
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hts; norm_cast at hts
  rw [hts, tsum_sphere_const hTree hReg o r (1 : ℝ)
    (fun v hv => by simp [radialIndicator_apply, hv])
    (fun v hv => by simp [radialIndicator_apply, hv]), nsmul_eq_mul, mul_one]

/-- Inner product of `radialIndicator` with any `f : l2Radial Γ o`. -/
theorem inner_radialIndicator_l2Radial (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (o : Γ.V) (r : ℕ) (f : l2Radial Γ o) :
    inner ℂ (radialIndicator Γ hTree hReg o r) f =
      ((sphere Γ o r).ncard : ℂ) * radialVal Γ o f.1 r := by
  rw [Submodule.coe_inner, lp.inner_eq_tsum,
    tsum_sphere_const hTree hReg o r (radialVal Γ o f.1 r)
      (fun v hv => by simp [radialIndicator_apply, hv, radialVal_eq f.2 hv])
      (fun v hv => by simp [radialIndicator_apply, hv]), nsmul_eq_mul]

/-- Distinct radial indicators are orthogonal. -/
theorem inner_radialIndicator_eq_zero_of_ne (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (o : Γ.V) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    inner ℂ (radialIndicator Γ hTree hReg o r₁) (radialIndicator Γ hTree hReg o r₂) = 0 := by
  rw [Submodule.coe_inner, lp.inner_eq_tsum]
  simp only [show ∀ v : Γ.V, inner ℂ ((radialIndicator Γ hTree hReg o r₁ :
      lp (fun _ : Γ.V ↦ ℂ) 2) v) ((radialIndicator Γ hTree hReg o r₂ :
      lp (fun _ : Γ.V ↦ ℂ) 2) v) = 0 from fun v => by
    by_cases hv : Γ.dist o v = r₁ <;> simp [radialIndicator_apply, hv, hne], tsum_zero]

/-- Sphere-sum expansion of the $\ell^2$-norm squared for `f ∈ l2Radial Γ o`. -/
theorem l2Radial_norm_sq_eq_tsum_sphere (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (o : Γ.V) (f : l2Radial Γ o) :
    ‖f‖ ^ 2 = ‖radialVal Γ o f.1 0‖ ^ 2 +
      ∑' r : ℕ, ((q + 1 : ℝ) * (q : ℝ) ^ r) * ‖radialVal Γ o f.1 (r + 1)‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  let g : Γ.V → ℝ := fun v ↦ ‖f.1 v‖ ^ 2
  have htsum : ‖f‖ ^ 2 = ∑' v : Γ.V, g v := by
    have hts := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (f : lp (fun _ : Γ.V ↦ ℂ) 2)
    rw [h2] at hts
    exact_mod_cast hts
  have hsumm : Summable g := by
    have hs := (lp.memℓp f.1).summable (p := 2) (by norm_num); rw [h2] at hs; exact_mod_cast hs
  have hterm : ∀ r : ℕ, (∑' v : {v : Γ.V // Γ.dist o v = r}, g v.1) =
      ((sphere Γ o r).ncard : ℝ) * ‖radialVal Γ o f.1 r‖ ^ 2 := fun r => by
    rw [show (∑' v : {v : Γ.V // Γ.dist o v = r}, g v.1) =
        ∑' v : sphere Γ o r, g v.1 from rfl,
      tsum_subtype (sphere Γ o r) g,
      tsum_sphere_const hTree hReg o r (‖radialVal Γ o f.1 r‖ ^ 2)
        (fun v hv => by
          rw [Set.indicator_of_mem (mem_sphere_iff.mpr hv)]
          exact congrArg (‖·‖ ^ 2) (radialVal_eq f.2 hv))
        (fun v hv => Set.indicator_of_notMem (by simpa [mem_sphere_iff] using hv) _),
      nsmul_eq_mul]
  have hsumm_r : Summable (fun r : ℕ ↦ ((sphere Γ o r).ncard : ℝ) * ‖radialVal Γ o f.1 r‖ ^ 2) :=
    ((Equiv.sigmaFiberEquiv (Γ.dist o)).summable_iff.mpr hsumm).sigma.congr fun r => hterm r
  rw [htsum, ← (Equiv.sigmaFiberEquiv (Γ.dist o)).tsum_eq]
  change (∑' p : (b : ℕ) × {v : Γ.V // Γ.dist o v = b},
    (g ∘ Equiv.sigmaFiberEquiv (Γ.dist o)) p) = _
  rw [((Equiv.sigmaFiberEquiv (Γ.dist o)).summable_iff.mpr hsumm).tsum_sigma'
    fun _ => hsumm.subtype _]
  simp_rw [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, hterm]; rw [hsumm_r.tsum_eq_zero_add]
  have h0 : ((sphere Γ o 0).ncard : ℝ) = 1 := by rw [ncard_sphere_of_isTree hTree hReg o 0]; simp
  rw [h0, one_mul]; congr 1; refine tsum_congr fun r => ?_
  rw [ncard_sphere_of_isTree hTree hReg o (r + 1)]; simp

end RadialSpace

/-! ### 3. Horocycle Transform and Inversion -/

section Horocycle

/-- The horocycle transform $\mathrm{H} f(n)$ (`\eqref{horo}`, `main.tex:757`). -/
noncomputable def horocycleTransform (q : ℕ) (f : ℕ → ℂ) (n : ℤ) : ℂ :=
  f n.natAbs + ((q : ℂ) - 1) * ∑' j : ℕ, (q : ℂ) ^ j * f (n.natAbs + 2 * (j + 1))

/-- Definitional unfolding of `horocycleTransform`. -/
theorem horocycleTransform_def (q : ℕ) (f : ℕ → ℂ) (n : ℤ) :
    horocycleTransform q f n =
      f n.natAbs + ((q : ℂ) - 1) * ∑' j : ℕ, (q : ℂ) ^ j * f (n.natAbs + 2 * (j + 1)) := by
  unfold horocycleTransform; rfl

/-- Evenness $\mathrm{H} f(-n) = \mathrm{H} f(n)$ of the horocycle transform. -/
@[simp] theorem horocycleTransform_neg (q : ℕ) (f : ℕ → ℂ) (n : ℤ) :
    horocycleTransform q f (-n) = horocycleTransform q f n := by
  simp only [horocycleTransform_def, Int.natAbs_neg]

/-- Vanishing of `horocycleTransform q f n` when `|n|` exceeds a support bound of `f`. -/
theorem horocycleTransform_eq_zero_of_finite_support {q : ℕ} {f : ℕ → ℂ} {N : ℕ}
    (hfin : ∀ m ≥ N, f m = 0) {n : ℤ} (hn : N ≤ n.natAbs) :
    horocycleTransform q f n = 0 := by
  rw [horocycleTransform_def, hfin n.natAbs hn]
  simp [show ∀ j : ℕ, (q : ℂ) ^ j * f (n.natAbs + 2 * (j + 1)) = 0 from
    fun j => by rw [hfin _ (by omega), mul_zero]]

/-- Two-step identity $\mathrm{H} f(k) - q \mathrm{H} f(k + 2) = f(k) - f(k + 2)$. -/
theorem horocycleTransform_two_step {q : ℕ} {f : ℕ → ℂ} {N : ℕ}
    (hfin : ∀ m ≥ N, f m = 0) (k : ℕ) :
    horocycleTransform q f k - (q : ℂ) * horocycleTransform q f (k + 2 : ℕ) = f k - f (k + 2) := by
  have hsumm : Summable (fun j : ℕ ↦ (q : ℂ) ^ j * f (k + 2 * (j + 1))) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun j hj => by
      rw [Finset.mem_range, not_lt] at hj; rw [hfin _ (by omega), mul_zero]
  rw [horocycleTransform_def, horocycleTransform_def]; simp only [Int.natAbs_natCast]
  rw [hsumm.tsum_eq_zero_add]
  have hshift : (∑' j : ℕ, (q : ℂ) ^ (j + 1) * f (k + 2 * (j + 1 + 1))) =
      (q : ℂ) * ∑' j : ℕ, (q : ℂ) ^ j * f (k + 2 + 2 * (j + 1)) := by
    rw [← tsum_mul_left]; exact tsum_congr fun j => by
      rw [pow_succ', mul_assoc, show k + 2 * (j + 1 + 1) = k + 2 + 2 * (j + 1) by omega]
  rw [hshift]; simp only [pow_zero, one_mul]; ring

/-- Inversion formula for the horocycle transform (`\eqref{inversehoro}`, `main.tex:761`):
$$f(n) = \mathrm{H} f(n) - (q - 1) \sum_{j \ge 1} \mathrm{H} f(n + 2 j).$$ -/
theorem horocycleTransform_inversion (q : ℕ) {f : ℕ → ℂ}
    (hfin : ∃ N : ℕ, ∀ m ≥ N, f m = 0) (n : ℕ) :
    horocycleTransform q f n -
        ((q : ℂ) - 1) * ∑' j : ℕ, horocycleTransform q f (n + 2 * (j + 1) : ℕ) = f n := by
  obtain ⟨N, hN⟩ := hfin
  rw [tsum_eq_sum (s := Finset.range N) fun j hj => horocycleTransform_eq_zero_of_finite_support
    hN (by rw [Finset.mem_range, not_lt] at hj; rw [Int.natAbs_natCast]; omega), Finset.mul_sum]
  have htel : (∑ j ∈ Finset.range N, ((q : ℂ) - 1) *
        horocycleTransform q f (n + 2 * (j + 1) : ℕ)) =
      ∑ j ∈ Finset.range N, ((horocycleTransform q f (n + 2 * j : ℕ) - f (n + 2 * j)) -
        (horocycleTransform q f (n + 2 * (j + 1) : ℕ) - f (n + 2 * (j + 1)))) :=
    Finset.sum_congr rfl fun j _ => by
      have h2 := horocycleTransform_two_step (q := q) hN (n + 2 * j)
      rw [show (n + 2 * j + 2 : ℕ) = n + 2 * (j + 1) by omega] at h2; linear_combination -h2
  have hfN : f (n + 2 * N) = 0 := hN _ (by omega)
  have hzero : horocycleTransform q f (n + 2 * N : ℕ) = 0 :=
    horocycleTransform_eq_zero_of_finite_support hN (by rw [Int.natAbs_natCast]; omega)
  rw [htel, Finset.sum_range_sub'
    (fun j ↦ horocycleTransform q f (n + 2 * j : ℕ) - f (n + 2 * j)) N, hfN, hzero]
  simp only [Nat.mul_zero, Nat.add_zero, sub_zero]; ring

end Horocycle

/-! ### 4. Spherical Transform and Theorem 5.5 -/

section SphericalTransform

/-- The spherical transform $\widehat{f}(s)$ of `f : ℕ → ℂ` at $z = q^{s - 1/2}$
(`\eqref{spherical}`, `main.tex:753`). -/
noncomputable def sphericalTransform (q : ℕ) (f : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, horocycleTransform q f n * (q : ℂ) ^ ((n.natAbs : ℂ) / 2) * z ^ n

/-- Definitional unfolding of `sphericalTransform`. -/
theorem sphericalTransform_def (q : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    sphericalTransform q f z =
      ∑' n : ℤ, horocycleTransform q f n * (q : ℂ) ^ ((n.natAbs : ℂ) / 2) * z ^ n := by
  unfold sphericalTransform; rfl

private lemma sum_Icc_neg_eq (M : ℕ) (g : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g n) =
      g 0 + ∑ k ∈ Finset.range M, (g ((k + 1 : ℕ) : ℤ) + g (-((k + 1 : ℕ) : ℤ))) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ))
          (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]; ring

/-- Finite Vieta–Lucas expansion of `sphericalTransform q f z` for `z ≠ 0`. -/
theorem sphericalTransform_eq_sum_vietaLucas (q : ℕ) {f : ℕ → ℂ} {N : ℕ}
    (hfin : ∀ m ≥ N, f m = 0) {z : ℂ} (hz : z ≠ 0) :
    sphericalTransform q f z = ∑ k ∈ Finset.range N,
      horocycleTransform q f (k : ℤ) * (q : ℂ) ^ ((k : ℂ) / 2) *
        (Polynomial.vietaLucas ℂ k).eval (z + z⁻¹) := by
  rw [sphericalTransform_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [horocycleTransform_eq_zero_of_finite_support hfin (Nat.zero_le _)]
  · obtain ⟨M, hM⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩; subst hM
    rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ)) (M : ℤ)) fun n hn => by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rw [horocycleTransform_eq_zero_of_finite_support hfin (by omega), zero_mul, zero_mul],
      sum_Icc_neg_eq, Finset.sum_range_succ']
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, Complex.cpow_zero,
      mul_one, zpow_zero, Polynomial.vietaLucas_zero, Polynomial.eval_one]
    rw [add_comm _ (horocycleTransform q f 0)]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.natAbs_neg, Int.natAbs_natCast, horocycleTransform_neg, zpow_neg, zpow_natCast,
      ← inv_pow, Polynomial.eval_vietaLucas_add_inv (Nat.succ_pos k) hz]
    simp only [Nat.succ_eq_add_one]; ring

/-- Infinite Vieta–Lucas series representation of `sphericalTransform q f z` (`main.tex:788`). -/
theorem sphericalTransform_eq_tsum_vietaLucas (q : ℕ) {f : ℕ → ℂ}
    (hfin : ∃ N : ℕ, ∀ m ≥ N, f m = 0) {z : ℂ} (hz : z ≠ 0) :
    sphericalTransform q f z = horocycleTransform q f 0 +
      ∑' n : ℕ, horocycleTransform q f (n + 1 : ℕ) * (q : ℂ) ^ (((n + 1 : ℕ) : ℂ) / 2) *
        (Polynomial.vietaLucas ℂ (n + 1)).eval (z + z⁻¹) := by
  obtain ⟨N, hN⟩ := hfin; let M := max N 1
  have hM : ∀ m ≥ M, f m = 0 := fun m hm => hN m (le_trans (le_max_left _ _) hm)
  have hsumM := sphericalTransform_eq_sum_vietaLucas q hM hz
  obtain ⟨K, hK⟩ : ∃ K : ℕ, M = K + 1 := ⟨M - 1, by omega⟩
  rw [hK, Finset.sum_range_succ'] at hsumM
  simp only [Nat.cast_zero, zero_div, Complex.cpow_zero, mul_one, Polynomial.vietaLucas_zero,
    Polynomial.eval_one] at hsumM
  rw [hsumM, add_comm]; congr 1; symm
  exact tsum_eq_sum fun n hn => by
    rw [Finset.mem_range, not_lt] at hn
    rw [horocycleTransform_eq_zero_of_finite_support hM (by simp; omega), zero_mul, zero_mul]

private lemma cpow_q_I_mul_add_inv {q : ℕ} (hq : 1 ≤ q) (lam : ℝ) (k : ℤ) :
    let z := (q : ℂ) ^ (Complex.I * (lam : ℂ))
    z ^ k + z ^ (-k) = ((2 * Real.cos ((k : ℝ) * (lam * Real.log q)) : ℝ) : ℂ) := by
  intro z; have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hz : z = Complex.exp ((((lam * Real.log q : ℝ) : ℂ)) * Complex.I) := by
    dsimp [z]; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hq0.le]; congr 1; push_cast; ring
  rw [hz, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
    show (k : ℂ) * (((lam * Real.log q : ℝ) : ℂ) * Complex.I) =
      ((((k : ℝ) * (lam * Real.log q) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    show (-k : ℤ) * (((lam * Real.log q : ℝ) : ℂ) * Complex.I) =
      (((-(k : ℝ) * (lam * Real.log q) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, neg_mul, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma horocycle_single_sum_cpow {r : ℕ} (z : ℂ) :
    (∑ n ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        @ite _ (∃ j : ℕ, n.natAbs + 2 * (j + 1) = r + 1)
          (Classical.propDecidable _) (z ^ n) 0) =
      ∑ k ∈ Finset.range r, z ^ ((r - 1 : ℤ) - 2 * (k : ℤ)) := by
  classical
  let φ : ℕ → ℤ := fun k ↦ (r - 1 : ℤ) - 2 * (k : ℤ)
  have hbij : (Finset.range r).image φ = (Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
      fun n : ℤ ↦ ∃ j : ℕ, n.natAbs + 2 * (j + 1) = r + 1 := by
    ext n; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨by
        rintro ⟨k, hk, rfl⟩; dsimp [φ] at *
        exact ⟨⟨by omega, by omega⟩, min k (r - 1 - k), by omega⟩,
      by rintro ⟨_, j, hj⟩; by_cases hn : 0 ≤ n <;>
        [exact ⟨j, by omega, by dsimp [φ]; omega⟩;
          exact ⟨r - 1 - j, by omega, by dsimp [φ]; omega⟩]⟩
  rw [← Finset.sum_filter (p := fun n : ℤ ↦ ∃ j : ℕ, n.natAbs + 2 * (j + 1) = r + 1),
    ← hbij, Finset.sum_image fun k₁ _ k₂ _ hk => by dsimp [φ] at hk; omega]

private lemma sphericalTransform_single_eq_simpleGraph_single {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) (m : ℕ) (lam : ℝ) :
    (∑ x ∈ hTree.levelFinset o m, (ProbabilityTheory.sphericalFun q lam (T.dist o x) : ℂ)) =
      sphericalTransform q (Pi.single m (1 : ℂ)) ((q : ℂ) ^ (Complex.I * (lam : ℂ))) := by
  classical
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hq1C : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (q : ℝ) + 1).ne'
  set z : ℂ := (q : ℂ) ^ (Complex.I * (lam : ℂ))
  have hfin : ∀ k ≥ m + 1, (Pi.single m (1 : ℂ) : ℕ → ℂ) k = 0 := fun k hk =>
    Pi.single_eq_of_ne (by omega) _
  rw [sphericalTransform_def, tsum_eq_sum (s := Finset.Icc (-(m : ℤ)) (m : ℤ)) fun n hn => by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rw [horocycleTransform_eq_zero_of_finite_support hfin (by omega), zero_mul, zero_mul]]
  cases m with
  | zero =>
    have h0 : ∀ j : ℕ, (q : ℂ) ^ j * (Pi.single 0 (1 : ℂ) : ℕ → ℂ) (0 + 2 * (j + 1)) = 0 :=
      fun j => by rw [Pi.single_eq_of_ne (by omega), mul_zero]
    simp only [horocycleTransform_def, Int.natAbs_zero, Nat.cast_zero, zero_div,
      Complex.cpow_zero, zpow_zero, Pi.single_eq_same, neg_zero, Finset.Icc_self,
      Finset.sum_singleton, mul_one, h0, tsum_zero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl fun x hx => by
      rw [hTree.mem_levelFinset_iff.mp hx, ProbabilityTheory.sphericalFun_zero_dist,
        Complex.ofReal_one], Finset.sum_const, T.card_treeSphere hTree hReg o 0]; simp
  | succ r =>
    have hLHS : (∑ x ∈ hTree.levelFinset o (r + 1),
          (ProbabilityTheory.sphericalFun q lam (T.dist o x) : ℂ)) =
        (((q + 1 : ℕ) * q ^ r : ℕ) : ℂ) * (ProbabilityTheory.sphericalFun q lam (r + 1) : ℂ) := by
      rw [Finset.sum_congr rfl fun x hx => by rw [hTree.mem_levelFinset_iff.mp hx],
        Finset.sum_const, T.card_treeSphere hTree hReg o (r + 1)]; simp [nsmul_eq_mul]
    rw [hLHS, ProbabilityTheory.sphericalFun_succ_eq_sum_cos]
    have hsplit : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
        insert ((r + 1 : ℕ) : ℤ) (insert (-((r + 1 : ℕ) : ℤ))
          (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hH_end : horocycleTransform q (Pi.single (r + 1) (1 : ℂ)) ((r + 1 : ℕ) : ℤ) = 1 := by
      have h0 : ∀ j : ℕ, (q : ℂ) ^ j *
          (Pi.single (r + 1) (1 : ℂ) : ℕ → ℂ) (r + 1 + 2 * (j + 1)) = 0 :=
        fun j => by rw [Pi.single_eq_of_ne (by omega), mul_zero]
      rw [horocycleTransform_def, Int.natAbs_natCast, Pi.single_eq_same]
      simp only [h0, tsum_zero, mul_zero, add_zero]
    have hmid_eq : (∑ n ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          horocycleTransform q (Pi.single (r + 1) (1 : ℂ)) n *
            (q : ℂ) ^ ((n.natAbs : ℂ) / 2) * z ^ n) =
        ((q : ℂ) - 1) * (q : ℂ) ^ (((r - 1 : ℕ) : ℂ) / 2) *
          ∑ k ∈ Finset.range r, z ^ ((r - 1 : ℤ) - 2 * (k : ℤ)) := by
      have hH_mid : ∀ n ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          horocycleTransform q (Pi.single (r + 1) (1 : ℂ)) n *
              (q : ℂ) ^ ((n.natAbs : ℂ) / 2) * z ^ n =
            if ∃ j : ℕ, n.natAbs + 2 * (j + 1) = r + 1 then
              ((q : ℂ) - 1) * (q : ℂ) ^ (((r - 1 : ℕ) : ℂ) / 2) * z ^ n else 0 := fun n hn => by
        rw [Finset.mem_Icc] at hn
        rw [horocycleTransform_def, Pi.single_eq_of_ne (by omega : n.natAbs ≠ r + 1), zero_add]
        split_ifs with hex
        · obtain ⟨j, hj⟩ := hex
          have hfun : (fun j' : ℕ ↦ (q : ℂ) ^ j' *
                (Pi.single (r + 1) (1 : ℂ) : ℕ → ℂ) (n.natAbs + 2 * (j' + 1))) =
              fun j' ↦ if j' = j then (q : ℂ) ^ j else 0 := by
            ext j'; split_ifs with hj'
            · subst hj'; simp [hj]
            · rw [Pi.single_eq_of_ne (by omega), mul_zero]
          have hpow : (q : ℂ) ^ j * (q : ℂ) ^ ((n.natAbs : ℂ) / 2) =
              (q : ℂ) ^ (((r - 1 : ℕ) : ℂ) / 2) := by
            rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hqC]; congr 1
            have hj_eq : (n.natAbs : ℂ) + 2 * ((j : ℂ) + 1) = (r : ℂ) + 1 := by exact_mod_cast hj
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; linear_combination hj_eq / 2
          rw [hfun, tsum_ite_eq]; linear_combination ((q : ℂ) - 1) * z ^ n * hpow
        · simp [show ∀ j' : ℕ, (q : ℂ) ^ j' * (Pi.single (r + 1) (1 : ℂ) : ℕ → ℂ)
            (n.natAbs + 2 * (j' + 1)) = 0 from fun j' => by
              rw [Pi.single_eq_of_ne (fun h => hex ⟨j', h⟩), mul_zero]]
      rw [Finset.sum_congr rfl hH_mid, ← horocycle_single_sum_cpow z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    have hcos_sum : (∑ k ∈ Finset.range r, z ^ ((r - 1 : ℤ) - 2 * (k : ℤ))) =
        ((∑ k ∈ Finset.range r,
          Real.cos ((((r - 1 : ℤ) : ℝ) - 2 * (k : ℝ)) * (lam * Real.log q)) : ℝ) : ℂ) := by
      let S : ℂ := ∑ k ∈ Finset.range r, z ^ ((r - 1 : ℤ) - 2 * (k : ℤ))
      have hrefl : S = ∑ k ∈ Finset.range r, z ^ (-((r - 1 : ℤ) - 2 * (k : ℤ))) := by
        dsimp [S]; rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk; congr 1
        rw [Nat.cast_sub (by omega : k ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        ring
      refine mul_left_cancel₀ (two_ne_zero' ℂ) ?_
      calc (2 : ℂ) * S = S + S := two_mul S
        _ = ∑ k ∈ Finset.range r, (z ^ ((r - 1 : ℤ) - 2 * (k : ℤ)) +
              z ^ (-((r - 1 : ℤ) - 2 * (k : ℤ)))) := by
            nth_rw 2 [hrefl]; rw [← Finset.sum_add_distrib]
        _ = 2 * ((∑ k ∈ Finset.range r, Real.cos
              ((((r - 1 : ℤ) : ℝ) - 2 * (k : ℝ)) * (lam * Real.log q)) : ℝ) : ℂ) := by
            rw [Finset.sum_congr rfl fun k _ => by
              simpa using cpow_q_I_mul_add_inv hq lam ((r - 1 : ℤ) - 2 * (k : ℤ))]
            push_cast; rw [← Finset.mul_sum]
    have hq_rpow : (((q : ℝ) ^ (-((r + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
        (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hq_pos.le]; push_cast; rfl
    have hpow0 : (q : ℂ) ^ r * (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) * (q : ℂ) =
        (q : ℂ) ^ (((r + 1 : ℕ) : ℂ) / 2) := by
      rw [← Complex.cpow_natCast]; conv_lhs => rhs; rw [← Complex.cpow_one (q : ℂ)]
      rw [← Complex.cpow_add _ _ hqC, ← Complex.cpow_add _ _ hqC]; congr 1; push_cast; ring
    have hend : z ^ ((r + 1 : ℕ) : ℤ) + z ^ (-((r + 1 : ℕ) : ℤ)) =
        ((2 * Real.cos (((r + 1 : ℕ) : ℝ) * (lam * Real.log q)) : ℝ) : ℂ) := by
      simpa using cpow_q_I_mul_add_inv hq lam (r + 1 : ℕ)
    rw [horocycleTransform_neg, hH_end, hmid_eq, hcos_sum, Int.natAbs_neg, Int.natAbs_natCast,
      Complex.ofReal_mul, hq_rpow]
    have hLHSC : (((q + 1 : ℕ) * q ^ r : ℕ) : ℂ) * ((q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) *
          (((q : ℝ) / ((q : ℝ) + 1) * (2 * Real.cos (((r + 1 : ℕ) : ℝ) * (lam * Real.log q))) +
            ((q : ℝ) - 1) / ((q : ℝ) + 1) * ∑ k ∈ Finset.range r,
              Real.cos ((((r - 1 : ℤ) : ℝ) - 2 * (k : ℝ)) * (lam * Real.log q)) : ℝ) : ℂ)) =
        ((q : ℂ) ^ r * (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2) * (q : ℂ)) *
            ((2 * Real.cos (((r + 1 : ℕ) : ℝ) * (lam * Real.log q)) : ℝ) : ℂ) +
          ((q : ℂ) - 1) * ((q : ℂ) ^ r * (q : ℂ) ^ (-((r + 1 : ℕ) : ℂ) / 2)) *
            ((∑ k ∈ Finset.range r,
              Real.cos ((((r - 1 : ℤ) : ℝ) - 2 * (k : ℝ)) * (lam * Real.log q)) : ℝ) : ℂ) := by
      push_cast; field_simp [hq1C]
    rw [hLHSC, hpow0, ← hend]
    cases r with
    | zero => simp; ring
    | succ m =>
      have hpow1 : (q : ℂ) ^ (m + 1) * (q : ℂ) ^ (-((m + 1 + 1 : ℕ) : ℂ) / 2) =
          (q : ℂ) ^ ((((m + 1 - 1 : ℕ) : ℂ) / 2)) := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hqC]; congr 1
        simp only [Nat.add_sub_cancel]; push_cast; ring
      rw [hpow1]; ring

private lemma sum_range_mul_single (f : ℕ → ℂ) (N a : ℕ) :
    (∑ m ∈ Finset.range N, f m * (Pi.single m (1 : ℂ) : ℕ → ℂ) a) =
      if a < N then f a else 0 := by
  split_ifs with ha
  · rw [Finset.sum_eq_single a (fun m _ hm => by rw [Pi.single_eq_of_ne hm.symm, mul_zero])
      (fun hnot => absurd (Finset.mem_range.mpr ha) hnot)]; simp
  · exact Finset.sum_eq_zero fun m hm => by
      rw [Finset.mem_range] at hm; rw [Pi.single_eq_of_ne (by omega), mul_zero]

private lemma sphericalTransform_sum_single (q : ℕ) (f : ℕ → ℂ) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalTransform q (fun m ↦ if m < N then f m else 0) z =
      ∑ m ∈ Finset.range N, f m * sphericalTransform q (Pi.single m (1 : ℂ)) z := by
  have hfin_f : ∀ m ≥ N, (if m < N then f m else 0) = 0 := fun m hm => by simp [not_lt.mpr hm]
  have hfin_s : ∀ m ∈ Finset.range N, ∀ k ≥ N, (Pi.single m (1 : ℂ) : ℕ → ℂ) k = 0 :=
    fun m hm k hk => Pi.single_eq_of_ne (by rw [Finset.mem_range] at hm; omega) _
  rw [sphericalTransform_eq_sum_vietaLucas q hfin_f hz]
  have hcongr : (∑ m ∈ Finset.range N, f m * sphericalTransform q (Pi.single m (1 : ℂ)) z) =
      ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, f m *
        (horocycleTransform q (Pi.single m (1 : ℂ)) (k : ℤ) * (q : ℂ) ^ ((k : ℂ) / 2) *
          (Polynomial.vietaLucas ℂ k).eval (z + z⁻¹)) :=
    Finset.sum_congr rfl fun m hm => by
      rw [sphericalTransform_eq_sum_vietaLucas q (hfin_s m hm) hz, Finset.mul_sum]
  rw [hcongr, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
  have hlin : horocycleTransform q (fun m ↦ if m < N then f m else 0) (k : ℤ) =
      ∑ m ∈ Finset.range N, f m * horocycleTransform q (Pi.single m (1 : ℂ)) (k : ℤ) := by
    have hts : ∀ (g : ℕ → ℂ), (∀ m ≥ N, g m = 0) →
        (∑' j : ℕ, (q : ℂ) ^ j * g (k + 2 * (j + 1))) =
          ∑ j ∈ Finset.range N, (q : ℂ) ^ j * g (k + 2 * (j + 1)) := fun g hg =>
      tsum_eq_sum fun j hj => by
        rw [Finset.mem_range, not_lt] at hj; rw [hg _ (by omega), mul_zero]
    simp_rw [horocycleTransform_def, Int.natAbs_natCast, hts _ hfin_f]
    have hrhs : (∑ m ∈ Finset.range N, f m * ((Pi.single m (1 : ℂ) : ℕ → ℂ) k +
          ((q : ℂ) - 1) * ∑' j : ℕ, (q : ℂ) ^ j *
            (Pi.single m (1 : ℂ) : ℕ → ℂ) (k + 2 * (j + 1)))) =
        ∑ m ∈ Finset.range N, (f m * (Pi.single m (1 : ℂ) : ℕ → ℂ) k +
          ((q : ℂ) - 1) * ∑ j ∈ Finset.range N,
            (q : ℂ) ^ j * (f m * (Pi.single m (1 : ℂ) : ℕ → ℂ) (k + 2 * (j + 1)))) :=
      Finset.sum_congr rfl fun m hm => by
        rw [hts _ (hfin_s m hm), mul_add]; congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrhs, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, sum_range_mul_single]
    simp_rw [← Finset.mul_sum, sum_range_mul_single]
  rw [hlin, Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring

/-- Bridge equating `SimpleGraph.sphericalTransform` of a radial finitely supported function on
a `(q + 1)`-regular tree with `sphericalTransform` (`Eq. \eqref{spherical}`). -/
theorem sphericalTransform_eq_simpleGraph_sphericalTransform {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {f : ℕ → ℂ} {g : V → ℂ}
    (hfin : ∃ N : ℕ, ∀ m ≥ N, f m = 0) (hg : ∀ x : V, g x = f (T.dist o x)) (lam : ℝ) :
    T.sphericalTransform q o g lam =
      sphericalTransform q f ((q : ℂ) ^ (Complex.I * (lam : ℂ))) := by
  classical
  obtain ⟨N, hN⟩ := hfin
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hq).ne'
  have hz : (q : ℂ) ^ (Complex.I * (lam : ℂ)) ≠ 0 :=
    (Complex.cpow_def_of_ne_zero hqC _).symm ▸ Complex.exp_ne_zero _
  rw [T.sphericalTransform_def, tsum_eq_sum (s := (Finset.range N).biUnion (hTree.levelFinset o))
    fun x hx => by
      have hge : N ≤ T.dist o x := by
        by_contra hlt; exact hx (Finset.mem_biUnion.mpr ⟨T.dist o x,
          Finset.mem_range.mpr (not_le.mp hlt), hTree.mem_levelFinset_iff.mpr rfl⟩)
      rw [hg x, hN _ hge, zero_mul]]
  rw [Finset.sum_biUnion fun m _ n _ hmn => Finset.disjoint_left.mpr fun x hxm hxn =>
    hmn ((hTree.mem_levelFinset_iff.mp hxm).symm.trans (hTree.mem_levelFinset_iff.mp hxn))]
  have hterm : ∀ m ∈ Finset.range N, (∑ x ∈ hTree.levelFinset o m,
        g x * (ProbabilityTheory.sphericalFun q lam (T.dist o x) : ℂ)) =
      f m * sphericalTransform q (Pi.single m (1 : ℂ)) ((q : ℂ) ^ (Complex.I * (lam : ℂ))) :=
    fun m _ => by
      rw [← sphericalTransform_single_eq_simpleGraph_single T hq hTree hReg o m lam, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [hg x, hTree.mem_levelFinset_iff.mp hx]
  rw [Finset.sum_congr rfl hterm, ← sphericalTransform_sum_single q f N hz,
    show (fun m : ℕ ↦ if m < N then f m else 0) = f from
      funext fun m => by split_ifs with hm <;> [rfl; exact (hN m (not_lt.mp hm)).symm]]

private lemma chebyshevContourCoeff_one_eq_circleIntegral (h : ℂ → ℂ) (r : ℕ) :
    chebyshevContourCoeff 1 h r =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) := by
  rw [chebyshevContourCoeff_def]; congr 1; simp only [circleIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr
    ((Set.toFinite ({0, Real.pi, 2 * Real.pi} : Set ℝ)).measure_zero volume)] with
    θ hθ_not hθ_mem
  rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ_mem
  have hne : 1 - circleMap 0 1 θ ^ 2 ≠ 0 := by
    intro hsq; have hpm := sq_eq_one_iff.mp (sub_eq_zero.mp hsq).symm
    have him : Real.sin θ = 0 := by
      rcases hpm with h1 | h1 <;>
        · rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I] at h1
          have him1 := congrArg Complex.im h1
          simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, Complex.one_im, Complex.neg_im, mul_zero, mul_one,
            zero_add, add_zero, neg_zero] using him1
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp him
    have hk1 : 0 < k := by
      by_contra h0; have : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h0
      nlinarith [Real.pi_pos, hθ_mem.1]
    have hk2 : k ≤ 2 := by
      by_contra h3; have : (3 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr (not_le.mp h3)
      nlinarith [Real.pi_pos, hθ_mem.2]
    interval_cases k <;> simp_all
  rw [Polynomial.serreParamInv_one, one_mul, div_self hne, mul_one]

/-- First inversion identity of **Theorem 5.5 (`thm:relation`)**:
$\mathrm{H} f(n) = a_{n,1}(h) q^{-n/2}$ for $n \ge 0$, without requiring analyticity off $S^1$. -/
theorem chebyshevContourCoeff_one_eq_horocycleTransform {q : ℕ} (hq : 1 ≤ q) {f : ℕ → ℂ}
    (hfin : ∃ N : ℕ, ∀ m ≥ N, f m = 0) {h : ℂ → ℂ}
    (hsph : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, h (joukowsky ξ) = sphericalTransform q f ξ)
    (n : ℕ) :
    horocycleTransform q f n = chebyshevContourCoeff 1 h n * (q : ℂ) ^ (-(n : ℂ) / 2) := by
  obtain ⟨N, hN⟩ := hfin; have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hq).ne'
  rw [chebyshevContourCoeff_one_eq_circleIntegral]
  have hcongr : (∮ ξ in C(0, 1), h (joukowsky ξ) * ξ ^ ((n : ℤ) - 1)) =
      ∮ ξ in C(0, 1), ∑ k ∈ Finset.Icc (-(max N n : ℤ)) (max N n : ℤ),
        (horocycleTransform q f k * (q : ℂ) ^ ((k.natAbs : ℂ) / 2)) *
          (ξ - 0) ^ (k + (n : ℤ) - 1) :=
    circleIntegral.integral_congr zero_le_one fun ξ hξ => by
      have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by
        rw [Metric.mem_sphere, dist_zero_right] at hξ; rw [hξ]; exact one_ne_zero)
      rw [hsph ξ hξ, sphericalTransform_def,
        tsum_eq_sum (s := Finset.Icc (-(max N n : ℤ)) (max N n : ℤ)) fun k hk => by
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
          rw [horocycleTransform_eq_zero_of_finite_support hN (by omega), zero_mul, zero_mul],
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by
        rw [sub_zero, mul_assoc, ← zpow_add₀ hξ0, add_sub_assoc]
  have hci_term : ∀ k ∈ Finset.Icc (-(max N n : ℤ)) (max N n : ℤ),
      CircleIntegrable (fun ξ : ℂ ↦ (horocycleTransform q f k *
        (q : ℂ) ^ ((k.natAbs : ℂ) / 2)) * (ξ - 0) ^ (k + (n : ℤ) - 1)) 0 1 := fun k _ =>
    (continuousOn_const.mul (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) _
      fun ξ hξ => Or.inl (by
        rw [Metric.mem_sphere, dist_zero_right] at hξ
        simpa [sub_zero] using norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)))).circleIntegrable
      zero_le_one
  rw [hcongr, circleIntegral.integral_fun_sum hci_term]
  have hsingle : (∑ k ∈ Finset.Icc (-(max N n : ℤ)) (max N n : ℤ),
        ∮ ξ in C(0, 1), (horocycleTransform q f k * (q : ℂ) ^ ((k.natAbs : ℂ) / 2)) *
          (ξ - 0) ^ (k + (n : ℤ) - 1)) =
      (2 * Real.pi * Complex.I) * (horocycleTransform q f n * (q : ℂ) ^ ((n : ℂ) / 2)) := by
    rw [Finset.sum_eq_single (-(n : ℤ)) (fun k _ hk => by
      rw [circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 1, mul_zero])
      (fun hnot => absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot),
      circleIntegral.integral_const_mul]
    simp only [show -(n : ℤ) + (n : ℤ) - 1 = (-1 : ℤ) by ring, zpow_neg_one,
      circleIntegral.integral_sub_center_inv 0 one_ne_zero, Int.natAbs_neg, Int.natAbs_natCast,
      horocycleTransform_neg]
    ring
  rw [hsingle, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul, mul_assoc,
    ← Complex.cpow_add _ _ hqC, show (n : ℂ) / 2 + -(n : ℂ) / 2 = 0 by ring, Complex.cpow_zero,
    mul_one]

/-- **Theorem 5.5 (`thm:relation`, `main.tex:768-802`)**: for a finitely supported radial function
`f` on a `(q + 1)`-regular tree (`1 ≤ q`) and `h` holomorphic on `joukowskyEllipse ρ` (`1 < ρ`)
satisfying `h (z + z⁻¹) = sphericalTransform q f z` on `|z| = 1`,
$$\mathrm{H} f(n) = a_{n,1}(h) q^{-n/2}, \qquad f(n) = a_{n,q}(h) q^{-n/2}.$$ -/
theorem chebyshevContourCoeff_eq_sphericalTransform {q : ℕ} (hq : 1 ≤ q) {f : ℕ → ℂ}
    (hfin : ∃ N : ℕ, ∀ m ≥ N, f m = 0) {ρ : ℝ} (hρ : 1 < ρ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ))
    (hsph : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, h (joukowsky ξ) = sphericalTransform q f ξ)
    (n : ℕ) :
    horocycleTransform q f n = chebyshevContourCoeff 1 h n * (q : ℂ) ^ (-(n : ℂ) / 2) ∧
      f n = chebyshevContourCoeff (q : ℕ∞) h n * (q : ℂ) ^ (-(n : ℂ) / 2) := by
  refine ⟨chebyshevContourCoeff_one_eq_horocycleTransform hq hfin hsph n, ?_⟩
  obtain ⟨N, hN⟩ := hfin; have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hq).ne'
  have ha1 : ∀ k : ℕ, chebyshevContourCoeff 1 h k =
      horocycleTransform q f k * (q : ℂ) ^ ((k : ℂ) / 2) := fun k => by
    rw [chebyshevContourCoeff_one_eq_horocycleTransform hq ⟨N, hN⟩ hsph k, mul_assoc,
      ← Complex.cpow_add _ _ hqC, show -(k : ℂ) / 2 + (k : ℂ) / 2 = 0 by ring, Complex.cpow_zero,
      mul_one]
  have hcint : CircleIntegrable (fun ξ ↦ h (joukowsky ξ)) 0 1 := by
    have hj_cont : ContinuousOn joukowsky (Metric.sphere (0 : ℂ) 1) := by
      rw [show joukowsky = fun ξ ↦ ξ + ξ⁻¹ from funext joukowsky_def]
      exact continuousOn_id.add (continuousOn_id.inv₀ fun ξ hξ => by
        rw [Metric.mem_sphere, dist_zero_right] at hξ
        exact norm_ne_zero_iff.mp (hξ ▸ one_ne_zero))
    exact (hh.continuousOn.comp hj_cont fun ξ hξ => by
      rw [← surjOn_joukowsky_annulus hρ]; rw [Metric.mem_sphere, dist_zero_right] at hξ
      exact Set.mem_image_of_mem _ ⟨hξ.symm ▸ inv_lt_one_of_one_lt₀ hρ,
        hξ.symm ▸ hρ⟩).circleIntegrable zero_le_one
  have ha_q : chebyshevContourCoeff (q : ℕ∞) h n =
      ∑ j ∈ Finset.range N, ((q : ℂ)⁻¹) ^ j * chebyshevContourCoeff ⊤ h (n + 2 * j) := by
    rw [← (hasSum_chebyshevContourCoeff_natCast (zero_lt_one.trans hρ) hρ.ne' hh hq n).tsum_eq]
    refine tsum_eq_sum fun j hj => ?_; rw [Finset.mem_range, not_lt] at hj
    rw [chebyshevContourCoeff_top_eq_sub hcint, ha1, ha1,
      horocycleTransform_eq_zero_of_finite_support hN (by simp; omega),
      horocycleTransform_eq_zero_of_finite_support hN (by simp; omega)]; simp
  have htel : (∑ j ∈ Finset.range N, ((q : ℂ)⁻¹) ^ j * chebyshevContourCoeff ⊤ h (n + 2 * j)) =
      (q : ℂ) ^ ((n : ℂ) / 2) * ∑ j ∈ Finset.range N, (f (n + 2 * j) - f (n + 2 * (j + 1))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [chebyshevContourCoeff_top_eq_sub hcint, ha1, ha1]
    have hpowj : ((q : ℂ)⁻¹) ^ j * (q : ℂ) ^ (((n + 2 * j : ℕ) : ℂ) / 2) =
        (q : ℂ) ^ ((n : ℂ) / 2) := by
      rw [inv_pow, ← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hqC]
      congr 1; push_cast; ring
    have hpowj1 : ((q : ℂ)⁻¹) ^ j * (q : ℂ) ^ (((n + 2 * j + 2 : ℕ) : ℂ) / 2) =
        (q : ℂ) ^ ((n : ℂ) / 2) * (q : ℂ) := by
      rw [inv_pow, ← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hqC]
      conv_rhs => rhs; rw [← Complex.cpow_one (q : ℂ)]
      rw [← Complex.cpow_add _ _ hqC]; congr 1; push_cast; ring
    have h2 := horocycleTransform_two_step (q := q) hN (n + 2 * j)
    rw [show (n + 2 * j + 2 : ℕ) = n + 2 * (j + 1) by omega] at h2 ⊢
    linear_combination (horocycleTransform q f (n + 2 * j : ℕ)) * hpowj -
      (horocycleTransform q f (n + 2 * (j + 1) : ℕ)) * hpowj1 + (q : ℂ) ^ ((n : ℂ) / 2) * h2
  rw [ha_q, htel, Finset.sum_range_sub' (fun j ↦ f (n + 2 * j)) N, hN (n + 2 * N) (by omega)]
  simp only [Nat.mul_zero, Nat.add_zero, sub_zero]
  rw [mul_right_comm, ← Complex.cpow_add _ _ hqC,
    show (n : ℂ) / 2 + -(n : ℂ) / 2 = 0 by ring, Complex.cpow_zero, one_mul]

/-- Polynomial specialization of **Theorem 5.5 (`thm:relation`)** for `h` given by the finite
Vieta–Lucas expansion of `sphericalTransform q f`. -/
theorem chebyshevContourCoeff_eq_sphericalTransform_poly {q : ℕ} (hq : 1 ≤ q) {f : ℕ → ℂ}
    {N : ℕ} (hfin : ∀ m ≥ N, f m = 0) (n : ℕ) :
    let h : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range N,
      horocycleTransform q f k * (q : ℂ) ^ ((k : ℂ) / 2) * (Polynomial.vietaLucas ℂ k).eval w
    horocycleTransform q f n = chebyshevContourCoeff 1 h n * (q : ℂ) ^ (-(n : ℂ) / 2) ∧
      f n = chebyshevContourCoeff (q : ℕ∞) h n * (q : ℂ) ^ (-(n : ℂ) / 2) := by
  intro h; refine chebyshevContourCoeff_eq_sphericalTransform hq ⟨N, hfin⟩ (ρ := 2) one_lt_two ?_
    (fun ξ hξ => ?_) n
  · fun_prop
  · have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by
      rw [Metric.mem_sphere, dist_zero_right] at hξ; rw [hξ]; exact one_ne_zero)
    dsimp only [h]; rw [joukowsky_def, sphericalTransform_eq_sum_vietaLucas q hfin hξ0]

/-- **Theorem 5.5 (`thm:relation`)** bridged directly to `SimpleGraph.sphericalTransform` on a
`(q + 1)`-regular simple-graph tree `T` (`2 ≤ q`). -/
theorem chebyshevContourCoeff_eq_simpleGraph_sphericalTransform {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {f : ℕ → ℂ} {g : V → ℂ}
    (hfin : ∃ N : ℕ, ∀ m ≥ N, f m = 0) (hg : ∀ x : V, g x = f (T.dist o x))
    {ρ : ℝ} (hρ : 1 < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (joukowskyEllipse ρ))
    (hmatch : ∀ lam : ℝ,
      h ((q : ℂ) ^ (Complex.I * (lam : ℂ)) + (q : ℂ) ^ (-Complex.I * (lam : ℂ))) =
        T.sphericalTransform q o g lam)
    (n : ℕ) :
    horocycleTransform q f n = chebyshevContourCoeff 1 h n * (q : ℂ) ^ (-(n : ℂ) / 2) ∧
      f n = chebyshevContourCoeff (q : ℕ∞) h n * (q : ℂ) ^ (-(n : ℂ) / 2) := by
  have hsph : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, h (joukowsky ξ) = sphericalTransform q f ξ := by
    intro ξ hξ; rw [Metric.mem_sphere, dist_zero_right] at hξ
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff ξ).mp hξ
    have hlog_ne : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < q).ne'
    let lam : ℝ := θ / Real.log q
    have hcpow : (q : ℂ) ^ (Complex.I * (lam : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hqC]; congr 1; dsimp [lam]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ q),
        ← mul_assoc, mul_comm _ Complex.I, mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hlog_ne, mul_comm]
    have hinv : (q : ℂ) ^ (-Complex.I * (lam : ℂ)) = ((q : ℂ) ^ (Complex.I * (lam : ℂ)))⁻¹ := by
      rw [← Complex.cpow_neg]; congr 1; ring
    have hbridge := sphericalTransform_eq_simpleGraph_sphericalTransform T (by omega) hTree hReg o
      hfin hg lam
    rw [joukowsky_def, ← hcpow, ← hinv, hmatch lam, ← hbridge]
  exact chebyshevContourCoeff_eq_sphericalTransform (by omega) hfin hρ hh hsph n

end SphericalTransform

/-! ### 5. Theorem 5.6: Unitary Equivalence and Printed-Prefactor Erratum -/

section UnitaryEquivalence

private lemma ae_mem_Icc_kestenMcKayMeasure {q : ℝ} (hq : 1 ≤ q) :
    ∀ᵐ x ∂kestenMcKayMeasure q, x ∈ Set.Icc (-2 : ℝ) 2 := by
  have : IsProbabilityMeasure (kestenMcKayMeasure q) := isProbabilityMeasure_kestenMcKayMeasure hq
  rw [ae_iff, ← Set.compl_def, kestenMcKayMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  exact setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => by
    simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx]

private lemma memLp_eval_complex_kestenMcKayMeasure {q : ℝ} (hq : 1 ≤ q) (P : ℝ[X]) :
    MemLp (fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ)) 2 (kestenMcKayMeasure q) := by
  have : IsProbabilityMeasure (kestenMcKayMeasure q) := isProbabilityMeasure_kestenMcKayMeasure hq
  have hf_cont : Continuous (fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ)) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  refine MemLp.of_bound hf_cont.aestronglyMeasurable M ?_
  filter_upwards [ae_mem_Icc_kestenMcKayMeasure hq] with x hx; exact hM x hx

/-- The $r$-th Serre–Chebyshev polynomial $X_{r,q}$ viewed in
$L^2(\mathbb{R}, \mu_q; \mathbb{C})$. -/
noncomputable def serreChebyshevComplexLp (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    MeasureTheory.Lp ℂ 2 (kestenMcKayMeasure (q : ℝ)) :=
  (memLp_eval_complex_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
    (Polynomial.serreChebyshev ℝ (q : ℕ∞) r)).toLp _

/-- Almost-everywhere representative of `serreChebyshevComplexLp`. -/
theorem coeFn_serreChebyshevComplexLp (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    (serreChebyshevComplexLp q hq r : ℝ → ℂ) =ᵐ[kestenMcKayMeasure (q : ℝ)]
      fun x : ℝ ↦ (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ) := by
  unfold serreChebyshevComplexLp
  exact MemLp.coeFn_toLp (memLp_eval_complex_kestenMcKayMeasure
    (Nat.one_le_cast.mpr hq) (Polynomial.serreChebyshev ℝ (q : ℕ∞) r))

/-- Orthogonality of `serreChebyshevComplexLp` in $L^2(\mathbb{R}, \mu_q; \mathbb{C})$. -/
theorem inner_serreChebyshevComplexLp {q : ℕ} (hq : 1 ≤ q) (r₁ r₂ : ℕ) :
    inner ℂ (serreChebyshevComplexLp q hq r₁) (serreChebyshevComplexLp q hq r₂) =
      if r₂ ≠ r₁ then 0 else if r₁ = 0 then 1 else 1 + (q : ℂ)⁻¹ := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x : ℝ ↦ inner ℂ ((serreChebyshevComplexLp q hq r₁ : ℝ → ℂ) x)
        ((serreChebyshevComplexLp q hq r₂ : ℝ → ℂ) x)) =ᵐ[kestenMcKayMeasure (q : ℝ)]
      fun x : ℝ ↦ (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r₁).eval x *
        (Polynomial.serreChebyshev ℝ (q : ℕ∞) r₂).eval x : ℝ) : ℂ) := by
    filter_upwards [coeFn_serreChebyshevComplexLp q hq r₁,
      coeFn_serreChebyshevComplexLp q hq r₂] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal,
    integral_serreChebyshev_mul_kestenMcKayMeasure hq r₁ r₂]
  split_ifs <;> simp

private noncomputable def kestenMcKayNormFactor (q r : ℕ) : ℝ :=
  if r = 0 then 1 else Real.sqrt (1 + (q : ℝ)⁻¹)

private lemma kestenMcKayNormFactor_pos {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    0 < kestenMcKayNormFactor q r := by
  unfold kestenMcKayNormFactor; split_ifs
  · exact zero_lt_one
  · refine Real.sqrt_pos.mpr ?_; have : (0 : ℝ) < q := Nat.cast_pos.mpr hq; positivity

private noncomputable def kestenMcKayComplexVec (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    MeasureTheory.Lp ℂ 2 (kestenMcKayMeasure (q : ℝ)) :=
  (((kestenMcKayNormFactor q r)⁻¹ : ℝ) : ℂ) • serreChebyshevComplexLp q hq r

private lemma orthonormal_kestenMcKayComplexVec (q : ℕ) (hq : 1 ≤ q) :
    Orthonormal ℂ (kestenMcKayComplexVec q hq) := by
  rw [orthonormal_iff_ite]; intro r₁ r₂; unfold kestenMcKayComplexVec
  rw [inner_smul_left, inner_smul_right, inner_serreChebyshevComplexLp hq r₁ r₂,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  by_cases h12 : r₁ = r₂
  · subst h12; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hr : r₁ = 0
    · subst hr; simp [kestenMcKayNormFactor]
    · have hpos : (0 : ℝ) < 1 + (q : ℝ)⁻¹ := by
        have : (0 : ℝ) < q := Nat.cast_pos.mpr hq; positivity
      simp only [hr, ↓reduceIte, kestenMcKayNormFactor]
      have hreal : (Real.sqrt (1 + (q : ℝ)⁻¹))⁻¹ * (Real.sqrt (1 + (q : ℝ)⁻¹))⁻¹ *
          (1 + (q : ℝ)⁻¹) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      calc (((Real.sqrt (1 + (q : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (1 + (q : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) * (1 + (q : ℂ)⁻¹))
          = (((Real.sqrt (1 + (q : ℝ)⁻¹))⁻¹ * (Real.sqrt (1 + (q : ℝ)⁻¹))⁻¹ *
              (1 + (q : ℝ)⁻¹) : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by exact_mod_cast hreal
  · simp [h12, Ne.symm h12]

private noncomputable def polyToComplexLp (q : ℝ) (hq : 1 ≤ q) :
    ℝ[X] →ₗ[ℝ] MeasureTheory.Lp ℂ 2 (kestenMcKayMeasure q) where
  toFun P := (memLp_eval_complex_kestenMcKayMeasure hq P).toLp _
  map_add' P Q := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_eval_complex_kestenMcKayMeasure hq (P + Q)),
      MemLp.coeFn_toLp (memLp_eval_complex_kestenMcKayMeasure hq P),
      MemLp.coeFn_toLp (memLp_eval_complex_kestenMcKayMeasure hq Q),
      Lp.coeFn_add ((memLp_eval_complex_kestenMcKayMeasure hq P).toLp _)
        ((memLp_eval_complex_kestenMcKayMeasure hq Q).toLp _)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]; simp
  map_smul' c P := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_eval_complex_kestenMcKayMeasure hq (c • P)),
      MemLp.coeFn_toLp (memLp_eval_complex_kestenMcKayMeasure hq P),
      Lp.coeFn_smul c ((memLp_eval_complex_kestenMcKayMeasure hq P).toLp _)] with x h1 h2 h3
    simp only [RingHom.id_apply, eval_smul, smul_eq_mul] at h1 ⊢
    rw [h1, h3, Pi.smul_apply, h2, Complex.real_smul]; push_cast; rfl

private lemma dense_span_kestenMcKayComplexVec (q : ℕ) (hq : 1 ≤ q) :
    Dense (Submodule.span ℂ (Set.range (kestenMcKayComplexVec q hq)) :
      Set (MeasureTheory.Lp ℂ 2 (kestenMcKayMeasure (q : ℝ)))) := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hqR
  let K := Submodule.span ℂ (Set.range (kestenMcKayComplexVec q hq))
  have hserre_mem : ∀ r : ℕ, polyToComplexLp (q : ℝ) hqR
      (Polynomial.serreChebyshev ℝ (q : ℕ∞) r) ∈ K := fun r => by
    have heq : polyToComplexLp (q : ℝ) hqR (Polynomial.serreChebyshev ℝ (q : ℕ∞) r) =
        ((kestenMcKayNormFactor q r : ℝ) : ℂ) • kestenMcKayComplexVec q hq r := by
      unfold kestenMcKayComplexVec
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (kestenMcKayNormFactor_pos hq r).ne',
        Complex.ofReal_one, one_smul]; rfl
    rw [heq]; exact K.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
  have hpoly_real : ∀ P : ℝ[X], polyToComplexLp (q : ℝ) hqR P ∈ K := fun P => by
    rw [Polynomial.eq_sum_serreChebyshev ℝ (q : ℕ∞) P, map_sum]
    refine K.sum_mem fun r _ => ?_
    rw [← smul_eq_C_mul, map_smul,
      ← algebraMap_smul ℂ ((Polynomial.serreChebyshevBasis ℝ (q : ℕ∞)).repr P r)]
    exact K.smul_mem _ (hserre_mem r)
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp
    (BoundedContinuousFunction.toLp_denseRange ℂ (kestenMcKayMeasure (q : ℝ)) (p := 2) ℂ
      (by norm_num)) f (ε / 2) (half_pos hε)
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-2) 2 (fun x ↦ (g x).re)
    (by fun_prop) (ε / 4) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (-2) 2 (fun x ↦ (g x).im)
    (by fun_prop) (ε / 4) (by positivity)
  let pElem := polyToComplexLp (q : ℝ) hqR P + Complex.I • polyToComplexLp (q : ℝ) hqR Q
  refine ⟨pElem, ?_, K.add_mem (hpoly_real P) (K.smul_mem _ (hpoly_real Q))⟩
  have hp_dist : dist pElem (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure (q : ℝ)) ℂ g) ≤
      ε / 2 := by
    rw [dist_eq_norm]
    have hae : ∀ᵐ x ∂kestenMcKayMeasure (q : ℝ),
        ‖(pElem - BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure (q : ℝ)) ℂ g) x‖ ≤
          ε / 2 := by
      filter_upwards [ae_mem_Icc_kestenMcKayMeasure hqR,
        MemLp.coeFn_toLp (memLp_eval_complex_kestenMcKayMeasure hqR P),
        MemLp.coeFn_toLp (memLp_eval_complex_kestenMcKayMeasure hqR Q),
        BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := kestenMcKayMeasure (q : ℝ))
          (𝕜 := ℂ) g,
        Lp.coeFn_sub pElem _, Lp.coeFn_add (polyToComplexLp (q : ℝ) hqR P) _,
        Lp.coeFn_smul Complex.I (polyToComplexLp (q : ℝ) hqR Q)]
        with x hx hPlp hQlp hglp hsub hadd hsmul
      rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply]
      change ‖((polyToComplexLp (q : ℝ) hqR P : ℝ → ℂ) x +
          Complex.I • (polyToComplexLp (q : ℝ) hqR Q : ℝ → ℂ) x) -
        (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure (q : ℝ)) ℂ g : ℝ → ℂ) x‖ ≤ ε / 2
      dsimp only [polyToComplexLp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hPlp, hQlp, hglp]
      rw [show (((P.eval x : ℝ) : ℂ) + Complex.I • ((Q.eval x : ℝ) : ℂ)) - g x =
          (((P.eval x - (g x).re : ℝ) : ℂ)) + Complex.I * (((Q.eval x - (g x).im : ℝ) : ℂ))
        from Complex.ext (by simp) (by simp)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [(hP x hx).le, (hQ x hx).le]
    simpa [MeasureTheory.measureUnivNNReal] using
      MeasureTheory.Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ε / 2) hae
  rw [Metric.mem_ball]; rw [dist_comm f] at hg
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hp_dist hg).trans_eq (add_halves ε))

/-- Orthonormal Hilbert basis of $L^2(\mathbb{R}, \mu_q; \mathbb{C})$ formed by normalized
Serre–Chebyshev polynomials. -/
noncomputable def kestenMcKayComplexBasis (q : ℕ) (hq : 1 ≤ q) :
    HilbertBasis ℕ ℂ (MeasureTheory.Lp ℂ 2 (kestenMcKayMeasure (q : ℝ))) :=
  HilbertBasis.mk (orthonormal_kestenMcKayComplexVec q hq)
    (le_of_eq (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dense_span_kestenMcKayComplexVec q hq)).symm)

private noncomputable def radialBasisVec (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (o : Γ.V) (r : ℕ) : l2Radial Γ o :=
  (((Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ : ℝ) : ℂ) • radialIndicator Γ hTree hReg o r

private lemma orthonormal_radialBasisVec (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) :
    Orthonormal ℂ (radialBasisVec Γ hTree hReg o) := by
  rw [orthonormal_iff_ite]; intro r₁ r₂; unfold radialBasisVec
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  by_cases h12 : r₁ = r₂
  · subst h12; simp only [↓reduceIte]
    have hpos := ncard_sphere_pos hTree hReg hq o r₁
    have hself : inner ℂ (radialIndicator Γ hTree hReg o r₁)
        (radialIndicator Γ hTree hReg o r₁) = ((sphere Γ o r₁).ncard : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast; rw [norm_sq_radialIndicator]; push_cast; rfl
    rw [hself]
    have hreal : (Real.sqrt ((sphere Γ o r₁).ncard : ℝ))⁻¹ *
        ((Real.sqrt ((sphere Γ o r₁).ncard : ℝ))⁻¹ * ((sphere Γ o r₁).ncard : ℝ)) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    exact_mod_cast hreal
  · simp [h12, inner_radialIndicator_eq_zero_of_ne Γ hTree hReg o h12]

/-- Orthonormal Hilbert basis of $\ell^2_S(\Gamma, o)$ formed by normalized radial sphere
indicators. -/
noncomputable def radialBasis (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) : HilbertBasis ℕ ℂ (l2Radial Γ o) :=
  have : CompleteSpace (l2Radial Γ o) := completeSpace_l2Radial Γ o
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_radialBasisVec Γ hTree hReg hq o) (by
    rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
    have hval : ∀ r : ℕ, radialVal Γ o f.1 r = 0 := fun r => by
      have h0 : inner ℂ (radialBasisVec Γ hTree hReg o r) f = 0 :=
        (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨r, rfl⟩)
      have hpos := ncard_sphere_pos hTree hReg hq o r
      have hne_s : (((Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
      have hne_c : ((sphere Γ o r).ncard : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      unfold radialBasisVec at h0
      rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        inner_radialIndicator_l2Radial] at h0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne_s)).resolve_left hne_c
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [l2Radial_norm_sq_eq_tsum_sphere Γ hTree hReg o f]; simp [hval])))

/-- **Theorem 5.6 (`main.tex:806-809`, corrected prefactor)**: unitary equivalence
$$\Phi : \ell^2_S(\Gamma, o) \xrightarrow{\;\simeq_{\ell i}\;} L^2(\mathbb{R}, \mu_q)$$
sending $\mathbf{1}_{S_r(o)}$ to $q^{r/2} X_{r,q}$ for every $r \in \mathbb{N}$ (with prefactor
$1$ rather than the printed $(1 + q^{-1})^{-1}$ on $r \ge 1$). -/
noncomputable def l2RadialToKestenMcKayLpEquiv (Γ : SerreGraph) {q : ℕ}
    (hTree : Γ.IsTree) (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) :
    l2Radial Γ o ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (kestenMcKayMeasure (q : ℝ)) :=
  (radialBasis Γ hTree hReg hq o).repr.trans (kestenMcKayComplexBasis q hq).repr.symm

private lemma radialBasis_apply (Γ : SerreGraph) {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) (r : ℕ) :
    radialBasis Γ hTree hReg hq o r = radialBasisVec Γ hTree hReg o r := by
  have := completeSpace_l2Radial Γ o
  unfold radialBasis; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma kestenMcKayComplexBasis_apply (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    kestenMcKayComplexBasis q hq r = kestenMcKayComplexVec q hq r := by
  unfold kestenMcKayComplexBasis; rw [HilbertBasis.coe_mk]

/-- Action of `l2RadialToKestenMcKayLpEquiv` on the radial sphere indicator
$\mathbf{1}_{S_r(o)}$: $\Phi(\mathbf{1}_{S_r(o)}) = q^{r/2} X_{r,q}$. -/
theorem l2RadialToKestenMcKayLpEquiv_apply_radialIndicator (Γ : SerreGraph) {q : ℕ}
    (hTree : Γ.IsTree) (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) (r : ℕ) :
    l2RadialToKestenMcKayLpEquiv Γ hTree hReg hq o (radialIndicator Γ hTree hReg o r) =
      (((q : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) • serreChebyshevComplexLp q hq r := by
  have hpos := ncard_sphere_pos hTree hReg hq o r
  have hind : radialIndicator Γ hTree hReg o r =
      ((Real.sqrt ((sphere Γ o r).ncard : ℝ) : ℝ) : ℂ) • radialBasis Γ hTree hReg hq o r := by
    rw [radialBasis_apply]; unfold radialBasisVec
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne',
      Complex.ofReal_one, one_smul]
  have hscale : Real.sqrt ((sphere Γ o r).ncard : ℝ) * (kestenMcKayNormFactor q r)⁻¹ =
      (q : ℝ) ^ ((r : ℝ) / 2) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    cases r with
    | zero => rw [ncard_sphere_of_isTree hTree hReg o 0]; simp [kestenMcKayNormFactor]
    | succ m =>
      rw [ncard_sphere_of_isTree hTree hReg o (m + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        kestenMcKayNormFactor]
      have hcard_eq : (((q + 1) * q ^ m : ℕ) : ℝ) = (1 + (q : ℝ)⁻¹) * (q : ℝ) ^ (m + 1) := by
        push_cast; rw [pow_succ]; field_simp [hq_pos.ne']
      have hsqrt_pow : Real.sqrt ((q : ℝ) ^ (m + 1)) = (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
      rw [hcard_eq, Real.sqrt_mul (by positivity), mul_right_comm,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul, hsqrt_pow]
  unfold l2RadialToKestenMcKayLpEquiv
  rw [hind, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_smul, HilbertBasis.repr_self,
    ← (kestenMcKayComplexBasis q hq).repr_self r, LinearIsometryEquiv.symm_apply_apply,
    kestenMcKayComplexBasis_apply]
  unfold kestenMcKayComplexVec; rw [smul_smul, ← Complex.ofReal_mul, hscale]

/-- Series expansion of `l2RadialToKestenMcKayLpEquiv` on an arbitrary radial function
`f ∈ l2Radial Γ o`: $\Phi(f) = f(0) X_{0,q} + \sum_{r=1}^\infty f(r) q^{r/2} X_{r,q}$. -/
theorem l2RadialToKestenMcKayLpEquiv_hasSum (Γ : SerreGraph) {q : ℕ}
    (hTree : Γ.IsTree) (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V)
    (f : l2Radial Γ o) :
    HasSum (fun r : ℕ ↦ (radialVal Γ o f.1 r * (((q : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)) •
        serreChebyshevComplexLp q hq r)
      (l2RadialToKestenMcKayLpEquiv Γ hTree hReg hq o f) := by
  have hrep := (radialBasis Γ hTree hReg hq o).hasSum_repr f
  have hmap := (l2RadialToKestenMcKayLpEquiv Γ hTree hReg hq o).toContinuousLinearEquiv
    |>.toContinuousLinearMap.hasSum hrep
  refine hmap.congr_fun fun r => ?_
  have hpos := ncard_sphere_pos hTree hReg hq o r
  have hcoeff : ((radialBasis Γ hTree hReg hq o).repr f) r =
      (((Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ : ℝ) : ℂ) *
        ((sphere Γ o r).ncard : ℂ) * radialVal Γ o f.1 r := by
    rw [HilbertBasis.repr_apply_apply, radialBasis_apply]; unfold radialBasisVec
    rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      inner_radialIndicator_l2Radial, mul_assoc]
  have hbasis_img :
      l2RadialToKestenMcKayLpEquiv Γ hTree hReg hq o (radialBasis Γ hTree hReg hq o r) =
      (((Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ : ℝ) : ℂ) •
        ((((q : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) • serreChebyshevComplexLp q hq r) := by
    rw [radialBasis_apply]; unfold radialBasisVec
    rw [LinearIsometryEquiv.map_smul, l2RadialToKestenMcKayLpEquiv_apply_radialIndicator]
  have hcancel : (Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ *
      (Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ * ((sphere Γ o r).ncard : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  dsimp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [LinearIsometryEquiv.map_smul, hcoeff, hbasis_img, smul_smul, smul_smul]; congr 1; symm
  calc (((Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ : ℝ) : ℂ) * ((sphere Γ o r).ncard : ℂ) *
        radialVal Γ o f.1 r * (((Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ : ℝ) : ℂ) *
        (((q : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)
      = ((((Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ *
          (Real.sqrt ((sphere Γ o r).ncard : ℝ))⁻¹ * ((sphere Γ o r).ncard : ℝ) : ℝ) : ℂ)) *
          (radialVal Γ o f.1 r * (((q : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)) := by push_cast; ring
    _ = radialVal Γ o f.1 r * (((q : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) := by
        rw [hcancel, Complex.ofReal_one, one_mul]

/-- Counterexample refuting the printed prefactor $(1 + q^{-1})^{-1}$ in Theorem 5.6
(`main.tex:807`): on the cubic tree (`q = 2`) with $f = \mathbf{1}_{S_1(o)}$,
$\|f\|_{\ell^2}^2 = 3 \neq \frac{4}{3} = \|(1 + 2^{-1})^{-1} \cdot 2^{1/2} X_{1,2}\|_{L^2}^2$. -/
theorem theorem56_printed_prefactor_false :
    let Γ := (SimpleGraph.regularTreeGraph (2 + 1)).toSerreGraph
    let o : Γ.V := SimpleGraph.regularTreeRoot (2 + 1)
    let hTree := regularTree_toSerreGraph_isTree 2
    let hReg := regularTree_toSerreGraph_isRegular 2
    let f := radialIndicator Γ hTree hReg o 1
    let printedRHS : MeasureTheory.Lp ℂ 2 (kestenMcKayMeasure (2 : ℝ)) :=
      ((1 + (2 : ℂ)⁻¹)⁻¹ : ℂ) •
        ((((2 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • serreChebyshevComplexLp 2 (by decide) 1)
    ‖f‖ ^ 2 = 3 ∧ ‖printedRHS‖ ^ 2 = 4 / 3 ∧ ‖f‖ ≠ ‖printedRHS‖ := by
  intro Γ o hTree hReg f printedRHS
  have hf_sq : ‖f‖ ^ 2 = 3 := by
    dsimp only [f]; rw [norm_sq_radialIndicator, ncard_sphere_of_isTree hTree hReg o 1]; norm_num
  have hx_sq : ‖serreChebyshevComplexLp 2 (by decide) 1‖ ^ 2 = 3 / 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_serreChebyshevComplexLp (q := 2) (by decide) 1 1]
    norm_num
  have hrhs_sq : ‖printedRHS‖ ^ 2 = 4 / 3 := by
    have hrhs_eq : printedRHS = (((1 + (2 : ℂ)⁻¹)⁻¹ *
        (((2 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) : ℂ) • serreChebyshevComplexLp 2 (by decide) 1 :=
      smul_smul _ _ _
    rw [hrhs_eq, @norm_smul ℂ _, mul_pow, norm_mul, mul_pow, hx_sq]
    have h1 : ‖(1 + (2 : ℂ)⁻¹)⁻¹‖ ^ 2 = (4 / 9 : ℝ) := by
      rw [show (1 + (2 : ℂ)⁻¹)⁻¹ = ((2 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs]; norm_num
    have h2 : ‖(((2 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; norm_num
    rw [h1, h2]; norm_num
  refine ⟨hf_sq, hrhs_sq, fun heq => ?_⟩
  have hsq : ‖f‖ ^ 2 = ‖printedRHS‖ ^ 2 := congrArg (· ^ 2) heq
  linarith

end UnitaryEquivalence

end Papers.arxiv_2406_17505
