module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.SeparatedMap

/-!
# Local Branching Degree, Star Neighborhoods, and Locally Injective Plane Paths

Formalizes the local homeomorphism invariant `HasLocalDegree` (number of connected components of
small punctured neighborhoods), degree calculations for $\mathbb{R}$, open intervals, Euclidean
circles, line segments, and $d$-stars, and locally injective curves with `eVariationOn` Euclidean
arc length supporting `ex:ApplicationToTop` (`main.tex` L1755–1772, `arXiv:2402.18323v1`).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2402_18323

/-- Local branching degree `d`: arbitrarily small open preconnected neighborhoods `U` of `x` have
punctured set `U \ {x}` with `d` connected components. -/
def HasLocalDegree (X : Type*) [TopologicalSpace X] (x : X) (d : ℕ) : Prop :=
  ∀ W ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧ U ⊆ W ∧
    Nonempty (ConnectedComponents ↥(U \ {x}) ≃ Fin d)

theorem hasLocalDegree_iff (X : Type*) [TopologicalSpace X] (x : X) (d : ℕ) :
    HasLocalDegree X x d ↔
      ∀ W ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧ U ⊆ W ∧
        Nonempty (ConnectedComponents ↥(U \ {x}) ≃ Fin d) :=
  Iff.rfl

private noncomputable def homeomorphCC {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) : ConnectedComponents α ≃ ConnectedComponents β :=
  (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y ↦ by
    have hp : e ⁻¹' {y} = {e.symm y} := by ext z; simp [e.eq_symm_apply]
    rw [hp]; exact isConnected_singleton).toEquiv

private lemma mem_image_of_eq {α β : Type*} {f : α → β} {U : Set α} {V : Set β}
    (hUV : f '' U = V) {y : β} (hy : y ∈ V) : ∃ x ∈ U, f x = y := (hUV ▸ hy : y ∈ f '' U)

private noncomputable def isOpenEmbeddingPuncturedHomeo {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) {U : Set X} {V : Set Y}
    {x : X} (hUV : f '' U = V) : ↥(U \ {x}) ≃ₜ ↥(V \ {f x}) where
  toFun z := ⟨f z.1, hUV ▸ ⟨z.1, z.2.1, rfl⟩, fun h ↦ z.2.2 (hf.injective h)⟩
  invFun w :=
    let h := mem_image_of_eq hUV w.2.1
    ⟨h.choose, h.choose_spec.1,
      fun hx ↦ w.2.2 (by rw [← h.choose_spec.2, Set.mem_singleton_iff.1 hx]; rfl)⟩
  left_inv z := Subtype.ext (hf.injective
    (mem_image_of_eq hUV (hUV ▸ (⟨z.1, z.2.1, rfl⟩ : f z.1 ∈ f '' U))).choose_spec.2)
  right_inv w := Subtype.ext (mem_image_of_eq hUV w.2.1).choose_spec.2
  continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hf.isInducing.continuous_iff.2 <| by
    have hcomp : f ∘ (fun w : ↥(V \ {f x}) ↦ (mem_image_of_eq hUV w.2.1).choose) =
        Subtype.val := funext fun w ↦ (mem_image_of_eq hUV w.2.1).choose_spec.2
    rw [hcomp]; exact continuous_subtype_val).subtype_mk _

private lemma hasLocalDegree_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) (x : X) (d : ℕ) :
    HasLocalDegree Y (f x) d ↔ HasLocalDegree X x d := by
  constructor
  · intro hy W hW
    obtain ⟨V, hVo, hVp, hfxV, hVW, ⟨eV⟩⟩ := hy (f '' W) (hf.isOpenMap.image_mem_nhds hW)
    have himg : f '' (f ⁻¹' V) = V := Set.image_preimage_eq_iff.2 fun y hy ↦
      let ⟨z, _, hz⟩ := hVW hy; ⟨z, hz⟩
    refine ⟨f ⁻¹' V, hVo.preimage hf.continuous,
      (hf.isInducing.isPreconnected_image (s := f ⁻¹' V)).1 (by rw [himg]; exact hVp), hfxV,
      fun z hz ↦ let ⟨w, hw, hweq⟩ := hVW hz; hf.injective hweq ▸ hw,
      ⟨(homeomorphCC (isOpenEmbeddingPuncturedHomeo hf himg)).trans eV⟩⟩
  · intro hx W hW
    obtain ⟨U, hUo, hUp, hxU, hUW, ⟨eU⟩⟩ :=
      hx (f ⁻¹' W) (hf.continuous.continuousAt.preimage_mem_nhds hW)
    exact ⟨f '' U, hf.isOpenMap U hUo, hUp.image f hf.continuous.continuousOn, ⟨x, hxU, rfl⟩,
      Set.image_subset_iff.2 hUW,
      ⟨(homeomorphCC (isOpenEmbeddingPuncturedHomeo hf rfl)).symm.trans eU⟩⟩

/-- `HasLocalDegree` is invariant under local homeomorphisms (in particular, covering maps). -/
theorem HasLocalDegree.iff_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) (x : X) (d : ℕ) :
    HasLocalDegree Y (f x) d ↔ HasLocalDegree X x d := by
  let φ := hf.localInverseAt x
  have h1 := hasLocalDegree_of_isOpenEmbedding φ.open_source.isOpenEmbedding_subtypeVal
    ⟨f x, hf.apply_self_mem_localInverseAt_source⟩ d
  have h2 := hasLocalDegree_of_isOpenEmbedding φ.toHomeomorphSourceTarget.isOpenEmbedding
    ⟨f x, hf.apply_self_mem_localInverseAt_source⟩ d
  have h3 := hasLocalDegree_of_isOpenEmbedding φ.open_target.isOpenEmbedding_subtypeVal
    ⟨x, hf.self_mem_localInverseAt_target⟩ d
  have hpt : φ.toHomeomorphSourceTarget ⟨f x, hf.apply_self_mem_localInverseAt_source⟩ =
      ⟨x, hf.self_mem_localInverseAt_target⟩ := Subtype.ext hf.localInverseAt_apply_self
  rw [hpt] at h2; exact h1.trans (h2.symm.trans h3.symm)

private lemma hasLocalDegree_of_open_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {U : Set X} (hU : IsOpen U) (e : ↥U ≃ₜ Y) (x : ↥U) (d : ℕ) :
    HasLocalDegree X x.1 d ↔ HasLocalDegree Y (e x) d :=
  (hasLocalDegree_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal x d).trans
    (hasLocalDegree_of_isOpenEmbedding e.isOpenEmbedding x d).symm

/-- Canonical $d$-star subset in $\mathbb{R}^d$ formed by the nonnegative coordinate axes. -/
@[expose] def StarVec (d : ℕ) : Set (Fin d → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j}
/-- Origin vertex of the canonical $d$-star `StarVec d`. -/
@[expose] def starOrigin (d : ℕ) : ↥(StarVec d) := ⟨0, fun _ ↦ le_rfl, fun _ _ h ↦ (h rfl).elim⟩
@[simp] theorem starOrigin_apply (d : ℕ) (i : Fin d) : (starOrigin d).1 i = 0 := by rfl

private def starUnit (d : ℕ) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) : ↥(StarVec d) :=
  ⟨fun j ↦ if j = i then t else 0, fun j ↦ by dsimp; split_ifs <;> [exact ht; exact le_rfl],
    fun j k hj hk ↦ by simp only [ne_eq, ite_eq_right_iff, not_forall] at hj hk; rw [hj.1, hk.1]⟩

private lemma starUnit_eq_self {d : ℕ} (v : ↥(StarVec d)) {i : Fin d} (hi : 0 < v.1 i) :
    starUnit d i (v.1 i) (v.2.1 i) = v := by
  ext j; dsimp [starUnit]; split_ifs with hji
  · rw [hji]
  · symm; by_contra hne; exact hji (v.2.2 j i hne hi.ne')

private lemma connectedComponents_starVec_open {d : ℕ} {U : Set ↥(StarVec d)}
    (hUo : IsOpen U) (hUp : IsPreconnected U) (h0 : starOrigin d ∈ U) :
    Nonempty (ConnectedComponents ↥(U \ {starOrigin d}) ≃ Fin d) := by
  let B : Fin d → Set ↥(U \ {starOrigin d}) := fun i ↦ {v | 0 < v.1.1 i}
  have hBo : ∀ i, IsOpen (B i) := fun i ↦ isOpen_lt continuous_const
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
  have hBdisj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦
    Set.disjoint_left.2 fun v hi hj ↦ hij (v.1.2.2 i j hi.ne' hj.ne')
  have hBun : ⋃ i, B i = Set.univ := Set.eq_univ_iff_forall.2 fun v ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h ↦ v.2.2 (Subtype.ext h)
    exact Set.mem_iUnion.2 ⟨i, lt_of_le_of_ne (v.1.2.1 i) hi.symm⟩
  have hBcl : ∀ i, IsClopen (B i) := fun i ↦ ⟨isOpen_compl_iff.1 (by
    have hc : (B i)ᶜ = ⋃ j ∈ ({j | j ≠ i} : Set (Fin d)), B j := by
      ext v; simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      refine ⟨fun hni ↦ ?_, fun ⟨j, hji, hj⟩ hi ↦ hji (v.1.2.2 j i hj.ne' hi.ne')⟩
      rcases Set.mem_iUnion.1 (hBun.symm ▸ Set.mem_univ v) with ⟨j, hj⟩
      exact ⟨j, fun hji ↦ hni (hji ▸ hj), hj⟩
    rw [hc]; exact isOpen_biUnion fun j _ ↦ hBo j), hBo i⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo _ h0
  have hBconn : ∀ i, IsConnected (B i) := fun i ↦ by
    let J : Set ℝ := {t | 0 < t ∧ ∃ h : 0 ≤ t, starUnit d i t h ∈ U}
    have hJne : J.Nonempty := ⟨ε / 2, half_pos hε, (half_pos hε).le, hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]; intro j
      dsimp [starUnit, starOrigin]; rw [Real.dist_eq, sub_zero]
      split_ifs <;> [rw [abs_of_pos (half_pos hε)]; rw [abs_zero]] <;> linarith⟩
    have hJpre : IsPreconnected J := isPreconnected_iff_ordConnected.2 ⟨by
      rintro t₁ ⟨ht1, _, _⟩ t₂ ⟨_, h2, hu2⟩ t ⟨ht1t, htt2⟩
      have ht0 : 0 < t := lt_of_lt_of_le ht1 ht1t
      refine ⟨ht0, ht0.le, ?_⟩; by_contra hnot
      have hsub : U ⊆ {v | v.1 i < t} ∪ {v | t < v.1 i} := fun v hvU ↦ by
        rcases lt_trichotomy (v.1 i) t with h | heq | h
        · exact Or.inl h
        · have hst : starUnit d i t ht0.le = v := by
            rw [← starUnit_eq_self v (heq ▸ ht0)]; ext j; simp [starUnit, heq]
          exact absurd (hst ▸ hvU) hnot
        · exact Or.inr h
      obtain ⟨_, _, h1v, h2v⟩ := hUp _ _
        (isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const)
        (isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)) hsub
        ⟨starOrigin d, h0, ht0⟩ ⟨starUnit d i t₂ h2, hu2, by
          rcases eq_or_lt_of_le htt2 with rfl | hlt; exacts [absurd hu2 (by convert hnot),
            by simpa [starUnit] using hlt]⟩
      exact lt_asymm h1v h2v⟩
    let φ : ↥J → ↥(U \ {starOrigin d}) := fun t ↦ ⟨starUnit d i t.1 t.2.2.1, t.2.2.2,
      fun heq ↦ t.2.1.ne' (by simpa [starUnit, starOrigin] using congrArg (fun x ↦ x.1 i) heq)⟩
    have hφc : Continuous φ := (Continuous.subtype_mk (continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [starUnit] using continuous_subtype_val
      · simp only [ite_eq_right_iff.2 fun h ↦ absurd h hji]
        exact continuous_const) _).subtype_mk _
    have him : φ '' Set.univ = B i := by
      ext v; refine ⟨fun ⟨t, _, ht⟩ ↦ ht ▸ by simpa [φ, starUnit, B] using t.2.1, fun hv ↦
        ⟨⟨v.1.1 i, ⟨hv, v.1.2.1 i, (starUnit_eq_self v.1 hv).symm ▸ v.2.1⟩⟩, trivial,
          Subtype.ext (Subtype.ext (congrArg Subtype.val (starUnit_eq_self v.1 hv)))⟩⟩
    have : PreconnectedSpace ↥J := isPreconnected_iff_preconnectedSpace.1 hJpre
    rw [← him]; exact ⟨⟨φ ⟨hJne.some, hJne.some_mem⟩, ⟨hJne.some, hJne.some_mem⟩, trivial, rfl⟩,
      isPreconnected_univ.image φ hφc.continuousOn⟩
  exact ⟨ConnectedComponents.equivOfIsClopenOfIsConnected hBcl hBdisj hBun hBconn⟩

private lemma hasLocalDegree_starVec_iff (d k : ℕ) :
    HasLocalDegree ↥(StarVec d) (starOrigin d) k ↔ k = d := by
  refine ⟨fun hk ↦ ?_, fun hkd W hW ↦ ?_⟩
  · obtain ⟨U, hUo, hUp, h0, _, ⟨e⟩⟩ := hk Set.univ Filter.univ_mem
    obtain ⟨e'⟩ := connectedComponents_starVec_open hUo hUp h0
    simpa using Fintype.card_congr (e.symm.trans e')
  · subst k; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
    let U := Metric.ball (starOrigin d) ε
    have hjoin : ∀ z ∈ U, JoinedIn U (starOrigin d) z := fun z hz ↦ by
      have hsub : ∀ t : I, (t : ℝ) • z.1 ∈ StarVec d := fun t ↦
        ⟨fun i ↦ mul_nonneg t.2.1 (z.2.1 i), fun i j hi hj ↦
          z.2.2 i j (fun h ↦ hi (by simp [h])) (fun h ↦ hj (by simp [h]))⟩
      refine ⟨⟨⟨fun t ↦ ⟨(t : ℝ) • z.1, hsub t⟩, Continuous.subtype_mk
        (continuous_subtype_val.smul continuous_const) _⟩,
        by ext i; simp [starOrigin], by ext i; simp⟩, fun t ↦ ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]; intro i
      have hzi : z.1 i < ε := by
        simpa [starOrigin, Real.dist_eq, abs_of_nonneg (z.2.1 i)] using
          (dist_pi_lt_iff hε).1 (Metric.mem_ball.1 hz) i
      change |(t : ℝ) * z.1 i - 0| < ε
      rw [sub_zero, abs_of_nonneg (mul_nonneg t.2.1 (z.2.1 i))]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (z.2.1 i) t.2.2) hzi
    have hUp := (IsPathConnected.isConnected (isPathConnected_iff.2
      ⟨⟨starOrigin d, Metric.mem_ball_self hε⟩,
        fun x hx y hy ↦ (hjoin x hx).symm.trans (hjoin y hy)⟩)).isPreconnected
    exact ⟨U, Metric.isOpen_ball, hUp, Metric.mem_ball_self hε, hball,
      connectedComponents_starVec_open Metric.isOpen_ball hUp (Metric.mem_ball_self hε)⟩

/-- Split a real number into its positive and negative parts as a 2-star vector. -/
def signedPair (y : ℝ) : Fin 2 → ℝ := ![max y 0, max (-y) 0]
theorem signedPair_apply_zero (y : ℝ) : signedPair y 0 = max y 0 := by rfl
theorem signedPair_apply_one (y : ℝ) : signedPair y 1 = max (-y) 0 := by rfl
@[simp] theorem signedPair_zero (i : Fin 2) : signedPair 0 i = 0 := by
  fin_cases i <;> simp [signedPair_apply_zero, signedPair_apply_one]
theorem signedPair_sub (y : ℝ) : signedPair y 0 - signedPair y 1 = y := by
  dsimp [signedPair]; rcases le_total 0 y with h | h <;> simp [h]
theorem signedPair_nonneg (y : ℝ) (i : Fin 2) : 0 ≤ signedPair y i := by
  fin_cases i <;> exact le_max_right _ _
theorem signedPair_orth (y : ℝ) : signedPair y 0 = 0 ∨ signedPair y 1 = 0 := by
  dsimp [signedPair]; rcases le_total 0 y with h | h <;> simp [h]
theorem signedPair_recover {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a = 0 ∨ b = 0) :
    signedPair (a - b) = ![a, b] := by
  ext i; rcases hab with rfl | rfl <;> fin_cases i <;> simp [signedPair, ha, hb]
theorem continuous_signedPair {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : Continuous (fun x ↦ signedPair (f x)) :=
  continuous_pi fun i ↦ by
    fin_cases i <;> [exact hf.max continuous_const; exact hf.neg.max continuous_const]

private def starTwoEquivReal : ↥(StarVec 2) ≃ₜ ℝ where
  toFun v := v.1 0 - v.1 1
  invFun t := ⟨signedPair t, signedPair_nonneg t, fun i j hi hj ↦ by
    rcases signedPair_orth t with h | h <;> fin_cases i <;> fin_cases j <;> simp_all⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by
    dsimp; rw [signedPair_recover (v.2.1 0) (v.2.1 1) (by
      by_contra h; push Not at h; exact absurd (v.2.2 0 1 h.1 h.2) (by decide))]
    fin_cases i <;> rfl
  right_inv := signedPair_sub
  continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).sub
    ((continuous_apply 1).comp continuous_subtype_val)
  continuous_invFun := (continuous_signedPair continuous_id).subtype_mk _

theorem hasLocalDegree_real_iff (x : ℝ) (k : ℕ) : HasLocalDegree ℝ x k ↔ k = 2 := by
  let e := starTwoEquivReal.trans (Homeomorph.addRight x)
  have he0 : e (starOrigin 2) = x := by simp [e, starTwoEquivReal, starOrigin]
  rw [← he0, HasLocalDegree.iff_of_isLocalHomeomorph e.isOpenEmbedding.isLocalHomeomorph,
    hasLocalDegree_starVec_iff]

theorem hasLocalDegree_Ioo_iff {a b : ℝ} (x : Set.Ioo a b) (k : ℕ) :
    HasLocalDegree ↥(Set.Ioo a b) x k ↔ k = 2 :=
  (HasLocalDegree.iff_of_isLocalHomeomorph
    isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph x k).symm.trans
    (hasLocalDegree_real_iff x.1 k)

/-- Euclidean unit circle centered at `(c, 0)` in `ℝ × ℝ`. -/
def unitCircleAt (c : ℝ) : Set (ℝ × ℝ) := {p | (p.1 - c) ^ 2 + p.2 ^ 2 = 1}
@[simp] theorem mem_unitCircleAt_iff (c : ℝ) (p : ℝ × ℝ) :
    p ∈ unitCircleAt c ↔ (p.1 - c) ^ 2 + p.2 ^ 2 = 1 := Iff.rfl

/-- Horizontal segment `[(a, 0), (b, 0)]` in `ℝ × ℝ`. -/
def segAt (a b : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc a b ∧ p.2 = 0}
@[simp] theorem mem_segAt_iff (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ segAt a b ↔ p.1 ∈ Set.Icc a b ∧ p.2 = 0 := Iff.rfl

theorem isClosed_unitCircleAt (c : ℝ) : IsClosed (unitCircleAt c) :=
  isClosed_singleton.preimage
    (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2))
theorem isClosed_segAt (a b : ℝ) : IsClosed (segAt a b) :=
  (isClosed_Icc.preimage continuous_fst).inter (isClosed_singleton.preimage continuous_snd)

theorem isPathConnected_unitCircleAt (c : ℝ) : IsPathConnected (unitCircleAt c) := by
  refine isPathConnected_iff.2 ⟨⟨(c + 1, 0), by simp⟩, fun p hp q hq ↦ ?_⟩
  have hjoin : ∀ r ∈ unitCircleAt c, JoinedIn (unitCircleAt c) (c + 1, 0) r := fun r hr ↦ by
    rw [mem_unitCircleAt_iff] at hr
    let z : ℂ := ⟨r.1 - c, r.2⟩
    have hnz : ‖z‖ = 1 := by
      rw [← dist_zero_right z, Complex.dist_eq_re_im]
      dsimp [z]; simp only [sub_zero]; rw [hr, Real.sqrt_one]
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hnz ▸ zero_lt_one)
    let f : I → ℝ × ℝ := fun s ↦ (c + Real.cos (s * z.arg), Real.sin (s * z.arg))
    have hfc : Continuous f := (continuous_const.add (Real.continuous_cos.comp
      (continuous_subtype_val.mul continuous_const))).prodMk
      (Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const))
    refine ⟨⟨⟨f, hfc⟩, by simp [f], Prod.ext (by simp [f, Complex.cos_arg hz0, hnz, z])
      (by simp [f, Complex.sin_arg, hnz, z])⟩, fun s ↦ ?_⟩
    rw [mem_unitCircleAt_iff]; dsimp [f]; simp only [add_sub_cancel_left]
    nlinarith [Real.sin_sq_add_cos_sq ((s : ℝ) * z.arg)]
  exact (hjoin p hp).symm.trans (hjoin q hq)

theorem isPathConnected_segAt {a b : ℝ} (hab : a ≤ b) : IsPathConnected (segAt a b) := by
  refine isPathConnected_iff.2 ⟨⟨(a, 0), ⟨⟨le_rfl, hab⟩, rfl⟩⟩, fun p hp q hq ↦ ?_⟩
  have hjoin : ∀ r ∈ segAt a b, JoinedIn (segAt a b) (a, 0) r := fun r hr ↦ by
    let x : I → ℝ := fun s ↦ (1 - (s : ℝ)) * a + s * r.1
    refine ⟨⟨⟨fun s ↦ (x s, 0), (((continuous_const.sub continuous_subtype_val).mul
      continuous_const).add (continuous_subtype_val.mul
        continuous_const)).prodMk continuous_const⟩,
      by simp [x], Prod.ext (by simp [x]) hr.2.symm⟩, fun s ↦ ⟨⟨by
        dsimp [x]; nlinarith [s.2.1, s.2.2, hr.1.1],
        by dsimp [x]; nlinarith [s.2.1, s.2.2, hr.1.2]⟩, rfl⟩⟩
  exact (hjoin p hp).symm.trans (hjoin q hq)


theorem hasLocalDegree_of_open_equiv {A B U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (f g : ℝ × ℝ → ℝ × ℝ) (hf : Continuous f) (hg : Continuous g)
    (hUV : ∀ p ∈ A ∩ U, f p ∈ B ∩ V) (hVU : ∀ q ∈ B ∩ V, g q ∈ A ∩ U)
    (hfg : ∀ p ∈ A ∩ U, g (f p) = p) (hgf : ∀ q ∈ B ∩ V, f (g q) = q)
    {p : ℝ × ℝ} (hpU : p ∈ U) (hpA : p ∈ A) {hpB : f p ∈ B} (d : ℕ) :
    HasLocalDegree ↥A ⟨p, hpA⟩ d ↔ HasLocalDegree ↥B ⟨f p, hpB⟩ d := by
  let e : ↥(Subtype.val ⁻¹' U : Set ↥A) ≃ₜ ↥(Subtype.val ⁻¹' V : Set ↥B) :=
    { toFun := fun x ↦ ⟨⟨f x.1.1, (hUV x.1.1 ⟨x.1.2, x.2⟩).1⟩, (hUV x.1.1 ⟨x.1.2, x.2⟩).2⟩
      invFun := fun y ↦ ⟨⟨g y.1.1, (hVU y.1.1 ⟨y.1.2, y.2⟩).1⟩, (hVU y.1.1 ⟨y.1.2, y.2⟩).2⟩
      left_inv x := Subtype.ext (Subtype.ext (hfg x.1.1 ⟨x.1.2, x.2⟩))
      right_inv y := Subtype.ext (Subtype.ext (hgf y.1.1 ⟨y.1.2, y.2⟩))
      continuous_toFun :=
        ((hf.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((hg.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
          _).subtype_mk _ }
  exact (HasLocalDegree.iff_of_isLocalHomeomorph
    (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    ⟨⟨p, hpA⟩, hpU⟩ d).trans (HasLocalDegree.iff_of_isLocalHomeomorph
      ((hV.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp
        e.isOpenEmbedding).isLocalHomeomorph ⟨⟨p, hpA⟩, hpU⟩ d).symm

theorem hasLocalDegree_of_inter_eq {A B U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hEq : A ∩ U = B ∩ U) {p : ℝ × ℝ} (hpU : p ∈ U) (hpA : p ∈ A) (hpB : p ∈ B) (d : ℕ) :
    HasLocalDegree ↥A ⟨p, hpA⟩ d ↔ HasLocalDegree ↥B ⟨p, hpB⟩ d :=
  hasLocalDegree_of_open_equiv hU hU id id continuous_id continuous_id (fun _ h ↦ hEq ▸ h)
    (fun _ h ↦ hEq.symm ▸ h) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hpU hpA (hpB := hpB) d

private noncomputable def upperCircleChart (c : ℝ) :
    ↥{p : ↥(unitCircleAt c) | 0 < p.1.2} ≃ₜ Set.Ioo (c - 1) (c + 1) where
  toFun p := ⟨p.1.1.1, by
    have hc := p.1.2; rw [mem_unitCircleAt_iff] at hc
    constructor <;> nlinarith [sq_pos_iff.2 (show 0 < p.1.1.2 from p.2).ne']⟩
  invFun x := ⟨⟨(x.1, √(1 - (x.1 - c) ^ 2)), by
    rw [mem_unitCircleAt_iff, Real.sq_sqrt (by nlinarith [x.2.1, x.2.2])]; ring⟩,
    Real.sqrt_pos.2 (by nlinarith [x.2.1, x.2.2])⟩
  left_inv p := by
    have hc := p.1.2; rw [mem_unitCircleAt_iff] at hc
    refine Subtype.ext <| Subtype.ext <| Prod.ext rfl ?_
    dsimp; rw [show 1 - (p.1.1.1 - c) ^ 2 = p.1.1.2 ^ 2 by linarith,
      Real.sqrt_sq (show 0 < p.1.1.2 from p.2).le]
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.prodMk (Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_subtype_val.sub continuous_const).pow 2)))).subtype_mk
      _).subtype_mk _

private def circleSymm (c : ℝ) (f : ℝ × ℝ → ℝ × ℝ) (hf : Continuous f)
    (hmem : ∀ p ∈ unitCircleAt c, f p ∈ unitCircleAt c) (hinv : ∀ p, f (f p) = p) :
    ↥(unitCircleAt c) ≃ₜ ↥(unitCircleAt c) :=
  ⟨⟨fun p ↦ ⟨f p.1, hmem p.1 p.2⟩, fun p ↦ ⟨f p.1, hmem p.1 p.2⟩,
    fun p ↦ Subtype.ext (hinv p.1), fun p ↦ Subtype.ext (hinv p.1)⟩,
    (hf.comp continuous_subtype_val).subtype_mk _, (hf.comp continuous_subtype_val).subtype_mk _⟩

theorem hasLocalDegree_unitCircleAt (c : ℝ) (p : ↥(unitCircleAt c)) (k : ℕ) :
    HasLocalDegree ↥(unitCircleAt c) p k ↔ k = 2 := by
  let flipY := circleSymm c (fun p ↦ (p.1, -p.2)) (continuous_fst.prodMk continuous_snd.neg)
    (fun _ h ↦ by simpa [mem_unitCircleAt_iff] using h) (fun _ ↦ Prod.ext rfl (neg_neg _))
  let rot := circleSymm c (fun p ↦ (c + p.2, p.1 - c))
    ((continuous_const.add continuous_snd).prodMk (continuous_fst.sub continuous_const))
    (fun _ h ↦ by rw [mem_unitCircleAt_iff] at h ⊢; linarith)
    (fun _ ↦ Prod.ext (by ring) (by ring))
  have hpos (q : ↥(unitCircleAt c)) (hq : 0 < q.1.2) :
      HasLocalDegree ↥(unitCircleAt c) q k ↔ k = 2 :=
    (hasLocalDegree_of_open_homeomorph
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
      (upperCircleChart c) ⟨q, hq⟩ k).trans (hasLocalDegree_Ioo_iff _ k)
  rcases lt_trichotomy p.1.2 0 with hy | hy | hy
  · rw [← HasLocalDegree.iff_of_isLocalHomeomorph flipY.isOpenEmbedding.isLocalHomeomorph p k]
    exact hpos (flipY p) (neg_pos.2 hy)
  · rw [← HasLocalDegree.iff_of_isLocalHomeomorph rot.isOpenEmbedding.isLocalHomeomorph p k]
    have hp := p.2; rw [mem_unitCircleAt_iff, hy] at hp
    rcases lt_or_gt_of_ne (show p.1.1 - c ≠ 0 by intro h; rw [h] at hp; norm_num at hp)
      with h | h
    · rw [← HasLocalDegree.iff_of_isLocalHomeomorph
        flipY.isOpenEmbedding.isLocalHomeomorph (rot p) k]
      exact hpos (flipY (rot p)) (neg_pos.2 h)
    · exact hpos (rot p) h
  · exact hpos p hy

private def segIooChart (a b : ℝ) :
    ↥{p : ↥(segAt a b) | a < p.1.1 ∧ p.1.1 < b} ≃ₜ Set.Ioo a b where
  toFun p := ⟨p.1.1.1, p.2⟩; invFun x := ⟨⟨(x.1, 0), ⟨x.2.1.le, x.2.2.le⟩, rfl⟩, x.2⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl p.1.2.2.symm)); right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem hasLocalDegree_segAt {a b : ℝ} (p : ↥(segAt a b)) (ha : a < p.1.1) (hb : p.1.1 < b)
    (k : ℕ) : HasLocalDegree ↥(segAt a b) p k ↔ k = 2 :=
  (hasLocalDegree_of_open_homeomorph ((isOpen_Ioo.preimage continuous_fst).preimage
    continuous_subtype_val) (segIooChart a b) ⟨p, ha, hb⟩ k).trans (hasLocalDegree_Ioo_iff _ k)

theorem hasLocalDegree_starVec_lt (d k : ℕ) :
    HasLocalDegree ↥{v : ↥(StarVec d) | ∀ i, v.1 i < 1} ⟨starOrigin d, fun _ ↦ zero_lt_one⟩ k ↔
      k = d := by
  have ho : IsOpen {v : ↥(StarVec d) | ∀ i, v.1 i < 1} := by
    have : {v : ↥(StarVec d) | ∀ i, v.1 i < 1} =
        ⋂ i ∈ (Finset.univ : Finset (Fin d)), {v | v.1 i < 1} := by ext; simp
    rw [this]; exact (Finset.finite_toSet _).isOpen_biInter fun i _ ↦
      isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  exact (HasLocalDegree.iff_of_isLocalHomeomorph ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    ⟨starOrigin d, fun _ ↦ zero_lt_one⟩ k).symm.trans (hasLocalDegree_starVec_iff d k)


/-- Locally injective infinite-horizon path `ℝ≥0 → X` (no U-turns). -/
def LocallyInjectivePath {X : Type*} [TopologicalSpace X] (γ : ℝ≥0 → X) : Prop :=
  Continuous γ ∧ ∀ t : ℝ≥0, ∃ U ∈ 𝓝 t, Set.InjOn γ U

theorem locallyInjectivePath_iff {X : Type*} [TopologicalSpace X] (γ : ℝ≥0 → X) :
    LocallyInjectivePath γ ↔ Continuous γ ∧ ∀ t : ℝ≥0, ∃ U ∈ 𝓝 t, Set.InjOn γ U := Iff.rfl

theorem LocallyInjectivePath.continuous {X : Type*} [TopologicalSpace X] {γ : ℝ≥0 → X}
    (hγ : LocallyInjectivePath γ) : Continuous γ := hγ.1

theorem LocallyInjectivePath.injOn {X : Type*} [TopologicalSpace X] {γ : ℝ≥0 → X}
    (hγ : LocallyInjectivePath γ) (t : ℝ≥0) : ∃ U ∈ 𝓝 t, Set.InjOn γ U := hγ.2 t

/-- Locally injective unit-interval path `γ : C(I, X)`. -/
def LocallyInjectiveUnitPath {X : Type*} [TopologicalSpace X] (γ : C(I, X)) : Prop :=
  ∀ s : I, ∃ U ∈ 𝓝 s, Set.InjOn γ U

theorem locallyInjectiveUnitPath_iff {X : Type*} [TopologicalSpace X] (γ : C(I, X)) :
    LocallyInjectiveUnitPath γ ↔ ∀ s : I, ∃ U ∈ 𝓝 s, Set.InjOn γ U := Iff.rfl

theorem LocallyInjectiveUnitPath.injOn {X : Type*} [TopologicalSpace X] {γ : C(I, X)}
    (hγ : LocallyInjectiveUnitPath γ) (s : I) : ∃ U ∈ 𝓝 s, Set.InjOn γ U := hγ s

theorem locallyInjectiveUnitPath_comp_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) {γ : C(I, X)}
    (hγ : LocallyInjectiveUnitPath γ) :
    LocallyInjectiveUnitPath ⟨f ∘ γ, hf.continuous.comp γ.continuous⟩ := by
  intro s; obtain ⟨U, hU, hUinj⟩ := hγ s; let φ := hf.localInverseAt (γ s)
  refine ⟨U ∩ γ ⁻¹' φ.target, inter_mem hU (γ.continuous.continuousAt.preimage_mem_nhds
    (φ.open_target.mem_nhds hf.self_mem_localInverseAt_target)), fun a ha b hb hab ↦ ?_⟩
  apply hUinj ha.1 hb.1
  have hL := congrArg φ hab
  have hφ : ∀ z ∈ φ.target, φ (f z) = z := fun z hz ↦ by
    have := φ.right_inv hz; rwa [hf.localInverseAt_symm] at this
  dsimp at hL; rwa [hφ _ ha.2, hφ _ hb.2] at hL

theorem locallyInjectiveUnitPath_of_comp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {Γ : C(I, X)} {γ : C(I, Y)}
    (hcomp : f ∘ Γ = γ) (hγ : LocallyInjectiveUnitPath γ) : LocallyInjectiveUnitPath Γ := by
  intro s; obtain ⟨U, hU, hUinj⟩ := hγ s
  exact ⟨U, hU, fun a ha b hb hab ↦ hUinj ha hb (by simpa [← hcomp] using congrArg f hab)⟩

/-- Euclidean arc length of `γ : C(I, ↥S)` via `eVariationOn` into `ℂ`. -/
noncomputable def planePathLength {S : Set (ℝ × ℝ)} (γ : C(I, ↥S)) : ℝ≥0∞ :=
  eVariationOn (fun t : I ↦ (⟨(γ t).1.1, (γ t).1.2⟩ : ℂ)) Set.univ

theorem planePathLength_def {S : Set (ℝ × ℝ)} (γ : C(I, ↥S)) :
    planePathLength γ =
      eVariationOn (fun t : I ↦ (⟨(γ t).1.1, (γ t).1.2⟩ : ℂ)) Set.univ := by
  rfl

/-- Euclidean arc length of `γ : ℝ≥0 → ↥S` on `[0, T]` via `eVariationOn` into `ℂ`. -/
noncomputable def planeBranchLength {S : Set (ℝ × ℝ)} (γ : ℝ≥0 → ↥S) (T : ℝ≥0) : ℝ≥0∞ :=
  eVariationOn (fun t : ℝ≥0 ↦ (⟨(γ t).1.1, (γ t).1.2⟩ : ℂ)) (Set.Icc 0 T)

theorem planeBranchLength_def {S : Set (ℝ × ℝ)} (γ : ℝ≥0 → ↥S) (T : ℝ≥0) :
    planeBranchLength γ T =
      eVariationOn (fun t : ℝ≥0 ↦ (⟨(γ t).1.1, (γ t).1.2⟩ : ℂ)) (Set.Icc 0 T) := by
  rfl

end Papers.arxiv_2402_18323
