module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjun Liu, Ling Xia, Shasha Yan,
   "Quasihyperbolic metric and Gromov hyperbolic spaces I", arXiv:2409.12006,
   https://arxiv.org/abs/2409.12006. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12006.QuasihyperbolicArcs
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Order.Zorn
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Existence of Quasihyperbolic $h$-Short Arcs

This module proves Remark 2.2 of Hongjun Liu, Ling Xia, and Shasha Yan,
*Quasihyperbolic metric and Gromov hyperbolic spaces I* (`arXiv:2409.12006`): in any rectifiably
connected open proper subset $s \subsetneq M$ of a metric space $M$, for every pair of points
$x, y \in s$ and every $h > 0$, there exists a quasihyperbolic $h$-short arc
$\alpha : x \curvearrowright y$.

## Main declarations

- `Papers.arxiv_2409_12006.QuasihyperbolicArc.refl`: degenerate zero-length quasihyperbolic arc
  joining a point $x \in s$ to itself.
- `Papers.arxiv_2409_12006.exists_quasihyperbolicShortArc`: existence of a quasihyperbolic
  $h$-short arc $\alpha : x \curvearrowright y$ for any $x, y \in s$ and $h > 0$, constructed from a
  near-infimal rectifiable curve via Zorn's lemma on closed loop-erasing sets, monotone
  loop-collapse, and arclength reparametrization.

## Source correspondence

Read against `main.tex` (`arXiv:2409.12006`):

- Section 2.2, Remark 2.2 (lines 380–388):
  `QuasihyperbolicArc.refl`, `exists_quasihyperbolicShortArc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12006

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal

section DegenerateArc

variable {M : Type*} [MetricSpace M]

/-- The degenerate zero-length quasihyperbolic arc at a point $x \in s$. -/
def QuasihyperbolicArc.refl {s : Set M} (x : QuasihyperbolicPoint s) :
    QuasihyperbolicArc s x x where
  domEnd := 0
  domEnd_nonneg := le_rfl
  param := fun _ ↦ x.val
  continuousOn := continuousOn_const
  boundedVariationOn := by
    rw [BoundedVariationOn,
      (eVariationOn.eq_zero_iff (fun _ ↦ x.val)).mpr fun _ _ _ _ ↦ edist_self _]
    exact ENNReal.zero_ne_top
  mapsTo := fun _ _ ↦ x.property
  param_zero := rfl
  param_end := rfl
  injOn := fun t₁ ht₁ t₂ ht₂ _ ↦ by
    rw [Icc_self, mem_singleton_iff] at ht₁ ht₂
    exact ht₁.trans ht₂.symm

attribute [nolint defsWithUnderscore] QuasihyperbolicArc.refl

end DegenerateArc

section LoopErasure

variable {M : Type*} [MetricSpace M]

/-- A closed subset $K \subseteq [0, 1]$ containing $0, 1$ whose complementary open gaps
$(a, b) \subseteq [0, 1] \setminus K$ with endpoints $a, b \in K$ have equal curve values
$\gamma(a) = \gamma(b)$. -/
private def IsLoopSet (γ : ℝ → M) (K : Set ℝ) : Prop :=
  K ⊆ Icc 0 1 ∧ IsClosed K ∧ 0 ∈ K ∧ 1 ∈ K ∧
    ∀ a ∈ K, ∀ b ∈ K, a < b → Disjoint (Ioo a b) K → γ a = γ b

omit [MetricSpace M] in
private lemma isLoopSet_Icc (γ : ℝ → M) : IsLoopSet γ (Icc 0 1) := by
  refine ⟨Subset.rfl, isClosed_Icc, left_mem_Icc.mpr zero_le_one,
    right_mem_Icc.mpr zero_le_one, fun a ha b hb hab hdisj ↦ ?_⟩
  exfalso
  exact hdisj.notMem_of_mem_left
    (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Ioo a b)
    ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

private lemma exists_minimal_isLoopSet {γ : ℝ → M} (hcont : ContinuousOn γ (Icc 0 1)) :
    ∃ K, Minimal (fun S ↦ IsLoopSet γ S) K := by
  let S : Set (Set ℝ) := {K | IsLoopSet γ K}
  suffices h : ∃ K, K ⊆ Icc 0 1 ∧ Minimal (· ∈ S) K from
    let ⟨K, _, hK⟩ := h
    ⟨K, hK⟩
  refine zorn_superset_nonempty S (fun c hcS hchain hcne ↦ ?_) (Icc 0 1) (isLoopSet_Icc γ)
  obtain ⟨K₀, hK₀c⟩ := hcne
  have hK₀S : IsLoopSet γ K₀ := hcS hK₀c
  refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hK₀c).trans hK₀S.1,
    isClosed_sInter fun K hK ↦ (hcS hK).2.1,
    mem_sInter.mpr fun K hK ↦ (hcS hK).2.2.1,
    mem_sInter.mpr fun K hK ↦ (hcS hK).2.2.2.1,
    fun a ha b hb hab hdisj ↦ ?_⟩, fun K hK ↦ sInter_subset_of_mem hK⟩
  have hsub_Icc : ∀ K ∈ c, K ⊆ Icc 0 1 := fun K hK ↦ (hcS hK).1
  have ha_mem : a ∈ Icc 0 1 := hsub_Icc K₀ hK₀c (mem_sInter.mp ha K₀ hK₀c)
  have hb_mem : b ∈ Icc 0 1 := hsub_Icc K₀ hK₀c (mem_sInter.mp hb K₀ hK₀c)
  have hmin_aux : ∀ (s : Finset (Set ℝ)), (s : Set (Set ℝ)) ⊆ c → s.Nonempty →
      ∃ Km ∈ s, ∀ K ∈ s, Km ⊆ K := by
    intro s
    induction s using Finset.induction_on with
    | empty => rintro _ ⟨K, hK⟩; exact absurd hK (Finset.notMem_empty K)
    | insert K₁ s₁ _ ih =>
      intro hsub _
      rcases s₁.eq_empty_or_nonempty with rfl | hs₁_ne
      · exact ⟨K₁, Finset.mem_insert_self K₁ _, fun K hK ↦ by
          rw [Finset.mem_singleton.mp hK]⟩
      · have hsub₁ : (s₁ : Set (Set ℝ)) ⊆ c :=
          (Finset.coe_subset.mpr (Finset.subset_insert K₁ s₁)).trans hsub
        obtain ⟨Km, hKm_mem, hKm_le⟩ := ih hsub₁ hs₁_ne
        rcases hchain.total (hsub (Finset.mem_insert_self K₁ s₁))
            (hsub (Finset.mem_insert_of_mem hKm_mem)) with h1 | h2
        · refine ⟨K₁, Finset.mem_insert_self K₁ s₁, fun K hK ↦ ?_⟩
          rcases Finset.mem_insert.mp hK with rfl | hKs₁
          · exact Subset.rfl
          · exact h1.trans (hKm_le K hKs₁)
        · refine ⟨Km, Finset.mem_insert_of_mem hKm_mem, fun K hK ↦ ?_⟩
          rcases Finset.mem_insert.mp hK with rfl | hKs₁
          · exact h2
          · exact hKm_le K hKs₁
  have hstep : ∀ n : ℕ, ∃ K ∈ c, Disjoint (Icc (a + (b - a) / ((n : ℝ) + 3))
      (b - (b - a) / ((n : ℝ) + 3))) K := by
    intro n
    let an : ℝ := a + (b - a) / ((n : ℝ) + 3)
    let bn : ℝ := b - (b - a) / ((n : ℝ) + 3)
    have h2 : 2 * ((b - a) / ((n : ℝ) + 3)) ≤ b - a := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hab, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hcov : Icc an bn ⊆ ⋃ K ∈ c, Kᶜ := by
      intro x hx
      have hx_oo : x ∈ Ioo a b := by
        have hpos : (0 : ℝ) < (b - a) / ((n : ℝ) + 3) := by positivity
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx_not : x ∉ ⋂₀ c := fun hxs ↦ hdisj.notMem_of_mem_left hx_oo hxs
      simpa [mem_sInter] using hx_not
    obtain ⟨t, htc, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun K hK ↦ (hcS hK).2.1.isOpen_compl) hcov
    have ht_ne : t.Nonempty := by
      by_contra hte
      rw [Set.not_nonempty_iff_eq_empty] at hte
      have hcov' := ht_cov (left_mem_Icc.mpr (by dsimp [an, bn]; linarith))
      simp [hte] at hcov'
    have hsub_fin : (ht_fin.toFinset : Set (Set ℝ)) ⊆ c := by simpa using htc
    have hne_fin : ht_fin.toFinset.Nonempty := by simpa using ht_ne
    obtain ⟨Km, hKm_t, hKm_sub⟩ := hmin_aux ht_fin.toFinset hsub_fin hne_fin
    refine ⟨Km, htc (ht_fin.mem_toFinset.mp hKm_t), disjoint_left.mpr fun x hx hxKm ↦ ?_⟩
    have hcov' := ht_cov hx
    simp only [mem_iUnion, mem_compl_iff, exists_prop] at hcov'
    obtain ⟨K, hKt, hxK⟩ := hcov'
    exact hxK (hKm_sub K (ht_fin.mem_toFinset.mpr hKt) hxKm)
  choose Kn hKnc hKn_disj using hstep
  let u : ℕ → ℝ := fun n ↦ sSup (Kn n ∩ Iic (a + (b - a) / ((n : ℝ) + 3)))
  let v : ℕ → ℝ := fun n ↦ sInf (Kn n ∩ Ici (b - (b - a) / ((n : ℝ) + 3)))
  have hu_mem : ∀ n : ℕ, u n ∈ Kn n ∩ Iic (a + (b - a) / ((n : ℝ) + 3)) := fun n ↦
    ((hcS (hKnc n)).2.1.inter isClosed_Iic).csSup_mem
      ⟨a, mem_sInter.mp ha _ (hKnc n), le_add_of_nonneg_right (by positivity)⟩
      ⟨a + (b - a) / ((n : ℝ) + 3), fun _ hx ↦ hx.2⟩
  have hv_mem : ∀ n : ℕ, v n ∈ Kn n ∩ Ici (b - (b - a) / ((n : ℝ) + 3)) := fun n ↦
    ((hcS (hKnc n)).2.1.inter isClosed_Ici).csInf_mem
      ⟨b, mem_sInter.mp hb _ (hKnc n), sub_le_self b (by positivity)⟩
      ⟨b - (b - a) / ((n : ℝ) + 3), fun _ hx ↦ hx.2⟩
  have hu_ge : ∀ n : ℕ, a ≤ u n := fun n ↦
    le_csSup ⟨a + (b - a) / ((n : ℝ) + 3), fun _ hx ↦ hx.2⟩
      ⟨mem_sInter.mp ha _ (hKnc n), le_add_of_nonneg_right (by positivity)⟩
  have hv_le : ∀ n : ℕ, v n ≤ b := fun n ↦
    csInf_le ⟨b - (b - a) / ((n : ℝ) + 3), fun _ hx ↦ hx.2⟩
      ⟨mem_sInter.mp hb _ (hKnc n), sub_le_self b (by positivity)⟩
  have huv_lt : ∀ n : ℕ, u n < v n := fun n ↦ by
    have h2 : 2 * ((b - a) / ((n : ℝ) + 3)) ≤ b - a := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hab, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hnot_u : u n ≠ a + (b - a) / ((n : ℝ) + 3) := fun heq ↦
      (hKn_disj n).notMem_of_mem_left (left_mem_Icc.mpr (by linarith)) (heq ▸ (hu_mem n).1)
    have hnot_v : v n ≠ b - (b - a) / ((n : ℝ) + 3) := fun heq ↦
      (hKn_disj n).notMem_of_mem_left (right_mem_Icc.mpr (by linarith)) (heq ▸ (hv_mem n).1)
    exact (lt_of_le_of_ne (hu_mem n).2 hnot_u).trans
      ((by linarith : a + (b - a) / ((n : ℝ) + 3) ≤ b - (b - a) / ((n : ℝ) + 3)).trans_lt
        (lt_of_le_of_ne (hv_mem n).2 hnot_v.symm))
  have hγ_eq : ∀ n : ℕ, γ (u n) = γ (v n) := fun n ↦ by
    refine (hcS (hKnc n)).2.2.2.2 (u n) (hu_mem n).1 (v n) (hv_mem n).1 (huv_lt n) ?_
    rw [disjoint_left]
    intro x hx hxKn
    by_cases hxa : x ≤ a + (b - a) / ((n : ℝ) + 3)
    · exact hx.1.not_ge (le_csSup ⟨a + (b - a) / ((n : ℝ) + 3), fun _ hy ↦ hy.2⟩ ⟨hxKn, hxa⟩)
    · push Not at hxa
      by_cases hxb : b - (b - a) / ((n : ℝ) + 3) ≤ x
      · exact hx.2.not_ge (csInf_le ⟨b - (b - a) / ((n : ℝ) + 3), fun _ hy ↦ hy.2⟩ ⟨hxKn, hxb⟩)
      · push Not at hxb
        exact (hKn_disj n).notMem_of_mem_left ⟨hxa.le, hxb.le⟩ hxKn
  have hdiv : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_tend : Tendsto u atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hdiv) hu_ge (fun n ↦ (hu_mem n).2)
  have hv_tend : Tendsto v atTop (𝓝 b) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hdiv) tendsto_const_nhds
      (fun n ↦ (hv_mem n).2) hv_le
  have hγu : Tendsto (fun n ↦ γ (u n)) atTop (𝓝 (γ a)) :=
    (hcont.continuousWithinAt ha_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall fun n ↦ hsub_Icc _ (hKnc n) (hu_mem n).1))
  have hγv : Tendsto (fun n ↦ γ (v n)) atTop (𝓝 (γ b)) :=
    (hcont.continuousWithinAt hb_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
        (Eventually.of_forall fun n ↦ hsub_Icc _ (hKnc n) (hv_mem n).1))
  have hγv' : Tendsto (fun n ↦ γ (u n)) atTop (𝓝 (γ b)) := by
    simpa only [hγ_eq] using hγv
  exact tendsto_nhds_unique hγu hγv'

/-- Left-projection onto a closed set $K \subseteq [0, 1]$ containing $0$ and $1$:
$p_K(t) = \sup (K \cap (-\infty, t])$. -/
private noncomputable def projLeft (K : Set ℝ) (t : ℝ) : ℝ :=
  sSup (K ∩ Iic t)

omit [MetricSpace M] in
private lemma projLeft_mem {K : Set ℝ} (hclosed : IsClosed K) (h0 : 0 ∈ K)
    {t : ℝ} (ht : 0 ≤ t) : projLeft K t ∈ K ∩ Iic t :=
  (hclosed.inter isClosed_Iic).csSup_mem ⟨0, h0, ht⟩ ⟨t, fun _ hx ↦ hx.2⟩

omit [MetricSpace M] in
private lemma projLeft_mono {K : Set ℝ} (h0 : 0 ∈ K) :
    MonotoneOn (projLeft K) (Ici 0) := fun _ ht₁ t₂ _ h12 ↦
  csSup_le_csSup ⟨t₂, fun _ hx ↦ hx.2⟩ ⟨0, h0, ht₁⟩
    (inter_subset_inter_right K (Iic_subset_Iic.mpr h12))

omit [MetricSpace M] in
private lemma projLeft_eq_self {K : Set ℝ} {t : ℝ} (ht : t ∈ K) : projLeft K t = t :=
  le_antisymm (csSup_le ⟨t, ht, le_rfl⟩ fun _ hx ↦ hx.2)
    (le_csSup ⟨t, fun _ hx ↦ hx.2⟩ ⟨ht, le_rfl⟩)

omit [MetricSpace M] in
private lemma projRight_mem {K : Set ℝ} (hclosed : IsClosed K) (h1 : 1 ∈ K)
    {t : ℝ} (ht : t ≤ 1) : sInf (K ∩ Ici t) ∈ K ∩ Ici t :=
  (hclosed.inter isClosed_Ici).csInf_mem ⟨1, h1, ht⟩ ⟨t, fun _ hx ↦ hx.2⟩

omit [MetricSpace M] in
private lemma projLeft_gap {γ : ℝ → M} {K : Set ℝ} (hK : IsLoopSet γ K)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hnot : t ∉ K) :
    projLeft K t < t ∧ t < sInf (K ∩ Ici t) ∧
      Disjoint (Ioo (projLeft K t) (sInf (K ∩ Ici t))) K ∧
      γ (projLeft K t) = γ (sInf (K ∩ Ici t)) := by
  have hu := projLeft_mem hK.2.1 hK.2.2.1 ht.1
  have hv := projRight_mem hK.2.1 hK.2.2.2.1 ht.2
  have hu_lt : projLeft K t < t := lt_of_le_of_ne hu.2 fun heq ↦ hnot (heq ▸ hu.1)
  have hv_gt : t < sInf (K ∩ Ici t) := lt_of_le_of_ne hv.2 fun heq ↦ hnot (heq.symm ▸ hv.1)
  have hdisj : Disjoint (Ioo (projLeft K t) (sInf (K ∩ Ici t))) K := by
    rw [disjoint_left]
    intro x hx hxK
    rcases le_total x t with hxt | htx
    · exact hx.1.not_ge (le_csSup ⟨t, fun _ hy ↦ hy.2⟩ ⟨hxK, hxt⟩)
    · exact hx.2.not_ge (csInf_le ⟨t, fun _ hy ↦ hy.2⟩ ⟨hxK, htx⟩)
  exact ⟨hu_lt, hv_gt, hdisj, hK.2.2.2.2 _ hu.1 _ hv.1 (hu_lt.trans hv_gt) hdisj⟩

omit [MetricSpace M] in
private lemma projLeft_eq_on_gap {γ : ℝ → M} {K : Set ℝ} (_hK : IsLoopSet γ K)
    {a b : ℝ} (ha : a ∈ K) (hdisj : Disjoint (Ioo a b) K)
    {t : ℝ} (ht : t ∈ Ico a b) : projLeft K t = a := by
  apply le_antisymm
  · refine csSup_le ⟨a, ha, ht.1⟩ fun x hx ↦ ?_
    by_contra hax
    push Not at hax
    exact hdisj.notMem_of_mem_left ⟨hax, hx.2.trans_lt ht.2⟩ hx.1
  · exact le_csSup ⟨t, fun _ hy ↦ hy.2⟩ ⟨ha, ht.1⟩

private lemma continuousOn_comp_projLeft {γ : ℝ → M} {K : Set ℝ} (hK : IsLoopSet γ K)
    (hcont : ContinuousOn γ (Icc 0 1)) :
    ContinuousOn (fun t ↦ γ (projLeft K t)) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  by_cases htK : t ∈ K
  · obtain ⟨δ, hδ, hγδ⟩ := Metric.continuousOn_iff.mp hcont t ht ε hε
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    rw [projLeft_eq_self htK]
    rcases le_total t s with hts | hst_le
    · have hps_mem := projLeft_mem hK.2.1 hK.2.2.1 hs.1
      have hps_ge : t ≤ projLeft K s :=
        projLeft_eq_self htK ▸ projLeft_mono hK.2.2.1 ht.1 hs.1 hts
      have hdist : dist (projLeft K s) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hps_ge)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] at hst
        exact (sub_le_sub_right hps_mem.2 t).trans_lt hst
      exact hγδ (projLeft K s) (hK.1 hps_mem.1) hdist
    · by_cases hsK : s ∈ K
      · rw [projLeft_eq_self hsK]
        exact hγδ s hs hst
      · obtain ⟨_, hv_gt, _, hγ_uv⟩ := projLeft_gap hK hs hsK
        let v := sInf (K ∩ Ici s)
        have hv_mem := projRight_mem hK.2.1 hK.2.2.2.1 hs.2
        have hv_le_t : v ≤ t := csInf_le ⟨s, fun _ hy ↦ hy.2⟩ ⟨htK, hst_le⟩
        have hdist : dist v t < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv_le_t)]
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst_le)] at hst
          linarith
        rw [hγ_uv]
        exact hγδ v (hK.1 hv_mem.1) hdist
  · obtain ⟨hu_lt, hv_gt, hdisj, _⟩ := projLeft_gap hK ht htK
    refine ⟨min (t - projLeft K t) (sInf (K ∩ Ici t) - t), lt_min (by linarith) (by linarith),
      fun s _ hst ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hst
    have hs_in : s ∈ Ico (projLeft K t) (sInf (K ∩ Ici t)) :=
      ⟨by linarith [min_le_left (t - projLeft K t) (sInf (K ∩ Ici t) - t)],
       by linarith [min_le_right (t - projLeft K t) (sInf (K ∩ Ici t) - t)]⟩
    rw [projLeft_eq_on_gap hK (projLeft_mem hK.2.1 hK.2.2.1 ht.1).1 hdisj hs_in, dist_self]
    exact hε

private lemma eVariationOn_comp_projLeft_le {γ : ℝ → M} {K : Set ℝ} (hK : IsLoopSet γ K)
    {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    eVariationOn (fun t ↦ γ (projLeft K t)) (Icc a b) ≤ eVariationOn γ (Icc a b) := by
  by_cases hne : (K ∩ Icc a b).Nonempty
  · let c₀ : ℝ := sInf (K ∩ Icc a b)
    have hc₀ : c₀ ∈ K ∩ Icc a b := (hK.2.1.inter isClosed_Icc).csInf_mem hne
      ⟨a, fun _ hx ↦ hx.2.1⟩
    let φ : ℝ → ℝ := fun t ↦ max (projLeft K t) c₀
    have hφ_mono : MonotoneOn φ (Icc a b) := fun t₁ ht₁ t₂ ht₂ h12 ↦
      max_le_max (projLeft_mono hK.2.2.1 (ha.trans ht₁.1) (ha.trans ht₂.1) h12) le_rfl
    have hφ_maps : MapsTo φ (Icc a b) (Icc a b) := fun t ht ↦
      ⟨le_max_of_le_right hc₀.2.1, max_le
        ((projLeft_mem hK.2.1 hK.2.2.1 (ha.trans ht.1)).2.trans ht.2) hc₀.2.2⟩
    have hcongr : EqOn (fun t ↦ γ (projLeft K t)) (γ ∘ φ) (Icc a b) := fun t ht ↦ by
      dsimp only [Function.comp_def, φ]
      rcases le_or_gt c₀ (projLeft K t) with hc | hc
      · rw [max_eq_left hc]
      · rw [max_eq_right hc.le]
        have htK : t ∉ K := fun htK ↦ hc.not_ge <| by
          rw [projLeft_eq_self htK]
          exact csInf_le ⟨a, fun _ hx ↦ hx.2.1⟩ ⟨htK, ht⟩
        have ht01 : t ∈ Icc 0 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
        have hgap := (projLeft_gap hK ht01 htK).2.2.2
        have htc₀ : t < c₀ := by
          by_contra hc₀t
          push Not at hc₀t
          exact hc.not_ge (le_csSup ⟨t, fun _ hx ↦ hx.2⟩ ⟨hc₀.1, hc₀t⟩)
        have hv_mem := projRight_mem hK.2.1 hK.2.2.2.1 ht01.2
        have hv_le_c₀ : sInf (K ∩ Ici t) ≤ c₀ :=
          csInf_le ⟨t, fun _ hx ↦ hx.2⟩ ⟨hc₀.1, htc₀.le⟩
        have hv_eq : sInf (K ∩ Ici t) = c₀ := le_antisymm hv_le_c₀
          (csInf_le ⟨a, fun _ hx ↦ hx.2.1⟩ ⟨hv_mem.1, ht.1.trans hv_mem.2, hv_le_c₀.trans hc₀.2.2⟩)
        rwa [hv_eq] at hgap
    rw [eVariationOn.congr hcongr, eVariationOn.comp_eq_of_monotoneOn γ φ hφ_mono]
    exact eVariationOn.mono _ hφ_maps.image_subset
  · have hconst : ∀ t ∈ Icc a b, projLeft K t = projLeft K a := fun t ht ↦ by
      have heq_set : K ∩ Iic t = K ∩ Iic a := by
        ext x
        refine ⟨fun ⟨hxK, hxt⟩ ↦ ⟨hxK, ?_⟩, fun ⟨hxK, hxa⟩ ↦ ⟨hxK, hxa.trans ht.1⟩⟩
        by_contra hax
        exact hne ⟨x, hxK, (not_le.mp hax).le, hxt.trans ht.2⟩
      simp only [projLeft, heq_set]
    have hev0 : eVariationOn (fun t ↦ γ (projLeft K t)) (Icc a b) = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun s hs t ht ↦ by
        rw [hconst s hs, hconst t ht, edist_self]
    rw [hev0]
    exact bot_le

private lemma injOn_naturalParameterization_of_minimal {γ : ℝ → M} {K : Set ℝ}
    (hK_min : Minimal (fun S ↦ IsLoopSet γ S) K) (hcont : ContinuousOn γ (Icc 0 1))
    (hbv : BoundedVariationOn γ (Icc 0 1)) :
    InjOn (naturalParameterization (fun t ↦ γ (projLeft K t)) (Icc 0 1) 0)
      (Icc 0 (eVariationOn (fun t ↦ γ (projLeft K t)) (Icc 0 1)).toReal) := by
  have hK : IsLoopSet γ K := hK_min.prop
  let γK : ℝ → M := fun t ↦ γ (projLeft K t)
  have hcontK : ContinuousOn γK (Icc 0 1) := continuousOn_comp_projLeft hK hcont
  have hbvK : BoundedVariationOn γK (Icc 0 1) :=
    ne_top_of_le_ne_top hbv (eVariationOn_comp_projLeft_le hK le_rfl zero_le_one le_rfl)
  let vK : ℝ → ℝ := variationOnFromTo γK (Icc 0 1) 0
  have h01 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  intro u₁ hu₁ u₂ hu₂ heq
  obtain ⟨t₁, ht₁, hu₁_eq⟩ := (hbvK.image_variationOnFromTo_Icc hcontK zero_le_one).symm.subset hu₁
  obtain ⟨t₂, ht₂, hu₂_eq⟩ := (hbvK.image_variationOnFromTo_Icc hcontK zero_le_one).symm.subset hu₂
  subst hu₁_eq
  subst hu₂_eq
  clear hu₁ hu₂
  wlog ht12 : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this t₂ ht₂ t₁ ht₁ heq.symm (le_of_not_ge ht12)).symm
  have hγ_eq : γK t₁ = γK t₂ := by
    rwa [hbvK.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo h01 ht₁,
      hbvK.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo h01 ht₂] at heq
  have hp12 : projLeft K t₁ ≤ projLeft K t₂ := projLeft_mono hK.2.2.1 ht₁.1 ht₂.1 ht12
  have hconst_gap : ∀ t ∈ Icc t₁ t₂, γK t = γK t₁ := by
    intro t ht
    have hpt1 : projLeft K t₁ ≤ projLeft K t :=
      projLeft_mono hK.2.2.1 ht₁.1 (ht₁.1.trans ht.1) ht.1
    have hpt2 : projLeft K t ≤ projLeft K t₂ :=
      projLeft_mono hK.2.2.1 (ht₁.1.trans ht.1) ht₂.1 ht.2
    rcases hp12.eq_or_lt with hp_eq | hp_lt
    · have : projLeft K t = projLeft K t₁ := le_antisymm (hp_eq ▸ hpt2) hpt1
      simp [γK, this]
    · let K' : Set ℝ := K \ Ioo (projLeft K t₁) (projLeft K t₂)
      have hK'_loop : IsLoopSet γ K' := by
        have hp1_mem := projLeft_mem hK.2.1 hK.2.2.1 ht₁.1
        have hp2_mem := projLeft_mem hK.2.1 hK.2.2.1 ht₂.1
        refine ⟨sdiff_subset.trans hK.1, hK.2.1.sdiff isOpen_Ioo,
          ⟨hK.2.2.1, fun h0 ↦ h0.1.not_ge (hK.1 hp1_mem.1).1⟩,
          ⟨hK.2.2.2.1, fun h1 ↦ h1.2.not_ge (hK.1 hp2_mem.1).2⟩,
          fun a ha b hb hab hdisj ↦ ?_⟩
        by_cases hdisjK : Disjoint (Ioo a b) K
        · exact hK.2.2.2.2 a ha.1 b hb.1 hab hdisjK
        · rw [not_disjoint_iff] at hdisjK
          obtain ⟨w, hw_ab, hwK⟩ := hdisjK
          have hw_oo : w ∈ Ioo (projLeft K t₁) (projLeft K t₂) := by
            by_contra hw_not
            exact hdisj.notMem_of_mem_left hw_ab ⟨hwK, hw_not⟩
          have hp1_K' : projLeft K t₁ ∈ K' := ⟨hp1_mem.1, fun h ↦ h.1.false⟩
          have hp2_K' : projLeft K t₂ ∈ K' := ⟨hp2_mem.1, fun h ↦ h.2.false⟩
          have ha_eq : a = projLeft K t₁ := by
            apply le_antisymm
            · by_contra hlt
              push Not at hlt
              exact ha.2 ⟨hlt, hw_ab.1.trans hw_oo.2⟩
            · by_contra hlt
              push Not at hlt
              exact hdisj.notMem_of_mem_left ⟨hlt, hw_oo.1.trans hw_ab.2⟩ hp1_K'
          have hb_eq : b = projLeft K t₂ := by
            apply le_antisymm
            · by_contra hlt
              push Not at hlt
              exact hdisj.notMem_of_mem_left ⟨hw_ab.1.trans hw_oo.2, hlt⟩ hp2_K'
            · by_contra hlt
              push Not at hlt
              exact hb.2 ⟨hw_oo.1.trans hw_ab.2, hlt⟩
          rw [ha_eq, hb_eq]
          exact hγ_eq
      have hsub_K' : K ⊆ K' := hK_min.le_of_le hK'_loop sdiff_subset
      have hnot_oo : projLeft K t ∉ Ioo (projLeft K t₁) (projLeft K t₂) :=
        (hsub_K' (projLeft_mem hK.2.1 hK.2.2.1 (ht₁.1.trans ht.1)).1).2
      rcases hpt1.eq_or_lt with heq1 | hlt1
      · simp [γK, heq1]
      · have heq2 : projLeft K t = projLeft K t₂ :=
          le_antisymm hpt2 (not_lt.mp fun hlt2 ↦ hnot_oo ⟨hlt1, hlt2⟩)
        simpa [γK, heq2] using hγ_eq.symm
  have hev0 : eVariationOn γK (Icc t₁ t₂) = 0 :=
    (eVariationOn.eq_zero_iff _).mpr fun r hr s hs ↦ by
      rw [hconst_gap r hr, hconst_gap s hs, edist_self]
  have hv_diff : vK t₂ - vK t₁ = variationOnFromTo γK (Icc 0 1) t₁ t₂ :=
    variationOnFromTo.sub_right hbvK.locallyBoundedVariationOn h01 ht₂ ht₁
  rw [variationOnFromTo.eq_of_le _ _ ht12] at hv_diff
  have hinter : Icc 0 1 ∩ Icc t₁ t₂ = Icc t₁ t₂ :=
    inter_eq_right.mpr (Icc_subset_Icc ht₁.1 ht₂.2)
  rw [hinter, hev0, ENNReal.toReal_zero, sub_eq_zero] at hv_diff
  exact hv_diff.symm

private lemma quasihyperbolicCurveLength_comp_projLeft_le {s : Set M} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {γ : ℝ → M} {K : Set ℝ} (hK : IsLoopSet γ K)
    (hcont : ContinuousOn γ (Icc 0 1)) (hbv : BoundedVariationOn γ (Icc 0 1))
    (hmaps : MapsTo γ (Icc 0 1) s) :
    quasihyperbolicCurveLength s (fun t ↦ γ (projLeft K t)) 0 1 ≤
      quasihyperbolicCurveLength s γ 0 1 := by
  classical
  let γK : ℝ → M := fun t ↦ γ (projLeft K t)
  have hcontK : ContinuousOn γK (Icc 0 1) := continuousOn_comp_projLeft hK hcont
  have hbvK : BoundedVariationOn γK (Icc 0 1) :=
    ne_top_of_le_ne_top hbv (eVariationOn_comp_projLeft_le hK le_rfl zero_le_one le_rfl)
  have hmapsK : MapsTo γK (Icc 0 1) s := fun t ht ↦
    hmaps (hK.1 (projLeft_mem hK.2.1 hK.2.2.1 ht.1).1)
  let L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  let LK : ℝ := (eVariationOn γK (Icc 0 1)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLK : 0 ≤ LK := ENNReal.toReal_nonneg
  let v : ℝ → ℝ := variationOnFromTo γ (Icc 0 1) 0
  let vK : ℝ → ℝ := variationOnFromTo γK (Icc 0 1) 0
  let η : ℝ → M := naturalParameterization γ (Icc 0 1) 0
  let ηK : ℝ → M := naturalParameterization γK (Icc 0 1) 0
  have h01 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hv_img : v '' Icc 0 1 = Icc 0 L := hbv.image_variationOnFromTo_Icc hcont zero_le_one
  have hvK_img : vK '' Icc 0 1 = Icc 0 LK := hbvK.image_variationOnFromTo_Icc hcontK zero_le_one
  have hvK_sub_le : ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b →
      vK b - vK a ≤ v b - v a := by
    intro a b ha hb hab
    have hvK_d := variationOnFromTo.sub_right hbvK.locallyBoundedVariationOn h01 hb ha
    have hv_d := variationOnFromTo.sub_right hbv.locallyBoundedVariationOn h01 hb ha
    rw [variationOnFromTo.eq_of_le _ _ hab] at hvK_d hv_d
    have hinter : Icc 0 1 ∩ Icc a b = Icc a b := inter_eq_right.mpr (Icc_subset_Icc ha.1 hb.2)
    change vK b - vK a = (eVariationOn γK (Icc 0 1 ∩ Icc a b)).toReal at hvK_d
    change v b - v a = (eVariationOn γ (Icc 0 1 ∩ Icc a b)).toReal at hv_d
    rw [hvK_d, hv_d, hinter]
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top hbv (eVariationOn.mono _ (Icc_subset_Icc ha.1 hb.2)))
      (eVariationOn_comp_projLeft_le hK ha.1 hab hb.2)
  have hvK_abs_le : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc 0 1 → t₂ ∈ Icc 0 1 →
      |vK t₁ - vK t₂| ≤ |v t₁ - v t₂| := by
    intro t₁ t₂ ht₁ ht₂
    have hmonK := variationOnFromTo.monotoneOn hbvK.locallyBoundedVariationOn h01
    have hmon := variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn h01
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_sub_comm, abs_sub_comm (v t₁),
        abs_of_nonneg (sub_nonneg.mpr (hmonK ht₁ ht₂ h12)),
        abs_of_nonneg (sub_nonneg.mpr (hmon ht₁ ht₂ h12))]
      exact hvK_sub_le ht₁ ht₂ h12
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmonK ht₂ ht₁ h21)),
        abs_of_nonneg (sub_nonneg.mpr (hmon ht₂ ht₁ h21))]
      exact hvK_sub_le ht₂ ht₁ h21
  let tOf : ℝ → ℝ := fun u ↦ if hu : u ∈ Icc 0 L then
    Classical.choose (hv_img.symm.subset hu) else 0
  have htOf_spec : ∀ u (hu : u ∈ Icc 0 L), tOf u ∈ Icc 0 1 ∧ v (tOf u) = u := by
    intro u hu
    simp only [tOf, dite_eq_left hu]
    exact Classical.choose_spec (hv_img.symm.subset hu)
  let ψ : ℝ → ℝ := fun u ↦ vK (tOf (projIcc 0 L hL u).1)
  have hψ_v : ∀ t ∈ Icc 0 1, ψ (v t) = vK t := fun t ht ↦ by
    have hvt : v t ∈ Icc 0 L := hv_img ▸ mem_image_of_mem v ht
    have hproj : (projIcc 0 L hL (v t)).1 = v t := by
      simp [projIcc_of_mem hL hvt]
    have hs := htOf_spec (v t) hvt
    have habs := hvK_abs_le hs.1 ht
    rw [hs.2, sub_self, abs_zero] at habs
    have h0 := abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    dsimp [ψ]
    rw [hproj]
    exact sub_eq_zero.mp h0
  have hψ_lip : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    let p₁ := projIcc 0 L hL u₁
    let p₂ := projIcc 0 L hL u₂
    have hs₁ := htOf_spec p₁.1 p₁.2
    have hs₂ := htOf_spec p₂.1 p₂.2
    have h1 : |vK (tOf p₁.1) - vK (tOf p₂.1)| ≤ |p₁.1 - p₂.1| := by
      simpa [hs₁.2, hs₂.2] using hvK_abs_le hs₁.1 hs₂.1
    have h2 : |p₁.1 - p₂.1| ≤ |u₁ - u₂| := by
      have hsub : ∀ x y : ℝ, x ≤ y →
          (projIcc 0 L hL y).1 - (projIcc 0 L hL x).1 ≤ y - x ∧
          (projIcc 0 L hL x).1 ≤ (projIcc 0 L hL y).1 := fun x y hxy ↦ by
        simp only [projIcc, max_def, min_def]
        constructor <;> split_ifs <;> linarith
      rcases le_total u₁ u₂ with h12 | h21
      · obtain ⟨hle, hmon⟩ := hsub u₁ u₂ h12
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmon),
          abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr h12)]
        exact hle
      · obtain ⟨hle, hmon⟩ := hsub u₂ u₁ h21
        rw [abs_of_nonneg (sub_nonneg.mpr hmon), abs_of_nonneg (sub_nonneg.mpr h21)]
        exact hle
    exact h1.trans h2
  have hψ_img : ψ '' Icc 0 L = Icc 0 LK := by
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      have hproj : (projIcc 0 L hL u).1 = u := by simp [projIcc_of_mem hL hu]
      dsimp [ψ]
      rw [hproj]
      exact hvK_img ▸ mem_image_of_mem vK (htOf_spec u hu).1
    · obtain ⟨t, ht, rfl⟩ := hvK_img.symm.subset hw
      exact ⟨v t, hv_img ▸ mem_image_of_mem v ht, hψ_v t ht⟩
  have hmeas_le : volume.restrict (Icc 0 LK) ≤ Measure.map ψ (volume.restrict (Icc 0 L)) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.map_apply hψ_lip.continuous.measurable hA,
      Measure.restrict_apply (hψ_lip.continuous.measurable hA)]
    have himg : ψ '' (ψ ⁻¹' A ∩ Icc 0 L) = A ∩ Icc 0 LK := by
      rw [image_preimage_inter, hψ_img]
    have hvol : (volume : Measure ℝ) = μH[1] := hausdorffMeasure_real.symm
    rw [← himg, hvol]
    have hlip_le := hψ_lip.hausdorffMeasure_image_le (zero_le_one' ℝ) (ψ ⁻¹' A ∩ Icc 0 L)
    simpa [← hvol] using hlip_le
  let B : Set ℝ := Set.range fun q : ℚ ↦ vK (projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)).1
  have hB_count : B.Countable := countable_range _
  have hB_zero : volume B = 0 := hB_count.measure_zero volume
  have hB_meas : MeasurableSet B := hB_count.measurableSet
  have hnotK_mem_B : ∀ t ∈ Icc 0 1, t ∉ K → vK t ∈ B := fun t ht htK ↦ by
    obtain ⟨hu_lt, hv_gt, hdisj, _⟩ := projLeft_gap hK ht htK
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (hu_lt.trans hv_gt)
    have hu_mem := projLeft_mem hK.2.1 hK.2.2.1 ht.1
    have hv_mem := projRight_mem hK.2.1 hK.2.2.2.1 ht.2
    have hq_mem : (q : ℝ) ∈ Icc 0 1 :=
      ⟨(hK.1 hu_mem.1).1.trans hq1.le, hq2.le.trans (hK.1 hv_mem.1).2⟩
    have hp_const : ∀ r ∈ uIcc t (q : ℝ), projLeft K r = projLeft K t := fun r hr ↦ by
      refine projLeft_eq_on_gap hK hu_mem.1 hdisj ?_
      rcases le_total t q with htq | hqt
      · rw [uIcc_of_le htq] at hr
        exact ⟨hu_lt.le.trans hr.1, hr.2.trans_lt hq2⟩
      · rw [uIcc_of_ge hqt] at hr
        exact ⟨hq1.le.trans hr.1, hr.2.trans_lt hv_gt⟩
    have hev0 : eVariationOn γK (Icc 0 1 ∩ uIcc t (q : ℝ)) = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun r hr s hs ↦ by
        simp only [γK, hp_const r hr.2, hp_const s hs.2, edist_self]
    have hv_eq : vK t = vK q := by
      rcases le_total t q with htq | hqt
      · have hd := variationOnFromTo.sub_right hbvK.locallyBoundedVariationOn h01 hq_mem ht
        rw [variationOnFromTo.eq_of_le _ _ htq] at hd
        change vK q - vK t = (eVariationOn γK (Icc 0 1 ∩ Icc t q)).toReal at hd
        rw [← uIcc_of_le htq, hev0, ENNReal.toReal_zero, sub_eq_zero] at hd
        exact hd.symm
      · have hd := variationOnFromTo.sub_right hbvK.locallyBoundedVariationOn h01 ht hq_mem
        rw [variationOnFromTo.eq_of_le _ _ hqt] at hd
        change vK t - vK q = (eVariationOn γK (Icc 0 1 ∩ Icc q t)).toReal at hd
        rw [← uIcc_of_ge hqt, hev0, ENNReal.toReal_zero, sub_eq_zero] at hd
        exact hd
    have hqp : (projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)).1 = (q : ℝ) := by
      simp [projIcc_of_mem zero_le_one hq_mem]
    exact ⟨q, by dsimp only; rw [hqp, hv_eq]⟩
  have hη_eq_of_not_mem_B : ∀ u ∈ Icc 0 L, ψ u ∉ B → ηK (ψ u) = η u := by
    intro u hu hnotB
    obtain ⟨t, ht, rfl⟩ := hv_img.symm.subset hu
    have htK : t ∈ K := by
      by_contra htK
      exact hnotB (hψ_v t ht ▸ hnotK_mem_B t ht htK)
    rw [hψ_v t ht]
    dsimp only [ηK, η, vK, v]
    rw [hbvK.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo h01 ht,
      hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo h01 ht]
    simp [γK, projLeft_eq_self htK]
  have hηK_cont : ContinuousOn ηK (Icc 0 LK) :=
    (hbvK.hasUnitSpeedOn_naturalParameterization hcontK zero_le_one).lipschitzOnWith.continuousOn
  have hη_cont : ContinuousOn η (Icc 0 L) :=
    (hbv.hasUnitSpeedOn_naturalParameterization hcont zero_le_one).lipschitzOnWith.continuousOn
  have hηK_maps : MapsTo ηK (Icc 0 LK) s := by
    rw [mapsTo_iff_image_subset, hbvK.image_naturalParameterization_Icc hcontK zero_le_one]
    exact hmapsK.image_subset
  have hη_maps : MapsTo η (Icc 0 L) s := by
    rw [mapsTo_iff_image_subset, hbv.image_naturalParameterization_Icc hcont zero_le_one]
    exact hmaps.image_subset
  let g : ℝ → ℝ := fun u ↦ (Metric.boundaryDist s (η u))⁻¹
  let gK : ℝ → ℝ := fun w ↦ (Metric.boundaryDist s (ηK w))⁻¹
  let gK_ext : ℝ → ℝ := fun w ↦ (Metric.boundaryDist s (ηK (projIcc 0 LK hLK w).1))⁻¹
  have hgK_ext_cont : Continuous gK_ext := by
    refine Continuous.inv₀ ((Metric.continuous_boundaryDist s).comp
      (hηK_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun w ↦ (projIcc 0 LK hLK w).2)) fun w ↦ ?_
    exact (Metric.boundaryDist_pos_of_isOpen hs hne (hηK_maps (projIcc 0 LK hLK w).2)).ne'
  let F : ℝ → ℝ≥0∞ := fun w ↦ if w ∈ B then 0 else ENNReal.ofReal (gK_ext w)
  have hF_meas : Measurable F := Measurable.ite hB_meas measurable_const
    (ENNReal.continuous_ofReal.comp hgK_ext_cont).measurable
  have hB_ae : ∀ᵐ w ∂volume, w ∉ B := ae_iff.mpr (by simpa using hB_zero)
  have hF_ae : F =ᵐ[volume.restrict (Icc 0 LK)] fun w ↦ ENNReal.ofReal (gK w) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      hB_ae.filter_mono (ae_mono Measure.restrict_le_self)] with w hwIcc hwB
    simp [F, gK_ext, gK, hwB, projIcc_of_mem hLK hwIcc]
  have hF_le_g : ∀ u ∈ Icc 0 L, F (ψ u) ≤ ENNReal.ofReal (g u) := by
    intro u hu
    by_cases hψB : ψ u ∈ B
    · simp [F, hψB]
    · have hψ_mem : ψ u ∈ Icc 0 LK := hψ_img ▸ mem_image_of_mem ψ hu
      simp [F, gK_ext, g, hψB, projIcc_of_mem hLK hψ_mem, hη_eq_of_not_mem_B u hu hψB]
  have hlint_le : ∫⁻ w in Icc 0 LK, ENNReal.ofReal (gK w) ≤
      ∫⁻ u in Icc 0 L, ENNReal.ofReal (g u) := by
    calc ∫⁻ w in Icc 0 LK, ENNReal.ofReal (gK w)
        = ∫⁻ w in Icc 0 LK, F w := lintegral_congr_ae hF_ae.symm
      _ ≤ ∫⁻ w, F w ∂(Measure.map ψ (volume.restrict (Icc 0 L))) :=
          lintegral_mono' hmeas_le le_rfl
      _ = ∫⁻ u in Icc 0 L, F (ψ u) :=
          lintegral_map hF_meas hψ_lip.continuous.measurable
      _ ≤ ∫⁻ u in Icc 0 L, ENNReal.ofReal (g u) :=
          lintegral_mono_ae
            ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hF_le_g))
  have hgK_cont : ContinuousOn gK (Icc 0 LK) :=
    ((Metric.continuous_boundaryDist s).comp_continuousOn hηK_cont).inv₀ fun w hw ↦
      (Metric.boundaryDist_pos_of_isOpen hs hne (hηK_maps hw)).ne'
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    ((Metric.continuous_boundaryDist s).comp_continuousOn hη_cont).inv₀ fun u hu ↦
      (Metric.boundaryDist_pos_of_isOpen hs hne (hη_maps hu)).ne'
  have hlenK_eq : quasihyperbolicCurveLength s γK 0 1 = ∫ w in Icc 0 LK, gK w := by
    rw [quasihyperbolicCurveLength_eq_integral zero_le_one hbvK,
      intervalIntegral.integral_of_le hLK]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  have hlen_eq : quasihyperbolicCurveLength s γ 0 1 = ∫ u in Icc 0 L, g u := by
    rw [quasihyperbolicCurveLength_eq_integral zero_le_one hbv,
      intervalIntegral.integral_of_le hL]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  have hnonneg_g : ∀ u, 0 ≤ g u := fun _ ↦ inv_nonneg.mpr (Metric.boundaryDist_nonneg s _)
  have hnonneg_gK : ∀ w, 0 ≤ gK w := fun _ ↦ inv_nonneg.mpr (Metric.boundaryDist_nonneg s _)
  rw [hlenK_eq, hlen_eq,
    ← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Icc fun u _ ↦ hnonneg_g u),
    ofReal_integral_eq_lintegral_ofReal hgK_cont.integrableOn_Icc (Eventually.of_forall hnonneg_gK),
    ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc (Eventually.of_forall hnonneg_g)]
  exact hlint_le

end LoopErasure

section ShortArcExistence

variable {M : Type*} [MetricSpace M]
variable {s : Set M} [hs : Fact (IsOpen s)] [hconn : Fact (IsRectifiablyConnected s)]
variable [hne : Fact sᶜ.Nonempty]

/-- **Remark 2.2**: in a rectifiably connected open proper subset $s \subsetneq M$ of a metric
space $M$, for any two points $x, y \in s$ and any $h > 0$, there exists a quasihyperbolic
$h$-short arc $\alpha : x \curvearrowright y$. -/
theorem exists_quasihyperbolicShortArc (x y : QuasihyperbolicPoint s) {h : ℝ} (hh : 0 < h) :
    ∃ α : QuasihyperbolicArc s x y, IsQuasihyperbolicShortArc α h := by
  rcases eq_or_ne x y with rfl | _
  · refine ⟨QuasihyperbolicArc.refl x, ?_⟩
    rw [isQuasihyperbolicShortArc_iff]
    have hlen0 : (QuasihyperbolicArc.refl x).length = 0 := by
      rw [← (QuasihyperbolicArc.refl x).coord_end]
      exact (QuasihyperbolicArc.refl x).coord_start
    exact ⟨hh.le, by rw [hlen0]; linarith [dist_nonneg (x := x) (y := x)]⟩
  obtain ⟨γ, hγ0, hγ1, hγ_cont, hγ_bv, hγ_maps, hγ_len_real⟩ :=
    exists_curve_quasihyperbolicCurveLength_lt hconn.out x.property y.property hh
  rw [← dist_quasihyperbolicPoint_eq] at hγ_len_real
  obtain ⟨K, hK_min⟩ := exists_minimal_isLoopSet hγ_cont
  have hK : IsLoopSet γ K := hK_min.prop
  let γK : ℝ → M := fun t ↦ γ (projLeft K t)
  have hcontK : ContinuousOn γK (Icc 0 1) := continuousOn_comp_projLeft hK hγ_cont
  have hbvK : BoundedVariationOn γK (Icc 0 1) :=
    ne_top_of_le_ne_top hγ_bv (eVariationOn_comp_projLeft_le hK le_rfl zero_le_one le_rfl)
  have hmapsK : MapsTo γK (Icc 0 1) s := fun t ht ↦
    hγ_maps (hK.1 (projLeft_mem hK.2.1 hK.2.2.1 ht.1).1)
  let LK : ℝ := (eVariationOn γK (Icc 0 1)).toReal
  let γ' : ℝ → M := naturalParameterization γK (Icc 0 1) 0
  have hunit : HasUnitSpeedOn γ' (Icc 0 LK) :=
    hbvK.hasUnitSpeedOn_naturalParameterization hcontK zero_le_one
  have hev_γ' : eVariationOn γ' (Icc 0 LK) = eVariationOn γK (Icc 0 1) :=
    hbvK.eVariationOn_naturalParameterization hcontK zero_le_one
  have hbv_γ' : BoundedVariationOn γ' (Icc 0 LK) := by
    rw [BoundedVariationOn, hev_γ']; exact hbvK
  have hmaps_γ' : MapsTo γ' (Icc 0 LK) s := by
    rw [mapsTo_iff_image_subset, hbvK.image_naturalParameterization_Icc hcontK zero_le_one]
    exact hmapsK.image_subset
  let α : QuasihyperbolicArc s x y := {
    domEnd := LK
    domEnd_nonneg := ENNReal.toReal_nonneg
    param := γ'
    continuousOn := hunit.lipschitzOnWith.continuousOn
    boundedVariationOn := hbv_γ'
    mapsTo := hmaps_γ'
    param_zero := by
      have h0 := hbvK.locallyBoundedVariationOn.naturalParameterization_zero
        (left_mem_Icc.mpr zero_le_one)
      simpa [γK, projLeft_eq_self hK.2.2.1, hγ0] using h0
    param_end := by
      have h1 := hbvK.naturalParameterization_toReal_eVariationOn zero_le_one
      simpa [γK, projLeft_eq_self hK.2.2.2.1, hγ1] using h1
    injOn := injOn_naturalParameterization_of_minimal hK_min hγ_cont hγ_bv
  }
  have hlen_α : α.length = quasihyperbolicCurveLength s γK 0 1 := by
    rw [QuasihyperbolicArc.length_eq]
    change quasihyperbolicCurveLength s γ' 0 LK = quasihyperbolicCurveLength s γK 0 1
    rw [quasihyperbolicCurveLength_eq_integral ENNReal.toReal_nonneg hbv_γ',
      quasihyperbolicCurveLength_eq_integral zero_le_one hbvK, hev_γ']
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ENNReal.toReal_nonneg] at hu
    have hvar : variationOnFromTo γ' (Icc 0 LK) 0 u = u := by
      have h1 := (hasConstantSpeedOnWith_iff_variationOnFromTo_eq.mp hunit).2
        (left_mem_Icc.mpr ENNReal.toReal_nonneg) hu
      simpa using h1
    conv_lhs => rw [← hvar,
      hbv_γ'.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
        (left_mem_Icc.mpr ENNReal.toReal_nonneg) hu]
  have hlenK_le := quasihyperbolicCurveLength_comp_projLeft_le hs.out hne.out hK hγ_cont hγ_bv
    hγ_maps
  refine ⟨α, ?_⟩
  rw [isQuasihyperbolicShortArc_iff]
  exact ⟨hh.le, by linarith⟩

end ShortArcExistence

end Papers.arxiv_2409_12006

