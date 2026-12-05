module

public import Papers.arxiv_2408_14327.CollapsedGibbs
public import Papers.arxiv_2408_14327.Identifiability
public import Papers.arxiv_2408_14327.ParameterContraction

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Constructs a concrete, non-degenerate witness `(fork3DRT, witnessParam, witnessPrior)` with
`K = 3` topics, `V = 3` vocabulary words, `I = 2` leaves, and uniform depth `J = 2`, proving
unconditionally that all standing and local regularity assumptions (`HasGeTwoChildren`,
`HasUniformDepth 2`, `AssumpA1`, `AssumpA2`, `AssumpA1'`, `AssumpB1`, `AssumpB2`, `AssumpC1`,
`AssumpC2`, `NoExternalTopicInPolytope`, and the continuous prior small-ball/independence
conditions of Theorems 3 and 5) hold simultaneously.
-/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory ProbabilityTheory Convexity Filter
open scoped ENNReal NNReal

/-! ### 1. Non-Degenerate 3-Node Fork DRT (`K = 3, I = 2, J = 2`) -/

/-- Digraph on `Fin 3` with directed edges `0 → 1` and `0 → 2`. -/
@[expose] def fork3Digraph : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ (v = 1 ∨ v = 2)

@[simp] theorem fork3Digraph_adj (u v : Fin 3) :
    fork3Digraph.Adj u v ↔ u = 0 ∧ (v = 1 ∨ v = 2) := Iff.rfl

/-- `fork3Digraph` equipped with its `DRT` proof. -/
@[expose] def fork3DRT : DRT (Fin 3) :=
  ⟨fork3Digraph, isDRT_fin_of_lt fork3Digraph 0
    (by intro u v ⟨hu, hv⟩; subst hu; rcases hv with rfl | rfl <;> decide)
    (by intro u₁ u₂ v ⟨h1, _⟩ ⟨h2, _⟩; exact h1.trans h2.symm)
    (by intro u ⟨_, hr⟩; rcases hr with h | h <;> exact absurd h (by decide))
    (by intro v hv; fin_cases v
        · rfl
        · exact absurd (⟨rfl, Or.inl rfl⟩ : fork3Digraph.Adj 0 1) (hv 0)
        · exact absurd (⟨rfl, Or.inr rfl⟩ : fork3Digraph.Adj 0 2) (hv 0))⟩

theorem fork3DRT_digraph : fork3DRT.digraph = fork3Digraph := rfl

theorem fork3DRT_root : fork3DRT.root = 0 := by
  symm
  refine fork3DRT.eq_root_of_isSource fun u huv ↦ ?_
  rcases huv.2 with h | h <;> exact absurd h (by decide)

theorem fork3DRT_isSink_iff (v : Fin 3) : fork3DRT.digraph.IsSink v ↔ v = 1 ∨ v = 2 := by
  rw [fork3DRT_digraph, Digraph.isSink_iff]
  constructor
  · intro h
    fin_cases v
    · exact absurd (⟨rfl, Or.inl rfl⟩ : fork3Digraph.Adj 0 1) (h 1)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) w ⟨hw, _⟩ <;> exact absurd hw (by decide)

theorem fork3DRT_leafCount : fork3DRT.digraph.leafCount = 2 := by
  have hset : fork3DRT.digraph.leafSet = ({1, 2} : Set (Fin 3)) := by
    ext v; exact fork3DRT_isSink_iff v
  rw [Digraph.leafCount_def, hset]
  have h12 : ({1, 2} : Set (Fin 3)) = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [h12, Set.ncard_coe_finset]
  decide

theorem fork3DRT_hasGeTwoChildren : HasGeTwoChildren fork3DRT.digraph := by
  rw [hasGeTwoChildren_iff]
  intro v hv
  have hv0 : v = 0 := by
    fin_cases v
    · rfl
    · exact absurd ((fork3DRT_isSink_iff 1).mpr (Or.inl rfl)) hv
    · exact absurd ((fork3DRT_isSink_iff 2).mpr (Or.inr rfl)) hv
  subst hv0
  have hset : fork3DRT.digraph.outNeighborSet 0 = ({1, 2} : Set (Fin 3)) := by
    rw [Digraph.outNeighborSet_def]
    ext w
    simp [fork3DRT_digraph]
  rw [hset]
  have h12 : ({1, 2} : Set (Fin 3)) = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [h12, Set.ncard_coe_finset]
  decide

private lemma fork3DRT_pathVertexFinset_one :
    fork3DRT.pathVertexFinset 1 = ({0, 1} : Finset (Fin 3)) := by
  have h0 : (0 : Fin 3) ∈ fork3DRT.pathVertexList 1 := by
    rw [← fork3DRT_root]; exact fork3DRT.root_mem_pathVertexList 1
  have h1 : (1 : Fin 3) ∈ fork3DRT.pathVertexList 1 := fork3DRT.self_mem_pathVertexList 1
  have hnot2 : (2 : Fin 3) ∉ fork3DRT.pathVertexList 1 := by
    intro h2
    have hreach : Relation.ReflTransGen fork3DRT.digraph.Adj 2 1 :=
      (fork3DRT.mem_pathVertexList_iff_reflTransGen).mp h2
    rcases Relation.ReflTransGen.cases_head hreach with h | ⟨w, hw, _⟩
    · exact absurd h (by decide)
    · exact absurd hw.1 (by decide)
  ext v
  rw [DRT.mem_pathVertexFinset_iff]
  fin_cases v
  · exact ⟨fun _ ↦ by simp, fun _ ↦ h0⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ h1⟩
  · exact ⟨fun h ↦ absurd h hnot2, fun h ↦ absurd h (by decide)⟩

private lemma fork3DRT_pathVertexFinset_two :
    fork3DRT.pathVertexFinset 2 = ({0, 2} : Finset (Fin 3)) := by
  have h0 : (0 : Fin 3) ∈ fork3DRT.pathVertexList 2 := by
    rw [← fork3DRT_root]; exact fork3DRT.root_mem_pathVertexList 2
  have h2 : (2 : Fin 3) ∈ fork3DRT.pathVertexList 2 := fork3DRT.self_mem_pathVertexList 2
  have hnot1 : (1 : Fin 3) ∉ fork3DRT.pathVertexList 2 := by
    intro h1
    have hreach : Relation.ReflTransGen fork3DRT.digraph.Adj 1 2 :=
      (fork3DRT.mem_pathVertexList_iff_reflTransGen).mp h1
    rcases Relation.ReflTransGen.cases_head hreach with h | ⟨w, hw, _⟩
    · exact absurd h (by decide)
    · exact absurd hw.1 (by decide)
  ext v
  rw [DRT.mem_pathVertexFinset_iff]
  fin_cases v
  · exact ⟨fun _ ↦ by simp, fun _ ↦ h0⟩
  · exact ⟨fun h ↦ absurd h hnot1, fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ h2⟩

theorem fork3DRT_hasUniformDepth : fork3DRT.HasUniformDepth 2 := by
  rw [DRT.hasUniformDepth_iff]
  intro l
  have hlen : fork3DRT.pathLength l.1 = (fork3DRT.pathVertexFinset l.1).card := by
    rw [DRT.pathLength_def, DRT.pathVertexFinset_def]
    have hnd : (fork3DRT.pathVertexList l.1).Nodup := fork3DRT.pathVertexList_nodup l.1
    have heq : (Set.toFinite {u | u ∈ fork3DRT.pathVertexList l.1}).toFinset =
        (fork3DRT.pathVertexList l.1).toFinset := by
      ext u; simp
    rw [heq, List.toFinset_card_of_nodup hnd]
  rw [hlen]
  rcases (fork3DRT_isSink_iff l.1).mp l.2 with h | h <;> rw [h]
  · rw [fork3DRT_pathVertexFinset_one]; decide
  · rw [fork3DRT_pathVertexFinset_two]; decide

/-! ### 2. Interior-Simplex Topic Map and Continuous Product-Uniform Prior -/

private noncomputable def clampBox (r : ℝ) : ℝ := max (-1 / 16 : ℝ) (min (1 / 16 : ℝ) r)

private lemma continuous_clampBox : Continuous clampBox :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampBox_mem (r : ℝ) : clampBox r ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampBox_abs_le (r : ℝ) : |clampBox r| ≤ |r| := by
  unfold clampBox
  rcases le_total r (1 / 16 : ℝ) with h1 | h1 <;> rcases le_total (-1 / 16 : ℝ) r with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2]
  · rw [min_eq_right h1, max_eq_left h2, abs_of_neg (by norm_num), abs_of_neg (by linarith)]
    linarith
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by norm_num),
      abs_of_nonneg (by linarith)]
    linarith
  · linarith

private lemma clampBox_eq_self {r : ℝ} (hr : r ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    clampBox r = r := by
  unfold clampBox
  rw [min_eq_right hr.2, max_eq_right hr.1]

private noncomputable def witnessBaseCoord (u v : Fin 3) : ℝ :=
  if u = v then 1 / 2 else 1 / 4

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private noncomputable def witnessPerturbTopicMap (p : Fin 3 → ℝ × ℝ) : TopicMap 3 3 where
  toFun u := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun v ↦
    if v = 0 then witnessBaseCoord u 0 + clampBox (p u).1
    else if v = 1 then witnessBaseCoord u 1 + clampBox (p u).2
    else witnessBaseCoord u 2 - clampBox (p u).1 - clampBox (p u).2
  injective u₁ u₂ heq := by
    have hc0 : witnessBaseCoord u₁ 0 + clampBox (p u₁).1 =
        witnessBaseCoord u₂ 0 + clampBox (p u₂).1 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) heq
    have hc1 : witnessBaseCoord u₁ 1 + clampBox (p u₁).2 =
        witnessBaseCoord u₂ 1 + clampBox (p u₂).2 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) heq
    rcases fin3_cases u₁ with rfl | rfl | rfl <;> rcases fin3_cases u₂ with rfl | rfl | rfl
    · rfl
    · exfalso; simp [witnessBaseCoord] at hc0
      linarith [(clampBox_mem (p 0).1).1, (clampBox_mem (p 1).1).2]
    · exfalso; simp [witnessBaseCoord] at hc0
      linarith [(clampBox_mem (p 0).1).1, (clampBox_mem (p 2).1).2]
    · exfalso; simp [witnessBaseCoord] at hc0
      linarith [(clampBox_mem (p 1).1).2, (clampBox_mem (p 0).1).1]
    · rfl
    · exfalso; simp [witnessBaseCoord] at hc1
      linarith [(clampBox_mem (p 1).2).1, (clampBox_mem (p 2).2).2]
    · exfalso; simp [witnessBaseCoord] at hc0
      linarith [(clampBox_mem (p 2).1).2, (clampBox_mem (p 0).1).1]
    · exfalso; simp [witnessBaseCoord] at hc1
      linarith [(clampBox_mem (p 2).2).2, (clampBox_mem (p 1).2).1]
    · rfl
  mem_simplex u := by
    rw [Metric.mem_euclideanStdSimplex_iff]
    have hm := clampBox_mem (p u).1
    have hn := clampBox_mem (p u).2
    refine ⟨fun v ↦ ?_, ?_⟩
    · rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl <;>
        simp [witnessBaseCoord] <;> linarith [hm.1, hm.2, hn.1, hn.2]
    · simp only [Fin.sum_univ_three]
      change (witnessBaseCoord u 0 + clampBox (p u).1) +
        (witnessBaseCoord u 1 + clampBox (p u).2) +
        (witnessBaseCoord u 2 - clampBox (p u).1 - clampBox (p u).2) = 1
      rcases fin3_cases u with rfl | rfl | rfl <;> simp [witnessBaseCoord] <;> ring

private lemma witnessPerturbTopicMap_apply_coord (p : Fin 3 → ℝ × ℝ) (u : Fin 3) :
    (witnessPerturbTopicMap p u 0 = witnessBaseCoord u 0 + clampBox (p u).1) ∧
    (witnessPerturbTopicMap p u 1 = witnessBaseCoord u 1 + clampBox (p u).2) ∧
    (witnessPerturbTopicMap p u 2 =
      witnessBaseCoord u 2 - clampBox (p u).1 - clampBox (p u).2) :=
  ⟨rfl, rfl, rfl⟩

private lemma witnessPerturbTopicMap_assumpC1 (p : Fin 3 → ℝ × ℝ) :
    AssumpC1 (1 / 8 : ℝ) (witnessPerturbTopicMap p) := by
  rw [assumpC1_iff]
  intro u v
  have hm := clampBox_mem (p u).1
  have hn := clampBox_mem (p u).2
  have hc := witnessPerturbTopicMap_apply_coord p u
  rcases fin3_cases v with rfl | rfl | rfl
  · rw [hc.1]
    rcases fin3_cases u with rfl | rfl | rfl <;> simp [witnessBaseCoord] <;> linarith [hm.1]
  · rw [hc.2.1]
    rcases fin3_cases u with rfl | rfl | rfl <;> simp [witnessBaseCoord] <;> linarith [hn.1]
  · rw [hc.2.2]
    rcases fin3_cases u with rfl | rfl | rfl <;> simp [witnessBaseCoord] <;>
      linarith [hm.2, hn.2]

private noncomputable instance instFintypeFork3Leaf : Fintype fork3DRT.Leaf := Fintype.ofFinite _

private noncomputable def witnessPerturbPathProb (t : ℝ) :
    Convexity.StdSimplex ℝ fork3DRT.Leaf where
  weights :=
    Finsupp.equivFunOnFinite.symm fun l ↦
      if l.1 = 1 then 1 / 2 + clampBox t else 1 / 2 - clampBox t
  nonneg l := by
    change 0 ≤ if l.1 = 1 then 1 / 2 + clampBox t else 1 / 2 - clampBox t
    have ht := clampBox_mem t
    split_ifs <;> linarith [ht.1, ht.2]
  total := by
    have hl1 : fork3DRT.digraph.IsSink (1 : Fin 3) := (fork3DRT_isSink_iff 1).mpr (Or.inl rfl)
    have hl2 : fork3DRT.digraph.IsSink (2 : Fin 3) := (fork3DRT_isSink_iff 2).mpr (Or.inr rfl)
    let l₁ : fork3DRT.Leaf := ⟨1, hl1⟩
    let l₂ : fork3DRT.Leaf := ⟨2, hl2⟩
    have hfin : (Finset.univ : Finset fork3DRT.Leaf) = {l₁, l₂} := by
      ext l
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (fork3DRT_isSink_iff l.1).mp l.2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have hne : l₁ ≠ l₂ := fun h ↦ by
      have h12 : (1 : Fin 3) = 2 := congrArg Subtype.val h
      exact absurd h12 (by decide)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), hfin, Finset.sum_pair hne]
    change (if (1 : Fin 3) = 1 then 1 / 2 + clampBox t else 1 / 2 - clampBox t) +
      (if (2 : Fin 3) = 1 then 1 / 2 + clampBox t else 1 / 2 - clampBox t) = 1
    norm_num

private lemma witnessPerturbPathProb_apply (t : ℝ) (l : fork3DRT.Leaf) :
    (witnessPerturbPathProb t).weights l =
      if l.1 = 1 then 1 / 2 + clampBox t else 1 / 2 - clampBox t :=
  rfl

private lemma witnessPerturbPathProb_assumpC2 (t : ℝ) :
    AssumpC2 (7 / 16 : ℝ) (witnessPerturbPathProb t) := by
  rw [assumpC2_iff]
  intro l
  have ht := clampBox_mem t
  rw [witnessPerturbPathProb_apply]
  split_ifs <;> linarith [ht.1, ht.2]

private noncomputable def witnessToParam (pt : (Fin 3 → ℝ × ℝ) × ℝ) :
    FixedTreeParam fork3DRT 3 where
  topicMap := witnessPerturbTopicMap pt.1
  pathProb := witnessPerturbPathProb pt.2

private lemma continuous_witnessToParam : Continuous witnessToParam := by
  rw [continuous_induced_rng]
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun u ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun v ↦ ?_)
    fin_cases v
    · change Continuous fun pt : (Fin 3 → ℝ × ℝ) × ℝ ↦
        witnessBaseCoord u 0 + clampBox (pt.1 u).1
      exact continuous_const.add (continuous_clampBox.comp ((continuous_fst).comp
        ((continuous_apply u).comp continuous_fst)))
    · change Continuous fun pt : (Fin 3 → ℝ × ℝ) × ℝ ↦
        witnessBaseCoord u 1 + clampBox (pt.1 u).2
      exact continuous_const.add (continuous_clampBox.comp ((continuous_snd).comp
        ((continuous_apply u).comp continuous_fst)))
    · change Continuous fun pt : (Fin 3 → ℝ × ℝ) × ℝ ↦
        witnessBaseCoord u 2 - clampBox (pt.1 u).1 - clampBox (pt.1 u).2
      exact (continuous_const.sub (continuous_clampBox.comp ((continuous_fst).comp
        ((continuous_apply u).comp continuous_fst)))).sub
        (continuous_clampBox.comp ((continuous_snd).comp
          ((continuous_apply u).comp continuous_fst)))
  · refine continuous_pi fun l ↦ ?_
    have heq : (fun pt : (Fin 3 → ℝ × ℝ) × ℝ ↦ (witnessToParam pt).pathProb.weights l) =
        fun pt ↦ if l.1 = 1 then 1 / 2 + clampBox pt.2 else 1 / 2 - clampBox pt.2 := by
      ext pt; exact witnessPerturbPathProb_apply pt.2 l
    rw [heq]
    split_ifs
    · exact continuous_const.add (continuous_clampBox.comp continuous_snd)
    · exact continuous_const.sub (continuous_clampBox.comp continuous_snd)

/-- Reference parameter `ω* = witnessToParam (0, 0)` on `fork3DRT` with `V = 3`. -/
noncomputable def witnessParam : FixedTreeParam fork3DRT 3 :=
  witnessToParam (0, 0)

private lemma witnessParam_topic_coord (u v : Fin 3) :
    witnessParam.topicMap u v = witnessBaseCoord u v := by
  have hc0 : clampBox (0 : ℝ) = 0 := clampBox_eq_self (by norm_num)
  have hc := witnessPerturbTopicMap_apply_coord 0 u
  change witnessPerturbTopicMap 0 u v = witnessBaseCoord u v
  rcases fin3_cases v with rfl | rfl | rfl <;> simp [hc, hc0]

private lemma mem_extremePoints_pair_left {V : ℕ} {a b : EuclideanSpace ℝ (Fin V)} {i : Fin V}
    (hlt : b i < a i) :
    a ∈ (convexHull ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin V)))).extremePoints ℝ := by
  rw [convexHull_pair]
  refine ⟨left_mem_segment ℝ a b, fun x hx y hy hxy ↦ ?_⟩
  rw [segment_eq_image] at hx hy
  rw [openSegment_eq_image] at hxy
  obtain ⟨t₁, ht₁, rfl⟩ := hx
  obtain ⟨t₂, ht₂, rfl⟩ := hy
  obtain ⟨s, hs, hcomb⟩ := hxy
  have hcomb_i :
      (1 - s) * ((1 - t₁) * a i + t₁ * b i) + s * ((1 - t₂) * a i + t₂ * b i) = a i := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin V) ↦ z i) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    linarith
  have hdiff_pos : 0 < a i - b i := sub_pos.mpr hlt
  have hzero : ((1 - s) * t₁ + s * t₂) * (a i - b i) = 0 := by linarith
  have hcoeff0 : (1 - s) * t₁ + s * t₂ = 0 := (mul_eq_zero.mp hzero).resolve_right hdiff_pos.ne'
  have ht1_nn : 0 ≤ (1 - s) * t₁ := mul_nonneg (sub_nonneg.mpr hs.2.le) ht₁.1
  have ht2_nn : 0 ≤ s * t₂ := mul_nonneg hs.1.le ht₂.1
  have h1 : (1 - s) * t₁ = 0 := by linarith
  have ht1_0 : t₁ = 0 := (mul_eq_zero.mp h1).resolve_left (sub_pos.mpr hs.2).ne'
  simp [ht1_0]

theorem witnessParam_assumpA1 : AssumpA1 fork3DRT witnessParam.topicMap := by
  rw [assumpA1_iff]
  intro l u hu
  have hmem : u ∈ fork3DRT.pathVertexFinset l.1 := (DRT.mem_pathVertexFinset_iff _).mpr hu
  have hsub : componentPolytope fork3DRT witnessParam.topicMap l =
      convexHull ℝ ({witnessParam.topicMap 0, witnessParam.topicMap l.1} : Set _) := by
    rw [componentPolytope_def]
    congr 1
    ext θ
    simp only [mem_componentVertices_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases (fork3DRT_isSink_iff l.1).mp l.2 with hl | hl
      · have hw' : w ∈ ({0, 1} : Finset (Fin 3)) := by
          rw [← fork3DRT_pathVertexFinset_one, ← hl]; exact (DRT.mem_pathVertexFinset_iff _).mpr hw
        rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hw'', hl]; exact Or.inr rfl
      · have hw' : w ∈ ({0, 2} : Finset (Fin 3)) := by
          rw [← fork3DRT_pathVertexFinset_two, ← hl]; exact (DRT.mem_pathVertexFinset_iff _).mpr hw
        rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hw'', hl]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨0, ?_, rfl⟩
        rw [← fork3DRT_root]; exact fork3DRT.root_mem_pathVertexList l.1
      · exact ⟨l.1, fork3DRT.self_mem_pathVertexList l.1, rfl⟩
  rw [hsub]
  have hu_pair : witnessParam.topicMap u = witnessParam.topicMap 0 ∨
      witnessParam.topicMap u = witnessParam.topicMap l.1 := by
    rcases (fork3DRT_isSink_iff l.1).mp l.2 with hl | hl
    · have hw' : u ∈ ({0, 1} : Finset (Fin 3)) := by
        rw [← fork3DRT_pathVertexFinset_one, ← hl]; exact hmem
      rcases Finset.mem_insert.mp hw' with rfl | hu''
      · exact Or.inl rfl
      · rw [Finset.mem_singleton.mp hu'', hl]; exact Or.inr rfl
    · have hw' : u ∈ ({0, 2} : Finset (Fin 3)) := by
        rw [← fork3DRT_pathVertexFinset_two, ← hl]; exact hmem
      rcases Finset.mem_insert.mp hw' with rfl | hu''
      · exact Or.inl rfl
      · rw [Finset.mem_singleton.mp hu'', hl]; exact Or.inr rfl
  rcases hu_pair with heq | heq <;> rw [heq]
  · refine mem_extremePoints_pair_left (i := 0) ?_
    rw [witnessParam_topic_coord 0 0, witnessParam_topic_coord l.1 0]
    rcases (fork3DRT_isSink_iff l.1).mp l.2 with hl | hl <;> rw [hl] <;>
      simp [witnessBaseCoord] <;> norm_num
  · rw [Set.pair_comm]
    refine mem_extremePoints_pair_left (i := l.1) ?_
    rw [witnessParam_topic_coord 0 l.1, witnessParam_topic_coord l.1 l.1]
    rcases (fork3DRT_isSink_iff l.1).mp l.2 with hl | hl <;> rw [hl] <;>
      simp [witnessBaseCoord] <;> norm_num

theorem witnessParam_noExternalTopic :
    NoExternalTopicInPolytope fork3DRT witnessParam.topicMap := by
  rw [noExternalTopicInPolytope_iff]
  intro l u hu hmem
  have hl_cases := (fork3DRT_isSink_iff l.1).mp l.2
  have h0_mem : (0 : Fin 3) ∈ fork3DRT.pathVertexList l.1 := by
    rw [← fork3DRT_root]; exact fork3DRT.root_mem_pathVertexList l.1
  have hl_mem : l.1 ∈ fork3DRT.pathVertexList l.1 := fork3DRT.self_mem_pathVertexList l.1
  rcases hl_cases with hl1 | hl2
  · have hu2 : u = 2 := by
      fin_cases u
      · exact absurd h0_mem hu
      · exact absurd (hl1 ▸ hl_mem) hu
      · rfl
    subst hu2
    have hpoly_sub : componentPolytope fork3DRT witnessParam.topicMap l ⊆
        {y : EuclideanSpace ℝ (Fin 3) | y 2 = 1 / 4} := by
      rw [componentPolytope_def, componentVertices_def]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩
        have hw := fork3DRT.pathVertex_mem l.1 j
        have hw' : fork3DRT.pathVertex l.1 j ∈ ({0, 1} : Finset (Fin 3)) := by
          rw [← fork3DRT_pathVertexFinset_one, ← hl1]; exact (DRT.mem_pathVertexFinset_iff _).mpr hw
        change witnessParam.topicMap (fork3DRT.pathVertex l.1 j) 2 = 1 / 4
        rw [witnessParam_topic_coord]
        rcases Finset.mem_insert.mp hw' with h0 | h1
        · rw [h0]; simp [witnessBaseCoord]
        · rw [Finset.mem_singleton.mp h1]; simp [witnessBaseCoord]
      · refine convex_iff_forall_pos.mpr fun x hx y hy a b _ _ hab ↦ ?_
        change (a • x + b • y) 2 = 1 / 4
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show x 2 = 1 / 4 from hx, show y 2 = 1 / 4 from hy]
        linarith
    have hval : (witnessParam.topicMap 2) 2 = 1 / 4 := hpoly_sub hmem
    rw [witnessParam_topic_coord] at hval
    simp [witnessBaseCoord] at hval
  · have hu1 : u = 1 := by
      fin_cases u
      · exact absurd h0_mem hu
      · rfl
      · exact absurd (hl2 ▸ hl_mem) hu
    subst hu1
    have hpoly_sub : componentPolytope fork3DRT witnessParam.topicMap l ⊆
        {y : EuclideanSpace ℝ (Fin 3) | y 1 = 1 / 4} := by
      rw [componentPolytope_def, componentVertices_def]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩
        have hw := fork3DRT.pathVertex_mem l.1 j
        have hw' : fork3DRT.pathVertex l.1 j ∈ ({0, 2} : Finset (Fin 3)) := by
          rw [← fork3DRT_pathVertexFinset_two, ← hl2]; exact (DRT.mem_pathVertexFinset_iff _).mpr hw
        change witnessParam.topicMap (fork3DRT.pathVertex l.1 j) 1 = 1 / 4
        rw [witnessParam_topic_coord]
        rcases Finset.mem_insert.mp hw' with h0 | h2
        · rw [h0]; simp [witnessBaseCoord]
        · rw [Finset.mem_singleton.mp h2]; simp [witnessBaseCoord]
      · refine convex_iff_forall_pos.mpr fun x hx y hy a b _ _ hab ↦ ?_
        change (a • x + b • y) 1 = 1 / 4
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show x 1 = 1 / 4 from hx, show y 1 = 1 / 4 from hy]
        linarith
    have hval : (witnessParam.topicMap 1) 1 = 1 / 4 := hpoly_sub hmem
    rw [witnessParam_topic_coord] at hval
    simp [witnessBaseCoord] at hval

theorem witnessParam_assumpA2 : AssumpA2 fork3DRT witnessParam.topicMap :=
  witnessParam_noExternalTopic.assumpA2

theorem witnessParam_assumpA1' : AssumpA1' fork3DRT witnessParam.topicMap := by
  rw [assumpA1'_iff]
  intro l₁ l₂ hne
  have hle_span : ∀ l : fork3DRT.Leaf,
      affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l) =
        affineSpan ℝ ({witnessParam.topicMap 0, witnessParam.topicMap l.1} : Set _) := by
    intro l
    rw [componentPolytope_def, affineSpan_convexHull]
    congr 1
    ext θ
    simp only [mem_componentVertices_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases (fork3DRT_isSink_iff l.1).mp l.2 with hl | hl
      · have hw' : w ∈ ({0, 1} : Finset (Fin 3)) := by
          rw [← fork3DRT_pathVertexFinset_one, ← hl]; exact (DRT.mem_pathVertexFinset_iff _).mpr hw
        rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hw'', hl]; exact Or.inr rfl
      · have hw' : w ∈ ({0, 2} : Finset (Fin 3)) := by
          rw [← fork3DRT_pathVertexFinset_two, ← hl]; exact (DRT.mem_pathVertexFinset_iff _).mpr hw
        rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hw'', hl]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨0, ?_, rfl⟩
        rw [← fork3DRT_root]; exact fork3DRT.root_mem_pathVertexList l.1
      · exact ⟨l.1, fork3DRT.self_mem_pathVertexList l.1, rfl⟩
  have hdir_span : ∀ l : fork3DRT.Leaf,
      (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l)).direction =
        Submodule.span ℝ {witnessParam.topicMap l.1 - witnessParam.topicMap 0} := by
    intro l
    rw [hle_span l, direction_affineSpan]
    ext v
    simp only [vectorSpan_pair, Submodule.mem_span_singleton, vsub_eq_sub]
    constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨-a, by rw [neg_smul, ← smul_neg, neg_sub]⟩
  have hfinrank1 : ∀ l : fork3DRT.Leaf,
      Module.finrank ℝ
        (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l)).direction = 1 := by
    intro l
    rw [hdir_span l]
    refine finrank_span_singleton ?_
    rw [sub_ne_zero]
    apply witnessParam.topicMap.injective.ne
    rcases (fork3DRT_isSink_iff l.1).mp l.2 with hl | hl <;> rw [hl] <;> decide
  have hne_dir :
      (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁)).direction ≠
        (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₂)).direction := by
    intro heq
    have hmem_l₁ : witnessParam.topicMap l₁.1 - witnessParam.topicMap 0 ∈
        (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁)).direction := by
      rw [hdir_span]; exact Submodule.subset_span (Set.mem_singleton _)
    rw [heq, hdir_span, Submodule.mem_span_singleton] at hmem_l₁
    obtain ⟨c, hc⟩ := hmem_l₁
    have hl1_ne : l₁.1 ≠ l₂.1 := fun h ↦ hne (Subtype.ext h)
    rcases (fork3DRT_isSink_iff l₁.1).mp l₁.2 with h1 | h1 <;>
      rcases (fork3DRT_isSink_iff l₂.1).mp l₂.2 with h2 | h2
    · exact hl1_ne (h1.trans h2.symm)
    · have hc2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hc
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, h1, h2,
        witnessParam_topic_coord] at hc2
      simp [witnessBaseCoord] at hc2
      linarith
    · have hc2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hc
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, h1, h2,
        witnessParam_topic_coord] at hc2
      simp [witnessBaseCoord] at hc2
      linarith
    · exact hl1_ne (h1.trans h2.symm)
  have hlt_inf :
      (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁)).direction ⊓
        (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₂)).direction <
      (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁)).direction := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have hle : (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁)).direction ≤
        (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₂)).direction :=
      heq ▸ inf_le_right
    have hfd : FiniteDimensional ℝ
        (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₂)).direction :=
      inferInstance
    exact hne_dir (Submodule.eq_of_le_of_finrank_eq hle ((hfinrank1 l₁).trans (hfinrank1 l₂).symm))
  have hle_dir : (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁) ⊓
      affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₂)).direction ≤
      (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁)).direction ⊓
        (affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₂)).direction :=
    le_inf (AffineSubspace.direction_le inf_le_left) (AffineSubspace.direction_le inf_le_right)
  exact ((Submodule.finrank_mono hle_dir).trans_lt
    ((Submodule.finrank_lt_finrank_of_lt hlt_inf).trans_eq (hfinrank1 l₁))).trans_le
    (le_min (hfinrank1 l₁).symm.le (hfinrank1 l₂).symm.le)

theorem witnessParam_assumpB1 : AssumpB1 fork3DRT witnessParam.topicMap := by
  rw [assumpB1_iff]
  intro l₁ l₂ hne _ heq
  have hl1_mem : witnessParam.topicMap l₁.1 ∈
      affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁) := by
    rw [componentPolytope_def]
    exact subset_affineSpan ℝ _ (subset_convexHull ℝ _
      ((mem_componentVertices_iff _ _ _).mpr ⟨l₁.1, fork3DRT.self_mem_pathVertexList l₁.1, rfl⟩))
  rw [heq] at hl1_mem
  have hlt := (assumpA1'_iff.mp witnessParam_assumpA1') hne
  have hinf : affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁) ⊓
      affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₂) =
      affineSpan ℝ (componentPolytope fork3DRT witnessParam.topicMap l₁) := by
    rw [heq, inf_idem]
  rw [hinf] at hlt
  exact (lt_of_lt_of_le hlt (min_le_left _ _)).false

theorem witnessParam_assumpB2 : AssumpB2 witnessParam.pathProb := by
  rw [assumpB2_iff]
  intro l
  have hc0 : clampBox (0 : ℝ) = 0 := clampBox_eq_self (by norm_num)
  change 0 < (witnessPerturbPathProb 0).weights l
  rw [witnessPerturbPathProb_apply, hc0]
  split_ifs <;> norm_num

theorem witnessParam_assumpC1 : AssumpC1 (1 / 8 : ℝ) witnessParam.topicMap :=
  witnessPerturbTopicMap_assumpC1 0

theorem witnessParam_assumpC2 : AssumpC2 (7 / 16 : ℝ) witnessParam.pathProb :=
  witnessPerturbPathProb_assumpC2 0

/-! ### 3. Continuous Product-Uniform Prior Witnessing Theorems 3 and 5 -/

private noncomputable def unitBoxMeasure : Measure ℝ :=
  (8 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 / 16 : ℝ) (1 / 16))

private lemma isProbabilityMeasure_unitBoxMeasure : IsProbabilityMeasure unitBoxMeasure := by
  constructor
  rw [unitBoxMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have hvol : (1 / 16 : ℝ) - (-1 / 16 : ℝ) = 1 / 8 := by norm_num
  have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
  rw [hvol, h8, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma unitBoxMeasure_real_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) :
    unitBoxMeasure.real (Set.Icc (-δ) δ) = 16 * δ := by
  have hsub : Set.Icc (-δ) δ ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16) :=
    Set.Icc_subset_Icc (by linarith) hδ1
  rw [unitBoxMeasure, Measure.real_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc,
    show δ - -δ = 2 * δ by ring, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

private instance : IsProbabilityMeasure unitBoxMeasure := isProbabilityMeasure_unitBoxMeasure

private noncomputable def witnessBaseMeasure : Measure ((Fin 3 → ℝ × ℝ) × ℝ) :=
  (Measure.pi fun _ : Fin 3 ↦ unitBoxMeasure.prod unitBoxMeasure).prod unitBoxMeasure

private instance : IsProbabilityMeasure witnessBaseMeasure := by
  dsimp [witnessBaseMeasure]; infer_instance

/-- Continuous product-uniform prior on `FixedTreeParam fork3DRT 3` centered at `witnessParam`. -/
noncomputable def witnessPrior : Measure (FixedTreeParam fork3DRT 3) :=
  witnessBaseMeasure.map witnessToParam

instance : IsProbabilityMeasure witnessPrior :=
  ⟨by rw [witnessPrior, Measure.map_apply continuous_witnessToParam.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Joint regularity and prior-mass witness for Theorems 1–5 and Lemma C.1–C.2. -/
theorem witness_joint_hypotheses :
    ∃ (T : DRT (Fin 3)) (prior : Measure (FixedTreeParam T 3))
      (S : Set (FixedTreeParam T 3)) (ωstar : FixedTreeParam T 3)
      (c₀ c₁ c₂ c₃ ε₀ : ℝ),
      IsProbabilityMeasure prior ∧
      T.HasUniformDepth 2 ∧
      HasGeTwoChildren T.digraph ∧
      T.digraph.leafCount = 2 ∧
      prior Sᶜ = 0 ∧
      0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < ε₀ ∧
      (∀ ω ∈ S, AssumpC1 c₀ ω.topicMap ∧ AssumpC2 c₁ ω.pathProb) ∧
      ωstar ∈ S ∧
      AssumpA1 T ωstar.topicMap ∧
      AssumpA2 T ωstar.topicMap ∧
      AssumpA1' T ωstar.topicMap ∧
      AssumpB1 T ωstar.topicMap ∧
      AssumpB2 ωstar.pathProb ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        c₂ * ε ^ (3 * (3 - 1)) ≤
          prior.real {ω | ∀ u : Fin 3, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        c₃ * ε ^ (T.digraph.leafCount - 1) ≤
          prior.real {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        IndepSet {ω : FixedTreeParam T 3 | ∀ u : Fin 3, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
          {ω : FixedTreeParam T 3 |
            ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
          prior) := by
  let S : Set (FixedTreeParam fork3DRT 3) :=
    {ω | AssumpC1 (1 / 8 : ℝ) ω.topicMap ∧ AssumpC2 (7 / 16 : ℝ) ω.pathProb}
  refine ⟨fork3DRT, witnessPrior, S, witnessParam, 1 / 8, 7 / 16, (16 / 3 : ℝ) ^ 6, 16, 1 / 16,
    inferInstance, fork3DRT_hasUniformDepth, fork3DRT_hasGeTwoChildren, fork3DRT_leafCount, ?_,
    by norm_num, by norm_num, by positivity, by norm_num, by norm_num,
    fun _ hω ↦ hω, ⟨witnessParam_assumpC1, witnessParam_assumpC2⟩,
    witnessParam_assumpA1, witnessParam_assumpA2, witnessParam_assumpA1',
    witnessParam_assumpB1, witnessParam_assumpB2, ?_, ?_, ?_⟩
  · have hempty : witnessToParam ⁻¹' Sᶜ = ∅ := by
      ext pt
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨witnessPerturbTopicMap_assumpC1 pt.1, witnessPerturbPathProb_assumpC2 pt.2⟩
    have hSc : MeasurableSet S := by
      have heq : S =
          (⋂ u : Fin 3, ⋂ v : Fin 3,
            {ω : FixedTreeParam fork3DRT 3 | (1 / 8 : ℝ) ≤ ω.topicMap u v}) ∩
          (⋂ l : fork3DRT.Leaf,
            {ω : FixedTreeParam fork3DRT 3 | (7 / 16 : ℝ) ≤ ω.pathProb.weights l}) := by
        ext ω; simp [S, assumpC1_iff, assumpC2_iff]
      rw [heq]
      exact (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
        ((EuclideanSpace.proj v).continuous.comp
          (continuous_topicMap_eval fork3DRT u)).measurable measurableSet_Ici).inter
        (MeasurableSet.iInter fun l ↦
          (continuous_pathProb_weights fork3DRT l).measurable measurableSet_Ici)
    rw [witnessPrior, Measure.map_apply continuous_witnessToParam.measurable hSc.compl,
      hempty, measure_empty]
  · intro ε hε0 hε1
    let A₁ : Set (FixedTreeParam fork3DRT 3) :=
      {ω | ∀ u : Fin 3, ‖ω.topicMap u - witnessParam.topicMap u‖ ≤ ε}
    have hA₁_meas : MeasurableSet A₁ := by
      rw [show A₁ = ⋂ u : Fin 3, {ω | ‖ω.topicMap u - witnessParam.topicMap u‖ ≤ ε} by
        ext; simp [A₁]]
      exact MeasurableSet.iInter fun u ↦
        ((continuous_topicMap_eval fork3DRT u).sub continuous_const).norm.measurable
          measurableSet_Iic
    let box₁ : Set (Fin 3 → ℝ × ℝ) :=
      Set.pi Set.univ fun _ : Fin 3 ↦ (Set.Icc (-(ε / 3)) (ε / 3)) ×ˢ (Set.Icc (-(ε / 3)) (ε / 3))
    have hsub : box₁ ×ˢ Set.univ ⊆ witnessToParam ⁻¹' A₁ := by
      intro ⟨p, t⟩ ⟨hp, _⟩ u
      have hpu := hp u (Set.mem_univ u)
      have hp1 : |clampBox (p u).1| ≤ ε / 3 :=
        (clampBox_abs_le _).trans (abs_le.mpr hpu.1)
      have hp2 : |clampBox (p u).2| ≤ ε / 3 :=
        (clampBox_abs_le _).trans (abs_le.mpr hpu.2)
      have hcp := witnessPerturbTopicMap_apply_coord p u
      have hc0 := witnessPerturbTopicMap_apply_coord 0 u
      have hcb0 : clampBox (0 : ℝ) = 0 := clampBox_eq_self (by norm_num)
      change ‖witnessPerturbTopicMap p u - witnessParam.topicMap u‖ ≤ ε
      have hnorm_sq : ‖witnessPerturbTopicMap p u - witnessParam.topicMap u‖ ^ 2 ≤ ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hd0 : ‖(witnessPerturbTopicMap p u - witnessParam.topicMap u) 0‖ =
            |clampBox (p u).1| := by
          rw [Real.norm_eq_abs, PiLp.sub_apply]
          change |witnessPerturbTopicMap p u 0 - witnessPerturbTopicMap 0 u 0| = _
          rw [hcp.1, hc0.1, Pi.zero_apply, Prod.fst_zero, hcb0]
          ring_nf
        have hd1 : ‖(witnessPerturbTopicMap p u - witnessParam.topicMap u) 1‖ =
            |clampBox (p u).2| := by
          rw [Real.norm_eq_abs, PiLp.sub_apply]
          change |witnessPerturbTopicMap p u 1 - witnessPerturbTopicMap 0 u 1| = _
          rw [hcp.2.1, hc0.2.1, Pi.zero_apply, Prod.snd_zero, hcb0]
          ring_nf
        have hd2 : ‖(witnessPerturbTopicMap p u - witnessParam.topicMap u) 2‖ =
            |clampBox (p u).1 + clampBox (p u).2| := by
          rw [Real.norm_eq_abs, PiLp.sub_apply]
          change |witnessPerturbTopicMap p u 2 - witnessPerturbTopicMap 0 u 2| = _
          rw [hcp.2.2, hc0.2.2, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, hcb0]
          rw [show witnessBaseCoord u 2 - clampBox (p u).1 - clampBox (p u).2 -
              (witnessBaseCoord u 2 - 0 - 0) = -(clampBox (p u).1 + clampBox (p u).2) by ring,
            abs_neg]
        rw [hd0, hd1, hd2, sq_abs, sq_abs, sq_abs]
        have htri : (clampBox (p u).1 + clampBox (p u).2) ^ 2 ≤ (2 * (ε / 3)) ^ 2 := by
          have ha : |clampBox (p u).1 + clampBox (p u).2| ≤ 2 * (ε / 3) :=
            (abs_add_le _ _).trans (by linarith)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have hsq1 : clampBox (p u).1 ^ 2 ≤ (ε / 3) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp1 2
        have hsq2 : clampBox (p u).2 ^ 2 ≤ (ε / 3) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp2 2
        have hquad : (ε / 3) ^ 2 + (ε / 3) ^ 2 + (2 * (ε / 3)) ^ 2 ≤ ε ^ 2 := by nlinarith
        linarith
      exact le_of_sq_le_sq hnorm_sq hε0.le
    rw [witnessPrior, Measure.real_def,
      Measure.map_apply continuous_witnessToParam.measurable hA₁_meas, ← Measure.real_def]
    have hbox_meas : MeasurableSet box₁ :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.prod measurableSet_Icc
    have hbox_real : (Measure.pi fun _ : Fin 3 ↦ unitBoxMeasure.prod unitBoxMeasure).real box₁ =
        ((16 / 3 : ℝ) * ε) ^ 6 := by
      rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      simp only [Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
        unitBoxMeasure_real_Icc (by positivity : 0 < ε / 3) (by linarith)]
      ring
    calc ((16 / 3 : ℝ)) ^ 6 * ε ^ (3 * (3 - 1))
        = ((16 / 3 : ℝ) * ε) ^ 6 := by ring
      _ = (Measure.pi fun _ : Fin 3 ↦ unitBoxMeasure.prod unitBoxMeasure).real box₁ :=
          hbox_real.symm
      _ = witnessBaseMeasure.real (box₁ ×ˢ Set.univ) := by
          simp only [witnessBaseMeasure, Measure.real_def, Measure.prod_prod, measure_univ, mul_one]
      _ ≤ witnessBaseMeasure.real (witnessToParam ⁻¹' A₁) :=
          measureReal_mono hsub
  · intro ε hε0 hε1
    let A₂ : Set (FixedTreeParam fork3DRT 3) :=
      {ω | ∀ l : fork3DRT.Leaf, |ω.pathProb.weights l - witnessParam.pathProb.weights l| ≤ ε}
    have hA₂_meas : MeasurableSet A₂ := by
      rw [show A₂ = ⋂ l : fork3DRT.Leaf,
          {ω | |ω.pathProb.weights l - witnessParam.pathProb.weights l| ≤ ε} by ext; simp [A₂]]
      exact MeasurableSet.iInter fun l ↦
        ((continuous_pathProb_weights fork3DRT l).sub continuous_const).abs.measurable
          measurableSet_Iic
    have hsub : (Set.univ : Set (Fin 3 → ℝ × ℝ)) ×ˢ Set.Icc (-ε) ε ⊆ witnessToParam ⁻¹' A₂ := by
      intro ⟨p, t⟩ ⟨_, ht⟩ l
      have ht_abs : |clampBox t| ≤ ε := (clampBox_abs_le t).trans (abs_le.mpr ht)
      have hc0 : clampBox (0 : ℝ) = 0 := clampBox_eq_self (by norm_num)
      change |(witnessPerturbPathProb t).weights l - (witnessPerturbPathProb 0).weights l| ≤ ε
      rw [witnessPerturbPathProb_apply, witnessPerturbPathProb_apply, hc0]
      split_ifs <;> simp [ht_abs]
    rw [witnessPrior, Measure.real_def,
      Measure.map_apply continuous_witnessToParam.measurable hA₂_meas,
      ← Measure.real_def, fork3DRT_leafCount]
    calc 16 * ε ^ (2 - 1)
        = unitBoxMeasure.real (Set.Icc (-ε) ε) := by
          simpa using (unitBoxMeasure_real_Icc hε0 hε1).symm
      _ = witnessBaseMeasure.real ((Set.univ : Set (Fin 3 → ℝ × ℝ)) ×ˢ Set.Icc (-ε) ε) := by
          simp only [witnessBaseMeasure, Measure.real_def, Measure.prod_prod, measure_univ, one_mul]
      _ ≤ witnessBaseMeasure.real (witnessToParam ⁻¹' A₂) :=
          measureReal_mono hsub
  · intro ε _ _
    let A₁ : Set (FixedTreeParam fork3DRT 3) :=
      {ω | ∀ u : Fin 3, ‖ω.topicMap u - witnessParam.topicMap u‖ ≤ ε}
    let A₂ : Set (FixedTreeParam fork3DRT 3) :=
      {ω | ∀ l : fork3DRT.Leaf, |ω.pathProb.weights l - witnessParam.pathProb.weights l| ≤ ε}
    have hA₁_meas : MeasurableSet A₁ := by
      rw [show A₁ = ⋂ u : Fin 3, {ω | ‖ω.topicMap u - witnessParam.topicMap u‖ ≤ ε} by
        ext; simp [A₁]]
      exact MeasurableSet.iInter fun u ↦
        ((continuous_topicMap_eval fork3DRT u).sub continuous_const).norm.measurable
          measurableSet_Iic
    have hA₂_meas : MeasurableSet A₂ := by
      rw [show A₂ = ⋂ l : fork3DRT.Leaf,
          {ω | |ω.pathProb.weights l - witnessParam.pathProb.weights l| ≤ ε} by ext; simp [A₂]]
      exact MeasurableSet.iInter fun l ↦
        ((continuous_pathProb_weights fork3DRT l).sub continuous_const).abs.measurable
          measurableSet_Iic
    let B₁ : Set (Fin 3 → ℝ × ℝ) :=
      {p | ∀ u : Fin 3, ‖witnessPerturbTopicMap p u - witnessParam.topicMap u‖ ≤ ε}
    let B₂ : Set ℝ :=
      {t | ∀ l : fork3DRT.Leaf,
        |(witnessPerturbPathProb t).weights l - witnessParam.pathProb.weights l| ≤ ε}
    have hpre₁ : witnessToParam ⁻¹' A₁ = B₁ ×ˢ Set.univ := by
      ext ⟨p, t⟩; simp [A₁, B₁, witnessToParam]
    have hpre₂ : witnessToParam ⁻¹' A₂ = Set.univ ×ˢ B₂ := by
      ext ⟨p, t⟩; simp [A₂, B₂, witnessToParam]
    have hB₁_meas : MeasurableSet B₁ := by
      have hpre := (continuous_witnessToParam.measurable hA₁_meas).preimage
        (measurable_id.prodMk measurable_const :
          Measurable fun p : Fin 3 → ℝ × ℝ ↦ (p, (0 : ℝ)))
      change MeasurableSet ((fun p : Fin 3 → ℝ × ℝ ↦ (p, (0 : ℝ))) ⁻¹'
        (witnessToParam ⁻¹' A₁)) at hpre
      have heq : (fun p : Fin 3 → ℝ × ℝ ↦ (p, (0 : ℝ))) ⁻¹' (witnessToParam ⁻¹' A₁) = B₁ := by
        rw [hpre₁]; ext p; simp
      rwa [heq] at hpre
    have hB₂_meas : MeasurableSet B₂ := by
      have hpre := (continuous_witnessToParam.measurable hA₂_meas).preimage
        (measurable_const.prodMk measurable_id :
          Measurable fun t : ℝ ↦ ((0 : Fin 3 → ℝ × ℝ), t))
      change MeasurableSet ((fun t : ℝ ↦ ((0 : Fin 3 → ℝ × ℝ), t)) ⁻¹'
        (witnessToParam ⁻¹' A₂)) at hpre
      have heq : (fun t : ℝ ↦ ((0 : Fin 3 → ℝ × ℝ), t)) ⁻¹' (witnessToParam ⁻¹' A₂) = B₂ := by
        rw [hpre₂]; ext t; simp
      rwa [heq] at hpre
    rw [indepSet_iff_measure_inter_eq_mul hA₁_meas hA₂_meas witnessPrior,
      witnessPrior,
      Measure.map_apply continuous_witnessToParam.measurable (hA₁_meas.inter hA₂_meas),
      Measure.map_apply continuous_witnessToParam.measurable hA₁_meas,
      Measure.map_apply continuous_witnessToParam.measurable hA₂_meas,
      Set.preimage_inter, hpre₁, hpre₂]
    have hinter : (B₁ ×ˢ (Set.univ : Set ℝ)) ∩ ((Set.univ : Set (Fin 3 → ℝ × ℝ)) ×ˢ B₂) =
        B₁ ×ˢ B₂ := by
      ext ⟨p, t⟩; simp
    rw [hinter, witnessBaseMeasure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]

end Papers.arxiv_2408_14327
