module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs
public import Papers.arxiv_2409_16173.PopularBasics
public import Papers.arxiv_2409_16173.TanAlgorithm
public import Papers.arxiv_2409_16173.PairingCycle
public import Papers.arxiv_2409_16173.PairingDecomposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Maximum Size Popular Fractional-Matching (`Max-fPRI`) and Remark 3

Formalizes Section 3.2 of Gergely Csáji, *Extending Stable and Popular Matching Algorithms from
Bipartite to Arbitrary Instances* (`arXiv:2409.16173`, `main.tex:447-557`):

- `popularCopyInstance`: the 2-copy parallel strict roommates instance (`e_a, e_b` where each copy
  is good for one endpoint and bad for the other; `main.tex:452-454`).
- `claim4_case1`, `claim4_case2`, `claim4_case3`, `claim4_case4`, `claim4_case5`: Claim 4
  (`main.tex:524-532`) and its telescoping potential form `claim4_potential_step`.
- `thm_maxpri_of_stable` & `thm_maxpri`: **Theorem 3** (`thm:maxpri`, `main.tex:456-458`):
  the meta-algorithm produces a half-integral, extra-popular fractional-matching (in fact
  `IsExtraPopularNoSens4`, hence also popular fractional and popular mixed) of maximum size among
  all `IsBarelyDefendableNoSens3` (in particular, all `IsBarelyDefendable`) fractional-matchings.
- **Remark 3 (`main.tex:553-557`)**:
  - `remark3_part1_extraPopularNoSens4`: confirms sentence 1 (`IsExtraPopularNoSens4`).
  - `remark3_repaired_maxSize_barelyDefendableNoSens3`: sharp repair of sentence 2 (maximality
    holds over `IsBarelyDefendableNoSens3`).
  - `remark3_literal_counterexample`: compiling counterexample on the 6-vertex path `P_6` showing
    that literal sentence 2 (maximality over `IsBarelyDefendableNoSens4`) is false because
    transposition exchanges axioms `sens3` and `sens4`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

/-! ### Fine-Tuned First Step for `Max-fPRI` (`main.tex:452-454`) -/

section PopularCopy

variable {V : Type u} {E : Type v}

/-- Whether parallel copy `(e, b)` is the good (`true`) or bad (`false`) copy for vertex `v`,
given an edge orientation `orient : E → V` selecting one endpoint of each edge
(`main.tex:453`). -/
noncomputable def isGoodCopy (orient : E → V) (v : V) (e : E) (b : Bool) : Bool := by
  classical
  exact if v = orient e then !b else b

theorem isGoodCopy_of_eq (orient : E → V) {v : V} {e : E} (hv : v = orient e) (b : Bool) :
    isGoodCopy orient v e b = !b := by
  classical simp [isGoodCopy, hv]

theorem isGoodCopy_of_ne (orient : E → V) {v : V} {e : E} (hv : v ≠ orient e) (b : Bool) :
    isGoodCopy orient v e b = b := by
  classical simp [isGoodCopy, hv]

theorem isGoodCopy_otherEnd {G : Multigraph V E} (hG : G.IsLoopless)
    {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {e : E} {u w : V} (hlink : G.IsLink e u w) (b : Bool) :
    isGoodCopy orient w e b = !isGoodCopy orient u e b := by
  classical
  have huw : u ≠ w := hG.ne_of_isLink hlink
  have hmem : orient e ∈ G.ends e := (Multigraph.inc_iff G).mp (horient e)
  rw [hlink.ends_eq, Sym2.mem_iff] at hmem
  rcases hmem with h1 | h2
  · have hwn : w ≠ orient e := fun h => huw (h1.symm.trans h.symm)
    simp only [isGoodCopy, h1.symm, ↓reduceIte, hwn, Bool.not_not]
  · have hun : u ≠ orient e := fun h => huw (h.trans h2)
    simp only [isGoodCopy, h2.symm, ↓reduceIte, hun]

theorem exists_popularCopy_with_good {G : Multigraph V E} (hG : G.IsLoopless)
    {orient : E → V} (horient : ∀ e, G.Inc e (orient e))
    {e : E} {u w : V} (hlink : G.IsLink e u w) (g : Bool) :
    ∃ b : Bool, isGoodCopy orient u e b = g ∧ isGoodCopy orient w e b = !g := by
  classical
  let b : Bool := if u = orient e then !g else g
  have hu : isGoodCopy orient u e b = g := by
    dsimp only [isGoodCopy, b]
    by_cases h : u = orient e
    · simp only [h, ↓reduceIte, Bool.not_not]
    · simp only [h, ↓reduceIte]
  have hw := isGoodCopy_otherEnd hG horient hlink b
  rw [hu] at hw
  exact ⟨b, hu, hw⟩

private noncomputable def popularTier (orient : E → V) (v : V) (c : E × Bool) : ℕ :=
  if isGoodCopy orient v c.1 c.2 = true then 1 else 0

private noncomputable def popularLt [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) (v : V) (c₁ c₂ : E × Bool) : Prop :=
  let eIdx : E → ℕ := fun e => (Fintype.equivFin E e).val
  popularTier orient v c₁ < popularTier orient v c₂ ∨
  (popularTier orient v c₁ = popularTier orient v c₂ ∧
    (I.pref v c₁.1 < I.pref v c₂.1 ∨
      (I.pref v c₁.1 = I.pref v c₂.1 ∧ eIdx c₁.1 < eIdx c₂.1)))

private lemma popularLt_irrefl [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) (v : V) (c : E × Bool) : ¬ popularLt I orient v c c := by
  intro h
  rcases h with h1 | ⟨_, h2 | ⟨_, h3⟩⟩
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2
  · exact lt_irrefl _ h3

private lemma popularLt_trans [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) (v : V) (c₁ c₂ c₃ : E × Bool)
    (h12 : popularLt I orient v c₁ c₂) (h23 : popularLt I orient v c₂ c₃) :
    popularLt I orient v c₁ c₃ := by
  rcases h12 with ht12 | ⟨ht12, hp12 | ⟨hp12, hi12⟩⟩
  · rcases h23 with ht23 | ⟨ht23, _⟩
    · exact Or.inl (lt_trans ht12 ht23)
    · exact Or.inl (ht23 ▸ ht12)
  · rcases h23 with ht23 | ⟨ht23, hp23 | ⟨hp23, _⟩⟩
    · exact Or.inl (ht12.symm ▸ ht23)
    · exact Or.inr ⟨ht12.trans ht23, Or.inl (lt_trans hp12 hp23)⟩
    · exact Or.inr ⟨ht12.trans ht23, Or.inl (hp23 ▸ hp12)⟩
  · rcases h23 with ht23 | ⟨ht23, hp23 | ⟨hp23, hi23⟩⟩
    · exact Or.inl (ht12.symm ▸ ht23)
    · exact Or.inr ⟨ht12.trans ht23, Or.inl (hp12.symm ▸ hp23)⟩
    · exact Or.inr ⟨ht12.trans ht23, Or.inr ⟨hp12.trans hp23, lt_trans hi12 hi23⟩⟩

private lemma popularLt_trich [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) (v : V) (c₁ c₂ : E × Bool) :
    popularLt I orient v c₁ c₂ ∨ c₁ = c₂ ∨ popularLt I orient v c₂ c₁ := by
  rcases lt_trichotomy (popularTier orient v c₁) (popularTier orient v c₂) with ht | ht | ht
  · exact Or.inl (Or.inl ht)
  · rcases lt_trichotomy (I.pref v c₁.1) (I.pref v c₂.1) with hp | hp | hp
    · exact Or.inl (Or.inr ⟨ht, Or.inl hp⟩)
    · rcases lt_trichotomy (Fintype.equivFin E c₁.1).val (Fintype.equivFin E c₂.1).val
        with hi | hi | hi
      · exact Or.inl (Or.inr ⟨ht, Or.inr ⟨hp, hi⟩⟩)
      · right; left
        have he : c₁.1 = c₂.1 := (Fintype.equivFin E).injective (Fin.ext hi)
        rcases c₁ with ⟨e₁, b₁⟩; rcases c₂ with ⟨e₂, b₂⟩
        dsimp only at he ht; subst he
        have hb : b₁ = b₂ := by
          have hg : isGoodCopy orient v e₁ b₁ = isGoodCopy orient v e₁ b₂ := by
            dsimp only [popularTier] at ht
            cases h1 : isGoodCopy orient v e₁ b₁ <;> cases h2 : isGoodCopy orient v e₁ b₂ <;>
              simp [h1, h2] at ht ⊢
          classical
          dsimp only [isGoodCopy] at hg
          by_cases hv : v = orient e₁
          · simp only [hv, ↓reduceIte] at hg; cases b₁ <;> cases b₂ <;> simp_all
          · simpa only [hv, ↓reduceIte] using hg
        subst hb; rfl
      · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, Or.inr ⟨hp.symm, hi⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ht.symm, Or.inl hp⟩))
  · exact Or.inr (Or.inr (Or.inl ht))

/-- The 2-copy strict roommates instance `I'` for `Max-fPRI` (`main.tex:452-454`): every vertex
ranks good copies in their original order strictly above bad copies in their original order. -/
noncomputable def popularCopyInstance [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) : StrictRoommatesInstance V (E × Bool) where
  graph := copyMultigraph I.graph Prod.fst
  loopless := copyMultigraph_isLoopless I.loopless Prod.fst
  pref v c := ordRank (popularLt I orient v) c
  pref_nonneg _ c _ := le_of_lt (ordRank_pos _ c)
  prefEmpty _ := 0
  prefEmpty_nonpos _ := le_refl 0
  pref_strict v _ _ _ _ hne :=
    ordRank_ne_of_ne (popularLt_irrefl I orient v) (popularLt_trans I orient v)
      (popularLt_trich I orient v) hne
  prefEmpty_lt_pref _ c _ := ordRank_pos _ c

theorem popularCopyInstance_graph_eq [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) :
    (popularCopyInstance I orient).graph = copyMultigraph I.graph Prod.fst := by rfl

theorem popularCopyInstance_isLink [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) {e : E} {b : Bool} {u w : V} :
    (popularCopyInstance I orient).graph.IsLink (e, b) u w ↔ I.graph.IsLink e u w := by
  rw [popularCopyInstance_graph_eq, copyMultigraph_isLink]

theorem popularCopyInstance_inc [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) {e : E} {b : Bool} {v : V} :
    (popularCopyInstance I orient).graph.Inc (e, b) v ↔ I.graph.Inc e v := by
  rw [popularCopyInstance_graph_eq, copyMultigraph_inc]

private lemma popularCopyInstance_pref_lt_iff [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) (v : V) (c₁ c₂ : E × Bool) :
    (popularCopyInstance I orient).pref v c₁ < (popularCopyInstance I orient).pref v c₂ ↔
      popularLt I orient v c₁ c₂ :=
  ordRank_lt_iff (popularLt_irrefl I orient v) (popularLt_trans I orient v)
    (popularLt_trich I orient v) c₁ c₂

theorem popularCopyInstance_pref_gt_of_good_bad [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) {v : V} {c₁ c₂ : E × Bool}
    (h1 : isGoodCopy orient v c₁.1 c₁.2 = true)
    (h2 : isGoodCopy orient v c₂.1 c₂.2 = false) :
    (popularCopyInstance I orient).pref v c₂ < (popularCopyInstance I orient).pref v c₁ := by
  rw [popularCopyInstance_pref_lt_iff]
  left
  simp [popularTier, h1, h2]

theorem popularCopyInstance_pref_gt_of_same_good [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) {v : V} {c₁ c₂ : E × Bool}
    (hgood : isGoodCopy orient v c₁.1 c₁.2 = isGoodCopy orient v c₂.1 c₂.2)
    (hpref : I.pref v c₂.1 < I.pref v c₁.1) :
    (popularCopyInstance I orient).pref v c₂ < (popularCopyInstance I orient).pref v c₁ := by
  rw [popularCopyInstance_pref_lt_iff]
  right
  exact ⟨by simp [popularTier, hgood], Or.inl hpref⟩

theorem popularCopyInstance_good_of_le_good [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) {v : V} {c₁ c₂ : E × Bool}
    (h2 : isGoodCopy orient v c₂.1 c₂.2 = true)
    (hle : (popularCopyInstance I orient).pref v c₂ ≤ (popularCopyInstance I orient).pref v c₁) :
    isGoodCopy orient v c₁.1 c₁.2 = true := by
  by_contra h1
  have h1f : isGoodCopy orient v c₁.1 c₁.2 = false := by
    cases h : isGoodCopy orient v c₁.1 c₁.2 <;> simp_all
  linarith [popularCopyInstance_pref_gt_of_good_bad I orient h2 h1f]

theorem popularCopyInstance_pref_le_of_same_good [Fintype E] (I : StrictRoommatesInstance V E)
    (orient : E → V) {v : V} {c₁ c₂ : E × Bool}
    (hgood : isGoodCopy orient v c₁.1 c₁.2 = isGoodCopy orient v c₂.1 c₂.2)
    (hle : (popularCopyInstance I orient).pref v c₂ ≤ (popularCopyInstance I orient).pref v c₁) :
    I.pref v c₂.1 ≤ I.pref v c₁.1 := by
  by_contra hlt
  push Not at hlt
  linarith [popularCopyInstance_pref_gt_of_same_good I orient hgood.symm hlt]

end PopularCopy

/-! ### Claim 4 (`main.tex:524-532`) and Alternating-Walk Lower Bounds -/

section Claim4AndTheorem3

variable {V : Type u} {E : Type v}

private lemma popularCopy_lt_one_of_ne_pos [Fintype E] {G : Multigraph V E}
    {M' : E × Bool → ℝ} (hM' : IsFractionalMatching (copyMultigraph G Prod.fst) M')
    {e f : E} {v : V} (he : G.Inc e v) (hf : G.Inc f v) (hne : e ≠ f)
    (hMe : 0 < metaProjection Prod.fst M' e) (b : Bool) : M' (f, b) < 1 := by
  classical
  have hM := isFractionalMatching_metaProjection G Prod.fst hM'
  have hload := hM.vertexLoad_le_one v
  rw [vertexLoad_eq] at hload
  have hsub : ({e, f} : Finset E) ⊆ incEdges G v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_incEdges G).mpr he
    · exact (mem_incEdges G).mpr hf
  have hpair : metaProjection Prod.fst M' e + metaProjection Prod.fst M' f ≤ 1 := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hM.nonneg x)
    rw [Finset.sum_pair hne] at hsum
    linarith
  have hle : M' (f, b) ≤ metaProjection Prod.fst M' f := by
    rw [metaProjection_eq]
    exact Finset.single_le_sum (fun c _ => hM'.nonneg c)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  linarith

private lemma popularCopy_lt_one_of_unsat [Fintype E] {G : Multigraph V E}
    {M' : E × Bool → ℝ} (hM' : IsFractionalMatching (copyMultigraph G Prod.fst) M')
    {f : E} {v : V} (hf : G.Inc f v)
    (hunsat : vertexLoad G (metaProjection Prod.fst M') v < 1) (b : Bool) : M' (f, b) < 1 := by
  have hM := isFractionalMatching_metaProjection G Prod.fst hM'
  have hf_le : metaProjection Prod.fst M' f ≤ vertexLoad G (metaProjection Prod.fst M') v := by
    rw [vertexLoad_eq]
    exact Finset.single_le_sum (fun x _ => hM.nonneg x) ((mem_incEdges G).mpr hf)
  have hle : M' (f, b) ≤ metaProjection Prod.fst M' f := by
    classical
    rw [metaProjection_eq]
    exact Finset.single_le_sum (fun c _ => hM'.nonneg c)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  linarith

private lemma exists_pos_copy_of_proj_pos [Fintype E] {M' : E × Bool → ℝ}
    (hnn : ∀ c, 0 ≤ M' c) {e : E} (hpos : 0 < metaProjection Prod.fst M' e) :
    ∃ b : Bool, 0 < M' (e, b) := by
  classical
  rw [metaProjection_eq] at hpos
  obtain ⟨⟨e', b⟩, hmem, hbpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun c _ => hnn c)).mp hpos
  have heq : e' = e := (Finset.mem_filter.mp hmem).2
  subst heq
  exact ⟨b, hbpos⟩

/-- **Claim 4, Case 1 (`main.tex:526`)**: if `e₁` has a positive bad copy for `v₁` and `e₂` has a
positive good copy for `v₂` (i.e. bad for `u₂`), then
`vote_{v₁}(e₁, f) + vote_{u₂}(e₂, f) = +2`. -/
theorem claim4_case1 [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {e₁ f e₂ : E} {u₁ v₁ u₂ v₂ : V}
    (he₁ : I.graph.IsLink e₁ u₁ v₁) (hf : I.graph.IsLink f v₁ u₂) (he₂ : I.graph.IsLink e₂ u₂ v₂)
    (hne₁ : e₁ ≠ f) (hne₂ : e₂ ≠ f)
    {b₁ b₂ : Bool}
    (hb₁_pos : 0 < M' (e₁, b₁)) (hb₁_bad : isGoodCopy orient v₁ e₁ b₁ = false)
    (hb₂_pos : 0 < M' (e₂, b₂)) (hb₂_good : isGoodCopy orient v₂ e₂ b₂ = true) :
    I.vote v₁ (some e₁) (some f) + I.vote u₂ (some e₂) (some f) = 2 := by
  have hb₂_bad : isGoodCopy orient u₂ e₂ b₂ = false := by
    have h := isGoodCopy_otherEnd I.loopless horient he₂ b₂
    rw [hb₂_good] at h
    cases hu : isGoodCopy orient u₂ e₂ b₂ <;> simp [hu] at h ⊢
  have hMe₁ : 0 < metaProjection Prod.fst M' e₁ := by
    classical
    rw [metaProjection_eq]
    exact lt_of_lt_of_le hb₁_pos (Finset.single_le_sum (fun c _ => hM'_stab.toFractional.nonneg c)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  have hf_lt : ∀ b : Bool, M' (f, b) < 1 := fun b =>
    popularCopy_lt_one_of_ne_pos hM'_stab.toFractional
      (inc_right_of_isLink he₁) (inc_left_of_isLink hf) hne₁ hMe₁ b
  have hvote₁ : I.vote v₁ (some e₁) (some f) = 1 := by
    obtain ⟨bf, hbf_v₁, hbf_u₂⟩ := exists_popularCopy_with_good I.loopless horient hf false
    have hbf_u₂' : isGoodCopy orient u₂ f bf = true := by simpa using hbf_u₂
    have hlink' := (popularCopyInstance_isLink I orient (b := bf)).mpr hf
    rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
      hM'_stab hlink' (hf_lt bf) with ⟨_, hdom₁⟩ | ⟨_, hdom₂⟩
    · have hle := hdom₁ (e₁, b₁) ((popularCopyInstance_inc I orient).mpr (inc_right_of_isLink he₁))
        hb₁_pos
      have hple := popularCopyInstance_pref_le_of_same_good I orient
        (hb₁_bad.trans hbf_v₁.symm) hle
      have hne_pref := I.pref_strict v₁ e₁ f (inc_right_of_isLink he₁) (inc_left_of_isLink hf) hne₁
      exact I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_pref))
    · have hle := hdom₂ (e₂, b₂) ((popularCopyInstance_inc I orient).mpr (inc_left_of_isLink he₂))
        hb₂_pos
      have hg := popularCopyInstance_good_of_le_good I orient hbf_u₂' hle
      exact absurd (hb₂_bad.symm.trans hg) (by decide)
  have hvote₂ : I.vote u₂ (some e₂) (some f) = 1 := by
    obtain ⟨bf, hbf_v₁, hbf_u₂⟩ := exists_popularCopy_with_good I.loopless horient hf true
    have hbf_u₂' : isGoodCopy orient u₂ f bf = false := by simpa using hbf_u₂
    have hlink' := (popularCopyInstance_isLink I orient (b := bf)).mpr hf
    rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
      hM'_stab hlink' (hf_lt bf) with ⟨_, hdom₁⟩ | ⟨_, hdom₂⟩
    · have hle := hdom₁ (e₁, b₁) ((popularCopyInstance_inc I orient).mpr (inc_right_of_isLink he₁))
        hb₁_pos
      have hg := popularCopyInstance_good_of_le_good I orient hbf_v₁ hle
      exact absurd (hb₁_bad.symm.trans hg) (by decide)
    · have hle := hdom₂ (e₂, b₂) ((popularCopyInstance_inc I orient).mpr (inc_left_of_isLink he₂))
        hb₂_pos
      have hple := popularCopyInstance_pref_le_of_same_good I orient
        (hb₂_bad.trans hbf_u₂'.symm) hle
      have hne_pref := I.pref_strict u₂ e₂ f (inc_left_of_isLink he₂) (inc_right_of_isLink hf) hne₂
      exact I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_pref))
  linarith

/-- **Claim 4, Case 2 (`main.tex:527`)**: if `e₁` has a positive bad copy for `v₁` OR `e₂` has a
positive good copy for `v₂`, then `vote_{v₁}(e₁, f) + vote_{u₂}(e₂, f) ≥ 0`. -/
theorem claim4_case2 [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {e₁ f e₂ : E} {u₁ v₁ u₂ v₂ : V}
    (he₁ : I.graph.IsLink e₁ u₁ v₁) (hf : I.graph.IsLink f v₁ u₂) (he₂ : I.graph.IsLink e₂ u₂ v₂)
    (hne₁ : e₁ ≠ f) (hne₂ : e₂ ≠ f)
    (hMe₁ : 0 < metaProjection Prod.fst M' e₁) (hMe₂ : 0 < metaProjection Prod.fst M' e₂)
    (hbad : (∃ b₁, 0 < M' (e₁, b₁) ∧ isGoodCopy orient v₁ e₁ b₁ = false) ∨
            (∃ b₂, 0 < M' (e₂, b₂) ∧ isGoodCopy orient v₂ e₂ b₂ = true)) :
    0 ≤ I.vote v₁ (some e₁) (some f) + I.vote u₂ (some e₂) (some f) := by
  have hf_lt : ∀ b : Bool, M' (f, b) < 1 := fun b =>
    popularCopy_lt_one_of_ne_pos hM'_stab.toFractional
      (inc_right_of_isLink he₁) (inc_left_of_isLink hf) hne₁ hMe₁ b
  rcases hbad with ⟨b₁, hb₁_pos, hb₁_bad⟩ | ⟨b₂, hb₂_pos, hb₂_good⟩
  · obtain ⟨b₂, hb₂_pos⟩ := exists_pos_copy_of_proj_pos hM'_stab.toFractional.nonneg hMe₂
    obtain ⟨bf, hbf_v₁, hbf_u₂⟩ := exists_popularCopy_with_good I.loopless horient hf false
    have hbf_u₂' : isGoodCopy orient u₂ f bf = true := by simpa using hbf_u₂
    have hlink' := (popularCopyInstance_isLink I orient (b := bf)).mpr hf
    rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
      hM'_stab hlink' (hf_lt bf) with ⟨_, hdom₁⟩ | ⟨_, hdom₂⟩
    · have hle := hdom₁ (e₁, b₁) ((popularCopyInstance_inc I orient).mpr (inc_right_of_isLink he₁))
        hb₁_pos
      have hple := popularCopyInstance_pref_le_of_same_good I orient
        (hb₁_bad.trans hbf_v₁.symm) hle
      have hne_pref := I.pref_strict v₁ e₁ f (inc_right_of_isLink he₁) (inc_left_of_isLink hf) hne₁
      have hv₁ := I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_pref))
      linarith [I.vote_ge_neg_one u₂ (some e₂) (some f)]
    · have hle := hdom₂ (e₂, b₂) ((popularCopyInstance_inc I orient).mpr (inc_left_of_isLink he₂))
        hb₂_pos
      have hg₂ := popularCopyInstance_good_of_le_good I orient hbf_u₂' hle
      have hple := popularCopyInstance_pref_le_of_same_good I orient
        (hg₂.trans hbf_u₂'.symm) hle
      have hne_pref := I.pref_strict u₂ e₂ f (inc_left_of_isLink he₂) (inc_right_of_isLink hf) hne₂
      have hv₂ := I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_pref))
      linarith [I.vote_ge_neg_one v₁ (some e₁) (some f)]
  · have hb₂_bad : isGoodCopy orient u₂ e₂ b₂ = false := by
      have h := isGoodCopy_otherEnd I.loopless horient he₂ b₂
      rw [hb₂_good] at h
      cases hu : isGoodCopy orient u₂ e₂ b₂ <;> simp [hu] at h ⊢
    obtain ⟨b₁, hb₁_pos⟩ := exists_pos_copy_of_proj_pos hM'_stab.toFractional.nonneg hMe₁
    obtain ⟨bf, hbf_v₁, hbf_u₂⟩ := exists_popularCopy_with_good I.loopless horient hf true
    have hbf_u₂' : isGoodCopy orient u₂ f bf = false := by simpa using hbf_u₂
    have hlink' := (popularCopyInstance_isLink I orient (b := bf)).mpr hf
    rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
      hM'_stab hlink' (hf_lt bf) with ⟨_, hdom₁⟩ | ⟨_, hdom₂⟩
    · have hle := hdom₁ (e₁, b₁) ((popularCopyInstance_inc I orient).mpr (inc_right_of_isLink he₁))
        hb₁_pos
      have hg₁ := popularCopyInstance_good_of_le_good I orient hbf_v₁ hle
      have hple := popularCopyInstance_pref_le_of_same_good I orient
        (hg₁.trans hbf_v₁.symm) hle
      have hne_pref := I.pref_strict v₁ e₁ f (inc_right_of_isLink he₁) (inc_left_of_isLink hf) hne₁
      have hv₁ := I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_pref))
      linarith [I.vote_ge_neg_one u₂ (some e₂) (some f)]
    · have hle := hdom₂ (e₂, b₂) ((popularCopyInstance_inc I orient).mpr (inc_left_of_isLink he₂))
        hb₂_pos
      have hple := popularCopyInstance_pref_le_of_same_good I orient
        (hb₂_bad.trans hbf_u₂'.symm) hle
      have hne_pref := I.pref_strict u₂ e₂ f (inc_left_of_isLink he₂) (inc_right_of_isLink hf) hne₂
      have hv₂ := I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_pref))
      linarith [I.vote_ge_neg_one v₁ (some e₁) (some f)]

/-- **Claim 4, Case 3 (`main.tex:528`)**: the pairwise vote sum is always at least `-2`. -/
theorem claim4_case3 (I : StrictRoommatesInstance V E) (v₁ u₂ : V) (e₁ f e₂ : E) :
    -2 ≤ I.vote v₁ (some e₁) (some f) + I.vote u₂ (some e₂) (some f) := by
  linarith [I.vote_ge_neg_one v₁ (some e₁) (some f), I.vote_ge_neg_one u₂ (some e₂) (some f)]

/-- **Claim 4, Case 4 (`main.tex:529`)**: if `v₀` is unsaturated in `M` with `f₁ = (v₀, u₁)` and
`e₁ = (u₁, v₁)` (`e₁ ≠ f₁`, `M(e₁) > 0`), then every positive copy of `e₁` in `M'` is bad for `v₁`
and `vote_{u₁}(e₁, f₁) = +1`. -/
theorem claim4_case4 [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {f₁ e₁ : E} {v₀ u₁ v₁ : V}
    (hf₁ : I.graph.IsLink f₁ v₀ u₁) (he₁ : I.graph.IsLink e₁ u₁ v₁) (hne : e₁ ≠ f₁)
    (hunsat : vertexLoad I.graph (metaProjection Prod.fst M') v₀ < 1)
    (hMe₁ : 0 < metaProjection Prod.fst M' e₁) :
    (∀ b, 0 < M' (e₁, b) → isGoodCopy orient v₁ e₁ b = false) ∧
    I.vote u₁ (some e₁) (some f₁) = 1 := by
  obtain ⟨bf, _, hbf_u₁⟩ := exists_popularCopy_with_good I.loopless horient hf₁ false
  have hbf_u₁' : isGoodCopy orient u₁ f₁ bf = true := by simpa using hbf_u₁
  have hlt := popularCopy_lt_one_of_unsat hM'_stab.toFractional
    (inc_left_of_isLink hf₁) hunsat bf
  have hlink' := (popularCopyInstance_isLink I orient (b := bf)).mpr hf₁
  rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
    hM'_stab hlink' hlt with ⟨hsat0, _⟩ | ⟨_, hdom₁⟩
  · have hsatM := (isSaturated_metaProjection_iff I.graph Prod.fst M' v₀).mpr hsat0
    rw [isSaturated_iff] at hsatM; linarith
  · have hall : ∀ b, 0 < M' (e₁, b) → isGoodCopy orient v₁ e₁ b = false := by
      intro b hbpos
      have hle := hdom₁ (e₁, b) ((popularCopyInstance_inc I orient).mpr (inc_left_of_isLink he₁))
        hbpos
      have hgu₁ := popularCopyInstance_good_of_le_good I orient hbf_u₁' hle
      have hflip := isGoodCopy_otherEnd I.loopless horient he₁ b
      rw [hgu₁] at hflip; exact hflip
    obtain ⟨b₁, hb₁_pos⟩ := exists_pos_copy_of_proj_pos hM'_stab.toFractional.nonneg hMe₁
    have hle := hdom₁ (e₁, b₁) ((popularCopyInstance_inc I orient).mpr (inc_left_of_isLink he₁))
      hb₁_pos
    have hgu₁ := popularCopyInstance_good_of_le_good I orient hbf_u₁' hle
    have hple := popularCopyInstance_pref_le_of_same_good I orient
      (hgu₁.trans hbf_u₁'.symm) hle
    have hne_pref := I.pref_strict u₁ e₁ f₁ (inc_left_of_isLink he₁) (inc_right_of_isLink hf₁) hne
    exact ⟨hall, I.vote_eq_one_of_lt (lt_of_le_of_ne hple (Ne.symm hne_pref))⟩

/-- **Claim 4, Case 5 (`main.tex:530`)**: symmetric to Case 4 — if `u` is unsaturated in `M` with
`f = (v, u)` and `e = (u', v)` (`e ≠ f`, `M(e) > 0`), then every positive copy of `e` in `M'` is
good for `v` and `vote_v(e, f) = +1`. -/
theorem claim4_case5 [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {e f : E} {u' v u : V}
    (he : I.graph.IsLink e u' v) (hf : I.graph.IsLink f v u) (hne : e ≠ f)
    (hunsat : vertexLoad I.graph (metaProjection Prod.fst M') u < 1)
    (hMe : 0 < metaProjection Prod.fst M' e) :
    (∀ b, 0 < M' (e, b) → isGoodCopy orient v e b = true) ∧
    I.vote v (some e) (some f) = 1 := by
  obtain ⟨hall, hv⟩ := claim4_case4 horient hM'_stab hf.symm he.symm hne hunsat hMe
  refine ⟨fun b hbpos => ?_, hv⟩
  have hflip := isGoodCopy_otherEnd I.loopless horient he b
  have hu' := hall b hbpos
  rw [hu'] at hflip
  exact hflip

/-- Binary potential `t(e, v) ∈ {0, 1}` for telescoping Claim 4: `0` if `e` has a positive bad copy
for `v` in `M'`, and `1` otherwise. -/
private noncomputable def goodPot (orient : E → V) (M' : E × Bool → ℝ) (e : E) (v : V) : ℝ := by
  classical
  exact if ∃ b, 0 < M' (e, b) ∧ isGoodCopy orient v e b = false then 0 else 1

private lemma goodPot_bounds (orient : E → V) (M' : E × Bool → ℝ) (e : E) (v : V) :
    0 ≤ goodPot orient M' e v ∧ goodPot orient M' e v ≤ 1 := by
  classical
  unfold goodPot; split_ifs <;> norm_num

private lemma goodPot_eq_zero_of_all_bad [Fintype E] {orient : E → V} {M' : E × Bool → ℝ}
    (hnn : ∀ c, 0 ≤ M' c) {e : E} {v : V} (hMe : 0 < metaProjection Prod.fst M' e)
    (hall : ∀ b, 0 < M' (e, b) → isGoodCopy orient v e b = false) :
    goodPot orient M' e v = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_pos_copy_of_proj_pos hnn hMe
  unfold goodPot
  have hex : ∃ b, 0 < M' (e, b) ∧ isGoodCopy orient v e b = false := ⟨b, hb, hall b hb⟩
  simp only [hex, ↓reduceIte]

private lemma goodPot_eq_one_of_all_good {orient : E → V} {M' : E × Bool → ℝ}
    {e : E} {v : V} (hall : ∀ b, 0 < M' (e, b) → isGoodCopy orient v e b = true) :
    goodPot orient M' e v = 1 := by
  classical
  unfold goodPot
  have hno : ¬ ∃ b, 0 < M' (e, b) ∧ isGoodCopy orient v e b = false := by
    rintro ⟨b, hb, hbf⟩
    exact absurd (hbf.symm.trans (hall b hb)) (by decide)
  simp only [hno, ↓reduceIte]

/-- Telescoping potential inequality unifying Claim 4 Cases 1–3:
`vote_{v₁}(e₁, f) + vote_{u₂}(e₂, f) ≥ 2 * (goodPot(e₂, v₂) - goodPot(e₁, v₁))`. -/
private lemma claim4_potential_step [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {e₁ f e₂ : E} {u₁ v₁ u₂ v₂ : V}
    (he₁ : I.graph.IsLink e₁ u₁ v₁) (hf : I.graph.IsLink f v₁ u₂) (he₂ : I.graph.IsLink e₂ u₂ v₂)
    (hne₁ : e₁ ≠ f) (hne₂ : e₂ ≠ f)
    (hMe₁ : 0 < metaProjection Prod.fst M' e₁) (hMe₂ : 0 < metaProjection Prod.fst M' e₂) :
    2 * (goodPot orient M' e₂ v₂ - goodPot orient M' e₁ v₁) ≤
      I.vote v₁ (some e₁) (some f) + I.vote u₂ (some e₂) (some f) := by
  classical
  unfold goodPot
  split_ifs with h2 h1 h1
  · linarith [claim4_case2 horient hM'_stab he₁ hf he₂ hne₁ hne₂ hMe₁ hMe₂ (Or.inl h1)]
  · linarith [claim4_case3 I v₁ u₂ e₁ f e₂]
  · obtain ⟨b₁, hb₁_pos, hb₁_bad⟩ := h1
    obtain ⟨b₂, hb₂_pos⟩ := exists_pos_copy_of_proj_pos hM'_stab.toFractional.nonneg hMe₂
    have hb₂_good : isGoodCopy orient v₂ e₂ b₂ = true := by
      cases hg : isGoodCopy orient v₂ e₂ b₂
      · exact absurd ⟨b₂, hb₂_pos, hg⟩ h2
      · rfl
    linarith [claim4_case1 horient hM'_stab he₁ hf he₂ hne₁ hne₂
      hb₁_pos hb₁_bad hb₂_pos hb₂_good]
  · obtain ⟨b₂, hb₂_pos⟩ := exists_pos_copy_of_proj_pos hM'_stab.toFractional.nonneg hMe₂
    have hb₂_good : isGoodCopy orient v₂ e₂ b₂ = true := by
      cases hg : isGoodCopy orient v₂ e₂ b₂
      · exact absurd ⟨b₂, hb₂_pos, hg⟩ h2
      · rfl
    linarith [claim4_case2 horient hM'_stab he₁ hf he₂ hne₁ hne₂ hMe₁ hMe₂
      (Or.inr ⟨b₂, hb₂_pos, hb₂_good⟩)]

private lemma sum_zmod_diff_zero {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    ∑ i : ZMod m, (g (i + 1) - g i) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h := Fintype.sum_equiv (Equiv.addRight (1 : ZMod m))
    (fun i : ZMod m => g (i + 1)) (fun i : ZMod m => g i) (fun _ => rfl)
  linarith

private lemma sum_fin_diff_telescope (m : ℕ) (g : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
    simp_rw [hcs]
    rw [ih (fun i => g i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

private lemma unsat_of_phi_none_pos [Fintype E] {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (hφ : IsSensiblePairingNoSens4 G M N φ)
    {w : V} {f : E} (hf : G.Inc f w) (hpos : 0 < φ w none (some f)) :
    vertexLoad G M w < 1 := by
  refine hφ.sens3 w ?_
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun y hy => hφ.nonneg w none (none_mem_optIncEdges G w) y hy)
    ((some_mem_optIncEdges G).mpr hf))

/-- Every closed alternating walk has nonnegative vote sum under Theorem 3. -/
theorem popular_closedWalk_voteSum_nonneg [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {N : E → ℝ} {φ : V → Option E → Option E → ℝ}
    (P : ClosedAltWalk I.graph (metaProjection Prod.fst M') N φ) :
    0 ≤ P.voteSum (I := I) := by
  have : NeZero P.m := ⟨Nat.ne_of_gt P.hm⟩
  rw [P.voteSum_eq]
  have hle : ∑ i : ZMod P.m,
      2 * (goodPot orient M' (P.e (i + 1)) (P.v (i + 1)) - goodPot orient M' (P.e i) (P.v i)) ≤
      ∑ i : ZMod P.m,
        (I.vote (P.v i) (some (P.e i)) (some (P.f i)) +
         I.vote (P.u (i + 1)) (some (P.e (i + 1))) (some (P.f i))) :=
    Finset.sum_le_sum fun i _ =>
      claim4_potential_step horient hM'_stab (P.e_link i) (P.f_link i) (P.e_link (i + 1))
        (P.e_ne_f_left i) (P.e_ne_f_right i) (P.e_pos i) (P.e_pos (i + 1))
  rw [← Finset.mul_sum, sum_zmod_diff_zero (fun i => goodPot orient M' (P.e i) (P.v i)),
    mul_zero] at hle
  exact hle

/-- Every `M`-`M` open alternating walk has nonnegative vote sum under Theorem 3. -/
theorem popular_mmWalk_voteSum_nonneg [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {N : E → ℝ} {φ : V → Option E → Option E → ℝ}
    (P : MMAltWalk I.graph (metaProjection Prod.fst M') N φ) :
    0 ≤ P.voteSum (I := I) := by
  rw [P.voteSum_eq]
  have hle : ∑ i : Fin P.m,
      2 * (goodPot orient M' (P.e i.succ) (P.v i.succ) -
           goodPot orient M' (P.e i.castSucc) (P.v i.castSucc)) ≤
      ∑ i : Fin P.m,
        (I.vote (P.v i.castSucc) (some (P.e i.castSucc)) (some (P.f i)) +
         I.vote (P.u i.succ) (some (P.e i.succ)) (some (P.f i))) :=
    Finset.sum_le_sum fun i _ =>
      claim4_potential_step horient hM'_stab (P.e_link i.castSucc) (P.f_link i) (P.e_link i.succ)
        (P.e_ne_f_left i) (P.e_ne_f_right i) (P.e_pos i.castSucc) (P.e_pos i.succ)
  rw [← Finset.mul_sum,
    sum_fin_diff_telescope P.m (fun i => goodPot orient M' (P.e i) (P.v i))] at hle
  have hb0 := goodPot_bounds orient M' (P.e 0) (P.v 0)
  have hbm := goodPot_bounds orient M' (P.e (Fin.last P.m)) (P.v (Fin.last P.m))
  linarith

/-- Every `N`-`N` open alternating walk has vote sum at least `2` under Theorem 3 (`m = 0` and
`m = 1` are impossible by stability of `M'`). -/
theorem popular_nnWalk_voteSum_ge_two [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {N : E → ℝ} {φ : V → Option E → Option E → ℝ}
    (hφ : IsSensiblePairingNoSens4 I.graph (metaProjection Prod.fst M') N φ)
    (P : NNAltWalk I.graph (metaProjection Prod.fst M') N φ) :
    2 ≤ P.voteSum (I := I) := by
  have hunsat0 : vertexLoad I.graph (metaProjection Prod.fst M') (P.v 0) < 1 :=
    unsat_of_phi_none_pos hφ (inc_left_of_isLink (P.f_link 0)) P.phi_start
  have hunsatM : vertexLoad I.graph (metaProjection Prod.fst M') (P.u (Fin.last P.m)) < 1 :=
    unsat_of_phi_none_pos hφ (inc_right_of_isLink (P.f_link (Fin.last P.m))) P.phi_end
  cases hm : P.m with
  | zero =>
    have hlt := popularCopy_lt_one_of_unsat hM'_stab.toFractional
      (inc_left_of_isLink (P.f_link 0)) hunsat0 false
    have hlink' := (popularCopyInstance_isLink I orient (b := false)).mpr (P.f_link 0)
    rcases StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint
      hM'_stab hlink' hlt with ⟨hs0, _⟩ | ⟨hs1, _⟩
    · have := (isSaturated_metaProjection_iff I.graph Prod.fst M' (P.v 0)).mpr hs0
      rw [isSaturated_iff] at this; linarith
    · have h0last : (0 : Fin (P.m + 1)) = Fin.last P.m := Fin.ext (by simp [hm])
      rw [h0last] at hs1
      have := (isSaturated_metaProjection_iff I.graph Prod.fst M' (P.u (Fin.last P.m))).mpr hs1
      rw [isSaturated_iff] at this; linarith
  | succ k =>
    have h0lt : 0 < P.m := by omega
    let i0 : Fin P.m := ⟨0, h0lt⟩
    let ilast : Fin P.m := ⟨P.m - 1, by omega⟩
    have hi0_cast : i0.castSucc = 0 := Fin.ext rfl
    have hilast_succ : ilast.succ = Fin.last P.m := Fin.ext (by dsimp [ilast]; omega)
    have hunsat0' : vertexLoad I.graph (metaProjection Prod.fst M') (P.v i0.castSucc) < 1 := by
      rwa [hi0_cast]
    have hunsatM' : vertexLoad I.graph (metaProjection Prod.fst M') (P.u ilast.succ) < 1 := by
      rwa [hilast_succ]
    have ⟨hall0, hvote0⟩ := claim4_case4 horient hM'_stab
      (P.f_link i0.castSucc) (P.e_link i0) (P.e_ne_f_left i0) hunsat0' (P.e_pos i0)
    have ⟨hallM, hvoteM⟩ := claim4_case5 horient hM'_stab
      (P.e_link ilast) (P.f_link ilast.succ) (P.e_ne_f_right ilast) hunsatM' (P.e_pos ilast)
    have ht0 : goodPot orient M' (P.e i0) (P.v i0.succ) = 0 :=
      goodPot_eq_zero_of_all_bad hM'_stab.toFractional.nonneg (P.e_pos i0) hall0
    have htM : goodPot orient M' (P.e ilast) (P.v ilast.succ) = 1 :=
      goodPot_eq_one_of_all_good hallM
    cases k with
    | zero =>
      have hi_eq : i0 = ilast := Fin.ext (by dsimp [i0, ilast]; omega)
      rw [hi_eq] at ht0
      linarith
    | succ r =>
      -- `P.m = r + 2 ≥ 2`: regroup `P.voteSum` into boundary votes + `r + 1` interior steps.
      rw [P.voteSum_eq, Finset.sum_add_distrib]
      have hU_split :
          ∑ i : Fin P.m, I.vote (P.u i.castSucc) (some (P.e i)) (some (P.f i.castSucc)) =
          I.vote (P.u i0.castSucc) (some (P.e i0)) (some (P.f i0.castSucc)) +
          ∑ j : Fin (r + 1),
            I.vote (P.u ⟨j.val + 1, by omega⟩)
              (some (P.e ⟨j.val + 1, by omega⟩))
              (some (P.f ⟨j.val + 1, by omega⟩)) := by
        have hmeq : P.m = (r + 1) + 1 := by omega
        have h1 : ∑ i : Fin P.m, I.vote (P.u i.castSucc) (some (P.e i)) (some (P.f i.castSucc)) =
            ∑ i : Fin ((r + 1) + 1),
              I.vote (P.u ⟨i.val, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
                (some (P.f ⟨i.val, by omega⟩)) :=
          Fintype.sum_equiv (finCongr hmeq) _ _ fun i => rfl
        rw [h1, Fin.sum_univ_succ]
        rfl
      have hV_split : ∑ i : Fin P.m, I.vote (P.v i.succ) (some (P.e i)) (some (P.f i.succ)) =
          (∑ j : Fin (r + 1),
            I.vote (P.v ⟨j.val + 1, by omega⟩)
              (some (P.e ⟨j.val, by omega⟩))
              (some (P.f ⟨j.val + 1, by omega⟩))) +
          I.vote (P.v ilast.succ) (some (P.e ilast)) (some (P.f ilast.succ)) := by
        have hmeq : P.m = (r + 1) + 1 := by omega
        have h1 : ∑ i : Fin P.m, I.vote (P.v i.succ) (some (P.e i)) (some (P.f i.succ)) =
            ∑ i : Fin ((r + 1) + 1),
              I.vote (P.v ⟨i.val + 1, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
                (some (P.f ⟨i.val + 1, by omega⟩)) :=
          Fintype.sum_equiv (finCongr hmeq) _ _ fun i => rfl
        rw [h1, Fin.sum_univ_castSucc]
        congr 1
        simp only [Fin.val_last, ilast, Fin.succ_mk]
        have hr1 : r + 1 = P.m - 1 := by omega
        congr!
      let g : Fin (r + 2) → ℝ := fun j =>
        goodPot orient M' (P.e ⟨j.val, by omega⟩) (P.v ⟨j.val + 1, by omega⟩)
      have hstep : ∑ j : Fin (r + 1), 2 * (g j.succ - g j.castSucc) ≤
          ∑ j : Fin (r + 1),
            (I.vote (P.v ⟨j.val + 1, by omega⟩)
              (some (P.e ⟨j.val, by omega⟩)) (some (P.f ⟨j.val + 1, by omega⟩)) +
             I.vote (P.u ⟨j.val + 1, by omega⟩)
              (some (P.e ⟨j.val + 1, by omega⟩)) (some (P.f ⟨j.val + 1, by omega⟩))) :=
        Finset.sum_le_sum fun j _ =>
          claim4_potential_step horient hM'_stab
            (P.e_link ⟨j.val, by omega⟩)
            (P.f_link ⟨j.val + 1, by omega⟩)
            (P.e_link ⟨j.val + 1, by omega⟩)
            (P.e_ne_f_right ⟨j.val, by omega⟩)
            (P.e_ne_f_left ⟨j.val + 1, by omega⟩)
            (P.e_pos ⟨j.val, by omega⟩)
            (P.e_pos ⟨j.val + 1, by omega⟩)
      rw [← Finset.mul_sum, sum_fin_diff_telescope (r + 1) g, Finset.sum_add_distrib] at hstep
      have hg0 : g 0 = 0 := ht0
      have hgM : g (Fin.last (r + 1)) = 1 := by
        dsimp only [g, Fin.val_last]
        have hr1 : r + 1 = P.m - 1 := by omega
        have he1 : (⟨r + 1, by omega⟩ : Fin P.m) = ilast := Fin.ext (by dsimp [ilast]; omega)
        have hv1 : (⟨r + 1 + 1, by omega⟩ : Fin (P.m + 1)) = ilast.succ :=
          Fin.ext (by dsimp [ilast]; omega)
        rw [he1, hv1]; exact htM
      rw [hU_split, hV_split, hvote0, hvoteM]
      rw [hg0, hgM] at hstep
      linarith

/-- Every `M`-`N` open alternating walk has vote sum at least `1` under Theorem 3. -/
theorem popular_mnWalk_voteSum_ge_one [Fintype E] {I : StrictRoommatesInstance V E}
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M')
    {N : E → ℝ} {φ : V → Option E → Option E → ℝ}
    (hφ : IsSensiblePairingNoSens4 I.graph (metaProjection Prod.fst M') N φ)
    (P : MNAltWalk I.graph (metaProjection Prod.fst M') N φ) :
    1 ≤ P.voteSum (I := I) := by
  have hm := P.hm
  let ilast : Fin P.m := ⟨P.m - 1, by omega⟩
  have hunsatEnd : vertexLoad I.graph (metaProjection Prod.fst M') P.wEnd < 1 :=
    unsat_of_phi_none_pos hφ (inc_right_of_isLink P.f_link_last) P.phi_end
  have ⟨hallEnd, hvoteEnd⟩ := claim4_case5 horient hM'_stab
    (P.e_link ilast) P.f_link_last (P.e_ne_f_left ilast) hunsatEnd (P.e_pos ilast)
  have htEnd : goodPot orient M' (P.e ilast) (P.v ilast) = 1 :=
    goodPot_eq_one_of_all_good hallEnd
  rw [P.voteSum_eq]
  have hmeq : P.m = (P.m - 1) + 1 := by omega
  have hsplit : ∑ i : Fin P.m, I.vote (P.v i) (some (P.e i)) (some (P.f i)) =
      (∑ i : Fin (P.m - 1),
        I.vote (P.v ⟨i.val, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
          (some (P.f ⟨i.val, by omega⟩))) +
      I.vote (P.v ilast) (some (P.e ilast)) (some (P.f ilast)) := by
    have h1 : ∑ i : Fin P.m, I.vote (P.v i) (some (P.e i)) (some (P.f i)) =
        ∑ i : Fin ((P.m - 1) + 1),
          I.vote (P.v ⟨i.val, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
            (some (P.f ⟨i.val, by omega⟩)) :=
      Fintype.sum_equiv (finCongr hmeq) _ _ fun _ => rfl
    rw [h1, Fin.sum_univ_castSucc]
    rfl
  rw [hsplit, hvoteEnd]
  let g : Fin ((P.m - 1) + 1) → ℝ := fun i =>
    goodPot orient M' (P.e ⟨i.val, by omega⟩) (P.v ⟨i.val, by omega⟩)
  have hstep : ∑ i : Fin (P.m - 1), 2 * (g i.succ - g i.castSucc) ≤
      ∑ i : Fin (P.m - 1),
        (I.vote (P.v ⟨i.val, by omega⟩) (some (P.e ⟨i.val, by omega⟩))
          (some (P.f ⟨i.val, by omega⟩)) +
         I.vote (P.u ⟨i.val + 1, by omega⟩) (some (P.e ⟨i.val + 1, by omega⟩))
          (some (P.f ⟨i.val, by omega⟩))) :=
    Finset.sum_le_sum fun i _ =>
      claim4_potential_step horient hM'_stab
        (P.e_link ⟨i.val, by omega⟩) (P.f_link_mid i) (P.e_link ⟨i.val + 1, by omega⟩)
        (P.e_ne_f_left ⟨i.val, by omega⟩) (P.e_ne_f_right i)
        (P.e_pos ⟨i.val, by omega⟩) (P.e_pos ⟨i.val + 1, by omega⟩)
  rw [← Finset.mul_sum, sum_fin_diff_telescope (P.m - 1) g, Finset.sum_add_distrib] at hstep
  have hg0 := goodPot_bounds orient M' (P.e ⟨0, hm⟩) (P.v ⟨0, hm⟩)
  have hgLast : g (Fin.last (P.m - 1)) = 1 := htEnd
  have hg0_eq : g 0 = goodPot orient M' (P.e ⟨0, hm⟩) (P.v ⟨0, hm⟩) := rfl
  rw [hgLast, hg0_eq] at hstep
  linarith

private lemma list_sum_nonneg_of_mem {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

private lemma list_sum_neg {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map fun x => -(f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_pos_of_exists_pos {α : Type*} (l : List α) (f : α → ℝ)
    (hnn : ∀ x ∈ l, 0 ≤ f x) (hex : ∃ x ∈ l, 0 < f x) : 0 < (l.map f).sum := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; exact absurd h List.not_mem_nil
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx, hxpos⟩ := hex
    rcases List.mem_cons.mp hx with rfl | hxt
    · have ht := list_sum_nonneg_of_mem t f (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
      linarith
    · have ha := hnn a (List.mem_cons_self ..)
      have ht := ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) ⟨x, hxt, hxpos⟩
      linarith

/-- **Theorem 3 (`thm:maxpri`, parameterized by any stable half-matching `M'` of `I'`,
`main.tex:456-458`)**: the projection `M = metaProjection Prod.fst M'` is half-integral,
extra-popular even without `sens4` (hence extra-popular, popular fractional, and popular mixed),
and has maximum size among all `IsBarelyDefendableNoSens3` (in particular, all
`IsBarelyDefendable`) fractional-matchings. -/
theorem thm_maxpri_of_stable [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_half : IsHalfMatching (popularCopyInstance I orient).graph M')
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M') :
    let M := metaProjection Prod.fst M'
    IsHalfMatching I.graph M ∧
    I.IsExtraPopularNoSens4 M ∧
    I.IsExtraPopular M ∧
    I.IsPopularFractionalMatching M ∧
    I.IsPopularMixedMatching M ∧
    (∀ N, I.IsBarelyDefendableNoSens3 N → matchingSize N ≤ matchingSize M) ∧
    (∀ N, I.IsBarelyDefendable N → matchingSize N ≤ matchingSize M) := by
  let M := metaProjection Prod.fst M'
  have hM_half : IsHalfMatching I.graph M :=
    isHalfMatching_metaProjection I.graph Prod.fst hM'_half
  have hwalk_nonneg : ∀ {N : E → ℝ} {φ : V → Option E → Option E → ℝ},
      IsSensiblePairingNoSens4 I.graph M N φ →
      ∀ P : AltWalk I.graph M N φ, 0 ≤ P.voteSum (I := I) := by
    intro N φ hφ P
    cases P with
    | closed P => exact popular_closedWalk_voteSum_nonneg horient hM'_stab P
    | mm P => exact popular_mmWalk_voteSum_nonneg horient hM'_stab P
    | nn P =>
      change 0 ≤ P.voteSum (I := I)
      linarith [popular_nnWalk_voteSum_ge_two horient hM'_stab hφ P]
    | mn P =>
      change 0 ≤ P.voteSum (I := I)
      linarith [popular_mnWalk_voteSum_ge_one horient hM'_stab hφ P]
  have hstrict_of_gt : ∀ {N : E → ℝ} {φ : V → Option E → Option E → ℝ},
      IsSensiblePairingNoSens4 I.graph M N φ →
      matchingSize M < matchingSize N → 0 < I.deltaPairing φ := by
    intro N φ hφ hlt
    obtain ⟨Ls, hpos, hdelta, hsize⟩ := exists_sensiblePairing_walkDecomposition I hφ
    rw [hdelta]
    have hnn : ∀ p ∈ Ls, 0 ≤ p.1 * p.2.voteSum (I := I) := fun p hp =>
      mul_nonneg (le_of_lt (hpos p hp)) (hwalk_nonneg hφ p.2)
    have hex_nn : ∃ p ∈ Ls, 0 < p.1 * p.2.voteSum (I := I) := by
      have hsum_pos : 0 < (Ls.map fun p => p.1 * p.2.sizeDiff).sum := by linarith
      have hex_sz : ∃ p ∈ Ls, 0 < p.1 * p.2.sizeDiff := by
        by_contra hall
        push Not at hall
        have hle : (Ls.map fun p => p.1 * p.2.sizeDiff).sum ≤ 0 := by
          have := list_sum_nonneg_of_mem Ls (fun p => -(p.1 * p.2.sizeDiff))
            (fun p hp => by linarith [hall p hp])
          rw [list_sum_neg] at this
          linarith
        linarith
      obtain ⟨⟨wt, P⟩, hmem, hsz⟩ := hex_sz
      cases P with
      | closed P => rw [AltWalk.sizeDiff_closed, mul_zero] at hsz; linarith
      | mm P =>
        have hwt := hpos (wt, AltWalk.mm P) hmem
        rw [AltWalk.sizeDiff_mm] at hsz; linarith
      | mn P => rw [AltWalk.sizeDiff_mn, mul_zero] at hsz; linarith
      | nn P =>
        have hwt := hpos (wt, AltWalk.nn P) hmem
        have hv := popular_nnWalk_voteSum_ge_two horient hM'_stab hφ P
        refine ⟨(wt, AltWalk.nn P), hmem, ?_⟩
        rw [AltWalk.voteSum_nn]
        exact mul_pos hwt (by linarith)
    exact list_sum_pos_of_exists_pos Ls (fun p => p.1 * p.2.voteSum (I := I)) hnn hex_nn
  have hNoSens4 : I.IsExtraPopularNoSens4 M := by
    refine ⟨hM_half.toFractional, fun N _ φ hφ => ?_⟩
    obtain ⟨Ls, hpos, hdelta, _⟩ := exists_sensiblePairing_walkDecomposition I hφ
    rw [hdelta]
    exact list_sum_nonneg_of_mem Ls (fun p => p.1 * p.2.voteSum (I := I))
      fun p hp => mul_nonneg (le_of_lt (hpos p hp)) (hwalk_nonneg hφ p.2)
  have hExtra : I.IsExtraPopular M :=
    ⟨hM_half.toFractional, fun N hN φ hφ => hNoSens4.margin_nonneg N hN φ hφ.toNoSens4⟩
  have hMaxNoSens3 : ∀ N, I.IsBarelyDefendableNoSens3 N → matchingSize N ≤ matchingSize M := by
    intro N hN
    by_contra hlt
    push Not at hlt
    obtain ⟨ψ, hψ, hψ_nn⟩ := hN.exists_defending M hM_half.toFractional
    have hpos := hstrict_of_gt hψ.transpose hlt
    rw [deltaPairing_transpose] at hpos
    linarith
  have hMaxBarely : ∀ N, I.IsBarelyDefendable N → matchingSize N ≤ matchingSize M := fun N hN =>
    hMaxNoSens3 N ⟨hN.toFractional, fun K hK =>
      let ⟨ψ, hψ, hnn⟩ := hN.exists_defending K hK
      ⟨ψ, hψ.toNoSens3, hnn⟩⟩
  exact ⟨hM_half, hNoSens4, hExtra, hExtra.isPopularFractionalMatching,
    hExtra.isPopularMixedMatching, hMaxNoSens3, hMaxBarely⟩

/-- **Theorem 3 (`thm:maxpri`, `main.tex:456-458`)**: every finite strict roommates instance admits
a half-integral, extra-popular (even `IsExtraPopularNoSens4`) fractional-matching of maximum size
among all barely-defendable (even `IsBarelyDefendableNoSens3`) fractional-matchings, computed by
projecting a Tan stable half-matching of `popularCopyInstance`. See `PolyTime.lean` for
polynomial-time computability. -/
theorem thm_maxpri [Fintype V] [Fintype E] (I : StrictRoommatesInstance V E) :
    ∃ M : E → ℝ,
      IsHalfMatching I.graph M ∧
      I.IsExtraPopularNoSens4 M ∧
      I.IsExtraPopular M ∧
      I.IsPopularFractionalMatching M ∧
      I.IsPopularMixedMatching M ∧
      (∀ N, I.IsBarelyDefendableNoSens3 N → matchingSize N ≤ matchingSize M) ∧
      (∀ N, I.IsBarelyDefendable N → matchingSize N ≤ matchingSize M) := by
  classical
  let orient : E → V := fun e => (I.graph.exists_isLink e).choose
  have horient : ∀ e, I.graph.Inc e (orient e) := fun e =>
    inc_left_of_isLink (I.graph.exists_isLink e).choose_spec.choose_spec
  let I' := popularCopyInstance I orient
  let M' := tanHalfMatching I'
  exact ⟨metaProjection Prod.fst M',
    thm_maxpri_of_stable I horient
      (tanHalfMatching_isHalfMatching I')
      (tanHalfMatching_isWeaklyStable I')⟩

end Claim4AndTheorem3

/-! ### Remark 3 (`main.tex:553-557`): Verified Part 1, Repaired Part 2, and `P_6` Counterexample -/

section Remark3

variable {V : Type u} {E : Type v}

/-- **Remark 3, sentence 1 (`main.tex:553-554`)**: the Theorem 3 output `M` is extra-popular even
under the stronger notion omitting axiom `sens4` (`IsExtraPopularNoSens4`). -/
theorem remark3_part1_extraPopularNoSens4 [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_half : IsHalfMatching (popularCopyInstance I orient).graph M')
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M') :
    I.IsExtraPopularNoSens4 (metaProjection Prod.fst M') :=
  (thm_maxpri_of_stable I horient hM'_half hM'_stab).2.1

/-- **Remark 3, repaired sentence 2 (`main.tex:554-555`)**: the Theorem 3 output `M` has maximum
size among all `IsBarelyDefendableNoSens3` fractional-matchings (omitting `sens3` rather than
`sens4`, since transposition exchanges `sens3` and `sens4`). -/
theorem remark3_repaired_maxSize_barelyDefendableNoSens3 [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E)
    {orient : E → V} (horient : ∀ e, I.graph.Inc e (orient e))
    {M' : E × Bool → ℝ}
    (hM'_half : IsHalfMatching (popularCopyInstance I orient).graph M')
    (hM'_stab : (popularCopyInstance I orient).toRoommatesInstance.IsWeaklyStable M') :
    ∀ N, I.IsBarelyDefendableNoSens3 N →
      matchingSize N ≤ matchingSize (metaProjection Prod.fst M') :=
  (thm_maxpri_of_stable I horient hM'_half hM'_stab).2.2.2.2.2.1

/-- The 6-vertex path graph `P_6` (`0 - 1 - 2 - 3 - 4 - 5`) used to refute literal sentence 2 of
Remark 3 (`main.tex:554-555`). -/
def remark3Graph : Multigraph (Fin 6) (Fin 5) where
  ends
    | 0 => s(0, 1)
    | 1 => s(1, 2)
    | 2 => s(2, 3)
    | 3 => s(3, 4)
    | 4 => s(4, 5)

/-- Strict preference valuations on `P_6`: `1` and `2` prefer `e_1 = (1, 2)`, while `3` and `4`
prefer `e_3 = (3, 4)`. -/
def remark3Pref : Fin 6 → Fin 5 → ℝ
  | 0, 0 => 1
  | 1, 0 => 1
  | 1, 1 => 2
  | 2, 1 => 2
  | 2, 2 => 1
  | 3, 2 => 1
  | 3, 3 => 2
  | 4, 3 => 2
  | 4, 4 => 1
  | 5, 4 => 1
  | _, _ => 0

/-- Strict roommates instance on `P_6` refuting literal sentence 2 of Remark 3. -/
def remark3Instance : StrictRoommatesInstance (Fin 6) (Fin 5) where
  graph := remark3Graph
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro e
    fin_cases e <;> simp [remark3Graph]
  pref := remark3Pref
  pref_nonneg := by
    intro w e _
    fin_cases w <;> fin_cases e <;> norm_num [remark3Pref]
  prefEmpty := fun _ => 0
  prefEmpty_nonpos := fun _ => le_refl 0
  pref_strict := by
    intro w e₁ e₂ h1 h2 hne
    rw [Multigraph.inc_iff] at h1 h2
    fin_cases w <;> fin_cases e₁ <;> fin_cases e₂ <;> simp_all [remark3Graph, remark3Pref]
  prefEmpty_lt_pref := by
    intro w e he
    rw [Multigraph.inc_iff] at he
    fin_cases w <;> fin_cases e <;> simp_all [remark3Graph, remark3Pref]

/-- The fractional-matching `N = (3/5, 7/20, 3/5, 7/20, 3/5)` of size `5/2` on `P_6`. -/
noncomputable def remark3CounterN : Fin 5 → ℝ
  | 0 => 3 / 5
  | 1 => 7 / 20
  | 2 => 3 / 5
  | 3 => 7 / 20
  | 4 => 3 / 5

/-- The unique popular fractional-matching `M₀ = (0, 1, 0, 1, 0)` of size `2` on `P_6`. -/
private def remark3M0 : Fin 5 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0

private lemma incEdges_remark3 (v : Fin 6) :
    incEdges remark3Graph v =
      match v with
      | 0 => {0}
      | 1 => {0, 1}
      | 2 => {1, 2}
      | 3 => {2, 3}
      | 4 => {3, 4}
      | 5 => {4} := by
  ext e
  rw [mem_incEdges]
  match v with
  | 0 => fin_cases e <;> simp [remark3Graph, Multigraph.inc_iff]
  | 1 => fin_cases e <;> simp [remark3Graph, Multigraph.inc_iff]
  | 2 => fin_cases e <;> simp [remark3Graph, Multigraph.inc_iff]
  | 3 => fin_cases e <;> simp [remark3Graph, Multigraph.inc_iff]
  | 4 => fin_cases e <;> simp [remark3Graph, Multigraph.inc_iff]
  | 5 => fin_cases e <;> simp [remark3Graph, Multigraph.inc_iff]

private lemma remark3_vote_values :
    remark3Instance.vote 1 (some 1) (some 0) = 1 ∧
    remark3Instance.vote 1 (some 0) (some 1) = -1 ∧
    remark3Instance.vote 2 (some 1) (some 2) = 1 ∧
    remark3Instance.vote 2 (some 2) (some 1) = -1 ∧
    remark3Instance.vote 3 (some 3) (some 2) = 1 ∧
    remark3Instance.vote 3 (some 2) (some 3) = -1 ∧
    remark3Instance.vote 4 (some 3) (some 4) = 1 ∧
    remark3Instance.vote 4 (some 4) (some 3) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact remark3Instance.vote_eq_one_of_lt (by norm_num [remark3Instance, remark3Pref])
    | exact remark3Instance.vote_eq_neg_one_of_lt (by norm_num [remark3Instance, remark3Pref])

private lemma remark3_vertexLoad_eq (X : Fin 5 → ℝ) :
    vertexLoad remark3Graph X 0 = X 0 ∧
    vertexLoad remark3Graph X 1 = X 0 + X 1 ∧
    vertexLoad remark3Graph X 2 = X 1 + X 2 ∧
    vertexLoad remark3Graph X 3 = X 2 + X 3 ∧
    vertexLoad remark3Graph X 4 = X 3 + X 4 ∧
    vertexLoad remark3Graph X 5 = X 4 := by
  simp only [vertexLoad_eq, incEdges_remark3]
  refine ⟨by simp, by rw [Finset.sum_pair (by decide)],
    by rw [Finset.sum_pair (by decide)], by rw [Finset.sum_pair (by decide)],
    by rw [Finset.sum_pair (by decide)], by simp⟩

private lemma remark3_popularMixed_size_le_two {M : Fin 5 → ℝ}
    (hM : remark3Instance.IsPopularMixedMatching M) :
    matchingSize M ≤ 2 := by
  have hM0_frac : IsFractionalMatching remark3Graph remark3M0 := by
    refine ⟨fun e => by match e with | 0 | 1 | 2 | 3 | 4 => norm_num [remark3M0], fun v => ?_⟩
    have hL := remark3_vertexLoad_eq remark3M0
    match v with
    | 0 => rw [hL.1]; norm_num [remark3M0]
    | 1 => rw [hL.2.1]; norm_num [remark3M0]
    | 2 => rw [hL.2.2.1]; norm_num [remark3M0]
    | 3 => rw [hL.2.2.2.1]; norm_num [remark3M0]
    | 4 => rw [hL.2.2.2.2.1]; norm_num [remark3M0]
    | 5 => rw [hL.2.2.2.2.2]; norm_num [remark3M0]
  have hmargin := hM.margin_nonneg remark3M0 hM0_frac
  rw [StrictRoommatesInstance.mixedMargin_eq, Fin.sum_univ_six] at hmargin
  have hL0 := remark3_vertexLoad_eq remark3M0
  have hLM := remark3_vertexLoad_eq M
  have hv := remark3_vote_values
  simp only [remark3Instance, incEdges_remark3, hL0, hLM, remark3M0,
    Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1),
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2),
    Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3),
    Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4),
    StrictRoommatesInstance.vote_self, StrictRoommatesInstance.vote_some_none,
    StrictRoommatesInstance.vote_none_some] at hmargin
  have hv10 : remark3Instance.vote 1 (some 0) (some 1) = -1 := hv.2.1
  have hv22 : remark3Instance.vote 2 (some 2) (some 1) = -1 := hv.2.2.2.1
  have hv32 : remark3Instance.vote 3 (some 2) (some 3) = -1 := hv.2.2.2.2.2.1
  have hv44 : remark3Instance.vote 4 (some 4) (some 3) = -1 := hv.2.2.2.2.2.2.2
  dsimp only [remark3Instance] at hv10 hv22 hv32 hv44
  rw [hv10, hv22, hv32, hv44] at hmargin
  have h1 := hM.toFractional.vertexLoad_le_one 1
  have h2 := hM.toFractional.vertexLoad_le_one 2
  have h3 := hM.toFractional.vertexLoad_le_one 3
  have h4 := hM.toFractional.vertexLoad_le_one 4
  have hnn0 := hM.toFractional.nonneg 0
  have hnn1 := hM.toFractional.nonneg 1
  have hnn2 := hM.toFractional.nonneg 2
  have hnn3 := hM.toFractional.nonneg 3
  have hnn4 := hM.toFractional.nonneg 4
  change vertexLoad remark3Graph M 1 ≤ 1 at h1
  change vertexLoad remark3Graph M 2 ≤ 1 at h2
  change vertexLoad remark3Graph M 3 ≤ 1 at h3
  change vertexLoad remark3Graph M 4 ≤ 1 at h4
  rw [hLM.2.1] at h1
  rw [hLM.2.2.1] at h2
  rw [hLM.2.2.2.1] at h3
  rw [hLM.2.2.2.2.1] at h4
  rw [matchingSize_eq, Fin.sum_univ_five]
  linarith

private noncomputable def pairEnd (a : ℝ) (e0 : Fin 5) (x y : Option (Fin 5)) : ℝ :=
  if x = some e0 ∧ y = none then 3 / 5
  else if x = none ∧ y = some e0 then a
  else 0

private noncomputable def pairInternal (a b : ℝ) (ep eu : Fin 5) (x y : Option (Fin 5)) : ℝ :=
  if x = some ep ∧ y = some eu then min (7 / 20) b
  else if x = some ep ∧ y = none then 7 / 20 - min (7 / 20) b
  else if x = some eu ∧ y = none then 3 / 5
  else if x = none ∧ y = some eu then b - min (7 / 20) b
  else if x = none ∧ y = some ep then a
  else 0

/-- Defending `sens4`-free pairing witnessing `IsBarelyDefendableNoSens4` for `N` on `P_6`. -/
private noncomputable def remark3DefendingPairing (K : Fin 5 → ℝ) :
    Fin 6 → Option (Fin 5) → Option (Fin 5) → ℝ
  | 0 => pairEnd (K 0) 0
  | 1 => pairInternal (K 1) (K 0) 1 0
  | 2 => pairInternal (K 1) (K 2) 1 2
  | 3 => pairInternal (K 3) (K 2) 3 2
  | 4 => pairInternal (K 3) (K 4) 3 4
  | 5 => pairEnd (K 4) 4

private lemma min_seven_twentieths_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (7 / 20 : ℝ) * x ≤ min (7 / 20) x := by
  exact le_min (by nlinarith) (by nlinarith)

private lemma pairEnd_nonneg {a : ℝ} (ha : 0 ≤ a) (e0 : Fin 5) (x y : Option (Fin 5)) :
    0 ≤ pairEnd a e0 x y := by
  unfold pairEnd
  split_ifs <;> linarith

private lemma pairInternal_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ep eu : Fin 5)
    (x y : Option (Fin 5)) : 0 ≤ pairInternal a b ep eu x y := by
  unfold pairInternal
  split_ifs
  · exact le_min (by norm_num) hb
  · exact sub_nonneg.mpr (min_le_left _ _)
  · norm_num
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact ha
  · exact le_refl 0

private lemma remark3DefendingPairing_nonneg {K : Fin 5 → ℝ} (hK : ∀ e, 0 ≤ K e)
    (w : Fin 6) (x y : Option (Fin 5)) : 0 ≤ remark3DefendingPairing K w x y := by
  match w with
  | 0 => exact pairEnd_nonneg (hK 0) 0 x y
  | 1 => exact pairInternal_nonneg (hK 1) (hK 0) 1 0 x y
  | 2 => exact pairInternal_nonneg (hK 1) (hK 2) 1 2 x y
  | 3 => exact pairInternal_nonneg (hK 3) (hK 2) 3 2 x y
  | 4 => exact pairInternal_nonneg (hK 3) (hK 4) 3 4 x y
  | 5 => exact pairEnd_nonneg (hK 4) 4 x y

private lemma pairEnd_diag_zero (a : ℝ) (e0 e : Fin 5) :
    pairEnd a e0 (some e) (some e) = 0 := by
  simp [pairEnd]

private lemma pairInternal_diag_zero (a b : ℝ) {ep eu : Fin 5} (hne : ep ≠ eu) (e : Fin 5) :
    pairInternal a b ep eu (some e) (some e) = 0 := by
  unfold pairInternal
  split_ifs with h1
  · exact absurd (Option.some.inj h1.1 |>.symm.trans (Option.some.inj h1.2)) hne
  all_goals simp_all

private lemma remark3DefendingPairing_diag_zero (K : Fin 5 → ℝ) (w : Fin 6) (e : Fin 5) :
    remark3DefendingPairing K w (some e) (some e) = 0 := by
  match w with
  | 0 => exact pairEnd_diag_zero (K 0) 0 e
  | 1 => exact pairInternal_diag_zero (K 1) (K 0) (by decide) e
  | 2 => exact pairInternal_diag_zero (K 1) (K 2) (by decide) e
  | 3 => exact pairInternal_diag_zero (K 3) (K 2) (by decide) e
  | 4 => exact pairInternal_diag_zero (K 3) (K 4) (by decide) e
  | 5 => exact pairEnd_diag_zero (K 4) 4 e

private lemma pairInternal_row_sum {a b : ℝ} {ep eu : Fin 5} (hne : ep ≠ eu) :
    (pairInternal a b ep eu (some ep) none +
      (pairInternal a b ep eu (some ep) (some ep) +
        pairInternal a b ep eu (some ep) (some eu)) = 7 / 20) ∧
    (pairInternal a b ep eu (some eu) none +
      (pairInternal a b ep eu (some eu) (some ep) +
        pairInternal a b ep eu (some eu) (some eu)) = 3 / 5) := by
  constructor <;>
    (simp only [pairInternal, hne, hne.symm, Option.some.injEq, and_self, and_true,
      and_false, ↓reduceIte, reduceCtorEq]; ring)

private lemma pairInternal_col_sum {a b : ℝ} {ep eu : Fin 5} (hne : ep ≠ eu) :
    (pairInternal a b ep eu none (some ep) +
      (pairInternal a b ep eu (some ep) (some ep) +
        pairInternal a b ep eu (some eu) (some ep)) = a) ∧
    (pairInternal a b ep eu none (some eu) +
      (pairInternal a b ep eu (some ep) (some eu) +
        pairInternal a b ep eu (some eu) (some eu)) = b) := by
  constructor <;>
    (simp only [pairInternal, hne, hne.symm, Option.some.injEq, and_self, and_true,
      and_false, ↓reduceIte, reduceCtorEq]; ring)

private lemma pairEnd_vote {a : ℝ} {w : Fin 6} {e0 : Fin 5}
    {ψ : Fin 6 → Option (Fin 5) → Option (Fin 5) → ℝ}
    (hinc : incEdges remark3Graph w = {e0})
    (hpair : ∀ x y, ψ w x y = pairEnd a e0 x y) :
    remark3Instance.voteOfPairing ψ w = 3 / 5 - a := by
  rw [StrictRoommatesInstance.voteOfPairing_eq]
  change ∑ x ∈ optIncEdges remark3Graph w, ∑ y ∈ optIncEdges remark3Graph w,
    ψ w x y * remark3Instance.vote w x y = _
  simp_rw [hpair, sum_optIncEdges, hinc, Finset.sum_singleton]
  simp only [pairEnd, and_self, and_true, and_false, ↓reduceIte,
    reduceCtorEq, StrictRoommatesInstance.vote_self, StrictRoommatesInstance.vote_some_none,
    StrictRoommatesInstance.vote_none_some]
  ring

private lemma pairInternal_vote {a b : ℝ} {w : Fin 6} {ep eu : Fin 5} (hne : ep ≠ eu)
    {ψ : Fin 6 → Option (Fin 5) → Option (Fin 5) → ℝ}
    (hinc : incEdges remark3Graph w = {ep, eu})
    (hv : remark3Instance.vote w (some ep) (some eu) = 1)
    (hpair : ∀ x y, ψ w x y = pairInternal a b ep eu x y) :
    remark3Instance.voteOfPairing ψ w = 19 / 20 + min (7 / 20) b - a - b := by
  rw [StrictRoommatesInstance.voteOfPairing_eq]
  change ∑ x ∈ optIncEdges remark3Graph w, ∑ y ∈ optIncEdges remark3Graph w,
    ψ w x y * remark3Instance.vote w x y = _
  simp_rw [hpair, sum_optIncEdges, hinc, Finset.sum_pair hne]
  simp only [pairInternal, hne, hne.symm, Option.some.injEq, and_self, and_true,
    and_false, ↓reduceIte, reduceCtorEq,
    StrictRoommatesInstance.vote_self, StrictRoommatesInstance.vote_some_none,
    StrictRoommatesInstance.vote_none_some, hv]
  ring

/-- **Counterexample to literal sentence 2 of Remark 3 (`main.tex:554-555`)**: on the loopless
6-vertex path `P_6` (`remark3Instance`), `remark3CounterN = (3/5, 7/20, 3/5, 7/20, 3/5)` is
`IsBarelyDefendableNoSens4` and has size `5/2 > 2`, strictly larger than every
`IsPopularMixedMatching` (in particular, every `IsExtraPopular` fractional-matching and every
output of Theorem 3). -/
theorem remark3_literal_counterexample :
    remark3Instance.IsBarelyDefendableNoSens4 remark3CounterN ∧
    matchingSize remark3CounterN = 5 / 2 ∧
    ∀ M, remark3Instance.IsPopularMixedMatching M →
      matchingSize M < matchingSize remark3CounterN := by
  have hN_frac : IsFractionalMatching remark3Graph remark3CounterN := by
    refine ⟨fun e => by match e with | 0 | 1 | 2 | 3 | 4 => norm_num [remark3CounterN], fun v => ?_⟩
    have hL := remark3_vertexLoad_eq remark3CounterN
    match v with
    | 0 => rw [hL.1]; norm_num [remark3CounterN]
    | 1 => rw [hL.2.1]; norm_num [remark3CounterN]
    | 2 => rw [hL.2.2.1]; norm_num [remark3CounterN]
    | 3 => rw [hL.2.2.2.1]; norm_num [remark3CounterN]
    | 4 => rw [hL.2.2.2.2.1]; norm_num [remark3CounterN]
    | 5 => rw [hL.2.2.2.2.2]; norm_num [remark3CounterN]
  have hN_unsat : ∀ v : Fin 6, vertexLoad remark3Graph remark3CounterN v < 1 := by
    intro v
    have hL := remark3_vertexLoad_eq remark3CounterN
    match v with
    | 0 => rw [hL.1]; norm_num [remark3CounterN]
    | 1 => rw [hL.2.1]; norm_num [remark3CounterN]
    | 2 => rw [hL.2.2.1]; norm_num [remark3CounterN]
    | 3 => rw [hL.2.2.2.1]; norm_num [remark3CounterN]
    | 4 => rw [hL.2.2.2.2.1]; norm_num [remark3CounterN]
    | 5 => rw [hL.2.2.2.2.2]; norm_num [remark3CounterN]
  have hN_size : matchingSize remark3CounterN = 5 / 2 := by
    rw [matchingSize_eq, Fin.sum_univ_five]
    norm_num [remark3CounterN]
  have hBD : remark3Instance.IsBarelyDefendableNoSens4 remark3CounterN := by
    refine ⟨hN_frac, fun K hK => ⟨remark3DefendingPairing K, ?_, ?_⟩⟩
    · refine ⟨fun w x _ y _ => remark3DefendingPairing_nonneg hK.nonneg w x y,
        ?_, ?_, fun w _ => hN_unsat w, fun e u w _ => by
          rw [remark3DefendingPairing_diag_zero, remark3DefendingPairing_diag_zero]⟩
      · intro w e he
        change e ∈ incEdges remark3Graph w at he
        change ∑ y ∈ optIncEdges remark3Graph w,
          remark3DefendingPairing K w (some e) y = remark3CounterN e
        rw [sum_optIncEdges, incEdges_remark3]
        rw [incEdges_remark3] at he
        match w with
        | 0 =>
          rcases Finset.mem_singleton.mp he with rfl
          simp [remark3DefendingPairing, pairEnd, remark3CounterN]
        | 1 =>
          rw [Finset.pair_comm]
          rw [Finset.sum_pair (by decide : (1 : Fin 5) ≠ 0)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (pairInternal_row_sum (a := K 1) (b := K 0) (by decide : (1 : Fin 5) ≠ 0)).2
          · exact (pairInternal_row_sum (a := K 1) (b := K 0) (by decide : (1 : Fin 5) ≠ 0)).1
        | 2 =>
          rw [Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (pairInternal_row_sum (a := K 1) (b := K 2) (by decide : (1 : Fin 5) ≠ 2)).1
          · exact (pairInternal_row_sum (a := K 1) (b := K 2) (by decide : (1 : Fin 5) ≠ 2)).2
        | 3 =>
          dsimp only
          rw [Finset.pair_comm]
          rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 2)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (pairInternal_row_sum (a := K 3) (b := K 2) (by decide : (3 : Fin 5) ≠ 2)).2
          · exact (pairInternal_row_sum (a := K 3) (b := K 2) (by decide : (3 : Fin 5) ≠ 2)).1
        | 4 =>
          rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (pairInternal_row_sum (a := K 3) (b := K 4) (by decide : (3 : Fin 5) ≠ 4)).1
          · exact (pairInternal_row_sum (a := K 3) (b := K 4) (by decide : (3 : Fin 5) ≠ 4)).2
        | 5 =>
          rcases Finset.mem_singleton.mp he with rfl
          simp [remark3DefendingPairing, pairEnd, remark3CounterN]
      · intro w e he
        change e ∈ incEdges remark3Graph w at he
        change ∑ x ∈ optIncEdges remark3Graph w,
          remark3DefendingPairing K w x (some e) = K e
        rw [sum_optIncEdges, incEdges_remark3]
        rw [incEdges_remark3] at he
        match w with
        | 0 =>
          rcases Finset.mem_singleton.mp he with rfl
          simp [remark3DefendingPairing, pairEnd]
        | 1 =>
          rw [Finset.pair_comm]
          rw [Finset.sum_pair (by decide : (1 : Fin 5) ≠ 0)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (pairInternal_col_sum (a := K 1) (b := K 0) (by decide : (1 : Fin 5) ≠ 0)).2
          · exact (pairInternal_col_sum (a := K 1) (b := K 0) (by decide : (1 : Fin 5) ≠ 0)).1
        | 2 =>
          rw [Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (pairInternal_col_sum (a := K 1) (b := K 2) (by decide : (1 : Fin 5) ≠ 2)).1
          · exact (pairInternal_col_sum (a := K 1) (b := K 2) (by decide : (1 : Fin 5) ≠ 2)).2
        | 3 =>
          dsimp only
          rw [Finset.pair_comm]
          rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 2)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (pairInternal_col_sum (a := K 3) (b := K 2) (by decide : (3 : Fin 5) ≠ 2)).2
          · exact (pairInternal_col_sum (a := K 3) (b := K 2) (by decide : (3 : Fin 5) ≠ 2)).1
        | 4 =>
          rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact (pairInternal_col_sum (a := K 3) (b := K 4) (by decide : (3 : Fin 5) ≠ 4)).1
          · exact (pairInternal_col_sum (a := K 3) (b := K 4) (by decide : (3 : Fin 5) ≠ 4)).2
        | 5 =>
          rcases Finset.mem_singleton.mp he with rfl
          simp [remark3DefendingPairing, pairEnd]
    · rw [StrictRoommatesInstance.deltaPairing_eq, Fin.sum_univ_six]
      have hv := remark3_vote_values
      have hvp0 : remark3Instance.voteOfPairing (remark3DefendingPairing K) 0 = 3 / 5 - K 0 :=
        pairEnd_vote (incEdges_remark3 0) (fun _ _ => rfl)
      have hvp1 : remark3Instance.voteOfPairing (remark3DefendingPairing K) 1 =
          19 / 20 + min (7 / 20) (K 0) - K 1 - K 0 :=
        pairInternal_vote (by decide : (1 : Fin 5) ≠ 0)
          ((incEdges_remark3 1).trans (Finset.pair_comm 0 1)) hv.1 (fun _ _ => rfl)
      have hvp2 : remark3Instance.voteOfPairing (remark3DefendingPairing K) 2 =
          19 / 20 + min (7 / 20) (K 2) - K 1 - K 2 :=
        pairInternal_vote (by decide : (1 : Fin 5) ≠ 2)
          (incEdges_remark3 2) hv.2.2.1 (fun _ _ => rfl)
      have hvp3 : remark3Instance.voteOfPairing (remark3DefendingPairing K) 3 =
          19 / 20 + min (7 / 20) (K 2) - K 3 - K 2 :=
        pairInternal_vote (by decide : (3 : Fin 5) ≠ 2)
          ((incEdges_remark3 3).trans (Finset.pair_comm 2 3)) hv.2.2.2.2.1 (fun _ _ => rfl)
      have hvp4 : remark3Instance.voteOfPairing (remark3DefendingPairing K) 4 =
          19 / 20 + min (7 / 20) (K 4) - K 3 - K 4 :=
        pairInternal_vote (by decide : (3 : Fin 5) ≠ 4)
          (incEdges_remark3 4) hv.2.2.2.2.2.2.1 (fun _ _ => rfl)
      have hvp5 : remark3Instance.voteOfPairing (remark3DefendingPairing K) 5 = 3 / 5 - K 4 :=
        pairEnd_vote (incEdges_remark3 5) (fun _ _ => rfl)
      rw [hvp0, hvp1, hvp2, hvp3, hvp4, hvp5]
      have hLK := remark3_vertexLoad_eq K
      have h1 : vertexLoad remark3Graph K 1 ≤ 1 := hK.vertexLoad_le_one 1
      have h2 : vertexLoad remark3Graph K 2 ≤ 1 := hK.vertexLoad_le_one 2
      have h3 : vertexLoad remark3Graph K 3 ≤ 1 := hK.vertexLoad_le_one 3
      have h4 : vertexLoad remark3Graph K 4 ≤ 1 := hK.vertexLoad_le_one 4
      rw [hLK.2.1] at h1
      rw [hLK.2.2.1] at h2
      rw [hLK.2.2.2.1] at h3
      rw [hLK.2.2.2.2.1] at h4
      have hm0 := min_seven_twentieths_ge (hK.nonneg 0) (hK.le_one 0)
      have hm2 := min_seven_twentieths_ge (hK.nonneg 2) (hK.le_one 2)
      have hm4 := min_seven_twentieths_ge (hK.nonneg 4) (hK.le_one 4)
      have hk2_le := hK.le_one 2
      linarith
  exact ⟨hBD, hN_size, fun M hM => by linarith [remark3_popularMixed_size_le_two hM]⟩

end Remark3

end Papers.arxiv_2409_16173
