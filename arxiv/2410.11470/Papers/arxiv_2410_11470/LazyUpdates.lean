module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2410_11470.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# Lazy-Updates Lemma (`lem:lazy-updates`): Disproof on $K_{1,3}$ and Sharp Repairs

This module formalizes Appendix C.2 (`lem:lazy-updates`, `main.tex` lines 840–843) of
`arXiv:2410.11470`:

* `lazy_updates_internal_counterexample`: concrete 4-point star `Star4` (`K_{1,3}`) showing that
  literal `Opt_{k+s}(V) ≤ Opt_k(V')` is false for internal centers (`S ⊆ V`);
* `lazy_updates_internal_two_mul`: tight internal-center repair `Opt_{k+s}(V) ≤ 2 * Opt_k(V')`;
* `lazy_updates_ambient`: exact ambient-center version `Opt_{k+s}^U(V) ≤ Opt_k^U(V')`;
* `lazy_updates_of_subset`: exact deletions-only version (`V' ⊆ V`).
-/

public section

namespace Papers.arxiv_2410_11470

open scoped ENNReal NNReal symmDiff

section LazyUpdatesAnalysis

/-- The 4-point star metric space `K_{1,3}` with center `0` and leaves `1, 2, 3`, where
`d(0, i) = 1` for `i ≠ 0` and `d(i, j) = 2` for distinct leaves `i, j ≠ 0`. -/
@[ext]
structure Star4 where
  /-- Vertex index in `Fin 4` (`0` is the star center; `1, 2, 3` are leaves). -/
  val : Fin 4
  deriving DecidableEq, Fintype

/-- Explicit star metric distance on `Star4`. -/
@[expose] def star4Dist (x y : Star4) : ℝ :=
  if x = y then 0 else if x.val = 0 ∨ y.val = 0 then 1 else 2

theorem star4Dist_def (x y : Star4) :
    star4Dist x y = if x = y then 0 else if x.val = 0 ∨ y.val = 0 then 1 else 2 := by rfl

/-- Genuine `MetricSpace` structure on `Star4` (`K_{1,3}` shortest-path metric). -/
instance instMetricSpaceStar4 : MetricSpace Star4 where
  dist := star4Dist
  dist_self x := by simp [star4Dist]
  dist_comm x y := by
    simp only [star4Dist]
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h', Or.comm]
  dist_triangle x y z := by
    by_cases h1 : x = y
    · subst h1; simp [star4Dist]
    · by_cases h2 : y = z
      · subst h2; simp [star4Dist]
      · by_cases h3 : x = z
        · subst h3; simp only [star4Dist, h1, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [star4Dist, h1, h2, h3, ↓reduceIte]; split_ifs <;> norm_num
  eq_of_dist_eq_zero {x y} h := by
    simp only [star4Dist] at h
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    split_ifs at h <;> norm_num at h

private theorem star4_nndist_eq (x y : Star4) :
    (nndist x y : ℝ) = star4Dist x y := rfl

/-- **Disproof of literal internal-center `lem:lazy-updates`** (`main.tex` lines 840–843): on the
4-point star `K_{1,3}` (`Star4`), taking `V = {1, 2, 3}`, `V' = {0, 1, 2, 3}`, `k = 1`, `s = 1`
gives `|V ∆ V'| = 1 ≤ s`, `Opt_1(V') = 1`, and `Opt_2(V) = 2 > Opt_1(V')`. -/
theorem lazy_updates_internal_counterexample :
    ∃ (V V' : Finset Star4),
      (V ∆ V').card = 1 ∧
      optKCenter 1 V' = 1 ∧
      optKCenter 2 V = 2 ∧
      ¬ (optKCenter (1 + 1) V ≤ optKCenter 1 V') := by
  let p0 : Star4 := ⟨0⟩
  let p1 : Star4 := ⟨1⟩
  let p2 : Star4 := ⟨2⟩
  let p3 : Star4 := ⟨3⟩
  let V : Finset Star4 := {p1, p2, p3}
  let V' : Finset Star4 := {p0, p1, p2, p3}
  have h12 : p1 ≠ p2 := by decide
  have hdiff : (V ∆ V').card = 1 := by
    have heq : V ∆ V' = {p0} := by
      ext z
      simp only [V, V', Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      rcases z with ⟨i⟩
      fin_cases i <;> simp [p0, p1, p2, p3]
    rw [heq, Finset.card_singleton]
  have hd_zero_le_one : ∀ x ∈ V', (nndist x p0 : ℝ≥0∞) ≤ 1 := by
    intro x _
    have hle : nndist x p0 ≤ 1 := by
      rw [← NNReal.coe_le_coe, star4_nndist_eq, NNReal.coe_one]
      by_cases hx : x = p0
      · subst hx; simp [star4Dist]
      · simp [star4Dist, hx, p0]
    exact_mod_cast hle
  have hopt1_le : optKCenter 1 V' ≤ 1 := by
    refine (optKCenter_le_clusterCost (S := {p0}) ?_ (by simp)).trans ?_
    · simp [V']
    · rw [clusterCost_le_iff]
      intro x hx
      exact (pointDist_le_of_mem (Finset.mem_singleton_self p0)).trans (hd_zero_le_one x hx)
  have hopt1_ge : (1 : ℝ≥0∞) ≤ optKCenter 1 V' := by
    obtain ⟨S, _, hScard, hSeq⟩ := exists_optKCenter 1 V'
    rw [← hSeq]
    by_cases hS : S.Nonempty
    · have hex : ∃ x ∈ V', x ∉ S := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card hall
        have hV'card : V'.card = 4 := by decide
        omega
      obtain ⟨x, hxV', hxS⟩ := hex
      refine le_trans ?_ (pointDist_le_clusterCost hxV')
      obtain ⟨c, hcS, hcd⟩ := exists_mem_eq_pointDist hS x
      rw [← hcd]
      have hne : x ≠ c := fun h => hxS (h ▸ hcS)
      have hge : (1 : ℝ≥0) ≤ nndist x c := by
        rw [← NNReal.coe_le_coe, star4_nndist_eq]
        simp only [star4Dist, hne, ↓reduceIte, NNReal.coe_one]
        split_ifs <;> norm_num
      exact_mod_cast hge
    · rw [Finset.not_nonempty_iff_eq_empty.1 hS, clusterCost_empty_left ⟨p0, by simp [V']⟩]
      exact le_top
  have hopt1 : optKCenter 1 V' = 1 := le_antisymm hopt1_le hopt1_ge
  have hopt2_le : optKCenter 2 V ≤ 2 := by
    refine (optKCenter_le_clusterCost (S := {p1, p2}) ?_ ?_).trans ?_
    · intro z hz; simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    · simp [h12]
    · rw [clusterCost_le_iff]
      intro x _
      have hle : nndist x p1 ≤ 2 := by
        rw [← NNReal.coe_le_coe, star4_nndist_eq]
        simp only [star4Dist, NNReal.coe_ofNat]
        split_ifs <;> norm_num
      exact (pointDist_le_of_mem (Finset.mem_insert_self p1 {p2})).trans (by exact_mod_cast hle)
  have hopt2_ge : (2 : ℝ≥0∞) ≤ optKCenter 2 V := by
    obtain ⟨S, hSV, hScard, hSeq⟩ := exists_optKCenter 2 V
    rw [← hSeq]
    by_cases hS : S.Nonempty
    · have hex : ∃ x ∈ V, x ∉ S := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card hall
        have hVcard : V.card = 3 := by decide
        omega
      obtain ⟨x, hxV, hxS⟩ := hex
      refine le_trans ?_ (pointDist_le_clusterCost hxV)
      obtain ⟨c, hcS, hcd⟩ := exists_mem_eq_pointDist hS x
      rw [← hcd]
      have hne : x ≠ c := fun h => hxS (h ▸ hcS)
      have hx0 : x.val ≠ 0 := by
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hxV
        rcases hxV with rfl | rfl | rfl <;> decide
      have hc0 : c.val ≠ 0 := by
        have hcV := hSV hcS
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hcV
        rcases hcV with rfl | rfl | rfl <;> decide
      have hge : (2 : ℝ≥0) ≤ nndist x c := by
        rw [← NNReal.coe_le_coe, star4_nndist_eq]
        simp [star4Dist, hne, hx0, hc0]
      exact_mod_cast hge
    · rw [Finset.not_nonempty_iff_eq_empty.1 hS, clusterCost_empty_left ⟨p1, by simp [V]⟩]
      exact le_top
  have hopt2 : optKCenter 2 V = 2 := le_antisymm hopt2_le hopt2_ge
  refine ⟨V, V', hdiff, hopt1, hopt2, ?_⟩
  rw [show (1 + 1 : ℕ) = 2 from rfl, hopt2, hopt1]
  norm_num

/-- **Sharp internal-center repair of `lem:lazy-updates`**: for any metric space and `|W ∆ W'| ≤ s`,
`Opt_{k+s}(W) ≤ 2 * Opt_k(W')` (tight on `Star4` above). -/
theorem lazy_updates_internal_two_mul {V : Type*} [PseudoMetricSpace V] [DecidableEq V]
    {W W' : Finset V} {k s : ℕ} (hdiff : (W ∆ W').card ≤ s) :
    optKCenter (k + s) W ≤ 2 * optKCenter k W' := by
  classical
  by_cases htop : optKCenter k W' = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    exact le_top
  · obtain ⟨S', _, hS'card, hS'eq⟩ := exists_optKCenter k W'
    set r : ℝ≥0 := (optKCenter k W').toNNReal
    have hr : (r : ℝ≥0∞) = optKCenter k W' := ENNReal.coe_toNNReal htop
    have hcov' : ∀ x ∈ W', ∃ c ∈ S', nndist x c ≤ r := fun x hx =>
      clusterCost_le_coe_iff.1 (hS'eq.trans hr.symm).le x hx
    let ballOf : V → Finset V := fun c => (W ∩ W').filter fun x => nndist x c ≤ r
    let activeS' : Finset V := S'.filter fun c => (ballOf c).Nonempty
    let repOf : V → V := fun c =>
      if h : (ballOf c).Nonempty then h.choose else c
    let S₁ : Finset V := activeS'.image repOf
    let S₂ : Finset V := W \ W'
    let S : Finset V := S₁ ∪ S₂
    have hS₁W : S₁ ⊆ W := by
      intro u hu
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
      have hne : (ballOf c).Nonempty := (Finset.mem_filter.1 hc).2
      have hmem : repOf c ∈ ballOf c := by
        simp only [repOf, hne, ↓reduceDIte]; exact hne.choose_spec
      exact (Finset.mem_inter.1 (Finset.mem_filter.1 hmem).1).1
    have hSW : S ⊆ W := Finset.union_subset hS₁W Finset.sdiff_subset
    have hS₁card : S₁.card ≤ k :=
      Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hS'card)
    have hS₂card : S₂.card ≤ s := by
      have hsub : W \ W' ⊆ W ∆ W' := fun x hx =>
        Finset.mem_symmDiff.2 (Or.inl (Finset.mem_sdiff.1 hx))
      exact (Finset.card_le_card hsub).trans hdiff
    have hScard : S.card ≤ k + s :=
      (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS₁card hS₂card)
    refine (optKCenter_le_clusterCost hSW hScard).trans ?_
    have h2r : 2 * (r : ℝ≥0∞) = ((2 * r : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    rw [← hr, h2r, clusterCost_le_coe_iff]
    intro x hxW
    by_cases hxW' : x ∈ W'
    · obtain ⟨c, hcS', hxc⟩ := hcov' x hxW'
      have hxb : x ∈ ballOf c := Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hxW, hxW'⟩, hxc⟩
      have hne : (ballOf c).Nonempty := ⟨x, hxb⟩
      have hcAct : c ∈ activeS' := Finset.mem_filter.2 ⟨hcS', hne⟩
      have hrep_in : repOf c ∈ S := Finset.mem_union_left S₂ (Finset.mem_image_of_mem repOf hcAct)
      have hrep_ball : repOf c ∈ ballOf c := by
        simp only [repOf, hne, ↓reduceDIte]; exact hne.choose_spec
      have hrc : nndist (repOf c) c ≤ r := (Finset.mem_filter.1 hrep_ball).2
      refine ⟨repOf c, hrep_in, (nndist_triangle x c (repOf c)).trans ?_⟩
      rw [nndist_comm c (repOf c), two_mul]
      exact add_le_add hxc hrc
    · refine ⟨x, Finset.mem_union_right S₁ (Finset.mem_sdiff.2 ⟨hxW, hxW'⟩), ?_⟩
      simp

/-- **Exact ambient-center version of `lem:lazy-updates`**: when centers may be chosen from a
ground metric space `U ⊇ W` and `|W ∆ W'| ≤ s`, `Opt_{k+s}^U(W) ≤ Opt_k^U(W')`. -/
theorem lazy_updates_ambient {V : Type*} [PseudoMetricSpace V] [DecidableEq V]
    {U W W' : Finset V} {k s : ℕ} (hWU : W ⊆ U) (hdiff : (W ∆ W').card ≤ s) :
    optKCenterAmbient (k + s) U W ≤ optKCenterAmbient k U W' := by
  classical
  obtain ⟨S', hS'U, hS'card, hS'eq⟩ := exists_optKCenterAmbient k U W'
  let S : Finset V := S' ∪ (W \ W')
  have hSU : S ⊆ U := Finset.union_subset hS'U (Finset.sdiff_subset.trans hWU)
  have hS2 : (W \ W').card ≤ s := by
    have hsub : W \ W' ⊆ W ∆ W' := fun x hx =>
      Finset.mem_symmDiff.2 (Or.inl (Finset.mem_sdiff.1 hx))
    exact (Finset.card_le_card hsub).trans hdiff
  have hScard : S.card ≤ k + s :=
    (Finset.card_union_le S' (W \ W')).trans (Nat.add_le_add hS'card hS2)
  refine (optKCenterAmbient_le_clusterCost hSU hScard).trans ?_
  rw [← hS'eq, clusterCost_le_iff]
  intro x hxW
  by_cases hxW' : x ∈ W'
  · exact (pointDist_anti Finset.subset_union_left x).trans (pointDist_le_clusterCost hxW')
  · have hxS : x ∈ S := Finset.mem_union_right S' (Finset.mem_sdiff.2 ⟨hxW, hxW'⟩)
    exact ((pointDist_le_of_mem hxS).trans (by simp)).trans bot_le

/-- **Exact deletions-only version of `lem:lazy-updates`**: whenever `W' ⊆ W` and
`|W \ W'| ≤ s`, `Opt_{k+s}(W) ≤ Opt_k(W')`. -/
theorem lazy_updates_of_subset {V : Type*} [PseudoMetricSpace V] [DecidableEq V]
    {W W' : Finset V} {k s : ℕ} (hsub : W' ⊆ W) (hdiff : (W \ W').card ≤ s) :
    optKCenter (k + s) W ≤ optKCenter k W' := by
  classical
  obtain ⟨S', hS'W', hS'card, hS'eq⟩ := exists_optKCenter k W'
  let S : Finset V := S' ∪ (W \ W')
  have hSW : S ⊆ W := Finset.union_subset (hS'W'.trans hsub) Finset.sdiff_subset
  have hScard : S.card ≤ k + s :=
    (Finset.card_union_le S' (W \ W')).trans (Nat.add_le_add hS'card hdiff)
  refine (optKCenter_le_clusterCost hSW hScard).trans ?_
  rw [← hS'eq, clusterCost_le_iff]
  intro x hxW
  by_cases hxW' : x ∈ W'
  · exact (pointDist_anti Finset.subset_union_left x).trans (pointDist_le_clusterCost hxW')
  · have hxS : x ∈ S := Finset.mem_union_right S' (Finset.mem_sdiff.2 ⟨hxW, hxW'⟩)
    exact ((pointDist_le_of_mem hxS).trans (by simp)).trans bot_le

end LazyUpdatesAnalysis

end Papers.arxiv_2410_11470
