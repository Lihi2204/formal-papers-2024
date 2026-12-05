module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, "The DeMorganization of a
   locale", arXiv:2406.12486, https://arxiv.org/abs/2406.12486. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.Metric
public import Papers.arxiv_2406_12486.DeMorganization

/-!
# The DeMorganization of Metric Locales

Formalizes the theory of the DeMorganization sublocale on metric and metrizable frames without
isolated points from Igor Arrieta, *The DeMorganization of a locale* (`arXiv:2406.12486`,
`DeMorganization_final_revised.tex`).

In any regular frame `L` without isolated localic points (`[Order.IsRegularFrame L]`,
`[Order.HasNoIsolatedPoints L]`), every nonzero element `b` splits any dense element `a` (`aᶜ = ⊥`)
above two nonzero disjoint elements `c, d ≤ b` with `a ⊔ cᶜ = ⊤` and `a ⊔ dᶜ = ⊤`. Given a metric
diameter `d : Order.MetricDiameter L` and a proper dense element `a < ⊤`, Zorn's lemma and strong
recursion over `n : ℕ+` yield maximal stage families of nonzero elements of diameter `≤ 2 / n` and
disjoint sub-witnesses whose total joins `g, h` satisfy `g ⊓ h = ⊥`, `gᶜ ⊓ hᶜ = ⊥`, `hᶜ ≤ a ⊔ gᶜ`,
and `gᶜ ≤ a ⊔ hᶜ`. Hence every dense `a` dominates `gᶜ ⊔ gᶜᶜ` for some `g`, forcing
`Sublocale.booleanization = Sublocale.demorganization` on every metrizable frame without isolated
points and making every extremally disconnected metrizable frame without isolated points Boolean.

## Main declarations

- `Order.exists_disjoint_le_and_sup_compl_eq_top`: splitting `b ≠ ⊥` into disjoint `c, d ≤ b` well
  inside a dense `a`.
- `Order.MetricDiameter.not_exists_literal_maximal_stage_families`,
  `TopologicalSpace.Opens.not_exists_literal_maximal_stage_families_real`: erratum disproofs when
  `b ≠ ⊥` is omitted.
- `Order.MetricDiameter.stageSet`, `Order.MetricDiameter.stageLeft`,
  `Order.MetricDiameter.stageRight`, `Order.MetricDiameter.exists_maximal_disjoint_stage_families`:
  repaired Zorn stage sets and disjoint sub-witnesses with specification lemmas `stageSet_*`,
  `stageLeft_*`, `stageRight_*`, `sup_compl_stageLeft_eq_top`, `sup_compl_stageRight_eq_top`.
- `Order.MetricDiameter.exists_le_and_pnat_inf_compl_eq_bot_or_inf_eq_bot`: `1 / n` metric
  separation below `b ≠ ⊥`.
- `Order.MetricDiameter.stageLeftJoin`, `Order.MetricDiameter.stageRightJoin`,
  `Order.MetricDiameter.disjoint_and_compl_inf_and_compl_le_of_stage_families`,
  `Order.MetricDiameter.exists_disjoint_dense_compl_le_sup`: stage joins `g, h` and their bounds.
- `Order.MetricDiameter.exists_compl_sup_compl_compl_le`,
  `Order.exists_compl_sup_compl_compl_le_of_isMetrizableFrame`,
  `Order.MetricDiameter.booleanization_eq_demorganization`,
  `Sublocale.booleanization_eq_demorganization_of_isMetrizableFrame`,
  `Sublocale.booleanization_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
  `Sublocale.isBoolean_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
  `Order.compl_compl_eq_self_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
  `Order.sup_compl_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
  `Order.completeBooleanAlgebraOfExtremallyDisconnectedMetrizable`: main corollaries.
- `TopologicalSpace.Opens.exists_isRegular_and_mem_frontier_of_metricSpace`,
  `TopologicalSpace.Opens.isEmpty_pt_demorganization_of_metricSpace`,
  `TopologicalSpace.Opens.demorganization_eq_booleanization_and_lt_top_real`,
  `TopologicalSpace.Opens.nontrivial_extremallyDisconnected_metrizable_noIsolatedPoints_rat`:
  perfect metric spaces and intended-domain witnesses on `Opens ℝ` and `regularOpensSublocale ℚ`.

## Source correspondence

- `DeMorganization_final_revised.tex`: `sect4` remark
  (`exists_isRegular_and_mem_frontier_of_metricSpace`, `isEmpty_pt_demorganization_of_metricSpace`);
  `sect5`: `baselemma` (`exists_disjoint_le_and_sup_compl_eq_top`), `prop.construction`
  (`not_exists_literal_maximal_stage_families`, `not_exists_literal_maximal_stage_families_real`,
  `stageSet`, `stageLeft`, `stageRight`, `exists_maximal_disjoint_stage_families`), `cor.nee`
  (`exists_le_and_pnat_inf_compl_eq_bot_or_inf_eq_bot`), `mainmetriclocp` (`stageLeftJoin`,
  `stageRightJoin`, `disjoint_and_compl_inf_and_compl_le_of_stage_families`,
  `exists_disjoint_dense_compl_le_sup`), `last.cor.nw` (`exists_compl_sup_compl_compl_le`,
  `exists_compl_sup_compl_compl_le_of_isMetrizableFrame`), `main.corollary`
  (`booleanization_eq_demorganization`, `booleanization_eq_demorganization_of_isMetrizableFrame`,
  `demorganization_eq_booleanization_and_lt_top_real`), and final corollary
  (`booleanization_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
  `isBoolean_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
  `compl_compl_eq_self_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
  `sup_compl_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame`,
  `completeBooleanAlgebraOfExtremallyDisconnectedMetrizable`,
  `nontrivial_extremallyDisconnected_metrizable_noIsolatedPoints_rat`).

## Formalization Notes

- In `DeMorganization_final_revised.tex`, `prop.construction`
  (lines 366–375), condition `1n` writes $d(b) \le 2 / n$ without $b \ne 0$, while `4n` asserts
  maximality among families satisfying `1n`–`3n` and the header requires $0 \ne g_b, h_b \le b$ for
  $b \in B_n$. Adjoining $\bot$ preserves literal `1n`–`3n` and forces $\bot \in B_1$, contradicting
  $\bot \ne g_\bot \le \bot$. Disproved in
  `Order.MetricDiameter.not_exists_literal_maximal_stage_families` and
  `TopologicalSpace.Opens.not_exists_literal_maximal_stage_families_real`, and repaired in
  `Order.MetricDiameter.stageSet` and `Order.MetricDiameter.exists_maximal_disjoint_stage_families`
  by requiring `b ≠ ⊥` alongside `d b ≤ 2 / n` (matching the proof's seed $b' \ne 0$ at line 380).
-/

public section

namespace Papers.arxiv_2406_12486

/-! ### Splitting nonzero elements in regular frames without isolated points -/

namespace Order

open _root_.Order

private lemma exists_ne_bot_ratherBelow {L : Type*} [Order.Frame L] [IsRegularFrame L] {x : L}
    (hx : x ≠ ⊥) : ∃ z : L, z ≠ ⊥ ∧ RatherBelow z x := by
  by_contra! hall
  refine hx (le_bot_iff.mp ?_)
  rw [IsRegularFrame.eq_sSup_ratherBelow x]
  exact sSup_le fun z hz ↦ (Classical.byContradiction fun hne ↦ hall z hne hz).le

private lemma exists_disjoint_ne_bot_le {L : Type*} [Order.Frame L] [IsRegularFrame L]
    [HasNoIsolatedPoints L] {b : L} (hb : b ≠ ⊥) :
    ∃ u v : L, u ≠ ⊥ ∧ v ≠ ⊥ ∧ u ≤ b ∧ v ≤ b ∧ u ⊓ v = ⊥ := by
  by_contra! hno
  have hall : ∀ u v : L, u ≤ b → v ≤ b → u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥ := fun u v hu hv huv ↦ by
    by_cases hu0 : u = ⊥
    · exact Or.inl hu0
    · exact Or.inr (Classical.byContradiction fun hv0 ↦ hno u v hu0 hv0 hu hv huv)
  have htwo : ∀ x : L, x ≤ b → x = ⊥ ∨ x = b := fun x hxb ↦ by
    by_cases hx0 : x = ⊥
    · exact Or.inl hx0
    · obtain ⟨z, hz0, hzx⟩ := exists_ne_bot_ratherBelow hx0
      have hdisj : z ⊓ (b ⊓ zᶜ) = ⊥ := by
        calc z ⊓ (b ⊓ zᶜ) = b ⊓ (z ⊓ zᶜ) := by ac_rfl
          _ = ⊥ := by rw [inf_compl_eq_bot, inf_bot_eq]
      have hbzc : b ⊓ zᶜ = ⊥ :=
        (hall z (b ⊓ zᶜ) (hzx.le.trans hxb) inf_le_left hdisj).resolve_left hz0
      refine Or.inr (Eq.symm ?_)
      calc b = b ⊓ ⊤ := (inf_top_eq b).symm
        _ = b ⊓ (zᶜ ⊔ x) := by rw [ratherBelow_iff.mp hzx]
        _ = (b ⊓ zᶜ) ⊔ (b ⊓ x) := inf_sup_left b zᶜ x
        _ = x := by rw [hbzc, bot_sup_eq, inf_eq_right.mpr hxb]
  have hbc_ne_top : bᶜ ≠ ⊤ := fun htop ↦ hb (by rw [← inf_top_eq b, ← htop, inf_compl_eq_bot])
  have hcoe : ((Sublocale.openSublocale b : Sublocale L) : Set L) = {⊤, bᶜ} := by
    ext x
    rw [SetLike.mem_coe, Sublocale.mem_openSublocale_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases htwo (b ⊓ x) inf_le_left with hbot | heq
      · exact Or.inr (by rw [← hx, ← himp_inf_left b x, hbot, himp_bot])
      · exact Or.inl (hx.symm.trans (himp_eq_top_iff.mpr (inf_eq_left.mp heq)))
    · rintro (rfl | rfl)
      · exact himp_top
      · rw [← himp_bot b, himp_himp, inf_idem]
  have hbot_open : ((⊥ : Sublocale.openSublocale b) : L) = bᶜ := by
    rw [Sublocale.coe_bot_carrier, Sublocale.toNucleus_openSublocale,
      Nucleus.openNucleus_apply, himp_bot]
  have hbool : (Sublocale.openSublocale b).IsBoolean := by
    rw [Sublocale.isBoolean_iff]
    intro s
    rcases (hcoe ▸ s.2 : (s : L) ∈ ({⊤, bᶜ} : Set L)) with htop | hbc
    · have hs_top : s = ⊤ := Subtype.ext htop
      rw [hs_top, top_sup_eq]
    · have hs_bot : s = ⊥ := Subtype.ext (hbc.trans hbot_open.symm)
      rw [hs_bot, compl_bot, bot_sup_eq]
  have heq : Sublocale.openSublocale b = Sublocale.codenseSublocale bᶜ := by
    have hcod := Sublocale.eq_codenseSublocale_of_isBoolean hbool
    rwa [Sublocale.toNucleus_openSublocale, Nucleus.openNucleus_apply, himp_bot] at hcod
  have hprime : InfPrime bᶜ :=
    (Sublocale.infPrime_iff_coe_codenseSublocale hbc_ne_top).mpr (heq ▸ hcoe)
  exact HasNoIsolatedPoints.not_isIsolatedPoint bᶜ (isIsolatedPoint_iff.mpr ⟨hprime, b, heq.symm⟩)

/-- In any regular frame `L` without isolated localic points, given a dense element `a` (`aᶜ = ⊥`)
and a nonzero element `b ≠ ⊥`, there exist nonzero disjoint elements `c, d ≤ b` satisfying
`a ⊔ cᶜ = ⊤` and `a ⊔ dᶜ = ⊤`. -/
theorem exists_disjoint_le_and_sup_compl_eq_top
    {L : Type*} [Order.Frame L] [IsRegularFrame L] [HasNoIsolatedPoints L]
    {a b : L} (ha : aᶜ = ⊥) (hb : b ≠ ⊥) :
    ∃ c d : L, c ≠ ⊥ ∧ d ≠ ⊥ ∧ c ≤ b ∧ d ≤ b ∧ c ⊓ d = ⊥ ∧ a ⊔ cᶜ = ⊤ ∧ a ⊔ dᶜ = ⊤ := by
  obtain ⟨u, v, hu0, hv0, hub, hvb, huv⟩ := exists_disjoint_ne_bot_le hb
  have hau : a ⊓ u ≠ ⊥ := fun hbot ↦
    hu0 (le_bot_iff.mp ((le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hbot)).trans_eq ha))
  have hav : a ⊓ v ≠ ⊥ := fun hbot ↦
    hv0 (le_bot_iff.mp ((le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hbot)).trans_eq ha))
  obtain ⟨c, hc0, hc_rb⟩ := exists_ne_bot_ratherBelow hau
  obtain ⟨d, hd0, hd_rb⟩ := exists_ne_bot_ratherBelow hav
  have hcu : c ≤ u := hc_rb.le.trans inf_le_right
  have hdv : d ≤ v := hd_rb.le.trans inf_le_right
  exact ⟨c, d, hc0, hd0, hcu.trans hub, hdv.trans hvb,
    le_bot_iff.mp ((inf_le_inf hcu hdv).trans_eq huv),
    sup_comm cᶜ a ▸ ratherBelow_iff.mp (hc_rb.mono le_rfl inf_le_left),
    sup_comm dᶜ a ▸ ratherBelow_iff.mp (hd_rb.mono le_rfl inf_le_left)⟩

end Order

/-! ### Erratum disproof for literal maximal stage families -/

namespace Order.MetricDiameter

open _root_.Order _root_.Order.MetricDiameter

/-- Erratum disproof: for any metric diameter `d` on a frame `L` and any `a : L`, no sequence of
stage families `(B, g, h)` can satisfy the literal stage conditions without `b ≠ ⊥`, as adjoining
`⊥` preserves admissibility at stage `1`, forcing `⊥ ∈ B 1` and refuting `g 1 ⟨⊥, _⟩ ≠ ⊥`. -/
theorem not_exists_literal_maximal_stage_families
    {L : Type*} [Order.Frame L] (d : MetricDiameter L) (a : L) :
    ¬ ∃ (B : ℕ+ → Set L) (g h : ∀ n : ℕ+, B n → L),
      (∀ (n : ℕ+) (b : B n),
        g n b ≠ ⊥ ∧ h n b ≠ ⊥ ∧ g n b ≤ b.1 ∧ h n b ≤ b.1 ∧ g n b ⊓ h n b = ⊥) ∧
      (∀ n : ℕ+, ∀ b ∈ B n, d b ≤ 2 / (n : ENNReal)) ∧
      (∀ n : ℕ+, ∀ x : L, d x ≤ 1 / (n : ENNReal) →
        ∀ ⦃b₁ : L⦄, b₁ ∈ B n → ∀ ⦃b₂ : L⦄, b₂ ∈ B n → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂) ∧
      (∀ n : ℕ+, ∀ m < n, ∀ b ∈ B n, ∀ b' : B m, g m b' ⊓ b = ⊥ ∧ h m b' ⊓ b = ⊥) ∧
      (∀ n : ℕ+, ∀ C : Set L, (∀ b ∈ C, d b ≤ 2 / (n : ENNReal)) →
        (∀ x : L, d x ≤ 1 / (n : ENNReal) →
          ∀ ⦃b₁ : L⦄, b₁ ∈ C → ∀ ⦃b₂ : L⦄, b₂ ∈ C → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂) →
        (∀ m < n, ∀ b ∈ C, ∀ b' : B m, g m b' ⊓ b = ⊥ ∧ h m b' ⊓ b = ⊥) → B n ⊆ C → C = B n) ∧
      (∀ (n : ℕ+) (b : B n), a ⊔ (g n b)ᶜ = ⊤ ∧ a ⊔ (h n b)ᶜ = ⊤) := by
  rintro ⟨B, g, h, hgh, h1, h2, h3, h4, _⟩
  have heq : insert (⊥ : L) (B 1) = B 1 := by
    refine h4 1 (insert (⊥ : L) (B 1)) ?_ ?_ ?_ (Set.subset_insert _ _)
    · rintro b (rfl | hbB)
      · exact d.map_bot ▸ zero_le
      · exact h1 1 b hbB
    · intro x hx b₁ hb₁ b₂ hb₂ hxb₁ hxb₂
      exact h2 1 x hx
        ((Set.mem_insert_iff.mp hb₁).resolve_left fun h0 ↦ hxb₁ (by rw [h0, inf_bot_eq]))
        ((Set.mem_insert_iff.mp hb₂).resolve_left fun h0 ↦ hxb₂ (by rw [h0, inf_bot_eq]))
        hxb₁ hxb₂
    · rintro m hm b (rfl | hbB) b'
      · exact ⟨inf_bot_eq _, inf_bot_eq _⟩
      · exact h3 1 m hm b hbB b'
  have hspec := hgh 1 ⟨⊥, heq ▸ Set.mem_insert ⊥ (B 1)⟩
  exact hspec.1 (le_bot_iff.mp hspec.2.2.1)

end Order.MetricDiameter

namespace TopologicalSpace.Opens

open _root_.TopologicalSpace _root_.TopologicalSpace.Opens

private lemma compl_compl_singleton_eq_bot {X : Type*} [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] (x : X) :
    (⟨({x} : Set X)ᶜ, isOpen_compl_singleton⟩ : Opens X)ᶜ = ⊥ := by
  apply Opens.ext
  rw [coe_compl_eq_interior_compl, coe_bot]
  change interior (({x} : Set X)ᶜᶜ) = ∅
  rw [_root_.compl_compl, Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hyx : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  have hopen : IsOpen ({x} : Set X) := interior_eq_iff_isOpen.mp
    (Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr (hyx ▸ hy)))
  exact Order.HasNoIsolatedPoints.not_isIsolatedPoint _
    (isIsolatedPoint_primeElement_of_isOpen_singleton hopen)

/-- Concrete intended-domain erratum disproof on `TopologicalSpace.Opens ℝ` equipped with
`TopologicalSpace.Opens.emetricMetricDiameter ℝ` and the proper dense open set `ℝ \ {0}`: all
hypotheses of the stage construction hold, yet no literal maximal stage families exist without
`b ≠ ⊥`. -/
theorem not_exists_literal_maximal_stage_families_real :
    let a : Opens ℝ := ⟨({(0 : ℝ)} : Set ℝ)ᶜ, isOpen_compl_singleton⟩
    Order.HasNoIsolatedPoints (Opens ℝ) ∧ a < ⊤ ∧ aᶜ = ⊥ ∧
      ¬ ∃ (B : ℕ+ → Set (Opens ℝ)) (g h : ∀ n : ℕ+, B n → Opens ℝ),
        (∀ (n : ℕ+) (b : B n),
          g n b ≠ ⊥ ∧ h n b ≠ ⊥ ∧ g n b ≤ b.1 ∧ h n b ≤ b.1 ∧ g n b ⊓ h n b = ⊥) ∧
        (∀ n : ℕ+, ∀ b ∈ B n, emetricMetricDiameter ℝ b ≤ 2 / (n : ENNReal)) ∧
        (∀ n : ℕ+, ∀ x : Opens ℝ, emetricMetricDiameter ℝ x ≤ 1 / (n : ENNReal) →
          ∀ ⦃b₁ : Opens ℝ⦄, b₁ ∈ B n → ∀ ⦃b₂ : Opens ℝ⦄, b₂ ∈ B n →
            x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂) ∧
        (∀ n : ℕ+, ∀ m < n, ∀ b ∈ B n, ∀ b' : B m, g m b' ⊓ b = ⊥ ∧ h m b' ⊓ b = ⊥) ∧
        (∀ n : ℕ+, ∀ C : Set (Opens ℝ),
          (∀ b ∈ C, emetricMetricDiameter ℝ b ≤ 2 / (n : ENNReal)) →
          (∀ x : Opens ℝ, emetricMetricDiameter ℝ x ≤ 1 / (n : ENNReal) →
            ∀ ⦃b₁ : Opens ℝ⦄, b₁ ∈ C → ∀ ⦃b₂ : Opens ℝ⦄, b₂ ∈ C →
              x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂) →
          (∀ m < n, ∀ b ∈ C, ∀ b' : B m, g m b' ⊓ b = ⊥ ∧ h m b' ⊓ b = ⊥) → B n ⊆ C → C = B n) ∧
        (∀ (n : ℕ+) (b : B n), a ⊔ (g n b)ᶜ = ⊤ ∧ a ⊔ (h n b)ᶜ = ⊤) := by
  intro a
  refine ⟨hasNoIsolatedPoints_real, lt_top_iff_ne_top.mpr fun htop ↦ ?_,
    compl_compl_singleton_eq_bot (0 : ℝ),
    Order.MetricDiameter.not_exists_literal_maximal_stage_families (emetricMetricDiameter ℝ) a⟩
  exact (htop.symm ▸ mem_top (0 : ℝ) : (0 : ℝ) ∈ a) (Set.mem_singleton (0 : ℝ))

end TopologicalSpace.Opens

/-! ### Repaired inductive Zorn construction of maximal disjoint stage families -/

namespace Order.MetricDiameter

open _root_.Order _root_.Order.MetricDiameter

private lemma pnat_inv_pos (n : ℕ+) : (0 : ENNReal) < 1 / (n : ENNReal) :=
  ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top n)

private lemma pnat_two_div_pos (n : ℕ+) : (0 : ENNReal) < 2 / (n : ENNReal) :=
  ENNReal.div_pos (by norm_num) (ENNReal.natCast_ne_top n)

private lemma sup_biInf_lt_nat_eq_top {L : Type*} [Order.Frame L] (a : L) :
    ∀ (k : ℕ) (u : ℕ → L), (∀ j < k, a ⊔ u j = ⊤) → a ⊔ (⨅ j < k, u j) = ⊤
  | 0, _, _ => by simp
  | k + 1, u, hu => by
    have hsplit : (⨅ j < k + 1, u j) = (⨅ j < k, u j) ⊓ u k := le_antisymm
      (le_inf (le_iInf₂ fun j hj ↦ iInf₂_le j (Nat.lt_succ_of_lt hj))
        (iInf₂_le k (Nat.lt_succ_self k)))
      (le_iInf₂ fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
        (fun hlt ↦ inf_le_left.trans (iInf₂_le j hlt)) (fun heq ↦ heq ▸ inf_le_right))
    rw [hsplit, sup_inf_left, sup_biInf_lt_nat_eq_top a k u fun j hj ↦ hu j (Nat.lt_succ_of_lt hj),
      hu k (Nat.lt_succ_self k), top_inf_eq]

private lemma sup_biInf_lt_pnat_eq_top {L : Type*} [Order.Frame L] (a : L) (n : ℕ+)
    (u : ∀ m : ℕ+, m < n → L) (hu : ∀ (m : ℕ+) (hm : m < n), a ⊔ u m hm = ⊤) :
    a ⊔ (⨅ (m : ℕ+) (hm : m < n), u m hm) = ⊤ := by
  let v : ℕ → L := fun j ↦ ⨅ (m : ℕ+) (_ : m.1 = j) (hm : m < n), u m hm
  have hv : ∀ j < n.1, a ⊔ v j = ⊤ := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hv0 : v 0 = ⊤ := top_unique (le_iInf₂ fun m hm0 ↦ absurd hm0 m.ne_zero)
      rw [hv0, sup_top_eq]
    · have hvj : v j = u ⟨j, hj0⟩ hj := le_antisymm
        ((iInf_le (fun m : ℕ+ ↦ ⨅ (_ : m.1 = j) (hm : m < n), u m hm) ⟨j, hj0⟩).trans
          ((iInf_le _ rfl).trans (iInf_le _ hj)))
        (le_iInf₂ fun m hm_eq ↦ le_iInf fun _ ↦ by
          have hm : m = ⟨j, hj0⟩ := PNat.eq hm_eq
          subst hm; exact le_rfl)
      exact hvj ▸ hu ⟨j, hj0⟩ hj
  have heq : (⨅ j < n.1, v j) = ⨅ (m : ℕ+) (hm : m < n), u m hm := le_antisymm
    (le_iInf₂ fun m hm ↦ (iInf₂_le m.1 hm).trans
      ((iInf_le (fun k : ℕ+ ↦ ⨅ (_ : k.1 = m.1) (hk : k < n), u k hk) m).trans
        ((iInf_le _ rfl).trans (iInf_le _ hm))))
    (le_iInf₂ fun _ _ ↦ le_iInf₂ fun m _ ↦ le_iInf fun hm ↦ iInf₂_le m hm)
  exact heq ▸ sup_biInf_lt_nat_eq_top a n.1 v hv

private def IsStageBase {L : Type*} [Order.Frame L] (d : MetricDiameter L) (m : ℕ+)
    (B : Set L) : Prop :=
  B.Nonempty ∧ (∀ b ∈ B, b ≠ ⊥ ∧ d b ≤ 2 / (m : ENNReal)) ∧
    ∀ x : L, d x ≤ 1 / (m : ENNReal) →
      ∀ ⦃b₁ : L⦄, b₁ ∈ B → ∀ ⦃b₂ : L⦄, b₂ ∈ B → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂

section StageConstruction

variable {L : Type*} [Order.Frame L] [HasNoIsolatedPoints L] (d : MetricDiameter L) {a : L}

private noncomputable def rawPair (ha_dense : aᶜ = ⊥) (b : L) : L × L := by
  classical
  exact if hb : b = ⊥ then (⊥, ⊥) else
    let hex := @exists_disjoint_le_and_sup_compl_eq_top L _ d.isRegularFrame _ a b ha_dense hb
    (Exists.choose hex, Exists.choose (Exists.choose_spec hex))

private lemma rawPair_spec (ha_dense : aᶜ = ⊥) {b : L} (hb : b ≠ ⊥) :
    (rawPair d ha_dense b).1 ≠ ⊥ ∧ (rawPair d ha_dense b).2 ≠ ⊥ ∧
      (rawPair d ha_dense b).1 ≤ b ∧ (rawPair d ha_dense b).2 ≤ b ∧
      (rawPair d ha_dense b).1 ⊓ (rawPair d ha_dense b).2 = ⊥ ∧
      a ⊔ (rawPair d ha_dense b).1ᶜ = ⊤ ∧ a ⊔ (rawPair d ha_dense b).2ᶜ = ⊤ := by
  simp only [rawPair, hb, ↓reduceDIte]
  exact Exists.choose_spec (Exists.choose_spec
    (@exists_disjoint_le_and_sup_compl_eq_top L _ d.isRegularFrame _ a b ha_dense hb))

private def IsStageAdmissible (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (prev : ∀ m : ℕ+, m < n → Set L) (C : Set L) : Prop :=
  (∀ b ∈ C, b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal)) ∧
  (∀ x : L, d x ≤ 1 / (n : ENNReal) →
    ∀ ⦃b₁ : L⦄, b₁ ∈ C → ∀ ⦃b₂ : L⦄, b₂ ∈ C → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂) ∧
  (∀ (m : ℕ+) (hm : m < n), ∀ b ∈ C, ∀ b' : prev m hm,
    (rawPair d ha_dense b'.1).1 ⊓ b = ⊥ ∧ (rawPair d ha_dense b'.1).2 ⊓ b = ⊥)

private lemma exists_maximal_stage (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (prev : ∀ m : ℕ+, m < n → {B : Set L // IsStageBase d m B}) :
    ∃ B : Set L, B.Nonempty ∧
      Maximal (IsStageAdmissible d ha_dense n fun m hm ↦ (prev m hm).1) B := by
  let Bprev : ∀ m : ℕ+, m < n → Set L := fun m hm ↦ (prev m hm).1
  have hsup_m : ∀ (m : ℕ+) (hm : m < n),
      a ⊔ (⨅ b : Bprev m hm, (rawPair d ha_dense b.1).1ᶜ ⊓ (rawPair d ha_dense b.1).2ᶜ) = ⊤ := by
    intro m hm
    obtain ⟨_, hm1, hm2⟩ := (prev m hm).2
    have hdisc : IsDiscreteFamily (Subtype.val : Bprev m hm → L) :=
      d.isDiscreteFamily_of_forall_le (pnat_inv_pos m) fun x hx b₁ b₂ h₁ h₂ ↦
        Subtype.ext (hm2 x hx b₁.2 b₂.2 h₁ h₂)
    have hg_top : a ⊔ (⨅ b : Bprev m hm, (rawPair d ha_dense b.1).1ᶜ) = ⊤ := by
      rw [(hdisc.mono fun b ↦ (rawPair_spec d ha_dense (hm1 b.1 b.2).1).2.2.1).sup_iInf_compl]
      exact top_unique (le_iInf fun b ↦ ((rawPair_spec d ha_dense (hm1 b.1 b.2).1).2.2.2.2.2.1).ge)
    have hh_top : a ⊔ (⨅ b : Bprev m hm, (rawPair d ha_dense b.1).2ᶜ) = ⊤ := by
      rw [(hdisc.mono fun b ↦ (rawPair_spec d ha_dense (hm1 b.1 b.2).1).2.2.2.1).sup_iInf_compl]
      exact top_unique (le_iInf fun b ↦ ((rawPair_spec d ha_dense (hm1 b.1 b.2).1).2.2.2.2.2.2).ge)
    rw [iInf_inf_eq, sup_inf_left, hg_top, hh_top, top_inf_eq]
  let w : L := ⨅ (m : ℕ+) (hm : m < n) (b : Bprev m hm),
    (rawPair d ha_dense b.1).1ᶜ ⊓ (rawPair d ha_dense b.1).2ᶜ
  have haw : a ⊔ w = ⊤ := sup_biInf_lt_pnat_eq_top a n _ hsup_m
  have hw_ne_bot : w ≠ ⊥ := fun hw0 ↦ ha_lt.ne (by rw [← sup_bot_eq a, ← hw0, haw])
  have hcov : ⨆ u ∈ {u : L | d u ≤ 2 / (n : ENNReal)}, u ⊓ w = w := by
    rw [← sSup_inf_eq, d.sSup_le_eq_top (pnat_two_div_pos n), top_inf_eq]
  have hex_seed : ∃ u : L, d u ≤ 2 / (n : ENNReal) ∧ u ⊓ w ≠ ⊥ := by
    by_contra! hall; exact hw_ne_bot (hcov.symm.trans (iSup₂_eq_bot.mpr hall))
  obtain ⟨u, hu_diam, huw_ne⟩ := hex_seed
  let b₀ : L := u ⊓ w
  have hb₀_adm : IsStageAdmissible d ha_dense n Bprev {b₀} :=
    ⟨fun b hb ↦ Set.mem_singleton_iff.mp hb ▸ ⟨huw_ne, (d.apply_mono inf_le_left).trans hu_diam⟩,
      fun _ _ b₁ hb₁ b₂ hb₂ _ _ ↦
        (Set.mem_singleton_iff.mp hb₁).trans (Set.mem_singleton_iff.mp hb₂).symm,
      fun m hm b hb b' ↦ by
        rw [Set.mem_singleton_iff.mp hb]
        have hbw : b₀ ≤ (rawPair d ha_dense b'.1).1ᶜ ⊓ (rawPair d ha_dense b'.1).2ᶜ :=
          inf_le_right.trans ((iInf₂_le m hm).trans (iInf_le _ b'))
        exact ⟨disjoint_iff.mp (le_compl_iff_disjoint_left.mp (hbw.trans inf_le_left)),
          disjoint_iff.mp (le_compl_iff_disjoint_left.mp (hbw.trans inf_le_right))⟩⟩
  obtain ⟨B, hb₀B, hBmax⟩ := zorn_subset_nonempty
    {C : Set L | IsStageAdmissible d ha_dense n Bprev C}
    (fun c hcS hchain _ ↦ ⟨⋃₀ c,
      ⟨fun b ⟨s, hsc, hbs⟩ ↦ (hcS hsc).1 b hbs,
        fun x hx b₁ ⟨s₁, hs₁, hb₁⟩ b₂ ⟨s₂, hs₂, hb₂⟩ hxb₁ hxb₂ ↦
          (hchain.total hs₁ hs₂).elim
            (fun h12 ↦ (hcS hs₂).2.1 x hx (h12 hb₁) hb₂ hxb₁ hxb₂)
            (fun h21 ↦ (hcS hs₁).2.1 x hx hb₁ (h21 hb₂) hxb₁ hxb₂),
        fun m hm b ⟨s, hsc, hbs⟩ b' ↦ (hcS hsc).2.2 m hm b hbs b'⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
    {b₀} hb₀_adm
  exact ⟨B, ⟨b₀, hb₀B (Set.mem_singleton b₀)⟩, hBmax⟩

private noncomputable def stageStep (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (prev : ∀ m : ℕ+, m < n → {B : Set L // IsStageBase d m B}) :
    {B : Set L // IsStageBase d n B} :=
  let hex := exists_maximal_stage d ha_lt ha_dense n prev
  ⟨Classical.choose hex, (Classical.choose_spec hex).1,
    (Classical.choose_spec hex).2.prop.1, (Classical.choose_spec hex).2.prop.2.1⟩

private noncomputable def stagePack (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    ∀ n : ℕ+, {B : Set L // IsStageBase d n B} :=
  WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : ℕ+ → ℕ+ → Prop))
    (stageStep d ha_lt ha_dense)

/-- Maximal inductive stage family `B_n : Set L` at index `n : ℕ+` for a metric diameter `d` on a
frame `L` without isolated points and a proper dense element `a < ⊤` (`aᶜ = ⊥`). -/
noncomputable def stageSet (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+) : Set L :=
  (stagePack d ha_lt ha_dense n).1
/-- First disjoint nonzero sub-element `g_b ≤ b` well inside `a` for `b : stageSet d ... n`. -/
noncomputable def stageLeft (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) : L := (rawPair d ha_dense b.1).1
/-- Second disjoint nonzero sub-element `h_b ≤ b` well inside `a` for `b : stageSet d ... n`. -/
noncomputable def stageRight (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) : L := (rawPair d ha_dense b.1).2

private lemma stageSet_nonempty_and_maximal (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+) :
    (stageSet d ha_lt ha_dense n).Nonempty ∧
      Maximal (IsStageAdmissible d ha_dense n fun m _ ↦ stageSet d ha_lt ha_dense m)
        (stageSet d ha_lt ha_dense n) := by
  have hfix : stagePack d ha_lt ha_dense n =
      stageStep d ha_lt ha_dense n (fun m _ ↦ stagePack d ha_lt ha_dense m) :=
    WellFounded.fix_eq _ _ n
  have hval : stageSet d ha_lt ha_dense n = Classical.choose
      (exists_maximal_stage d ha_lt ha_dense n (fun m _ ↦ stagePack d ha_lt ha_dense m)) :=
    congrArg Subtype.val hfix
  have hspec := Classical.choose_spec
    (exists_maximal_stage d ha_lt ha_dense n (fun m _ ↦ stagePack d ha_lt ha_dense m))
  rwa [← hval] at hspec

/-- Each inductive stage set `stageSet d ha_lt ha_dense n` is nonempty. -/
theorem stageSet_nonempty (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+) :
    (stageSet d ha_lt ha_dense n).Nonempty := (stageSet_nonempty_and_maximal d ha_lt ha_dense n).1
/-- Every element `b` of `stageSet d ha_lt ha_dense n` is nonzero with diameter at most `2 / n`. -/
theorem stageSet_ne_bot_and_diam_le (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    {b : L} (hb : b ∈ stageSet d ha_lt ha_dense n) : b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal) :=
  (stageSet_nonempty_and_maximal d ha_lt ha_dense n).2.prop.1 b hb
/-- Any `x : L` with `d x ≤ 1 / n` meets at most one member of `stageSet d ha_lt ha_dense n`. -/
theorem stageSet_subsingleton_inter (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (x : L) (hx : d x ≤ 1 / (n : ENNReal)) {b₁ : L} (hb₁ : b₁ ∈ stageSet d ha_lt ha_dense n)
    {b₂ : L} (hb₂ : b₂ ∈ stageSet d ha_lt ha_dense n) (hxb₁ : x ⊓ b₁ ≠ ⊥) (hxb₂ : x ⊓ b₂ ≠ ⊥) :
    b₁ = b₂ :=
  (stageSet_nonempty_and_maximal d ha_lt ha_dense n).2.prop.2.1 x hx hb₁ hb₂ hxb₁ hxb₂
/-- Every `b ∈ stageSet d ha_lt ha_dense n` is disjoint from earlier-stage sub-witnesses. -/
theorem stageSet_disjoint_lt (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) {m n : ℕ+} (hmn : m < n)
    {b : L} (hb : b ∈ stageSet d ha_lt ha_dense n) (b' : stageSet d ha_lt ha_dense m) :
    stageLeft d ha_lt ha_dense m b' ⊓ b = ⊥ ∧ stageRight d ha_lt ha_dense m b' ⊓ b = ⊥ :=
  (stageSet_nonempty_and_maximal d ha_lt ha_dense n).2.prop.2.2 m hmn b hb b'
/-- `stageSet d ha_lt ha_dense n` is maximal under inclusion among admissible stage-`n` sets. -/
theorem stageSet_maximal (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+) (C : Set L)
    (hC1 : ∀ b ∈ C, b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal))
    (hC2 : ∀ x : L, d x ≤ 1 / (n : ENNReal) →
      ∀ ⦃b₁ : L⦄, b₁ ∈ C → ∀ ⦃b₂ : L⦄, b₂ ∈ C → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂)
    (hC3 : ∀ m < n, ∀ b ∈ C, ∀ b' : stageSet d ha_lt ha_dense m,
      stageLeft d ha_lt ha_dense m b' ⊓ b = ⊥ ∧ stageRight d ha_lt ha_dense m b' ⊓ b = ⊥)
    (hsub : stageSet d ha_lt ha_dense n ⊆ C) : C = stageSet d ha_lt ha_dense n :=
  Set.Subset.antisymm
    ((stageSet_nonempty_and_maximal d ha_lt ha_dense n).2.le_of_ge ⟨hC1, hC2, hC3⟩ hsub) hsub
/-- Every left stage sub-witness `stageLeft d ha_lt ha_dense n b` is nonzero. -/
theorem stageLeft_ne_bot (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) : stageLeft d ha_lt ha_dense n b ≠ ⊥ :=
  (rawPair_spec d ha_dense (stageSet_ne_bot_and_diam_le d ha_lt ha_dense n b.2).1).1
/-- Every right stage sub-witness `stageRight d ha_lt ha_dense n b` is nonzero. -/
theorem stageRight_ne_bot (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) : stageRight d ha_lt ha_dense n b ≠ ⊥ :=
  (rawPair_spec d ha_dense (stageSet_ne_bot_and_diam_le d ha_lt ha_dense n b.2).1).2.1
/-- `stageLeft d ha_lt ha_dense n b` lies below `b.1`. -/
theorem stageLeft_le (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) : stageLeft d ha_lt ha_dense n b ≤ b.1 :=
  (rawPair_spec d ha_dense (stageSet_ne_bot_and_diam_le d ha_lt ha_dense n b.2).1).2.2.1
/-- `stageRight d ha_lt ha_dense n b` lies below `b.1`. -/
theorem stageRight_le (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) : stageRight d ha_lt ha_dense n b ≤ b.1 :=
  (rawPair_spec d ha_dense (stageSet_ne_bot_and_diam_le d ha_lt ha_dense n b.2).1).2.2.2.1
/-- `stageLeft` and `stageRight` attached to the same `b` are disjoint. -/
theorem stageLeft_inf_stageRight (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) :
    stageLeft d ha_lt ha_dense n b ⊓ stageRight d ha_lt ha_dense n b = ⊥ :=
  (rawPair_spec d ha_dense (stageSet_ne_bot_and_diam_le d ha_lt ha_dense n b.2).1).2.2.2.2.1
/-- `stageLeft d ha_lt ha_dense n b` is rather below `a`: `a ⊔ (stageLeft ...)ᶜ = ⊤`. -/
theorem sup_compl_stageLeft_eq_top (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) : a ⊔ (stageLeft d ha_lt ha_dense n b)ᶜ = ⊤ :=
  (rawPair_spec d ha_dense (stageSet_ne_bot_and_diam_le d ha_lt ha_dense n b.2).1).2.2.2.2.2.1
/-- `stageRight d ha_lt ha_dense n b` is rather below `a`: `a ⊔ (stageRight ...)ᶜ = ⊤`. -/
theorem sup_compl_stageRight_eq_top (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) (n : ℕ+)
    (b : stageSet d ha_lt ha_dense n) : a ⊔ (stageRight d ha_lt ha_dense n b)ᶜ = ⊤ :=
  (rawPair_spec d ha_dense (stageSet_ne_bot_and_diam_le d ha_lt ha_dense n b.2).1).2.2.2.2.2.2

/-- Repaired inductive stage construction: in a metric frame `(L, d)` without isolated points, for
every proper dense element `a < ⊤` (`aᶜ = ⊥`), there exist stage families `B : ℕ+ → Set L` of
nonzero elements of diameter at most `2 / n` and disjoint nonzero sub-witnesses `g, h` well inside
`a` such that each `B n` is maximal under inclusion among admissible families at stage `n`. -/
theorem exists_maximal_disjoint_stage_families (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    ∃ (B : ℕ+ → Set L) (g h : ∀ n : ℕ+, B n → L),
      (∀ (n : ℕ+) (b : B n),
        g n b ≠ ⊥ ∧ h n b ≠ ⊥ ∧ g n b ≤ b.1 ∧ h n b ≤ b.1 ∧ g n b ⊓ h n b = ⊥) ∧
      (∀ n : ℕ+, ∀ b ∈ B n, b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal)) ∧
      (∀ n : ℕ+, ∀ x : L, d x ≤ 1 / (n : ENNReal) →
        ∀ ⦃b₁ : L⦄, b₁ ∈ B n → ∀ ⦃b₂ : L⦄, b₂ ∈ B n → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂) ∧
      (∀ n : ℕ+, ∀ m < n, ∀ b ∈ B n, ∀ b' : B m, g m b' ⊓ b = ⊥ ∧ h m b' ⊓ b = ⊥) ∧
      (∀ n : ℕ+, ∀ C : Set L, (∀ b ∈ C, b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal)) →
        (∀ x : L, d x ≤ 1 / (n : ENNReal) →
          ∀ ⦃b₁ : L⦄, b₁ ∈ C → ∀ ⦃b₂ : L⦄, b₂ ∈ C → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂) →
        (∀ m < n, ∀ b ∈ C, ∀ b' : B m, g m b' ⊓ b = ⊥ ∧ h m b' ⊓ b = ⊥) → B n ⊆ C → C = B n) ∧
      (∀ (n : ℕ+) (b : B n), a ⊔ (g n b)ᶜ = ⊤ ∧ a ⊔ (h n b)ᶜ = ⊤) :=
  ⟨stageSet d ha_lt ha_dense, stageLeft d ha_lt ha_dense, stageRight d ha_lt ha_dense,
    fun n b ↦ ⟨stageLeft_ne_bot d ha_lt ha_dense n b, stageRight_ne_bot d ha_lt ha_dense n b,
      stageLeft_le d ha_lt ha_dense n b, stageRight_le d ha_lt ha_dense n b,
      stageLeft_inf_stageRight d ha_lt ha_dense n b⟩,
    fun n _ hb ↦ stageSet_ne_bot_and_diam_le d ha_lt ha_dense n hb,
    fun n x hx _ hb₁ _ hb₂ h₁ h₂ ↦
      stageSet_subsingleton_inter d ha_lt ha_dense n x hx hb₁ hb₂ h₁ h₂,
    fun _ _ hmn _ hb b' ↦ stageSet_disjoint_lt d ha_lt ha_dense hmn hb b',
    fun n C hC1 hC2 hC3 hsub ↦ stageSet_maximal d ha_lt ha_dense n C hC1 hC2 hC3 hsub,
    fun n b ↦ ⟨sup_compl_stageLeft_eq_top d ha_lt ha_dense n b,
      sup_compl_stageRight_eq_top d ha_lt ha_dense n b⟩⟩

end StageConstruction

/-! ### Metric separation below nonzero elements and properties of the stage joins -/

/-- In any metric frame `(L, d)`, every nonzero element `b ≠ ⊥` dominates a nonzero element `c ≤ b`
separated from `bᶜ` by elements of diameter strictly less than `1 / n` for some `n : ℕ+`. -/
theorem exists_le_and_pnat_inf_compl_eq_bot_or_inf_eq_bot
    {L : Type*} [Order.Frame L] (d : MetricDiameter L) {b : L} (hb : b ≠ ⊥) :
    ∃ (c : L) (n : ℕ+), c ≠ ⊥ ∧ c ≤ b ∧
      ∀ x : L, d x < 1 / (n : ENNReal) → x ⊓ bᶜ = ⊥ ∨ x ⊓ c = ⊥ := by
  obtain ⟨c, n, hc_not_le, hcb⟩ :=
    d.exists_pnat_diamApprox_of_not_le (b := ⊥) fun hle ↦ hb (le_bot_iff.mp hle)
  refine ⟨c, n, fun hc0 ↦ hc_not_le hc0.le, d.le_of_diamApprox (pnat_inv_pos n) hcb,
    fun x hx ↦ Classical.or_iff_not_imp_right.mpr fun hxc ↦ ?_⟩
  exact le_bot_iff.mp
    ((inf_le_inf_right bᶜ (diamApprox_iff.mp hcb hx hxc)).trans_eq inf_compl_eq_bot)

private lemma eight_mul_sum_lt_inv_pnat (n : ℕ+) :
    (1 / ((8 * n : ℕ+) : ENNReal) + 2 / ((8 * n : ℕ+) : ENNReal)) +
      (1 / ((8 * n : ℕ+) : ENNReal) + 1 / ((8 * n : ℕ+) : ENNReal)) < 1 / (n : ENNReal) := by
  have hn0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hntop : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hcast : ((8 * n : ℕ+) : ENNReal) = 8 * (n : ENNReal) := by push_cast [PNat.mul_coe]; rfl
  have hinv : (8 * (n : ENNReal))⁻¹ = (8 : ENNReal)⁻¹ * (n : ENNReal)⁻¹ :=
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))
  rw [hcast, one_div, ENNReal.div_eq_inv_mul, hinv, one_div]
  have hring : ((8 : ENNReal)⁻¹ * (n : ENNReal)⁻¹ + ((8 : ENNReal)⁻¹ * (n : ENNReal)⁻¹) * 2) +
      ((8 : ENNReal)⁻¹ * (n : ENNReal)⁻¹ + (8 : ENNReal)⁻¹ * (n : ENNReal)⁻¹) =
      (n : ENNReal)⁻¹ * (5 / 8) := by rw [ENNReal.div_eq_inv_mul]; ring
  rw [hring]
  conv_rhs => rw [← mul_one ((n : ENNReal)⁻¹)]
  refine ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hntop) (ENNReal.inv_ne_top.mpr hn0) ?_
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

private lemma compl_iSup_le_sup_compl {L : Type*} [Order.Frame L] (d : MetricDiameter L) {a : L}
    {B : ℕ+ → Set L} {g h : ∀ n : ℕ+, B n → L}
    (hgh : ∀ (n : ℕ+) (b : B n),
      g n b ≠ ⊥ ∧ h n b ≠ ⊥ ∧ g n b ≤ b.1 ∧ h n b ≤ b.1 ∧ g n b ⊓ h n b = ⊥)
    (h1 : ∀ n : ℕ+, ∀ b ∈ B n, b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal))
    (h2 : ∀ n : ℕ+, ∀ x : L, d x ≤ 1 / (n : ENNReal) →
      ∀ ⦃b₁ : L⦄, b₁ ∈ B n → ∀ ⦃b₂ : L⦄, b₂ ∈ B n → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂)
    (h5 : ∀ (n : ℕ+) (b : B n), a ⊔ (g n b)ᶜ = ⊤ ∧ a ⊔ (h n b)ᶜ = ⊤)
    (hdense : (⨆ (n : ℕ+) (b : B n), g n b)ᶜ ⊓ (⨆ (n : ℕ+) (b : B n), h n b)ᶜ = ⊥) :
    (⨆ (n : ℕ+) (b : B n), h n b)ᶜ ≤ a ⊔ (⨆ (n : ℕ+) (b : B n), g n b)ᶜ := by
  let gSup : L := ⨆ (n : ℕ+) (b : B n), g n b
  let hSup : L := ⨆ (n : ℕ+) (b : B n), h n b
  by_contra hnot_le
  obtain ⟨c, n, hc_not_le, hc_approx⟩ := d.exists_pnat_diamApprox_of_not_le hnot_le
  have hc_le_hSupc : c ≤ hSupᶜ := d.le_of_diamApprox (pnat_inv_pos n) hc_approx
  let n21 : ℕ+ := 2 * n + 1
  have hsup_m : ∀ (m : ℕ+) (_ : m < n21), a ⊔ (⨅ b : B m, (g m b)ᶜ) = ⊤ := fun m _ ↦ by
    have hdisc : IsDiscreteFamily (Subtype.val : B m → L) :=
      d.isDiscreteFamily_of_forall_le (pnat_inv_pos m) fun x hx b₁ b₂ h₁' h₂' ↦
        Subtype.ext (h2 m x hx b₁.2 b₂.2 h₁' h₂')
    rw [(hdisc.mono fun b ↦ (hgh m b).2.2.1).sup_iInf_compl]
    exact top_unique (le_iInf fun b ↦ ((h5 m b).1).ge)
  let w : L := ⨅ (m : ℕ+) (_ : m < n21) (b : B m), (g m b)ᶜ
  have haw : a ⊔ w = ⊤ := sup_biInf_lt_pnat_eq_top a n21 _ hsup_m
  let b₀ : L := c ⊓ w
  have hb₀_ne : b₀ ≠ ⊥ := fun hb₀ ↦ hc_not_le <| by
    have hca : a ⊔ c = a := by
      calc a ⊔ c = (a ⊔ c) ⊓ (a ⊔ w) := by rw [haw, inf_top_eq]
        _ = a := by rw [← sup_inf_left, show c ⊓ w = b₀ from rfl, hb₀, sup_bot_eq]
    exact le_sup_right.trans (hca.le.trans le_sup_left)
  have hex_k : ∃ (k : ℕ+), 2 * n < k ∧ ∃ b : B k, g k b ⊓ b₀ ≠ ⊥ := by
    by_contra! hall
    have hall_all : ∀ (k : ℕ+) (b : B k), b₀ ⊓ g k b = ⊥ := fun k b ↦ by
      by_cases hk : 2 * n < k
      · exact inf_comm (g k b) b₀ ▸ hall k hk b
      · have hlt : k < n21 := Nat.lt_succ_of_le (not_lt.mp hk)
        exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp
          (inf_le_right.trans ((iInf₂_le k hlt).trans (iInf_le _ b))))
    have hb₀_gSup : b₀ ≤ gSupᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff, inf_iSup_eq]
      exact iSup_eq_bot.mpr fun k ↦ (inf_iSup_eq b₀ _).trans (iSup_eq_bot.mpr (hall_all k))
    exact hb₀_ne (le_bot_iff.mp ((le_inf hb₀_gSup (inf_le_left.trans hc_le_hSupc)).trans_eq hdense))
  obtain ⟨k, hk, b, hgb⟩ := hex_k
  let x : L := g k b ⊔ h k b
  have h2k_lt : 2 / (k : ENNReal) < 1 / (n : ENNReal) := by
    rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr k.ne_zero))
        (Or.inl (ENNReal.natCast_ne_top k)), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr n.ne_zero))
        (Or.inl (ENNReal.natCast_ne_top n))]
    exact_mod_cast hk
  have hx_diam : d x < 1 / (n : ENNReal) :=
    ((d.apply_mono (sup_le (hgh k b).2.2.1 (hgh k b).2.2.2.1)).trans (h1 k b.1 b.2).2).trans_lt
      h2k_lt
  have hxc : x ⊓ c ≠ ⊥ := fun hbot ↦
    hgb (le_bot_iff.mp ((inf_le_inf le_sup_left inf_le_left).trans_eq hbot))
  have hhk_le : h k b ≤ hSup ⊓ hSupᶜ :=
    le_inf (le_iSup₂ (f := fun (m : ℕ+) (b' : B m) ↦ h m b') k b)
      (le_sup_right.trans (diamApprox_iff.mp hc_approx hx_diam hxc))
  exact (hgh k b).2.1 (le_bot_iff.mp (hhk_le.trans_eq inf_compl_eq_bot))

/-- For any maximal stage families `(B, g, h)` in a metric frame `(L, d)`, the total joins
`gSup = ⨆ n b, g n b` and `hSup = ⨆ n b, h n b` are disjoint, have dense join
(`gSupᶜ ⊓ hSupᶜ = ⊥`), and satisfy `hSupᶜ ≤ a ⊔ gSupᶜ` and `gSupᶜ ≤ a ⊔ hSupᶜ`. -/
theorem disjoint_and_compl_inf_and_compl_le_of_stage_families
    {L : Type*} [Order.Frame L] (d : MetricDiameter L) {a : L}
    {B : ℕ+ → Set L} {g h : ∀ n : ℕ+, B n → L}
    (hgh : ∀ (n : ℕ+) (b : B n),
      g n b ≠ ⊥ ∧ h n b ≠ ⊥ ∧ g n b ≤ b.1 ∧ h n b ≤ b.1 ∧ g n b ⊓ h n b = ⊥)
    (h1 : ∀ n : ℕ+, ∀ b ∈ B n, b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal))
    (h2 : ∀ n : ℕ+, ∀ x : L, d x ≤ 1 / (n : ENNReal) →
      ∀ ⦃b₁ : L⦄, b₁ ∈ B n → ∀ ⦃b₂ : L⦄, b₂ ∈ B n → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂)
    (h3 : ∀ n : ℕ+, ∀ m < n, ∀ b ∈ B n, ∀ b' : B m, g m b' ⊓ b = ⊥ ∧ h m b' ⊓ b = ⊥)
    (h4 : ∀ n : ℕ+, ∀ C : Set L, (∀ b ∈ C, b ≠ ⊥ ∧ d b ≤ 2 / (n : ENNReal)) →
      (∀ x : L, d x ≤ 1 / (n : ENNReal) →
        ∀ ⦃b₁ : L⦄, b₁ ∈ C → ∀ ⦃b₂ : L⦄, b₂ ∈ C → x ⊓ b₁ ≠ ⊥ → x ⊓ b₂ ≠ ⊥ → b₁ = b₂) →
      (∀ m < n, ∀ b ∈ C, ∀ b' : B m, g m b' ⊓ b = ⊥ ∧ h m b' ⊓ b = ⊥) → B n ⊆ C → C = B n)
    (h5 : ∀ (n : ℕ+) (b : B n), a ⊔ (g n b)ᶜ = ⊤ ∧ a ⊔ (h n b)ᶜ = ⊤) :
    let gSup : L := ⨆ (n : ℕ+) (b : B n), g n b
    let hSup : L := ⨆ (n : ℕ+) (b : B n), h n b
    gSup ⊓ hSup = ⊥ ∧ gSupᶜ ⊓ hSupᶜ = ⊥ ∧ hSupᶜ ≤ a ⊔ gSupᶜ ∧ gSupᶜ ≤ a ⊔ hSupᶜ := by
  intro gSup hSup
  have hdisj : gSup ⊓ hSup = ⊥ := by
    rw [iSup_inf_eq]
    refine iSup_eq_bot.mpr fun n₁ ↦ (iSup_inf_eq _ _).trans <| iSup_eq_bot.mpr fun b₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_eq_bot.mpr fun n₂ ↦ (inf_iSup_eq _ _).trans <| iSup_eq_bot.mpr fun b₂ ↦ ?_
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact le_bot_iff.mp
        ((inf_le_inf_left _ (hgh n₂ b₂).2.2.2.1).trans_eq (h3 n₂ n₁ hlt b₂.1 b₂.2 b₁).1)
    · by_cases hb : b₁ = b₂
      · exact hb ▸ (hgh n₁ b₁).2.2.2.2
      · have hdisc : IsDiscreteFamily (Subtype.val : B n₁ → L) :=
          d.isDiscreteFamily_of_forall_le (pnat_inv_pos n₁) fun x hx u₁ u₂ hu₁ hu₂ ↦
            Subtype.ext (h2 n₁ x hx u₁.2 u₂.2 hu₁ hu₂)
        exact le_bot_iff.mp
          ((inf_le_inf (hgh n₁ b₁).2.2.1 (hgh n₁ b₂).2.2.2.1).trans_eq (hdisc.inf_eq_bot hb))
    · rw [inf_comm]
      exact le_bot_iff.mp
        ((inf_le_inf_left _ (hgh n₁ b₁).2.2.1).trans_eq (h3 n₁ n₂ hgt b₁.1 b₁.2 b₂).2)
  have hdense : gSupᶜ ⊓ hSupᶜ = ⊥ := by
    by_contra hne
    obtain ⟨c, n, hc_ne, hc_le, hc_sep⟩ :=
      exists_le_and_pnat_inf_compl_eq_bot_or_inf_eq_bot d hne
    have heqqq : ∀ y : L, d y < 1 / (n : ENNReal) → y ⊓ c ≠ ⊥ → y ⊓ gSup = ⊥ := fun y hy hyc ↦ by
      have hy_le : y ≤ (gSupᶜ ⊓ hSupᶜ)ᶜᶜ :=
        le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ((hc_sep y hy).resolve_right hyc))
      rw [compl_compl_inf_distrib, compl_compl_compl, compl_compl_compl] at hy_le
      exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp (hy_le.trans inf_le_left))
    let n8 : ℕ+ := 8 * n
    have hcov : ⨆ u ∈ {u : L | d u < 1 / (n8 : ENNReal)}, u ⊓ c = c := by
      rw [← sSup_inf_eq, d.sSup_lt_eq_top (pnat_inv_pos n8), top_inf_eq]
    have hex_d₀ : ∃ u : L, d u < 1 / (n8 : ENNReal) ∧ u ⊓ c ≠ ⊥ := by
      by_contra! hall; exact hc_ne (hcov.symm.trans (iSup₂_eq_bot.mpr hall))
    obtain ⟨u, hu_lt, huc_ne⟩ := hex_d₀
    let d₀ : L := u ⊓ c
    have hd₀_lt : d d₀ < 1 / (n8 : ENNReal) := (d.apply_mono inf_le_left).trans_lt hu_lt
    have hd₀_not_mem : d₀ ∉ B n8 := fun hmem ↦ by
      let b₀ : B n8 := ⟨d₀, hmem⟩
      have hg_le : g n8 b₀ ≤ gSup ⊓ gSupᶜ :=
        le_inf (le_iSup₂ (f := fun (m : ℕ+) (b' : B m) ↦ g m b') n8 b₀)
          ((hgh n8 b₀).2.2.1.trans (inf_le_right.trans (hc_le.trans inf_le_left)))
      exact (hgh n8 b₀).1 (le_bot_iff.mp (hg_le.trans_eq inf_compl_eq_bot))
    have hnot_both : ∀ x : L, d x ≤ 1 / (n8 : ENNReal) →
        ∀ b ∈ B n8, x ⊓ b ≠ ⊥ → x ⊓ d₀ ≠ ⊥ → False := fun x hx b hb hxb hxd ↦ by
      have hxb_diam : d (x ⊔ b) ≤ 1 / (n8 : ENNReal) + 2 / (n8 : ENNReal) :=
        (d.map_sup_le hxb).trans (add_le_add hx (h1 n8 b hb).2)
      have hinv_ne_top : (1 / (n8 : ENNReal)) ≠ ⊤ :=
        ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr n8.ne_zero)
      have hxd_diam : d (x ⊔ d₀) < 1 / (n8 : ENNReal) + 1 / (n8 : ENNReal) :=
        ((d.map_sup_le hxd).trans (add_le_add_left hx (d d₀))).trans_lt
          (ENNReal.add_lt_add_left hinv_ne_top hd₀_lt)
      have hx_ne : x ≠ ⊥ := fun hx0 ↦ hxd (by rw [hx0, bot_inf_eq])
      have hmeet : (x ⊔ b) ⊓ (x ⊔ d₀) ≠ ⊥ := fun hbot ↦
        hx_ne (le_bot_iff.mp ((le_inf le_sup_left le_sup_left).trans_eq hbot))
      have h3_ne_top : (1 / (n8 : ENNReal) + 2 / (n8 : ENNReal)) ≠ ⊤ := ENNReal.add_ne_top.mpr
        ⟨hinv_ne_top, ENNReal.div_ne_top (by norm_num) (Nat.cast_ne_zero.mpr n8.ne_zero)⟩
      let y : L := (x ⊔ b) ⊔ (x ⊔ d₀)
      have hy_diam : d y < 1 / (n : ENNReal) :=
        ((d.map_sup_le hmeet).trans (add_le_add_left hxb_diam _)).trans_lt
          ((ENNReal.add_lt_add_left h3_ne_top hxd_diam).trans (eight_mul_sum_lt_inv_pnat n))
      have hyc : y ⊓ c ≠ ⊥ := fun hbot ↦ huc_ne (le_bot_iff.mp
        ((le_inf (le_sup_right.trans le_sup_right) inf_le_right).trans_eq hbot))
      let b' : B n8 := ⟨b, hb⟩
      have hyg : y ⊓ gSup ≠ ⊥ := fun hbot ↦ (hgh n8 b').1 (le_bot_iff.mp
        ((le_inf ((hgh n8 b').2.2.1.trans (le_sup_right.trans le_sup_left))
          (le_iSup₂ (f := fun (m : ℕ+) (u : B m) ↦ g m u) n8 b')).trans_eq hbot))
      exact hyg (heqqq y hy_diam hyc)
    have heq_B : insert d₀ (B n8) = B n8 := by
      refine h4 n8 (insert d₀ (B n8)) ?_ ?_ ?_ (Set.subset_insert _ _)
      · rintro b (rfl | hbB)
        · exact ⟨huc_ne, hd₀_lt.le.trans (ENNReal.div_le_div_right (by norm_num) _)⟩
        · exact h1 n8 b hbB
      · rintro x hx b₁ (rfl | hb₁B) b₂ (rfl | hb₂B) hxb₁ hxb₂
        · rfl
        · exact False.elim (hnot_both x hx b₂ hb₂B hxb₂ hxb₁)
        · exact False.elim (hnot_both x hx b₁ hb₁B hxb₁ hxb₂)
        · exact h2 n8 x hx hb₁B hb₂B hxb₁ hxb₂
      · rintro m hm b (rfl | hbB) b'
        · exact ⟨le_bot_iff.mp ((inf_le_inf (le_iSup₂ (f := fun (k : ℕ+) (u : B k) ↦ g k u) m b')
              (inf_le_right.trans (hc_le.trans inf_le_left))).trans_eq inf_compl_eq_bot),
            le_bot_iff.mp ((inf_le_inf (le_iSup₂ (f := fun (k : ℕ+) (u : B k) ↦ h k u) m b')
              (inf_le_right.trans (hc_le.trans inf_le_right))).trans_eq inf_compl_eq_bot)⟩
        · exact h3 n8 m hm b hbB b'
    exact hd₀_not_mem (heq_B ▸ Set.mem_insert d₀ (B n8))
  exact ⟨hdisj, hdense, compl_iSup_le_sup_compl d hgh h1 h2 h5 hdense,
    compl_iSup_le_sup_compl d (g := h) (h := g)
      (fun n b ↦ ⟨(hgh n b).2.1, (hgh n b).1, (hgh n b).2.2.2.1, (hgh n b).2.2.1,
        inf_comm (g n b) (h n b) ▸ (hgh n b).2.2.2.2⟩)
      h1 h2 (fun n b ↦ (h5 n b).symm) (inf_comm gSupᶜ hSupᶜ ▸ hdense)⟩

section StageJoins
variable {L : Type*} [Order.Frame L] [HasNoIsolatedPoints L] (d : MetricDiameter L) {a : L}

/-- Total join `g = ⨆ n b, stageLeft d ha_lt ha_dense n b` of all left stage sub-witnesses. -/
@[expose] noncomputable def stageLeftJoin (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) : L :=
  ⨆ (n : ℕ+) (b : stageSet d ha_lt ha_dense n), stageLeft d ha_lt ha_dense n b
/-- Unfolding equation for `Order.MetricDiameter.stageLeftJoin`. -/
theorem stageLeftJoin_def (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    stageLeftJoin d ha_lt ha_dense =
      ⨆ (n : ℕ+) (b : stageSet d ha_lt ha_dense n), stageLeft d ha_lt ha_dense n b := rfl
/-- Total join `h = ⨆ n b, stageRight d ha_lt ha_dense n b` of all right stage sub-witnesses. -/
@[expose] noncomputable def stageRightJoin (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) : L :=
  ⨆ (n : ℕ+) (b : stageSet d ha_lt ha_dense n), stageRight d ha_lt ha_dense n b
/-- Unfolding equation for `Order.MetricDiameter.stageRightJoin`. -/
theorem stageRightJoin_def (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    stageRightJoin d ha_lt ha_dense =
      ⨆ (n : ℕ+) (b : stageSet d ha_lt ha_dense n), stageRight d ha_lt ha_dense n b := rfl
private lemma stageJoins_all (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    stageLeftJoin d ha_lt ha_dense ⊓ stageRightJoin d ha_lt ha_dense = ⊥ ∧
      (stageLeftJoin d ha_lt ha_dense)ᶜ ⊓ (stageRightJoin d ha_lt ha_dense)ᶜ = ⊥ ∧
      (stageRightJoin d ha_lt ha_dense)ᶜ ≤ a ⊔ (stageLeftJoin d ha_lt ha_dense)ᶜ ∧
      (stageLeftJoin d ha_lt ha_dense)ᶜ ≤ a ⊔ (stageRightJoin d ha_lt ha_dense)ᶜ :=
  disjoint_and_compl_inf_and_compl_le_of_stage_families d
    (fun n b ↦ ⟨stageLeft_ne_bot d ha_lt ha_dense n b, stageRight_ne_bot d ha_lt ha_dense n b,
      stageLeft_le d ha_lt ha_dense n b, stageRight_le d ha_lt ha_dense n b,
      stageLeft_inf_stageRight d ha_lt ha_dense n b⟩)
    (fun n _ hb ↦ stageSet_ne_bot_and_diam_le d ha_lt ha_dense n hb)
    (fun n x hx _ hb₁ _ hb₂ h₁ h₂ ↦
      stageSet_subsingleton_inter d ha_lt ha_dense n x hx hb₁ hb₂ h₁ h₂)
    (fun _ _ hmn _ hb b' ↦ stageSet_disjoint_lt d ha_lt ha_dense hmn hb b')
    (fun n C hC1 hC2 hC3 hsub ↦ stageSet_maximal d ha_lt ha_dense n C hC1 hC2 hC3 hsub)
    (fun n b ↦ ⟨sup_compl_stageLeft_eq_top d ha_lt ha_dense n b,
      sup_compl_stageRight_eq_top d ha_lt ha_dense n b⟩)

/-- `stageLeftJoin` and `stageRightJoin` are disjoint. -/
theorem stageLeftJoin_inf_stageRightJoin (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    stageLeftJoin d ha_lt ha_dense ⊓ stageRightJoin d ha_lt ha_dense = ⊥ :=
  (stageJoins_all d ha_lt ha_dense).1
/-- The join of `stageLeftJoin` and `stageRightJoin` is dense (`gᶜ ⊓ hᶜ = ⊥`). -/
theorem compl_stageLeftJoin_inf_compl_stageRightJoin (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    (stageLeftJoin d ha_lt ha_dense)ᶜ ⊓ (stageRightJoin d ha_lt ha_dense)ᶜ = ⊥ :=
  (stageJoins_all d ha_lt ha_dense).2.1
/-- `(stageRightJoin)ᶜ` lies below `a ⊔ (stageLeftJoin)ᶜ`. -/
theorem compl_stageRightJoin_le_sup_compl_stageLeftJoin (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    (stageRightJoin d ha_lt ha_dense)ᶜ ≤ a ⊔ (stageLeftJoin d ha_lt ha_dense)ᶜ :=
  (stageJoins_all d ha_lt ha_dense).2.2.1
/-- `(stageLeftJoin)ᶜ` lies below `a ⊔ (stageRightJoin)ᶜ`. -/
theorem compl_stageLeftJoin_le_sup_compl_stageRightJoin (ha_lt : a < ⊤) (ha_dense : aᶜ = ⊥) :
    (stageLeftJoin d ha_lt ha_dense)ᶜ ≤ a ⊔ (stageRightJoin d ha_lt ha_dense)ᶜ :=
  (stageJoins_all d ha_lt ha_dense).2.2.2
end StageJoins

/-! ### Equality of Booleanization and DeMorganization on metrizable frames -/

section Corollaries
variable {L : Type*} [Order.Frame L] [HasNoIsolatedPoints L]

/-- In any metric frame `(L, d)` without isolated points, for every proper dense element `a < ⊤`
(`aᶜ = ⊥`), there exist disjoint elements `g, h : L` such that `gᶜ ⊓ hᶜ = ⊥`, `hᶜ ≤ a ⊔ gᶜ`, and
`gᶜ ≤ a ⊔ hᶜ`. -/
theorem exists_disjoint_dense_compl_le_sup (d : MetricDiameter L) {a : L} (ha_lt : a < ⊤)
    (ha_dense : aᶜ = ⊥) :
    ∃ g h : L, g ⊓ h = ⊥ ∧ gᶜ ⊓ hᶜ = ⊥ ∧ hᶜ ≤ a ⊔ gᶜ ∧ gᶜ ≤ a ⊔ hᶜ :=
  ⟨stageLeftJoin d ha_lt ha_dense, stageRightJoin d ha_lt ha_dense, stageJoins_all d ha_lt ha_dense⟩

/-- In any metric frame `(L, d)` without isolated points, every dense element `a` (`aᶜ = ⊥`)
dominates `gᶜ ⊔ gᶜᶜ` for some `g : L`. -/
theorem exists_compl_sup_compl_compl_le (d : MetricDiameter L) {a : L} (ha : aᶜ = ⊥) :
    ∃ g : L, gᶜ ⊔ gᶜᶜ ≤ a := by
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha_lt
  · exact ⟨⊥, le_top⟩
  · obtain ⟨g, h, hgh, hdense, hhc, hgc⟩ := exists_disjoint_dense_compl_le_sup d ha_lt ha
    have hhc_le : hᶜ ≤ a := by
      calc hᶜ = (hᶜ ⊓ a) ⊔ (hᶜ ⊓ gᶜ) := (inf_eq_left.mpr hhc).symm.trans (inf_sup_left hᶜ a gᶜ)
        _ ≤ a := by rw [inf_comm hᶜ gᶜ, hdense, sup_bot_eq]; exact inf_le_right
    have hgc_le : gᶜ ≤ a := by
      calc gᶜ = (gᶜ ⊓ a) ⊔ (gᶜ ⊓ hᶜ) := (inf_eq_left.mpr hgc).symm.trans (inf_sup_left gᶜ a hᶜ)
        _ ≤ a := by rw [hdense, sup_bot_eq]; exact inf_le_right
    have hgcc_le_hc : gᶜᶜ ≤ hᶜ :=
      (compl_anti (compl_anti (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hgh)))).trans_eq
        (compl_compl_compl h)
    exact ⟨g, sup_le hgc_le (hgcc_le_hc.trans hhc_le)⟩

/-- On any metric frame `(L, d)` without isolated points, the Booleanization sublocale coincides
with the DeMorganization sublocale. -/
theorem booleanization_eq_demorganization (d : MetricDiameter L) :
    (Sublocale.booleanization : Sublocale L) = Sublocale.demorganization := by
  refine le_antisymm Sublocale.booleanization_le_demorganization ?_
  rw [Sublocale.booleanization_eq_iInf_dense_openSublocale]
  refine le_iInf₂ fun a ha ↦ ?_
  obtain ⟨g, hg⟩ := exists_compl_sup_compl_compl_le d ha
  exact (Sublocale.demorganization_def.le.trans (iInf_le _ g)).trans
    (Sublocale.openSublocale_le_openSublocale_iff.mpr hg)
end Corollaries
end Order.MetricDiameter

namespace Order
open _root_.Order
/-- In any metrizable frame `L` without isolated points, every dense element `a` (`aᶜ = ⊥`)
dominates `gᶜ ⊔ gᶜᶜ` for some `g : L`. -/
theorem exists_compl_sup_compl_compl_le_of_isMetrizableFrame
    {L : Type*} [Order.Frame L] [IsMetrizableFrame L] [HasNoIsolatedPoints L]
    {a : L} (ha : aᶜ = ⊥) : ∃ g : L, gᶜ ⊔ gᶜᶜ ≤ a :=
  let ⟨d⟩ := IsMetrizableFrame.nonempty_metricDiameter (L := L)
  Order.MetricDiameter.exists_compl_sup_compl_compl_le d ha
end Order

namespace Sublocale
open _root_.Sublocale
/-- In any metrizable frame `L` without isolated points, `Sublocale.booleanization` coincides with
`Sublocale.demorganization`. -/
theorem booleanization_eq_demorganization_of_isMetrizableFrame
    {L : Type*} [Order.Frame L] [Order.IsMetrizableFrame L] [Order.HasNoIsolatedPoints L] :
    (booleanization : Sublocale L) = demorganization :=
  let ⟨d⟩ := Order.IsMetrizableFrame.nonempty_metricDiameter (L := L)
  Order.MetricDiameter.booleanization_eq_demorganization d

/-- In any extremally disconnected metrizable frame `L` without isolated points, the Booleanization
`Sublocale.booleanization` equals the total sublocale `⊤`. -/
theorem booleanization_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame
    {L : Type*} [Order.Frame L] [Order.IsExtremallyDisconnectedFrame L]
    [Order.IsMetrizableFrame L] [Order.HasNoIsolatedPoints L] :
    (booleanization : Sublocale L) = ⊤ := by
  rw [booleanization_eq_demorganization_of_isMetrizableFrame, demorganization_eq_top]

/-- In any extremally disconnected metrizable frame `L` without isolated points, `(⊤ : Sublocale L)`
is Boolean. -/
theorem isBoolean_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame
    {L : Type*} [Order.Frame L] [Order.IsExtremallyDisconnectedFrame L]
    [Order.IsMetrizableFrame L] [Order.HasNoIsolatedPoints L] : (⊤ : Sublocale L).IsBoolean := by
  rw [← booleanization_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame]
  exact isBoolean_booleanization
end Sublocale

namespace Order
open _root_.Order
section ExtremallyDisconnectedMetrizable
variable {L : Type*} [Order.Frame L] [IsExtremallyDisconnectedFrame L] [IsMetrizableFrame L]
  [HasNoIsolatedPoints L]

/-- Every element `a` of an extremally disconnected metrizable frame `L` without isolated points
equals its double pseudocomplement `aᶜᶜ`. -/
theorem compl_compl_eq_self_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame (a : L) :
    aᶜᶜ = a := by
  have hmem : a ∈ (Sublocale.booleanization : Sublocale L) := by
    rw [Sublocale.booleanization_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame]
    exact Sublocale.mem_top a
  exact Sublocale.mem_booleanization_iff.mp hmem

/-- Every element `a` of an extremally disconnected metrizable frame `L` without isolated points is
complemented (`a ⊔ aᶜ = ⊤`). -/
theorem sup_compl_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame (a : L) :
    a ⊔ aᶜ = ⊤ := by
  calc a ⊔ aᶜ = aᶜᶜ ⊔ aᶜ := by
        rw [compl_compl_eq_self_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame a]
    _ = aᶜ ⊔ aᶜᶜ := sup_comm _ _
    _ = ⊤ := IsExtremallyDisconnectedFrame.compl_sup_compl_compl a

end ExtremallyDisconnectedMetrizable

section ExtremallyDisconnectedMetrizableDef
variable (L : Type*) [Order.Frame L] [IsExtremallyDisconnectedFrame L] [IsMetrizableFrame L]
  [HasNoIsolatedPoints L]

/-- Canonical `CompleteBooleanAlgebra` structure on any extremally disconnected metrizable frame
`L` without isolated points, sharing the ambient `CompleteLattice L` carrier structure. -/
@[expose, instance_reducible]
noncomputable def completeBooleanAlgebraOfExtremallyDisconnectedMetrizable :
    CompleteBooleanAlgebra L where
  __ := (inferInstance : CompleteLattice L)
  __ := BooleanAlgebra.ofRegular fun a ↦
    compl_compl_eq_self_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame (a ⊔ aᶜ)

@[simp]
theorem toCompleteLattice_completeBooleanAlgebraOfExtremallyDisconnectedMetrizable :
    (completeBooleanAlgebraOfExtremallyDisconnectedMetrizable L).toCompleteLattice =
      (inferInstance : CompleteLattice L) := rfl
end ExtremallyDisconnectedMetrizableDef
end Order

/-! ### Perfect metric spaces and joint intended-domain non-vacuity witnesses -/

namespace TopologicalSpace.Opens
open _root_.TopologicalSpace _root_.TopologicalSpace.Opens
/-- In any metric space `X` without isolated points (`[PerfectSpace X]`), every point `x : X`
belongs to the topological frontier of some regular open subset `U : Opens X`. -/
theorem exists_isRegular_and_mem_frontier_of_metricSpace
    {X : Type*} [MetricSpace X] [PerfectSpace X] (x : X) :
    ∃ U : Opens X, Heyting.IsRegular U ∧ x ∈ frontier (U : Set X) := by
  let a : Opens X := ⟨({x} : Set X)ᶜ, isOpen_compl_singleton⟩
  obtain ⟨g, hg⟩ :=
    Order.exists_compl_sup_compl_compl_le_of_isMetrizableFrame (compl_compl_singleton_eq_bot x)
  let U : Opens X := gᶜᶜ
  refine ⟨U, Heyting.isRegular_compl gᶜ, ?_⟩
  have hU_le : Uᶜ ⊔ U ≤ a := by change gᶜᶜᶜ ⊔ gᶜᶜ ≤ a; rwa [compl_compl_compl]
  have hx_not_sup : x ∉ ((Uᶜ ⊔ U : Opens X) : Set X) := fun hx ↦
    (hU_le hx : x ∈ (a : Set X)) (Set.mem_singleton x)
  rw [coe_sup, coe_compl_eq_interior_compl, _root_.interior_compl, Set.mem_union, not_or,
    Set.mem_compl_iff, Classical.not_not] at hx_not_sup
  rwa [frontier, U.isOpen.interior_eq]

/-- For any metric space `X` without isolated points (`[PerfectSpace X]`), the DeMorganization
sublocale `Sublocale.demorganization` of `TopologicalSpace.Opens X` is pointless. -/
theorem isEmpty_pt_demorganization_of_metricSpace
    {X : Type*} [MetricSpace X] [PerfectSpace X] :
    IsEmpty (Locale.PT (Sublocale.demorganization : Sublocale (Opens X))) :=
  isEmpty_pt_demorganization_iff_forall_mem_frontier_regularOpen.mpr
    exists_isRegular_and_mem_frontier_of_metricSpace

/-- Joint intended-domain non-vacuity witness on `TopologicalSpace.Opens ℝ`: `Opens ℝ` is a
nontrivial metrizable frame without isolated points that is neither extremally disconnected nor
Boolean, and its DeMorganization coincides with its Booleanization and lies strictly below `⊤`. -/
theorem demorganization_eq_booleanization_and_lt_top_real :
    Nontrivial (Opens ℝ) ∧ Order.IsMetrizableFrame (Opens ℝ) ∧
      Order.HasNoIsolatedPoints (Opens ℝ) ∧ ¬ Order.IsExtremallyDisconnectedFrame (Opens ℝ) ∧
      ¬ (⊤ : Sublocale (Opens ℝ)).IsBoolean ∧
      (Sublocale.booleanization : Sublocale (Opens ℝ)) = Sublocale.demorganization ∧
      (Sublocale.demorganization : Sublocale (Opens ℝ)) < ⊤ :=
  ⟨nontrivial_real, inferInstance, hasNoIsolatedPoints_real,
    not_isExtremallyDisconnectedFrame_real, not_isBoolean_top_real,
    Sublocale.booleanization_eq_demorganization_of_isMetrizableFrame,
    lt_top_iff_ne_top.mpr fun htop ↦
      not_isExtremallyDisconnectedFrame_real (Sublocale.demorganization_eq_top_iff.mp htop)⟩

/-- Joint intended-domain non-vacuity witness on `TopologicalSpace.Opens.regularOpensSublocale ℚ`:
a nontrivial, pointless extremally disconnected metrizable frame without isolated points in which
every element is complemented. -/
theorem nontrivial_extremallyDisconnected_metrizable_noIsolatedPoints_rat :
    Nontrivial (regularOpensSublocale ℚ) ∧
      Order.IsExtremallyDisconnectedFrame (regularOpensSublocale ℚ) ∧
      Order.IsMetrizableFrame (regularOpensSublocale ℚ) ∧
      Order.HasNoIsolatedPoints (regularOpensSublocale ℚ) ∧
      IsEmpty (Locale.PT (regularOpensSublocale ℚ)) ∧
      (∀ a : regularOpensSublocale ℚ, a ⊔ aᶜ = ⊤) :=
  ⟨nontrivial_regularOpensSublocale_rat, inferInstance, inferInstance, inferInstance, inferInstance,
    Order.sup_compl_eq_top_of_isExtremallyDisconnectedFrame_of_isMetrizableFrame⟩
end TopologicalSpace.Opens

end Papers.arxiv_2406_12486
