module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.WeakAndGiantExamples

/-!
# Explicit Compiling Counterexamples for Source Discrepancies

This module provides compiling, genuine-carrier counterexamples under all standing and local
assumptions for every erratum documented in `README.md#formalization-notes` for
`arXiv:2403.02137v1` (*Are giants in random digraphs `almost' local?*):

1. **Erratum 1 (Theorem 1.3 `thm: given degree vertices in giant`, Part 2 & eq. 4.8, line 757)**:
   `erratum_thm13_part2_refutation` and `erratum_thm13_line757_refutation` show on
   `hairyCycleModel` that `|E(\mathscr{C}_{\max})| / n \convp 1/2` whereas the literal RHS
   `\frac{1}{2}\mathbb{E}_\mu[(D_o^- + D_o^+)`
   `\mathbf{1}_{\{|\mathscr{C}_o^-|=|\mathscr{C}_o^+|=\infty\}}]` equals `3/4`.
2. **Erratum 2 (Theorem 1.4 `thm: local limit of giant scc`, eq. 1.15 / line 390)**:
   `erratum_thm14_part2_refutation` shows on `hairyCycleModel` at `r = 2`,
   `H = ballClass 2 _ leafRoot` that `giantComplBallProp \convp 1/2` while
   `\mu(|\mathscr{C}_o^-| = |\mathscr{C}_o^+| < \infty, B_2(o) \cong H) = 0`.
3. **Erratum 3 (Definition 2.2 `def: Metric Space on Marked rooted graphs` & Remark 2.1,
   lines 489-504)**:
   `erratum_metric_disconnected_counterexample` (`Fin 1` vs `Fin 2` empty digraphs) and
   `erratum_metric_connected_nonBallFinite_counterexample` (forward-backward connected
   non-ball-finite `(hairyRayD₁, none)` vs `(hairyRayD₂, none)`) show why `R^\star` defines a
   metric only after restricting to ball-finite, forward-backward connected rooted digraphs.
4. **Erratum 4 (Theorem 1.2 `thm: strong giant is local` necessity proof, line 665)**:
   `erratum_thm12_necessity_limsup_zero` proves that for every digraph sequence `G_n` on `Fin n`
   and every fixed `n` (hence along every subsequence `n_l`), `\limsup_{k\to\infty}
   n^{-2}\mathbb{E}[N_n^k] = 0`.
5. **Erratum 5 (Definition 5.1 & Lemma 5.1 `lem: Upper bound strongly isolated vertices`,
   line 939)**:
   `erratum_isolated_upper_bound_counterexample` and `erratum_isolated_seq_counterexample` refute
   `\alpha_1(n) \le n - |\mathscr{C}_{\max}|` and `|V_1|/n \le 1 - |\mathscr{C}_{\max}|/n` on
   `(⊥ : Digraph (Fin n))`.

## Main declarations

- `Papers.«arxiv-2403.02137».erratum_thm13_part2_refutation`,
  `Papers.«arxiv-2403.02137».erratum_thm13_line757_refutation`
- `Papers.«arxiv-2403.02137».erratum_thm14_part2_refutation`
- `Papers.«arxiv-2403.02137».erratum_metric_disconnected_counterexample`,
  `Papers.«arxiv-2403.02137».erratum_metric_connected_nonBallFinite_counterexample`
- `Papers.«arxiv-2403.02137».erratum_thm12_necessity_limsup_zero`
- `Papers.«arxiv-2403.02137».erratum_isolated_upper_bound_counterexample`,
  `Papers.«arxiv-2403.02137».erratum_isolated_seq_counterexample`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  lines 376-378, 390, 489-504, 665, 757, 915, 939. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_02137

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section ErrataCounterexamples

private lemma tendstoInProb_dirac_ne_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {L₁ L₂ : ℝ} (hne : L₁ ≠ L₂)
    (h1 : TendstoInProb P X (fun _ ↦ L₁)) : ¬ TendstoInProb P X (fun _ ↦ L₂) := by
  intro h2
  have hdiff := h1.sub h2
  have hconst : Tendsto (fun _ : ℕ ↦ P.real {ω : Ω | |L₁ - L₂| / 2 ≤ |L₁ - L₂|}) atTop (𝓝 0) := by
    refine (tendstoInProb_iff_measureReal.mp hdiff (|L₁ - L₂| / 2)
      (half_pos (abs_sub_pos.mpr hne))).congr' (Eventually.of_forall fun n ↦ ?_)
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_self, zero_sub, abs_neg]
  have hset : {ω : Ω | |L₁ - L₂| / 2 ≤ |L₁ - L₂|} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    linarith [abs_nonneg (L₁ - L₂)]
  rw [hset, probReal_univ] at hconst
  have heq := tendsto_nhds_unique hconst tendsto_const_nhds
  norm_num at heq

/-- **Erratum 1 (Theorem 1.3 `thm: given degree vertices in giant`, Part 2)**: on `hairyCycleModel`
(satisfying all hypotheses of Theorem 1.3), `|E(\mathscr{C}_{\max})| / n \convp 1/2`, whereas
the literal right-hand side `\frac{1}{2} \mathbb{E}_\mu[(D_o^- + D_o^+) \mathbf{1}_{\infInOutSet}]`
equals `3/4`. -/
theorem erratum_thm13_part2_refutation :
    (∀ n, IsRandomDigraph (hairyCycleModel n)) ∧
      TendstoFBLocalInProb (Measure.dirac ()) hairyCycleModel hairyMixMeasure ∧
      AlmostLocalGiantCond (Measure.dirac ()) hairyCycleModel ∧
      UniformIntegrable (randInDeg hairyCycleModel) 1 (Measure.prod (Measure.dirac ()) rootLaw) ∧
      UniformIntegrable (randOutDeg hairyCycleModel) 1
        (Measure.prod (Measure.dirac ()) rootLaw) ∧
      ¬ TendstoInProb (Measure.dirac ())
          (fun n ω ↦ (((hairyCycleModel n ω).induce
            (maxSCCFinset (hairyCycleModel n ω) : Set (Fin n))).arcCount : ℝ) / (n : ℝ))
          (fun _ ↦ (1 / 2 : ℝ) * ∫ x in infInOutSet,
            ((inDegreeSpace x : ℝ) + (outDegreeSpace x : ℝ))
            ∂(hairyMixMeasure : Measure RootedDigraphSpace)) := by
  refine ⟨hairyCycle_isRandomDigraph, hairyCycle_tendstoFBLocalInProb,
    hairyCycle_almostLocalGiantCond, hairyCycle_uniformIntegrable_inDeg,
    hairyCycle_uniformIntegrable_outDeg, ?_⟩
  rw [hairyMixMeasure_halfDeg_integral]
  exact tendstoInProb_dirac_ne_limit (Measure.dirac ()) (by norm_num)
    hairyCycle_thm13_instantiation.2.2

/-- **Erratum 1 (eq. 4.8, line 757)**: at `n = 4`, `|E(\mathscr{C}_{\max})| = 2 ≠ 3 =
\frac{1}{2}\sum_{v \in \mathscr{C}_{\max}} (d_v^- + d_v^+)` on `hairyCycleDigraph 4`. -/
theorem erratum_thm13_line757_refutation :
    (((hairyCycleDigraph 4).induce
        (maxSCCFinset (hairyCycleDigraph 4) : Set (Fin 4))).arcCount : ℝ) ≠
      giantHalfDegSum (hairyCycleDigraph 4) := by
  rw [hairyCycle_induce_arcCount (by omega), hairyCycle_giantHalfDegSum (by omega)]
  norm_num

/-- **Erratum 2 (Theorem 1.4 `thm: local limit of giant scc`, eq. 1.15 / line 390)**: on
`hairyCycleModel` (satisfying all Theorem 1.4 hypotheses) at `r = 2`, `H = ballClass 2 _ leafRoot`,
`giantComplBallProp \convp 1/2`, whereas `\mu(|\mathscr{C}_o^-| = |\mathscr{C}_o^+| < \infty,
B_2(o) \cong H) = 0`. -/
theorem erratum_thm14_part2_refutation :
    let H := ballClass 2 (by omega) leafRoot
    (∀ n, IsRandomDigraph (hairyCycleModel n)) ∧
      TendstoFBLocalInProb (Measure.dirac ()) hairyCycleModel hairyMixMeasure ∧
      AlmostLocalGiantCond (Measure.dirac ()) hairyCycleModel ∧
      ¬ TendstoInProb (Measure.dirac ())
          (fun n ω ↦ giantComplBallProp (hairyCycleModel n ω) 2 (by omega) H)
          (fun _ ↦ (hairyMixMeasure : Measure RootedDigraphSpace).real
            ({x : RootedDigraphSpace |
              inCompENatCardSpace x = outCompENatCardSpace x ∧ inCompENatCardSpace x < ⊤} ∩
             {x : RootedDigraphSpace | ballClass 2 (by omega) x = H})) := by
  intro H
  refine ⟨hairyCycle_isRandomDigraph, hairyCycle_tendstoFBLocalInProb,
    hairyCycle_almostLocalGiantCond, ?_⟩
  let S : Set RootedDigraphSpace :=
    {x | inCompENatCardSpace x = outCompENatCardSpace x ∧ inCompENatCardSpace x < ⊤} ∩
    {x | ballClass 2 (by omega) x = H}
  have hmS : MeasurableSet S := by
    have hm_ball : MeasurableSet {x : RootedDigraphSpace | ballClass 2 (by omega) x = H} :=
      measurableSet_of_ballClass (r := 2) (by omega) fun _ _ h ↦ by simp [h]
    have hm1 : MeasurableSet {x : RootedDigraphSpace | inCompENatCardSpace x < ⊤} := by
      rw [show {x : RootedDigraphSpace | inCompENatCardSpace x < ⊤} = infInSetᶜ by
        ext x; simp [infInSet_def, lt_top_iff_ne_top]]
      rw [infInSet_eq_iInter]
      exact (MeasurableSet.iInter measurableSet_largeInSet).compl
    have hm2 : MeasurableSet {x : RootedDigraphSpace |
        inCompENatCardSpace x = outCompENatCardSpace x} := by
      have hsub : {x : RootedDigraphSpace | inCompENatCardSpace x = outCompENatCardSpace x} =
          (infInSet ∩ infOutSet) ∪ ⋃ k : ℕ,
            ({x | inCompENatCardSpace x = (k : ℕ∞)} ∩
              {x | outCompENatCardSpace x = (k : ℕ∞)}) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
          mem_infInSet_iff, mem_infOutSet_iff]
        constructor
        · intro h
          by_cases htop : inCompENatCardSpace x = ⊤
          · exact .inl ⟨htop, h ▸ htop⟩
          · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
            exact .inr ⟨k, hk.symm, h ▸ hk.symm⟩
        · rintro (⟨h1, h2⟩ | ⟨k, h1, h2⟩) <;> exact h1.trans h2.symm
      rw [hsub]
      have hinfIn : MeasurableSet infInSet := by
        rw [infInSet_eq_iInter]; exact MeasurableSet.iInter measurableSet_largeInSet
      refine (hinfIn.inter measurableSet_infOutSet).union
        (MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_)
      · rw [show {x : RootedDigraphSpace | inCompENatCardSpace x = (k : ℕ∞)} =
            largeInSet k \ largeInSet (k + 1) by
          ext x; simp only [Set.mem_sdiff, mem_largeInSet_iff, Set.mem_ofPred_eq]
          constructor
          · intro h; exact ⟨h ▸ le_rfl, not_le.mpr (by rw [h]; exact_mod_cast Nat.lt_succ_self k)⟩
          · rintro ⟨h1, h2⟩
            have hnt : inCompENatCardSpace x ≠ ⊤ := fun ht ↦ h2 (ht ▸ le_top)
            obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnt
            rw [← hm, Nat.cast_le] at h1 h2
            rw [← hm]; congr 1; omega]
        exact (measurableSet_largeInSet k).diff (measurableSet_largeInSet (k + 1))
      · rw [show {x : RootedDigraphSpace | outCompENatCardSpace x = (k : ℕ∞)} =
            largeOutSet k \ largeOutSet (k + 1) by
          ext x; simp only [Set.mem_sdiff, mem_largeOutSet_iff, Set.mem_ofPred_eq]
          constructor
          · intro h; exact ⟨h ▸ le_rfl, not_le.mpr (by rw [h]; exact_mod_cast Nat.lt_succ_self k)⟩
          · rintro ⟨h1, h2⟩
            have hnt : outCompENatCardSpace x ≠ ⊤ := fun ht ↦ h2 (ht ▸ le_top)
            obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnt
            rw [← hm, Nat.cast_le] at h1 h2
            rw [← hm]; congr 1; omega]
        exact (measurableSet_largeOutSet k).diff (measurableSet_largeOutSet (k + 1))
    exact (hm2.inter hm1).inter hm_ball
  have hr0 : (hairyMixMeasure : Measure RootedDigraphSpace).real S = 0 := by
    classical
    rw [hairyMixMeasure_real hmS]
    have hs : spineRoot ∉ S := fun h ↦ ballClass_two_spine_ne_leaf h.2
    have hl : leafRoot ∉ S := fun h ↦ by
      have hi := h.1.2
      rw [leafRoot_inComp] at hi
      exact lt_irrefl ⊤ hi
    simp [S, hs, hl]
  rw [show ({x : RootedDigraphSpace |
        inCompENatCardSpace x = outCompENatCardSpace x ∧ inCompENatCardSpace x < ⊤} ∩
      {x : RootedDigraphSpace | ballClass 2 (by omega) x = H}) = S from rfl, hr0]
  exact tendstoInProb_dirac_ne_limit (Measure.dirac ()) (by norm_num)
    hairyCycle_thm14_leafBall_instantiation.2

/-- **Erratum 3a (Definition 2.2 `def: Metric Space on Marked rooted graphs` & Remark 2.1)**:
without restricting to forward-backward connected rooted digraphs, the isolated vertices
`(⊥ : Digraph (Fin 1), 0)` and `(⊥ : Digraph (Fin 2), 0)` have pointed-isomorphic `r`-balls
for every `r ≥ 1` (`R^\star = \infty`, `d_{\mathscr{G}_\star} = 0`) despite not being
pointed-isomorphic. -/
theorem erratum_metric_disconnected_counterexample :
    (∀ r : ℕ, ∀ hr : 1 ≤ r,
      IsPointedDigraphIso (fbBallDigraph (⊥ : Digraph (Fin 1)) 0 r)
        (fbBallRoot (⊥ : Digraph (Fin 1)) 0 hr)
        (fbBallDigraph (⊥ : Digraph (Fin 2)) 0 r)
        (fbBallRoot (⊥ : Digraph (Fin 2)) 0 hr)) ∧
      ¬ IsPointedDigraphIso (⊥ : Digraph (Fin 1)) 0 (⊥ : Digraph (Fin 2)) 0 := by
  refine ⟨fun r hr ↦ isPointedDigraphIso_iff.mpr ⟨?_⟩, fun h ↦ ?_⟩
  · have h1 : ∀ u : fbBallSet (⊥ : Digraph (Fin 1)) 0 r,
        u = fbBallRoot (⊥ : Digraph (Fin 1)) 0 hr :=
      fun u ↦ Subtype.ext (by rw [fbBallRoot_coe]; exact Subsingleton.elim u.1 0)
    have h2 : ∀ v : fbBallSet (⊥ : Digraph (Fin 2)) 0 r,
        v = fbBallRoot (⊥ : Digraph (Fin 2)) 0 hr :=
      fun ⟨v, hv⟩ ↦ Subtype.ext (by
        rw [fbBallRoot_coe]
        rcases min_lt_iff.mp (mem_fbBallSet_iff.mp hv) with hlt | hlt
        · obtain ⟨p, _⟩ :=
            (⊥ : Digraph (Fin 2)).exists_arrowWalk_length_eq_edist_of_ne_top hlt.ne_top
          cases p with
          | nil => rfl
          | cons _ e => exact False.elim e.down
        · obtain ⟨p, _⟩ :=
            (⊥ : Digraph (Fin 2)).exists_arrowWalk_length_eq_edist_of_ne_top hlt.ne_top
          cases p with
          | nil => rfl
          | cons _ e => exact False.elim e.down)
    exact { toIso :=
              { toFun := fun _ ↦ fbBallRoot (⊥ : Digraph (Fin 2)) 0 hr
                invFun := fun _ ↦ fbBallRoot (⊥ : Digraph (Fin 1)) 0 hr
                left_inv := fun u ↦ (h1 u).symm
                right_inv := fun v ↦ (h2 v).symm
                map_rel_iff' := by intro _ _; simp }
            map_root' := rfl }
  · obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
    have hc := Fintype.card_congr e.toIso.toEquiv; simp at hc

/-- Branch-indexed finite-chain type `{ (k, j) : ℕ × ℕ // j ≤ k }` for Erratum 3b. -/
abbrev RayBranch := {p : ℕ × ℕ // p.2 ≤ p.1}

/-- Vertex type for `hairyRayD₁`: countable bouquet of finite chains of lengths `k = 0, 1, ...` -/
abbrev HairyRayV₁ := Option RayBranch

/-- Vertex type for `hairyRayD₂`: `HairyRayV₁` together with one additional infinite ray `ℕ`. -/
abbrev HairyRayV₂ := Option (RayBranch ⊕ ℕ)

/-- Rooted at `none`, a countable forward-backward connected bouquet of finite chains `(k, 0) → ...
→ (k, k)` of all finite lengths `k ≥ 0`. -/
def hairyRayD₁ : Digraph HairyRayV₁ where
  Adj u v := match u, v with
    | none, some p => p.1.2 = 0
    | some p, some q => p.1.1 = q.1.1 ∧ q.1.2 = p.1.2 + 1
    | _, _ => False

/-- Rooted at `none`, `hairyRayD₁` plus one infinite forward ray `none → inr 0 → inr 1 → ...`. -/
def hairyRayD₂ : Digraph HairyRayV₂ where
  Adj u v := match u, v with
    | none, some (.inl p) => p.1.2 = 0
    | none, some (.inr j) => j = 0
    | some (.inl p), some (.inl q) => p.1.1 = q.1.1 ∧ q.1.2 = p.1.2 + 1
    | some (.inr i), some (.inr j) => j = i + 1
    | _, _ => False

private lemma hairyRayD₁_walk_inv :
    ∀ {u v : HairyRayV₁} (p : TauCeti.ArrowWalk hairyRayD₁.AdjHom u v),
      (u = none → (v = none ∧ p.length = 0) ∨ ∃ q, v = some q ∧ p.length = q.1.2 + 1) ∧
      (∀ a, u = some a → ∃ b, v = some b ∧ b.1.1 = a.1.1 ∧ a.1.2 + p.length = b.1.2)
  | u, _, .nil _ => ⟨fun hu ↦ .inl ⟨hu, rfl⟩, fun a ha ↦ ⟨a, ha, rfl, by simp⟩⟩
  | u, w, .cons (t := m) q e => by
    have ih := hairyRayD₁_walk_inv q
    have hadj : hairyRayD₁.Adj m w := e.down
    constructor
    · intro hu
      rcases ih.1 hu with ⟨hm, _⟩ | ⟨b, hm, hlen⟩
      · subst hm
        rcases w with _ | b
        · simp [hairyRayD₁] at hadj
        · refine .inr ⟨b, rfl, ?_⟩
          have hb : b.1.2 = 0 := by simpa [hairyRayD₁] using hadj
          change q.length + 1 = b.1.2 + 1; omega
      · subst hm
        rcases w with _ | c
        · simp [hairyRayD₁] at hadj
        · refine .inr ⟨c, rfl, ?_⟩
          have hc : b.1.1 = c.1.1 ∧ c.1.2 = b.1.2 + 1 := by simpa [hairyRayD₁] using hadj
          change q.length + 1 = c.1.2 + 1; omega
    · intro a ha
      obtain ⟨b, hm, h1, h2⟩ := ih.2 a ha
      subst hm
      rcases w with _ | c
      · simp [hairyRayD₁] at hadj
      · have hc : b.1.1 = c.1.1 ∧ c.1.2 = b.1.2 + 1 := by simpa [hairyRayD₁] using hadj
        exact ⟨c, rfl, h1 ▸ hc.1.symm, by change a.1.2 + (q.length + 1) = c.1.2; omega⟩

private lemma hairyRayD₂_walk_inv :
    ∀ {u v : HairyRayV₂} (p : TauCeti.ArrowWalk hairyRayD₂.AdjHom u v),
      (u = none → (v = none ∧ p.length = 0) ∨
        (∃ q, v = some (.inl q) ∧ p.length = q.1.2 + 1) ∨
        (∃ j, v = some (.inr j) ∧ p.length = j + 1)) ∧
      (∀ a, u = some (.inl a) →
        ∃ b, v = some (.inl b) ∧ b.1.1 = a.1.1 ∧ a.1.2 + p.length = b.1.2) ∧
      (∀ i, u = some (.inr i) → ∃ j, v = some (.inr j) ∧ i + p.length = j)
  | u, _, .nil _ => ⟨fun hu ↦ .inl ⟨hu, rfl⟩,
      fun a ha ↦ ⟨a, ha, rfl, by simp⟩, fun i hi ↦ ⟨i, hi, by simp⟩⟩
  | u, w, .cons (t := m) q e => by
    have ih := hairyRayD₂_walk_inv q
    have hadj : hairyRayD₂.Adj m w := e.down
    refine ⟨?_, ?_, ?_⟩
    · intro hu
      rcases ih.1 hu with ⟨hm, _⟩ | ⟨b, hm, hlen⟩ | ⟨i, hm, hlen⟩
      · subst hm
        rcases w with _ | (b | j)
        · simp [hairyRayD₂] at hadj
        · refine .inr (.inl ⟨b, rfl, ?_⟩)
          have hb : b.1.2 = 0 := by simpa [hairyRayD₂] using hadj
          change q.length + 1 = b.1.2 + 1; omega
        · refine .inr (.inr ⟨j, rfl, ?_⟩)
          have hj : j = 0 := by simpa [hairyRayD₂] using hadj
          change q.length + 1 = j + 1; omega
      · subst hm
        rcases w with _ | (c | _)
        · simp [hairyRayD₂] at hadj
        · refine .inr (.inl ⟨c, rfl, ?_⟩)
          have hc : b.1.1 = c.1.1 ∧ c.1.2 = b.1.2 + 1 := by simpa [hairyRayD₂] using hadj
          change q.length + 1 = c.1.2 + 1; omega
        · simp [hairyRayD₂] at hadj
      · subst hm
        rcases w with _ | (_ | j)
        · simp [hairyRayD₂] at hadj
        · simp [hairyRayD₂] at hadj
        · refine .inr (.inr ⟨j, rfl, ?_⟩)
          have hj : j = i + 1 := by simpa [hairyRayD₂] using hadj
          change q.length + 1 = j + 1; omega
    · intro a ha
      obtain ⟨b, hm, h1, h2⟩ := ih.2.1 a ha
      subst hm
      rcases w with _ | (c | _)
      · simp [hairyRayD₂] at hadj
      · have hc : b.1.1 = c.1.1 ∧ c.1.2 = b.1.2 + 1 := by simpa [hairyRayD₂] using hadj
        exact ⟨c, rfl, h1 ▸ hc.1.symm, by change a.1.2 + (q.length + 1) = c.1.2; omega⟩
      · simp [hairyRayD₂] at hadj
    · intro i hi
      obtain ⟨j, hm, hj⟩ := ih.2.2 i hi
      subst hm
      rcases w with _ | (_ | k)
      · simp [hairyRayD₂] at hadj
      · simp [hairyRayD₂] at hadj
      · have hk : k = j + 1 := by simpa [hairyRayD₂] using hadj
        exact ⟨k, rfl, by change i + (q.length + 1) = k; omega⟩

private lemma hairyRayD₁_exists_walk (k : ℕ) :
    ∀ j (hjk : j ≤ k),
      ∃ p : TauCeti.ArrowWalk hairyRayD₁.AdjHom none (some ⟨(k, j), hjk⟩), p.length = j + 1
  | 0, hjk => ⟨(TauCeti.ArrowWalk.nil none).cons ⟨by simp [hairyRayD₁]⟩, rfl⟩
  | j + 1, hjk => by
    obtain ⟨q, hq⟩ := hairyRayD₁_exists_walk k j (Nat.le_of_succ_le hjk)
    exact ⟨q.cons ⟨by simp [hairyRayD₁]⟩, by change q.length + 1 = j + 1 + 1; omega⟩

private lemma hairyRayD₂_exists_inlWalk (k : ℕ) :
    ∀ j (hjk : j ≤ k),
      ∃ p : TauCeti.ArrowWalk hairyRayD₂.AdjHom none (some (.inl ⟨(k, j), hjk⟩)),
        p.length = j + 1
  | 0, hjk => ⟨(TauCeti.ArrowWalk.nil none).cons ⟨by simp [hairyRayD₂]⟩, rfl⟩
  | j + 1, hjk => by
    obtain ⟨q, hq⟩ := hairyRayD₂_exists_inlWalk k j (Nat.le_of_succ_le hjk)
    exact ⟨q.cons ⟨by simp [hairyRayD₂]⟩, by change q.length + 1 = j + 1 + 1; omega⟩

private lemma hairyRayD₂_exists_inrWalk :
    ∀ j : ℕ, ∃ p : TauCeti.ArrowWalk hairyRayD₂.AdjHom none (some (.inr j)), p.length = j + 1
  | 0 => ⟨(TauCeti.ArrowWalk.nil none).cons ⟨by simp [hairyRayD₂]⟩, rfl⟩
  | j + 1 => by
    obtain ⟨q, hq⟩ := hairyRayD₂_exists_inrWalk j
    exact ⟨q.cons ⟨by simp [hairyRayD₂]⟩, by change q.length + 1 = j + 1 + 1; omega⟩

private lemma mem_fbBallSet_hairyRayD₁_iff (r : ℕ) (hr : 1 ≤ r) (u : HairyRayV₁) :
    u ∈ fbBallSet hairyRayD₁ none r ↔ u = none ∨ ∃ p, u = some p ∧ p.1.2 + 1 < r := by
  rw [mem_fbBallSet_iff, min_lt_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨p, _⟩ := hairyRayD₁.exists_arrowWalk_length_eq_edist_of_ne_top h.ne_top
      rcases u with _ | b
      · exact .inl rfl
      · obtain ⟨_, h1, _⟩ := (hairyRayD₁_walk_inv p).2 b rfl; simp at h1
    · obtain ⟨p, hp⟩ := hairyRayD₁.exists_arrowWalk_length_eq_edist_of_ne_top h.ne_top
      rcases (hairyRayD₁_walk_inv p).1 rfl with ⟨rfl, _⟩ | ⟨q, rfl, hlen⟩
      · exact .inl rfl
      · refine .inr ⟨q, rfl, ?_⟩; rw [← hlen, ← Nat.cast_lt (α := ℕ∞), hp]; exact h
  · rintro (rfl | ⟨p, rfl, hlt⟩)
    · left; rw [Digraph.edist_self]; exact_mod_cast hr
    · right; obtain ⟨w, hw⟩ := hairyRayD₁_exists_walk p.1.1 p.1.2 p.2
      exact (hairyRayD₁.edist_le_length w).trans_lt (by rw [hw]; exact_mod_cast hlt)

private lemma mem_fbBallSet_hairyRayD₂_iff (r : ℕ) (hr : 1 ≤ r) (u : HairyRayV₂) :
    u ∈ fbBallSet hairyRayD₂ none r ↔
      u = none ∨ (∃ p, u = some (.inl p) ∧ p.1.2 + 1 < r) ∨
        (∃ j, u = some (.inr j) ∧ j + 1 < r) := by
  rw [mem_fbBallSet_iff, min_lt_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨p, _⟩ := hairyRayD₂.exists_arrowWalk_length_eq_edist_of_ne_top h.ne_top
      rcases u with _ | (b | j)
      · exact .inl rfl
      · obtain ⟨_, h1, _⟩ := (hairyRayD₂_walk_inv p).2.1 b rfl; simp at h1
      · obtain ⟨_, h1, _⟩ := (hairyRayD₂_walk_inv p).2.2 j rfl; simp at h1
    · obtain ⟨p, hp⟩ := hairyRayD₂.exists_arrowWalk_length_eq_edist_of_ne_top h.ne_top
      rcases (hairyRayD₂_walk_inv p).1 rfl with ⟨rfl, _⟩ | ⟨q, rfl, hlen⟩ | ⟨j, rfl, hlen⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨q, rfl, by rw [← hlen, ← Nat.cast_lt (α := ℕ∞), hp]; exact h⟩)
      · exact .inr (.inr ⟨j, rfl, by rw [← hlen, ← Nat.cast_lt (α := ℕ∞), hp]; exact h⟩)
  · rintro (rfl | ⟨p, rfl, hlt⟩ | ⟨j, rfl, hlt⟩)
    · left; rw [Digraph.edist_self]; exact_mod_cast hr
    · right; obtain ⟨w, hw⟩ := hairyRayD₂_exists_inlWalk p.1.1 p.1.2 p.2
      exact (hairyRayD₂.edist_le_length w).trans_lt (by rw [hw]; exact_mod_cast hlt)
    · right; obtain ⟨w, hw⟩ := hairyRayD₂_exists_inrWalk j
      exact (hairyRayD₂.edist_le_length w).trans_lt (by rw [hw]; exact_mod_cast hlt)

private def rayMap (m : ℕ) : HairyRayV₁ → HairyRayV₂
  | none => none
  | some p =>
    if p.1.1 < m then some (.inl p)
    else if p.1.1 = m then some (.inr p.1.2)
    else some (.inl ⟨(p.1.1 - 1, min p.1.2 (p.1.1 - 1)), min_le_right _ _⟩)

private def rayInv (m : ℕ) : HairyRayV₂ → HairyRayV₁
  | none => none
  | some (.inl q) =>
    if q.1.1 < m then some q
    else some ⟨(q.1.1 + 1, q.1.2), Nat.le_trans q.2 (Nat.le_succ _)⟩
  | some (.inr j) => some ⟨(m, min j m), min_le_right _ _⟩

/-- **Erratum 3b (Definition 2.2 `def: Metric Space on Marked rooted graphs` & Remark 2.1)**: even
among forward-backward connected (`IsFBConnected`) rooted digraphs, without ball-finiteness there
exist non-isomorphic `(D₁, o₁)` and `(D₂, o₂)` whose `r`-balls are pointed-isomorphic for all
`r ≥ 1`. -/
theorem erratum_metric_connected_nonBallFinite_counterexample :
    IsFBConnected hairyRayD₁ none ∧ IsFBConnected hairyRayD₂ none ∧
      (∀ r : ℕ, ∀ hr : 1 ≤ r,
        IsPointedDigraphIso (fbBallDigraph hairyRayD₁ none r)
          (fbBallRoot hairyRayD₁ none hr)
          (fbBallDigraph hairyRayD₂ none r)
          (fbBallRoot hairyRayD₂ none hr)) ∧
      ¬ IsPointedDigraphIso hairyRayD₁ none hairyRayD₂ none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isFBConnected_def]; intro u; rcases u with _ | p
    · exact ⟨1, (mem_fbBallSet_hairyRayD₁_iff 1 le_rfl none).mpr (.inl rfl)⟩
    · exact ⟨p.1.2 + 2, (mem_fbBallSet_hairyRayD₁_iff _ (by omega) _).mpr (.inr ⟨p, rfl, by omega⟩)⟩
  · rw [isFBConnected_def]; intro u; rcases u with _ | (p | j)
    · exact ⟨1, (mem_fbBallSet_hairyRayD₂_iff 1 le_rfl none).mpr (.inl rfl)⟩
    · exact ⟨p.1.2 + 2,
        (mem_fbBallSet_hairyRayD₂_iff _ (by omega) _).mpr (.inr (.inl ⟨p, rfl, by omega⟩))⟩
    · exact ⟨j + 2,
        (mem_fbBallSet_hairyRayD₂_iff _ (by omega) _).mpr (.inr (.inr ⟨j, rfl, by omega⟩))⟩
  · intro r hr
    let m := r - 1
    have hmap_mem :
        ∀ x ∈ fbBallSet hairyRayD₁ none r, rayMap m x ∈ fbBallSet hairyRayD₂ none r := by
      intro x hx
      rw [mem_fbBallSet_hairyRayD₁_iff r hr] at hx
      rw [mem_fbBallSet_hairyRayD₂_iff r hr]
      rcases hx with rfl | ⟨p, rfl, hlt⟩
      · exact .inl rfl
      · dsimp [rayMap]
        split_ifs with h1 h2
        · exact .inr (.inl ⟨p, rfl, hlt⟩)
        · exact .inr (.inr ⟨p.1.2, rfl, hlt⟩)
        · exact .inr (.inl ⟨_, rfl, by
            dsimp; exact lt_of_le_of_lt (Nat.add_le_add_right (min_le_left _ _) 1) hlt⟩)
    have hinv_mem :
        ∀ y ∈ fbBallSet hairyRayD₂ none r, rayInv m y ∈ fbBallSet hairyRayD₁ none r := by
      intro y hy
      rw [mem_fbBallSet_hairyRayD₂_iff r hr] at hy
      rw [mem_fbBallSet_hairyRayD₁_iff r hr]
      rcases hy with rfl | ⟨q, rfl, hlt⟩ | ⟨j, rfl, hlt⟩
      · exact .inl rfl
      · dsimp [rayInv]; split_ifs
        · exact .inr ⟨q, rfl, hlt⟩
        · exact .inr ⟨_, rfl, hlt⟩
      · exact .inr ⟨_, rfl, by
          dsimp; exact lt_of_le_of_lt (Nat.add_le_add_right (min_le_left _ _) 1) hlt⟩
    have hleft : ∀ x ∈ fbBallSet hairyRayD₁ none r, rayInv m (rayMap m x) = x := by
      intro x hx
      rcases (mem_fbBallSet_hairyRayD₁_iff r hr x).mp hx with rfl | ⟨p, rfl, hlt⟩
      · rfl
      · dsimp [rayMap]
        split_ifs with h1 h2
        · simp [rayInv, h1]
        · have hjm : p.1.2 ≤ m := by omega
          apply congrArg some; apply Subtype.ext; ext
          · exact h2.symm
          · simp [hjm]
        · have hjm : p.1.2 ≤ p.1.1 - 1 := by omega
          have hge : ¬ p.1.1 - 1 < m := by omega
          simp only [rayInv, hge, ↓reduceIte]
          apply congrArg some; apply Subtype.ext; ext
          · dsimp only; omega
          · exact min_eq_left hjm
    have hright : ∀ y ∈ fbBallSet hairyRayD₂ none r, rayMap m (rayInv m y) = y := by
      intro y hy
      rcases (mem_fbBallSet_hairyRayD₂_iff r hr y).mp hy with
        rfl | ⟨q, rfl, hlt⟩ | ⟨j, rfl, hlt⟩
      · rfl
      · dsimp [rayInv]
        split_ifs with h1
        · simp [rayMap, h1]
        · have h1' : ¬ q.1.1 + 1 < m := by omega
          have h2' : q.1.1 + 1 ≠ m := by omega
          have hjq : q.1.2 ≤ q.1.1 := q.2
          simp [rayMap, h1', h2', hjq]
      · have hj : min j m = j := min_eq_left (by omega)
        simp [rayInv, rayMap, hj]
    refine isPointedDigraphIso_iff.mpr ⟨{
      toIso :=
        { toFun := fun x ↦ ⟨rayMap m x.1, hmap_mem x.1 x.2⟩
          invFun := fun y ↦ ⟨rayInv m y.1, hinv_mem y.1 y.2⟩
          left_inv := fun x ↦ Subtype.ext (hleft x.1 x.2)
          right_inv := fun y ↦ Subtype.ext (hright y.1 y.2)
          map_rel_iff' := by
            intro x y
            simp only [Digraph.induce_adj, Equiv.coe_fn_mk]
            have hx := (mem_fbBallSet_hairyRayD₁_iff r hr x.1).mp x.2
            have hy := (mem_fbBallSet_hairyRayD₁_iff r hr y.1).mp y.2
            rcases hx with hx | ⟨p, hx, hp⟩ <;> rcases hy with hy | ⟨q, hy, hq⟩ <;>
              rw [hx, hy]
            · simp [rayMap, hairyRayD₁, hairyRayD₂]
            · dsimp [rayMap, m]; split_ifs <;> simp [hairyRayD₁, hairyRayD₂]; omega
            · simp [rayMap, hairyRayD₁, hairyRayD₂]
            · dsimp [rayMap, m]
              split_ifs <;> simp only [hairyRayD₁, hairyRayD₂]
              all_goals try rw [min_eq_left (by omega)]
              all_goals try rw [min_eq_left (by omega)]
              all_goals try exact iff_of_false not_false (by omega)
              all_goals try exact iff_of_false (by omega) (by omega)
              all_goals try exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩ }
      map_root' := Subtype.ext (by simp [fbBallRoot_coe, rayMap]) }⟩
  · intro h_iso
    obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h_iso
    let w : HairyRayV₂ := some (.inr 0)
    have hadj₂ : hairyRayD₂.Adj none w := by simp [w, hairyRayD₂]
    have hadj₁ : hairyRayD₁.Adj none (e.symm w) := by
      have h := e.symm.map_adj_iff.mpr hadj₂
      rwa [e.symm.map_root] at h
    rcases hx_eq : e.symm w with _ | p
    · rw [hx_eq] at hadj₁; exact hadj₁
    · have hinf : (outCompSet hairyRayD₂ w).Infinite := by
        refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ some (.inr n))
          (fun _ _ h ↦ by simpa using h) fun n ↦ mem_outCompSet_iff.mpr ?_
        have hwalk : ∀ k : ℕ, ∃ q : TauCeti.ArrowWalk hairyRayD₂.AdjHom w (some (.inr k)),
            q.length = k := fun k ↦ by
          induction k with
          | zero => exact ⟨.nil w, rfl⟩
          | succ k ih => obtain ⟨q, hq⟩ := ih; exact ⟨q.cons ⟨by simp [hairyRayD₂]⟩, by
            change q.length + 1 = k + 1; omega⟩
        obtain ⟨q, hq⟩ := hwalk n
        exact (hairyRayD₂.edist_le_length q).trans_lt (by rw [hq]; exact ENat.natCast_lt_top n)
      have hfin_pre : (outCompSet hairyRayD₁ (some p)).Finite := by
        have hsub : outCompSet hairyRayD₁ (some p) ⊆
            (fun j : Fin (p.1.1 + 1) ↦ (some ⟨(p.1.1, j.1), by omega⟩ : HairyRayV₁)) ''
              Set.univ := by
          intro z hz
          obtain ⟨q, _⟩ := hairyRayD₁.exists_arrowWalk_length_eq_edist_of_ne_top
            (mem_outCompSet_iff.mp hz).ne_top
          obtain ⟨b, rfl, h1, _⟩ := (hairyRayD₁_walk_inv q).2 p rfl
          exact ⟨⟨b.1.2, Nat.lt_succ_of_le (h1 ▸ b.2)⟩, Set.mem_univ _,
            congrArg some (Subtype.ext (Prod.ext h1.symm rfl))⟩
        exact (Set.finite_univ.image _).subset hsub
      have him_sub : e.symm '' outCompSet hairyRayD₂ w ⊆ outCompSet hairyRayD₁ (some p) := by
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_outCompSet_iff, ← hx_eq, e.symm.edist_eq]
        exact mem_outCompSet_iff.mp hy
      exact hinf (Set.Finite.of_finite_image (hfin_pre.subset him_sub) e.symm.injective.injOn)

private lemma largePairCount_eq_zero_of_forall_inCompCard_lt {V : Type*} [Fintype V]
    (D : Digraph V) (k : ℕ) (hlt : ∀ v : V, inCompCard D v < k) :
    largePairCount D k = 0 := by
  have hZr : (largeInOutCount D k : ℝ) = 0 := by
    rw [largeInOutCount_eq_sum_ite]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · exfalso; exact absurd hv.1 (not_le.mpr (hlt v))
    · rfl
  have hZ : largeInOutCount D k = 0 := by exact_mod_cast hZr
  have hsq := largeInOutCount_sq_eq D k
  rw [hZ] at hsq
  omega

/-- **Erratum 4 (Theorem 1.2 `thm: strong giant is local`, line 665)**: for every digraph sequence
`G_n` on `Fin n`, fixed `n`, and `k > n`, `N_n^k = 0` deterministically, so
`limsup_{k→∞} n^{-2}\mathbb{E}[N_n^k] = 0` and along every subsequence `(n_l)`,
`\lim_{l→∞} \limsup_{k→∞} n_l^{-2}\mathbb{E}[N_{n_l}^k] = 0` (contradicting `\kappa > 0`). -/
theorem erratum_thm12_necessity_limsup_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) (φ : ℕ → ℕ) :
    (∀ n ω k, n < k → largePairCount (G n ω) k = 0) ∧
      Tendsto (fun l ↦ limsup (fun k : ℕ ↦ ((φ l : ℝ) ^ 2)⁻¹ *
        ∫ ω, (largePairCount (G (φ l) ω) k : ℝ) ∂P) atTop) atTop (𝓝 0) := by
  have hzero : ∀ n ω k, n < k → largePairCount (G n ω) k = 0 := fun n ω k hnk ↦
    largePairCount_eq_zero_of_forall_inCompCard_lt (G n ω) k fun v ↦
      (inCompCard_le_card (G n ω) v).trans_lt (by simpa [Fintype.card_fin] using hnk)
  refine ⟨hzero, ?_⟩
  have hlim0 : ∀ l, limsup (fun k : ℕ ↦ ((φ l : ℝ) ^ 2)⁻¹ *
      ∫ ω, (largePairCount (G (φ l) ω) k : ℝ) ∂P) atTop = 0 := fun l ↦ by
    have hev : (fun k : ℕ ↦ ((φ l : ℝ) ^ 2)⁻¹ *
        ∫ ω, (largePairCount (G (φ l) ω) k : ℝ) ∂P) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
      eventually_atTop.mpr ⟨φ l + 1, fun k hk ↦ by
        simp [fun ω ↦ hzero (φ l) ω k (by omega)]⟩
    exact (limsup_congr hev).trans (by simp)
  simp [hlim0]

/-- **Erratum 5 (Definition 5.1 & Lemma 5.1 `lem: Upper bound strongly isolated vertices`,
line 939)**: on the empty digraph `⊥ : Digraph (Fin n)` (`n ≥ 1`), `maxSCCSize = 1` and every
vertex is strongly isolated, refuting `\alpha_1(n) \le n - |\mathscr{C}_{\max}|` and
`|V_1|/n \le 1 - |\mathscr{C}_{\max}|/n`. -/
theorem erratum_isolated_upper_bound_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let D : Digraph (Fin n) := ⊥
    maxSCCSize D = 1 ∧
      n - maxSCCSize D < stronglyIsolatedCount D ∧
      1 - (maxSCCSize D : ℝ) / (n : ℝ) < stronglyIsolatedProp D := by
  intro D
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hscc : ∀ v : Fin n, sccVertexSet D v = {v} := fun v ↦ by
    ext u; simp only [mem_sccVertexSet_iff, lt_top_iff_ne_top,
      Digraph.edist_ne_top_iff_reflTransGen, Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩
    cases h1 with
    | refl => rfl
    | tail _ hadj => exact False.elim hadj
  have hmax : maxSCCSize D = 1 := by
    refine le_antisymm ((maxSCCSize_le_iff).mpr fun C ↦ ?_) (maxSCCSize_pos D)
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C
    rw [Digraph.SCC.card_finset_eq_ncard, ← sccVertexSet_eq_carrier, hscc v, Set.ncard_singleton]
  have hiso : stronglyIsolatedCount D = n := by
    rw [stronglyIsolatedCount_def, show stronglyIsolatedSet D = Set.univ from by
      ext v; rw [mem_stronglyIsolatedSet_iff, hscc v]; simp]
    simp
  have hprop : stronglyIsolatedProp D = 1 := by
    rw [stronglyIsolatedProp_def, hiso, Fintype.card_fin,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  refine ⟨hmax, by omega, ?_⟩
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  rw [hmax, hprop]; norm_num; linarith

/-- Sequence witness for Erratum 5: `(⊥ : Digraph (Fin n))` satisfies `IsRandomDigraph`,
`TendstoFBLocalInProb`, and `AlmostLocalGiantCond` (with `ζ = 0`), while `|V_1(G_n)| > n -
|\mathscr{C}_{\max}|` for every `n ≥ 1`. -/
theorem erratum_isolated_seq_counterexample :
    let G : (n : ℕ) → Unit → Digraph (Fin n) := fun _ _ ↦ ⊥
    let μ : ProbabilityMeasure RootedDigraphSpace :=
      ⟨Measure.dirac (finToRootedDigraphSpace (⊥ : Digraph (Fin 1)) 0), inferInstance⟩
    (∀ n, IsRandomDigraph (G n)) ∧
      TendstoFBLocalInProb (Measure.dirac ()) G μ ∧
      AlmostLocalGiantCond (Measure.dirac ()) G ∧
      (∀ n ≥ 1, ∀ ω, n - maxSCCSize (G n ω) < stronglyIsolatedCount (G n ω)) := by
  intro G μ
  let r0 : RootedDigraphSpace := finToRootedDigraphSpace (⊥ : Digraph (Fin 1)) 0
  have heq : ∀ n (v : Fin n), finToRootedDigraphSpace (⊥ : Digraph (Fin n)) v = r0 := fun n v ↦ by
    dsimp only [r0]
    rw [finToRootedDigraphSpace_def, finToRootedDigraphSpace_def,
      toRootedDigraphSpace_eq_iff_forall_fbBall_iso]
    intro r hr
    have h1 : ∀ u : fbBallSet (⊥ : Digraph (Fin n)) v r,
        u = fbBallRoot (⊥ : Digraph (Fin n)) v hr := fun ⟨u, hu⟩ ↦ Subtype.ext (by
      rw [fbBallRoot_coe]
      rcases min_lt_iff.mp (mem_fbBallSet_iff.mp hu) with hlt | hlt
      · obtain ⟨p, _⟩ := (⊥ : Digraph (Fin n)).exists_arrowWalk_length_eq_edist_of_ne_top hlt.ne_top
        cases p with
        | nil => rfl
        | cons _ e => exact False.elim e.down
      · obtain ⟨p, _⟩ := (⊥ : Digraph (Fin n)).exists_arrowWalk_length_eq_edist_of_ne_top hlt.ne_top
        cases p with
        | nil => rfl
        | cons _ e => exact False.elim e.down)
    have h2 : ∀ w : fbBallSet (⊥ : Digraph (Fin 1)) 0 r,
        w = fbBallRoot (⊥ : Digraph (Fin 1)) 0 hr := fun w ↦ Subtype.ext (by
      rw [fbBallRoot_coe]; exact Subsingleton.elim w.1 0)
    exact isPointedDigraphIso_iff.mpr ⟨{
      toIso :=
        { toFun := fun _ ↦ fbBallRoot (⊥ : Digraph (Fin 1)) 0 hr
          invFun := fun _ ↦ fbBallRoot (⊥ : Digraph (Fin n)) v hr
          left_inv := fun u ↦ (h1 u).symm
          right_inv := fun w ↦ (h2 w).symm
          map_rel_iff' := by intro _ _; simp }
      map_root' := rfl }⟩
  refine ⟨?_, ?_, ?_, fun n hn _ ↦ (erratum_isolated_upper_bound_counterexample hn).2.1⟩
  · intro n; rw [isRandomDigraph_def]; intro _ _; exact MeasurableSet.empty
  · rw [tendstoFBLocalInProb_def]; intro f
    have hmean : ∀ n ≥ 1, ∀ ω, empiricalLocalMean (G n ω) f =
        ∫ x, f x ∂(μ : Measure RootedDigraphSpace) := fun n hn ω ↦ by
      have hμ : (μ : Measure RootedDigraphSpace) = Measure.dirac r0 := rfl
      rw [empiricalLocalMean_def, hμ,
        integral_dirac' f r0 f.continuous.measurable.stronglyMeasurable]
      simp_rw [G, heq n]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    rw [tendstoInProb_iff_measureReal]; intro ε hε
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hempty : {ω : Unit | ε ≤ |empiricalLocalMean (G n ω) f -
        ∫ x, f x ∂(μ : Measure RootedDigraphSpace)|} = ∅ := by
      ext ω; simp [hmean n hn ω, hε]
    simp [hempty]
  · rw [almostLocalGiantCond_def]
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_
    have h0 : ∀ n ω, largePairCount (G n ω) k = 0 := fun n ω ↦
      largePairCount_eq_zero_of_forall_inCompCard_lt (G n ω) k fun x ↦ by
        have hsub : inCompSet (G n ω) x ⊆ {x} := fun z hz ↦ by
          obtain ⟨p, _⟩ := (G n ω).exists_arrowWalk_length_eq_edist_of_ne_top
            (mem_inCompSet_iff.mp hz).ne_top
          cases p with
          | nil => rfl
          | cons _ e => exact False.elim e.down
        have hcard : inCompCard (G n ω) x ≤ 1 := by
          rw [inCompCard_def, ← Set.ncard_singleton x]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
    have hfn : (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ ω : Unit, (largePairCount (G n ω) k : ℝ)
        ∂(Measure.dirac ())) = fun _ ↦ 0 := by ext n; simp [fun ω ↦ h0 n ω]
    rw [hfn]; simp

end ErrataCounterexamples

end Papers.arxiv_2403_02137
