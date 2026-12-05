module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03740.WolseyDuality

/-!
# Deterministic Weak-Submodular and Submodular Set-Cover Guarantees

Connects the record-index Wolsey duality envelope to `drgRun` and `drgDetRun` and proves the
deterministic weak-submodular cost approximation bounds, submodular Wolsey bounds, and real-valued
and integer-valued unit-cost Greedy cardinality guarantees.

## Main declarations

* `Papers.arxiv_2404_03740.sum_cost_mul_drgStepEff_le`,
  `Papers.arxiv_2404_03740.sum_cost_mul_drgStepEff_truncSetFn_le`
* `Papers.arxiv_2404_03740.setCost_drgDetRun_div_le_of_le`,
  `Papers.arxiv_2404_03740.setCost_drgDetRun_truncSetFn_div_le`,
  `Papers.arxiv_2404_03740.setCost_drgDetRun_univ_div_le`,
  `Papers.arxiv_2404_03740.setCost_drgDetRun_div_le_one_add_log_of_le`,
  `Papers.arxiv_2404_03740.setCost_drgDetRun_truncSetFn_div_le_one_add_log`,
  `Papers.arxiv_2404_03740.setCost_drgDetRun_univ_div_le_one_add_log`
* `Papers.arxiv_2404_03740.card_drgDetRun_const_one_div_le_of_min_pos`,
  `Papers.arxiv_2404_03740.card_drgDetRun_const_one_div_le_of_int`

## Source correspondence

Formalizes `\label{eq:dg-bound}` (`main.tex:551–554`), deterministic weak-submodular set cover
(`main.tex:709–711`), and `\label{lemma:gpc}` (`main.tex:774–780`) of
`main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

* See `Papers.arxiv_2404_03740.DualGreedyCounterexamples` and `README.md#formalization-notes` for
  the finite-carrier
  counterexamples motivating `truncSetFn f A` when `A < f Finset.univ`, all-step `drgMinPosGain`,
  and positive-gain denominator scaling for real-valued polymatroids in `\label{lemma:gpc}`.
-/

public section

namespace Papers.arxiv_2404_03740

open scoped ENNReal

section WolseyDuality

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Record-index summation-by-parts bound for Dual Randomized Greedy**: when `IsWeakSubmodular f`,
`f ∅ = 0`, `∀ S, f S ≤ A`, `0 < A`, `A ≤ f S_opt`, `1 ≤ w`, `weakSubmodularityConst f ≤ w`, and
`∀ j, 0 < c j`, the efficiency-weighted cost sum along `drgSteps f c A R` satisfies
`∑_{t < L} c (drgChoice t) * drgStepEff t ≤
w * setCost c S_opt * (1 + (L - 1) * log w + log (maxSingletonVal f / drgMinPosGain f c A R))`. -/
theorem sum_cost_mul_drgStepEff_le [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ} {A w : ℝ}
    {S_opt : Finset E} (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0) (hf_le : ∀ S, f S ≤ A)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) (R : ℕ → Finset E) :
    ∑ t ∈ Finset.range (drgSteps f c A R),
        c (drgChoice f c A R t) * drgStepEff f c A R t ≤
      w * setCost c S_opt *
        (1 + ((drgSteps f c A R : ℝ) - 1) * Real.log w +
          Real.log (maxSingletonVal f / drgMinPosGain f c A R)) := by
  have hA_univ : A ≤ f Finset.univ := hopt.trans (hf.monotone (Finset.subset_univ S_opt))
  set L := drgSteps f c A R
  set σ := drgChoice f c A R
  have hT_eq : ∀ t ≤ L, (Finset.range t).image σ = drgSeq f c A R t :=
    fun t ht ↦ (drgSeq_eq_image_drgChoice ht).symm
  have hTL : A ≤ f ((Finset.range L).image σ) := by
    rw [hT_eq L le_rfl, ← drgRun_eq_drgSeq_drgSteps]; exact le_map_drgRun hA_univ R
  refine sum_cost_mul_eff_le_of_trajectory hf hf0 hf_le hA_pos hw1 hw hc hopt hTL
    (fun t _ ↦ (drgStepEff_mem_Icc hf.monotone hc A R t).1)
    (fun t ht hzero ↦ ?_) (fun t ht j hj ↦ ?_)
    (fun j _ ↦ singleton_le_maxSingletonVal f j) (drgMinPosGain_pos f c A R)
    (fun t ht j _ hpos ↦ ?_)
  · rw [hT_eq t ht.le] at hzero
    exact drgStepEff_eq_zero_of_marginalReturn_eq_zero hf hc hA_univ ht hzero
  · rw [hT_eq t ht.le] at hj ⊢
    exact drgStepEff_mul_div_le hf.monotone hc A R hj
  · rw [hT_eq t ht.le] at hpos ⊢
    exact drgMinPosGain_le_of_pos ht hpos

/-- **Record-index summation-by-parts bound on `truncSetFn f A`**: for any normalized
weak-submodular `f`, `0 < A`, `A ≤ f S_opt`, `1 ≤ w`, `weakSubmodularityConst f ≤ w`, and
`∀ j, 0 < c j`, running DRG on `truncSetFn f A` satisfies the linear-in-`w` efficiency-weighted
cost bound with `maxSingletonVal f`. -/
theorem sum_cost_mul_drgStepEff_truncSetFn_le [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ}
    {A w : ℝ} {S_opt : Finset E} (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) (R : ℕ → Finset E) :
    let g := truncSetFn f A
    ∑ t ∈ Finset.range (drgSteps g c A R),
        c (drgChoice g c A R t) * drgStepEff g c A R t ≤
      w * setCost c S_opt *
        (1 + ((drgSteps g c A R : ℝ) - 1) * Real.log w +
          Real.log (maxSingletonVal f / drgMinPosGain g c A R)) := by
  let g := truncSetFn f A
  have hg : IsWeakSubmodular g := hf.truncSetFn A
  have hg0 : g ∅ = 0 := by simp [g, hf0, min_eq_left hA_pos.le]
  have hg_opt : A ≤ g S_opt := le_min hopt le_rfl
  have hbase := sum_cost_mul_drgStepEff_le hg hg0 (fun _ ↦ min_le_right _ _) hA_pos hw1
    ((hf.weakSubmodularityConst_truncSetFn_le A).trans (max_le hw hw1)) hc hg_opt R
  have hex_j : ∃ j ∈ S_opt, 0 < g {j} := by
    by_contra! hall0
    have hsum0 : ∑ j ∈ S_opt, g {j} ≤ 0 := Finset.sum_nonpos hall0
    linarith [hg_opt, (hg.le_weakSubmodularityConst_mul_sum_singleton hg0 S_opt).trans
      (mul_nonpos_of_nonneg_of_nonpos (weakSubmodularityConst_nonneg g) hsum0)]
  obtain ⟨j₁, _, hj₁_pos⟩ := hex_j
  have hMg_pos : 0 < maxSingletonVal g := hj₁_pos.trans_le (singleton_le_maxSingletonVal g j₁)
  have hm_pos : 0 < drgMinPosGain g c A R := drgMinPosGain_pos g c A R
  have hlog_mono : Real.log (maxSingletonVal g / drgMinPosGain g c A R) ≤
      Real.log (maxSingletonVal f / drgMinPosGain g c A R) :=
    Real.log_le_log (div_pos hMg_pos hm_pos)
      (div_le_div_of_nonneg_right (maxSingletonVal_truncSetFn_le f A) hm_pos.le)
  have hw_cost_nonneg : 0 ≤ w * setCost c S_opt :=
    mul_nonneg (zero_le_one.trans hw1) (setCost_nonneg (fun j ↦ (hc j).le) S_opt)
  exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) hw_cost_nonneg)

end WolseyDuality

/-! ### Deterministic greedy cost and cardinality guarantees -/

section DeterministicGuarantees

private lemma nonempty_of_pos_le_map {E : Type*} {f : Finset E → ℝ} {A : ℝ} {S : Finset E}
    (hf0 : f ∅ = 0) (hA : 0 < A) (hS : A ≤ f S) : Nonempty E ∧ S.Nonempty := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · linarith
  · exact ⟨⟨x⟩, ⟨x, hx⟩⟩

private lemma setCost_pos_of_nonempty {E : Type*} {c : E → ℝ} (hc : ∀ j, 0 < c j) {S : Finset E}
    (hS : S.Nonempty) : 0 < setCost c S := by
  rw [setCost_def]; exact Finset.sum_pos (fun j _ ↦ hc j) hS

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Deterministic weak-submodular cost ratio bound** when `∀ S, f S ≤ A`: for any feasible
comparison subset `S_opt` (`A ≤ f S_opt`), `drgDetRun f c A` satisfies `A ≤ f (drgDetRun f c A)`
and `setCost c (drgDetRun f c A) / setCost c S_opt ≤
w * (1 + (drgDetSteps f c A - 1) * log w + log (maxSingletonVal f / drgDetMinPosGain f c A))`. -/
theorem setCost_drgDetRun_div_le_of_le {f : Finset E → ℝ} {c : E → ℝ} {A w : ℝ}
    {S_opt : Finset E} (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0) (hf_le : ∀ S, f S ≤ A)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) :
    A ≤ f (drgDetRun f c A) ∧
      setCost c (drgDetRun f c A) / setCost c S_opt ≤
        w * (1 + ((drgDetSteps f c A : ℝ) - 1) * Real.log w +
          Real.log (maxSingletonVal f / drgDetMinPosGain f c A)) := by
  obtain ⟨hE, hSne⟩ := nonempty_of_pos_le_map hf0 hA_pos hopt
  have hA_univ : A ≤ f Finset.univ := hopt.trans (hf.monotone (Finset.subset_univ S_opt))
  refine ⟨le_map_drgDetRun hA_univ, (div_le_iff₀ (setCost_pos_of_nonempty hc hSne)).mpr ?_⟩
  have hsum := @sum_cost_mul_drgStepEff_le E _ _ hE f c A w S_opt hf hf0 hf_le hA_pos hw1 hw hc
    hopt (fun _ ↦ Finset.univ)
  have hlhs : ∑ t ∈ Finset.range (drgSteps f c A (fun _ ↦ Finset.univ)),
      c (@drgChoice E _ _ hE f c A (fun _ ↦ Finset.univ) t) *
        drgStepEff f c A (fun _ ↦ Finset.univ) t = setCost c (drgDetRun f c A) := by
    simp only [drgStepEff_univ, mul_one, drgDetRun_def]
    exact (@setCost_drgRun E _ _ hE f c A (fun _ ↦ Finset.univ)).symm
  rw [drgDetSteps_def, drgDetMinPosGain_def]
  linarith [hsum, hlhs]

/-- **Deterministic weak-submodular cost ratio bound on `truncSetFn f A`**: for any normalized
weak-submodular `f`, `0 < A`, `A ≤ f S_opt`, `1 ≤ w`, `weakSubmodularityConst f ≤ w`, and
`∀ j, 0 < c j`, `drgDetRun (truncSetFn f A) c A` is feasible (`A ≤ f S_drg`) and achieves the
linear-in-`w` cost approximation factor. -/
theorem setCost_drgDetRun_truncSetFn_div_le {f : Finset E → ℝ} {c : E → ℝ} {A w : ℝ}
    {S_opt : Finset E} (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) :
    let g := truncSetFn f A
    A ≤ f (drgDetRun g c A) ∧
      setCost c (drgDetRun g c A) / setCost c S_opt ≤
        w * (1 + ((drgDetSteps g c A : ℝ) - 1) * Real.log w +
          Real.log (maxSingletonVal f / drgDetMinPosGain g c A)) := by
  let g := truncSetFn f A
  obtain ⟨hE, hSne⟩ := nonempty_of_pos_le_map hf0 hA_pos hopt
  have hA_univ : A ≤ f Finset.univ := hopt.trans (hf.monotone (Finset.subset_univ S_opt))
  refine ⟨le_map_of_drgDetRun_truncSetFn hA_univ,
    (div_le_iff₀ (setCost_pos_of_nonempty hc hSne)).mpr ?_⟩
  have hsum := @sum_cost_mul_drgStepEff_truncSetFn_le E _ _ hE f c A w S_opt hf hf0 hA_pos hw1 hw
    hc hopt (fun _ ↦ Finset.univ)
  dsimp only at hsum
  have hlhs : ∑ t ∈ Finset.range (drgSteps g c A (fun _ ↦ Finset.univ)),
      c (@drgChoice E _ _ hE g c A (fun _ ↦ Finset.univ) t) *
        drgStepEff g c A (fun _ ↦ Finset.univ) t = setCost c (drgDetRun g c A) := by
    simp only [drgStepEff_univ, mul_one, drgDetRun_def]
    exact (@setCost_drgRun E _ _ hE g c A (fun _ ↦ Finset.univ)).symm
  rw [drgDetSteps_def, drgDetMinPosGain_def]
  linarith [hsum, hlhs]

/-- **Deterministic weak-submodular set-cover bound (`A = f Finset.univ`)**: directly bounds
untruncated `drgDetRun f c (f Finset.univ)` when covering the full ground-set utility. -/
theorem setCost_drgDetRun_univ_div_le {f : Finset E → ℝ} {c : E → ℝ} {w : ℝ}
    {S_opt : Finset E} (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (h_pos : 0 < f Finset.univ) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : f Finset.univ ≤ f S_opt) :
    f Finset.univ ≤ f (drgDetRun f c (f Finset.univ)) ∧
      setCost c (drgDetRun f c (f Finset.univ)) / setCost c S_opt ≤
        w * (1 + ((drgDetSteps f c (f Finset.univ) : ℝ) - 1) * Real.log w +
          Real.log (maxSingletonVal f / drgDetMinPosGain f c (f Finset.univ))) :=
  setCost_drgDetRun_div_le_of_le hf hf0 (fun S ↦ hf.monotone (Finset.subset_univ S))
    h_pos hw1 hw hc hopt

/-- **Deterministic submodular Wolsey bound** when `IsPolymatroidFn f` and `∀ S, f S ≤ A`:
`setCost c (drgDetRun f c A) / setCost c S_opt ≤
1 + log (maxSingletonVal f / drgDetMinPosGain f c A)`. -/
theorem setCost_drgDetRun_div_le_one_add_log_of_le {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {S_opt : Finset E} (hf : IsPolymatroidFn f) (hf_le : ∀ S, f S ≤ A)
    (hA_pos : 0 < A) (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) :
    A ≤ f (drgDetRun f c A) ∧
      setCost c (drgDetRun f c A) / setCost c S_opt ≤
        1 + Real.log (maxSingletonVal f / drgDetMinPosGain f c A) := by
  simpa [Real.log_one] using
    setCost_drgDetRun_div_le_of_le (IsWeakSubmodular.of_isPolymatroidFn hf) hf.map_empty
    hf_le hA_pos le_rfl (weakSubmodularityConst_le_one_of_isPolymatroidFn hf) hc hopt

/-- **Deterministic submodular Wolsey bound on `truncSetFn f A`** for any `IsPolymatroidFn f` and
`0 < A ≤ f S_opt`. -/
theorem setCost_drgDetRun_truncSetFn_div_le_one_add_log {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {S_opt : Finset E} (hf : IsPolymatroidFn f) (hA_pos : 0 < A) (hc : ∀ j, 0 < c j)
    (hopt : A ≤ f S_opt) :
    let g := truncSetFn f A
    A ≤ f (drgDetRun g c A) ∧
      setCost c (drgDetRun g c A) / setCost c S_opt ≤
        1 + Real.log (maxSingletonVal f / drgDetMinPosGain g c A) := by
  simpa [Real.log_one] using
    setCost_drgDetRun_truncSetFn_div_le (IsWeakSubmodular.of_isPolymatroidFn hf) hf.map_empty
    hA_pos le_rfl (weakSubmodularityConst_le_one_of_isPolymatroidFn hf) hc hopt

/-- **Deterministic submodular set-cover bound (`A = f Finset.univ`)** directly on untruncated
`drgDetRun f c (f Finset.univ)`. -/
theorem setCost_drgDetRun_univ_div_le_one_add_log {f : Finset E → ℝ} {c : E → ℝ}
    {S_opt : Finset E} (hf : IsPolymatroidFn f) (h_pos : 0 < f Finset.univ)
    (hc : ∀ j, 0 < c j) (hopt : f Finset.univ ≤ f S_opt) :
    f Finset.univ ≤ f (drgDetRun f c (f Finset.univ)) ∧
      setCost c (drgDetRun f c (f Finset.univ)) / setCost c S_opt ≤
        1 + Real.log (maxSingletonVal f / drgDetMinPosGain f c (f Finset.univ)) :=
  setCost_drgDetRun_div_le_one_add_log_of_le hf (fun S ↦ hf.monotone (Finset.subset_univ S))
    h_pos hc hopt

/-- **Unit-cost Greedy cardinality approximation bound (real-valued polymatroid form)**: for any
real-valued polymatroid rank function `f`, threshold `0 < k ≤ f S_opt`, and lower bound `0 < m₀` on
positive marginal returns of `truncSetFn f k`, running deterministic Greedy directly on
untruncated `f` under unit costs `fun _ ↦ 1` returns `Ŝ = drgDetRun f (fun _ ↦ 1) k` with
`k ≤ f Ŝ` and `Ŝ.card / S_opt.card ≤ 1 + log (maxSingletonVal f / m₀)`. -/
theorem card_drgDetRun_const_one_div_le_of_min_pos {f : Finset E → ℝ} {k m₀ : ℝ}
    {S_opt : Finset E} (hf : IsPolymatroidFn f) (hk_pos : 0 < k) (hopt : k ≤ f S_opt)
    (hm₀_pos : 0 < m₀)
    (hm₀ : ∀ (S : Finset E) (j : E),
      0 < marginalReturn (truncSetFn f k) j S → m₀ ≤ marginalReturn (truncSetFn f k) j S) :
    k ≤ f (drgDetRun f (fun _ ↦ 1) k) ∧
      ((drgDetRun f (fun _ ↦ 1) k).card : ℝ) / (S_opt.card : ℝ) ≤
        1 + Real.log (maxSingletonVal f / m₀) := by
  obtain ⟨hE, hSne⟩ := nonempty_of_pos_le_map hf.map_empty hk_pos hopt
  let c1 : E → ℝ := fun _ ↦ 1
  let R1 : ℕ → Finset E := fun _ ↦ Finset.univ
  have hk_univ : k ≤ f Finset.univ := hopt.trans (hf.monotone (Finset.subset_univ S_opt))
  have hfeas : k ≤ f (drgDetRun f c1 k) := le_map_drgDetRun hk_univ
  refine ⟨hfeas, (div_le_iff₀ (Nat.cast_pos.mpr hSne.card_pos)).mpr ?_⟩
  let g := truncSetFn f k
  have hg_sub : TauCeti.IsSubmodular g :=
    isSubmodular_truncSetFn_of_monotone hf.submodular hf.monotone k
  have hg : IsWeakSubmodular g :=
    IsWeakSubmodular.of_isSubmodular hg_sub (monotone_truncSetFn hf.monotone k)
  have hg0 : g ∅ = 0 := by simp [g, hf.map_empty, min_eq_left hk_pos.le]
  set L := drgSteps f c1 k R1
  let σ : ℕ → E := @drgChoice E _ _ hE f c1 k R1
  have hT_eq : ∀ t ≤ L, (Finset.range t).image σ = drgSeq f c1 k R1 t :=
    fun t ht ↦ (@drgSeq_eq_image_drgChoice E _ _ hE f c1 k R1 t ht).symm
  have hstep_max : ∀ t < L, ∀ j ∉ drgSeq f c1 k R1 t,
      marginalReturn g j (drgSeq f c1 k R1 t) ≤ marginalReturn g (σ t) (drgSeq f c1 k R1 t) := by
    intro t ht j hj
    obtain ⟨_, hrem⟩ := lt_drgSteps_iff.mp ht
    have hσ_eq : σ t = drgPick f c1 Finset.univ (drgSeq f c1 k R1 t) hrem := by
      have : Nonempty E := hE
      change drgChoice f c1 k R1 t = _
      exact drgChoice_eq_drgPick f c1 k R1 t hrem
    have hrat := le_drgPick_ratio f c1 Finset.univ (drgSeq f c1 k R1 t) hrem
      (by rw [drgPool_univ_left]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
    simp only [c1, div_one, ← hσ_eq, marginalReturn_def] at hrat
    simp only [g, marginalReturn_def, truncSetFn_apply]
    exact sub_le_sub_right (min_le_min_right k (by linarith)) _
  have hstep_pos : ∀ t < L, 0 < marginalReturn g (σ t) (drgSeq f c1 k R1 t) := fun t ht ↦ by
    obtain ⟨hft_lt, _⟩ := lt_drgSteps_iff.mp ht
    have hgt_lt : g (drgSeq f c1 k R1 t) < k := by simp [g, min_eq_left hft_lt.le, hft_lt]
    obtain ⟨j₀, hj₀, hpos₀⟩ := exists_pos_marginalReturn_of_lt hg (le_min hk_univ le_rfl) hgt_lt
    exact hpos₀.trans_le (hstep_max t ht j₀ (Finset.mem_sdiff.mp hj₀).2)
  have htraj := sum_cost_mul_eff_le_of_trajectory hg hg0 (fun _ ↦ min_le_right _ _) hk_pos le_rfl
    (weakSubmodularityConst_le_one_of_isSubmodular hg_sub) (c := c1) (fun _ ↦ zero_lt_one)
    (le_min hopt le_rfl)
    (by rw [hT_eq L le_rfl, ← drgRun_eq_drgSeq_drgSteps, ← drgDetRun_def]
        exact le_min hfeas le_rfl)
    (σ := σ) (η := fun _ ↦ 1) (M := maxSingletonVal f) (m₀ := m₀)
    (fun _ _ ↦ zero_le_one)
    (fun t ht hzero ↦ absurd (hT_eq t ht.le ▸ hzero) (hstep_pos t ht).ne')
    (fun t ht j hj ↦ by rw [hT_eq t ht.le] at hj ⊢; simpa [c1] using hstep_max t ht j hj)
    (fun j _ ↦ (min_le_left _ _).trans (singleton_le_maxSingletonVal f j))
    hm₀_pos (fun _ _ j _ hpos ↦ hm₀ _ j hpos)
  have hlhs : ∑ _t ∈ Finset.range L, c1 (σ _t) * (1 : ℝ) = ((drgDetRun f c1 k).card : ℝ) := by
    simp [c1, R1, L, drgDetRun_def]
  have hrhs : (1 : ℝ) * setCost c1 S_opt *
      (1 + ((L : ℝ) - 1) * Real.log 1 + Real.log (maxSingletonVal f / m₀)) =
      (1 + Real.log (maxSingletonVal f / m₀)) * (S_opt.card : ℝ) := by
    simp only [c1, setCost_const_one, Real.log_one, mul_zero, add_zero, one_mul]; ring
  exact (hlhs.symm.trans_le htraj).trans_eq hrhs

/-- **Unit-cost Greedy cardinality bound (integer-valued polymatroid specialization)**: when `f`
takes integer values (`∀ S, ∃ z : ℤ, f S = z`) and `k : ℕ` (`0 < k`, `(k : ℝ) ≤ f S_opt`),
deterministic Greedy directly on untruncated `f` satisfies
`Ŝ.card / S_opt.card ≤ 1 + log (maxSingletonVal f)`. -/
theorem card_drgDetRun_const_one_div_le_of_int {f : Finset E → ℝ} {k : ℕ} {S_opt : Finset E}
    (hf : IsPolymatroidFn f) (hf_int : ∀ S, ∃ z : ℤ, f S = z) (hk_pos : 0 < k)
    (hopt : (k : ℝ) ≤ f S_opt) :
    (k : ℝ) ≤ f (drgDetRun f (fun _ ↦ 1) k) ∧
      ((drgDetRun f (fun _ ↦ 1) k).card : ℝ) / (S_opt.card : ℝ) ≤
        1 + Real.log (maxSingletonVal f) := by
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have htr_int : ∀ S, ∃ z : ℤ, truncSetFn f k S = z := fun S ↦ by
    obtain ⟨z, hz⟩ := hf_int S
    exact ⟨min z (k : ℤ), by rw [truncSetFn_apply, hz, Int.cast_min, Int.cast_natCast]⟩
  have h := card_drgDetRun_const_one_div_le_of_min_pos hf hk_real hopt zero_lt_one
    fun S j hpos ↦ by
      obtain ⟨z₁, hz₁⟩ := htr_int (insert j S)
      obtain ⟨z₂, hz₂⟩ := htr_int S
      rw [marginalReturn_def, hz₁, hz₂, ← Int.cast_sub] at hpos ⊢
      have hz_pos : 0 < z₁ - z₂ := Int.cast_pos.mp hpos
      exact_mod_cast (hz_pos : (1 : ℤ) ≤ z₁ - z₂)
  simpa [div_one] using h

end DeterministicGuarantees

end Papers.arxiv_2404_03740

end
