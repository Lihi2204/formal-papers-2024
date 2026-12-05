module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.LevelDisintegration
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Adapted Open-Set Classes, Algebraic Closure, and Collar Weak-* Limits

This module formalizes Section 6.2 (Definition 6.2, Remark 6.3, and Remark 6.5) and Section 7.1
(Eq. (7.1) and Lemma 7.2) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres,
*Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations

- **Collar `liminf`/`limsup` and adapted open-set classes**: `collarLimInf`, `collarLimSup`,
  three-way collar equivalences (`collarLimInf_eq_liminf_sdiff_closure_parallelSet`,
  `collarLimInf_eq_liminf_sdiff_parallelSet`, `collarLimSup_eq_limsup_sdiff_closure_parallelSet`,
  `collarLimSup_eq_limsup_sdiff_parallelSet`), `adaptedOpenClass` ($\mathcal{O}_\mu$),
  `strongAdaptedOpenClass` ($\widetilde{\mathcal{O}}_\mu$), `globalAdaptedOpenClass`,
  `globalStrongAdaptedOpenClass`, monotonicity, and positive-scalar invariance.
- **Algebraic closure of adapted open-set classes**: `collarLimInf_inter_le`,
  `collarLimInf_union_le`, `inter_mem_globalAdaptedOpenClass`,
  `union_mem_globalAdaptedOpenClass`, `inter_mem_globalStrongAdaptedOpenClass`,
  `union_mem_globalStrongAdaptedOpenClass`, `inter_mem_adaptedOpenClass`,
  `union_mem_adaptedOpenClass`, `inter_mem_strongAdaptedOpenClass`, and
  `union_mem_strongAdaptedOpenClass`.
- **Weak-* convergence on `Ω` and collar limit measures**: `TendstoWeakStarOn`,
  `tendstoWeakStarOn_unique`, `exists_subseq_tendstoWeakStarOn`, `collarScaledMeasure`,
  `IsCollarWeakStarLimit`, `exists_isCollarWeakStarLimit`,
  `exists_isCollarWeakStarLimit_avoiding_countable`,
  `IsCollarWeakStarLimit.isMeasureConcentratedOn_inter_frontier`, and ambient compatibility
  `isCollarWeakStarLimit_univ_iff`.

## Source correspondence

- Lines 2299–2345, Definition 6.2 (`\label{defn:adapted_sop}`) and Remark 6.3 (`\label{6.15a}`):
  `collarLimInf`, `collarLimSup`, `adaptedOpenClass`, `globalAdaptedOpenClass`, and three-way
  collar `liminf`/`limsup` equivalences.
- Lines 2368–2412, Eq. (`\label{eq:eps_n-1_limit}`) and Remark 6.5 (`\label{rem:eta_bound}`):
  `TendstoWeakStarOn`, `collarScaledMeasure`, `IsCollarWeakStarLimit`,
  `exists_isCollarWeakStarLimit`, `exists_isCollarWeakStarLimit_avoiding_countable`, and frontier
  concentration.
- Lines 2515–2522, Eq. (`\label{eq:tilde_oeta}`): `strongAdaptedOpenClass` and
  `globalStrongAdaptedOpenClass`.
- Lines 2554–2597, Lemma 7.2 (`\label{lem:sop_algebra}`): algebraic closure of adapted and strong
  adapted classes under binary intersections and unions, proved unconditionally via the open collar
  $\{x \in U : \mathrm{dist}(x, \partial U) < \varepsilon\}$.

## Formalization notes

- In the proof of Lemma 7.2 (`arXiv:2410.09214v1`, Section 7.1, line 2563,
  `\label{eq:intersection_inclusion}`), the pointwise collar inclusion
  $(U_1 \cap U_2) \setminus \overline{(U_1 \cap U_2)^\varepsilon} \subseteq
  (U_1 \setminus \overline{U_1^\varepsilon}) \cup (U_2 \setminus \overline{U_2^\varepsilon})$
  can fail at interior local maxima of $\mathrm{dist}(\cdot, \partial(U_1 \cap U_2))$ lying in
  $\partial(U_1^\varepsilon) \cap \partial(U_2^\varepsilon)$. The statement of Lemma 7.2 itself
  holds unconditionally (`collarLimInf_inter_le`, `collarLimInf_union_le`,
  `inter_mem_adaptedOpenClass`, `union_mem_adaptedOpenClass`) via the open collar
  $\{x \in U : \mathrm{dist}(x, \partial U) < \varepsilon\}$ and the three-way collar equivalences
  (`collarLimInf_eq_liminf_sdiff_closure_parallelSet`,
  `collarLimSup_eq_limsup_sdiff_closure_parallelSet`).
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Collar `liminf`/`limsup` and adapted open-set classes -/

section AdaptedOpenClasses

variable {n : ℕ}

/-- For any open set `W ⊆ ℝ^n` and `x ∈ W`, the distance to `frontier W` equals the distance to
`Wᶜ`. -/
theorem infEDist_frontier_eq_infEDist_compl {W : Set (Euc (Fin n))} (hW : IsOpen W)
    {x : Euc (Fin n)} (hx : x ∈ W) :
    Metric.infEDist x (frontier W) = Metric.infEDist x Wᶜ := by
  refine le_antisymm ?_ (Metric.infEDist_anti (by
    rw [hW.frontier_eq]; exact fun _ hz ↦ hz.2))
  refine le_iInf₂ fun y hy ↦ ?_
  let seg : ℝ → Euc (Fin n) := fun t ↦ (1 - t) • x + t • y
  have hcont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | seg t ∈ W}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [seg] using hx⟩
  have hbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2⟩
  have hz_cl : seg t₀ ∈ closure W := by
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨δ, hδ, hseg⟩ := Metric.continuousAt_iff.mp hcont.continuousAt r hr
    obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hδ)
    refine ⟨seg t, htS.2, ?_⟩
    rw [dist_comm]
    exact hseg (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hbdd htS))]; linarith)
  have hz_notW : seg t₀ ∉ W := by
    intro hzW
    rcases eq_or_lt_of_le ht₀_Icc.2 with h1 | hlt1
    · exact hy (by simpa [seg, h1] using hzW)
    · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hW.preimage hcont) t₀ hzW
      let t₁ : ℝ := min 1 (t₀ + δ / 2)
      have ht₁_gt : t₀ < t₁ := lt_min hlt1 (by linarith)
      have ht₁_S : t₁ ∈ S := ⟨⟨ht₀_Icc.1.trans ht₁_gt.le, min_le_left _ _⟩, hsub <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        linarith [min_le_right 1 (t₀ + δ / 2)]⟩
      exact ht₁_gt.not_ge (le_csSup hbdd ht₁_S)
  have hz_fr : seg t₀ ∈ frontier W := by rw [hW.frontier_eq]; exact ⟨hz_cl, hz_notW⟩
  calc
    Metric.infEDist x (frontier W) ≤ edist x (seg t₀) := Metric.infEDist_le_edist_of_mem hz_fr
    _ ≤ edist x y := by
      rw [edist_dist, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : x - seg t₀ = t₀ • (x - y) := by simp only [seg]; module
      rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht₀_Icc.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₀_Icc.2

private noncomputable def mulOrderIso {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) :
    ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun x := c * x
  invFun y := c⁻¹ * y
  left_inv x := by dsimp; rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]
  right_inv y := by dsimp; rw [← mul_assoc, ENNReal.mul_inv_cancel hc₀ hc_top, one_mul]
  map_rel_iff' {a b} := ⟨fun h ↦ by
    dsimp at h
    have h' := mul_le_mul_right h c⁻¹
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul, one_mul] at h',
    fun h ↦ mul_le_mul_right h c⟩

private lemma filter_map_mul_nhdsWithin_Ioi_zero {r : ℝ} (hr : 0 < r) :
    Filter.map (fun ε : ℝ ↦ r * ε) (𝓝[>] 0) = 𝓝[>] 0 := by
  have h1 : Tendsto (fun ε : ℝ ↦ r * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul r).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ mul_pos hr hε)
  have h2 : Tendsto (fun ε : ℝ ↦ r⁻¹ * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul r⁻¹).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ mul_pos (inv_pos.mpr hr) hε)
  refine le_antisymm h1 ?_
  calc
    𝓝[>] (0 : ℝ) = Filter.map (fun ε : ℝ ↦ r * (r⁻¹ * ε)) (𝓝[>] 0) := by
      have heq : (fun ε : ℝ ↦ r * (r⁻¹ * ε)) = id := funext fun ε ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, id]
      rw [heq, Filter.map_id]
    _ = Filter.map (fun ε : ℝ ↦ r * ε) (Filter.map (fun ε : ℝ ↦ r⁻¹ * ε) (𝓝[>] 0)) :=
      (Filter.map_map).symm
    _ ≤ Filter.map (fun ε : ℝ ↦ r * ε) (𝓝[>] 0) := Filter.map_mono h2

private lemma liminf_const_mul_ennreal {ι : Type*} {l : Filter ι} {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (f : ι → ℝ≥0∞) :
    Filter.liminf (fun i ↦ c * f i) l = c * Filter.liminf f l :=
  ((mulOrderIso hc₀ hc_top).liminf_apply (f := l) (u := f)).symm

private lemma limsup_const_mul_ennreal {ι : Type*} {l : Filter ι} {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (f : ι → ℝ≥0∞) :
    Filter.limsup (fun i ↦ c * f i) l = c * Filter.limsup f l :=
  ((mulOrderIso hc₀ hc_top).limsup_apply (f := l) (u := f)).symm

private lemma liminf_add_le_liminf_add_limsup {ι : Type*} {l : Filter ι}
    (f g : ι → ℝ≥0∞) :
    Filter.liminf (fun i ↦ f i + g i) l ≤ Filter.liminf f l + Filter.limsup g l := by
  by_cases hf : Filter.liminf f l = ⊤
  · simp [hf]
  by_cases hg : Filter.limsup g l = ⊤
  · simp [hg]
  have hle (k : ℕ) : Filter.liminf (fun i ↦ f i + g i) l ≤
      (Filter.liminf f l + ENNReal.ofReal (1 / ((k : ℝ) + 1))) +
        (Filter.limsup g l + ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
      (ENNReal.lt_add_right hf hpos.ne')
    have hev := Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hg hpos.ne')
    exact Filter.liminf_le_of_frequently_le' ((hfreq.and_eventually hev).mono fun _ h ↦
      add_le_add h.1.le h.2.le)
  have htend : Tendsto (fun k : ℕ ↦ (Filter.liminf f l + ENNReal.ofReal (1 / ((k : ℝ) + 1))) +
      (Filter.limsup g l + ENNReal.ofReal (1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (Filter.liminf f l + Filter.limsup g l)) := by
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using ((tendsto_const_nhds.add h0).add (tendsto_const_nhds.add h0))
  exact ge_of_tendsto htend (Eventually.of_forall hle)

private lemma limsup_add_le_limsup_add_limsup {ι : Type*} {l : Filter ι}
    (f g : ι → ℝ≥0∞) :
    Filter.limsup (fun i ↦ f i + g i) l ≤ Filter.limsup f l + Filter.limsup g l := by
  by_cases hf : Filter.limsup f l = ⊤
  · simp [hf]
  by_cases hg : Filter.limsup g l = ⊤
  · simp [hg]
  have hle (k : ℕ) : Filter.limsup (fun i ↦ f i + g i) l ≤
      (Filter.limsup f l + ENNReal.ofReal (1 / ((k : ℝ) + 1))) +
        (Filter.limsup g l + ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hev₁ := Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hf hpos.ne')
    have hev₂ := Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hg hpos.ne')
    exact Filter.limsup_le_of_le (by isBoundedDefault) (hev₁.mp (hev₂.mono fun _ h₂ h₁ ↦
      add_le_add h₁.le h₂.le))
  have htend : Tendsto (fun k : ℕ ↦ (Filter.limsup f l + ENNReal.ofReal (1 / ((k : ℝ) + 1))) +
      (Filter.limsup g l + ENNReal.ofReal (1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (Filter.limsup f l + Filter.limsup g l)) := by
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using ((tendsto_const_nhds.add h0).add (tendsto_const_nhds.add h0))
  exact ge_of_tendsto htend (Eventually.of_forall hle)

/-- Lower collar `liminf` $\liminf_{\varepsilon \to 0^+} \frac{1}{\varepsilon}\,
\mu(\{x \in U : \mathrm{dist}(x, \partial U) < \varepsilon\})$, guarded via `Metric.infEDist` so
that an empty boundary (`U = ∅` or `U = ℝ^n`) evaluates to `∞` rather than `0`. -/
noncomputable def collarLimInf (μ : Measure (Euc (Fin n))) (U : Set (Euc (Fin n))) : ℝ≥0∞ :=
  Filter.liminf
    (fun ε : ℝ ↦
      ENNReal.ofReal ε⁻¹ * μ {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal ε})
    (𝓝[>] 0)

/-- Upper collar `limsup` $\limsup_{\varepsilon \to 0^+} \frac{1}{\varepsilon}\,
\mu(\{x \in U : \mathrm{dist}(x, \partial U) < \varepsilon\})$, guarded via `Metric.infEDist`. -/
noncomputable def collarLimSup (μ : Measure (Euc (Fin n))) (U : Set (Euc (Fin n))) : ℝ≥0∞ :=
  Filter.limsup
    (fun ε : ℝ ↦
      ENNReal.ofReal ε⁻¹ * μ {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal ε})
    (𝓝[>] 0)

theorem collarLimInf_def (μ : Measure (Euc (Fin n))) (U : Set (Euc (Fin n))) :
    collarLimInf μ U = Filter.liminf (fun ε : ℝ ↦
      ENNReal.ofReal ε⁻¹ * μ {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal ε})
      (𝓝[>] 0) := (rfl)

theorem collarLimSup_def (μ : Measure (Euc (Fin n))) (U : Set (Euc (Fin n))) :
    collarLimSup μ U = Filter.limsup (fun ε : ℝ ↦
      ENNReal.ofReal ε⁻¹ * μ {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal ε})
      (𝓝[>] 0) := (rfl)

@[simp] theorem collarLimInf_empty (μ : Measure (Euc (Fin n))) : collarLimInf μ ∅ = 0 := by
  simp [collarLimInf_def]

@[simp] theorem collarLimSup_empty (μ : Measure (Euc (Fin n))) : collarLimSup μ ∅ = 0 := by
  simp [collarLimSup_def]

@[simp] theorem collarLimInf_univ (μ : Measure (Euc (Fin n))) : collarLimInf μ Set.univ = 0 := by
  simp [collarLimInf_def, ENNReal.ofReal_lt_top.not_gt]

@[simp] theorem collarLimSup_univ (μ : Measure (Euc (Fin n))) : collarLimSup μ Set.univ = 0 := by
  simp [collarLimSup_def, ENNReal.ofReal_lt_top.not_gt]

@[simp] theorem collarLimInf_zero (U : Set (Euc (Fin n))) : collarLimInf 0 U = 0 := by
  simp [collarLimInf_def]

@[simp] theorem collarLimSup_zero (U : Set (Euc (Fin n))) : collarLimSup 0 U = 0 := by
  simp [collarLimSup_def]

/-- `collarLimInf μ U` is bounded above by `collarLimSup μ U`. -/
theorem collarLimInf_le_collarLimSup (μ : Measure (Euc (Fin n))) (U : Set (Euc (Fin n))) :
    collarLimInf μ U ≤ collarLimSup μ U :=
  Filter.liminf_le_limsup

/-- When `frontier U` is nonempty, `collarLimInf μ U` coincides with the real `frontierDist`
formulation. -/
theorem collarLimInf_eq_liminf_frontierDist (μ : Measure (Euc (Fin n)))
    {U : Set (Euc (Fin n))} (hfr : (frontier U).Nonempty) :
    collarLimInf μ U = Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ {x ∈ U | frontierDist U x < ε}) (𝓝[>] 0) := by
  rw [collarLimInf_def]
  refine Filter.liminf_congr (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
  congr 2; ext x; simp only [Set.mem_sep_iff, frontierDist_def, Metric.infDist]
  rw [ENNReal.lt_ofReal_iff_toReal_lt (Metric.infEDist_ne_top hfr)]

/-- When `frontier U` is nonempty, `collarLimSup μ U` coincides with the real `frontierDist`
formulation. -/
theorem collarLimSup_eq_limsup_frontierDist (μ : Measure (Euc (Fin n)))
    {U : Set (Euc (Fin n))} (hfr : (frontier U).Nonempty) :
    collarLimSup μ U = Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ {x ∈ U | frontierDist U x < ε}) (𝓝[>] 0) := by
  rw [collarLimSup_def]
  refine Filter.limsup_congr (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
  congr 2; ext x; simp only [Set.mem_sep_iff, frontierDist_def, Metric.infDist]
  rw [ENNReal.lt_ofReal_iff_toReal_lt (Metric.infEDist_ne_top hfr)]

/-- If `U ⊆ Ω`, restricting `μ` to `Ω` leaves `collarLimInf` unchanged. -/
theorem collarLimInf_restrict_eq_self {Ω U : Set (Euc (Fin n))} (μ : Measure (Euc (Fin n)))
    (hUΩ : U ⊆ Ω) : collarLimInf (μ.restrict Ω) U = collarLimInf μ U := by
  simp only [collarLimInf_def]
  congr 1; ext ε; congr 1
  exact Measure.restrict_eq_self μ ((Set.sep_subset _ _).trans hUΩ)

/-- If `U ⊆ Ω`, restricting `μ` to `Ω` leaves `collarLimSup` unchanged. -/
theorem collarLimSup_restrict_eq_self {Ω U : Set (Euc (Fin n))} (μ : Measure (Euc (Fin n)))
    (hUΩ : U ⊆ Ω) : collarLimSup (μ.restrict Ω) U = collarLimSup μ U := by
  simp only [collarLimSup_def]
  congr 1; ext ε; congr 1
  exact Measure.restrict_eq_self μ ((Set.sep_subset _ _).trans hUΩ)

/-- Points of `U` at extended distance strictly less than `ε` from `frontier U` lie outside
`closure (parallelSet U ε)`. -/
theorem setOf_infEDist_lt_subset_sdiff_closure_parallelSet (U : Set (Euc (Fin n)))
    {ε : ℝ} (hε : 0 < ε) :
    {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal ε} ⊆
      U \ closure (parallelSet U ε) := by
  have hcl : closure (parallelSet U ε) ⊆
      {y : Euc (Fin n) | ENNReal.ofReal ε ≤ Metric.infEDist y (frontier U)} := by
    refine closure_minimal ?_ (isClosed_Ici.preimage Metric.continuous_infEDist)
    rw [parallelSet_of_pos U hε]; exact fun _ hy ↦ hy.2.le
  exact fun x hx ↦ ⟨hx.1, fun hxcl ↦ hx.2.not_ge (hcl hxcl)⟩

/-- For `ε > 0`, the unclosed collar `U \ parallelSet U ε` consists of points in `U` at extended
distance at most `ε` from `frontier U`. -/
theorem sdiff_parallelSet_eq_setOf_infEDist_le (U : Set (Euc (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    U \ parallelSet U ε = {x ∈ U | Metric.infEDist x (frontier U) ≤ ENNReal.ofReal ε} := by
  ext x; rw [parallelSet_of_pos U hε]; simp [not_lt]

private lemma liminf_limsup_sdiff_parallelSet_le (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) :
    Filter.liminf (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (U \ parallelSet U ε)) (𝓝[>] 0) ≤
      collarLimInf μ U ∧
    Filter.limsup (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (U \ parallelSet U ε)) (𝓝[>] 0) ≤
      collarLimSup μ U := by
  let fA : ℝ → ℝ≥0∞ := fun ε ↦
    ENNReal.ofReal ε⁻¹ * μ {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal ε}
  let fC : ℝ → ℝ≥0∞ := fun ε ↦ ENNReal.ofReal ε⁻¹ * μ (U \ parallelSet U ε)
  have hscale {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
      Filter.liminf fC (𝓝[>] 0) ≤ ENNReal.ofReal r⁻¹ * Filter.liminf fA (𝓝[>] 0) ∧
      Filter.limsup fC (𝓝[>] 0) ≤ ENNReal.ofReal r⁻¹ * Filter.limsup fA (𝓝[>] 0) := by
    have hc₀ : ENNReal.ofReal r⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr₀)).ne'
    have hle_ev : (fun ε ↦ fC (r * ε)) ≤ᶠ[𝓝[>] 0] fun ε ↦ ENNReal.ofReal r⁻¹ * fA ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hrε : 0 < r * ε := mul_pos hr₀ hε
      have hlt_ε : r * ε < ε := mul_lt_of_lt_one_left hε hr₁
      have hsub : U \ parallelSet U (r * ε) ⊆
          {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal ε} := by
        rw [sdiff_parallelSet_eq_setOf_infEDist_le U hrε]
        exact fun x hx ↦ ⟨hx.1, hx.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt_ε)⟩
      dsimp only [fC, fA]
      rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hr₀.le), mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (measure_mono hsub) _) _
    have hmap := filter_map_mul_nhdsWithin_Ioi_zero hr₀
    have hliminf_eq : Filter.liminf fC (𝓝[>] 0) = Filter.liminf (fun ε ↦ fC (r * ε)) (𝓝[>] 0) := by
      conv_lhs => rw [← hmap]
      rfl
    have hlimsup_eq : Filter.limsup fC (𝓝[>] 0) = Filter.limsup (fun ε ↦ fC (r * ε)) (𝓝[>] 0) := by
      conv_lhs => rw [← hmap]
      rfl
    exact ⟨hliminf_eq.trans_le ((Filter.liminf_le_liminf hle_ev).trans_eq
        (liminf_const_mul_ennreal hc₀ ENNReal.ofReal_ne_top fA)),
      hlimsup_eq.trans_le ((Filter.limsup_le_limsup hle_ev).trans_eq
        (limsup_const_mul_ennreal hc₀ ENNReal.ofReal_ne_top fA))⟩
  have pass_limit {X Y : ℝ≥0∞} (h : ∀ r ∈ Ioo (0 : ℝ) 1, X ≤ ENNReal.ofReal r⁻¹ * Y) : X ≤ Y := by
    by_cases hY : Y = ⊤
    · simp [hY]
    have hseq (k : ℕ) : X ≤ ENNReal.ofReal ((((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹) * Y :=
      h (((k : ℝ) + 1) / ((k : ℝ) + 2))
        ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have htend_r : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹) atTop (𝓝 1) := by
      have heq : (fun k : ℕ ↦ (((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹) =
          fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1) := funext fun k ↦ by
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [heq]
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹) * Y)
        atTop (𝓝 Y) := by
      simpa [Function.comp_def] using ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto 1).comp htend_r) (Or.inr hY)
    exact ge_of_tendsto htend (Eventually.of_forall hseq)
  exact ⟨pass_limit fun r hr ↦ (hscale hr.1 hr.2).1, pass_limit fun r hr ↦ (hscale hr.1 hr.2).2⟩

/-- **Three-way collar `liminf` equivalence with `U \ closure (U^ε)`**. -/
theorem collarLimInf_eq_liminf_sdiff_closure_parallelSet (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) :
    collarLimInf μ U = Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (U \ closure (parallelSet U ε))) (𝓝[>] 0) := by
  refine le_antisymm (Filter.liminf_le_liminf ?_) ((Filter.liminf_le_liminf ?_).trans
    (liminf_limsup_sdiff_parallelSet_le μ U).1)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_le_mul_right
      (measure_mono (setOf_infEDist_lt_subset_sdiff_closure_parallelSet U hε)) _
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact mul_le_mul_right (measure_mono (Set.sdiff_subset_sdiff_right subset_closure)) _

/-- **Three-way collar `liminf` equivalence with `U \ U^ε`**. -/
theorem collarLimInf_eq_liminf_sdiff_parallelSet (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) :
    collarLimInf μ U = Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (U \ parallelSet U ε)) (𝓝[>] 0) := by
  refine le_antisymm ?_ (liminf_limsup_sdiff_parallelSet_le μ U).1
  rw [collarLimInf_eq_liminf_sdiff_closure_parallelSet]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  exact mul_le_mul_right (measure_mono (Set.sdiff_subset_sdiff_right subset_closure)) _

/-- **Three-way collar `limsup` equivalence with `U \ closure (U^ε)`**. -/
theorem collarLimSup_eq_limsup_sdiff_closure_parallelSet (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) :
    collarLimSup μ U = Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (U \ closure (parallelSet U ε))) (𝓝[>] 0) := by
  refine le_antisymm (Filter.limsup_le_limsup ?_) ((Filter.limsup_le_limsup ?_).trans
    (liminf_limsup_sdiff_parallelSet_le μ U).2)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_le_mul_right
      (measure_mono (setOf_infEDist_lt_subset_sdiff_closure_parallelSet U hε)) _
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact mul_le_mul_right (measure_mono (Set.sdiff_subset_sdiff_right subset_closure)) _

/-- **Three-way collar `limsup` equivalence with `U \ U^ε`**. -/
theorem collarLimSup_eq_limsup_sdiff_parallelSet (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) :
    collarLimSup μ U = Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * μ (U \ parallelSet U ε)) (𝓝[>] 0) := by
  refine le_antisymm ?_ (liminf_limsup_sdiff_parallelSet_le μ U).2
  rw [collarLimSup_eq_limsup_sdiff_closure_parallelSet]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  exact mul_le_mul_right (measure_mono (Set.sdiff_subset_sdiff_right subset_closure)) _

/-- Difference-of-measures formulation of `collarLimInf` for open `U` with `μ U ≠ ⊤`. -/
theorem collarLimInf_eq_liminf_measure_sub_closure_parallelSet {μ : Measure (Euc (Fin n))}
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hfin : μ U ≠ ⊤) :
    collarLimInf μ U = Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * (μ U - μ (closure (parallelSet U ε)))) (𝓝[>] 0) ∧
    collarLimInf μ U = Filter.liminf
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * (μ U - μ (parallelSet U ε))) (𝓝[>] 0) := by
  constructor
  · rw [collarLimInf_eq_liminf_sdiff_closure_parallelSet]
    refine Filter.liminf_congr (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    have hsub := closure_parallelSet_subset hU hε
    rw [measure_sdiff hsub isClosed_closure.nullMeasurableSet ((measure_mono hsub).trans_lt
      hfin.lt_top).ne]
  · rw [collarLimInf_eq_liminf_sdiff_parallelSet]
    refine Filter.liminf_congr (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    have hsub := parallelSet_subset_self U hε.le
    rw [measure_sdiff hsub (isOpen_parallelSet hU ε).nullMeasurableSet
      ((measure_mono hsub).trans_lt hfin.lt_top).ne]

/-- Difference-of-measures formulation of `collarLimSup` for open `U` with `μ U ≠ ⊤`. -/
theorem collarLimSup_eq_limsup_measure_sub_closure_parallelSet {μ : Measure (Euc (Fin n))}
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hfin : μ U ≠ ⊤) :
    collarLimSup μ U = Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * (μ U - μ (closure (parallelSet U ε)))) (𝓝[>] 0) ∧
    collarLimSup μ U = Filter.limsup
      (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * (μ U - μ (parallelSet U ε))) (𝓝[>] 0) := by
  constructor
  · rw [collarLimSup_eq_limsup_sdiff_closure_parallelSet]
    refine Filter.limsup_congr (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    have hsub := closure_parallelSet_subset hU hε
    rw [measure_sdiff hsub isClosed_closure.nullMeasurableSet ((measure_mono hsub).trans_lt
      hfin.lt_top).ne]
  · rw [collarLimSup_eq_limsup_sdiff_parallelSet]
    refine Filter.limsup_congr (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    have hsub := parallelSet_subset_self U hε.le
    rw [measure_sdiff hsub (isOpen_parallelSet hU ε).nullMeasurableSet
      ((measure_mono hsub).trans_lt hfin.lt_top).ne]

/-- Monotonicity of `collarLimInf` with respect to the measure `μ`. -/
theorem collarLimInf_mono {μ₁ μ₂ : Measure (Euc (Fin n))} (hμ : μ₁ ≤ μ₂)
    (U : Set (Euc (Fin n))) : collarLimInf μ₁ U ≤ collarLimInf μ₂ U :=
  Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ mul_le_mul_right (hμ _) _)

/-- Monotonicity of `collarLimSup` with respect to the measure `μ`. -/
theorem collarLimSup_mono {μ₁ μ₂ : Measure (Euc (Fin n))} (hμ : μ₁ ≤ μ₂)
    (U : Set (Euc (Fin n))) : collarLimSup μ₁ U ≤ collarLimSup μ₂ U :=
  Filter.limsup_le_limsup (Eventually.of_forall fun _ ↦ mul_le_mul_right (hμ _) _)

/-- Positive-scalar scaling of `collarLimInf` for `c : ℝ≥0∞` with `c ≠ 0` and `c ≠ ⊤`. -/
theorem collarLimInf_smul {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤)
    (μ : Measure (Euc (Fin n))) (U : Set (Euc (Fin n))) :
    collarLimInf (c • μ) U = c * collarLimInf μ U := by
  rw [collarLimInf_def, collarLimInf_def, ← liminf_const_mul_ennreal hc₀ hc_top]
  exact Filter.liminf_congr (Eventually.of_forall fun _ ↦ by simp [mul_left_comm])

/-- Positive-scalar scaling of `collarLimSup` for `c : ℝ≥0∞` with `c ≠ 0` and `c ≠ ⊤`. -/
theorem collarLimSup_smul {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤)
    (μ : Measure (Euc (Fin n))) (U : Set (Euc (Fin n))) :
    collarLimSup (c • μ) U = c * collarLimSup μ U := by
  rw [collarLimSup_def, collarLimSup_def, ← limsup_const_mul_ennreal hc₀ hc_top]
  exact Filter.limsup_congr (Eventually.of_forall fun _ ↦ by simp [mul_left_comm])

/-- The adapted open-set class $\mathcal{O}_\mu$ of open sets $U \Subset \Omega$ with finite lower
collar limit. -/
def adaptedOpenClass (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    Set (Set (Euc (Fin n))) :=
  {U | IsOpen U ∧ IsCompactlyContained U Ω ∧ collarLimInf μ U < ⊤}

/-- The strong adapted open-set class $\widetilde{\mathcal{O}}_\mu$ of open sets $U \Subset \Omega$
with finite upper collar limit. -/
def strongAdaptedOpenClass (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    Set (Set (Euc (Fin n))) :=
  {U | IsOpen U ∧ IsCompactlyContained U Ω ∧ collarLimSup μ U < ⊤}

/-- Global adapted open-set class on `ℝ^n` obtained by extending `μ ↾ Ω` by zero outside `Ω`. -/
def globalAdaptedOpenClass (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    Set (Set (Euc (Fin n))) :=
  {U | IsOpen U ∧ collarLimInf (μ.restrict Ω) U < ⊤}

/-- Global strong adapted open-set class on `ℝ^n` obtained by extending `μ ↾ Ω` by zero outside
`Ω`. -/
def globalStrongAdaptedOpenClass (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    Set (Set (Euc (Fin n))) :=
  {U | IsOpen U ∧ collarLimSup (μ.restrict Ω) U < ⊤}

theorem adaptedOpenClass_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    adaptedOpenClass Ω μ = {U | IsOpen U ∧ IsCompactlyContained U Ω ∧ collarLimInf μ U < ⊤} :=
  (rfl)

theorem strongAdaptedOpenClass_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    strongAdaptedOpenClass Ω μ =
      {U | IsOpen U ∧ IsCompactlyContained U Ω ∧ collarLimSup μ U < ⊤} := (rfl)

theorem globalAdaptedOpenClass_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    globalAdaptedOpenClass Ω μ = {U | IsOpen U ∧ collarLimInf (μ.restrict Ω) U < ⊤} := (rfl)

theorem globalStrongAdaptedOpenClass_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    globalStrongAdaptedOpenClass Ω μ = {U | IsOpen U ∧ collarLimSup (μ.restrict Ω) U < ⊤} := (rfl)

@[grind =] theorem mem_adaptedOpenClass {Ω U : Set (Euc (Fin n))} {μ : Measure (Euc (Fin n))} :
    U ∈ adaptedOpenClass Ω μ ↔ IsOpen U ∧ IsCompactlyContained U Ω ∧ collarLimInf μ U < ⊤ :=
  Iff.rfl

@[grind =] theorem mem_strongAdaptedOpenClass {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ strongAdaptedOpenClass Ω μ ↔ IsOpen U ∧ IsCompactlyContained U Ω ∧ collarLimSup μ U < ⊤ :=
  Iff.rfl

@[grind =] theorem mem_globalAdaptedOpenClass {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ globalAdaptedOpenClass Ω μ ↔ IsOpen U ∧ collarLimInf (μ.restrict Ω) U < ⊤ := Iff.rfl

@[grind =] theorem mem_globalStrongAdaptedOpenClass {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ globalStrongAdaptedOpenClass Ω μ ↔ IsOpen U ∧ collarLimSup (μ.restrict Ω) U < ⊤ := Iff.rfl

/-- `U ∈ adaptedOpenClass Ω μ` iff `U` is compactly contained in `Ω` and belongs to
`globalAdaptedOpenClass Ω μ`. -/
@[simp] theorem mem_adaptedOpenClass_iff_global {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ adaptedOpenClass Ω μ ↔ IsCompactlyContained U Ω ∧ U ∈ globalAdaptedOpenClass Ω μ := by
  rw [mem_adaptedOpenClass, mem_globalAdaptedOpenClass]
  refine ⟨fun ⟨hU, hUΩ, hlim⟩ ↦ ⟨hUΩ, hU, by rwa [collarLimInf_restrict_eq_self μ hUΩ.subset]⟩,
    fun ⟨hUΩ, hU, hlim⟩ ↦ ⟨hU, hUΩ, by rwa [collarLimInf_restrict_eq_self μ hUΩ.subset] at hlim⟩⟩

/-- `U ∈ strongAdaptedOpenClass Ω μ` iff `U` is compactly contained in `Ω` and belongs to
`globalStrongAdaptedOpenClass Ω μ`. -/
@[simp] theorem mem_strongAdaptedOpenClass_iff_global {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ strongAdaptedOpenClass Ω μ ↔
      IsCompactlyContained U Ω ∧ U ∈ globalStrongAdaptedOpenClass Ω μ := by
  rw [mem_strongAdaptedOpenClass, mem_globalStrongAdaptedOpenClass]
  refine ⟨fun ⟨hU, hUΩ, hlim⟩ ↦ ⟨hUΩ, hU, by rwa [collarLimSup_restrict_eq_self μ hUΩ.subset]⟩,
    fun ⟨hUΩ, hU, hlim⟩ ↦ ⟨hU, hUΩ, by rwa [collarLimSup_restrict_eq_self μ hUΩ.subset] at hlim⟩⟩

@[simp] theorem empty_mem_globalAdaptedOpenClass (Ω : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) : ∅ ∈ globalAdaptedOpenClass Ω μ := by
  simp [mem_globalAdaptedOpenClass]

@[simp] theorem empty_mem_globalStrongAdaptedOpenClass (Ω : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) : ∅ ∈ globalStrongAdaptedOpenClass Ω μ := by
  simp [mem_globalStrongAdaptedOpenClass]

@[simp] theorem univ_mem_globalAdaptedOpenClass (Ω : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) : Set.univ ∈ globalAdaptedOpenClass Ω μ := by
  simp [mem_globalAdaptedOpenClass]

@[simp] theorem univ_mem_globalStrongAdaptedOpenClass (Ω : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) : Set.univ ∈ globalStrongAdaptedOpenClass Ω μ := by
  simp [mem_globalStrongAdaptedOpenClass]

/-- Every set in `globalStrongAdaptedOpenClass Ω μ` belongs to `globalAdaptedOpenClass Ω μ`. -/
theorem globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass (Ω : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) :
    globalStrongAdaptedOpenClass Ω μ ⊆ globalAdaptedOpenClass Ω μ :=
  fun U hU ↦ ⟨hU.1, (collarLimInf_le_collarLimSup _ U).trans_lt hU.2⟩

/-- Every set in `strongAdaptedOpenClass Ω μ` belongs to `adaptedOpenClass Ω μ`. -/
theorem strongAdaptedOpenClass_subset_adaptedOpenClass (Ω : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) :
    strongAdaptedOpenClass Ω μ ⊆ adaptedOpenClass Ω μ :=
  fun U hU ↦ ⟨hU.1, hU.2.1, (collarLimInf_le_collarLimSup _ U).trans_lt hU.2.2⟩

/-- Antitonicity of `globalAdaptedOpenClass Ω μ` in the measure `μ`. -/
theorem globalAdaptedOpenClass_antitone (Ω : Set (Euc (Fin n)))
    {μ₁ μ₂ : Measure (Euc (Fin n))} (hμ : μ₁ ≤ μ₂) :
    globalAdaptedOpenClass Ω μ₂ ⊆ globalAdaptedOpenClass Ω μ₁ :=
  fun U hU ↦ ⟨hU.1, (collarLimInf_mono (Measure.restrict_mono subset_rfl hμ) U).trans_lt hU.2⟩

/-- Antitonicity of `globalStrongAdaptedOpenClass Ω μ` in the measure `μ`. -/
theorem globalStrongAdaptedOpenClass_antitone (Ω : Set (Euc (Fin n)))
    {μ₁ μ₂ : Measure (Euc (Fin n))} (hμ : μ₁ ≤ μ₂) :
    globalStrongAdaptedOpenClass Ω μ₂ ⊆ globalStrongAdaptedOpenClass Ω μ₁ :=
  fun U hU ↦ ⟨hU.1, (collarLimSup_mono (Measure.restrict_mono subset_rfl hμ) U).trans_lt hU.2⟩

/-- Antitonicity of `adaptedOpenClass Ω μ` in the measure `μ`. -/
theorem adaptedOpenClass_antitone (Ω : Set (Euc (Fin n)))
    {μ₁ μ₂ : Measure (Euc (Fin n))} (hμ : μ₁ ≤ μ₂) :
    adaptedOpenClass Ω μ₂ ⊆ adaptedOpenClass Ω μ₁ :=
  fun _ hU ↦ ⟨hU.1, hU.2.1, (collarLimInf_mono hμ _).trans_lt hU.2.2⟩

/-- Antitonicity of `strongAdaptedOpenClass Ω μ` in the measure `μ`. -/
theorem strongAdaptedOpenClass_antitone (Ω : Set (Euc (Fin n)))
    {μ₁ μ₂ : Measure (Euc (Fin n))} (hμ : μ₁ ≤ μ₂) :
    strongAdaptedOpenClass Ω μ₂ ⊆ strongAdaptedOpenClass Ω μ₁ :=
  fun _ hU ↦ ⟨hU.1, hU.2.1, (collarLimSup_mono hμ _).trans_lt hU.2.2⟩

/-- Invariance of `globalAdaptedOpenClass` under finite nonzero `ℝ≥0∞`-scalar multiplication. -/
theorem globalAdaptedOpenClass_smul (Ω : Set (Euc (Fin n))) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (μ : Measure (Euc (Fin n))) :
    globalAdaptedOpenClass Ω (c • μ) = globalAdaptedOpenClass Ω μ := by
  ext U
  rw [mem_globalAdaptedOpenClass, mem_globalAdaptedOpenClass, Measure.restrict_smul,
    collarLimInf_smul hc₀ hc_top]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc₀] at h; exact lt_irrefl _ h,
    fun h ↦ ENNReal.mul_lt_top hc_top.lt_top h⟩

/-- Invariance of `globalStrongAdaptedOpenClass` under finite nonzero `ℝ≥0∞`-scalar
multiplication. -/
theorem globalStrongAdaptedOpenClass_smul (Ω : Set (Euc (Fin n))) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (μ : Measure (Euc (Fin n))) :
    globalStrongAdaptedOpenClass Ω (c • μ) = globalStrongAdaptedOpenClass Ω μ := by
  ext U
  rw [mem_globalStrongAdaptedOpenClass, mem_globalStrongAdaptedOpenClass, Measure.restrict_smul,
    collarLimSup_smul hc₀ hc_top]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc₀] at h; exact lt_irrefl _ h,
    fun h ↦ ENNReal.mul_lt_top hc_top.lt_top h⟩

/-- Invariance of `adaptedOpenClass` under finite nonzero `ℝ≥0∞`-scalar multiplication. -/
theorem adaptedOpenClass_smul (Ω : Set (Euc (Fin n))) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (μ : Measure (Euc (Fin n))) :
    adaptedOpenClass Ω (c • μ) = adaptedOpenClass Ω μ := by
  ext U; simp [globalAdaptedOpenClass_smul Ω hc₀ hc_top μ]

/-- Invariance of `strongAdaptedOpenClass` under finite nonzero `ℝ≥0∞`-scalar multiplication. -/
theorem strongAdaptedOpenClass_smul (Ω : Set (Euc (Fin n))) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (μ : Measure (Euc (Fin n))) :
    strongAdaptedOpenClass Ω (c • μ) = strongAdaptedOpenClass Ω μ := by
  ext U; simp [globalStrongAdaptedOpenClass_smul Ω hc₀ hc_top μ]

/-- Invariance of `adaptedOpenClass` under positive real scaling `ENNReal.ofReal c • μ`. -/
theorem adaptedOpenClass_smul_ofReal (Ω : Set (Euc (Fin n))) {c : ℝ} (hc : 0 < c)
    (μ : Measure (Euc (Fin n))) :
    adaptedOpenClass Ω (ENNReal.ofReal c • μ) = adaptedOpenClass Ω μ :=
  adaptedOpenClass_smul Ω (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top μ

/-- Invariance of `strongAdaptedOpenClass` under positive real scaling `ENNReal.ofReal c • μ`. -/
theorem strongAdaptedOpenClass_smul_ofReal (Ω : Set (Euc (Fin n))) {c : ℝ} (hc : 0 < c)
    (μ : Measure (Euc (Fin n))) :
    strongAdaptedOpenClass Ω (ENNReal.ofReal c • μ) = strongAdaptedOpenClass Ω μ :=
  strongAdaptedOpenClass_smul Ω (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top μ

/-! ### 2. Intersection and union closure of adapted open-set classes -/

private lemma setOf_infEDist_lt_inter_subset {U₁ U₂ : Set (Euc (Fin n))}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (ε : ℝ) :
    {x ∈ U₁ ∩ U₂ | Metric.infEDist x (frontier (U₁ ∩ U₂)) < ENNReal.ofReal ε} ⊆
      {x ∈ U₁ | Metric.infEDist x (frontier U₁) < ENNReal.ofReal ε} ∪
        {x ∈ U₂ | Metric.infEDist x (frontier U₂) < ENNReal.ofReal ε} := by
  rintro x ⟨⟨hx₁, hx₂⟩, hlt⟩
  rw [infEDist_frontier_eq_infEDist_compl (hU₁.inter hU₂) ⟨hx₁, hx₂⟩, Set.compl_inter,
    Metric.infEDist_union, ← infEDist_frontier_eq_infEDist_compl hU₁ hx₁,
    ← infEDist_frontier_eq_infEDist_compl hU₂ hx₂, min_lt_iff] at hlt
  exact hlt.imp (fun h ↦ ⟨hx₁, h⟩) (fun h ↦ ⟨hx₂, h⟩)

private lemma setOf_infEDist_lt_union_subset {U₁ U₂ : Set (Euc (Fin n))}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (ε : ℝ) :
    {x ∈ U₁ ∪ U₂ | Metric.infEDist x (frontier (U₁ ∪ U₂)) < ENNReal.ofReal ε} ⊆
      {x ∈ U₁ | Metric.infEDist x (frontier U₁) < ENNReal.ofReal ε} ∪
        {x ∈ U₂ | Metric.infEDist x (frontier U₂) < ENNReal.ofReal ε} := by
  rintro x ⟨hx, hlt⟩
  rw [infEDist_frontier_eq_infEDist_compl (hU₁.union hU₂) hx, Set.compl_union] at hlt
  rcases hx with hx₁ | hx₂
  · left; refine ⟨hx₁, ?_⟩
    rw [infEDist_frontier_eq_infEDist_compl hU₁ hx₁]
    exact (Metric.infEDist_anti Set.inter_subset_left).trans_lt hlt
  · right; refine ⟨hx₂, ?_⟩
    rw [infEDist_frontier_eq_infEDist_compl hU₂ hx₂]
    exact (Metric.infEDist_anti Set.inter_subset_right).trans_lt hlt

/-- **Intersection bound on collar `liminf`/`limsup`** for open sets `U₁` and `U₂`. -/
theorem collarLimInf_inter_le (μ : Measure (Euc (Fin n))) {U₁ U₂ : Set (Euc (Fin n))}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) :
    collarLimInf μ (U₁ ∩ U₂) ≤ collarLimInf μ U₁ + collarLimSup μ U₂ ∧
    collarLimSup μ (U₁ ∩ U₂) ≤ collarLimSup μ U₁ + collarLimSup μ U₂ := by
  have hle : ∀ ε : ℝ,
      ENNReal.ofReal ε⁻¹ * μ {x ∈ U₁ ∩ U₂ |
        Metric.infEDist x (frontier (U₁ ∩ U₂)) < ENNReal.ofReal ε} ≤
      ENNReal.ofReal ε⁻¹ * μ {x ∈ U₁ | Metric.infEDist x (frontier U₁) < ENNReal.ofReal ε} +
        ENNReal.ofReal ε⁻¹ * μ {x ∈ U₂ | Metric.infEDist x (frontier U₂) < ENNReal.ofReal ε} :=
    fun ε ↦ by
      rw [← left_distrib]
      exact mul_le_mul_right
        ((measure_mono (setOf_infEDist_lt_inter_subset hU₁ hU₂ ε)).trans (measure_union_le _ _)) _
  exact ⟨(Filter.liminf_le_liminf (Eventually.of_forall hle)).trans
      (liminf_add_le_liminf_add_limsup _ _),
    (Filter.limsup_le_limsup (Eventually.of_forall hle)).trans
      (limsup_add_le_limsup_add_limsup _ _)⟩

/-- **Union bound on collar `liminf`/`limsup`** for open sets `U₁` and `U₂`. -/
theorem collarLimInf_union_le (μ : Measure (Euc (Fin n))) {U₁ U₂ : Set (Euc (Fin n))}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) :
    collarLimInf μ (U₁ ∪ U₂) ≤ collarLimInf μ U₁ + collarLimSup μ U₂ ∧
    collarLimSup μ (U₁ ∪ U₂) ≤ collarLimSup μ U₁ + collarLimSup μ U₂ := by
  have hle : ∀ ε : ℝ,
      ENNReal.ofReal ε⁻¹ * μ {x ∈ U₁ ∪ U₂ |
        Metric.infEDist x (frontier (U₁ ∪ U₂)) < ENNReal.ofReal ε} ≤
      ENNReal.ofReal ε⁻¹ * μ {x ∈ U₁ | Metric.infEDist x (frontier U₁) < ENNReal.ofReal ε} +
        ENNReal.ofReal ε⁻¹ * μ {x ∈ U₂ | Metric.infEDist x (frontier U₂) < ENNReal.ofReal ε} :=
    fun ε ↦ by
      rw [← left_distrib]
      exact mul_le_mul_right
        ((measure_mono (setOf_infEDist_lt_union_subset hU₁ hU₂ ε)).trans (measure_union_le _ _)) _
  exact ⟨(Filter.liminf_le_liminf (Eventually.of_forall hle)).trans
      (liminf_add_le_liminf_add_limsup _ _),
    (Filter.limsup_le_limsup (Eventually.of_forall hle)).trans
      (limsup_add_le_limsup_add_limsup _ _)⟩

/-- If `U₁ ∈ globalAdaptedOpenClass Ω μ` and `U₂ ∈ globalStrongAdaptedOpenClass Ω μ`, then
`U₁ ∩ U₂ ∈ globalAdaptedOpenClass Ω μ`. -/
theorem inter_mem_globalAdaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ globalAdaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ globalStrongAdaptedOpenClass Ω μ) :
    U₁ ∩ U₂ ∈ globalAdaptedOpenClass Ω μ :=
  ⟨h₁.1.inter h₂.1,
    (collarLimInf_inter_le (μ.restrict Ω) h₁.1 h₂.1).1.trans_lt
      (ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩)⟩

/-- If `U₁ ∈ globalAdaptedOpenClass Ω μ` and `U₂ ∈ globalStrongAdaptedOpenClass Ω μ`, then
`U₁ ∪ U₂ ∈ globalAdaptedOpenClass Ω μ`. -/
theorem union_mem_globalAdaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ globalAdaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ globalStrongAdaptedOpenClass Ω μ) :
    U₁ ∪ U₂ ∈ globalAdaptedOpenClass Ω μ :=
  ⟨h₁.1.union h₂.1,
    (collarLimInf_union_le (μ.restrict Ω) h₁.1 h₂.1).1.trans_lt
      (ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩)⟩

/-- `globalStrongAdaptedOpenClass Ω μ` is closed under binary intersections. -/
theorem inter_mem_globalStrongAdaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ globalStrongAdaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ globalStrongAdaptedOpenClass Ω μ) :
    U₁ ∩ U₂ ∈ globalStrongAdaptedOpenClass Ω μ :=
  ⟨h₁.1.inter h₂.1,
    (collarLimInf_inter_le (μ.restrict Ω) h₁.1 h₂.1).2.trans_lt
      (ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩)⟩

/-- `globalStrongAdaptedOpenClass Ω μ` is closed under binary unions. -/
theorem union_mem_globalStrongAdaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ globalStrongAdaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ globalStrongAdaptedOpenClass Ω μ) :
    U₁ ∪ U₂ ∈ globalStrongAdaptedOpenClass Ω μ :=
  ⟨h₁.1.union h₂.1,
    (collarLimInf_union_le (μ.restrict Ω) h₁.1 h₂.1).2.trans_lt
      (ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩)⟩

/-- If `U₁ ∈ adaptedOpenClass Ω μ` and `U₂ ∈ strongAdaptedOpenClass Ω μ`, then
`U₁ ∩ U₂ ∈ adaptedOpenClass Ω μ`. -/
theorem inter_mem_adaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ adaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ strongAdaptedOpenClass Ω μ) :
    U₁ ∩ U₂ ∈ adaptedOpenClass Ω μ := by
  rw [mem_adaptedOpenClass_iff_global] at h₁ ⊢
  rw [mem_strongAdaptedOpenClass_iff_global] at h₂
  exact ⟨h₁.1.mono_left Set.inter_subset_left, inter_mem_globalAdaptedOpenClass h₁.2 h₂.2⟩

/-- If `U₁ ∈ adaptedOpenClass Ω μ` and `U₂ ∈ strongAdaptedOpenClass Ω μ`, then
`U₁ ∪ U₂ ∈ adaptedOpenClass Ω μ`. -/
theorem union_mem_adaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ adaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ strongAdaptedOpenClass Ω μ) :
    U₁ ∪ U₂ ∈ adaptedOpenClass Ω μ := by
  rw [mem_adaptedOpenClass_iff_global] at h₁ ⊢
  rw [mem_strongAdaptedOpenClass_iff_global] at h₂
  exact ⟨h₁.1.union h₂.1, union_mem_globalAdaptedOpenClass h₁.2 h₂.2⟩

/-- `strongAdaptedOpenClass Ω μ` is closed under binary intersections. -/
theorem inter_mem_strongAdaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ strongAdaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ strongAdaptedOpenClass Ω μ) :
    U₁ ∩ U₂ ∈ strongAdaptedOpenClass Ω μ := by
  rw [mem_strongAdaptedOpenClass_iff_global] at h₁ h₂ ⊢
  exact ⟨h₁.1.mono_left Set.inter_subset_left, inter_mem_globalStrongAdaptedOpenClass h₁.2 h₂.2⟩

/-- `strongAdaptedOpenClass Ω μ` is closed under binary unions. -/
theorem union_mem_strongAdaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ strongAdaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ strongAdaptedOpenClass Ω μ) :
    U₁ ∪ U₂ ∈ strongAdaptedOpenClass Ω μ := by
  rw [mem_strongAdaptedOpenClass_iff_global] at h₁ h₂ ⊢
  exact ⟨h₁.1.union h₂.1, union_mem_globalStrongAdaptedOpenClass h₁.2 h₂.2⟩

end AdaptedOpenClasses

/-! ### 3. Weak-* convergence on `Ω`, sequential compactness, and collar weak-* limits -/

section WeakStarAndCollarLimits

variable {n : ℕ}

/-- Weak-* convergence on `Ω` of nonnegative Borel measures `(μs i)` along a filter `l` to a finite
measure `ν` concentrated on `Ω`, tested against continuous compactly supported functions supported
in `Ω`. -/
def TendstoWeakStarOn {ι : Type*} (Ω : Set (Euc (Fin n))) (l : Filter ι)
    (μs : ι → Measure (Euc (Fin n))) (ν : Measure (Euc (Fin n))) : Prop :=
  IsMeasureConcentratedOn ν Ω ∧ IsFiniteMeasure ν ∧
    ∀ φ : Euc (Fin n) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun i ↦ ∫ x, φ x ∂(μs i)) l (𝓝 (∫ x, φ x ∂ν))

theorem tendstoWeakStarOn_def {ι : Type*} (Ω : Set (Euc (Fin n))) (l : Filter ι)
    (μs : ι → Measure (Euc (Fin n))) (ν : Measure (Euc (Fin n))) :
    TendstoWeakStarOn Ω l μs ν = (IsMeasureConcentratedOn ν Ω ∧ IsFiniteMeasure ν ∧
      ∀ φ : Euc (Fin n) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        Tendsto (fun i ↦ ∫ x, φ x ∂(μs i)) l (𝓝 (∫ x, φ x ∂ν))) := (rfl)

@[grind =] theorem tendstoWeakStarOn_iff {ι : Type*} {Ω : Set (Euc (Fin n))} {l : Filter ι}
    {μs : ι → Measure (Euc (Fin n))} {ν : Measure (Euc (Fin n))} :
    TendstoWeakStarOn Ω l μs ν ↔ IsMeasureConcentratedOn ν Ω ∧ IsFiniteMeasure ν ∧
      ∀ φ : Euc (Fin n) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        Tendsto (fun i ↦ ∫ x, φ x ∂(μs i)) l (𝓝 (∫ x, φ x ∂ν)) := Iff.rfl

theorem TendstoWeakStarOn.isMeasureConcentratedOn {ι : Type*} {Ω : Set (Euc (Fin n))}
    {l : Filter ι} {μs : ι → Measure (Euc (Fin n))} {ν : Measure (Euc (Fin n))}
    (h : TendstoWeakStarOn Ω l μs ν) : IsMeasureConcentratedOn ν Ω := h.1

theorem TendstoWeakStarOn.isFiniteMeasure {ι : Type*} {Ω : Set (Euc (Fin n))}
    {l : Filter ι} {μs : ι → Measure (Euc (Fin n))} {ν : Measure (Euc (Fin n))}
    (h : TendstoWeakStarOn Ω l μs ν) : IsFiniteMeasure ν := h.2.1

theorem TendstoWeakStarOn.tendsto_integral {ι : Type*} {Ω : Set (Euc (Fin n))}
    {l : Filter ι} {μs : ι → Measure (Euc (Fin n))} {ν : Measure (Euc (Fin n))}
    (h : TendstoWeakStarOn Ω l μs ν) {φ : Euc (Fin n) → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    Tendsto (fun i ↦ ∫ x, φ x ∂(μs i)) l (𝓝 (∫ x, φ x ∂ν)) := h.2.2 φ hφ hc hsupp

/-- Precomposing the index along a `Tendsto` map preserves `TendstoWeakStarOn`. -/
theorem TendstoWeakStarOn.comp_tendsto {ι κ : Type*} {Ω : Set (Euc (Fin n))}
    {l : Filter ι} {l' : Filter κ} {μs : ι → Measure (Euc (Fin n))}
    {ν : Measure (Euc (Fin n))} (h : TendstoWeakStarOn Ω l μs ν) {g : κ → ι}
    (hg : Tendsto g l' l) : TendstoWeakStarOn Ω l' (fun k ↦ μs (g k)) ν :=
  ⟨h.1, h.2.1, fun φ hφ hc hs ↦ (h.2.2 φ hφ hc hs).comp hg⟩

/-- If `ν₁` is a finite measure concentrated on an open set `Ω` and `∫ φ dν₁ ≤ ∫ φ dν₂` for every
nonnegative `φ ∈ C_c(Ω)`, then `ν₁ ≤ ν₂.restrict Ω`. -/
theorem measure_le_restrict_of_forall_nonneg_integral_le {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {ν₁ ν₂ : Measure (Euc (Fin n))} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : IsMeasureConcentratedOn ν₁ Ω)
    (hle : ∀ φ : Euc (Fin n) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∀ x, 0 ≤ φ x) → ∫ x, φ x ∂ν₁ ≤ ∫ x, φ x ∂ν₂) :
    ν₁ ≤ ν₂.restrict Ω := by
  have hcomp : ∀ K : Set (Euc (Fin n)), IsCompact K → K ⊆ Ω → ν₁ K ≤ ν₂ K := fun K hK hKΩ ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨W, hKW, hW_open, hW_le⟩ :=
      Set.exists_isOpen_le_add K ν₂ (ENNReal.coe_pos.mpr hδ).ne'
    let V : Set (Euc (Fin n)) := W ∩ Ω
    have hV_open : IsOpen V := hW_open.inter hΩ
    have hKV : K ⊆ V := Set.subset_inter hKW hKΩ
    obtain ⟨f, hf1, hfc, hfsupp, hfr⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
    have hint₁ : ν₁.real K ≤ ∫ x, f x ∂ν₁ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
        (f.continuous.integrable_of_hasCompactSupport hfc) fun x ↦ ?_
      by_cases hx : x ∈ K
      · simp [hx, hf1 hx]
      · simp [hx, (hfr x).1]
    have hint₂ : ∫ x, f x ∂ν₂ ≤ ν₂.real V := by
      rw [← integral_indicator_one hV_open.measurableSet]
      refine integral_mono (f.continuous.integrable_of_hasCompactSupport hfc)
        ((integrable_const (1 : ℝ)).indicator hV_open.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ tsupport f
      · simp [hfsupp hx, (hfr x).2]
      · simp [image_eq_zero_of_notMem_tsupport hx, Set.indicator_nonneg]
    have hreal : ν₁.real K ≤ ν₂.real V :=
      hint₁.trans ((hle f f.continuous hfc (hfsupp.trans Set.inter_subset_right)
        fun x ↦ (hfr x).1).trans hint₂)
    calc
      ν₁ K = ENNReal.ofReal (ν₁.real K) := (ENNReal.ofReal_toReal (measure_ne_top ν₁ K)).symm
      _ ≤ ENNReal.ofReal (ν₂.real V) := ENNReal.ofReal_le_ofReal hreal
      _ = ν₂ V := ENNReal.ofReal_toReal (measure_ne_top ν₂ V)
      _ ≤ ν₂ W := measure_mono Set.inter_subset_left
      _ ≤ ν₂ K + δ := hW_le
  have hopen : ∀ U : Set (Euc (Fin n)), IsOpen U → U ⊆ Ω → ν₁ U ≤ (ν₂.restrict Ω) U :=
    fun U hU hUΩ ↦ by
      rw [hU.measure_eq_iSup_isCompact ν₁]
      refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ (hcomp K hK (hKU.trans hUΩ)).trans ?_
      rw [Measure.restrict_eq_self ν₂ hUΩ]
      exact measure_mono hKU
  refine Measure.le_intro fun B hB _ ↦ ?_
  rw [← (isMeasureConcentratedOn_iff_restrict_eq_self hΩ.measurableSet).mp hν₁,
    Measure.restrict_apply hB, B.measure_eq_iInf_isOpen (ν₂.restrict Ω)]
  refine le_iInf₂ fun W hBW ↦ le_iInf fun hW ↦ ?_
  calc
    ν₁ (B ∩ Ω) ≤ ν₁ (W ∩ Ω) := measure_mono (Set.inter_subset_inter_left Ω hBW)
    _ ≤ (ν₂.restrict Ω) (W ∩ Ω) := hopen (W ∩ Ω) (hW.inter hΩ) Set.inter_subset_right
    _ ≤ (ν₂.restrict Ω) W := measure_mono Set.inter_subset_left

private lemma measure_open_eq_zero_of_forall_integral_eq_zero {V : Set (Euc (Fin n))}
    (hV : IsOpen V) (ν : Measure (Euc (Fin n))) [IsFiniteMeasure ν]
    (hzero : ∀ φ : Euc (Fin n) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, φ x ∂ν = 0) : ν V = 0 := by
  have hle := measure_le_restrict_of_forall_nonneg_integral_le hV
    (ν₁ := ν.restrict V) (ν₂ := 0) (isMeasureConcentratedOn_restrict_self ν hV.measurableSet)
    fun φ hφ hc hs _ ↦ by
      have hcompl : ∀ x ∉ V, φ x = 0 := fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hs hmem)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hzero φ hφ hc hs,
        integral_zero_measure]
  simpa [hV.measurableSet] using hle V

/-- **Uniqueness of weak-* limits on open sets**: along any nontrivial filter `l`, a family of
measures has at most one weak-* limit on an open set `Ω`. -/
theorem tendstoWeakStarOn_unique {ι : Type*} {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {l : Filter ι} [NeBot l] {μs : ι → Measure (Euc (Fin n))}
    {ν₁ ν₂ : Measure (Euc (Fin n))} (h₁ : TendstoWeakStarOn Ω l μs ν₁)
    (h₂ : TendstoWeakStarOn Ω l μs ν₂) : ν₁ = ν₂ := by
  let _ := h₁.isFiniteMeasure
  let _ := h₂.isFiniteMeasure
  have heq_int : ∀ φ : Euc (Fin n) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, φ x ∂ν₁ = ∫ x, φ x ∂ν₂ := fun φ hφ hc hs ↦
    tendsto_nhds_unique (h₁.tendsto_integral hφ hc hs) (h₂.tendsto_integral hφ hc hs)
  have hle₁ : ν₁ ≤ ν₂ := (measure_le_restrict_of_forall_nonneg_integral_le hΩ h₁.1
    fun φ hφ hc hs _ ↦ (heq_int φ hφ hc hs).le).trans Measure.restrict_le_self
  have hle₂ : ν₂ ≤ ν₁ := (measure_le_restrict_of_forall_nonneg_integral_le hΩ h₂.1
    fun φ hφ hc hs _ ↦ (heq_int φ hφ hc hs).ge).trans Measure.restrict_le_self
  exact le_antisymm hle₁ hle₂

/-- **Sequential weak-* compactness on `Ω`**: every sequence of Borel measures on `ℝ^n` with
uniformly bounded total mass `≤ M < ⊤` admits a strictly increasing subsequence converging
weakly-* on `Ω` to a finite Borel measure `ν` concentrated on `Ω` with `ν Set.univ ≤ M`. -/
theorem exists_subseq_tendstoWeakStarOn (Ω : Set (Euc (Fin n)))
    (μs : ℕ → Measure (Euc (Fin n))) {M : ℝ≥0∞} (hM : M < ⊤)
    (hbdd : ∀ k : ℕ, μs k Set.univ ≤ M) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (Euc (Fin n))),
      StrictMono φ ∧ ν Set.univ ≤ M ∧ ν Ω ≤ M ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ μs (φ k)) ν := by
  let C : ℝ≥0 := M.toNNReal
  have hC : (C : ℝ≥0∞) = M := ENNReal.coe_toNNReal hM.ne
  let w : Euc (Fin n) → ℝ≥0 := fun x ↦ ⟨(1 + ‖x‖ ^ 2)⁻¹, by positivity⟩
  have hw_cont : Continuous w :=
    Continuous.subtype_mk ((continuous_const.add (continuous_norm.pow 2)).inv₀
      fun x ↦ by dsimp; positivity) _
  have hw_pos : ∀ x, 0 < w x := fun _ ↦ Subtype.mk_lt_mk.mpr (by positivity)
  have hw_le_one : ∀ x, ((w x : ℝ≥0) : ℝ≥0∞) ≤ 1 := fun x ↦ by
    rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg ‖x‖))
  have hmass : ∀ k, ((μs k).withDensity fun x ↦ (w x : ℝ≥0∞)) Set.univ ≤ C := fun k ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc
      ∫⁻ x, (w x : ℝ≥0∞) ∂(μs k) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(μs k) := lintegral_mono hw_le_one
      _ = μs k Set.univ := lintegral_one
      _ ≤ C := hC ▸ hbdd k
  have hTight : IsTightMeasureSet (Set.range fun k ↦ (μs k).withDensity fun x ↦ (w x : ℝ≥0∞)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ hε_top ▸ le_top⟩
    have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨R, hR⟩ := exists_nat_gt ((C : ℝ) / ε.toReal)
    refine ⟨Metric.closedBall (0 : Euc (Fin n)) R, isCompact_closedBall 0 R, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [withDensity_apply _ isClosed_closedBall.measurableSet.compl]
    have hbound_compl : ∀ x ∈ (Metric.closedBall (0 : Euc (Fin n)) R)ᶜ,
        ((w x : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + (R : ℝ) ^ 2)⁻¹) := fun x hx ↦ by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
      nlinarith [norm_nonneg x]
    calc
      ∫⁻ x in (Metric.closedBall 0 R)ᶜ, (w x : ℝ≥0∞) ∂(μs k)
        ≤ ∫⁻ _ in (Metric.closedBall (0 : Euc (Fin n)) R)ᶜ,
            ENNReal.ofReal ((1 + (R : ℝ) ^ 2)⁻¹) ∂(μs k) :=
          setLIntegral_mono' isClosed_closedBall.measurableSet.compl hbound_compl
      _ = ENNReal.ofReal ((1 + (R : ℝ) ^ 2)⁻¹) * μs k (Metric.closedBall 0 R)ᶜ := by simp
      _ ≤ ENNReal.ofReal ((1 + (R : ℝ) ^ 2)⁻¹) * (C : ℝ≥0∞) :=
          mul_le_mul_right ((measure_mono (Set.subset_univ _)).trans (hC ▸ hbdd k)) _
      _ ≤ ε := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_toReal hε_top]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_le_iff₀ (by positivity)]
          have hCR : (C : ℝ) < R * ε.toReal := (div_lt_iff₀ hε_real).mp hR
          have hR_le : (R : ℝ) ≤ 1 + (R : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((R : ℝ) - 1), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
          exact hCR.le.trans (mul_le_mul_of_nonneg_right hR_le hε_real.le)
  obtain ⟨μ, φ, _, hφ_mono, hlim⟩ :=
    TauCeti.exists_subseq_tendsto_integral_of_withDensity μs w hw_cont hw_pos C hmass hTight
  have hμ_ball (m : ℕ) : μ (Metric.closedBall (0 : Euc (Fin n)) m) ≤ M :=
    IsCompact.measure_le_of_tendsto_integral (isCompact_closedBall 0 m) isOpen_univ
      (Set.subset_univ _) (Eventually.of_forall fun k ↦ hbdd (φ k)) hlim
  have hμ_univ : μ Set.univ ≤ M := by
    have hunion : (⋃ m : ℕ, Metric.closedBall (0 : Euc (Fin n)) m) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨⌈‖x‖⌉₊,
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact Nat.le_ceil ‖x‖)⟩
    have hmono : Monotone fun m : ℕ ↦ Metric.closedBall (0 : Euc (Fin n)) m :=
      fun _ _ hij ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij)
    rw [← hunion, hmono.measure_iUnion]
    exact iSup_le hμ_ball
  let ν : Measure (Euc (Fin n)) := μ.restrict (interior Ω)
  have hν_univ : ν Set.univ ≤ M := (Measure.restrict_le_self Set.univ).trans hμ_univ
  have hν_fin : IsFiniteMeasure ν := ⟨hν_univ.trans_lt hM⟩
  have hν_conc : IsMeasureConcentratedOn ν Ω :=
    (isMeasureConcentratedOn_restrict_self μ isOpen_interior.measurableSet).mono interior_subset
  refine ⟨φ, ν, hφ_mono, hν_univ, (measure_mono (Set.subset_univ _)).trans hν_univ,
    hν_conc, hν_fin, fun f hf_cont hf_comp hf_supp ↦ ?_⟩
  have hsupp_int : Function.support f ⊆ interior Ω :=
    interior_maximal ((subset_tsupport f).trans hf_supp) hf_cont.isOpen_support
  have hcompl : ∀ x ∉ interior Ω, f x = 0 := fun x hx ↦
    Function.notMem_support.mp fun hs ↦ hx (hsupp_int hs)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact hlim ⟨⟨f, hf_cont⟩, hf_comp⟩

/-- The `1/ε`-scaled collar measure $\frac{1}{\varepsilon}\,\mu \mathbin{\llcorner}
(\Omega \cap (U \setminus \overline{U^\varepsilon}))$ on `ℝ^n`. -/
noncomputable def collarScaledMeasure (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) (ε : ℝ) : Measure (Euc (Fin n)) :=
  ENNReal.ofReal ε⁻¹ • μ.restrict (Ω ∩ (U \ closure (parallelSet U ε)))

theorem collarScaledMeasure_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) (ε : ℝ) :
    collarScaledMeasure Ω μ U ε =
      ENNReal.ofReal ε⁻¹ • μ.restrict (Ω ∩ (U \ closure (parallelSet U ε))) := (rfl)

/-- For an open set `U`, the total mass of `collarScaledMeasure Ω μ U ε` equals
`ENNReal.ofReal ε⁻¹ * (μ.restrict Ω) (U \ closure (parallelSet U ε))`. -/
theorem collarScaledMeasure_univ (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (ε : ℝ) :
    collarScaledMeasure Ω μ U ε Set.univ =
      ENNReal.ofReal ε⁻¹ * (μ.restrict Ω) (U \ closure (parallelSet U ε)) := by
  have hmeas : MeasurableSet (U \ closure (parallelSet U ε)) :=
    (hU.sdiff isClosed_closure).measurableSet
  rw [collarScaledMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply hmeas, Set.inter_comm]

/-- If `U ⊆ Ω`, `collarScaledMeasure Set.univ μ U ε` coincides with `collarScaledMeasure Ω μ U ε`.
-/
theorem collarScaledMeasure_univ_eq_of_subset {Ω U : Set (Euc (Fin n))}
    (μ : Measure (Euc (Fin n))) (hUΩ : U ⊆ Ω) (ε : ℝ) :
    collarScaledMeasure Set.univ μ U ε = collarScaledMeasure Ω μ U ε := by
  have hsub : U \ closure (parallelSet U ε) ⊆ Ω := Set.sdiff_subset.trans hUΩ
  rw [collarScaledMeasure_def, collarScaledMeasure_def, Set.univ_inter,
    Set.inter_eq_self_of_subset_right hsub]

/-- A Borel measure `ν` is a sequential collar weak-* limit $\mu_U^{n-1}$ on `Ω` if there exists a
sequence `ε_k → 0^+` along which `collarScaledMeasure Ω μ U (ε_k)` converges weakly-* on `Ω` to
`ν`. -/
def IsCollarWeakStarLimit (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) (ν : Measure (Euc (Fin n))) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
    TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U (ε k)) ν

theorem isCollarWeakStarLimit_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n)))
    (U : Set (Euc (Fin n))) (ν : Measure (Euc (Fin n))) :
    IsCollarWeakStarLimit Ω μ U ν = (∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U (ε k)) ν) := (rfl)

@[grind =] theorem isCollarWeakStarLimit_iff {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} {U : Set (Euc (Fin n))} {ν : Measure (Euc (Fin n))} :
    IsCollarWeakStarLimit Ω μ U ν ↔ ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U (ε k)) ν := Iff.rfl

/-- Every continuous `𝓝[>] 0` collar weak-* limit is in particular a sequential collar weak-*
limit (`IsCollarWeakStarLimit`). -/
theorem IsCollarWeakStarLimit.of_tendstoWeakStarOn_nhdsWithin {Ω U : Set (Euc (Fin n))}
    {μ ν : Measure (Euc (Fin n))}
    (h : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ U) ν) :
    IsCollarWeakStarLimit Ω μ U ν := by
  refine ⟨fun k : ℕ ↦ 1 / ((k : ℝ) + 1), fun _ ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), h.comp_tendsto ?_⟩
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity))

/-- Every collar weak-* limit measure is finite. -/
theorem IsCollarWeakStarLimit.isFiniteMeasure {Ω U : Set (Euc (Fin n))}
    {μ ν : Measure (Euc (Fin n))} (h : IsCollarWeakStarLimit Ω μ U ν) : IsFiniteMeasure ν := by
  obtain ⟨_, _, _, h⟩ := h; exact h.isFiniteMeasure

/-- Every collar weak-* limit measure on `Ω` is concentrated on `Ω`. -/
theorem IsCollarWeakStarLimit.isMeasureConcentratedOn_domain {Ω U : Set (Euc (Fin n))}
    {μ ν : Measure (Euc (Fin n))} (h : IsCollarWeakStarLimit Ω μ U ν) :
    IsMeasureConcentratedOn ν Ω := by
  obtain ⟨_, _, _, h⟩ := h; exact h.isMeasureConcentratedOn

/-- **Frontier concentration of collar weak-* limits**: if `Ω` and `U` are open, every collar
weak-* limit measure `ν` on `Ω` is concentrated on `Ω ∩ frontier U`. -/
theorem IsCollarWeakStarLimit.isMeasureConcentratedOn_inter_frontier {Ω U : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) (hU : IsOpen U) {μ ν : Measure (Euc (Fin n))}
    (h : IsCollarWeakStarLimit Ω μ U ν) : IsMeasureConcentratedOn ν (Ω ∩ frontier U) := by
  obtain ⟨ε, _, hε_lim, hweak⟩ := h
  let _ := hweak.isFiniteMeasure
  have h1 : ν (Ω \ closure U) = 0 := by
    refine measure_open_eq_zero_of_forall_integral_eq_zero (hΩ.sdiff isClosed_closure) ν
      fun φ hφ hc hs ↦ ?_
    have hzero (k : ℕ) : ∫ x, φ x ∂(collarScaledMeasure Ω μ U (ε k)) = 0 := by
      rw [collarScaledMeasure_def, integral_smul_measure, smul_eq_mul, mul_eq_zero]
      right
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ (hs hmem).2 (subset_closure hx.2.1)
    exact tendsto_nhds_unique (hweak.tendsto_integral hφ hc (hs.trans Set.sdiff_subset))
      (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)
  have h2_piece (m : ℕ) : ν (Ω ∩ parallelSet U (1 / ((m : ℝ) + 1))) = 0 := by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    refine measure_open_eq_zero_of_forall_integral_eq_zero (hΩ.inter (isOpen_parallelSet hU δ)) ν
      fun φ hφ hc hs ↦ ?_
    have hev : ∀ᶠ k in atTop, ∫ x, φ x ∂(collarScaledMeasure Ω μ U (ε k)) = 0 := by
      filter_upwards [(tendsto_order.mp hε_lim).2 δ hδ] with k hk
      rw [collarScaledMeasure_def, integral_smul_measure, smul_eq_mul, mul_eq_zero]
      right
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx.2.2 (subset_closure (parallelSet_antitone U hk.le (hs hmem).2))
    exact tendsto_nhds_unique (hweak.tendsto_integral hφ hc (hs.trans Set.inter_subset_left))
      (tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm))
  have h2 : ν (Ω ∩ U) = 0 := by
    have hunion : Ω ∩ U = ⋃ m : ℕ, Ω ∩ parallelSet U (1 / ((m : ℝ) + 1)) := by
      conv_lhs => rw [← biUnion_parallelSet_pos hU]
      rw [← Set.inter_iUnion]
      congr 1
      refine Subset.antisymm (Set.iUnion₂_subset fun r hr ↦ ?_)
        (Set.iUnion_subset fun m ↦ Set.subset_iUnion₂_of_subset (1 / ((m : ℝ) + 1))
          (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity) subset_rfl)
      obtain ⟨m, hm⟩ := exists_nat_gt r⁻¹
      refine Set.subset_iUnion_of_subset m (parallelSet_antitone U ?_)
      rw [div_le_iff₀ (by positivity)]
      have hrm : 1 < r * (m : ℝ) := by
        have hlt := mul_lt_mul_of_pos_left hm hr
        rwa [mul_inv_cancel₀ hr.ne'] at hlt
      linarith
    rw [hunion]
    exact measure_iUnion_null h2_piece
  rw [isMeasureConcentratedOn_iff]
  have hsub : (Ω ∩ frontier U)ᶜ ⊆ Ωᶜ ∪ (Ω \ closure U) ∪ (Ω ∩ U) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · by_cases hxU : x ∈ U
      · exact Or.inr ⟨hxΩ, hxU⟩
      · by_cases hxcl : x ∈ closure U
        · exfalso; apply hx; rw [hU.frontier_eq]; exact ⟨hxΩ, hxcl, hxU⟩
        · exact Or.inl (Or.inr ⟨hxΩ, hxcl⟩)
    · exact Or.inl (Or.inl hxΩ)
  exact measure_mono_null hsub
    (measure_union_null (measure_union_null (isMeasureConcentratedOn_iff.mp hweak.1) h1) h2)

/-- For an open set `U` with `closure U ⊆ Ω` (in particular `U ⋐ Ω`), every collar weak-* limit
measure on `Ω` is concentrated on `frontier U`. -/
theorem IsCollarWeakStarLimit.isMeasureConcentratedOn_frontier {Ω U : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hcl : closure U ⊆ Ω) {μ ν : Measure (Euc (Fin n))}
    (h : IsCollarWeakStarLimit Ω μ U ν) : IsMeasureConcentratedOn ν (frontier U) := by
  have heq : Ω ∩ frontier U = frontier U :=
    Set.inter_eq_self_of_subset_right (frontier_subset_closure.trans hcl)
  simpa [heq] using h.isMeasureConcentratedOn_inter_frontier hΩ hU

/-- **Compatibility of `IsCollarWeakStarLimit` between `Set.univ` and `Ω`**: when `Ω` is open and
`U ⋐ Ω`, weak-* collar convergence on `ℝ^n` is equivalent to weak-* collar convergence on `Ω`. -/
theorem isCollarWeakStarLimit_univ_iff {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (hUΩ : IsCompactlyContained U Ω) (μ ν : Measure (Euc (Fin n))) :
    IsCollarWeakStarLimit Set.univ μ U ν ↔ IsCollarWeakStarLimit Ω μ U ν := by
  have hcol_eq : ∀ ε : ℝ, collarScaledMeasure Set.univ μ U ε = collarScaledMeasure Ω μ U ε :=
    collarScaledMeasure_univ_eq_of_subset μ hUΩ.subset
  have hcol_compl : ∀ ε : ℝ, collarScaledMeasure Ω μ U ε (closure U)ᶜ = 0 := fun ε ↦ by
    rw [collarScaledMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply isClosed_closure.measurableSet.compl]
    have hemp : (closure U)ᶜ ∩ (Ω ∩ (U \ closure (parallelSet U ε))) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hnot, _, hxU, _⟩ ↦ hnot (subset_closure hxU)
    simp [hemp]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [hcol_eq]
  constructor
  · intro h
    let _ := h.isFiniteMeasure
    have hν_compl : ν (closure U)ᶜ = 0 := by
      refine measure_open_eq_zero_of_forall_integral_eq_zero isClosed_closure.isOpen_compl ν
        fun φ hφ hc hs ↦ ?_
      have hzero (k : ℕ) : ∫ x, φ x ∂(collarScaledMeasure Ω μ U (ε k)) = 0 := by
        refine integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.mp (hcol_compl (ε k))).mono
          fun x hx ↦ ?_)
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hs hmem (by_contra fun hnc ↦ hx hnc)
      exact tendsto_nhds_unique (h.tendsto_integral hφ hc (Set.subset_univ _))
        (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)
    exact ⟨(isMeasureConcentratedOn_iff.mpr hν_compl).mono hUΩ.closure_subset, h.isFiniteMeasure,
      fun φ hφ hc _ ↦ h.tendsto_integral hφ hc (Set.subset_univ _)⟩
  · intro h
    let _ := h.isFiniteMeasure
    have hν_diff : ν (Ω \ closure U) = 0 := by
      refine measure_open_eq_zero_of_forall_integral_eq_zero (hΩ.sdiff isClosed_closure) ν
        fun φ hφ hc hs ↦ ?_
      have hzero (k : ℕ) : ∫ x, φ x ∂(collarScaledMeasure Ω μ U (ε k)) = 0 := by
        refine integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.mp (hcol_compl (ε k))).mono
          fun x hx ↦ ?_)
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ (hs hmem).2 (by_contra fun hnc ↦ hx hnc)
      exact tendsto_nhds_unique (h.tendsto_integral hφ hc (hs.trans Set.sdiff_subset))
        (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)
    have hν_compl : ν (closure U)ᶜ = 0 := by
      have hsub : (closure U)ᶜ ⊆ Ωᶜ ∪ (Ω \ closure U) := fun x hx ↦ by
        by_cases hxΩ : x ∈ Ω
        · exact Or.inr ⟨hxΩ, hx⟩
        · exact Or.inl hxΩ
      exact measure_mono_null hsub
        (measure_union_null (isMeasureConcentratedOn_iff.mp h.1) hν_diff)
    obtain ⟨χ, hχ1, hχc, hχsupp, _⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hUΩ.isCompact_closure hΩ
        hUΩ.closure_subset
    refine ⟨isMeasureConcentratedOn_univ ν, h.isFiniteMeasure, fun φ hφ hc _ ↦ ?_⟩
    let ψ : Euc (Fin n) → ℝ := fun x ↦ χ x * φ x
    have hψ_cont : Continuous ψ := χ.continuous.mul hφ
    have hψ_comp : HasCompactSupport ψ := HasCompactSupport.mul_right hχc
    have hψ_supp : tsupport ψ ⊆ Ω := tsupport_mul_subset_left.trans hχsupp
    have heq_on (ρ : Measure (Euc (Fin n))) (hρ : ρ (closure U)ᶜ = 0) :
        ∫ x, ψ x ∂ρ = ∫ x, φ x ∂ρ := by
      refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp hρ).mono fun x hx ↦ ?_)
      have hxcl : x ∈ closure U := by_contra fun hnc ↦ hx hnc
      simp [ψ, hχ1 hxcl]
    have hlim := h.tendsto_integral hψ_cont hψ_comp hψ_supp
    simpa only [fun k ↦ heq_on _ (hcol_compl (ε k)), heq_on ν hν_compl] using hlim

/-- **Existence of collar weak-* limit measures**: for every `U ∈ globalAdaptedOpenClass Ω μ` (in
particular for every `U ∈ adaptedOpenClass Ω μ`), there exists a collar weak-* limit measure `ν` on
`Ω`. -/
theorem exists_isCollarWeakStarLimit {Ω U : Set (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    (hU : U ∈ globalAdaptedOpenClass Ω μ) :
    ∃ ν : Measure (Euc (Fin n)), IsCollarWeakStarLimit Ω μ U ν := by
  let L : ℝ≥0∞ := collarLimInf (μ.restrict Ω) U
  have hL : L < ⊤ := hU.2
  have hliminf := collarLimInf_eq_liminf_sdiff_closure_parallelSet (μ.restrict Ω) U
  have hex (m : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1 / ((m : ℝ) + 1) ∧
      collarScaledMeasure Ω μ U r Set.univ ≤ L + 1 := by
    have hlt : Filter.liminf (fun ε : ℝ ↦
        ENNReal.ofReal ε⁻¹ * (μ.restrict Ω) (U \ closure (parallelSet U ε))) (𝓝[>] 0) < L + 1 := by
      rw [← hliminf]; exact ENNReal.lt_add_right hL.ne one_ne_zero
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1 / ((m : ℝ) + 1) :=
      eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem
        (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
        fun s hs hs0 ↦ ⟨hs0, by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (Set.mem_Ioi.mp hs0)] at hs
          exact hs⟩)
    obtain ⟨s, hs_lt, hs_pos, hs_ub⟩ := (hfreq.and_eventually hev).exists
    exact ⟨s, hs_pos, hs_ub, (collarScaledMeasure_univ Ω μ hU.1 s).trans_le hs_lt.le⟩
  choose r hr_pos hr_ub hr_mass using hex
  have hM_top : L + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨hL, ENNReal.one_lt_top⟩
  obtain ⟨φ, ν, hφ_mono, _, _, hweak⟩ :=
    exists_subseq_tendstoWeakStarOn Ω (fun m ↦ collarScaledMeasure Ω μ U (r m)) hM_top hr_mass
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hr_pos m).le) (fun m ↦ (hr_ub m).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨ν, fun k ↦ r (φ k), fun k ↦ hr_pos (φ k), hr_lim.comp hφ_mono.tendsto_atTop, hweak⟩

/-- **Existence of collar weak-* limit measures with countable avoidance**: if
`U ∈ globalAdaptedOpenClass Ω μ`, `μ.restrict Ω` is finite, and `C ⊆ ℝ` is countable, there exists
a collar weak-* limit `ν` on `Ω` realized along `ε_k ∉ C` satisfying
`μ (Ω ∩ frontier (parallelSet U (ε_k))) = 0`. -/
theorem exists_isCollarWeakStarLimit_avoiding_countable {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (hfin : IsFiniteMeasure (μ.restrict Ω))
    (hU : U ∈ globalAdaptedOpenClass Ω μ) {C : Set ℝ} (hC : C.Countable) :
    ∃ (ν : Measure (Euc (Fin n))) (ε : ℕ → ℝ),
      (∀ k, 0 < ε k ∧ ε k ∉ C ∧ μ (Ω ∩ frontier (parallelSet U (ε k))) = 0) ∧
      Tendsto ε atTop (𝓝 0) ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U (ε k)) ν := by
  let _ : IsFiniteMeasure (μ.restrict Ω) := hfin
  let L : ℝ≥0∞ := collarLimInf (μ.restrict Ω) U
  have hL : L < ⊤ := hU.2
  let bad : Set ℝ := C ∪ {r : ℝ | 0 < r ∧ μ (Ω ∩ frontier (parallelSet U r)) ≠ 0} ∪
    {r : ℝ | 0 < r ∧ (frontier U).Nonempty ∧
      frontier (parallelSet U r) ≠ {x ∈ U | frontierDist U x = r}}
  have hbad_count : bad.Countable := by
    have hne_or : (U.Nonempty ∧ U ≠ Set.univ) ∨ frontier U = ∅ := by
      by_cases h1 : U = ∅
      · exact Or.inr (by simp [h1])
      by_cases h2 : U = Set.univ
      · exact Or.inr (by simp [h2])
      exact Or.inl ⟨Set.nonempty_iff_ne_empty.mpr h1, h2⟩
    rcases hne_or with ⟨hU_ne, hU_univ⟩ | hfr_emp
    · refine ((hC.union ?_).union ?_)
      · refine (countable_frontier_parallelSet_measure_ne_zero hU.1 hU_ne hU_univ
          (μ.restrict Ω)).mono ?_
        rintro r ⟨hr, hne⟩
        refine ⟨hr, fun h0 ↦ hne ?_⟩
        rw [Measure.restrict_apply isClosed_frontier.measurableSet, Set.inter_comm] at h0
        exact h0
      · refine (countable_frontier_parallelSet_ne_levelSet hU.1 hU_ne hU_univ).mono ?_
        rintro r ⟨hr, _, hne⟩
        exact ⟨hr, hne⟩
    · have hpar_fr : ∀ r : ℝ, 0 < r → frontier (parallelSet U r) = ∅ := fun r hr ↦ by
        have hpar : parallelSet U r = U := by
          ext x; simp [parallelSet_of_pos U hr, hfr_emp, ENNReal.ofReal_lt_top]
        rw [hpar, hfr_emp]
      refine ((hC.union ?_).union ?_)
      · refine Set.Countable.mono ?_ Set.countable_empty
        rintro r ⟨hr, hne⟩
        exact False.elim (hne (by simp [hpar_fr r hr]))
      · refine Set.Countable.mono ?_ Set.countable_empty
        rintro r ⟨_, hne, _⟩
        exact False.elim (hne.ne_empty hfr_emp)
  have hex_step (m : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1 / ((m : ℝ) + 1) ∧ r ∉ bad ∧
      collarScaledMeasure Ω μ U r Set.univ ≤ ENNReal.ofReal 2 * (L + 1) := by
    have hlt : Filter.liminf (fun s : ℝ ↦
        ENNReal.ofReal s⁻¹ *
          (μ.restrict Ω) {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal s})
        (𝓝[>] 0) < L + 1 := ENNReal.lt_add_right hL.ne one_ne_zero
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1 / ((m : ℝ) + 1) :=
      eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem
        (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
        fun s hs hs0 ↦ ⟨hs0, by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (Set.mem_Ioi.mp hs0)] at hs
          exact hs⟩)
    obtain ⟨s, hs_lt, hs_pos, hs_ub⟩ := (hfreq.and_eventually hev).exists
    have hunc : ¬ (Set.Ioo (s / 2) s).Countable := by
      rw [Cardinal.Real.Ioo_countable_iff, not_le]
      exact half_lt_self hs_pos
    obtain ⟨r, hrI, hr_not_bad⟩ : ∃ r ∈ Set.Ioo (s / 2) s, r ∉ bad := by
      by_contra! hsub; exact hunc (hbad_count.mono hsub)
    have hr_pos : 0 < r := (half_pos hs_pos).trans hrI.1
    refine ⟨r, hr_pos, hrI.2.trans hs_ub, hr_not_bad, ?_⟩
    rw [collarScaledMeasure_univ Ω μ hU.1 r]
    have hsub_col : U \ closure (parallelSet U r) ⊆
        {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal s} := by
      intro x ⟨hxU, hxnotcl⟩
      refine ⟨hxU, ?_⟩
      have hnotgt : ¬ (ENNReal.ofReal r < Metric.infEDist x (frontier U)) := fun hgt ↦
        hxnotcl (subset_closure <| by rw [parallelSet_of_pos U hr_pos]; exact ⟨hxU, hgt⟩)
      exact (not_lt.mp hnotgt).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hrI.2)
    have hinv : r⁻¹ ≤ 2 * s⁻¹ := by
      have h1 : (s / 2)⁻¹ = 2 * s⁻¹ := by ring
      exact (inv_anti₀ (half_pos hs_pos) hrI.1.le).trans_eq h1
    calc
      ENNReal.ofReal r⁻¹ * (μ.restrict Ω) (U \ closure (parallelSet U r))
        ≤ ENNReal.ofReal (2 * s⁻¹) *
            (μ.restrict Ω) {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal s} :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) (measure_mono hsub_col)
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal s⁻¹ *
            (μ.restrict Ω) {x ∈ U | Metric.infEDist x (frontier U) < ENNReal.ofReal s}) := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal 2 * (L + 1) := mul_le_mul_right hs_lt.le _
  choose r hr_pos hr_ub hr_not_bad hr_mass using hex_step
  have hM_top : ENNReal.ofReal 2 * (L + 1) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hL, ENNReal.one_lt_top⟩)
  obtain ⟨φ, ν, hφ_mono, _, _, hweak⟩ :=
    exists_subseq_tendstoWeakStarOn Ω (fun m ↦ collarScaledMeasure Ω μ U (r m)) hM_top hr_mass
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hr_pos m).le) (fun m ↦ (hr_ub m).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨ν, fun k ↦ r (φ k), fun k ↦ ?_, hr_lim.comp hφ_mono.tendsto_atTop, hweak⟩
  have hnb := hr_not_bad (φ k)
  exact ⟨hr_pos (φ k), fun hc ↦ hnb (Or.inl (Or.inl hc)),
    by_contra fun hne ↦ hnb (Or.inl (Or.inr ⟨hr_pos (φ k), hne⟩))⟩

end WeakStarAndCollarLimits

end Papers.arxiv_2410_09214
