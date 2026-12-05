module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Topology.Order.Monotone

/-!
# Helly's Selection Theorem on `EuclideanSpace ℝ (Fin N)`

A self-contained proof of Helly's selection theorem for uniformly bounded-variation sequences
`f : ℕ → ℝ → EuclideanSpace ℝ (Fin N)` on `Set.univ`, formalized under standard Lean axioms.

## Main declarations

* `bv_exists_subseq_tendsto_univ`: every sequence `f : ℕ → ℝ → EuclideanSpace ℝ (Fin N)` uniformly
  bounded at a point `x₀` and with uniformly bounded total variation `eVariationOn (f n) univ ≤ V`
  admits a strictly increasing subsequence converging pointwise everywhere to a limit `g` with
  `eVariationOn g univ ≤ V`.
* `bv_exists_subseq_tendsto_countable_univ`: diagonal Helly extraction simultaneously across a
  countable family of sequences `f : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin N)`.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter Topology
open scoped ENNReal NNReal

section HellySelection

private noncomputable def diagNestedSeq
    (step : ∀ (_ : ℕ) (φ : ℕ → ℕ), StrictMono φ → {ψ : ℕ → ℕ // StrictMono ψ}) :
    ℕ → {φ : ℕ → ℕ // StrictMono φ}
  | 0 => ⟨(step 0 id strictMono_id).1, (step 0 id strictMono_id).2⟩
  | n + 1 =>
    let prev := diagNestedSeq step n
    let ψ := step (n + 1) prev.1 prev.2
    ⟨prev.1 ∘ ψ.1, prev.2.comp ψ.2⟩

private lemma diagNestedSeq_diag_strictMono
    (step : ∀ (_ : ℕ) (φ : ℕ → ℕ), StrictMono φ → {ψ : ℕ → ℕ // StrictMono ψ}) :
    StrictMono (fun k ↦ (diagNestedSeq step k).1 k) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  let prev := diagNestedSeq step m
  let ψ := step (m + 1) prev.1 prev.2
  change prev.1 m < prev.1 (ψ.1 (m + 1))
  exact prev.2 (lt_of_le_of_lt (ψ.2.id_le m) (ψ.2 (Nat.lt_succ_self m)))

private lemma diagNestedSeq_tail
    (step : ∀ (_ : ℕ) (φ : ℕ → ℕ), StrictMono φ → {ψ : ℕ → ℕ // StrictMono ψ})
    (m n : ℕ) (hmn : m ≤ n) :
    ∃ χ : ℕ → ℕ, (∀ k, k ≤ χ k) ∧ (diagNestedSeq step n).1 = (diagNestedSeq step m).1 ∘ χ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact ⟨id, fun _ ↦ le_rfl, rfl⟩
  | succ d ih =>
    obtain ⟨χ, hχ_id, hχ_eq⟩ := ih (Nat.le_add_right m d)
    let ψ := step (m + d + 1) (diagNestedSeq step (m + d)).1 (diagNestedSeq step (m + d)).2
    refine ⟨χ ∘ ψ.1, fun k ↦ (ψ.2.id_le k).trans (hχ_id (ψ.1 k)), ?_⟩
    change (diagNestedSeq step (m + d)).1 ∘ ψ.1 = (diagNestedSeq step m).1 ∘ (χ ∘ ψ.1)
    rw [hχ_eq, Function.comp_assoc]

private lemma exists_subseq_tendsto_countable {a : ℕ → ℕ → ℝ} {B : ℝ}
    (hB : ∀ n m, |a n m| ≤ B) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ),
      StrictMono φ ∧ ∀ m, Tendsto (fun k ↦ a (φ k) m) atTop (𝓝 (L m)) := by
  classical
  have step_ex : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (L : ℝ), StrictMono ψ ∧ Tendsto (fun k ↦ a (φ (ψ k)) m) atTop (𝓝 L) := by
    intro m φ _
    obtain ⟨L, _, ψ, hψ, hlim⟩ := (isCompact_Icc (a := -B) (b := B)).tendsto_subseq
      (x := fun k ↦ a (φ k) m) fun k ↦ abs_le.mp (hB (φ k) m)
    exact ⟨ψ, L, hψ, hlim⟩
  let stepFn : ∀ (_ : ℕ) (φ : ℕ → ℕ), StrictMono φ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun m φ hφ ↦ ⟨(step_ex m φ hφ).choose, (step_ex m φ hφ).choose_spec.choose_spec.1⟩
  let φ : ℕ → ℕ := fun k ↦ (diagNestedSeq stepFn k).1 k
  have hconv : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k ↦ a (φ k) m) atTop (𝓝 L) := fun m ↦ by
    have hsub : ∃ L : ℝ, Tendsto (fun k ↦ a ((diagNestedSeq stepFn m).1 k) m) atTop (𝓝 L) := by
      cases m with
      | zero =>
        obtain ⟨L, _, hlim⟩ := (step_ex 0 id strictMono_id).choose_spec
        exact ⟨L, hlim⟩
      | succ m =>
        obtain ⟨L, _, hlim⟩ := (step_ex (m + 1) (diagNestedSeq stepFn m).1
          (diagNestedSeq stepFn m).2).choose_spec
        exact ⟨L, hlim⟩
    obtain ⟨L, hlim⟩ := hsub
    refine ⟨L, ?_⟩
    have hev : ∀ᶠ k in atTop,
        a ((diagNestedSeq stepFn m).1
          ((diagNestedSeq_tail stepFn m (max k m) (le_max_right k m)).choose k)) m = a (φ k) m :=
      (Filter.eventually_ge_atTop m).mono fun k hk ↦ by
        have htail := diagNestedSeq_tail stepFn m (max k m) (le_max_right k m)
        have hdiag : (diagNestedSeq stepFn k).1 k = (diagNestedSeq stepFn m).1 (htail.choose k) :=
          (congrArg (fun j ↦ (diagNestedSeq stepFn j).1 k) (max_eq_left hk).symm).trans
            (congr_fun htail.choose_spec.2 k)
        change a ((diagNestedSeq stepFn m).1 (htail.choose k)) m =
          a ((diagNestedSeq stepFn k).1 k) m
        rw [hdiag]
    refine Tendsto.congr' hev (hlim.comp (Filter.tendsto_atTop_mono (fun k ↦ ?_) tendsto_id))
    exact (diagNestedSeq_tail stepFn m (max k m) (le_max_right k m)).choose_spec.1 k
  choose L hL using hconv
  exact ⟨φ, L, diagNestedSeq_diag_strictMono stepFn, hL⟩

private lemma monotone_exists_subseq_tendsto_univ {h : ℕ → ℝ → ℝ} {B : ℝ}
    (hmono : ∀ n, Monotone (h n)) (hB : ∀ n x, |h n x| ≤ B) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ ∀ x : ℝ, Tendsto (fun k ↦ h (φ k) x) atTop (𝓝 (g x)) := by
  classical
  obtain ⟨qEnum, hq_surj⟩ := exists_surjective_nat ℚ
  obtain ⟨φ₁, Lq, hφ₁_mono, hφ₁_conv⟩ :=
    exists_subseq_tendsto_countable (a := fun n m ↦ h n (qEnum m)) fun n m ↦ hB n (qEnum m)
  let Lrat : ℚ → ℝ := fun r ↦ Lq (hq_surj r).choose
  have hrat_conv : ∀ r : ℚ, Tendsto (fun k ↦ h (φ₁ k) r) atTop (𝓝 (Lrat r)) := fun r ↦ by
    simpa only [Lrat, (hq_surj r).choose_spec] using hφ₁_conv (hq_surj r).choose
  have hrat_mono : Monotone Lrat := fun r₁ r₂ hr ↦
    le_of_tendsto_of_tendsto (hrat_conv r₁) (hrat_conv r₂)
      (Eventually.of_forall fun k ↦ hmono (φ₁ k) (Rat.cast_le.mpr hr))
  have hrat_le : ∀ r : ℚ, Lrat r ≤ B := fun r ↦
    le_of_tendsto (hrat_conv r) (Eventually.of_forall fun k ↦ (abs_le.mp (hB (φ₁ k) r)).2)
  let g₀ : ℝ → ℝ := fun x ↦ sSup (Lrat '' {r : ℚ | (r : ℝ) ≤ x})
  have hg₀_ne : ∀ x : ℝ, (Lrat '' {r : ℚ | (r : ℝ) ≤ x}).Nonempty := fun x ↦ by
    obtain ⟨r, hr⟩ := exists_rat_lt x
    exact ⟨Lrat r, r, hr.le, rfl⟩
  have hg₀_bdd : ∀ x : ℝ, BddAbove (Lrat '' {r : ℚ | (r : ℝ) ≤ x}) := fun x ↦
    ⟨B, by rintro _ ⟨r, _, rfl⟩; exact hrat_le r⟩
  have hg₀_mono : Monotone g₀ := fun x y hxy ↦
    csSup_le_csSup (hg₀_bdd y) (hg₀_ne x)
      (Set.image_mono fun r (hr : (r : ℝ) ≤ x) ↦ hr.trans hxy)
  have hg₀_rat : ∀ r : ℚ, g₀ r = Lrat r := fun r ↦
    le_antisymm
      (csSup_le (hg₀_ne r) (by
        rintro _ ⟨r', hr', rfl⟩
        exact hrat_mono (Rat.cast_le.mp (show (r' : ℝ) ≤ r from hr'))))
      (le_csSup (hg₀_bdd r) ⟨r, show (r : ℝ) ≤ r from le_rfl, rfl⟩)
  have hcont_conv : ∀ x : ℝ, ContinuousAt g₀ x →
      Tendsto (fun k ↦ h (φ₁ k) x) atTop (𝓝 (g₀ x)) := fun x hx ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (by positivity)
    obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_rat_btwn (sub_lt_self x hδ)
    obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    have hr₁_dist : |Lrat r₁ - g₀ x| < ε / 2 := by
      rw [← hg₀_rat r₁, ← Real.dist_eq]
      exact hcont (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have hr₂_dist : |Lrat r₂ - g₀ x| < ε / 2 := by
      rw [← hg₀_rat r₂, ← Real.dist_eq]
      exact hcont (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hrat_conv r₁) (ε / 2) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hrat_conv r₂) (ε / 2) (by positivity)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 := hK₁ k ((le_max_left _ _).trans hk)
    have h2 := hK₂ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq] at h1 h2 ⊢
    have hlo : h (φ₁ k) r₁ ≤ h (φ₁ k) x := hmono (φ₁ k) hr₁_lt.le
    have hhi : h (φ₁ k) x ≤ h (φ₁ k) r₂ := hmono (φ₁ k) hr₂_gt.le
    rw [abs_lt] at h1 h2 hr₁_dist hr₂_dist ⊢
    exact ⟨by linarith, by linarith⟩
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt g₀ x}
  by_cases hD : D.Nonempty
  · have : Countable D := hg₀_mono.countable_not_continuousAt.to_subtype
    have : Nonempty D := hD.to_subtype
    obtain ⟨dEnum, hd_surj⟩ := exists_surjective_nat D
    obtain ⟨φ₂, Ld, hφ₂_mono, hφ₂_conv⟩ :=
      exists_subseq_tendsto_countable (a := fun k m ↦ h (φ₁ k) (dEnum m).1)
        fun k m ↦ hB (φ₁ k) (dEnum m).1
    have hall : ∀ x : ℝ, ∃ L : ℝ, Tendsto (fun k ↦ h (φ₁ (φ₂ k)) x) atTop (𝓝 L) := fun x ↦ by
      by_cases hx : ContinuousAt g₀ x
      · exact ⟨g₀ x, (hcont_conv x hx).comp hφ₂_mono.tendsto_atTop⟩
      · obtain ⟨m, hm⟩ := hd_surj ⟨x, hx⟩
        exact ⟨Ld m, by simpa only [congrArg Subtype.val hm] using hφ₂_conv m⟩
    choose g hg using hall
    exact ⟨φ₁ ∘ φ₂, g, hφ₁_mono.comp hφ₂_mono, hg⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hD
    refine ⟨φ₁, g₀, hφ₁_mono, fun x ↦ hcont_conv x ?_⟩
    by_contra hx
    have : x ∈ D := hx
    rw [hD] at this
    exact this

private lemma eVariationOn_Iic_add_edist_le {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) :
    eVariationOn f (Iic x) + edist (f x) (f y) ≤ eVariationOn f (Iic y) := by
  have h1 := eVariationOn.add_le_union f (s := Iic x) (t := Icc x y)
    (fun a ha b hb ↦ ha.trans hb.1)
  have hunion : Iic x ∪ Icc x y = Iic y := by
    ext z; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun hz ↦ hz.trans hxy) (fun hz ↦ hz.2),
      fun hz ↦ (le_total z x).imp_right fun hzx ↦ ⟨hzx, hz⟩⟩
  rw [hunion] at h1
  have h2 : edist (f x) (f y) ≤ eVariationOn f (Icc x y) :=
    eVariationOn.edist_le f (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  exact (add_le_add le_rfl h2).trans h1

private lemma bv_real_exists_subseq_tendsto_univ {f : ℕ → ℝ → ℝ} {x₀ M : ℝ} {V : ℝ≥0}
    (hM : ∀ n, |f n x₀| ≤ M) (hV : ∀ n, eVariationOn (f n) Set.univ ≤ V) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  let v : ℕ → ℝ → ℝ := fun n x ↦ (eVariationOn (f n) (Iic x)).toReal
  let w : ℕ → ℝ → ℝ := fun n x ↦ v n x - f n x
  have hv_le_V : ∀ n x, eVariationOn (f n) (Iic x) ≤ V := fun n x ↦
    (eVariationOn.mono (f n) (subset_univ _)).trans (hV n)
  have hv_ne_top : ∀ n x, eVariationOn (f n) (Iic x) ≠ ⊤ := fun n x ↦
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hv_le_V n x)
  have hv_mono : ∀ n, Monotone (v n) := fun n x y hxy ↦
    ENNReal.toReal_mono (hv_ne_top n y) (eVariationOn.mono (f n) (Iic_subset_Iic.mpr hxy))
  have hw_mono : ∀ n, Monotone (w n) := fun n x y hxy ↦ by
    dsimp only [w, v]
    have hadd := eVariationOn_Iic_add_edist_le (f := f n) hxy
    have hto := ENNReal.toReal_mono (hv_ne_top n y) hadd
    rw [ENNReal.toReal_add (hv_ne_top n x) (edist_ne_top _ _), ← dist_edist, Real.dist_eq] at hto
    linarith [neg_abs_le (f n x - f n y)]
  have hv_bd : ∀ n x, |v n x| ≤ (V : ℝ) := fun n x ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal V.2 (by simpa using hv_le_V n x)
  have hf_bd : ∀ n x, |f n x| ≤ M + (V : ℝ) := fun n x ↦ by
    have hd : dist (f n x) (f n x₀) ≤ (V : ℝ) := by
      have hbv : BoundedVariationOn (f n) Set.univ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hV n)
      exact (hbv.dist_le (mem_univ x) (mem_univ x₀)).trans
        (ENNReal.toReal_le_of_le_ofReal V.2 (by simpa using hV n))
    rw [Real.dist_eq] at hd
    have h1 := hM n
    rw [abs_le] at h1 hd ⊢
    exact ⟨by linarith, by linarith⟩
  have hw_bd : ∀ n x, |w n x| ≤ M + 2 * (V : ℝ) := fun n x ↦ by
    dsimp only [w]
    exact (abs_sub _ _).trans (by linarith [hv_bd n x, hf_bd n x])
  obtain ⟨φ₁, gv, hφ₁_mono, hφ₁_conv⟩ := monotone_exists_subseq_tendsto_univ hv_mono hv_bd
  obtain ⟨φ₂, gw, hφ₂_mono, hφ₂_conv⟩ := monotone_exists_subseq_tendsto_univ
    (h := fun k ↦ w (φ₁ k)) (fun k ↦ hw_mono (φ₁ k)) (fun k x ↦ hw_bd (φ₁ k) x)
  refine ⟨φ₁ ∘ φ₂, fun x ↦ gv x - gw x, hφ₁_mono.comp hφ₂_mono, fun x ↦ ?_⟩
  have hsub := ((hφ₁_conv x).comp hφ₂_mono.tendsto_atTop).sub (hφ₂_conv x)
  simpa only [Function.comp_def, w, sub_sub_cancel] using hsub

private lemma eVariationOn_coord_le {N : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    eVariationOn (fun x ↦ (f x).ofLp i) Set.univ ≤ eVariationOn f Set.univ := by
  have hlip : LipschitzOnWith (1 : ℝ≥0) (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) Set.univ :=
    LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
  simpa [Function.comp_def] using hlip.comp_eVariationOn_le (g := f) (fun _ _ ↦ mem_univ _)

private lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eVariationOn_le_of_tendsto {E : Type*} [PseudoEMetricSpace E]
    {f : ℕ → ℝ → E} {g : ℝ → E} {s : Set ℝ} {V : ℝ≥0∞}
    (hlim : ∀ x ∈ s, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (hV : ∀ k, eVariationOn (f k) s ≤ V) :
    eVariationOn g s ≤ V := by
  refine iSup_le fun p ↦ ?_
  have hsum_lim : Tendsto
      (fun k ↦ ∑ i ∈ Finset.range p.1, edist (f k (p.2.1 (i + 1))) (f k (p.2.1 i)))
      atTop (𝓝 (∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)))) :=
    tendsto_sum_finset _ fun i _ ↦
      (hlim _ (p.2.2.2 (i + 1))).edist (hlim _ (p.2.2.2 i))
  exact le_of_tendsto' hsum_lim fun k ↦ (eVariationOn.sum_le p.2.2.1 p.2.2.2).trans (hV k)

/-- **Helly's selection theorem on `EuclideanSpace ℝ (Fin N)`**: every sequence of maps
`f : ℕ → ℝ → EuclideanSpace ℝ (Fin N)` that is uniformly bounded at a point `x₀ : ℝ` and has
uniformly bounded total variation `eVariationOn (f n) Set.univ ≤ V` admits a strictly increasing
subsequence converging pointwise everywhere on `ℝ` to a limit `g` with
`eVariationOn g Set.univ ≤ V`. -/
theorem bv_exists_subseq_tendsto_univ {N : ℕ} {f : ℕ → ℝ → EuclideanSpace ℝ (Fin N)}
    {x₀ M : ℝ} {V : ℝ≥0}
    (hM : ∀ n, ‖f n x₀‖ ≤ M) (hV : ∀ n, eVariationOn (f n) Set.univ ≤ V) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → EuclideanSpace ℝ (Fin N)),
      StrictMono φ ∧
      (∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x))) ∧
      eVariationOn g Set.univ ≤ V := by
  have hind : ∀ m : ℕ, m ≤ N → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : Fin N, i.val < m → ∀ x : ℝ, ∃ L : ℝ,
        Tendsto (fun k ↦ (f (φ k) x).ofLp i) atTop (𝓝 L) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨id, strictMono_id, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨φ₁, hφ₁_mono, hφ₁_conv⟩ := ih (Nat.le_of_succ_le hm)
      let i₀ : Fin N := ⟨m, hm⟩
      obtain ⟨φ₂, g₀, hφ₂_mono, hφ₂_conv⟩ := bv_real_exists_subseq_tendsto_univ
        (f := fun k x ↦ (f (φ₁ k) x).ofLp i₀) (x₀ := x₀) (M := M) (V := V)
        (fun k ↦ by
          have h1 : |(f (φ₁ k) x₀).ofLp i₀| ≤ ‖f (φ₁ k) x₀‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (f (φ₁ k) x₀) i₀
          exact h1.trans (hM (φ₁ k)))
        (fun k ↦ (eVariationOn_coord_le (f (φ₁ k)) i₀).trans (hV (φ₁ k)))
      refine ⟨φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, fun i hi x ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
      · obtain ⟨L, hL⟩ := hφ₁_conv i hilt x
        exact ⟨L, hL.comp hφ₂_mono.tendsto_atTop⟩
      · have hi_eq : i = i₀ := Fin.ext hieq
        subst hi_eq
        exact ⟨g₀ x, hφ₂_conv x⟩
  obtain ⟨φ, hφ_mono, hcoord⟩ := hind N le_rfl
  choose L hL using fun (i : Fin N) (x : ℝ) ↦ hcoord i i.isLt x
  let g : ℝ → EuclideanSpace ℝ (Fin N) := fun x ↦ WithLp.toLp 2 (fun i : Fin N ↦ L i x)
  have hg_conv : ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := fun x ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ∑ i : Fin N, ‖(f (φ k) x).ofLp i - L i x‖ ^ 2) atTop (𝓝 0) := by
      have h0 : ∑ _i : Fin N, (0 : ℝ) = 0 := Finset.sum_const_zero
      rw [← h0]
      exact tendsto_sum_finset Finset.univ fun i _ ↦ by
        simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
          ((hL i x).sub_const (L i x)).norm.pow 2
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (∑ i : Fin N, ‖(f (φ k) x).ofLp i - L i x‖ ^ 2))
        atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hsq.sqrt
    refine hsqrt.congr fun k ↦ ?_
    rw [EuclideanSpace.norm_eq]
    rfl
  exact ⟨φ, g, hφ_mono, hg_conv, eVariationOn_le_of_tendsto (fun x _ ↦ hg_conv x) fun k ↦ hV (φ k)⟩

/-- **Diagonal Helly selection for a countable family**: given `f : ℕ → ℕ → ℝ → EuclideanSpace ℝ
(Fin N)` with uniform point bound `‖f k n x₀‖ ≤ M` and uniform total-variation bound
`eVariationOn (f k n) Set.univ ≤ V`, there exists a single strictly increasing subsequence
`φ : ℕ → ℕ` such that `f (φ k) n` converges pointwise everywhere to a limit `g n` with
`eVariationOn (g n) Set.univ ≤ V` for every `n : ℕ`. -/
theorem bv_exists_subseq_tendsto_countable_univ {N : ℕ}
    {f : ℕ → ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {x₀ M : ℝ} {V : ℝ≥0}
    (hM : ∀ k n, ‖f k n x₀‖ ≤ M) (hV : ∀ k n, eVariationOn (f k n) Set.univ ≤ V) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℝ → EuclideanSpace ℝ (Fin N)),
      StrictMono φ ∧
      (∀ n x, Tendsto (fun k ↦ f (φ k) n x) atTop (𝓝 (g n x))) ∧
      ∀ n, eVariationOn (g n) Set.univ ≤ V := by
  classical
  have step_ex : ∀ (n : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (g : ℝ → EuclideanSpace ℝ (Fin N)), StrictMono ψ ∧
        (∀ x : ℝ, Tendsto (fun k ↦ f (φ (ψ k)) n x) atTop (𝓝 (g x))) ∧
        eVariationOn g Set.univ ≤ V := fun n φ _ ↦
    bv_exists_subseq_tendsto_univ (f := fun k ↦ f (φ k) n)
      (fun k ↦ hM (φ k) n) (fun k ↦ hV (φ k) n)
  let stepFn : ∀ (_ : ℕ) (φ : ℕ → ℕ), StrictMono φ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun n φ hφ ↦ ⟨(step_ex n φ hφ).choose, (step_ex n φ hφ).choose_spec.choose_spec.1⟩
  let φ : ℕ → ℕ := fun k ↦ (diagNestedSeq stepFn k).1 k
  have hconv : ∀ n : ℕ, ∃ g : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ x : ℝ, Tendsto (fun k ↦ f (φ k) n x) atTop (𝓝 (g x))) ∧
      eVariationOn g Set.univ ≤ V := fun n ↦ by
    have hsub : ∃ g : ℝ → EuclideanSpace ℝ (Fin N),
        (∀ x, Tendsto (fun k ↦ f ((diagNestedSeq stepFn n).1 k) n x) atTop (𝓝 (g x))) ∧
        eVariationOn g Set.univ ≤ V := by
      cases n with
      | zero =>
        obtain ⟨g, _, hlim, hgV⟩ := (step_ex 0 id strictMono_id).choose_spec
        exact ⟨g, hlim, hgV⟩
      | succ m =>
        obtain ⟨g, _, hlim, hgV⟩ := (step_ex (m + 1) (diagNestedSeq stepFn m).1
          (diagNestedSeq stepFn m).2).choose_spec
        exact ⟨g, hlim, hgV⟩
    obtain ⟨g, hlim, hgV⟩ := hsub
    refine ⟨g, fun x ↦ ?_, hgV⟩
    have hev : ∀ᶠ k in atTop,
        f ((diagNestedSeq stepFn n).1
          ((diagNestedSeq_tail stepFn n (max k n) (le_max_right k n)).choose k)) n x =
        f (φ k) n x :=
      (Filter.eventually_ge_atTop n).mono fun k hk ↦ by
        have htail := diagNestedSeq_tail stepFn n (max k n) (le_max_right k n)
        have hdiag : (diagNestedSeq stepFn k).1 k = (diagNestedSeq stepFn n).1 (htail.choose k) :=
          (congrArg (fun j ↦ (diagNestedSeq stepFn j).1 k) (max_eq_left hk).symm).trans
            (congr_fun htail.choose_spec.2 k)
        change f ((diagNestedSeq stepFn n).1 (htail.choose k)) n x =
          f ((diagNestedSeq stepFn k).1 k) n x
        rw [hdiag]
    refine Tendsto.congr' hev ((hlim x).comp (Filter.tendsto_atTop_mono (fun k ↦ ?_) tendsto_id))
    exact (diagNestedSeq_tail stepFn n (max k n) (le_max_right k n)).choose_spec.1 k
  choose g hg_conv hgV using hconv
  exact ⟨φ, g, diagNestedSeq_diag_strictMono stepFn, hg_conv, hgV⟩

end HellySelection

end Papers.arxiv_2411_09086
