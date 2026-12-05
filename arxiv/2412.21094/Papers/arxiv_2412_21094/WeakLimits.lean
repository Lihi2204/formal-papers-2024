module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.SamplingDefinitions

/-!
# Cylindrical Weak Convergence and Stability of Sampling

Formalization of the weak-limit compactness and sampling stability lemmas in Section 3.1 of
`arXiv:2412.21094v2`:
1. Cylindrical weak convergence `IsCylinderWeakLimit` on `\mathbb{C}/\mathbb{Z}`, the weak-limit
   translate family `IsCylinderWeakLimitSet` (`W(Z)`), preservation of uniform separation, and
   diagonal Bolzano–Weierstrass sequential compactness (`exists_isCylinderWeakLimit_subseq`).
2. Bounded strip counts `HasBoundedStripCounts` for every sampling set of
   `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` (`\cite[Lemma 7.1]{seip1}`).
3. **Lemma 1 (`\label{limits}`)**: stability and lower semicontinuity of
   `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` sampling sets and constants under cylindrical
   weak limits (`HasCylinderLowerSamplingConst.of_isCylinderWeakLimit`,
   `IsCylinderFockSamplingSet.of_isCylinderWeakLimit`,
   `cylinderSamplingLowerConst_le_liminf_of_isCylinderWeakLimit`).
4. **Lemma 2 (`\label{samp-weak-uniqueness}`)**: uniqueness on every weak limit `Z_0 \in W(Z)`
   implies sampling for `\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`
   (`IsCylinderFockInfSamplingSet.of_forall_weakLimit_uniqueness`).

## Main declarations

- `IsCylinderWeakLimit`, `IsCylinderWeakLimitSet`, `IsCylinderWeakLimit.isUniformlyDiscreteWith`,
  `exists_isCylinderWeakLimit_subseq`
- `HasBoundedStripCounts.of_isCylinderFockSamplingSet`
- `HasCylinderLowerSamplingConst.of_isCylinderWeakLimit`,
  `IsCylinderFockSamplingSet.of_isCylinderWeakLimit`,
  `cylinderSamplingLowerConst_le_liminf_of_isCylinderWeakLimit` (Lemma 1, `\label{limits}`)
- `IsCylinderFockInfUniquenessSet`,
  `IsCylinderFockInfSamplingSet.of_forall_weakLimit_uniqueness`
  (Lemma 2, `\label{samp-weak-uniqueness}`)

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Weak convergence & `W(Z)` (`L684`–`L757`): `IsCylinderWeakLimit`, `IsCylinderWeakLimitSet`,
  `exists_isCylinderWeakLimit_subseq`.
- Lemma 1 (`\label{limits}`, `L698`–`L726`):
  `HasCylinderLowerSamplingConst.of_isCylinderWeakLimit`,
  `IsCylinderFockSamplingSet.of_isCylinderWeakLimit`,
  `cylinderSamplingLowerConst_le_liminf_of_isCylinderWeakLimit`.
- Lemma 2 (`\label{samp-weak-uniqueness}`, `L758`–`L820`):
  `IsCylinderFockInfSamplingSet.of_forall_weakLimit_uniqueness`.

## Formalization notes

None.
-/

public noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2412_21094

/-! ### 1. Cylindrical Weak Convergence and `W(Z)` -/

/-- Cylindrical weak convergence `ZSeq n → Z₀` on `\mathbb{C}/\mathbb{Z}`: on every horizontal
band `|Im z| ≤ R`, the cylindrical lifts `cylinderLift (ZSeq n)` and `cylinderLift Z₀` are
mutually within Fréchet/Hausdorff distance `< ε` for `n` sufficiently large. -/
def IsCylinderWeakLimit (ZSeq : ℕ → Set ℂ) (Z₀ : Set ℂ) : Prop :=
  Z₀ ⊆ cylinderStrip ∧ (∀ n, ZSeq n ⊆ cylinderStrip) ∧
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (∀ z ∈ ZSeq n, |z.im| ≤ R → ∃ ζ ∈ Z₀, ∃ k : ℤ, dist z (ζ + (k : ℂ)) < ε) ∧
      (∀ ζ ∈ Z₀, |ζ.im| ≤ R → ∃ z ∈ ZSeq n, ∃ k : ℤ, dist ζ (z + (k : ℂ)) < ε)

theorem isCylinderWeakLimit_def (ZSeq : ℕ → Set ℂ) (Z₀ : Set ℂ) :
    IsCylinderWeakLimit ZSeq Z₀ =
      (Z₀ ⊆ cylinderStrip ∧ (∀ n, ZSeq n ⊆ cylinderStrip) ∧
        ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
          (∀ z ∈ ZSeq n, |z.im| ≤ R → ∃ ζ ∈ Z₀, ∃ k : ℤ, dist z (ζ + (k : ℂ)) < ε) ∧
          (∀ ζ ∈ Z₀, |ζ.im| ≤ R → ∃ z ∈ ZSeq n, ∃ k : ℤ, dist ζ (z + (k : ℂ)) < ε)) := by
  unfold IsCylinderWeakLimit; rfl

/-- The weak-limit set `W(Z)` (`L728`–`L729` of `arXiv:2412.21094v2`): all cylindrical weak
limits `Z₀` of subsequences of translates `reduceStripShift (w n) Z` with
`\mathrm{Im}(w_n) \in \frac{\pi}{\alpha}\mathbb{Z}`. -/
def IsCylinderWeakLimitSet (α : ℝ) (Z Z₀ : Set ℂ) : Prop :=
  ∃ (w : ℕ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
    (∀ n, ∃ m : ℤ, (w n).im = (Real.pi / α) * (m : ℝ)) ∧
    IsCylinderWeakLimit (fun n ↦ Papers.arxiv_2412_21094.reduceStripShift (w (φ n)) Z) Z₀

theorem isCylinderWeakLimitSet_def (α : ℝ) (Z Z₀ : Set ℂ) :
    IsCylinderWeakLimitSet α Z Z₀ =
      (∃ (w : ℕ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
        (∀ n, ∃ m : ℤ, (w n).im = (Real.pi / α) * (m : ℝ)) ∧
        IsCylinderWeakLimit
          (fun n ↦ Papers.arxiv_2412_21094.reduceStripShift (w (φ n)) Z) Z₀) := by
  unfold IsCylinderWeakLimitSet; rfl

/-- Uniform `δ`-separation of `cylinderLift (ZSeq n)` is inherited by any cylindrical weak limit
`Z₀`. -/
theorem IsCylinderWeakLimit.isUniformlyDiscreteWith {δ : ℝ} {ZSeq : ℕ → Set ℂ} {Z₀ : Set ℂ}
    (hlim : IsCylinderWeakLimit ZSeq Z₀)
    (hsep : ∀ n, Metric.IsUniformlyDiscreteWith δ (cylinderLift (ZSeq n))) :
    Metric.IsUniformlyDiscreteWith δ (cylinderLift Z₀) := by
  have hδ : 0 < δ := (Metric.isUniformlyDiscreteWith_iff.mp (hsep 0)).1
  refine Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩
  obtain ⟨ζ₁, hζ₁, k₁, rfl⟩ := mem_cylinderLift_iff.mp hu₁
  obtain ⟨ζ₂, hζ₂, k₂, rfl⟩ := mem_cylinderLift_iff.mp hu₂
  by_contra hlt; push Not at hlt
  have hdist_pos : 0 < dist (ζ₁ + (k₁ : ℂ)) (ζ₂ + (k₂ : ℂ)) := dist_pos.mpr hne
  let ε : ℝ := min ((δ - dist (ζ₁ + (k₁ : ℂ)) (ζ₂ + (k₂ : ℂ))) / 3)
    (dist (ζ₁ + (k₁ : ℂ)) (ζ₂ + (k₂ : ℂ)) / 3)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let R : ℝ := max |ζ₁.im| |ζ₂.im| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨N, hN⟩ := hlim.2.2 R hR ε hε
  obtain ⟨z₁, hz₁, m₁, hd₁⟩ := (hN N le_rfl).2 ζ₁ hζ₁
    (by dsimp [R]; linarith [le_max_left |ζ₁.im| |ζ₂.im|])
  obtain ⟨z₂, hz₂, m₂, hd₂⟩ := (hN N le_rfl).2 ζ₂ hζ₂
    (by dsimp [R]; linarith [le_max_right |ζ₁.im| |ζ₂.im|])
  let v₁ : ℂ := z₁ + ((m₁ + k₁ : ℤ) : ℂ)
  let v₂ : ℂ := z₂ + ((m₂ + k₂ : ℤ) : ℂ)
  have hv₁ : v₁ ∈ cylinderLift (ZSeq N) := mem_cylinderLift_iff.mpr ⟨z₁, hz₁, m₁ + k₁, rfl⟩
  have hv₂ : v₂ ∈ cylinderLift (ZSeq N) := mem_cylinderLift_iff.mpr ⟨z₂, hz₂, m₂ + k₂, rfl⟩
  have hdist1 : dist (ζ₁ + (k₁ : ℂ)) v₁ < ε := by
    have heq : (ζ₁ + (k₁ : ℂ)) - v₁ = ζ₁ - (z₁ + (m₁ : ℂ)) := by dsimp [v₁]; push_cast; ring
    simpa only [dist_eq_norm, heq] using hd₁
  have hdist2 : dist (ζ₂ + (k₂ : ℂ)) v₂ < ε := by
    have heq : (ζ₂ + (k₂ : ℂ)) - v₂ = ζ₂ - (z₂ + (m₂ : ℂ)) := by dsimp [v₂]; push_cast; ring
    simpa only [dist_eq_norm, heq] using hd₂
  have hv_ne : v₁ ≠ v₂ := by
    intro heq
    have htri : dist (ζ₁ + (k₁ : ℂ)) (ζ₂ + (k₂ : ℂ)) ≤
        dist (ζ₁ + (k₁ : ℂ)) v₁ + dist v₁ (ζ₂ + (k₂ : ℂ)) := dist_triangle _ _ _
    rw [heq, dist_comm v₂] at htri
    rw [heq] at hdist1
    have hε_le : ε ≤ dist (ζ₁ + (k₁ : ℂ)) (ζ₂ + (k₂ : ℂ)) / 3 := min_le_right _ _
    linarith
  have hsepN := (Metric.isUniformlyDiscreteWith_iff.mp (hsep N)).2 v₁ hv₁ v₂ hv₂ hv_ne
  have htri1 := dist_triangle v₁ (ζ₁ + (k₁ : ℂ)) (ζ₂ + (k₂ : ℂ))
  have htri2 := dist_triangle v₁ (ζ₂ + (k₂ : ℂ)) v₂
  rw [dist_comm v₁ (ζ₁ + (k₁ : ℂ))] at htri1
  have hε_le : ε ≤ (δ - dist (ζ₁ + (k₁ : ℂ)) (ζ₂ + (k₂ : ℂ))) / 3 := min_le_left _ _
  linarith

private def stripCompactBox (m : ℕ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ -((m + 1 : ℕ) : ℝ) ≤ z.im ∧ z.im ≤ ((m + 1 : ℕ) : ℝ)}

private lemma isCompact_stripCompactBox (m : ℕ) : IsCompact (stripCompactBox m) := by
  have heq : stripCompactBox m = Complex.equivRealProdCLM.symm ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)) := by
    ext z; simp only [stripCompactBox, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩, ?_⟩
    · apply Complex.ext <;> simp
    · rintro ⟨x, y, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add]
      exact ⟨h1, h2, by push_cast at h3 ⊢; linarith, by push_cast at h4 ⊢; linarith⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

private lemma ncard_finset_biUnion_le {α β : Type*} (s : Finset α) (f : α → Set β)
    (hf : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hunion : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by
      ext x; simp
    have hfin_a := hf a (Finset.mem_insert_self a s)
    have hfin_s : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [hunion, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) _)

private lemma exists_box_card_bound {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ M : ℕ, ∀ L : Set ℂ, Metric.IsUniformlyDiscreteWith δ L →
      (L ∩ stripCompactBox m).Finite ∧ (L ∩ stripCompactBox m).ncard ≤ M := by
  obtain ⟨s, hs⟩ := (isCompact_stripCompactBox m).elim_finite_subcover
    (fun c : ℂ ↦ Metric.ball c (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩)
  refine ⟨s.card, fun L hL ↦ ?_⟩
  have hsub : L ∩ stripCompactBox m ⊆ ⋃ c ∈ s, (L ∩ Metric.ball c (δ / 2)) := by
    intro z ⟨hzL, hzm⟩
    obtain ⟨c, hcs, hzc⟩ := mem_iUnion₂.mp (hs hzm)
    exact mem_iUnion₂.mpr ⟨c, hcs, hzL, hzc⟩
  have hfin_each : ∀ c ∈ s, (L ∩ Metric.ball c (δ / 2)).Finite ∧
      (L ∩ Metric.ball c (δ / 2)).ncard ≤ 1 := fun c _ ↦ by
    have hsub1 : (L ∩ Metric.ball c (δ / 2)).Subsingleton := by
      intro x hx y hy
      by_contra hne
      have hsep := (Metric.isUniformlyDiscreteWith_iff.mp hL).2 x hx.1 y hy.1 hne
      have htri : dist x y ≤ dist x c + dist c y := dist_triangle x c y
      have hx2 := Metric.mem_ball.mp hx.2
      have hy2 := Metric.mem_ball.mp hy.2
      rw [dist_comm c y] at htri
      linarith
    have hle1 : (L ∩ Metric.ball c (δ / 2)).ncard ≤ 1 := by
      by_cases hemp : (L ∩ Metric.ball c (δ / 2)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hemp
        have heq : L ∩ Metric.ball c (δ / 2) = {x₀} :=
          Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨x₀, hx₀⟩, fun y hy ↦ hsub1 hy hx₀⟩
        rw [heq, Set.ncard_singleton]
      · rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty]; exact zero_le_one
    exact ⟨hsub1.finite, hle1⟩
  have hfin_union : (⋃ c ∈ s, (L ∩ Metric.ball c (δ / 2))).Finite :=
    s.finite_toSet.biUnion fun c hc ↦ (hfin_each c hc).1
  refine ⟨hfin_union.subset hsub, (ncard_le_ncard hsub hfin_union).trans ?_⟩
  calc (⋃ c ∈ s, (L ∩ Metric.ball c (δ / 2))).ncard
      ≤ ∑ c ∈ s, (L ∩ Metric.ball c (δ / 2)).ncard :=
        ncard_finset_biUnion_le s (fun c ↦ L ∩ Metric.ball c (δ / 2)) fun c hc ↦ (hfin_each c hc).1
    _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum fun c hc ↦ (hfin_each c hc).2
    _ = s.card := by simp

private lemma exists_subseq_box_converge {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (ZSeq : ℕ → Set ℂ)
    (hsep : ∀ n, Metric.IsUniformlyDiscreteWith δ (cylinderLift (ZSeq n))) :
    ∃ (θ : ℕ → ℕ) (L : Set ℂ), StrictMono θ ∧ L.Finite ∧ L ⊆ stripCompactBox m ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
        (∀ z ∈ cylinderLift (ZSeq (θ k)) ∩ stripCompactBox m, ∃ w ∈ L, dist z w < ε) ∧
        (∀ w ∈ L, ∃ z ∈ cylinderLift (ZSeq (θ k)) ∩ stripCompactBox m, dist w z < ε) := by
  obtain ⟨M, hM⟩ := exists_box_card_bound hδ m
  let S : ℕ → Set ℂ := fun n ↦ cylinderLift (ZSeq n) ∩ stripCompactBox m
  have hS_fin : ∀ n, (S n).Finite := fun n ↦ (hM (cylinderLift (ZSeq n)) (hsep n)).1
  have hS_le : ∀ n, (S n).ncard < M + 1 := fun n ↦
    Nat.lt_succ_of_le (hM (cylinderLift (ZSeq n)) (hsep n)).2
  let cardFn : ℕ → Fin (M + 1) := fun n ↦ ⟨(S n).ncard, hS_le n⟩
  obtain ⟨cFin, hc_inf⟩ := Finite.exists_infinite_fiber cardFn
  let T : Set ℕ := cardFn ⁻¹' {cFin}
  have hinf_sub : T.Infinite := Set.infinite_coe_iff.mp hc_inf
  let θ₁ : ℕ → ℕ := Nat.rec (Classical.choose hinf_sub.nonempty)
    (fun _ prev ↦ Classical.choose (hinf_sub.exists_gt prev))
  have hθ₁_mem : ∀ k, cardFn (θ₁ k) = cFin := by
    intro k; induction k with
    | zero => exact Classical.choose_spec hinf_sub.nonempty
    | succ k _ => exact (Classical.choose_spec (hinf_sub.exists_gt (θ₁ k))).1
  have hθ₁_mono : StrictMono θ₁ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hinf_sub.exists_gt (θ₁ k))).2
  have hcard_eq : ∀ k, (hS_fin (θ₁ k)).toFinset.card = cFin.1 := fun k ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hS_fin (θ₁ k))]
    exact congrArg Fin.val (hθ₁_mem k)
  let seqPt : ℕ → Fin cFin.1 → stripCompactBox m := fun k i ↦
    let e := ((hS_fin (θ₁ k)).toFinset.equivFinOfCardEq (hcard_eq k)).symm
    ⟨(e i).1, ((hS_fin (θ₁ k)).mem_toFinset.mp (e i).2).2⟩
  have hcomp_box : CompactSpace (stripCompactBox m) :=
    isCompact_iff_compactSpace.mp (isCompact_stripCompactBox m)
  obtain ⟨g, -, θ₂, hθ₂_mono, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := seqPt) (fun _ ↦ mem_univ _)
  let θ : ℕ → ℕ := θ₁ ∘ θ₂
  let L : Set ℂ := Set.range (fun i : Fin cFin.1 ↦ (g i : ℂ))
  refine ⟨θ, L, hθ₁_mono.comp hθ₂_mono, finite_range _, ?_, fun ε hε ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (g i).2
  · have htend_i : ∀ i : Fin cFin.1,
        Tendsto (fun k ↦ (seqPt (θ₂ k) i : ℂ)) atTop (𝓝 (g i : ℂ)) := fun i ↦
      continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim) i)
    have hex : ∀ i : Fin cFin.1, ∃ N_i : ℕ, ∀ k ≥ N_i, dist (seqPt (θ₂ k) i : ℂ) (g i : ℂ) < ε :=
      fun i ↦ Metric.tendsto_atTop.mp (htend_i i) ε hε
    choose N_i hN_i using hex
    refine ⟨Finset.univ.sup N_i, fun k hk ↦ ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩⟩
    · have hz_fs : z ∈ (hS_fin (θ k)).toFinset := (hS_fin (θ k)).mem_toFinset.mpr hz
      let e := (hS_fin (θ k)).toFinset.equivFinOfCardEq (hcard_eq (θ₂ k))
      let i : Fin cFin.1 := e ⟨z, hz_fs⟩
      have hseq_eq : (seqPt (θ₂ k) i : ℂ) = z := by
        dsimp [seqPt, θ, i]; rw [Equiv.symm_apply_apply]
      refine ⟨(g i : ℂ), ⟨i, rfl⟩, ?_⟩
      rw [← hseq_eq]
      exact hN_i i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)
    · obtain ⟨i, rfl⟩ := hw
      let e := ((hS_fin (θ k)).toFinset.equivFinOfCardEq (hcard_eq (θ₂ k))).symm
      have hmem_S : (seqPt (θ₂ k) i : ℂ) ∈ S (θ k) :=
        (hS_fin (θ k)).mem_toFinset.mp (e i).2
      refine ⟨(seqPt (θ₂ k) i : ℂ), hmem_S, ?_⟩
      rw [dist_comm]
      exact hN_i i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)

/-- Diagonal Bolzano–Weierstrass compactness on `\mathbb{C}/\mathbb{Z}`: every uniformly
`δ`-separated sequence of subsets of `cylinderStrip` admits a subsequence converging weakly in the
cylindrical sense (`IsCylinderWeakLimit`) to a subset `Z₀ ⊆ cylinderStrip`. -/
theorem exists_isCylinderWeakLimit_subseq {δ : ℝ} (hδ : 0 < δ)
    {ZSeq : ℕ → Set ℂ} (hZ_sub : ∀ n, ZSeq n ⊆ cylinderStrip)
    (hZ_sep : ∀ n, Metric.IsUniformlyDiscreteWith δ (cylinderLift (ZSeq n))) :
    ∃ (φ : ℕ → ℕ) (Z₀ : Set ℂ), StrictMono φ ∧ IsCylinderWeakLimit (ZSeq ∘ φ) Z₀ := by
  classical
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (θ : ℕ → ℕ) (L : Set ℂ), StrictMono θ ∧ L.Finite ∧ L ⊆ stripCompactBox m ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
          (∀ z ∈ cylinderLift (ZSeq (ψ (θ k))) ∩ stripCompactBox m, ∃ w ∈ L, dist z w < ε) ∧
          (∀ w ∈ L, ∃ z ∈ cylinderLift (ZSeq (ψ (θ k))) ∩ stripCompactBox m, dist w z < ε) :=
    fun m ψ _ ↦ exists_subseq_box_converge hδ m (ZSeq ∘ ψ) (fun k ↦ hZ_sep (ψ k))
  let State (m : ℕ) := {p : (ℕ → ℕ) × Set ℂ // StrictMono p.1 ∧ p.2.Finite ∧
    p.2 ⊆ stripCompactBox m ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      (∀ z ∈ cylinderLift (ZSeq (p.1 k)) ∩ stripCompactBox m, ∃ w ∈ p.2, dist z w < ε) ∧
      (∀ w ∈ p.2, ∃ z ∈ cylinderLift (ZSeq (p.1 k)) ∩ stripCompactBox m, dist w z < ε)}
  have hs0 : Nonempty (State 0) := by
    obtain ⟨θ, L, hθ, hL_fin, hL_sub, hconv⟩ := hstep 0 id strictMono_id
    exact ⟨⟨(θ, L), hθ, hL_fin, hL_sub, hconv⟩⟩
  let nextState (m : ℕ) (s : State m) : State (m + 1) :=
    let ex := hstep (m + 1) s.1.1 s.2.1
    let θ := ex.choose
    let h1 := ex.choose_spec
    let L := h1.choose
    let h2 := h1.choose_spec
    ⟨(s.1.1 ∘ θ, L), s.2.1.comp h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  let chain : ∀ m : ℕ, State m := Nat.rec hs0.some nextState
  have hchain_sub : ∀ m : ℕ,
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ (chain (m + 1)).1.1 = (chain m).1.1 ∘ θ := by
    intro m
    let ex := hstep (m + 1) (chain m).1.1 (chain m).2.1
    exact ⟨ex.choose, ex.choose_spec.choose_spec.1, rfl⟩
  have hchain_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ (chain m₂).1.1 = (chain m₁).1.1 ∘ θ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | step h ih =>
      obtain ⟨θ₁, hθ₁, heq₁⟩ := ih
      obtain ⟨θ₂, hθ₂, heq₂⟩ := hchain_sub _
      exact ⟨θ₁ ∘ θ₂, hθ₁.comp hθ₂, by rw [heq₂, heq₁]; rfl⟩
  let φ : ℕ → ℕ := fun n ↦ (chain n).1.1 n
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨θ, hθ, heq⟩ := hchain_le hab.le
    have hθ_ge : b ≤ θ b := hθ.id_le b
    have ha_lt : a < θ b := hab.trans_le hθ_ge
    have hgoal : (chain a).1.1 a < (chain a).1.1 (θ b) := (chain a).2.1 ha_lt
    simpa only [φ, congrFun heq b, Function.comp_apply] using hgoal
  let Z₀ : Set ℂ := ⋃ m : ℕ, reduceStrip '' (chain m).1.2
  have hZ₀_sub : Z₀ ⊆ cylinderStrip := by
    rintro _ ⟨_, ⟨m, rfl⟩, w, _, rfl⟩; exact reduceStrip_mem_cylinderStrip w
  refine ⟨φ, Z₀, hφ_mono, hZ₀_sub, fun n ↦ hZ_sub (φ n), fun R hR ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (R + 1)
  have hR_lt : R + 1 < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨N₀, hN₀⟩ := (chain m).2.2.2.2 (min ε (1 / 2)) (by positivity)
  refine ⟨max m N₀, fun n hn ↦ ⟨fun z hz hz_im ↦ ?_, fun ζ hζ hζ_im ↦ ?_⟩⟩
  · obtain ⟨θ, hθ, heq⟩ := hchain_le (le_of_max_le_left hn)
    have hθ_ge : N₀ ≤ θ n := (le_of_max_le_right hn).trans (hθ.id_le n)
    have hz_lift : z ∈ cylinderLift (ZSeq ((chain m).1.1 (θ n))) ∩ stripCompactBox m := by
      refine ⟨?_, ?_⟩
      · have hφn : φ n = (chain m).1.1 (θ n) := by dsimp only [φ]; rw [heq]; rfl
        rw [← hφn]; exact subset_cylinderLift (ZSeq (φ n)) hz
      · obtain ⟨hx0, hx1⟩ := hZ_sub (φ n) hz
        rw [abs_le] at hz_im
        exact ⟨hx0, hx1.le, by linarith, by linarith⟩
    obtain ⟨w, hwL, hzw⟩ := (hN₀ (θ n) hθ_ge).1 z hz_lift
    have hw_lt : dist z w < ε := hzw.trans_le (min_le_left _ _)
    let k : ℤ := ⌊w.re⌋
    have hred_eq : w = reduceStrip w + (k : ℂ) := by
      rw [reduceStrip_apply]; dsimp [k]; ring
    refine ⟨reduceStrip w, mem_iUnion.mpr ⟨m, mem_image_of_mem _ hwL⟩, k, ?_⟩
    rwa [← hred_eq]
  · obtain ⟨_, ⟨m₀, rfl⟩, w, hwL, rfl⟩ := hζ
    let k₀ : ℤ := ⌊w.re⌋
    have hw_eq : w = reduceStrip w + (k₀ : ℂ) := by
      rw [reduceStrip_apply]; dsimp [k₀]; ring
    have hw_im : |(w).im| ≤ R := by
      have : w.im = (reduceStrip w).im := by rw [reduceStrip_im]
      rwa [this]
    have hw_box : w ∈ stripCompactBox m := by
      have hw_re := (chain m₀).2.2.2.1 hwL
      rw [abs_le] at hw_im
      exact ⟨hw_re.1, hw_re.2.1, by linarith, by linarith⟩
    have hw_in_Lm : w ∈ (chain m).1.2 := by
      by_contra hnot
      have hfin := (chain m).2.2.1
      let dmin : ℝ := if (chain m).1.2.Nonempty then
        sInf ((fun u : ℂ ↦ dist w u) '' (chain m).1.2) else 1
      have hdmin_pos : 0 < dmin := by
        by_cases hne : (chain m).1.2.Nonempty
        · simp only [dmin, hne, ↓reduceIte]
          obtain ⟨v₀, hv₀⟩ := hne
          obtain ⟨u₀, hu₀, hmin⟩ := hfin.toFinset.exists_min_image
            (fun u : ℂ ↦ dist w u) ⟨v₀, hfin.mem_toFinset.mpr hv₀⟩
          have hpos_u₀ : 0 < dist w u₀ := dist_pos.mpr fun heq ↦
            hnot (heq ▸ hfin.mem_toFinset.mp hu₀)
          refine hpos_u₀.trans_le (le_csInf ⟨dist w v₀, ⟨v₀, hv₀, rfl⟩⟩ ?_)
          rintro _ ⟨u, hu, rfl⟩
          exact hmin u (hfin.mem_toFinset.mpr hu)
        · simp only [dmin, hne, ↓reduceIte]; exact zero_lt_one
      let η : ℝ := min (dmin / 2) (1 / 2)
      have hη : 0 < η := by positivity
      obtain ⟨M₁, hM₁⟩ := (chain m₀).2.2.2.2 η hη
      obtain ⟨M₂, hM₂⟩ := (chain m).2.2.2.2 η hη
      obtain ⟨θ₁, hθ₁, heq₁⟩ := hchain_le (Nat.le_max_left m m₀)
      obtain ⟨θ₂, hθ₂, heq₂⟩ := hchain_le (Nat.le_max_right m m₀)
      let K : ℕ := max M₁ M₂
      have hK1 : M₁ ≤ θ₂ K := (le_max_left _ _).trans (hθ₂.id_le K)
      have hK2 : M₂ ≤ θ₁ K := (le_max_right _ _).trans (hθ₁.id_le K)
      obtain ⟨u, hu_mem, hwu⟩ := (hM₁ (θ₂ K) hK1).2 w hwL
      have hu_in_box_m : u ∈ cylinderLift (ZSeq ((chain m).1.1 (θ₁ K))) ∩ stripCompactBox m := by
        have heq_idx : (chain m₀).1.1 (θ₂ K) = (chain m).1.1 (θ₁ K) := by
          have h1 : (chain (max m m₀)).1.1 K = (chain m₀).1.1 (θ₂ K) := congrFun heq₂ K
          have h2 : (chain (max m m₀)).1.1 K = (chain m).1.1 (θ₁ K) := congrFun heq₁ K
          rw [← h1, h2]
        rw [← heq_idx]
        refine ⟨hu_mem.1, hu_mem.2.1, hu_mem.2.2.1, ?_, ?_⟩
        · rw [dist_eq_norm] at hwu
          have hdiff : |w.im - u.im| ≤ η := (Complex.abs_im_le_norm (w - u)).trans hwu.le
          rw [abs_le] at hw_im hdiff; have : η ≤ 1 / 2 := min_le_right _ _; linarith
        · rw [dist_eq_norm] at hwu
          have hdiff : |w.im - u.im| ≤ η := (Complex.abs_im_le_norm (w - u)).trans hwu.le
          rw [abs_le] at hw_im hdiff; have : η ≤ 1 / 2 := min_le_right _ _; linarith
      obtain ⟨v, hvL, huv⟩ := (hM₂ (θ₁ K) hK2).1 u hu_in_box_m
      have hwv : dist w v < dmin := by
        have htri := dist_triangle w u v
        have h1 : η ≤ dmin / 2 := min_le_left _ _
        linarith
      have hne_nonempty : (chain m).1.2.Nonempty := ⟨v, hvL⟩
      have hle_sInf : dmin ≤ dist w v := by
        simp only [dmin, hne_nonempty, ↓reduceIte]
        exact csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ dist_nonneg⟩ (mem_image_of_mem _ hvL)
      linarith
    obtain ⟨θ, hθ, heq⟩ := hchain_le (le_of_max_le_left hn)
    have hθ_ge : N₀ ≤ θ n := (le_of_max_le_right hn).trans (hθ.id_le n)
    obtain ⟨u, hu_mem, hwu⟩ := (hN₀ (θ n) hθ_ge).2 w hw_in_Lm
    have hφn : φ n = (chain m).1.1 (θ n) := by dsimp [φ]; rw [heq]; rfl
    have hu_lift : u ∈ cylinderLift (ZSeq (φ n)) := by rw [hφn]; exact hu_mem.1
    obtain ⟨z, hz, k₁, rfl⟩ := mem_cylinderLift_iff.mp hu_lift
    refine ⟨z, hz, k₁ - k₀, ?_⟩
    have heq_sub : reduceStrip w - (z + ((k₁ - k₀ : ℤ) : ℂ)) = w - (z + (k₁ : ℂ)) := by
      conv_rhs => rw [hw_eq]
      push_cast; ring
    rw [dist_eq_norm, heq_sub, ← dist_eq_norm]
    exact hwu.trans_le (min_le_left _ _)

/-! ### 2. Bounded Strip Counts for `F_{2,\nu}^\alpha` Sampling Sets (`\cite[Lemma 7.1]{seip1}`) -/

/-- Every sampling set `Z` for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` (`0 < α`)
has uniformly bounded strip counts `HasBoundedStripCounts Z` (`\cite[Lemma 7.1]{seip1}`). -/
theorem HasBoundedStripCounts.of_isCylinderFockSamplingSet {α ν : ℝ} [hα : Fact (0 < α)]
    {Z : Set ℂ} (hZ : IsCylinderFockSamplingSet α ν Z) :
    HasBoundedStripCounts Z := by
  have hpos : 0 < α := hα.out
  obtain ⟨hZ_sub, A, B, hA, _, hF⟩ := (isCylinderFockSamplingSet_iff_tsum α ν Z).mp hZ
  let c₁ : ℝ := cylinderKernelLowerBound α
  let C₂ : ℝ := cylinderFockPointwiseConst α
  let L : ℝ := Real.exp (2 * α) + α
  have hc₁ : 0 < c₁ := cylinderKernelLowerBound_pos hpos
  have hC₂ : 0 < C₂ := cylinderFockPointwiseConst_pos α
  have hL : 0 < L := by dsimp [L]; positivity
  let r₀ : ℝ := min 1 (c₁ / (2 * L * C₂))
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hball_lb : ∀ (w₀ z : ℂ), dist z w₀ ≤ r₀ →
      (c₁ / 2) ^ 2 ≤ ‖cylinderFockNormKernel α ν w₀ z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
    intro w₀ z hdist
    let Fw : ℂ → ℂ := cylinderFockNormKernel α ν w₀
    have hFw_mem : MemCylinderFockInf α ν Fw :=
      MemCylinderFockInf.of_cylinderFockSpace (cylinderFockNormKernel α ν w₀)
    have hFw_norm : cylinderFockInfNorm α Fw ≤ C₂ := by
      rw [cylinderFockInfNorm_def]
      refine Real.sSup_le (fun _ ⟨u, _, heq⟩ ↦ ?_) hC₂.le
      rw [← heq]
      have hle := (cylinderFockNormKernel α ν w₀).norm_apply_le u
      have h1 : ‖(cylinderFockNormKernel α ν w₀ : CylinderFockSpace α ν)‖ = 1 :=
        norm_cylinderFockNormKernel w₀
      rw [h1, mul_one] at hle
      calc ‖Fw u‖ * Real.exp (-(α / 2) * ‖u‖ ^ 2)
          ≤ (C₂ * Real.exp (α / 2 * ‖u‖ ^ 2)) * Real.exp (-(α / 2) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = C₂ := by rw [mul_assoc, ← Real.exp_add]; simp
    have hw₀_val : Fw w₀ = ((‖cylinderFockKernel α ν w₀‖ : ℝ) : ℂ) := by
      have hinner := inner_cylinderFockNormKernel_left w₀ (cylinderFockNormKernel α ν w₀)
      rw [inner_self_eq_norm_sq_to_K, norm_cylinderFockNormKernel] at hinner
      simp only [one_pow, map_one] at hinner
      have hne : (‖cylinderFockKernel α ν w₀‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos w₀).ne'
      dsimp only [Fw]
      exact ((div_eq_iff hne).mp hinner.symm).trans (one_mul _)
    have hw₀_lb : c₁ ≤ ‖Fw w₀‖ * Real.exp (-(α / 2) * ‖w₀‖ ^ 2) := by
      rw [hw₀_val, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp w₀
    have hosc := hFw_mem.norm_mul_exp_sub_le hpos (z := z) (w := w₀)
      (by rw [← dist_eq_norm]; exact hdist.trans (min_le_left _ _))
    have hdiff_le : L * C₂ * ‖z - w₀‖ ≤ c₁ / 2 := by
      have h1 : ‖z - w₀‖ ≤ c₁ / (2 * L * C₂) := by
        rw [← dist_eq_norm]; exact hdist.trans (min_le_right _ _)
      have hLC : 0 < L * C₂ := mul_pos hL hC₂
      calc L * C₂ * ‖z - w₀‖ ≤ (L * C₂) * (c₁ / (2 * L * C₂)) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) hLC.le
        _ = c₁ / 2 := by field_simp [hLC.ne']
    have hosc_bound : |‖Fw z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) -
        ‖Fw w₀‖ * Real.exp (-(α / 2) * ‖w₀‖ ^ 2)| ≤ c₁ / 2 := by
      calc _ ≤ L * cylinderFockInfNorm α Fw * ‖z - w₀‖ := hosc
        _ ≤ L * C₂ * ‖z - w₀‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hFw_norm hL.le) (norm_nonneg _)
        _ ≤ c₁ / 2 := hdiff_le
    have hz_lb : c₁ / 2 ≤ ‖Fw z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
      linarith [(abs_le.mp hosc_bound).1]
    have hsq := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hz_lb
    calc (c₁ / 2) ^ 2 ≤ (‖Fw z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) ^ 2 := hsq
      _ = ‖Fw z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  let M_ball : ℕ := Nat.floor (B / (c₁ / 2) ^ 2)
  have hball_count : ∀ w₀ : ℂ,
      (Z ∩ Metric.closedBall w₀ r₀).Finite ∧ (Z ∩ Metric.closedBall w₀ r₀).ncard ≤ M_ball := by
    intro w₀
    obtain ⟨hsum, _, hhi⟩ := hF (cylinderFockNormKernel α ν w₀)
    have h1 : ‖(cylinderFockNormKernel α ν w₀ : CylinderFockSpace α ν)‖ = 1 :=
      norm_cylinderFockNormKernel w₀
    rw [h1, one_pow, mul_one] at hhi
    have hfin_bound : ∀ s : Finset Z, (∀ z ∈ s, (z : ℂ) ∈ Metric.closedBall w₀ r₀) →
        s.card ≤ M_ball := by
      intro s hs
      have hsum_le : ∑ z ∈ s, ‖cylinderFockNormKernel α ν w₀ z‖ ^ 2 *
          Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ B :=
        (hsum.sum_le_tsum s (fun z _ ↦ by positivity)).trans hhi
      have hlow : (s.card : ℝ) * (c₁ / 2) ^ 2 ≤ B := by
        calc (s.card : ℝ) * (c₁ / 2) ^ 2
            = ∑ _ ∈ s, (c₁ / 2) ^ 2 := by simp
          _ ≤ ∑ z ∈ s, ‖cylinderFockNormKernel α ν w₀ z‖ ^ 2 *
                Real.exp (-α * ‖(z : ℂ)‖ ^ 2) :=
              Finset.sum_le_sum fun z hz ↦ hball_lb w₀ z (Metric.mem_closedBall.mp (hs z hz))
          _ ≤ B := hsum_le
      exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hlow)
    have hsub_fin : (Z ∩ Metric.closedBall w₀ r₀).Finite := by
      by_contra hinf
      have hinf' : (Z ∩ Metric.closedBall w₀ r₀).Infinite := hinf
      obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq (M_ball + 1)
      let f : s → Z := fun x ↦ ⟨x.1, (hs_sub x.2).1⟩
      have hf_inj : Function.Injective f := fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : Z → ℂ) h)
      let sZ : Finset Z := s.attach.image f
      have hsZ_card : sZ.card = M_ball + 1 := by
        calc sZ.card = s.attach.card := Finset.card_image_of_injective s.attach hf_inj
          _ = s.card := Finset.card_attach
          _ = M_ball + 1 := hs_card
      have hle := hfin_bound sZ (fun z hz ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        exact (hs_sub x.2).2)
      omega
    refine ⟨hsub_fin, ?_⟩
    let f : hsub_fin.toFinset → Z := fun x ↦ ⟨x.1, (hsub_fin.mem_toFinset.mp x.2).1⟩
    have hf_inj : Function.Injective f := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : Z → ℂ) h)
    let sZ : Finset Z := hsub_fin.toFinset.attach.image f
    have hsZ_card : sZ.card = (Z ∩ Metric.closedBall w₀ r₀).ncard := by
      calc sZ.card = hsub_fin.toFinset.attach.card :=
            Finset.card_image_of_injective hsub_fin.toFinset.attach hf_inj
        _ = hsub_fin.toFinset.card := Finset.card_attach
        _ = (Z ∩ Metric.closedBall w₀ r₀).ncard :=
            (Set.ncard_eq_toFinset_card _ hsub_fin).symm
    calc (Z ∩ Metric.closedBall w₀ r₀).ncard = sZ.card := hsZ_card.symm
      _ ≤ M_ball := hfin_bound sZ fun z hz ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
          exact (hsub_fin.mem_toFinset.mp x.2).2
  let baseBox : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2}
  have hbase_comp : IsCompact baseBox := by
    have heq : baseBox = Complex.equivRealProdCLM.symm ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext z; simp only [baseBox, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩, ?_⟩
      · apply Complex.ext <;> simp
      · rintro ⟨x, y, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_self, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add]
        exact ⟨h1, h2, h3, h4⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  obtain ⟨centers, hcenters⟩ := hbase_comp.elim_finite_subcover
    (fun c : ℂ ↦ Metric.ball c r₀) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self hr₀⟩)
  refine (hasBoundedStripCounts_def Z).mpr ⟨hZ_sub, centers.card * M_ball, fun w _ ↦ ?_⟩
  have hsub : Z ∩ stripRect w 1 ⊆
      ⋃ c ∈ centers, (Z ∩ Metric.closedBall ((w.im : ℂ) * Complex.I + c) r₀) := by
    intro z ⟨hzZ, hz_rect⟩
    rw [mem_stripRect_iff] at hz_rect
    let u : ℂ := z - (w.im : ℂ) * Complex.I
    have hu_base : u ∈ baseBox := by
      simp only [baseBox, u, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_self, sub_zero, mem_ofPred_eq]
      exact ⟨hz_rect.1.1, hz_rect.1.2.le, by linarith [hz_rect.2.1], by linarith [hz_rect.2.2]⟩
    obtain ⟨c, hcs, huc⟩ := mem_iUnion₂.mp (hcenters hu_base)
    refine mem_iUnion₂.mpr ⟨c, hcs, hzZ, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : z - ((w.im : ℂ) * Complex.I + c) = u - c := by dsimp [u]; ring
    rw [heq, ← dist_eq_norm]
    exact (Metric.mem_ball.mp huc).le
  have hfin_u : (⋃ c ∈ centers, (Z ∩ Metric.closedBall ((w.im : ℂ) * Complex.I + c) r₀)).Finite :=
    centers.finite_toSet.biUnion fun c _ ↦ (hball_count _).1
  refine ⟨hfin_u.subset hsub, (ncard_le_ncard hsub hfin_u).trans ?_⟩
  calc (⋃ c ∈ centers, (Z ∩ Metric.closedBall ((w.im : ℂ) * Complex.I + c) r₀)).ncard
      ≤ ∑ c ∈ centers, (Z ∩ Metric.closedBall ((w.im : ℂ) * Complex.I + c) r₀).ncard :=
        ncard_finset_biUnion_le centers _ fun c _ ↦ (hball_count _).1
    _ ≤ ∑ _ ∈ centers, M_ball := Finset.sum_le_sum fun c _ ↦ (hball_count _).2
    _ = centers.card * M_ball := by simp

/-! ### 3. Lemma 1 (`\label{limits}`): Stability of `F_{2,\nu}^\alpha` Sampling Under Weak Limits -/

private lemma tsum_split_im_lt (Zn : Set ℂ) (R : ℝ) (g : ℂ → ℝ)
    (hsum : Summable (fun z : Zn ↦ g z)) :
    (∑' z : {z ∈ Zn | |z.im| < R}, g z) + (∑' z : {z ∈ Zn | R ≤ |z.im|}, g z) =
      ∑' z : Zn, g z := by
  classical
  have hinj1 : Function.Injective (Set.inclusion (fun _ (h : _ ∈ {z ∈ Zn | |z.im| < R}) ↦ h.1)) :=
    Set.inclusion_injective _
  have hinj2 : Function.Injective (Set.inclusion (fun _ (h : _ ∈ {z ∈ Zn | R ≤ |z.im|}) ↦ h.1)) :=
    Set.inclusion_injective _
  have hsum_m : Summable (fun z : {z ∈ Zn | |z.im| < R} ↦ g z) := hsum.comp_injective hinj1
  have hsum_t : Summable (fun z : {z ∈ Zn | R ≤ |z.im|} ↦ g z) := hsum.comp_injective hinj2
  rw [tsum_subtype {z ∈ Zn | |z.im| < R} g, tsum_subtype {z ∈ Zn | R ≤ |z.im|} g,
    tsum_subtype Zn g,
    ← (summable_subtype_iff_indicator.mp hsum_m).tsum_add
      (summable_subtype_iff_indicator.mp hsum_t)]
  congr 1; ext z
  by_cases hz : z ∈ Zn
  · by_cases him : |z.im| < R
    · have hm : z ∈ {z ∈ Zn | |z.im| < R} := ⟨hz, him⟩
      have ht : z ∉ {z ∈ Zn | R ≤ |z.im|} := fun h ↦ not_lt.mpr h.2 him
      simp [hz, hm, ht]
    · have hm : z ∉ {z ∈ Zn | |z.im| < R} := fun h ↦ him h.2
      have ht : z ∈ {z ∈ Zn | R ≤ |z.im|} := ⟨hz, not_lt.mp him⟩
      simp [hz, hm, ht]
  · have hm : z ∉ {z ∈ Zn | |z.im| < R} := fun h ↦ hz h.1
    have ht : z ∉ {z ∈ Zn | R ≤ |z.im|} := fun h ↦ hz h.1
    simp [hz, hm, ht]

/-- **Lemma 1 (`\label{limits}` of `arXiv:2412.21094v2`, optimal constant form)**: if
`ZSeq n` are uniformly `δ`-separated (`0 < δ`) sets with uniform lower `L²`-sampling constant `M₀`
in `CylinderFockSpace α ν` (`HasCylinderLowerSamplingConst α ν (ZSeq n) M₀`) and
`IsCylinderWeakLimit ZSeq Z₀`, then `HasCylinderLowerSamplingConst α ν Z₀ M₀`. -/
theorem HasCylinderLowerSamplingConst.of_isCylinderWeakLimit {α ν δ M₀ : ℝ} [hα : Fact (0 < α)]
    (hδ : 0 < δ) {ZSeq : ℕ → Set ℂ} {Z₀ : Set ℂ}
    (hsep : ∀ n, Metric.IsUniformlyDiscreteWith δ (cylinderLift (ZSeq n)))
    (hsamp : ∀ n, HasCylinderLowerSamplingConst α ν (ZSeq n) M₀)
    (hlim : IsCylinderWeakLimit ZSeq Z₀) :
    HasCylinderLowerSamplingConst α ν Z₀ M₀ := by
  classical
  have hpos : 0 < α := hα.out
  have hM₀ : 0 < M₀ := (hasCylinderLowerSamplingConst_def α ν (ZSeq 0) M₀ ▸ hsamp 0).1
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'le : δ' ≤ δ := min_le_left _ _
  have hsep' : ∀ n, Metric.IsUniformlyDiscreteWith δ' (cylinderLift (ZSeq n)) := fun n ↦
    Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ', fun x hx y hy hne ↦
      hδ'le.trans ((Metric.isUniformlyDiscreteWith_iff.mp (hsep n)).2 x hx y hy hne)⟩
  rw [hasCylinderLowerSamplingConst_def]
  refine ⟨hM₀, fun F hsum_Z₀ ↦ ?_⟩
  by_cases hF0 : F = 0
  · subst hF0; simp
  let A : ℝ := (M₀ ^ 2)⁻¹
  have hA : 0 < A := inv_pos.mpr (sq_pos_of_pos hM₀)
  let g : ℂ → ℝ := fun ζ ↦ ‖F ζ‖ ^ 2 * Real.exp (-α * ‖ζ‖ ^ 2)
  have hg_nn : ∀ ζ : ℂ, 0 ≤ g ζ := fun _ ↦ by positivity
  have hg_int : IntegrableOn g cylinderStrip volume := by
    simpa [g, smul_eq_mul, mul_comm] using
      (integrable_cylinderGaussianMeasure_iff α).mp F.integrable_norm_sq
  let C_tail : ℝ := 3 * (α / Real.pi) * (Real.exp (α * (δ' / 2) ^ 2) / (α * (δ' / 2) ^ 2))
  have hC_tail : 0 < C_tail := by dsimp [C_tail]; positivity
  let L : ℝ := Real.exp (2 * α) + α
  have hL : 0 < L := by dsimp [L]; positivity
  let C₂ : ℝ := cylinderFockPointwiseConst α
  have hC₂ : 0 < C₂ := cylinderFockPointwiseConst_pos α
  have hF_inf : MemCylinderFockInf α ν (F : ℂ → ℂ) := MemCylinderFockInf.of_cylinderFockSpace F
  have hF_inf_le : cylinderFockInfNorm α (F : ℂ → ℂ) ≤ C₂ * ‖F‖ := by
    rw [cylinderFockInfNorm_def]
    refine Real.sSup_le (fun _ ⟨u, _, heq⟩ ↦ ?_) (by positivity)
    rw [← heq]
    calc ‖F u‖ * Real.exp (-(α / 2) * ‖u‖ ^ 2)
        ≤ (C₂ * Real.exp (α / 2 * ‖u‖ ^ 2) * ‖F‖) * Real.exp (-(α / 2) * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (F.norm_apply_le u) (Real.exp_pos _).le
      _ = (C₂ * ‖F‖) * (Real.exp (α / 2 * ‖u‖ ^ 2) * Real.exp (-(α / 2) * ‖u‖ ^ 2)) := by ring
      _ = C₂ * ‖F‖ := by rw [← Real.exp_add]; simp
  let K_lip : ℝ := (2 * C₂ * ‖F‖) * (L * C₂ * ‖F‖) + 1
  have hK_lip : 0 < K_lip := by dsimp [K_lip]; positivity
  have hA_le : A * ‖F‖ ^ 2 ≤ ∑' ζ : Z₀, g ζ := by
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    let η : ℝ := min (1 / 2) (τ / (A * ‖F‖ ^ 2 + 1))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_err : η * (A * ‖F‖ ^ 2) ≤ τ := by
      calc η * (A * ‖F‖ ^ 2)
          ≤ (τ / (A * ‖F‖ ^ 2 + 1)) * (A * ‖F‖ ^ 2 + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
        _ = τ := div_mul_cancel₀ _ (by positivity)
    let band : ℕ → Set ℂ := fun m ↦ {ζ ∈ cylinderStrip | (m : ℝ) - δ' / 2 ≤ |ζ.im|}
    have hband_meas : ∀ m : ℕ, MeasurableSet (band m) := fun _ ↦
      measurableSet_cylinderStrip.inter
        (measurableSet_Ici.preimage (continuous_abs.comp continuous_im).measurable)
    have hband_anti : Antitone band := fun m₁ m₂ hm ζ ⟨h1, h2⟩ ↦
      ⟨h1, by have : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm; linarith⟩
    have hband_inter : (⋂ m : ℕ, band m) = ∅ := by
      ext ζ; simp only [band, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨m, hm⟩ := exists_nat_gt (|ζ.im| + δ' / 2)
      linarith [(hall m).2]
    have htend_tail : Tendsto (fun m : ℕ ↦ ∫ ζ in band m, g ζ) atTop (𝓝 0) := by
      have h0 : (∫ ζ in (∅ : Set ℂ), g ζ) = 0 := by simp
      rw [← h0, ← hband_inter]
      exact tendsto_setIntegral_of_antitone hband_meas hband_anti
        ⟨0, hg_int.mono_set (fun ζ (h : ζ ∈ band 0) ↦ h.1)⟩
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend_tail
      (((η / 2) * A * ‖F‖ ^ 2) / C_tail) (by positivity)
    let m : ℕ := max M₁ 1
    let R : ℝ := (m : ℝ)
    have hR : 0 < R := by dsimp [R, m]; positivity
    have htail_int : C_tail * ∫ ζ in band m, g ζ ≤ (η / 2) * A * ‖F‖ ^ 2 := by
      have hd := hM₁ m (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (hband_meas m)
        fun ζ _ ↦ hg_nn ζ)] at hd
      calc C_tail * ∫ ζ in band m, g ζ ≤ C_tail * (((η / 2) * A * ‖F‖ ^ 2) / C_tail) :=
            mul_le_mul_of_nonneg_left hd.le hC_tail.le
        _ = (η / 2) * A * ‖F‖ ^ 2 := mul_div_cancel₀ _ hC_tail.ne'
    obtain ⟨M_box, hM_box⟩ := exists_box_card_bound hδ' m
    let ε : ℝ := min (min (δ' / 3) (1 / 2))
      (((η / 2) * A / ((M_box : ℝ) + 1) * ‖F‖ ^ 2) / K_lip)
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨N, hN⟩ := hlim.2.2 R hR ε hε
    let Zn := ZSeq N
    have hZn_sub : Zn ⊆ cylinderStrip := hlim.2.1 N
    obtain ⟨hsum_all, _⟩ := tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith
      (α := α) (ν := ν) hδ' hδ'1 hZn_sub (hsep' N) F
    have hlo_N : A * ‖F‖ ^ 2 ≤ ∑' z : Zn, g z := by
      have hMsq : 0 < M₀ ^ 2 := sq_pos_of_pos hM₀
      calc A * ‖F‖ ^ 2
          ≤ A * (M₀ ^ 2 * ∑' z : Zn, g z) := mul_le_mul_of_nonneg_left
              ((hasCylinderLowerSamplingConst_def α ν Zn M₀ ▸ hsamp N).2 F hsum_all) hA.le
        _ = ∑' z : Zn, g z := by dsimp [A]; rw [← mul_assoc, inv_mul_cancel₀ hMsq.ne', one_mul]
    let tailSet : Set ℂ := {z ∈ Zn | R ≤ |z.im|}
    let midSet : Set ℂ := {z ∈ Zn | |z.im| < R}
    have htail_N := tsum_tail_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith
      (α := α) (ν := ν) hδ' hδ'1 hZn_sub (hsep' N) F R
    have hsum_split : (∑' z : midSet, g z) + (∑' z : tailSet, g z) = ∑' z : Zn, g z :=
      tsum_split_im_lt Zn R g hsum_all
    have hmid_lb : (1 - η / 2) * (A * ‖F‖ ^ 2) ≤ ∑' z : midSet, g z := by
      have h1 : ∑' z : tailSet, g z ≤ (η / 2) * A * ‖F‖ ^ 2 := by
        dsimp [band, R, g, C_tail] at htail_int
        exact htail_N.2.trans htail_int
      linarith [hlo_N, hsum_split]
    have hmid_sub_box : midSet ⊆ cylinderLift Zn ∩ stripCompactBox m := by
      intro z ⟨hzZ, hzim⟩
      obtain ⟨hx0, hx1⟩ := hZn_sub hzZ
      rw [abs_lt] at hzim
      refine ⟨subset_cylinderLift Zn hzZ, hx0, hx1.le, ?_, ?_⟩
      · dsimp [R] at hzim; push_cast; linarith
      · dsimp [R] at hzim; push_cast; linarith
    have hmid_fin : midSet.Finite := (hM_box (cylinderLift Zn) (hsep' N)).1.subset hmid_sub_box
    have hmid_card : midSet.ncard ≤ M_box :=
      (ncard_le_ncard hmid_sub_box (hM_box (cylinderLift Zn) (hsep' N)).1).trans
        (hM_box (cylinderLift Zn) (hsep' N)).2
    have hex_near : ∀ z : midSet, ∃ p : Z₀ × ℤ, dist (z : ℂ) ((p.1 : ℂ) + (p.2 : ℂ)) < ε := by
      intro z
      obtain ⟨ζ, hζ, k, hk⟩ := (hN N le_rfl).1 z.1 z.2.1 z.2.2.le
      exact ⟨(⟨ζ, hζ⟩, k), hk⟩
    choose matchFn hmatch using hex_near
    have hζ_inj : Function.Injective (fun z : midSet ↦ (matchFn z).1) := by
      intro z₁ z₂ heq
      dsimp only at heq
      by_contra hne
      let ζ : ℂ := ((matchFn z₂).1 : ℂ)
      let k₁ : ℤ := (matchFn z₁).2
      let k₂ : ℤ := (matchFn z₂).2
      have h1 : dist ((z₁ : ℂ) - (k₁ : ℂ)) ζ < ε := by
        have h := hmatch z₁; rw [heq] at h
        simpa only [dist_eq_norm, show (z₁ : ℂ) - (k₁ : ℂ) - ζ =
          (z₁ : ℂ) - (ζ + (k₁ : ℂ)) by ring] using h
      have h2 : dist ζ ((z₂ : ℂ) - (k₂ : ℂ)) < ε := by
        have h := hmatch z₂
        rw [dist_comm] at h
        simpa only [dist_eq_norm, show ζ - ((z₂ : ℂ) - (k₂ : ℂ)) =
          (ζ + (k₂ : ℂ)) - (z₂ : ℂ) by ring] using h
      have htri : dist ((z₁ : ℂ) - (k₁ : ℂ)) ((z₂ : ℂ) - (k₂ : ℂ)) < δ' := by
        calc dist ((z₁ : ℂ) - (k₁ : ℂ)) ((z₂ : ℂ) - (k₂ : ℂ))
            ≤ dist ((z₁ : ℂ) - (k₁ : ℂ)) ζ + dist ζ ((z₂ : ℂ) - (k₂ : ℂ)) := dist_triangle _ _ _
          _ < ε + ε := add_lt_add h1 h2
          _ ≤ 2 * (δ' / 3) := by
              have : ε ≤ δ' / 3 := (min_le_left _ _).trans (min_le_left _ _)
              linarith
          _ < δ' := by linarith
      have hu₁ : (z₁ : ℂ) - (k₁ : ℂ) ∈ cylinderLift Zn :=
        mem_cylinderLift_iff.mpr ⟨z₁.1, z₁.2.1, -k₁, by simp [sub_eq_add_neg]⟩
      have hu₂ : (z₂ : ℂ) - (k₂ : ℂ) ∈ cylinderLift Zn :=
        mem_cylinderLift_iff.mpr ⟨z₂.1, z₂.2.1, -k₂, by simp [sub_eq_add_neg]⟩
      have hu_eq : (z₁ : ℂ) - (k₁ : ℂ) = (z₂ : ℂ) - (k₂ : ℂ) := by
        by_contra hune
        have hsep_pair := (Metric.isUniformlyDiscreteWith_iff.mp (hsep' N)).2 _ hu₁ _ hu₂ hune
        linarith
      have hre : (z₁ : ℂ).re - (z₂ : ℂ).re = ((k₁ - k₂ : ℤ) : ℝ) := by
        have := congrArg Complex.re hu_eq
        simp only [sub_re, intCast_re] at this; push_cast; linarith
      have hz₁s := hZn_sub z₁.2.1
      have hz₂s := hZn_sub z₂.2.1
      have hk_eq : k₁ = k₂ := by
        have hlt1 : (k₁ - k₂ : ℤ) < 1 := by
          exact_mod_cast (by linarith [hz₁s.2, hz₂s.1] : ((k₁ - k₂ : ℤ) : ℝ) < 1)
        have hgt1 : (-1 : ℤ) < k₁ - k₂ := by
          exact_mod_cast (by linarith [hz₁s.1, hz₂s.2] : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ))
        omega
      apply hne; apply Subtype.ext
      rw [hk_eq] at hu_eq; exact sub_left_inj.mp hu_eq
    have hg_term_le : ∀ z : midSet,
        g z ≤ g (matchFn z).1 + ((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2 := by
      intro z
      let ζ : ℂ := (matchFn z).1
      let k : ℤ := (matchFn z).2
      have hd : dist (z : ℂ) (ζ + (k : ℂ)) < ε := hmatch z
      have hnorm_le : ‖(z : ℂ) - (ζ + (k : ℂ))‖ ≤ 1 := by
        rw [← dist_eq_norm]
        exact hd.le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num))
      have hosc := hF_inf.norm_mul_exp_sub_le hpos hnorm_le
      rw [norm_mul_exp_add_int_of_isCylinderQuasiPeriodic F.isCylinderQuasiPeriodic ζ k] at hosc
      let a : ℝ := ‖F z‖ * Real.exp (-(α / 2) * ‖(z : ℂ)‖ ^ 2)
      let b : ℝ := ‖F ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2)
      have ha_nn : 0 ≤ a := by positivity
      have hb_nn : 0 ≤ b := by positivity
      have ha_le : a ≤ C₂ * ‖F‖ := (hF_inf.norm_mul_exp_le z).trans hF_inf_le
      have hb_le : b ≤ C₂ * ‖F‖ := (hF_inf.norm_mul_exp_le ζ).trans hF_inf_le
      have hab_diff : a - b ≤ (L * C₂ * ‖F‖) * ε := by
        calc a - b ≤ |a - b| := le_abs_self _
          _ ≤ L * cylinderFockInfNorm α (F : ℂ → ℂ) * ‖(z : ℂ) - (ζ + (k : ℂ))‖ := hosc
          _ ≤ (L * C₂ * ‖F‖) * dist (z : ℂ) (ζ + (k : ℂ)) := by
              rw [dist_eq_norm]
              exact mul_le_mul_of_nonneg_right
                ((mul_assoc L C₂ ‖F‖) ▸ mul_le_mul_of_nonneg_left hF_inf_le hL.le)
                (norm_nonneg _)
          _ ≤ (L * C₂ * ‖F‖) * ε := mul_le_mul_of_nonneg_left hd.le (by positivity)
      have hsq_diff : g z - g ζ ≤ ((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2 := by
        have hga : g z = a ^ 2 := by
          dsimp [g, a]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        have hgb : g ζ = b ^ 2 := by
          dsimp [g, b]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        rw [hga, hgb]
        have hmax : a - b ≤ max (a - b) 0 := le_max_left _ _
        have hmax_nn : 0 ≤ max (a - b) 0 := le_max_right _ _
        calc a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
          _ ≤ (a + b) * max (a - b) 0 := mul_le_mul_of_nonneg_left hmax (by positivity)
          _ ≤ (2 * C₂ * ‖F‖) * max (a - b) 0 :=
              mul_le_mul_of_nonneg_right (by linarith) hmax_nn
          _ ≤ (2 * C₂ * ‖F‖) * ((L * C₂ * ‖F‖) * ε) :=
              mul_le_mul_of_nonneg_left (max_le hab_diff (by positivity)) (by positivity)
          _ ≤ K_lip * ε := by
              dsimp [K_lip]; nlinarith [mul_nonneg (by positivity : 0 ≤ L * C₂ * ‖F‖) hε.le]
          _ ≤ K_lip * ((((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2) / K_lip) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hK_lip.le
          _ = ((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2 := mul_div_cancel₀ _ hK_lip.ne'
      linarith
    have : Fintype midSet := hmid_fin.fintype
    have hsum_mid_eq : ∑' z : midSet, g z = ∑ z : midSet, g z := tsum_fintype _
    let imgZ₀ : Finset Z₀ := Finset.univ.image (fun z : midSet ↦ (matchFn z).1)
    have hsum_step1 : ∑ z : midSet, g z ≤
        (∑ ζ ∈ imgZ₀, g ζ) +
          (midSet.ncard : ℝ) * (((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2) := by
      calc ∑ z : midSet, g z
          ≤ ∑ z : midSet, (g (matchFn z).1 +
              ((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2) :=
            Finset.sum_le_sum fun z _ ↦ hg_term_le z
        _ = (∑ z : midSet, g (matchFn z).1) +
              (Fintype.card midSet : ℝ) * (((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (∑ ζ ∈ imgZ₀, g ζ) +
              (midSet.ncard : ℝ) * (((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2) := by
            rw [Set.ncard_eq_toFinset_card _ hmid_fin, Set.Finite.card_toFinset]
            have himg_eq : ∑ ζ ∈ imgZ₀, g ζ = ∑ z : midSet, g (matchFn z).1 :=
              Finset.sum_image fun z₁ _ z₂ _ h ↦ hζ_inj h
            rw [himg_eq]
    have hsum_Z₀_lb : ∑ ζ ∈ imgZ₀, g ζ ≤ ∑' ζ : Z₀, g ζ :=
      hsum_Z₀.sum_le_tsum imgZ₀ fun _ _ ↦ hg_nn _
    have hmid_err : (midSet.ncard : ℝ) * (((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2) ≤
        (η / 2) * A * ‖F‖ ^ 2 := by
      have hcard_r : (midSet.ncard : ℝ) ≤ (M_box : ℝ) + 1 := by
        have : (midSet.ncard : ℝ) ≤ (M_box : ℝ) := Nat.cast_le.mpr hmid_card
        linarith
      calc (midSet.ncard : ℝ) * (((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2)
          ≤ ((M_box : ℝ) + 1) * (((η / 2) * A / ((M_box : ℝ) + 1)) * ‖F‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (η / 2) * A * ‖F‖ ^ 2 := by field_simp [(by positivity : (M_box : ℝ) + 1 ≠ 0)]
    linarith
  have hMsq : 0 < M₀ ^ 2 := sq_pos_of_pos hM₀
  calc ‖F‖ ^ 2 = M₀ ^ 2 * (A * ‖F‖ ^ 2) := by
        dsimp [A]; rw [← mul_assoc, mul_inv_cancel₀ hMsq.ne', one_mul]
    _ ≤ M₀ ^ 2 * ∑' ζ : Z₀, g ζ := mul_le_mul_of_nonneg_left hA_le hMsq.le

/-- **Lemma 1 (`\label{limits}` of `arXiv:2412.21094v2`)**: if `ZSeq n` are uniformly
`δ`-separated (`0 < δ`) sets with uniform lower `L²`-sampling constant `M₀` in
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` and `IsCylinderWeakLimit ZSeq Z₀`, then `Z₀`
is also a sampling set for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem IsCylinderFockSamplingSet.of_isCylinderWeakLimit {α ν δ M₀ : ℝ} [hα : Fact (0 < α)]
    (hδ : 0 < δ) {ZSeq : ℕ → Set ℂ} {Z₀ : Set ℂ}
    (hsep : ∀ n, Metric.IsUniformlyDiscreteWith δ (cylinderLift (ZSeq n)))
    (hsamp : ∀ n, HasCylinderLowerSamplingConst α ν (ZSeq n) M₀)
    (hlim : IsCylinderWeakLimit ZSeq Z₀) :
    IsCylinderFockSamplingSet α ν Z₀ := by
  have hlo := HasCylinderLowerSamplingConst.of_isCylinderWeakLimit hδ hsep hsamp hlim
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hZ₀_sep' : Metric.IsUniformlyDiscreteWith δ' (cylinderLift Z₀) :=
    Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ', fun x hx y hy hne ↦ (min_le_left δ 1).trans
      ((Metric.isUniformlyDiscreteWith_iff.mp (hlim.isUniformlyDiscreteWith hsep)).2 x hx y hy hne)⟩
  let B₀ : ℝ := 3 * (α / Real.pi) * (Real.exp (α * (δ' / 2) ^ 2) / (α * (δ' / 2) ^ 2))
  have hB₀ : 0 < B₀ := by dsimp [B₀]; have := hα.out; positivity
  exact hlo.isCylinderFockSamplingSet_of_bessel hlim.1 hB₀
    (tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith hδ' hδ'1 hlim.1 hZ₀_sep')

/-- **Lemma 1 (`\label{limits}` of `arXiv:2412.21094v2`, quantitative lower semicontinuity)**:
if `ZSeq n` are uniformly `δ`-separated (`0 < δ`) `L²`-sampling sets converging weakly to `Z₀`
with `IsCoboundedUnder (· ≥ ·)` lower constants, then `Z₀` is sampling and
`M_2^-(Z₀, α) ≤ liminf_{n → ∞} M_2^-(ZSeq n, α)`. -/
theorem cylinderSamplingLowerConst_le_liminf_of_isCylinderWeakLimit {α ν δ : ℝ}
    [hα : Fact (0 < α)] (hδ : 0 < δ) {ZSeq : ℕ → Set ℂ} {Z₀ : Set ℂ}
    (hsep : ∀ n, Metric.IsUniformlyDiscreteWith δ (cylinderLift (ZSeq n)))
    (hsamp : ∀ n, ∃ M, HasCylinderLowerSamplingConst α ν (ZSeq n) M)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ cylinderSamplingLowerConst α ν (ZSeq n)))
    (hlim : IsCylinderWeakLimit ZSeq Z₀) :
    IsCylinderFockSamplingSet α ν Z₀ ∧
      cylinderSamplingLowerConst α ν Z₀ ≤
        liminf (fun n ↦ cylinderSamplingLowerConst α ν (ZSeq n)) atTop := by
  have hle_M : ∀ M₀ : ℝ,
      liminf (fun n ↦ cylinderSamplingLowerConst α ν (ZSeq n)) atTop < M₀ →
      IsCylinderFockSamplingSet α ν Z₀ ∧ HasCylinderLowerSamplingConst α ν Z₀ M₀ := by
    intro M₀ hM₀
    obtain ⟨φ, hφ_mono, hφ_lt⟩ :=
      extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (hu := hcobdd) hM₀)
    have hlim_sub : IsCylinderWeakLimit (ZSeq ∘ φ) Z₀ := by
      refine ⟨hlim.1, fun k ↦ hlim.2.1 (φ k), fun R hR ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hlim.2.2 R hR ε hε
      exact ⟨N, fun k hk ↦ hN (φ k) (hk.trans (hφ_mono.id_le k))⟩
    have hsamp_sub : ∀ k, HasCylinderLowerSamplingConst α ν ((ZSeq ∘ φ) k) M₀ := fun k ↦
      exists_hasCylinderLowerSamplingConst_of_lt (hsamp (φ k)) (hφ_lt k)
    refine ⟨IsCylinderFockSamplingSet.of_isCylinderWeakLimit hδ (fun k ↦ hsep (φ k)) hsamp_sub
        hlim_sub,
      HasCylinderLowerSamplingConst.of_isCylinderWeakLimit hδ (fun k ↦ hsep (φ k)) hsamp_sub
        hlim_sub⟩
  refine ⟨(hle_M _ (lt_add_one _)).1, le_of_forall_gt_imp_ge_of_dense fun M₀ hM₀ ↦ ?_⟩
  exact cylinderSamplingLowerConst_le_of_has (hle_M M₀ hM₀).2

/-! ### 4. Lemma 2 (`\label{samp-weak-uniqueness}`): Sampling in `F_{\infty,\nu}^\alpha`
vs. Uniqueness on `W(Z)` -/

/-- Uniqueness set for `\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`: every
`F \in \mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` vanishing on `Z` is identically
zero. -/
def IsCylinderFockInfUniquenessSet (α ν : ℝ) (Z : Set ℂ) : Prop :=
  Z ⊆ cylinderStrip ∧
    ∀ F : ℂ → ℂ, MemCylinderFockInf α ν F → (∀ z ∈ Z, F z = 0) → F = 0

theorem isCylinderFockInfUniquenessSet_def (α ν : ℝ) (Z : Set ℂ) :
    IsCylinderFockInfUniquenessSet α ν Z =
      (Z ⊆ cylinderStrip ∧
        ∀ F : ℂ → ℂ, MemCylinderFockInf α ν F → (∀ z ∈ Z, F z = 0) → F = 0) := by
  unfold IsCylinderFockInfUniquenessSet; rfl

/-- **Lemma 2 (`\label{samp-weak-uniqueness}`, sufficiency direction, `L758`–`L820` of
`arXiv:2412.21094v2`)**: if `Z` is separated (`IsCylinderSeparated Z`) and every cylindrical weak
limit `Z₀ \in W(Z)` is a set of uniqueness for
`\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`, then `Z` is a sampling set for
`\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem IsCylinderFockInfSamplingSet.of_forall_weakLimit_uniqueness {α ν : ℝ} (hα : 0 < α)
    {Z : Set ℂ} (hZ_sep : IsCylinderSeparated Z)
    (huniq : ∀ Z₀ : Set ℂ, IsCylinderWeakLimitSet α Z Z₀ → IsCylinderFockInfUniquenessSet α ν Z₀) :
    IsCylinderFockInfSamplingSet α ν Z := by
  obtain ⟨hZ_sub, δ, hZ_ud⟩ := (isCylinderSeparated_def Z).mp hZ_sep
  have hδ : 0 < δ := (Metric.isUniformlyDiscreteWith_iff.mp hZ_ud).1
  by_contra hnot
  rw [isCylinderFockInfSamplingSet_def] at hnot
  have hex_H : ∀ n : ℕ, ∃ H : ℂ → ℂ, MemCylinderFockInf α ν H ∧
      ((n + 1 : ℝ)) * cylinderSampleInfNorm α Z H < cylinderFockInfNorm α H := by
    intro n
    by_contra hall; push Not at hall
    exact hnot ⟨hZ_sub, (n + 1 : ℝ), by positivity, hall⟩
  choose H hH_mem hH_lt using hex_H
  have hH_pos : ∀ n : ℕ, 0 < cylinderFockInfNorm α (H n) := fun n ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) (cylinderSampleInfNorm_nonneg α Z (H n))) (hH_lt n)
  let F : ℕ → ℂ → ℂ := fun n z ↦ ((cylinderFockInfNorm α (H n) : ℝ) : ℂ)⁻¹ * H n z
  have hnorm_inv : ∀ n : ℕ, ‖((cylinderFockInfNorm α (H n) : ℝ) : ℂ)⁻¹‖ =
      (cylinderFockInfNorm α (H n))⁻¹ := fun n ↦ by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hH_pos n)]
  have hsSup_mul : ∀ (c : ℝ) (S : Set ℝ), 0 < c → S.Nonempty → (∀ x ∈ S, 0 ≤ x) → BddAbove S →
      sSup ((fun x ↦ c * x) '' S) = c * sSup S := by
    intro c S hc hne hnn hbdd
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (mul_nonneg hc.le (Real.sSup_nonneg hnn))
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc.le
    · rw [← le_div_iff₀' hc]
      have hdiv_nn : 0 ≤ sSup ((fun x ↦ c * x) '' S) / c :=
        div_nonneg (Real.sSup_nonneg (by rintro _ ⟨x, hx, rfl⟩; exact mul_nonneg hc.le (hnn x hx)))
          hc.le
      refine Real.sSup_le (fun x hx ↦ (le_div_iff₀' hc).mpr ?_) hdiv_nn
      exact le_csSup (Monotone.map_bddAbove (monotone_id.const_mul hc.le) hbdd) ⟨x, hx, rfl⟩
  have hF_mem : ∀ n : ℕ, MemCylinderFockInf α ν (F n) := by
    intro n
    let c : ℝ := (cylinderFockInfNorm α (H n))⁻¹
    have hc : 0 < c := inv_pos.mpr (hH_pos n)
    refine ⟨(hH_mem n).1.const_mul _, fun z k ↦ ?_, ?_⟩
    · dsimp [F]; rw [(hH_mem n).2.1 z k]; ring
    · obtain ⟨M, hM⟩ := (hH_mem n).2.2
      refine ⟨c * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      dsimp [F, c]; rw [norm_mul, hnorm_inv n, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hz)) hc.le
  have hF_norm : ∀ n : ℕ, cylinderFockInfNorm α (F n) = 1 := by
    intro n
    rw [cylinderFockInfNorm_def]
    let c : ℝ := (cylinderFockInfNorm α (H n))⁻¹
    have hc : 0 < c := inv_pos.mpr (hH_pos n)
    have himg : (fun z : ℂ ↦ ‖F n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip =
        (fun x ↦ c * x) ''
          ((fun z : ℂ ↦ ‖H n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip) := by
      ext r; simp only [F, c, mem_image, norm_mul, hnorm_inv n]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by ring⟩
    obtain ⟨M, hM⟩ := (hH_mem n).2.2
    have hne_strip :
        ((fun z : ℂ ↦ ‖H n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip).Nonempty :=
      ⟨‖H n 0‖ * Real.exp (-(α / 2) * ‖(0 : ℂ)‖ ^ 2), ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩⟩
    have hnn_strip : ∀ r ∈ (fun z : ℂ ↦ ‖H n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip,
        0 ≤ r := by
      rintro _ ⟨z, _, rfl⟩; positivity
    rw [himg, hsSup_mul c _ hc hne_strip hnn_strip ⟨M, hM⟩,
      ← cylinderFockInfNorm_def, inv_mul_cancel₀ (hH_pos n).ne']
  have hF_samp : ∀ n : ℕ, cylinderSampleInfNorm α Z (F n) < 1 / (n + 1 : ℝ) := by
    intro n
    by_cases hZ_ne : Z.Nonempty
    · rw [cylinderSampleInfNorm_def]
      let c : ℝ := (cylinderFockInfNorm α (H n))⁻¹
      have hc : 0 < c := inv_pos.mpr (hH_pos n)
      have himg : (fun z : ℂ ↦ ‖F n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' Z =
          (fun x ↦ c * x) '' ((fun z : ℂ ↦ ‖H n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' Z) := by
        ext r; simp only [F, c, mem_image, norm_mul, hnorm_inv n]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by ring⟩
      obtain ⟨M, hM⟩ := (hH_mem n).2.2
      have hbdd : BddAbove ((fun z : ℂ ↦ ‖H n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' Z) := by
        refine ⟨M, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact hM (mem_image_of_mem _ (hZ_sub hz))
      have hnn_Z : ∀ r ∈ (fun z : ℂ ↦ ‖H n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' Z, 0 ≤ r := by
        rintro _ ⟨z, _, rfl⟩; positivity
      rw [himg, hsSup_mul c _ hc (hZ_ne.image _) hnn_Z hbdd, ← cylinderSampleInfNorm_def]
      have h1 : (n + 1 : ℝ) * ((cylinderFockInfNorm α (H n))⁻¹ *
          cylinderSampleInfNorm α Z (H n)) < 1 := by
        calc (n + 1 : ℝ) * ((cylinderFockInfNorm α (H n))⁻¹ * cylinderSampleInfNorm α Z (H n))
            = (cylinderFockInfNorm α (H n))⁻¹ *
                ((n + 1 : ℝ) * cylinderSampleInfNorm α Z (H n)) := by ring
          _ < (cylinderFockInfNorm α (H n))⁻¹ * cylinderFockInfNorm α (H n) :=
              mul_lt_mul_of_pos_left (hH_lt n) (inv_pos.mpr (hH_pos n))
          _ = 1 := inv_mul_cancel₀ (hH_pos n).ne'
      exact (lt_div_iff₀' (by positivity : 0 < (n + 1 : ℝ))).mpr h1
    · rw [not_nonempty_iff_eq_empty] at hZ_ne
      rw [cylinderSampleInfNorm_def, hZ_ne, image_empty, Real.sSup_empty]
      positivity
  have hex_ξ : ∀ n : ℕ, ∃ ξ ∈ cylinderStrip,
      1 / 2 < ‖F n ξ‖ * Real.exp (-(α / 2) * ‖ξ‖ ^ 2) := by
    intro n
    have hlt : 1 / 2 < cylinderFockInfNorm α (F n) := by rw [hF_norm n]; norm_num
    rw [cylinderFockInfNorm_def] at hlt
    have hne : ((fun z : ℂ ↦ ‖F n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip).Nonempty :=
      ⟨‖F n 0‖ * Real.exp (-(α / 2) * ‖(0 : ℂ)‖ ^ 2), ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩⟩
    obtain ⟨_, ⟨ξ, hξ, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨ξ, hξ, hgt⟩
  choose ξ hξ_strip hξ_lb using hex_ξ
  let m : ℕ → ℤ := fun n ↦ ⌊(α / Real.pi) * (ξ n).im⌋
  let w : ℕ → ℂ := fun n ↦ ((ξ n).re : ℂ) + (((Real.pi / α) * (m n : ℝ) : ℝ) : ℂ) * Complex.I
  let G : ℕ → ℂ → ℂ := fun n ↦ cylinderWeylRaw α (-w n) (F n)
  have hw_im : ∀ n : ℕ, (w n).im = (Real.pi / α) * (m n : ℝ) := fun n ↦ by
    simp [w]
  have hG_mem : ∀ n : ℕ, MemCylinderFockInf α ν (G n) ∧ cylinderFockInfNorm α (G n) = 1 := by
    intro n
    have h1 := memCylinderFockInf_cylinderWeylRaw (hF_mem n) (-w n)
    have hnu : ν - (α / Real.pi) * (-w n).im = ν + (m n : ℝ) := by
      simp only [neg_im, hw_im n]; field_simp [hα.ne', Real.pi_pos.ne']; ring
    rw [hnu, memCylinderFockInf_add_int_nu (m n), hF_norm n] at h1
    exact h1
  let κ : ℕ → ℂ := fun n ↦ ξ n - w n
  have hκ_box : ∀ n : ℕ, κ n ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ Real.pi / α} := by
    intro n
    have hre : (κ n).re = 0 := by simp [κ, w]
    have him : (κ n).im = (ξ n).im - (Real.pi / α) * (m n : ℝ) := by simp [κ, hw_im n]
    have hfl_le : (m n : ℝ) ≤ (α / Real.pi) * (ξ n).im := Int.floor_le _
    have hfl_lt : (α / Real.pi) * (ξ n).im < (m n : ℝ) + 1 := Int.lt_floor_add_one _
    have hpa : 0 < Real.pi / α := div_pos Real.pi_pos hα
    have h1 : (Real.pi / α) * (m n : ℝ) ≤ (ξ n).im := by
      calc (Real.pi / α) * (m n : ℝ) ≤ (Real.pi / α) * ((α / Real.pi) * (ξ n).im) :=
            mul_le_mul_of_nonneg_left hfl_le hpa.le
        _ = (ξ n).im := by field_simp [hα.ne', Real.pi_pos.ne']
    have h2 : (ξ n).im ≤ (Real.pi / α) * ((m n : ℝ) + 1) := by
      calc (ξ n).im = (Real.pi / α) * ((α / Real.pi) * (ξ n).im) := by
            field_simp [hα.ne', Real.pi_pos.ne']
        _ ≤ (Real.pi / α) * ((m n : ℝ) + 1) := mul_le_mul_of_nonneg_left hfl_lt.le hpa.le
    simp only [mem_ofPred_eq, hre, him]
    exact ⟨le_rfl, zero_le_one, by linarith, by linarith⟩
  have hG_κ_lb : ∀ n : ℕ, 1 / 2 < ‖G n (κ n)‖ := by
    intro n
    have h1 := norm_cylinderWeylRaw_mul_exp α (-w n) (F n) (κ n)
    have heq : κ n - (-w n) = ξ n := by dsimp [κ]; ring
    rw [heq] at h1
    have hexp_le : Real.exp (-(α / 2) * ‖κ n‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖κ n‖])
    have hprod : 1 / 2 < ‖G n (κ n)‖ * Real.exp (-(α / 2) * ‖κ n‖ ^ 2) := by
      rw [h1]; exact hξ_lb n
    calc 1 / 2 < ‖G n (κ n)‖ * Real.exp (-(α / 2) * ‖κ n‖ ^ 2) := hprod
      _ ≤ ‖G n (κ n)‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = ‖G n (κ n)‖ := mul_one _
  obtain ⟨φ₁, G₀, hφ₁_mono, hG₀_mem, _, hG₀_lim⟩ :=
    montel_cylinderFockInf (fun n ↦ (hG_mem n).1) (fun n ↦ (hG_mem n).2.le)
  let κBox : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ Real.pi / α}
  have hκBox_comp : IsCompact κBox := by
    have heq : κBox = Complex.equivRealProdCLM.symm ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (Real.pi / α)) := by
      ext z; simp only [κBox, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩, ?_⟩
      · apply Complex.ext <;> simp
      · rintro ⟨x, y, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; simp [h1, h2, h3, h4]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  obtain ⟨κ₀, _, φ₂, hφ₂_mono, hκ₀_lim⟩ :=
    hκBox_comp.tendsto_subseq (x := fun k ↦ κ (φ₁ k)) (fun k ↦ hκ_box (φ₁ k))
  let ψ₁ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ₁_mono : StrictMono ψ₁ := hφ₁_mono.comp hφ₂_mono
  let ZSeq : ℕ → Set ℂ := fun k ↦ Papers.arxiv_2412_21094.reduceStripShift (-w (ψ₁ k)) Z
  have hZSeq_sub : ∀ k, ZSeq k ⊆ cylinderStrip := fun k ↦ reduceStripShift_subset_cylinderStrip _ _
  have hZSeq_sep : ∀ k, Metric.IsUniformlyDiscreteWith δ (cylinderLift (ZSeq k)) := by
    intro k
    refine Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ, fun ζ₁ hζ₁ ζ₂ hζ₂ hne ↦ ?_⟩
    obtain ⟨w₁, hw₁, k₁, rfl⟩ := mem_cylinderLift_iff.mp hζ₁
    obtain ⟨w₂, hw₂, k₂, rfl⟩ := mem_cylinderLift_iff.mp hζ₂
    dsimp only [ZSeq] at hw₁ hw₂
    rw [reduceStripShift_def] at hw₁ hw₂
    obtain ⟨z₁, hz₁, rfl⟩ := hw₁
    obtain ⟨z₂, hz₂, rfl⟩ := hw₂
    have h1 : reduceStrip (z₁ + -w (ψ₁ k)) + (k₁ : ℂ) =
        (z₁ + ((k₁ - ⌊(z₁ + -w (ψ₁ k)).re⌋ : ℤ) : ℂ)) + -w (ψ₁ k) := by
      simp only [reduceStrip_def]; push_cast; ring
    have h2 : reduceStrip (z₂ + -w (ψ₁ k)) + (k₂ : ℂ) =
        (z₂ + ((k₂ - ⌊(z₂ + -w (ψ₁ k)).re⌋ : ℤ) : ℂ)) + -w (ψ₁ k) := by
      simp only [reduceStrip_def]; push_cast; ring
    rw [h1, h2, dist_add_right]
    refine (Metric.isUniformlyDiscreteWith_iff.mp hZ_ud).2
      (z₁ + ((k₁ - ⌊(z₁ + -w (ψ₁ k)).re⌋ : ℤ) : ℂ)) (mem_cylinderLift_iff.mpr ⟨z₁, hz₁, _, rfl⟩)
      (z₂ + ((k₂ - ⌊(z₂ + -w (ψ₁ k)).re⌋ : ℤ) : ℂ)) (mem_cylinderLift_iff.mpr ⟨z₂, hz₂, _, rfl⟩) ?_
    intro heq; apply hne; rw [h1, h2, heq]
  obtain ⟨φ₃, Z₀, hφ₃_mono, hZ₀_lim⟩ := exists_isCylinderWeakLimit_subseq hδ hZSeq_sub hZSeq_sep
  let ψ : ℕ → ℕ := ψ₁ ∘ φ₃
  have hψ_mono : StrictMono ψ := hψ₁_mono.comp hφ₃_mono
  have hZ₀_in_W : IsCylinderWeakLimitSet α Z Z₀ :=
    ⟨fun n ↦ -w n, ψ, hψ_mono, fun n ↦ ⟨-m n, by simp [hw_im n]⟩, hZ₀_lim⟩
  have hG₀_loc : TendstoLocallyUniformlyOn (fun k ↦ G (ψ k)) G₀ atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hG₀_lim ⊢
    intro K hK hK_comp
    have hlimK := hG₀_lim K hK hK_comp
    rw [Metric.tendstoUniformlyOn_iff] at hlimK ⊢
    intro ε hε
    exact (hφ₂_mono.comp hφ₃_mono).tendsto_atTop.eventually (hlimK ε hε)
  have hG₀_ne : G₀ ≠ 0 := by
    intro h0
    have hκ_lim : Tendsto (fun k ↦ κ (ψ k)) atTop (𝓝 κ₀) :=
      hκ₀_lim.comp hφ₃_mono.tendsto_atTop
    have h1 : Tendsto (fun k ↦ G (ψ k) (κ (ψ k))) atTop (𝓝 (G₀ κ₀)) :=
      hG₀_loc.tendsto_comp hG₀_mem.1.continuous.continuousAt.continuousWithinAt (mem_univ _)
        ((nhdsWithin_univ κ₀).symm ▸ hκ_lim)
    rw [h0, Pi.zero_apply] at h1
    have hnorm_lim : Tendsto (fun k ↦ ‖G (ψ k) (κ (ψ k))‖) atTop (𝓝 0) := by
      simpa using h1.norm
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnorm_lim (1 / 4) (by norm_num)
    have hd := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    linarith [hG_κ_lb (ψ K)]
  have hG₀_van : ∀ a ∈ Z₀, G₀ a = 0 := by
    intro a ha
    by_contra ha_ne
    let c₀ : ℝ := ‖G₀ a‖ * Real.exp (-(α / 2) * ‖a‖ ^ 2)
    have hc₀ : 0 < c₀ := mul_pos (norm_pos_iff.mpr ha_ne) (Real.exp_pos _)
    let L : ℝ := Real.exp (2 * α) + α
    have hL : 0 < L := by dsimp [L]; positivity
    let ε : ℝ := min 1 (c₀ / (4 * L))
    have hε : 0 < ε := by dsimp [ε]; positivity
    let R : ℝ := |a.im| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨N₁, hN₁⟩ := hZ₀_lim.2.2 R hR ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (hG₀_loc.tendsto_at (mem_univ a)) ((c₀ / 4) / Real.exp (-(α / 2) * ‖a‖ ^ 2)) (by positivity)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 / c₀)
    let k : ℕ := max (max N₁ N₂) N₃
    have hk1 : N₁ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hk2 : N₂ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    have hk3 : N₃ ≤ k := le_max_right _ _
    obtain ⟨ζ, hζ, ℓ, hdist⟩ := (hN₁ k hk1).2 a ha (by dsimp [R]; linarith)
    change ζ ∈ ZSeq (φ₃ k) at hζ
    have hnorm_le : ‖a - (ζ + (ℓ : ℂ))‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact hdist.le.trans (min_le_left _ _)
    have hosc := (hG_mem (ψ k)).1.norm_mul_exp_sub_le hα hnorm_le
    rw [norm_mul_exp_add_int_of_isCylinderQuasiPeriodic (hG_mem (ψ k)).1.2.1 ζ ℓ,
      (hG_mem (ψ k)).2] at hosc
    have hζ_val : ‖G (ψ k) ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) < c₀ / 4 := by
      have h1 := norm_mul_exp_le_cylinderSampleInfNorm (hZSeq_sub (φ₃ k)) (hG_mem (ψ k)).1 hζ
      have h2 : cylinderSampleInfNorm α (ZSeq (φ₃ k)) (G (ψ k)) =
          cylinderSampleInfNorm α Z (F (ψ k)) :=
        cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift (hF_mem (ψ k)).2.1 (-w (ψ k)) Z
      have h3 := hF_samp (ψ k)
      have hψ_ge : (k : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.mpr (hψ_mono.id_le k)
      have hN3_lt : 4 / c₀ < (ψ k : ℝ) + 1 := by
        linarith [(by exact_mod_cast hN₃ : 4 / c₀ < (N₃ : ℝ)),
          (by exact_mod_cast hk3 : (N₃ : ℝ) ≤ (k : ℝ))]
      have hinv_lt : 1 / ((ψ k : ℝ) + 1) < c₀ / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hc₀).mp hN3_lt
        linarith
      linarith
    have hdiff_le : L * 1 * ‖a - (ζ + (ℓ : ℂ))‖ ≤ c₀ / 4 := by
      rw [mul_one, ← dist_eq_norm]
      calc L * dist a (ζ + (ℓ : ℂ)) ≤ L * ε := mul_le_mul_of_nonneg_left hdist.le hL.le
        _ ≤ L * (c₀ / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
        _ = c₀ / 4 := by field_simp [hL.ne']
    have ha_gk : ‖G (ψ k) a‖ * Real.exp (-(α / 2) * ‖a‖ ^ 2) < c₀ / 2 := by
      have htri : ‖G (ψ k) a‖ * Real.exp (-(α / 2) * ‖a‖ ^ 2) ≤
          ‖G (ψ k) ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) +
            |‖G (ψ k) a‖ * Real.exp (-(α / 2) * ‖a‖ ^ 2) -
              ‖G (ψ k) ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2)| := by
        linarith [le_abs_self (‖G (ψ k) a‖ * Real.exp (-(α / 2) * ‖a‖ ^ 2) -
          ‖G (ψ k) ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2))]
      linarith
    have hpt_close : |c₀ - ‖G (ψ k) a‖ * Real.exp (-(α / 2) * ‖a‖ ^ 2)| < c₀ / 4 := by
      have hd := hN₂ k hk2
      rw [dist_comm, dist_eq_norm] at hd
      calc |c₀ - ‖G (ψ k) a‖ * Real.exp (-(α / 2) * ‖a‖ ^ 2)|
          = |‖G₀ a‖ - ‖G (ψ k) a‖| * Real.exp (-(α / 2) * ‖a‖ ^ 2) := by
            dsimp [c₀]; rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ ‖G₀ a - G (ψ k) a‖ * Real.exp (-(α / 2) * ‖a‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.exp_pos _).le
        _ < ((c₀ / 4) / Real.exp (-(α / 2) * ‖a‖ ^ 2)) * Real.exp (-(α / 2) * ‖a‖ ^ 2) :=
            mul_lt_mul_of_pos_right hd (Real.exp_pos _)
        _ = c₀ / 4 := div_mul_cancel₀ _ (Real.exp_pos _).ne'
    linarith [(abs_lt.mp hpt_close).2]
  exact hG₀_ne ((huniq Z₀ hZ₀_in_W).2 G₀ hG₀_mem hG₀_van)

end Papers.arxiv_2412_21094

