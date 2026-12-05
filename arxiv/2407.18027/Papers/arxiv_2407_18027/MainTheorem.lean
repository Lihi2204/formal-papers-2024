module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, Assaf Libman, "Are free groups
   of different ranks bi-invariantly quasi-isometric?", arXiv:2407.18027,
   https://arxiv.org/abs/2407.18027, DOI: https://doi.org/10.1017/s0017089524000429. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18027.BiInvariantWordMetric
public import Papers.arxiv_2407_18027.LittleCountingQuasimorphism
public import Papers.arxiv_2407_18027.FiniteIndexDistortion
public import Papers.arxiv_2407_18027.KillerWords

/-!
# Infinite-Index Non-Quasi-Surjectivity and Rigidity of Homomorphisms Between Free Groups

This module completes the proof of the main theorem of Kędra and Libman (`arXiv:2407.18027`):

- **Proposition 3.6 (`\label{P:not-qsur}`)**: for $n \ge 2$, any homomorphism
  $\rho : \mathbf{F}_m \to \mathbf{F}_n$ whose image has infinite index in $\mathbf{F}_n$ is not
  quasi-surjective (and hence not a quasi-isometry) with respect to the bi-invariant word metrics.
- **Unboundedness of nontrivial normal subgroups**: every nontrivial normal subgroup
  $1 \ne N \trianglelefteq \mathbf{F}_n$ is unbounded in the bi-invariant word metric, so every
  non-injective homomorphism out of $\mathbf{F}_m$ fails to be a quasi-isometric embedding.
- **Theorem 1.1 (`\label{T:main}`)**: for $n \ge 2$, a homomorphism
  $\varphi : \mathbf{F}_m \to \mathbf{F}_n$ is a quasi-isometry with respect to the bi-invariant
  word metrics associated with finite normally generating sets (in particular, the standard
  generating sets) if and only if $\varphi$ is an isomorphism.

## Main declarations

- `Papers.«arxiv-2407.18027».exists_cyclicallyReduced_isKillerWord`
- `Papers.«arxiv-2407.18027».homogenize_littleCountingQuasimorphism_eq_zero_of_isKillerWord`
- `Papers.«arxiv-2407.18027».not_isQuasiSurjective_of_infiniteIndex`
- `Papers.«arxiv-2407.18027».not_isQuasiIsometry_of_infiniteIndex`
- `Papers.«arxiv-2407.18027».not_bddAbove_norm_of_normal_ne_bot`
- `Papers.«arxiv-2407.18027».not_isQuasiIsometricEmbedding_of_not_injective`
- `Papers.«arxiv-2407.18027».isQuasiIsometry_iff_bijective`
- `Papers.«arxiv-2407.18027».isQuasiIsometry_iff_bijective_stdGen`

## Source correspondence

- `2024-12-03-qiso-free-group-revision.tex`:
  - `\label{P:not-qsur}` (`not_isQuasiSurjective_of_infiniteIndex`,
    `not_isQuasiIsometry_of_infiniteIndex`)
  - Section 3 remark on nontrivial normal subgroups (`not_bddAbove_norm_of_normal_ne_bot`,
    `not_isQuasiIsometricEmbedding_of_not_injective`)
  - `\label{T:main}` (`isQuasiIsometry_iff_bijective`, `isQuasiIsometry_iff_bijective_stdGen`)
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2407_18027

/-! ### Cyclically Reduced Killer Words and Vanishing of Counting Quasimorphisms -/

section KillerQuasimorphism

private lemma disjointSubwordCount_eq_zero_of_not_isInfix {β : Type*} [DecidableEq β]
    {w u : List β} (hw : w ≠ []) (hnot : ¬ (w <:+: u)) :
    disjointSubwordCount w u = 0 := by
  induction u with
  | nil => simp
  | cons a t ih =>
    have hnot_pref : ¬ (w <+: a :: t) := fun hp ↦ hnot hp.isInfix
    rw [disjointSubwordCount_cons_of_not_prefix hw hnot_pref]
    exact ih fun ht ↦ hnot (ht.trans (List.suffix_cons a t).isInfix)

/-- When `2 ≤ Fintype.card α`, any killer word `w'` for a subgroup `G ≤ FreeGroup α` can be
extended on the right by a generator to a cyclically reduced killer word `w` for `G`. -/
theorem exists_cyclicallyReduced_isKillerWord {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {G : Subgroup (FreeGroup α)} {w' : FreeGroup α}
    (hw' : IsKillerWord G w') :
    ∃ w : FreeGroup α, IsKillerWord G w ∧ FreeGroup.IsCyclicallyReduced w.toWord := by
  have hne : w'.toWord ≠ [] := fun h ↦ hw'.1 (FreeGroup.toWord_eq_nil_iff.mp h)
  let f : α × Bool := w'.toWord.head hne
  let l : α × Bool := w'.toWord.getLast hne
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  have hx : ∃ x : α × Bool, (l.1 = x.1 → l.2 = x.2) ∧ (x.1 = f.1 → x.2 = f.2) := by
    by_cases hfl : f.1 = l.1
    · by_cases haf : a = f.1
      · refine ⟨(b, true), ?_, ?_⟩
        · intro h; dsimp only at h; exact absurd (hfl.trans h) (haf ▸ hab)
        · intro h; dsimp only at h; exact absurd h.symm (haf ▸ hab)
      · refine ⟨(a, true), ?_, ?_⟩
        · intro h; dsimp only at h; exact absurd (hfl.trans h).symm haf
        · intro h; dsimp only at h; exact absurd h haf
    · exact ⟨f, fun h ↦ absurd h.symm hfl, fun _ ↦ rfl⟩
  obtain ⟨x, hxl, hxf⟩ := hx
  have hred : FreeGroup.IsReduced (w'.toWord ++ [x]) := by
    refine List.isChain_append.mpr ⟨FreeGroup.isReduced_toWord, List.isChain_singleton x, ?_⟩
    intro u hu v hv
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hu
    rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hv
    subst hu hv; exact hxl
  have hcyc : FreeGroup.IsCyclicallyReduced (w'.toWord ++ [x]) := by
    refine ⟨hred, fun u hu v hv ↦ ?_⟩
    rw [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hu
    rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne,
      Option.mem_def, Option.some.injEq] at hv
    subst hu hv; exact hxf
  let w : FreeGroup α := FreeGroup.mk (w'.toWord ++ [x])
  have hw_word : w.toWord = w'.toWord ++ [x] := by
    rw [FreeGroup.toWord_mk, hred.reduce_eq]
  refine ⟨w, ⟨?_, fun g hg hinf ↦ ?_⟩, ?_⟩
  · intro hw1
    have hnil : w.toWord = [] := by rw [hw1, FreeGroup.toWord_one]
    rw [hw_word] at hnil
    simp at hnil
  · rw [hw_word] at hinf
    exact hw'.2 g hg ((List.prefix_append w'.toWord [x]).isInfix.trans hinf)
  · rwa [hw_word]

/-- If `w` is a killer word for `G ≤ FreeGroup α`, then `littleCountingQuasimorphism w` and its
homogenization vanish identically on `G`. -/
theorem homogenize_littleCountingQuasimorphism_eq_zero_of_isKillerWord {α : Type*}
    [DecidableEq α] {G : Subgroup (FreeGroup α)} {w : FreeGroup α} (hw : IsKillerWord G w) :
    ∀ g ∈ G, Group.homogenizeQuasimorphism (littleCountingQuasimorphism w) g = 0 := by
  classical
  intro g hg
  have hw_ne : w.toWord ≠ [] := fun h ↦ hw.1 (FreeGroup.toWord_eq_nil_iff.mp h)
  have hwinv_ne : w⁻¹.toWord ≠ [] :=
    fun h ↦ hw.1 (inv_eq_one.mp (FreeGroup.toWord_eq_nil_iff.mp h))
  have hvanish : ∀ y ∈ G, littleCountingQuasimorphism w y = 0 := by
    intro y hy
    have hc1 : disjointSubwordCount w.toWord y.toWord = 0 :=
      disjointSubwordCount_eq_zero_of_not_isInfix hw_ne (hw.2 y hy)
    have hnot_inv : ¬ (w⁻¹.toWord <:+: y.toWord) := by
      intro hinf
      rw [FreeGroup.toWord_inv] at hinf
      have hinv2 : FreeGroup.invRev (FreeGroup.invRev w.toWord) <:+:
          FreeGroup.invRev y.toWord := by
        obtain ⟨p, s, hps⟩ := hinf
        refine ⟨FreeGroup.invRev s, FreeGroup.invRev p, ?_⟩
        rw [← FreeGroup.invRev_append, ← FreeGroup.invRev_append, ← List.append_assoc, hps]
      rw [FreeGroup.invRev_invRev, ← FreeGroup.toWord_inv] at hinv2
      exact hw.2 y⁻¹ (G.inv_mem hy) hinv2
    have hc2 : disjointSubwordCount w⁻¹.toWord y.toWord = 0 :=
      disjointSubwordCount_eq_zero_of_not_isInfix hwinv_ne hnot_inv
    rw [littleCountingQuasimorphism_def, littleCount_def, littleCount_def, hc1, hc2]
    simp
  have hqm := (isQuasimorphismWith_two_littleCountingQuasimorphism hw.1).isQuasimorphism
  exact tendsto_nhds_unique (hqm.tendsto_homogenizeQuasimorphism g)
    (tendsto_const_nhds.congr fun k ↦ by simp [hvanish (g ^ k) (G.pow_mem hg k)])

end KillerQuasimorphism

/-! ### Proposition 3.6: Infinite-Index Image is Not Quasi-Surjective -/

section Proposition36

/-- **Proposition 3.6 (`\label{P:not-qsur}`)**: for $n \ge 2$, any homomorphism
$\rho : \mathbf{F}_m \to \mathbf{F}_n$ whose image has infinite index in $\mathbf{F}_n$ is not
quasi-surjective with respect to the bi-invariant word metric of any finite normally generating
set $S_\alpha \subseteq \mathbf{F}_n$. -/
theorem not_isQuasiSurjective_of_infiniteIndex
    {β α : Type*} [Finite β] [Fintype α] (hα : 2 ≤ Fintype.card α)
    {S_α : Set (FreeGroup α)} (hSα_fin : S_α.Finite) (hSα : Subgroup.normalClosure S_α = ⊤)
    (ρ : FreeGroup β →* FreeGroup α) (hinf : ρ.range.index = 0) (B : ℝ) :
    ¬ @IsQuasiSurjective (FreeGroup β) (FreeGroup α)
      (conjWordMetricSpace hSα).toPseudoMetricSpace B ρ := by
  classical
  have hfg_range : ρ.range.FG := by
    rw [Subgroup.fg_iff]
    refine ⟨ρ '' stdGenSet β, le_antisymm ?_ ?_, (finite_stdGenSet β).image ρ⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨_, _, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨g, rfl⟩
      refine FreeGroup.induction_on g (by rw [map_one]; exact Subgroup.one_mem _)
        (fun a ↦ Subgroup.subset_closure ⟨FreeGroup.of a, ⟨a, rfl⟩, rfl⟩)
        (fun a _ ↦ by
          rw [map_inv]
          exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨FreeGroup.of a, ⟨a, rfl⟩, rfl⟩))
        (fun _ _ ihx ihy ↦ by
          rw [map_mul]
          exact Subgroup.mul_mem _ ihx ihy)
  obtain ⟨w', hw'⟩ := exists_isKillerWord_of_fg_of_infiniteIndex hα hfg_range hinf
  obtain ⟨w, hw, hwc⟩ := exists_cyclicallyReduced_isKillerWord hα hw'
  let ψ : FreeGroup α → ℝ := Group.homogenizeQuasimorphism (littleCountingQuasimorphism w)
  have hψ_hom : Group.IsHomogeneousQuasimorphism ψ :=
    (isQuasimorphismWith_two_littleCountingQuasimorphism hw.1).isQuasimorphism
      |>.isHomogeneousQuasimorphism_homogenizeQuasimorphism
  have hψ_w : ψ w = 1 := homogenize_littleCountingQuasimorphism_self hw.1 hwc
  let B₀ : ℝ≥0 := hSα_fin.toFinset.sup (fun s ↦ Real.toNNReal |ψ s|)
  have hB₀ : ∀ s ∈ S_α, |ψ s| ≤ (B₀ : ℝ) := fun s hs ↦ by
    have hcoe : ((Real.toNNReal |ψ s| : ℝ≥0) : ℝ) ≤ (B₀ : ℝ) := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun s ↦ Real.toNNReal |ψ s|) (hSα_fin.mem_toFinset.mpr hs))
    rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe
  let _ : PseudoMetricSpace (FreeGroup α) := (conjWordMetricSpace hSα).toPseudoMetricSpace
  exact not_isQuasiSurjective_of_comp_eq_zero ρ
    (lipschitzWith_of_isHomogeneousQuasimorphism hSα hψ_hom B₀.coe_nonneg hB₀)
    hψ_hom.2 ⟨w, by simp [hψ_w]⟩
    (fun h ↦ homogenize_littleCountingQuasimorphism_eq_zero_of_isKillerWord hw (ρ h) ⟨h, rfl⟩) B

/-- **Proposition 3.6 (`\label{P:not-qsur}`, quasi-isometry corollary)**: no homomorphism
$\rho : \mathbf{F}_m \to \mathbf{F}_n$ ($n \ge 2$) with infinite-index image is a
quasi-isometry. -/
theorem not_isQuasiIsometry_of_infiniteIndex
    {β α : Type*} [Finite β] [Fintype α] (hα : 2 ≤ Fintype.card α)
    {S_β : Set (FreeGroup β)} (hSβ : Subgroup.normalClosure S_β = ⊤)
    {S_α : Set (FreeGroup α)} (hSα_fin : S_α.Finite) (hSα : Subgroup.normalClosure S_α = ⊤)
    (ρ : FreeGroup β →* FreeGroup α) (hinf : ρ.range.index = 0) (L C : ℝ) :
    ¬ @Metric.IsQuasiIsometry (FreeGroup β) (FreeGroup α)
      (conjWordMetricSpace hSβ).toPseudoMetricSpace
      (conjWordMetricSpace hSα).toPseudoMetricSpace L C ρ := by
  intro hqi
  exact not_isQuasiSurjective_of_infiniteIndex hα hSα_fin hSα ρ hinf C ⟨hqi.1.2.1, hqi.2⟩

end Proposition36

/-! ### Nontrivial Normal Subgroups and Theorem 1.1 -/

section MainTheorem

/-- **Section 3 remark on normal subgroups**: every nontrivial normal subgroup
$1 \ne N \trianglelefteq \mathbf{F}_n$ is unbounded with respect to the bi-invariant word norm
of any finite normally generating set $S \subseteq \mathbf{F}_n$. -/
theorem not_bddAbove_norm_of_normal_ne_bot {α : Type*}
    {S : Set (FreeGroup α)} (hS_fin : S.Finite) (hS : Subgroup.normalClosure S = ⊤)
    {N : Subgroup (FreeGroup α)} [N.Normal] (hN : N ≠ ⊥) (M : ℝ) :
    ∃ g ∈ N, M < (conjWordNorm S g : ℝ) := by
  classical
  obtain ⟨x, hxN, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
    by_contra h
    push Not at h
    exact hN (eq_bot_iff.mpr fun x hx ↦ h x hx)
  let c : FreeGroup α := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord)
  let w : FreeGroup α := FreeGroup.mk (FreeGroup.reduceCyclically x.toWord)
  have hconj : c * w * c⁻¹ = x := by
    dsimp only [c, w]
    rw [FreeGroup.mul_mk, FreeGroup.inv_mk, FreeGroup.mul_mk,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  have hwN : w ∈ N := by
    have hmem : c⁻¹ * x * c ∈ N := by simpa using Subgroup.Normal.conj_mem x hxN c⁻¹
    have heq : c⁻¹ * x * c = w := by rw [← hconj]; group
    rwa [heq] at hmem
  have hred_w : FreeGroup.IsReduced (FreeGroup.reduceCyclically x.toWord) :=
    (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord).isReduced
  have hw_word : w.toWord = FreeGroup.reduceCyclically x.toWord := by
    rw [FreeGroup.toWord_mk, hred_w.reduce_eq]
  have hw1 : w ≠ 1 := by
    intro h1
    apply hx1
    rw [← hconj, h1]
    group
  have hwc : FreeGroup.IsCyclicallyReduced w.toWord := by
    rw [hw_word]
    exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  let ψ : FreeGroup α → ℝ := Group.homogenizeQuasimorphism (littleCountingQuasimorphism w)
  have hψ_hom : Group.IsHomogeneousQuasimorphism ψ :=
    (isQuasimorphismWith_two_littleCountingQuasimorphism hw1).isQuasimorphism
      |>.isHomogeneousQuasimorphism_homogenizeQuasimorphism
  have hψ_w : ψ w = 1 := homogenize_littleCountingQuasimorphism_self hw1 hwc
  let B : ℝ≥0 := hS_fin.toFinset.sup (fun s ↦ Real.toNNReal |ψ s|)
  have hB : ∀ s ∈ S, |ψ s| ≤ (B : ℝ) := fun s hs ↦ by
    have hcoe : ((Real.toNNReal |ψ s| : ℝ≥0) : ℝ) ≤ (B : ℝ) := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun s ↦ Real.toNNReal |ψ s|) (hS_fin.mem_toFinset.mpr hs))
    rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe
  let K : ℝ := B + 2 * Group.quasimorphismDefect ψ + 1
  have hKpos : 0 < K := by
    have := Group.quasimorphismDefect_nonneg ψ; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (K * max 0 M)
  refine ⟨w ^ k, N.pow_mem hwN k, ?_⟩
  have hbound : (k : ℝ) ≤ K * (conjWordNorm S (w ^ k) : ℝ) := by
    have h1 := abs_le_of_isHomogeneousQuasimorphism hS hψ_hom hB (w ^ k)
    rw [hψ_hom.2.map_pow, hψ_w, mul_one, Nat.abs_cast] at h1
    have hnorm0 : (0 : ℝ) ≤ (conjWordNorm S (w ^ k) : ℝ) := Nat.cast_nonneg _
    have hleK : (B : ℝ) + Group.quasimorphismDefect ψ ≤ K := by
      dsimp only [K]; linarith [Group.quasimorphismDefect_nonneg ψ]
    exact h1.trans (mul_le_mul_of_nonneg_right hleK hnorm0)
  have hlt : K * max 0 M < K * (conjWordNorm S (w ^ k) : ℝ) := lt_of_lt_of_le hk hbound
  have hmax_lt : max 0 M < (conjWordNorm S (w ^ k) : ℝ) := lt_of_mul_lt_mul_left hlt hKpos.le
  exact lt_of_le_of_lt (le_max_right 0 M) hmax_lt

/-- A non-injective homomorphism $\varphi : \mathbf{F}_m \to \mathbf{F}_n$ has nontrivial normal
kernel, which is unbounded in $\mathbf{F}_m$ while mapped to $\{1\}$, so $\varphi$ is not a
quasi-isometric embedding. -/
theorem not_isQuasiIsometricEmbedding_of_not_injective
    {β α : Type*}
    {S_β : Set (FreeGroup β)} (hSβ_fin : S_β.Finite) (hSβ : Subgroup.normalClosure S_β = ⊤)
    {S_α : Set (FreeGroup α)} (hSα : Subgroup.normalClosure S_α = ⊤)
    (φ : FreeGroup β →* FreeGroup α) (hinj : ¬ Function.Injective φ) (L C : ℝ) :
    ¬ @Metric.IsQuasiIsometricEmbedding (FreeGroup β) (FreeGroup α)
      (conjWordMetricSpace hSβ).toPseudoMetricSpace
      (conjWordMetricSpace hSα).toPseudoMetricSpace L C φ := by
  intro hqie
  have hker : φ.ker ≠ ⊥ := fun h ↦ hinj ((MonoidHom.ker_eq_bot_iff φ).mp h)
  have hLpos : 0 < L := zero_lt_one.trans_le hqie.1
  obtain ⟨g, hg_ker, hg_big⟩ :=
    not_bddAbove_norm_of_normal_ne_bot hSβ_fin hSβ hker (L * (C + 1))
  let _ : PseudoMetricSpace (FreeGroup β) := (conjWordMetricSpace hSβ).toPseudoMetricSpace
  let _ : PseudoMetricSpace (FreeGroup α) := (conjWordMetricSpace hSα).toPseudoMetricSpace
  have hlo := hqie.le_dist g 1
  rw [MonoidHom.mem_ker.mp hg_ker, map_one, dist_self] at hlo
  have hdist_g : dist g 1 = (conjWordNorm S_β g : ℝ) := by
    rw [conjWordMetricSpace_dist_eq, conjWordDist_one_right]
  rw [hdist_g] at hlo
  have hstep : L⁻¹ * (conjWordNorm S_β g : ℝ) ≤ C := by linarith
  have hmul : (conjWordNorm S_β g : ℝ) ≤ L * C := by
    have hmul' := mul_le_mul_of_nonneg_left hstep hLpos.le
    rwa [mul_inv_cancel_left₀ hLpos.ne'] at hmul'
  linarith [show L * (C + 1) = L * C + L by ring]

private lemma conjWordDist_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (S : Set G) (g h : G) :
    conjWordDist (e '' S) (e g) (e h) = conjWordDist S g h := by
  have hset : conjClosure (e '' S) = e '' conjClosure S := by
    ext y
    simp only [mem_conjClosure_iff, Set.mem_image, Set.mem_union, Set.mem_inv]
    constructor
    · rintro ⟨a, s, hs | hs, rfl⟩
      · obtain ⟨s₀, hs₀, rfl⟩ := hs
        exact ⟨e.symm a * s₀ * (e.symm a)⁻¹,
          ⟨e.symm a, s₀, Or.inl hs₀, rfl⟩, by simp⟩
      · obtain ⟨s₀, hs₀, hs₀_eq⟩ := hs
        have hs_eq : s = e s₀⁻¹ := by rw [map_inv, hs₀_eq, inv_inv]
        subst hs_eq
        exact ⟨e.symm a * s₀⁻¹ * (e.symm a)⁻¹,
          ⟨e.symm a, s₀⁻¹, Or.inr (Set.mem_inv.mpr (by simpa using hs₀)), rfl⟩, by simp⟩
    · rintro ⟨x, ⟨a, s, hs | hs, rfl⟩, rfl⟩
      · refine ⟨e a, e s, Or.inl ⟨s, hs, rfl⟩, by simp⟩
      · refine ⟨e a, e s, Or.inr ⟨s⁻¹, Set.mem_inv.mp hs, by simp⟩, by simp⟩
  simp only [conjWordDist_def, Group.signedWordDist_def, Group.signedWordLength_def, hset]
  congr 1; ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, rfl, hprod⟩
    refine ⟨l.map e.symm, fun x hx ↦ ?_, by simp, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rcases hl y hy with ⟨z, hz, rfl⟩ | hy_inv
      · exact Or.inl (by simpa using hz)
      · rw [Set.mem_inv] at hy_inv
        obtain ⟨z, hz, hzy⟩ := hy_inv
        have hy_eq : y = e z⁻¹ := by rw [map_inv, hzy, inv_inv]
        subst hy_eq
        exact Or.inr (Set.mem_inv.mpr (by simpa using hz))
    · have hprod' : l.prod = e (g⁻¹ * h) := by simpa [map_mul, map_inv] using hprod
      have hmap := congrArg e.symm hprod'
      rw [MulEquiv.symm_apply_apply] at hmap
      simpa [map_list_prod] using hmap
  · rintro ⟨l, hl, rfl, hprod⟩
    refine ⟨l.map e, fun y hy ↦ ?_, by simp, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rcases hl x hx with hx' | hx'
      · exact Or.inl ⟨x, hx', rfl⟩
      · exact Or.inr (by rw [Set.mem_inv]; exact ⟨x⁻¹, Set.mem_inv.mp hx', by simp⟩)
    · have hmap := congrArg e hprod
      simpa [map_list_prod, map_mul, map_inv] using hmap

/-- **Theorem 1.1 (`\label{T:main}`)**: let $n \ge 2$, and equip $\mathbf{F}_m$ and
$\mathbf{F}_n$ with the bi-invariant word metrics associated with finite normally generating sets
$S_m$ and $S_n$. A homomorphism $\varphi : \mathbf{F}_m \to \mathbf{F}_n$ is a quasi-isometry
if and only if $\varphi$ is an isomorphism (bijective). -/
theorem isQuasiIsometry_iff_bijective
    {β α : Type*} [Finite β] [Fintype α] (hα : 2 ≤ Fintype.card α)
    {S_β : Set (FreeGroup β)} (hSβ_fin : S_β.Finite) (hSβ : Subgroup.normalClosure S_β = ⊤)
    {S_α : Set (FreeGroup α)} (hSα_fin : S_α.Finite) (hSα : Subgroup.normalClosure S_α = ⊤)
    (φ : FreeGroup β →* FreeGroup α) :
    (∃ L C : ℝ, @Metric.IsQuasiIsometry (FreeGroup β) (FreeGroup α)
      (conjWordMetricSpace hSβ).toPseudoMetricSpace
      (conjWordMetricSpace hSα).toPseudoMetricSpace L C φ) ↔
      Function.Bijective φ := by
  classical
  constructor
  · rintro ⟨L, C, hqi⟩
    by_contra hbij
    by_cases hinj : Function.Injective φ
    · have hsurj : ¬ Function.Surjective φ := fun hs ↦ hbij ⟨hinj, hs⟩
      have hprop : φ.range ≠ ⊤ := fun htop ↦
        hsurj fun y ↦ (MonoidHom.mem_range.mp (htop ▸ Subgroup.mem_top y))
      by_cases hfin : φ.range.FiniteIndex
      · exact not_isQuasiIsometricEmbedding_of_finiteIndex_ne_top
          hα hSβ_fin hSβ hSα φ hprop hfin L C hqi.1
      · have hinf : φ.range.index = 0 := by
          by_contra hne
          exact hfin ⟨hne⟩
        exact not_isQuasiIsometry_of_infiniteIndex hα hSβ hSα_fin hSα φ hinf L C hqi
    · exact not_isQuasiIsometricEmbedding_of_not_injective hSβ_fin hSβ hSα φ hinj L C hqi.1
  · intro hbij
    let e : FreeGroup β ≃* FreeGroup α := MulEquiv.ofBijective φ hbij
    have he_img_fin : (e '' S_β).Finite := hSβ_fin.image e
    have he_img_norm : Subgroup.normalClosure (e '' S_β) = ⊤ := by
      have hmap := Subgroup.map_normalClosure S_β e.toMonoidHom e.surjective
      rw [hSβ, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at hmap
      exact hmap.symm
    have hbilip := biLipschitzWith_id_conjWordMetricSpace he_img_fin he_img_norm hSα_fin hSα
    have hqie := @BiLipschitzWith.isQuasiIsometricEmbedding (FreeGroup α) (FreeGroup α)
      (conjWordMetricSpace he_img_norm).toPseudoMetricSpace
      (conjWordMetricSpace hSα).toPseudoMetricSpace _ _ id hbilip
    let _ : PseudoMetricSpace (FreeGroup β) := (conjWordMetricSpace hSβ).toPseudoMetricSpace
    let _ : PseudoMetricSpace (FreeGroup α) := (conjWordMetricSpace hSα).toPseudoMetricSpace
    refine ⟨_, _, ⟨hqie.1, hqie.2.1, fun x y ↦ ?_⟩, fun y ↦ ?_⟩
    · have hdist_e : @Dist.dist (FreeGroup α) (conjWordMetricSpace he_img_norm).toDist (e x) (e y) =
          dist x y := by
        rw [conjWordMetricSpace_dist_eq, conjWordMetricSpace_dist_eq, conjWordDist_map_mulEquiv]
      have hlo := @Metric.IsQuasiIsometricEmbedding.le_dist (FreeGroup α) (FreeGroup α)
        (conjWordMetricSpace he_img_norm).toPseudoMetricSpace
        (conjWordMetricSpace hSα).toPseudoMetricSpace _ _ id hqie (e x) (e y)
      have hhi := @Metric.IsQuasiIsometricEmbedding.dist_le (FreeGroup α) (FreeGroup α)
        (conjWordMetricSpace he_img_norm).toPseudoMetricSpace
        (conjWordMetricSpace hSα).toPseudoMetricSpace _ _ id hqie (e x) (e y)
      rw [hdist_e] at hlo hhi
      exact ⟨hlo, hhi⟩
    · obtain ⟨x, hx⟩ := hbij.2 y
      exact ⟨x, by rw [hx, dist_self]⟩

/-- **Theorem 1.1 (`\label{T:main}`) for standard generating sets**: for $n \ge 2$, a
homomorphism $\varphi : \mathbf{F}_m \to \mathbf{F}_n$ between free groups of ranks $m$ and $n$
equipped with the bi-invariant word metrics associated with their standard generating sets is a
quasi-isometry if and only if $\varphi$ is bijective. -/
theorem isQuasiIsometry_iff_bijective_stdGen {m n : ℕ} (hn : 2 ≤ n)
    (φ : FreeGroup (Fin m) →* FreeGroup (Fin n)) :
    (∃ L C : ℝ, @Metric.IsQuasiIsometry (FreeGroup (Fin m)) (FreeGroup (Fin n))
      (conjWordMetricSpace (normalClosure_stdGenSet (Fin m))).toPseudoMetricSpace
      (conjWordMetricSpace (normalClosure_stdGenSet (Fin n))).toPseudoMetricSpace L C φ) ↔
      Function.Bijective φ :=
  isQuasiIsometry_iff_bijective (by simpa using hn)
    (finite_stdGenSet (Fin m)) (normalClosure_stdGenSet (Fin m))
    (finite_stdGenSet (Fin n)) (normalClosure_stdGenSet (Fin n)) φ

end MainTheorem

end Papers.arxiv_2407_18027
