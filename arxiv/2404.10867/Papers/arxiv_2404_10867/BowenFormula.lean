module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Papers.arxiv_2404_10867.EntropyDef

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Bowen's Formula and Metric Independence for Piecewise Continuous Interval Maps

Formalization of Section 5 and Theorem `\ref{BOWEN.MAIN}` (`main.tex:160-175, 740-976`) of
*Unifying topological entropy notions for piecewise continuous maps on the interval*
(`arXiv:2404.10867`).

## Main declarations

- `modBowenBall`, `modBowenBall_eq_iInter_preimage`,
  `modBowenBall_eq_inter_sdiff_iterBoundarySet`, `isRelOpen_modBowenBall` (`main.tex:754-804`).
- `exists_cauchy_subseq_bowenDist`, `finite_of_isMetricSeparated_inter_regularPoints`,
  `metricSepMaxcard_lt_top` (`Lemma \ref{SCOMPACT}`, `Lemma \ref{SN.FINITE}`).
- `pcSpanMincard`, `exists_finset_isMetricSpanning_inter_regularPoints`, `pcSpanMincard_lt_top`,
  `pcSpanMincard_antitone`, `metricSepMaxcard_antitone`, `pcSpanMincard_le_metricSepMaxcard`,
  `metricSepMaxcard_le_pcSpanMincard_half` (`Lemma \ref{RELCOM}`, `Lemma \ref{LEMMAI}`).
- `pcEntropy_eq_coverEntropy`, `pcEntropy_eq_coverEntropy_of_homeomorph`,
  `tendsto_metricSep_pcEntropy`, `tendsto_pcSpanMincard_pcEntropy`,
  `pcEntropy_eq_metricSep_of_homeomorph`, `pcEntropy_eq_metricSpan_of_homeomorph`,
  `tendsto_metricSep_pcEntropy_of_homeomorph`, `tendsto_metricSpan_pcEntropy_of_homeomorph`
  (`Theorem \ref{BOWEN.FORMULA}`, `Theorem \ref{BOWEN.MAIN}`).
- `exists_pcMap_coverEntropy_ne_pcEntropy_of_noncompact_metric` (`main.tex:165, 743`).

## Source correspondence

- `main.tex:754-804`: modified dynamical balls (`modBowenBall` through `isRelOpen_modBowenBall`).
- `main.tex:812-835`: Bowen compactness and finiteness (`exists_cauchy_subseq_bowenDist`,
  `finite_of_isMetricSeparated_inter_regularPoints`, `metricSepMaxcard_lt_top`).
- `main.tex:843-916`: internal spanning sets and monotonicity (`pcSpanMincard` through
  `metricSepMaxcard_le_pcSpanMincard_half`).
- `main.tex:160-175, 928-975`: Bowen's formula and compact metric independence
  (`pcEntropy_eq_coverEntropy` through `tendsto_metricSpan_pcEntropy_of_homeomorph`).

## Formalization Notes

- **Case 1 (`main.tex:165, 743`)**: `Theorem \ref{BOWEN.MAIN}` claims metric invariance on generally
  non-compact `A ∩ X̃_f`; `exists_pcMap_coverEntropy_ne_pcEntropy_of_noncompact_metric` exhibits a
  2-piece pc-map `f` on `[0, 1]` with `Δ_f = {1/2}` and `A = [0, 1]` where `pcEntropy f A = 0`
  while the topologically equivalent metric `|x - y| + |(x - 1/2)⁻¹ - (y - 1/2)⁻¹|` on
  `A ∩ f.regularPoints` gives `Dynamics.coverEntropy = ⊤`. Sharp repair (`main.tex:975`): holds
  under any metric generating the topology of compact `A`
  (`pcEntropy_eq_coverEntropy_of_homeomorph`).
- `main.tex:853-857` (`Lemma \ref{RELCOM}`): uses $B(x, \epsilon)$ instead of $B^{\rho_n}(x,
  \epsilon)$; proved directly via total boundedness in `Fin n → Set.Icc a b`.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology UniformSpace
open scoped ENNReal SetRel Topology Uniformity

section ModBowenBall

/-- Modified dynamical ball `Q_A^n(z; η) := B^{ρ_n}(z; η) ∩ ⋂_{j=0}^{n-1} f^{-j}(A \ Δ_f)`
(`main.tex:756`). -/
def modBowenBall {a b : ℝ} {hab : a < b} (f : PcMap hab) (A : Set (Set.Icc a b)) (n : ℕ)
    (z : Set.Icc a b) (η : ℝ) : Set (Set.Icc a b) :=
  Dynamics.bowenBall f n z η ∩ ⋂ k : Fin n, (f^[k.1]) ⁻¹' (A \ f.boundarySet)

/-- Definitional expansion of `modBowenBall`. -/
theorem modBowenBall_def {a b : ℝ} {hab : a < b} (f : PcMap hab) (A : Set (Set.Icc a b))
    (n : ℕ) (z : Set.Icc a b) (η : ℝ) :
    modBowenBall f A n z η =
      Dynamics.bowenBall f n z η ∩ ⋂ k : Fin n, (f^[k.1]) ⁻¹' (A \ f.boundarySet) := by rfl

/-- Membership characterization for `modBowenBall`. -/
@[simp, grind =]
theorem mem_modBowenBall_iff {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} {n : ℕ} {z y : Set.Icc a b} {η : ℝ} :
    y ∈ modBowenBall f A n z η ↔
      ∀ k < n, dist (f^[k] y) (f^[k] z) < η ∧ f^[k] y ∈ A ∧ f^[k] y ∉ f.boundarySet := by
  simp only [modBowenBall_def, Set.mem_inter_iff, Dynamics.mem_bowenBall_iff, Set.mem_iInter,
    Set.mem_preimage, Set.mem_sdiff]
  exact ⟨fun ⟨h1, h2⟩ k hk ↦ ⟨h1 k hk, h2 ⟨k, hk⟩⟩,
    fun h ↦ ⟨fun k hk ↦ (h k hk).1, fun k ↦ (h k.1 k.2).2⟩⟩

/-- `NICOLE` (`main.tex:783`):
`modBowenBall f A n z η = ⋂ k : Fin n, (f^[k.1]) ⁻¹' ((Metric.ball (f^[k.1] z) η ∩ A) \ Δ_f)`. -/
theorem modBowenBall_eq_iInter_preimage {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (n : ℕ) (z : Set.Icc a b) (η : ℝ) :
    modBowenBall f A n z η =
      ⋂ k : Fin n, (f^[k.1]) ⁻¹' ((Metric.ball (f^[k.1] z) η ∩ A) \ f.boundarySet) := by
  ext y; simp only [mem_modBowenBall_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff,
    Set.mem_inter_iff, Metric.mem_ball]
  exact ⟨fun h k ↦ ⟨⟨(h k.1 k.2).1, (h k.1 k.2).2.1⟩, (h k.1 k.2).2.2⟩,
    fun h k hk ↦ ⟨(h ⟨k, hk⟩).1.1, (h ⟨k, hk⟩).1.2, (h ⟨k, hk⟩).2⟩⟩

private lemma iterate_mem_of_notMem_iterBoundarySet {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A)
    {n : ℕ} {y : Set.Icc a b} (hyA : y ∈ A) (hynot : y ∉ f.iterBoundarySet n)
    {k : ℕ} (hk : k ≤ n) : f^[k] y ∈ A := by
  rcases isInvariantOrPseudoInvariant_iff.mp hA with hinv | hpseudo
  · exact (hinv.iterate k) hyA
  · induction k with
    | zero => simpa using hyA
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hpseudo.mapsTo_sdiff_boundarySet ⟨ih (Nat.le_of_lt hk),
        fun hbd ↦ hynot (f.mem_iterBoundarySet_iff.mpr ⟨m, hk, hbd⟩)⟩

/-- `ABIERTO` (`main.tex:797`): for `f`-(pseudo-)invariant `A` and `1 ≤ n`,
`modBowenBall f A n z η = (A ∩ Dynamics.bowenBall f n z η) \ f.iterBoundarySet n`. -/
theorem modBowenBall_eq_inter_sdiff_iterBoundarySet {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A)
    {n : ℕ} (hn : 1 ≤ n) (z : Set.Icc a b) (η : ℝ) :
    modBowenBall f A n z η = (A ∩ Dynamics.bowenBall f n z η) \ f.iterBoundarySet n := by
  ext y; simp only [mem_modBowenBall_iff, Set.mem_sdiff, Set.mem_inter_iff,
    Dynamics.mem_bowenBall_iff, PcMap.mem_iterBoundarySet_iff, not_exists, not_and]
  refine ⟨fun h ↦ ⟨⟨by simpa using (h 0 hn).2.1, fun k hk ↦ (h k hk).1⟩, fun k hk ↦ (h k hk).2.2⟩,
    fun ⟨⟨hyA, hball⟩, hnot⟩ k hk ↦ ⟨hball k hk,
      iterate_mem_of_notMem_iterBoundarySet hA hyA ?_ hk.le, hnot k hk⟩⟩
  intro hmem; obtain ⟨j, hj, hbd⟩ := f.mem_iterBoundarySet_iff.mp hmem; exact hnot j hj hbd

private lemma continuousAt_iterate_of_notMem_iterBoundarySet {a b : ℝ} {hab : a < b}
    (f : PcMap hab) {n : ℕ} {x : Set.Icc a b} (hx : x ∉ f.iterBoundarySet n)
    {k : ℕ} (hk : k ≤ n) : ContinuousAt (f^[k]) x := by
  induction k with
  | zero => exact continuousAt_id
  | succ m ih =>
    rw [Function.iterate_succ']
    exact (f.continuousAt_of_notMem_boundarySet
      (fun hbd ↦ hx (f.mem_iterBoundarySet_iff.mpr ⟨m, hk, hbd⟩))).comp (ih (Nat.le_of_lt hk))

/-- Every modified dynamical ball `modBowenBall f A n z η` (`1 ≤ n`) is open in `A`
(`main.tex:774`). -/
theorem isRelOpen_modBowenBall {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A) {n : ℕ} (hn : 1 ≤ n)
    (z : Set.Icc a b) (η : ℝ) :
    ∃ U : Set (Set.Icc a b), IsOpen U ∧ modBowenBall f A n z η = U ∩ A := by
  refine ⟨Dynamics.bowenBall f n z η ∩ (f.iterBoundarySet n)ᶜ, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]; rintro x ⟨hxball, hxnot⟩
    have heq : Dynamics.bowenBall f n z η =
        ⋂ k : Fin n, (f^[k.1]) ⁻¹' Metric.ball (f^[k.1] z) η := by
      ext y; simp only [Dynamics.mem_bowenBall_iff, Set.mem_iInter, Set.mem_preimage,
        Metric.mem_ball]
      exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩
    refine Filter.inter_mem (heq ▸ Filter.iInter_mem.mpr fun k ↦
      (continuousAt_iterate_of_notMem_iterBoundarySet f hxnot k.isLt.le).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr
          ((Dynamics.mem_bowenBall_iff.mp hxball) k.1 k.2))))
      ((f.isClosed_iterBoundarySet n).isOpen_compl.mem_nhds hxnot)
  · rw [modBowenBall_eq_inter_sdiff_iterBoundarySet hA hn]; ext y; simp; tauto

end ModBowenBall

section BowenCompactnessAndSeparated

private lemma bowenDist_lt_iff_pi_dist_lt {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {n : ℕ} (hn : 1 ≤ n) {x y : Set.Icc a b} {ε : ℝ} (hε : 0 < ε) :
    Dynamics.bowenDist f n x y < ε ↔
      dist (fun k : Fin n ↦ f^[k.1] x) (fun k : Fin n ↦ f^[k.1] y) < ε := by
  rw [← Dynamics.mem_bowenBall_iff_bowenDist_lt hn, Dynamics.mem_bowenBall_iff, dist_pi_lt_iff hε]
  exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩

/-- `Lemma \ref{SCOMPACT}` (`main.tex:812-814`): for `1 ≤ n` and `f`-(pseudo-)invariant `A`, every
sequence in `A ∩ f.regularPoints` has a subsequence that is Cauchy with respect to
`Dynamics.bowenDist f n` (generalizing `main.tex:813` by deriving nonemptiness from `x 0`). -/
theorem exists_cauchy_subseq_bowenDist {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A) {n : ℕ} (hn : 1 ≤ n)
    {x : ℕ → Set.Icc a b} (hx : ∀ k, x k ∈ A ∩ f.regularPoints) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
        Dynamics.bowenDist f n (x (φ i)) (x (φ j)) < ε := by
  have hstep : ∀ m ≤ n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j < m, ∃ y ∈ closure A, Tendsto (fun k ↦ f^[j] (x (φ k))) atTop (𝓝 y) := by
    intro m hm
    induction m with
    | zero => exact ⟨id, strictMono_id, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    | succ m ih =>
      obtain ⟨φ, hφ_mono, hφ_lim⟩ := ih (Nat.le_of_lt hm)
      obtain ⟨y, hy_clo, ψ, hψ_mono, hψ_lim⟩ :=
        (isClosed_closure : IsClosed (closure A)).isCompact.tendsto_subseq fun k ↦
          subset_closure ((hA.mapsTo_inter_regularPoints.iterate m) (hx (φ k))).1
      refine ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · obtain ⟨z, hz_clo, hz_lim⟩ := hφ_lim j hlt
        exact ⟨z, hz_clo, hz_lim.comp hψ_mono.tendsto_atTop⟩
      · exact ⟨y, hy_clo, hψ_lim⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hstep n le_rfl
  refine ⟨φ, hφ_mono, fun ε hε ↦ ?_⟩
  choose N hN using fun j : Fin n ↦
    Metric.cauchySeq_iff.mp (hφ_lim j.1 j.isLt).choose_spec.2.cauchySeq ε hε
  refine ⟨Finset.univ.sup N, fun i j hi hj ↦ (Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mp
    fun k hk ↦ hN ⟨k, hk⟩ i
      (le_trans (Finset.le_sup (Finset.mem_univ (⟨k, hk⟩ : Fin n))) hi) j
      (le_trans (Finset.le_sup (Finset.mem_univ (⟨k, hk⟩ : Fin n))) hj)⟩

/-- `Lemma \ref{SN.FINITE}` (`main.tex:826-828`), finiteness of any separated subset: for
`f`-(pseudo-)invariant `A`, `1 ≤ n`, and `0 < ε`, every `(n, ε)`-separated subset `E` of
`A ∩ f.regularPoints` is finite (generalizing `main.tex:827` by not needing
`(A ∩ f.regularPoints).Nonempty`). -/
theorem finite_of_isMetricSeparated_inter_regularPoints {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) {E : Set (Set.Icc a b)}
    (hE : Dynamics.IsMetricSeparated f (A ∩ f.regularPoints) n ε E) : E.Finite := by
  by_contra hinf
  let g := Set.Infinite.natEmbedding E hinf
  obtain ⟨φ, hφ_mono, hcauchy⟩ := exists_cauchy_subseq_bowenDist hA hn (fun k ↦ hE.1 (g k).2)
  obtain ⟨N, hN⟩ := hcauchy ε hε
  have hne : (g (φ N)).1 ≠ (g (φ (N + 1))).1 := fun heq ↦
    (hφ_mono (Nat.lt_succ_self N)).ne (g.injective (Subtype.ext heq))
  exact (hN N (N + 1) le_rfl (Nat.le_succ N)).not_ge
    (((Dynamics.isMetricSeparated_iff_bowenDist hn).mp hE).2 (g (φ N)).2 (g (φ (N + 1))).2 hne)

private lemma exists_finset_isMetricSpanning_aux {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (Set.Icc a b), (E : Set (Set.Icc a b)) ⊆ A ∩ f.regularPoints ∧
      Dynamics.IsMetricSpanning f (A ∩ f.regularPoints) n ε E := by
  classical
  let K : Set (Fin n → Set.Icc a b) := Set.pi Set.univ fun _ ↦ closure A
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ_pi fun _ ↦ isClosed_closure.isCompact : IsCompact K).totallyBounded
    (ε / 2) (half_pos hε)
  let Φ : Set.Icc a b → (Fin n → Set.Icc a b) := fun x k ↦ f^[k.1] x
  let u := ht_fin.toFinset.filter fun c ↦
    (Metric.ball c (ε / 2) ∩ Φ '' (A ∩ f.regularPoints)).Nonempty
  have hpt : ∀ c ∈ u, ∃ x ∈ A ∩ f.regularPoints, Φ x ∈ Metric.ball c (ε / 2) := fun c hc ↦ by
    obtain ⟨_, hmem, x, hx, rfl⟩ := (Finset.mem_filter.mp hc).2; exact ⟨x, hx, hmem⟩
  choose g hg_mem hg_ball using hpt
  refine ⟨u.attach.image fun c ↦ g c.1 c.2, ?_, fun y hy ↦ ?_⟩
  · intro x hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨c, _, rfl⟩
    exact hg_mem c.1 c.2
  · obtain ⟨c, hct, hyc⟩ := Set.mem_iUnion₂.mp (ht_cov fun k _ ↦
      subset_closure ((hA.mapsTo_inter_regularPoints.iterate k.1) hy).1)
    have hcu : c ∈ u :=
      Finset.mem_filter.mpr ⟨ht_fin.mem_toFinset.mpr hct, ⟨Φ y, hyc, y, hy, rfl⟩⟩
    refine ⟨g c hcu, Finset.mem_image.mpr ⟨⟨c, hcu⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [Dynamics.mem_bowenBall_iff_bowenDist_lt hn, bowenDist_lt_iff_pi_dist_lt f hn hε]
    linarith [dist_triangle_right (Φ y) (Φ (g c hcu)) c,
      Metric.mem_ball.mp hyc, Metric.mem_ball.mp (hg_ball c hcu)]

private lemma card_le_of_isMetricSeparated_isMetricSpanning_half {α : Type*} [PseudoMetricSpace α]
    {T : α → α} {F : Set α} {n : ℕ} {ε : ℝ}
    {E G : Finset α} (hE : Dynamics.IsMetricSeparated T F n ε E)
    (hG : Dynamics.IsMetricSpanning T F n (ε / 2) G) : E.card ≤ G.card := by
  classical
  choose! φ hφG hφball using fun x hx ↦ hG x (hE.1 hx)
  refine Finset.card_le_card_of_injOn φ (fun x hx ↦ hφG x hx) fun x hx z hz hxz ↦ ?_
  by_contra hne; obtain ⟨k, hk, hge⟩ := hE.2 hx hz hne
  have h1 := (Dynamics.mem_bowenBall_iff.mp (hφball x hx)) k hk
  have h2 := hxz ▸ (Dynamics.mem_bowenBall_iff.mp (hφball z hz)) k hk
  linarith [dist_triangle_right (T^[k] x) (T^[k] z) (T^[k] (φ x))]

/-- `Lemma \ref{SN.FINITE}` (`main.tex:826-828`): for `f`-(pseudo-)invariant `A`, `1 ≤ n`, and
`0 < ε`, the maximal `(n, ε)`-separated cardinality satisfies
`Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε < ⊤` (generalizing `main.tex:827` by not
needing `(A ∩ f.regularPoints).Nonempty`). -/
theorem metricSepMaxcard_lt_top {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε < ⊤ := by
  obtain ⟨G, _, hGspan⟩ := exists_finset_isMetricSpanning_aux hA hn (half_pos hε)
  rw [Dynamics.metricSepMaxcard_def]
  exact (iSup₂_le fun _ hE ↦ WithTop.coe_le_coe.mpr
    (card_le_of_isMetricSeparated_isMetricSpanning_half hE hGspan)).trans_lt
      (WithTop.coe_lt_top G.card)

end BowenCompactnessAndSeparated

section InternalSpanning

private lemma isMetricSeparated_card_le_metricSepMaxcard {α : Type*} [PseudoMetricSpace α]
    {T : α → α} {F : Set α} {n : ℕ} {ε : ℝ} {s : Finset α}
    (h : Dynamics.IsMetricSeparated T F n ε s) :
    (s.card : ℕ∞) ≤ Dynamics.metricSepMaxcard T F n ε :=
  Dynamics.metricSepMaxcard_def T F n ε ▸ le_iSup₂ (f := fun (E : Finset α)
    (_ : Dynamics.IsMetricSeparated T F n ε E) ↦ (E.card : ℕ∞)) s h

/-- Minimal cardinality `r_n(A; f, ε) ∈ ℕ∞` of a finite `(n, ε)`-spanning subset of
`A ∩ f.regularPoints` (`main.tex:862`). -/
noncomputable def pcSpanMincard {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (E : Finset (Set.Icc a b)) (_ : (E : Set (Set.Icc a b)) ⊆ A ∩ f.regularPoints)
    (_ : Dynamics.IsMetricSpanning f (A ∩ f.regularPoints) n ε E), (E.card : ℕ∞)

/-- Definitional expansion of `pcSpanMincard`. -/
theorem pcSpanMincard_def {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (n : ℕ) (ε : ℝ) :
    pcSpanMincard f A n ε =
      ⨅ (E : Finset (Set.Icc a b)) (_ : (E : Set (Set.Icc a b)) ⊆ A ∩ f.regularPoints)
        (_ : Dynamics.IsMetricSpanning f (A ∩ f.regularPoints) n ε E), (E.card : ℕ∞) := by rfl

/-- Upper bound on `pcSpanMincard` from any finite `(n, ε)`-spanning subset of
`A ∩ f.regularPoints`. -/
theorem pcSpanMincard_le_card {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} {n : ℕ} {ε : ℝ} {E : Finset (Set.Icc a b)}
    (hEA : (E : Set (Set.Icc a b)) ⊆ A ∩ f.regularPoints)
    (hEspan : Dynamics.IsMetricSpanning f (A ∩ f.regularPoints) n ε E) :
    pcSpanMincard f A n ε ≤ (E.card : ℕ∞) :=
  iInf_le_of_le E (iInf₂_le hEA hEspan)

/-- External spanning cardinality never exceeds internal spanning cardinality:
`Dynamics.metricSpanMincard f (A ∩ f.regularPoints) n ε ≤ pcSpanMincard f A n ε`. -/
theorem metricSpanMincard_le_pcSpanMincard {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (n : ℕ) (ε : ℝ) :
    Dynamics.metricSpanMincard f (A ∩ f.regularPoints) n ε ≤ pcSpanMincard f A n ε :=
  le_iInf fun E ↦ le_iInf fun _ ↦ le_iInf fun hspan ↦ iInf_le_of_le E (iInf_le _ hspan)

/-- `Lemma \ref{RELCOM}` (`main.tex:843-845`): for `f`-(pseudo-)invariant `A`, `1 ≤ n`, and
`0 < ε`, there exists a finite `(n, ε)`-spanning subset `E ⊆ A ∩ f.regularPoints`
(generalizing `main.tex:844` by not needing `(A ∩ f.regularPoints).Nonempty`). -/
theorem exists_finset_isMetricSpanning_inter_regularPoints {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (Set.Icc a b), (E : Set (Set.Icc a b)) ⊆ A ∩ f.regularPoints ∧
      Dynamics.IsMetricSpanning f (A ∩ f.regularPoints) n ε E :=
  exists_finset_isMetricSpanning_aux hA hn hε

/-- Finiteness of `pcSpanMincard f A n ε` for `f`-(pseudo-)invariant `A`, `1 ≤ n`, and `0 < ε`
(`main.tex:862`, generalizing by not needing `(A ∩ f.regularPoints).Nonempty`). -/
theorem pcSpanMincard_lt_top {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hA : IsInvariantOrPseudoInvariant f A) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) : pcSpanMincard f A n ε < ⊤ :=
  let ⟨E, hEA, hEspan⟩ := exists_finset_isMetricSpanning_inter_regularPoints hA hn hε
  (pcSpanMincard_le_card hEA hEspan).trans_lt (WithTop.coe_lt_top E.card)

/-- `Lemma \ref{LEMMAI}(i)` (`main.tex:871`): `pcSpanMincard f A n` is antitone in `ε`. -/
theorem pcSpanMincard_antitone {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (n : ℕ) : Antitone fun ε : ℝ ↦ pcSpanMincard f A n ε := by
  intro ε₁ ε₂ hε
  refine le_iInf fun E ↦ le_iInf fun hEA ↦ le_iInf fun hspan ↦ pcSpanMincard_le_card hEA ?_
  intro y hy; obtain ⟨x, hxE, hxy⟩ := hspan y hy
  exact ⟨x, hxE, fun k hk ↦ lt_of_lt_of_le ((Dynamics.mem_bowenBall_iff.mp hxy) k hk) hε⟩

/-- `Lemma \ref{LEMMAI}(i)` (`main.tex:871`): `Dynamics.metricSepMaxcard` on `A ∩ f.regularPoints`
is antitone in `ε`. -/
theorem metricSepMaxcard_antitone {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (n : ℕ) :
    Antitone fun ε : ℝ ↦ Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε := by
  intro ε₁ ε₂ hε; dsimp only
  rw [Dynamics.metricSepMaxcard_def, Dynamics.metricSepMaxcard_def]
  refine iSup₂_le fun E hE ↦ le_iSup₂_of_le E ⟨hE.1, fun x hx y hy hne ↦ ?_⟩ le_rfl
  obtain ⟨k, hk, hge⟩ := hE.2 hx hy hne; exact ⟨k, hk, hε.trans hge⟩

/-- `Lemma \ref{LEMMAI}(ii)` first inequality (`main.tex:875`):
`pcSpanMincard f A n ε ≤ Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε` for `0 < ε`. -/
theorem pcSpanMincard_le_metricSepMaxcard {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    pcSpanMincard f A n ε ≤ Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε := by
  classical
  rcases eq_top_or_lt_top (Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε) with htop | hfin
  · exact htop ▸ le_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  let S := Finset.card '' {s : Finset (Set.Icc a b) |
    Dynamics.IsMetricSeparated f (A ∩ f.regularPoints) n ε s}
  have hbdd : BddAbove S := ⟨k, fun _ ⟨s, hs, hcard⟩ ↦ by
    dsimp only [Set.mem_ofPred_eq] at hs
    rw [← hcard, ← ENat.natCast_le_natCast, hk]
    exact isMetricSeparated_card_le_metricSepMaxcard hs⟩
  have hnemp : S.Nonempty := ⟨0, ∅, by simp [Dynamics.isMetricSeparated_iff], Finset.card_empty⟩
  obtain ⟨s, hs, hs_max⟩ := Nat.sSup_mem hnemp hbdd
  dsimp only [Set.mem_ofPred_eq] at hs
  have hs_span : Dynamics.IsMetricSpanning f (A ∩ f.regularPoints) n ε s := fun y hy ↦ by
    by_contra! hfar
    have hy_not : y ∉ s := fun hys ↦
      hfar y hys (Dynamics.mem_bowenBall_iff.mpr fun _ _ ↦ by simpa [dist_self] using hε)
    have hins : Dynamics.IsMetricSeparated f (A ∩ f.regularPoints) n ε
        (insert y s : Finset (Set.Icc a b)) := by
      rw [Finset.coe_insert]; refine ⟨Set.insert_subset hy hs.1, fun a ha b hb hab_ne ↦ ?_⟩
      rcases Set.mem_insert_iff.mp ha with rfl | has <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbs
      · exact absurd rfl hab_ne
      · have hnot := hfar b hbs; rw [Dynamics.mem_bowenBall_iff] at hnot
        push Not at hnot; exact hnot
      · have hnot := hfar a has; rw [Dynamics.mem_bowenBall_iff] at hnot; push Not at hnot
        obtain ⟨j, hj, hge⟩ := hnot; exact ⟨j, hj, by rwa [dist_comm]⟩
      · exact hs.2 has hbs hab_ne
    have hle_sup := le_csSup hbdd ⟨insert y s, hins, rfl⟩
    rw [← hs_max, Finset.card_insert_of_notMem hy_not] at hle_sup; omega
  exact (pcSpanMincard_le_card hs.1 hs_span).trans (isMetricSeparated_card_le_metricSepMaxcard hs)

/-- `Lemma \ref{LEMMAI}(ii)` second inequality (`main.tex:875`):
`Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε ≤ pcSpanMincard f A n (ε / 2)` for
`0 < ε`. -/
theorem metricSepMaxcard_le_pcSpanMincard_half {a b : ℝ} {hab : a < b} (f : PcMap hab)
    (A : Set (Set.Icc a b)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε ≤ pcSpanMincard f A n (ε / 2) :=
  (Dynamics.metricSepMaxcard_le_metricSpanMincard_half f (A ∩ f.regularPoints) n hε).trans
    (metricSpanMincard_le_pcSpanMincard f A n (ε / 2))

end InternalSpanning

section BowensFormulaAndMetricIndependence

private lemma coe_pcCoverEntropy_eq_akmCoverEntropy {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {𝒞 : Set (Set (Set.Icc a b))}
    (h𝒞 : IsRelOpenCover A A 𝒞) :
    ((pcCoverEntropy f A 𝒞 : ℝ) : EReal) =
      Dynamics.akmCoverEntropy f (A ∩ regularPointsOf f f.boundarySet) 𝒞 := by
  have hfin : Dynamics.subcoverMincard (A ∩ regularPointsOf f f.boundarySet) 𝒞 < ⊤ :=
    f.regularPoints_eq ▸ (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top hAc)
  rw [pcCoverEntropy_def]
  exact coe_coverEntropyOf_eq_akmCoverEntropy (f.regularPoints_eq ▸ hne)
    (f.regularPoints_eq ▸ hA.mapsTo_inter_regularPoints) hfin

private lemma metricSep_expGrowthSup_le_pcEntropy {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ExpGrowth.expGrowthSup
        (fun n ↦ (Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε : ℝ≥0∞)) ≤
      pcEntropy f A := by
  classical
  obtain ⟨t, htA, _, htcov⟩ := hAc.elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (div_pos hε three_pos)⟩)
  let 𝒞 : Set (Set (Set.Icc a b)) := (fun x ↦ Metric.ball x (ε / 3) ∩ A) '' t
  have h𝒞cov : IsRelOpenCover A A 𝒞 := by
    rw [isRelOpenCover_iff, isPcCover_iff, isCollection_iff]
    refine ⟨⟨?_, ?_, fun y hy ↦ ?_⟩,
      fun _ ⟨z, _, hz⟩ ↦ ⟨Metric.ball z (ε / 3), Metric.isOpen_ball, hz.symm⟩⟩
    · rintro ⟨x, hxt, h0⟩
      have hx : x ∈ Metric.ball x (ε / 3) ∩ A := ⟨Metric.mem_ball_self (by positivity), htA hxt⟩
      dsimp only at h0; rwa [h0] at hx
    · obtain ⟨x₀, hx₀A, _⟩ := hne; obtain ⟨z, hzt, _⟩ := Set.mem_iUnion₂.mp (htcov hx₀A)
      exact ⟨_, z, hzt, rfl⟩
    · obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (htcov hy)
      exact Set.mem_sUnion.mpr ⟨_, ⟨z, hzt, rfl⟩, hyz, hy⟩
  have hcard_le : ∀ n : ℕ, 1 ≤ n →
      Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε ≤
        Dynamics.subcoverMincard (A ∩ f.regularPoints) (pcDynCover f f.boundarySet 𝒞 n) := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [subcoverMincard_pcDynCover_eq_dynSetCover (fun _ hx ↦ f.regularPoints_eq ▸ hx.2),
      Dynamics.metricSepMaxcard_def]
    refine iSup₂_le fun E hE ↦ le_iInf fun G ↦ le_iInf fun hGsub ↦ le_iInf fun hGcov ↦ ?_
    have hmap : ∀ x ∈ E, ∃ D ∈ G, x ∈ D := fun x hx ↦ by
      obtain ⟨D, hDG, hxD⟩ := Set.mem_iUnion₂.mp (hGcov (hE.1 hx)); exact ⟨D, hDG, hxD⟩
    choose! φ hφG hφmem using hmap
    refine WithTop.coe_le_coe.mpr (Finset.card_le_card_of_injOn φ (fun x hx ↦ hφG x hx) ?_)
    intro x hx y hy hxy; by_contra hne_xy
    obtain ⟨k, hk, hge⟩ := hE.2 hx hy hne_xy
    obtain ⟨B, hB𝒞, hBeq⟩ := Dynamics.mem_dynSetCover_succ_iff.mp (hGsub (hφG x hx))
    have hxB : x ∈ φ x := hφmem x hx; have hyB : y ∈ φ x := hxy ▸ hφmem y hy
    rw [hBeq] at hxB hyB; obtain ⟨z, _, hz_eq⟩ := hB𝒞 ⟨k, hk⟩
    have hfx := hz_eq ▸ Set.mem_preimage.mp (Set.mem_iInter.mp hxB ⟨k, hk⟩)
    have hfy := hz_eq ▸ Set.mem_preimage.mp (Set.mem_iInter.mp hyB ⟨k, hk⟩)
    exact (by linarith [dist_triangle_right (f^[k] x) (f^[k] y) z,
      Metric.mem_ball.mp hfx.1, Metric.mem_ball.mp hfy.1] : dist (f^[k] x) (f^[k] y) < ε).not_ge hge
  have hev : (fun n ↦ (Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε : ℝ≥0∞)) ≤ᶠ[atTop]
      fun n ↦ (Dynamics.subcoverMincard (A ∩ f.regularPoints)
        (Dynamics.dynSetCover f 𝒞 n) : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← subcoverMincard_pcDynCover_eq_dynSetCover (Δ := f.boundarySet)
      (fun _ hx ↦ f.regularPoints_eq ▸ hx.2)]
    exact ENat.toENNReal_mono (hcard_le n hn)
  have h1 : ExpGrowth.expGrowthSup
      (fun n ↦ (Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε : ℝ≥0∞)) ≤
      ((pcCoverEntropy f A 𝒞 : ℝ) : EReal) := by
    rw [coe_pcCoverEntropy_eq_akmCoverEntropy hAc hA hne h𝒞cov]
    simpa only [f.regularPoints_eq, Dynamics.akmCoverEntropy_def] using
      ExpGrowth.expGrowthSup_eventually_monotone hev
  exact h1.trans (by
    rw [pcCoverEntropy_def, pcEntropy_def]; exact coe_coverEntropyOf_le_entropyOf f _ A h𝒞cov)

private lemma pcCoverEntropy_le_coverEntropy {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {𝒞 : Set (Set (Set.Icc a b))}
    (h𝒞 : IsRelOpenCover A A 𝒞) :
    ((pcCoverEntropy f A 𝒞 : ℝ) : EReal) ≤ Dynamics.coverEntropy f (A ∩ f.regularPoints) := by
  classical
  have h𝒞' := isRelOpenCover_iff.mp h𝒞
  choose U_of hUo hUeq using fun C : {C // C ∈ 𝒞} ↦ h𝒞'.2 C.1 C.2
  have hcov_U : A ⊆ ⋃ C : {C // C ∈ 𝒞}, U_of C := fun x hxA ↦ by
    obtain ⟨C, hC𝒞, hxC⟩ := Set.mem_sUnion.mp ((isPcCover_iff.mp h𝒞'.1).2.2 hxA)
    have hxU : x ∈ U_of ⟨C, hC𝒞⟩ ∩ A := hUeq ⟨C, hC𝒞⟩ ▸ hxC
    exact Set.mem_iUnion.mpr ⟨⟨C, hC𝒞⟩, hxU.1⟩
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric hAc hUo hcov_U
  have hcard_le : ∀ n : ℕ, 1 ≤ n →
      Dynamics.subcoverMincard (A ∩ f.regularPoints) (pcDynCover f f.boundarySet 𝒞 n) ≤
        pcSpanMincard f A n ε := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    refine le_iInf fun E ↦ le_iInf fun hEA ↦ le_iInf fun hEspan ↦ ?_
    have hleb_pt : ∀ (x : E) (k : Fin (m + 1)), ∃ C ∈ 𝒞, Metric.ball (f^[k.1] x.1) ε ∩ A ⊆ C := by
      intro x k; obtain ⟨C, hCb⟩ := hleb (f^[k.1] x.1)
        ((hA.mapsTo_inter_regularPoints.iterate k.1) (hEA x.2)).1
      exact ⟨C.1, C.2, fun _ ⟨hyb, hyA⟩ ↦ hUeq C ▸ ⟨hCb hyb, hyA⟩⟩
    choose C_of hC_mem hC_sub using hleb_pt
    let D : E → Set (Set.Icc a b) := fun x ↦
      ⋂ k : Fin (m + 1), (f^[k.1]) ⁻¹' (C_of x k \ f.boundarySet)
    have hD_mem : ∀ x : E, D x ∈ pcDynCover f f.boundarySet 𝒞 (m + 1) := fun x ↦ by
      rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
      have hfk : ∀ k : Fin (m + 1), f^[k.1] x.1 ∈ A ∩ f.regularPoints := fun k ↦
        (hA.mapsTo_inter_regularPoints.iterate k.1) (hEA x.2)
      have hx_in : x.1 ∈ D x := Set.mem_iInter.mpr fun k ↦
        ⟨hC_sub x k ⟨Metric.mem_ball_self hε, (hfk k).1⟩, f.mem_regularPoints_iff.mp (hfk k).2 0⟩
      refine ⟨⟨x.1, hx_in⟩, fun k ↦ (f^[k.1]) ⁻¹' (C_of x k \ f.boundarySet), fun k ↦ ?_, rfl⟩
      exact mem_pcPreimage_iff.mpr ⟨⟨x.1, Set.mem_iInter.mp hx_in k⟩, C_of x k \ f.boundarySet,
        mem_pcSdiff_iff.mpr ⟨⟨f^[k.1] x.1, hC_sub x k ⟨Metric.mem_ball_self hε, (hfk k).1⟩,
          f.mem_regularPoints_iff.mp (hfk k).2 0⟩, C_of x k, hC_mem x k, rfl⟩, rfl⟩
    let G : Finset (Set (Set.Icc a b)) := E.attach.image D
    have hG_sub : (G : Set (Set (Set.Icc a b))) ⊆ pcDynCover f f.boundarySet 𝒞 (m + 1) := by
      intro _ hB; rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨x, _, rfl⟩; exact hD_mem x
    have hG_cov : A ∩ f.regularPoints ⊆ ⋃ B ∈ G, B := fun y hy ↦ by
      obtain ⟨x, hxE, hyx⟩ := hEspan y hy
      refine Set.mem_iUnion₂.mpr ⟨D ⟨x, hxE⟩,
        Finset.mem_image_of_mem D (Finset.mem_attach E ⟨x, hxE⟩), Set.mem_iInter.mpr fun k ↦ ?_⟩
      have hfky := (hA.mapsTo_inter_regularPoints.iterate k.1) hy
      exact ⟨hC_sub ⟨x, hxE⟩ k ⟨(Dynamics.mem_bowenBall_iff.mp hyx) k.1 k.2, hfky.1⟩,
        f.mem_regularPoints_iff.mp hfky.2 0⟩
    exact (Dynamics.subcoverMincard_le_card hG_sub hG_cov).trans
      (WithTop.coe_le_coe.mpr (Finset.card_image_le.trans (by simp)))
  have hev : (fun n ↦ (Dynamics.subcoverMincard (A ∩ f.regularPoints)
      (Dynamics.dynSetCover f 𝒞 n) : ℝ≥0∞)) ≤ᶠ[atTop]
      fun n ↦ (Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← subcoverMincard_pcDynCover_eq_dynSetCover (Δ := f.boundarySet)
      (fun _ hx ↦ f.regularPoints_eq ▸ hx.2)]
    exact ENat.toENNReal_mono ((hcard_le n hn).trans (pcSpanMincard_le_metricSepMaxcard f A n hε))
  have h1 : ((pcCoverEntropy f A 𝒞 : ℝ) : EReal) ≤ ExpGrowth.expGrowthSup
      (fun n ↦ (Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε : ℝ≥0∞)) := by
    rw [coe_pcCoverEntropy_eq_akmCoverEntropy hAc hA hne h𝒞]
    simpa only [Dynamics.akmCoverEntropy_def, f.regularPoints_eq] using
      ExpGrowth.expGrowthSup_eventually_monotone hev
  refine h1.trans ?_
  rw [Dynamics.coverEntropy_eq_sSup_metricSep, sSup_image]
  exact le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ ExpGrowth.expGrowthSup fun n ↦
    (Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n r : ℝ≥0∞)) ε hε

/-- **Bowen's formula** (`Theorem \ref{BOWEN.FORMULA}` / `Theorem \ref{BOWEN.MAIN}`,
`main.tex:160-165, 928-972`): for compact `f`-(pseudo-)invariant `A` with
`(A ∩ f.regularPoints).Nonempty`, `pcEntropy f A` coincides with `Dynamics.coverEntropy` on
`A ∩ f.regularPoints`. -/
theorem pcEntropy_eq_coverEntropy {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) :
    pcEntropy f A = Dynamics.coverEntropy f (A ∩ f.regularPoints) := by
  refine le_antisymm ?_ ?_
  · rw [pcEntropy_def, entropyOf_def]
    refine iSup₂_le fun 𝒞 h𝒞 ↦ ?_
    have h := pcCoverEntropy_le_coverEntropy hAc hA hne h𝒞; rwa [pcCoverEntropy_def] at h
  · rw [Dynamics.coverEntropy_eq_sSup_metricSep, sSup_image]
    exact iSup₂_le fun ε hε ↦ metricSep_expGrowthSup_le_pcEntropy hAc hA hne hε

private lemma coverMincard_le_of_map {α β : Type*} {T₁ : α → α} {T₂ : β → β}
    {F₁ : Set α} {F₂ : Set β} {U : SetRel α α} {V : SetRel β β} {n : ℕ}
    (hcard : ∀ t : Finset β, Dynamics.IsDynCoverOf T₂ F₂ V n t →
      (∀ z ∈ t, ((Dynamics.dynEntourage T₂ V n).ball z ∩ F₂).Nonempty) →
      ∃ t' : Finset α, t'.card ≤ t.card ∧ Dynamics.IsDynCoverOf T₁ F₁ U n t') :
    Dynamics.coverMincard T₁ F₁ U n ≤ Dynamics.coverMincard T₂ F₂ V n := by
  rcases eq_top_or_lt_top (Dynamics.coverMincard T₂ F₂ V n) with htop | hfin
  · exact htop ▸ le_top
  obtain ⟨s, hs_cov, hs_card⟩ := (Dynamics.coverMincard_finite_iff T₂ F₂ V n).mp hfin
  obtain ⟨t, ht_cov, ht_card, ht_inter⟩ := hs_cov.nonempty_inter
  obtain ⟨t', ht'_card, ht'_cov⟩ := hcard t ht_cov ht_inter
  exact ht'_cov.coverMincard_le_card.trans
    ((WithTop.coe_le_coe.mpr (ht'_card.trans ht_card)).trans_eq hs_card)

private lemma coverEntropy_eq_coverEntropy_of_homeomorph {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    {τ : Type*} [MetricSpace τ] (e : ↥A ≃ₜ τ) (T : τ → τ)
    (hT : ∀ (x : ↥A) (hx : x.1 ∈ f.regularPoints),
      T (e x) = e ⟨f x.1, (hA.mapsTo_inter_regularPoints ⟨x.2, hx⟩).1⟩) :
    Dynamics.coverEntropy f (A ∩ f.regularPoints) =
      Dynamics.coverEntropy T (e '' {x : ↥A | x.1 ∈ f.regularPoints}) := by
  classical
  have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hAc
  have : CompactSpace τ := isCompact_univ_iff.mp
    ((e.surjective.range_eq ▸ Set.image_univ (f := e)) ▸ isCompact_univ.image e.continuous)
  have he_uc := CompactSpace.uniformContinuous_of_continuous e.continuous
  have he_symm_uc := CompactSpace.uniformContinuous_of_continuous e.symm.continuous
  let F_A : Set ↥A := {x : ↥A | x.1 ∈ f.regularPoints}
  have hT_iter : ∀ (x : ↥A) (hx : x.1 ∈ f.regularPoints) (k : ℕ),
      T^[k] (e x) = e ⟨f^[k] x.1, (hA.mapsTo_inter_regularPoints.iterate k ⟨x.2, hx⟩).1⟩ := by
    intro x hx k; induction k with
    | zero => rfl
    | succ k ih =>
      have hk := hA.mapsTo_inter_regularPoints.iterate k ⟨x.2, hx⟩
      rw [Function.iterate_succ_apply', ih, hT ⟨f^[k] x.1, hk.1⟩ hk.2]
      exact congrArg e (Subtype.ext (Function.iterate_succ_apply' f k x.1).symm)
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) (iSup₂_le fun U hU ↦ ?_)
  · let ψ : τ → Set.Icc a b := Subtype.val ∘ e.symm
    obtain ⟨V, hV_uni, hV_symm, hVV⟩ := comp_symm_mem_uniformity_sets
      (uniformContinuous_def.mp (uniformContinuous_subtype_val.comp he_symm_uc) U hU)
    refine (ExpGrowth.expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono
      (coverMincard_le_of_map fun t ht_cov ht_inter ↦ ?_)).trans
      (Dynamics.coverEntropyEntourage_le_coverEntropy T (e '' F_A) hV_uni)
    have hw_ex : ∀ z : t, ∃ x : ↥A, x.1 ∈ f.regularPoints ∧
        e x ∈ (Dynamics.dynEntourage T V n).ball z.1 := fun z ↦ by
      obtain ⟨_, hb, x, hxF, rfl⟩ := ht_inter z.1 z.2; exact ⟨x, hxF, hb⟩
    choose w hw_reg hw_ball using hw_ex
    refine ⟨t.attach.image fun z ↦ (w z).1, Finset.card_image_le.trans (by simp), fun y hy ↦ ?_⟩
    obtain ⟨z, hz_coe, hy_ball⟩ := ht_cov ⟨⟨y, hy.1⟩, hy.2, rfl⟩
    have hz : z ∈ t := Finset.mem_coe.mp hz_coe
    refine ⟨(w ⟨z, hz⟩).1, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_attach t ⟨z, hz⟩)), ?_⟩
    rw [Dynamics.mem_dynEntourage]; intro k hk
    have hwb : T^[k] (e (w ⟨z, hz⟩)) ∈ SetRel.ball V (T^[k] z) :=
      (Dynamics.mem_ball_dynEntourage.mp (hw_ball ⟨z, hz⟩)) k hk
    have hcomp : (T^[k] (e ⟨y, hy.1⟩), T^[k] (e (w ⟨z, hz⟩))) ∈ (Prod.map ψ ψ) ⁻¹' U :=
      hVV ⟨T^[k] z, (Dynamics.mem_dynEntourage.mp hy_ball) k hk,
        hV_symm.symm _ _ (SetRel.mem_ball.mp hwb)⟩
    change (ψ (T^[k] (e ⟨y, hy.1⟩)), ψ (T^[k] (e (w ⟨z, hz⟩)))) ∈ U at hcomp
    rw [hT_iter ⟨y, hy.1⟩ hy.2 k, hT_iter (w ⟨z, hz⟩) (hw_reg ⟨z, hz⟩) k] at hcomp
    simpa only [ψ, Function.comp_apply, Homeomorph.symm_apply_apply] using hcomp
  · have hV₁_uni : (Prod.map e e) ⁻¹' U ∈ 𝓤 ↥A := uniformContinuous_def.mp he_uc U hU
    rw [uniformity_subtype, Filter.mem_comap] at hV₁_uni
    obtain ⟨V₂, hV₂_uni, hV₂_sub⟩ := hV₁_uni
    obtain ⟨V, hV_uni, hV_symm, hVV⟩ := comp_symm_mem_uniformity_sets hV₂_uni
    refine (ExpGrowth.expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono
      (coverMincard_le_of_map fun t ht_cov ht_inter ↦ ?_)).trans
      (Dynamics.coverEntropyEntourage_le_coverEntropy f (A ∩ f.regularPoints) hV_uni)
    have hw_ex : ∀ z : t, ∃ w : Set.Icc a b, w ∈ A ∩ f.regularPoints ∧
        w ∈ (Dynamics.dynEntourage f V n).ball z.1 := fun z ↦ by
      obtain ⟨w, hwb, hwm⟩ := ht_inter z.1 z.2; exact ⟨w, hwm, hwb⟩
    choose w hw_mem hw_ball using hw_ex
    have hwA : ∀ z : t, w z ∈ A := fun z ↦ (hw_mem z).1
    refine ⟨t.attach.image fun z ↦ e ⟨w z, hwA z⟩, Finset.card_image_le.trans (by simp), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz_coe, hx_ball⟩ := ht_cov ⟨x.2, hx⟩
    have hz : z ∈ t := Finset.mem_coe.mp hz_coe
    refine ⟨e ⟨w ⟨z, hz⟩, hwA ⟨z, hz⟩⟩, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_attach t ⟨z, hz⟩)), ?_⟩
    rw [Dynamics.mem_dynEntourage]; intro k hk
    have hwb : f^[k] (w ⟨z, hz⟩) ∈ SetRel.ball V (f^[k] z) :=
      (Dynamics.mem_ball_dynEntourage.mp (hw_ball ⟨z, hz⟩)) k hk
    have hcomp : (f^[k] x.1, f^[k] (w ⟨z, hz⟩)) ∈ V₂ :=
      hVV ⟨f^[k] z, (Dynamics.mem_dynEntourage.mp hx_ball) k hk,
        hV_symm.symm _ _ (SetRel.mem_ball.mp hwb)⟩
    have hx_k := hA.mapsTo_inter_regularPoints.iterate k ⟨x.2, hx⟩
    have hw_k := hA.mapsTo_inter_regularPoints.iterate k (hw_mem ⟨z, hz⟩)
    have hUmem := hV₂_sub (by simpa only [Set.mem_preimage] using hcomp :
      (⟨f^[k] x.1, hx_k.1⟩, ⟨f^[k] (w ⟨z, hz⟩), hw_k.1⟩) ∈
        (fun q : ↥A × ↥A ↦ (q.1.1, q.2.1)) ⁻¹' V₂)
    rw [hT_iter x hx k, hT_iter ⟨w ⟨z, hz⟩, hwA ⟨z, hz⟩⟩ (hw_mem ⟨z, hz⟩).2 k]; exact hUmem

/-- **Bowen's formula and sharp metric independence** (`Theorem \ref{BOWEN.MAIN}`,
`main.tex:165, 975`): for compact `f`-(pseudo-)invariant `A` with
`(A ∩ f.regularPoints).Nonempty`, `pcEntropy f A` equals `Dynamics.coverEntropy T (e '' ...)`
for any metric space `(τ, _)` homeomorphic to `↥A` via `e : ↥A ≃ₜ τ` and any `T : τ → τ`
conjugating `f` on `A ∩ f.regularPoints`. -/
theorem pcEntropy_eq_coverEntropy_of_homeomorph {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {τ : Type*} [MetricSpace τ]
    (e : ↥A ≃ₜ τ) (T : τ → τ)
    (hT : ∀ (x : ↥A) (hx : x.1 ∈ f.regularPoints),
      T (e x) = e ⟨f x.1, (hA.mapsTo_inter_regularPoints ⟨x.2, hx⟩).1⟩) :
    pcEntropy f A = Dynamics.coverEntropy T (e '' {x : ↥A | x.1 ∈ f.regularPoints}) :=
  (pcEntropy_eq_coverEntropy hAc hA hne).trans
    (coverEntropy_eq_coverEntropy_of_homeomorph hAc hA e T hT)

/-- `Theorem \ref{BOWEN.FORMULA}` / `Theorem \ref{BOWEN.MAIN}` (`main.tex:163, 931`), separated
set limit: `s(A; f) = pcEntropy f A`. -/
theorem tendsto_metricSep_pcEntropy {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) :
    Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦
      (Dynamics.metricSepMaxcard f (A ∩ f.regularPoints) n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (pcEntropy f A)) :=
  (pcEntropy_eq_coverEntropy hAc hA hne).symm ▸
    Dynamics.tendsto_metricSep_coverEntropy f (A ∩ f.regularPoints)

/-- `Theorem \ref{BOWEN.FORMULA}` / `Theorem \ref{BOWEN.MAIN}` (`main.tex:163, 931`), internal
spanning set limit: `r(A; f) = pcEntropy f A`. -/
theorem tendsto_pcSpanMincard_pcEntropy {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) :
    Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦ (pcSpanMincard f A n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (pcEntropy f A)) := by
  have h1 := tendsto_metricSep_pcEntropy hAc hA hne
  have h0 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have hmul : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hε : 0 < _) ↦ mul_pos two_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1.comp hmul) h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ExpGrowth.expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_
    simpa [show 2 * ε / 2 = ε by ring] using
      metricSepMaxcard_le_pcSpanMincard_half f A n (mul_pos two_pos hε)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ExpGrowth.expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (pcSpanMincard_le_metricSepMaxcard f A n hε)

/-- Sharp separated-set metric independence on compact `A` (`main.tex:975`). -/
theorem pcEntropy_eq_metricSep_of_homeomorph {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {τ : Type*} [MetricSpace τ]
    (e : ↥A ≃ₜ τ) (T : τ → τ)
    (hT : ∀ (x : ↥A) (hx : x.1 ∈ f.regularPoints),
      T (e x) = e ⟨f x.1, (hA.mapsTo_inter_regularPoints ⟨x.2, hx⟩).1⟩) :
    pcEntropy f A = sSup ((fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦
      (Dynamics.metricSepMaxcard T (e '' {x : ↥A | x.1 ∈ f.regularPoints}) n ε : ℝ≥0∞)) ''
      Set.Ioi 0) :=
  (pcEntropy_eq_coverEntropy_of_homeomorph hAc hA hne e T hT).trans
    (Dynamics.coverEntropy_eq_sSup_metricSep T _)

/-- Sharp spanning-set metric independence on compact `A` (`main.tex:975`). -/
theorem pcEntropy_eq_metricSpan_of_homeomorph {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {τ : Type*} [MetricSpace τ]
    (e : ↥A ≃ₜ τ) (T : τ → τ)
    (hT : ∀ (x : ↥A) (hx : x.1 ∈ f.regularPoints),
      T (e x) = e ⟨f x.1, (hA.mapsTo_inter_regularPoints ⟨x.2, hx⟩).1⟩) :
    pcEntropy f A = sSup ((fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦
      (Dynamics.metricSpanMincard T (e '' {x : ↥A | x.1 ∈ f.regularPoints}) n ε : ℝ≥0∞)) ''
      Set.Ioi 0) :=
  (pcEntropy_eq_coverEntropy_of_homeomorph hAc hA hne e T hT).trans
    (Dynamics.coverEntropy_eq_sSup_metricSpan T _)

/-- Sharp separated-set limit metric independence on compact `A` (`main.tex:975`). -/
theorem tendsto_metricSep_pcEntropy_of_homeomorph {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {τ : Type*} [MetricSpace τ]
    (e : ↥A ≃ₜ τ) (T : τ → τ)
    (hT : ∀ (x : ↥A) (hx : x.1 ∈ f.regularPoints),
      T (e x) = e ⟨f x.1, (hA.mapsTo_inter_regularPoints ⟨x.2, hx⟩).1⟩) :
    Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦
      (Dynamics.metricSepMaxcard T (e '' {x : ↥A | x.1 ∈ f.regularPoints}) n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (pcEntropy f A)) :=
  (pcEntropy_eq_coverEntropy_of_homeomorph hAc hA hne e T hT).symm ▸
    Dynamics.tendsto_metricSep_coverEntropy T _

/-- Sharp spanning-set limit metric independence on compact `A` (`main.tex:975`). -/
theorem tendsto_metricSpan_pcEntropy_of_homeomorph {a b : ℝ} {hab : a < b} {f : PcMap hab}
    {A : Set (Set.Icc a b)} (hAc : IsCompact A) (hA : IsInvariantOrPseudoInvariant f A)
    (hne : (A ∩ f.regularPoints).Nonempty) {τ : Type*} [MetricSpace τ]
    (e : ↥A ≃ₜ τ) (T : τ → τ)
    (hT : ∀ (x : ↥A) (hx : x.1 ∈ f.regularPoints),
      T (e x) = e ⟨f x.1, (hA.mapsTo_inter_regularPoints ⟨x.2, hx⟩).1⟩) :
    Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦
      (Dynamics.metricSpanMincard T (e '' {x : ↥A | x.1 ∈ f.regularPoints}) n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (pcEntropy f A)) :=
  (pcEntropy_eq_coverEntropy_of_homeomorph hAc hA hne e T hT).symm ▸
    Dynamics.tendsto_metricSpan_coverEntropy T _

end BowensFormulaAndMetricIndependence

section NonCompactMetricDependenceErratum

private noncomputable def idSplitWitness : PcMap (zero_lt_one' ℝ) where
  toFun := _root_.id
  numPieces := 2
  one_le_numPieces := by norm_num
  pieces i := if i = 0 then {x | (x : ℝ) < 1 / 2} else {x | 1 / 2 < (x : ℝ)}
  isOpen_piece i := by
    by_cases hi : i = 0 <;> simp [hi, isOpen_lt continuous_subtype_val continuous_const,
      isOpen_lt continuous_const continuous_subtype_val]
  nonempty_piece i := by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
    exacts [⟨⟨0, by norm_num⟩, by norm_num⟩, ⟨⟨1, by norm_num⟩, by norm_num⟩]
  ordConnected_piece i := by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
    · exact ⟨fun _ _ _ hy _ hz ↦ lt_of_le_of_lt (Subtype.coe_le_coe.mp hz.2) hy⟩
    · exact ⟨fun _ hx _ _ _ hz ↦ lt_of_lt_of_le hx (Subtype.coe_le_coe.mp hz.1)⟩
  pairwise_disjoint i j hij := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte]
    · exact absurd (hi.trans hj.symm) hij
    · exact Set.disjoint_left.mpr fun _ (h1 : (_ : ℝ) < 1 / 2) (h2 : 1 / 2 < _) ↦ lt_asymm h1 h2
    · exact Set.disjoint_left.mpr fun _ (h1 : 1 / 2 < _) (h2 : (_ : ℝ) < 1 / 2) ↦ lt_asymm h2 h1
    · exact absurd (Fin.ext (by
        have := Fin.val_ne_of_ne hi; have := Fin.val_ne_of_ne hj; omega)) hij
  iUnion_closure_eq_univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases lt_trichotomy (x : ℝ) (1 / 2) with hlt | hhalf | hgt
    · exact ⟨0, subset_closure (by simpa using hlt)⟩
    · refine ⟨0, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
      rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hsub⟩
      let yVal : ℝ := max 0 (1 / 2 - ε / 2)
      have hyle : yVal ≤ 1 / 2 := max_le (by norm_num) (by linarith)
      refine ⟨⟨yVal, ⟨le_max_left _ _, by linarith⟩⟩, hsub ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hhalf]
        exact abs_lt.mpr ⟨by linarith [le_max_right 0 (1 / 2 - ε / 2)], by linarith⟩
      · simp only [Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq, yVal]
        exact max_lt (by norm_num) (by linarith)
    · exact ⟨1, subset_closure (by simpa using hgt)⟩
  continuousOn_piece _ := continuousOn_id
  finite_crit _ := Set.Finite.subset Set.finite_empty fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq, isCriticalPoint_iff, Set.mem_empty_iff_false] at hx ⊢
    exact hx.2 ⟨continuousAt_id, Set.univ, Filter.univ_mem, fun _ _ _ _ h ↦ h⟩
  sorted := fun {i j} hij x hx y hy ↦ by
    have hi : i = 0 := Fin.ext (by have := j.isLt; rw [Fin.lt_def] at hij; omega)
    have hj : j ≠ 0 := fun h ↦ by rw [hi, h] at hij; exact lt_irrefl 0 hij
    simp only [hi, hj, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
    exact Subtype.coe_lt_coe.mp (lt_trans hx hy)
  continuousAt_bot := continuousAt_id
  continuousAt_top := continuousAt_id
  bot_mem_piece_zero := by norm_num
  top_mem_piece_last := by norm_num

private lemma mem_boundarySet_idSplitWitness_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ idSplitWitness.boundarySet ↔ (x : ℝ) = 1 / 2 := by
  rw [← not_iff_not, ← PcMap.mem_iUnion_pieces_iff, Set.mem_iUnion]
  simp only [idSplitWitness, Fin.exists_fin_two, Fin.isValue, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_ne_self, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩

private lemma mem_regularPoints_idSplitWitness_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ idSplitWitness.regularPoints ↔ (x : ℝ) ≠ 1 / 2 := by
  rw [PcMap.mem_regularPoints_iff]
  have hid : (idSplitWitness : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) = _root_.id := rfl
  simp only [hid, Function.iterate_id, id_eq, mem_boundarySet_idSplitWitness_iff, forall_const]

private lemma pcEntropy_idSplitWitness_eq_zero : pcEntropy idSplitWitness Set.univ = 0 := by
  have hne : (Set.univ ∩ idSplitWitness.regularPoints).Nonempty :=
    ⟨⟨0, by norm_num, by norm_num⟩, Set.mem_univ _,
      mem_regularPoints_idSplitWitness_iff.mpr (by norm_num)⟩
  rw [pcEntropy_eq_coverEntropy isCompact_univ
    (isInvariantOrPseudoInvariant_iff.mpr (Or.inl (mapsTo_univ _ _))) hne]
  exact Dynamics.coverEntropy_eq_zero_of_isometry hne
    (isCompact_univ.totallyBounded.subset (Set.subset_univ _))
    (show Isometry (idSplitWitness : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) from isometry_id)

private noncomputable def explodingDist
    (x y : ↥(Set.univ ∩ idSplitWitness.regularPoints)) : ℝ :=
  dist x.1 y.1 + |((x.1 : ℝ) - 1 / 2)⁻¹ - ((y.1 : ℝ) - 1 / 2)⁻¹|

@[instance_reducible]
private noncomputable def explodingMetric :
    MetricSpace ↥(Set.univ ∩ idSplitWitness.regularPoints) :=
  MetricSpace.ofDistTopology explodingDist
    (fun _ ↦ by simp [explodingDist])
    (fun _ _ ↦ by simp only [explodingDist, dist_comm, abs_sub_comm])
    (fun x y z ↦ by
      dsimp only [explodingDist]; linarith [dist_triangle x.1 y.1 z.1,
        abs_sub_le ((x.1 : ℝ) - 1 / 2)⁻¹ ((y.1 : ℝ) - 1 / 2)⁻¹ ((z.1 : ℝ) - 1 / 2)⁻¹])
    (fun s ↦ by
      rw [Metric.isOpen_iff]; refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := h x hx; refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
        rw [Metric.mem_ball, dist_comm]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hy
      · obtain ⟨ε, hε, hball⟩ := h x hx
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
          ((continuousAt_id.sub continuousAt_const).inv₀
            (sub_ne_zero.mpr (mem_regularPoints_idSplitWitness_iff.mp x.2.2)))
          (ε / 2) (half_pos hε)
        refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, fun y hy ↦ hball y ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq] at hy
        have hy1 : dist x.1 y.1 < ε / 2 := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; exact hy.trans_le (min_le_left _ _)
        have hy2 : |((x.1 : ℝ) - 1 / 2)⁻¹ - ((y.1 : ℝ) - 1 / 2)⁻¹| < ε / 2 := by
          rw [abs_sub_comm]
          exact hδ_ball (by simpa [Real.dist_eq] using hy.trans_le (min_le_right _ _))
        dsimp only [explodingDist]; linarith)
    (fun x y h ↦ Subtype.ext (dist_eq_zero.mp (by
      dsimp only [explodingDist] at h; linarith [dist_nonneg (x := x.1) (y := y.1),
        abs_nonneg (((x.1 : ℝ) - 1 / 2)⁻¹ - ((y.1 : ℝ) - 1 / 2)⁻¹)])))

/-- Case-1 erratum disproof (`main.tex:165, 743`): literal metric independence of Bowen's
entropy fails on non-compact `A ∩ f.regularPoints`. There exist a 2-piece `PcMap` `f` on `[0, 1]`
with `Δ_f = {1/2}`, `A = Set.univ` (so `A ∩ f.regularPoints` is non-compact), and a genuine
`MetricSpace` `inst` on `↥(A ∩ f.regularPoints)` generating the exact same Euclidean subspace
topology such that `pcEntropy f A = 0` whereas `Dynamics.coverEntropy` of `f` restricted to
`A ∩ f.regularPoints` under `inst` equals `⊤`. -/
theorem exists_pcMap_coverEntropy_ne_pcEntropy_of_noncompact_metric :
    ∃ (f : PcMap (zero_lt_one' ℝ)) (A : Set (Set.Icc (0 : ℝ) 1))
      (hA : IsInvariantOrPseudoInvariant f A)
      (inst : MetricSpace ↥(A ∩ f.regularPoints)),
      IsCompact A ∧ ¬ IsCompact (A ∩ f.regularPoints) ∧ (A ∩ f.regularPoints).Nonempty ∧
        inst.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace ↥(A ∩ f.regularPoints)) ∧
        pcEntropy f A = 0 ∧
        @Dynamics.coverEntropy ↥(A ∩ f.regularPoints) inst.toUniformSpace
          (fun x ↦ ⟨f x.1, hA.mapsTo_inter_regularPoints x.2⟩) Set.univ = ⊤ := by
  have hinv : IsInvariantOrPseudoInvariant idSplitWitness Set.univ :=
    isInvariantOrPseudoInvariant_iff.mpr (Or.inl (mapsTo_univ _ _))
  have hne : (Set.univ ∩ idSplitWitness.regularPoints).Nonempty :=
    ⟨⟨0, by norm_num, by norm_num⟩, Set.mem_univ _,
      mem_regularPoints_idSplitWitness_iff.mpr (by norm_num)⟩
  let xVal : ℕ → ℝ := fun k ↦ 1 / 2 + 1 / ((k : ℝ) + 4)
  have hx_reg : ∀ k : ℕ, ∃ hIcc : xVal k ∈ Set.Icc (0 : ℝ) 1,
      (⟨xVal k, hIcc⟩ : Set.Icc (0 : ℝ) 1) ∈ idSplitWitness.regularPoints := fun k ↦ by
    have hpos4 : 0 < 1 / ((k : ℝ) + 4) := by positivity
    have hinv4 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (4 : ℝ) ≤ (k : ℝ) + 4)
    exact ⟨⟨by dsimp [xVal]; linarith, by dsimp [xVal]; linarith⟩,
      mem_regularPoints_idSplitWitness_iff.mpr (by dsimp [xVal]; linarith)⟩
  let x : ℕ → ↥(Set.univ ∩ idSplitWitness.regularPoints) := fun k ↦
    ⟨⟨xVal k, (hx_reg k).1⟩, trivial, (hx_reg k).2⟩
  have hx_not_compact : ¬ IsCompact (Set.univ ∩ idSplitWitness.regularPoints) := fun hc ↦ by
    have hlim : Tendsto (fun k ↦ (x k).1) atTop (𝓝 ⟨1 / 2, by norm_num, by norm_num⟩) := by
      rw [tendsto_subtype_rng]
      simpa [x, xVal, one_div] using (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)) :
          Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + ((k : ℝ) + 4)⁻¹) atTop (𝓝 (1 / 2 + 0)))
    exact mem_regularPoints_idSplitWitness_iff.mp
      (hc.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ (x k).2)).2 rfl
  let T : ↥(Set.univ ∩ idSplitWitness.regularPoints) →
      ↥(Set.univ ∩ idSplitWitness.regularPoints) :=
    fun p ↦ ⟨idSplitWitness p.1, hinv.mapsTo_inter_regularPoints p.2⟩
  refine ⟨idSplitWitness, Set.univ, hinv, explodingMetric, isCompact_univ, hx_not_compact, hne,
    rfl, pcEntropy_idSplitWitness_eq_zero, ?_⟩
  have hx_inj : Function.Injective x := fun j k hjk ↦ by
    have h1 : 1 / ((j : ℝ) + 4) = 1 / ((k : ℝ) + 4) := by
      have hval : xVal j = xVal k := congrArg (fun p ↦ (p.1 : ℝ)) hjk
      dsimp only [xVal] at hval; linarith
    rw [one_div, one_div, inv_inj] at h1; exact Nat.cast_injective (R := ℝ) (by linarith)
  have hsep_top : ∀ n : ℕ, 1 ≤ n →
      @Dynamics.metricSepMaxcard _ explodingMetric.toPseudoMetricSpace T Set.univ n 1 = ⊤ := by
    intro n hn; refine ENat.eq_top_iff_forall_gt.mpr fun K ↦ ?_
    let E := (Finset.range (K + 1)).image x
    have hE_sep : @Dynamics.IsMetricSeparated _ explodingMetric.toPseudoMetricSpace
        T Set.univ n 1 E := by
      refine ⟨Set.subset_univ _, fun a ha b hb hab ↦ ?_⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨k, _, rfl⟩
      refine ⟨0, hn, ?_⟩; change (1 : ℝ) ≤ explodingDist (x j) (x k)
      have hsub : ∀ m : ℕ, ((x m).1 : ℝ) - 1 / 2 = 1 / ((m : ℝ) + 4) := fun m ↦ by
        change xVal m - 1 / 2 = _; dsimp [xVal]; ring
      dsimp only [explodingDist]; rw [hsub j, hsub k, one_div, one_div, inv_inv, inv_inv]
      have hdiff : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne (fun (h : j = k) ↦ hab (h ▸ rfl)) with h | h
        · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h))]
          linarith [show (j : ℝ) + 1 ≤ k by exact_mod_cast h]
        · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
          linarith [show (k : ℝ) + 1 ≤ j by exact_mod_cast h]
      rw [show ((j : ℝ) + 4) - ((k : ℝ) + 4) = (j : ℝ) - (k : ℝ) by ring]
      linarith [dist_nonneg (x := (x j).1) (y := (x k).1)]
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_add_one K)) ?_
    rw [← Finset.card_range (K + 1), ← Finset.card_image_of_injective _ hx_inj,
      @Dynamics.metricSepMaxcard_def _ explodingMetric.toPseudoMetricSpace]
    exact le_iSup₂ (f := fun (s : Finset _) (_ : @Dynamics.IsMetricSeparated _
      explodingMetric.toPseudoMetricSpace T Set.univ n 1 ↑s) ↦ (s.card : ℕ∞)) E hE_sep
  have h1_top : ExpGrowth.expGrowthSup (fun n : ℕ ↦ ((@Dynamics.metricSepMaxcard _
      explodingMetric.toPseudoMetricSpace T Set.univ n 1 : ℕ∞) : ℝ≥0∞)) = ⊤ :=
    (ExpGrowth.expGrowthSup_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      simp [hsep_top n hn]⟩)).trans ExpGrowth.expGrowthSup_top
  rw [@Dynamics.coverEntropy_eq_sSup_metricSep _ explodingMetric.toPseudoMetricSpace T Set.univ,
    sSup_image]
  exact top_le_iff.mp (h1_top ▸ le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦
    ExpGrowth.expGrowthSup fun n ↦ ((@Dynamics.metricSepMaxcard _
      explodingMetric.toPseudoMetricSpace T Set.univ n ε : ℕ∞) : ℝ≥0∞)) 1 zero_lt_one)

end NonCompactMetricDependenceErratum

end Papers.arxiv_2404_10867
