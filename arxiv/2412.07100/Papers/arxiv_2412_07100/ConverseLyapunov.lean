module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hadadi, "Lyapunov stability of compact
   sets in locally compact metric spaces", arXiv:2412.07100, https://arxiv.org/abs/2412.07100v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07100/README.md.
-/

public import Papers.arxiv_2412_07100.Attraction
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Converse Lyapunov Theorem for Asymptotically Stable Compact Sets

Formalization of lines 360–545 of Reza Hadadi, *Lyapunov stability of compact sets in locally
compact metric spaces* (`arXiv:2412.07100`), establishing the boundary-crossing lemma for paths,
positive invariance from a strict Lyapunov function, constancy of trajectory-monotone functions on
$\omega$-limit sets, uniform continuity of parameterized suprema over compact sets, and the
converse Lyapunov characterization of asymptotic stability for compact sets in locally compact
metric spaces (`\thlabel{T18}`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_07100.exists_mem_Icc_mem_frontier_of_mem_of_notMem`,
  `Papers.arxiv_2412_07100.Path.exists_mem_frontier_of_mem_of_notMem`:
  every continuous path joining a point of $A$ to a point outside $A$ meets $\partial A$
  (`\thlabel{L19}`).
* `Papers.arxiv_2412_07100.isForwardInvariant_of_lyapunov`:
  positive invariance of a closed set admitting a strict Lyapunov function on a neighborhood
  (`\thlabel{L20}`).
* `Papers.arxiv_2412_07100.eqOn_omegaLimit_of_antitone_along_orbit`:
  constancy on $\Omega(x)$ of a continuous function that is non-increasing along trajectories
  in a closed superset of $\overline{\gamma^+(x)}$ (`\thlabel{L21}`).
* `Papers.arxiv_2412_07100.abs_sSup_range_sub_sSup_range_le`,
  `Papers.arxiv_2412_07100.abs_sSup_image_sub_sSup_image_le`:
  supremum difference bound $|\sup f - \sup g| \le \sup |f - g|$ (`\thlabel{L22}`).
* `Papers.arxiv_2412_07100.uniformContinuousOn_sSup_image`:
  uniform continuity of $x \mapsto \sup_{y \in B} f(x, y)$ for continuous $f$ on $A \times B$
  with $A, B$ compact (`\thlabel{P23}`).
* `Papers.arxiv_2412_07100.isAsymptoticallyStable_of_lyapunov`,
  `Papers.arxiv_2412_07100.exists_lyapunov_of_isAsymptoticallyStable`,
  `Papers.arxiv_2412_07100.isAsymptoticallyStable_iff_exists_lyapunov`:
  sufficiency, necessity, and full equivalence for the converse Lyapunov theorem (`\thlabel{T18}`).

## Source correspondence

* Lemma 19 (`\thlabel{L19}`, lines 369–375):
  `exists_mem_Icc_mem_frontier_of_mem_of_notMem`, `Path.exists_mem_frontier_of_mem_of_notMem`.
* Lemma 20 (`\thlabel{L20}`, lines 377–383): `isForwardInvariant_of_lyapunov`.
* Lemma 21 (`\thlabel{L21}`, lines 385–396): `eqOn_omegaLimit_of_antitone_along_orbit`.
* Lemma 22 (`\thlabel{L22}`, lines 398–418):
  `abs_sSup_range_sub_sSup_range_le`, `abs_sSup_image_sub_sSup_image_le`.
* Proposition 23 (`\thlabel{P23}`, lines 420–433): `uniformContinuousOn_sSup_image`.
* Theorem 18 (`\thlabel{T18}`, lines 360–365 and 435–545):
  `isAsymptoticallyStable_of_lyapunov`, `exists_lyapunov_of_isAsymptoticallyStable`,
  `isAsymptoticallyStable_iff_exists_lyapunov`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07100

open Filter Function MeasureTheory Set Topology _root_.Flow

/-! ### Boundary-crossing lemma for continuous paths -/

section BoundaryCrossing

/-- Every continuous curve $s : [0, 1] \to X$ from a point $s(0) \in A$ to a point
$s(1) \notin A$ meets the topological boundary $\partial A = \mathrm{frontier}\ A$. -/
theorem exists_mem_Icc_mem_frontier_of_mem_of_notMem {X : Type*} [TopologicalSpace X]
    (A : Set X) {s : ℝ → X} (hs : ContinuousOn s (Set.Icc (0 : ℝ) 1))
    (hs0 : s 0 ∈ A) (hs1 : s 1 ∉ A) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, s t ∈ frontier A := by
  by_contra hno
  push Not at hno
  have hsub : s '' Set.Icc (0 : ℝ) 1 ⊆ interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hInt : s t ∈ interior A
    · exact Or.inl hInt
    · exact Or.inr fun hCl ↦ hno t ht ⟨hCl, hInt⟩
  have hs0_int : s 0 ∈ s '' Set.Icc (0 : ℝ) 1 ∩ interior A := by
    refine ⟨⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩, ?_⟩
    by_contra hnot
    exact hno 0 (left_mem_Icc.mpr zero_le_one) ⟨subset_closure hs0, hnot⟩
  have hs1_compl : s 1 ∈ s '' Set.Icc (0 : ℝ) 1 ∩ (closure A)ᶜ := by
    refine ⟨⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩, fun hCl ↦ ?_⟩
    exact hno 1 (right_mem_Icc.mpr zero_le_one) ⟨hCl, fun hInt ↦ hs1 (interior_subset hInt)⟩
  obtain ⟨z, -, hz_int, hz_compl⟩ :=
    (isPreconnected_Icc.image s hs) (interior A) (closure A)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl hsub ⟨s 0, hs0_int⟩ ⟨s 1, hs1_compl⟩
  exact hz_compl (subset_closure (interior_subset hz_int))

/-- Every continuous path $\gamma$ in $X$ from a point $x \in A$ to a point $y \notin A$
passes through $\partial A = \mathrm{frontier}\ A$. -/
theorem Path.exists_mem_frontier_of_mem_of_notMem {X : Type*} [TopologicalSpace X]
    (A : Set X) {x y : X} (γ : Path x y) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ t : unitInterval, γ t ∈ frontier A := by
  have hcont : ContinuousOn γ.extend (Set.Icc (0 : ℝ) 1) := γ.continuous_extend.continuousOn
  have hs0 : γ.extend 0 ∈ A := by rwa [γ.extend_zero]
  have hs1 : γ.extend 1 ∉ A := by rwa [γ.extend_one]
  obtain ⟨t, ht, hfront⟩ := exists_mem_Icc_mem_frontier_of_mem_of_notMem A hcont hs0 hs1
  refine ⟨⟨t, ht⟩, ?_⟩
  simpa only [Path.extend, ContinuousMap.coe_mk, IccExtend_of_mem _ (⇑γ) ht] using hfront

end BoundaryCrossing

/-! ### Positive invariance via strict Lyapunov functions -/

section LyapunovInvariance

private lemma exists_lyapunov_ivt_contradiction {X : Type*} [TopologicalSpace X]
    {φ : Flow ℝ X} {M N : Set X} {L : X → ℝ}
    (hL_cont : ContinuousOn L N) (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_dec : ∀ x ∈ N \ M, ∀ t > (0 : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ N) → L (φ t x) < L x)
    {x : X} (hx : x ∈ M) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (ht₁_sub : ∀ s ∈ Set.Icc (0 : ℝ) t₁, φ s x ∈ N) (ht₁_notM : φ t₁ x ∉ M) : False := by
  have hpos : 0 < L (φ t₁ x) :=
    hL_pos (φ t₁ x) ⟨ht₁_sub t₁ (right_mem_Icc.mpr ht₁.le), ht₁_notM⟩
  have h0 : L (φ 0 x) = 0 := by
    rw [φ.map_zero_apply]
    exact hL_zero x hx
  have hcont : ContinuousOn (fun s : ℝ ↦ L (φ s x)) (Set.Icc (0 : ℝ) t₁) :=
    hL_cont.comp (φ.continuous continuous_id continuous_const).continuousOn ht₁_sub
  have hmid : L (φ t₁ x) / 2 ∈ Set.Icc (L (φ 0 x)) (L (φ t₁ x)) := by
    rw [h0]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t', ht'_Icc, ht'_eq⟩ := intermediate_value_Icc ht₁.le hcont hmid
  have ht'_pos : 0 < t' := by
    rcases eq_or_lt_of_le ht'_Icc.1 with rfl | h
    · linarith [h0, ht'_eq]
    · exact h
  have ht'_lt : t' < t₁ := by
    rcases eq_or_lt_of_le ht'_Icc.2 with rfl | h
    · linarith
    · exact h
  have ht'_notM : φ t' x ∉ M := fun hm ↦ by linarith [hL_zero (φ t' x) hm, ht'_eq]
  have ht'_mem : φ t' x ∈ N \ M := ⟨ht₁_sub t' ht'_Icc, ht'_notM⟩
  have hsub' : ∀ s ∈ Set.Icc (0 : ℝ) (t₁ - t'), φ s (φ t' x) ∈ N := by
    intro s hs
    rw [← φ.map_add]
    exact ht₁_sub (s + t') ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlt := hL_dec (φ t' x) ht'_mem (t₁ - t') (sub_pos.mpr ht'_lt) hsub'
  rw [← φ.map_add, sub_add_cancel] at hlt
  linarith

/-- If a closed set $M \subseteq X$ admits a continuous function $L$ on a neighborhood $N$ of $M$
that vanishes on $M$, is strictly positive on $N \setminus M$, and strictly decreases along
orbit segments remaining in $N$, then $M$ is positively invariant under $\varphi$. -/
theorem isForwardInvariant_of_lyapunov {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X}
    {M N : Set X} {L : X → ℝ} (hM : IsClosed M) (hN : N ∈ 𝓝ˢ M)
    (hL_cont : ContinuousOn L N) (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_dec : ∀ x ∈ N \ M, ∀ t > (0 : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ N) → L (φ t x) < L x) :
    IsForwardInvariant φ M := by
  intro t ht x hx
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [φ.map_zero_apply] using hx
  · by_contra hnot
    obtain ⟨U, hU_open, hMU, hUN⟩ := mem_nhdsSet_iff_exists.mp hN
    by_cases hall : ∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ U
    · exact exists_lyapunov_ivt_contradiction hL_cont hL_zero hL_pos hL_dec hx ht_pos
        (fun s hs ↦ hUN (hall s hs)) hnot
    · push Not at hall
      obtain ⟨t₂, ht₂_Icc, ht₂_notU⟩ := hall
      let E : Set ℝ := Set.Icc (0 : ℝ) t₂ ∩ (fun s : ℝ ↦ φ s x) ⁻¹' Uᶜ
      have hE_closed : IsClosed E :=
        isClosed_Icc.inter (hU_open.isClosed_compl.preimage
          (φ.continuous continuous_id continuous_const))
      have hE_comp : IsCompact E :=
        isCompact_Icc.of_isClosed_subset hE_closed Set.inter_subset_left
      have hE_ne : E.Nonempty := ⟨t₂, ⟨right_mem_Icc.mpr ht₂_Icc.1, ht₂_notU⟩⟩
      let b : ℝ := sInf E
      have hb_mem : b ∈ E := hE_comp.sInf_mem hE_ne
      have hb_pos : 0 < b := by
        rcases eq_or_lt_of_le hb_mem.1.1 with hb0 | hpos
        · exfalso
          apply hb_mem.2
          change φ b x ∈ U
          rw [← hb0, φ.map_zero_apply]
          exact hMU hx
        · exact hpos
      have hIco_U : ∀ r ∈ Set.Ico (0 : ℝ) b, φ r x ∈ U := by
        intro r hr
        by_contra hr_notU
        have hr_mem : r ∈ E := ⟨⟨hr.1, hr.2.le.trans hb_mem.1.2⟩, hr_notU⟩
        have hle := csInf_le ⟨(0 : ℝ), fun s (hs : s ∈ E) ↦ hs.1.1⟩ hr_mem
        linarith [hr.2]
      have hex_notM : ∃ t₁ ∈ Set.Ioo (0 : ℝ) b, φ t₁ x ∉ M := by
        by_contra hno
        push Not at hno
        have ht_lim : Filter.Tendsto (fun s : ℝ ↦ φ s x) (𝓝[<] b) (𝓝 (φ b x)) :=
          ((φ.continuous continuous_id continuous_const).tendsto b).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s in 𝓝[<] b, φ s x ∈ M := by
          filter_upwards [Ioo_mem_nhdsLT hb_pos] with s hs using hno s hs
        have hbM : φ b x ∈ M := hM.mem_of_tendsto ht_lim hev
        exact hb_mem.2 (hMU hbM)
      obtain ⟨t₁, ht₁_Ioo, ht₁_notM⟩ := hex_notM
      exact exists_lyapunov_ivt_contradiction hL_cont hL_zero hL_pos hL_dec hx ht₁_Ioo.1
        (fun s hs ↦ hUN (hIco_U s ⟨hs.1, lt_of_le_of_lt hs.2 ht₁_Ioo.2⟩)) ht₁_notM

end LyapunovInvariance

/-! ### Constancy of trajectory-monotone functions on $\omega$-limit sets -/

section OmegaLimitMonotone

private lemma omegaLimit_singleton_subset_closure_forwardOrbit {X : Type*} [TopologicalSpace X]
    (φ : Flow ℝ X) (x : X) :
    omegaLimit Filter.atTop φ {x} ⊆ closure (φ.forwardOrbit x) := by
  intro y hy
  have hmem : y ∈ closure (image2 φ (Set.Ici (0 : ℝ)) ({x} : Set X)) :=
    omegaLimit_subset_closure_image2 Filter.atTop φ {x} (Ici_mem_atTop (0 : ℝ)) hy
  have heq : image2 φ (Set.Ici (0 : ℝ)) ({x} : Set X) = φ.forwardOrbit x := by
    rw [forwardOrbit_eq_image_Ici]
    ext z
    simp
  rwa [heq] at hmem

private lemma le_of_mem_omegaLimit_of_antitone_along_orbit {X : Type*} [PseudoMetricSpace X]
    {φ : Flow ℝ X} {K : Set X} {f : X → ℝ} (hf_cont : ContinuousOn f K)
    (hf_dec : ∀ x ∈ K, ∀ t ≥ (0 : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ K) → f (φ t x) ≤ f x)
    {x : X} (horb : closure (φ.forwardOrbit x) ⊆ K)
    {y z : X} (hy : y ∈ omegaLimit Filter.atTop φ {x})
    (hz : z ∈ omegaLimit Filter.atTop φ {x}) :
    f z ≤ f y := by
  rw [mem_omegaLimit_singleton_atTop_iff_seq] at hy hz
  obtain ⟨t, ht_top, hy_lim⟩ := hy
  obtain ⟨t', ht'_top, hz_lim⟩ := hz
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht_top.eventually (eventually_ge_atTop (0 : ℝ)))
  let u : ℕ → ℝ := fun m ↦ t (m + N₀)
  have hu_nonneg : ∀ m : ℕ, 0 ≤ u m := fun m ↦ hN₀ (m + N₀) (Nat.le_add_left N₀ m)
  have hu_lim : Filter.Tendsto (fun m ↦ φ (u m) x) Filter.atTop (𝓝 y) :=
    hy_lim.comp (tendsto_add_atTop_nat N₀)
  have hex_step : ∀ (a : ℝ) (k₀ : ℕ), ∃ k : ℕ, k₀ ≤ k ∧ a ≤ t' k := by
    intro a k₀
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht'_top.eventually (eventually_ge_atTop a))
    exact ⟨max k₀ N₁, le_max_left k₀ N₁, hN₁ (max k₀ N₁) (le_max_right k₀ N₁)⟩
  let ψ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_step (u 0) 0))
    (fun m prev ↦ Classical.choose (hex_step (u (m + 1)) (prev + 1)))
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hstep := (Classical.choose_spec (hex_step (u (m + 1)) (ψ m + 1))).1
    exact Nat.lt_of_succ_le hstep
  have hu_le_v : ∀ m : ℕ, u m ≤ t' (ψ m) := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hex_step (u 0) 0)).2
    | succ m => exact (Classical.choose_spec (hex_step (u (m + 1)) (ψ m + 1))).2
  let v : ℕ → ℝ := fun m ↦ t' (ψ m)
  have hv_lim : Filter.Tendsto (fun m ↦ φ (v m) x) Filter.atTop (𝓝 z) :=
    hz_lim.comp hψ_mono.tendsto_atTop
  have h_orbit_mem : ∀ r ≥ (0 : ℝ), φ r x ∈ K := by
    intro r hr
    apply horb
    apply subset_closure
    rw [forwardOrbit_eq_image_Ici]
    exact ⟨r, hr, rfl⟩
  have h_pointwise : ∀ m : ℕ, f (φ (v m) x) ≤ f (φ (u m) x) := by
    intro m
    have hdiff : 0 ≤ v m - u m := sub_nonneg.mpr (hu_le_v m)
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) (v m - u m), φ s (φ (u m) x) ∈ K := by
      intro s hs
      rw [← φ.map_add]
      exact h_orbit_mem (s + u m) (add_nonneg hs.1 (hu_nonneg m))
    have hle := hf_dec (φ (u m) x) (h_orbit_mem (u m) (hu_nonneg m)) (v m - u m) hdiff hseg
    rwa [← φ.map_add, sub_add_cancel] at hle
  have hyK : y ∈ K := horb (omegaLimit_singleton_subset_closure_forwardOrbit φ x
    ((mem_omegaLimit_singleton_atTop_iff_seq).mpr ⟨t, ht_top, hy_lim⟩))
  have hzK : z ∈ K := horb (omegaLimit_singleton_subset_closure_forwardOrbit φ x
    ((mem_omegaLimit_singleton_atTop_iff_seq).mpr ⟨t', ht'_top, hz_lim⟩))
  have hfu_lim : Filter.Tendsto (fun m ↦ f (φ (u m) x)) Filter.atTop (𝓝 (f y)) :=
    (hf_cont y hyK).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Filter.Eventually.of_forall fun m ↦ h_orbit_mem (u m) (hu_nonneg m)))
  have hfv_lim : Filter.Tendsto (fun m ↦ f (φ (v m) x)) Filter.atTop (𝓝 (f z)) :=
    (hf_cont z hzK).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Filter.Eventually.of_forall fun m ↦
          h_orbit_mem (v m) ((hu_nonneg m).trans (hu_le_v m))))
  exact le_of_tendsto_of_tendsto hfv_lim hfu_lim (Filter.Eventually.of_forall h_pointwise)

/-- If $f : K \to \mathbb{R}$ is continuous and non-increasing along orbit segments contained in
$K$, and $\overline{\gamma^+(x)} \subseteq K$, then $f$ is constant on $\Omega(x)$. -/
theorem eqOn_omegaLimit_of_antitone_along_orbit {X : Type*} [PseudoMetricSpace X]
    {φ : Flow ℝ X} {K : Set X} {f : X → ℝ} (hf_cont : ContinuousOn f K)
    (hf_dec : ∀ x ∈ K, ∀ t ≥ (0 : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ K) → f (φ t x) ≤ f x)
    {x : X} (horb : closure (φ.forwardOrbit x) ⊆ K)
    {y z : X} (hy : y ∈ omegaLimit Filter.atTop φ {x})
    (hz : z ∈ omegaLimit Filter.atTop φ {x}) :
    f y = f z :=
  le_antisymm
    (le_of_mem_omegaLimit_of_antitone_along_orbit hf_cont hf_dec horb hz hy)
    (le_of_mem_omegaLimit_of_antitone_along_orbit hf_cont hf_dec horb hy hz)

end OmegaLimitMonotone

/-! ### Supremum difference inequality and uniform continuity of parameterized suprema -/

section ParamSupremum

private lemma bddAbove_range_abs_sub {α : Type*} {f g : α → ℝ}
    (hf_above : BddAbove (Set.range f)) (hf_below : BddBelow (Set.range f))
    (hg_above : BddAbove (Set.range g)) (hg_below : BddBelow (Set.range g)) :
    BddAbove (Set.range fun x ↦ |f x - g x|) := by
  obtain ⟨Mf, hMf⟩ := hf_above
  obtain ⟨mf, hmf⟩ := hf_below
  obtain ⟨Mg, hMg⟩ := hg_above
  obtain ⟨mg, hmg⟩ := hg_below
  refine ⟨max (Mf - mg) (Mg - mf), ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : mf ≤ f x := hmf ⟨x, rfl⟩
    have h2 : g x ≤ Mg := hMg ⟨x, rfl⟩
    have h3 : Mg - mf ≤ max (Mf - mg) (Mg - mf) := le_max_right _ _
    linarith
  · have h1 : f x ≤ Mf := hMf ⟨x, rfl⟩
    have h2 : mg ≤ g x := hmg ⟨x, rfl⟩
    have h3 : Mf - mg ≤ max (Mf - mg) (Mg - mf) := le_max_left _ _
    linarith

private lemma sSup_range_sub_sSup_range_le {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hg_above : BddAbove (Set.range g))
    (hdiff_bdd : BddAbove (Set.range fun x ↦ |f x - g x|)) :
    sSup (Set.range f) - sSup (Set.range g) ≤ sSup (Set.range fun x ↦ |f x - g x|) := by
  rw [sub_le_iff_le_add]
  refine csSup_le (Set.range_nonempty f) ?_
  rintro _ ⟨x, rfl⟩
  have hg : g x ≤ sSup (Set.range g) := le_csSup hg_above ⟨x, rfl⟩
  have hd : |f x - g x| ≤ sSup (Set.range fun x ↦ |f x - g x|) := le_csSup hdiff_bdd ⟨x, rfl⟩
  linarith [le_abs_self (f x - g x)]

/-- For bounded functions $f, g : \alpha \to \mathbb{R}$ on a nonempty type $\alpha$,
$|\sup_x f(x) - \sup_x g(x)| \le \sup_x |f(x) - g(x)|$. -/
theorem abs_sSup_range_sub_sSup_range_le {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hf_above : BddAbove (Set.range f)) (hf_below : BddBelow (Set.range f))
    (hg_above : BddAbove (Set.range g)) (hg_below : BddBelow (Set.range g)) :
    |sSup (Set.range f) - sSup (Set.range g)| ≤ sSup (Set.range fun x ↦ |f x - g x|) := by
  have hdiff_bdd := bddAbove_range_abs_sub hf_above hf_below hg_above hg_below
  rw [abs_le]
  refine ⟨?_, sSup_range_sub_sSup_range_le hg_above hdiff_bdd⟩
  have hcomm : (fun x ↦ |g x - f x|) = (fun x ↦ |f x - g x|) :=
    funext fun x ↦ abs_sub_comm (g x) (f x)
  have hle := sSup_range_sub_sSup_range_le hf_above (hcomm ▸ hdiff_bdd)
  rw [hcomm] at hle
  linarith

/-- For bounded functions $f, g$ on a nonempty subset $s \subseteq \alpha$,
$|\sup_{x \in s} f(x) - \sup_{x \in s} g(x)| \le \sup_{x \in s} |f(x) - g(x)|$. -/
theorem abs_sSup_image_sub_sSup_image_le {α : Type*} {s : Set α} (hs : s.Nonempty)
    {f g : α → ℝ} (hf_above : BddAbove (f '' s)) (hf_below : BddBelow (f '' s))
    (hg_above : BddAbove (g '' s)) (hg_below : BddBelow (g '' s)) :
    |sSup (f '' s) - sSup (g '' s)| ≤ sSup ((fun x ↦ |f x - g x|) '' s) := by
  have : Nonempty s := hs.to_subtype
  simp only [Set.image_eq_range] at hf_above hf_below hg_above hg_below ⊢
  exact abs_sSup_range_sub_sSup_range_le hf_above hf_below hg_above hg_below

/-- If $f : X \times Y \to \mathbb{R}$ is continuous on $A \times B$ for compact sets
$A \subseteq X$ and $B \subseteq Y$, then $x \mapsto \sup_{y \in B} f(x, y)$ is uniformly
continuous on $A$. -/
theorem uniformContinuousOn_sSup_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A : Set X} {B : Set Y} (hA : IsCompact A) (hB : IsCompact B) {f : X × Y → ℝ}
    (hf : ContinuousOn f (A ×ˢ B)) :
    UniformContinuousOn (fun x ↦ sSup ((fun y ↦ f (x, y)) '' B)) A := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp only [Set.image_empty, Real.sSup_empty]
    exact uniformContinuous_const.uniformContinuousOn
  · have huc : UniformContinuousOn f (A ×ˢ B) :=
      (hA.prod hB).uniformContinuousOn_of_continuous hf
    rw [Metric.uniformContinuousOn_iff] at huc ⊢
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx x' hx' hxx' ↦ ?_⟩
    have hbnd : ∀ z ∈ A,
        BddAbove ((fun y ↦ f (z, y)) '' B) ∧ BddBelow ((fun y ↦ f (z, y)) '' B) := by
      intro z hz
      have hc : IsCompact ((fun y ↦ f (z, y)) '' B) :=
        hB.image_of_continuousOn (hf.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy ↦ ⟨hz, hy⟩)
      exact ⟨hc.bddAbove, hc.bddBelow⟩
    have hle := abs_sSup_image_sub_sSup_image_le hB_ne (hbnd x hx).1 (hbnd x hx).2
      (hbnd x' hx').1 (hbnd x' hx').2
    have hsup_le : sSup ((fun y ↦ |f (x, y) - f (x', y)|) '' B) ≤ ε / 2 := by
      refine csSup_le (hB_ne.image _) ?_
      rintro _ ⟨y, hyB, rfl⟩
      have hdist : dist (x, y) (x', y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hxx'
      exact (hstep (x, y) ⟨hx, hyB⟩ (x', y) ⟨hx', hyB⟩ hdist).le
    rw [Real.dist_eq]
    linarith

end ParamSupremum

/-! ### Converse Lyapunov theorem: sufficiency -/

section Sufficiency

private lemma exists_compact_forwardInvariant_nhdsSet {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {φ : Flow ℝ X} {M N : Set X} {L : X → ℝ}
    (hM : IsCompact M) (hne : M.Nonempty) (hN : N ∈ 𝓝ˢ M)
    (hL_cont : ContinuousOn L N) (hL_zero : ∀ x ∈ M, L x = 0)
    (hL_pos : ∀ x ∈ N \ M, 0 < L x)
    (hL_dec : ∀ x ∈ N \ M, ∀ t > (0 : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ N) → L (φ t x) < L x)
    (hM_inv : IsForwardInvariant φ M)
    {U : Set X} (hU : U ∈ 𝓝ˢ M) :
    ∃ V ∈ 𝓝ˢ M, IsCompact V ∧ IsForwardInvariant φ V ∧ V ⊆ U ∧ V ⊆ N := by
  let U' : Set X := U ∩ N
  have hU' : U' ∈ 𝓝ˢ M := Filter.inter_mem hU hN
  obtain ⟨ε, hε, hε_comp, hε_sub⟩ := exists_isCompact_cthickening_subset hM hne hU'
  by_cases hcase : ∃ ε' ∈ Set.Ioc (0 : ℝ) ε, (infDistSphere M ε').Nonempty
  · obtain ⟨ε', ⟨hε'_pos, hε'_le⟩, hH_ne⟩ := hcase
    let S' : Set X := Metric.cthickening ε' M
    let H : Set X := infDistSphere M ε'
    have hS'_sub_ε : S' ⊆ Metric.cthickening ε M := Metric.cthickening_mono hε'_le M
    have hS'_comp : IsCompact S' :=
      hε_comp.of_isClosed_subset Metric.isClosed_cthickening hS'_sub_ε
    have hS'_U' : S' ⊆ U' := hS'_sub_ε.trans hε_sub
    have hS'_N : S' ⊆ N := hS'_U'.trans Set.inter_subset_right
    have hH_sub_S' : H ⊆ S' := by
      intro y hy
      change y ∈ Metric.cthickening ε' M
      rw [← setOf_infDist_le_eq_cthickening hne hε'_pos.le]
      exact (mem_infDistSphere_iff.mp hy).le
    have hH_comp : IsCompact H :=
      hS'_comp.of_isClosed_subset (isClosed_infDistSphere M ε') hH_sub_S'
    have hH_diff : H ⊆ N \ M := by
      intro y hy
      refine ⟨hS'_N (hH_sub_S' hy), fun hyM ↦ ?_⟩
      have hd0 : Metric.infDist y M = 0 := Metric.infDist_zero_of_mem hyM
      have hde : Metric.infDist y M = ε' := mem_infDistSphere_iff.mp hy
      linarith
    have hLH_comp : IsCompact (L '' H) :=
      hH_comp.image_of_continuousOn (hL_cont.mono (hH_sub_S'.trans hS'_N))
    obtain ⟨α, ⟨x₀, hx₀H, rfl⟩, hα_lb⟩ := hLH_comp.exists_isLeast (hH_ne.image L)
    have hα_pos : 0 < L x₀ := hL_pos x₀ (hH_diff hx₀H)
    let β : ℝ := L x₀ / 2
    have hβ_pos : 0 < β := half_pos hα_pos
    have hβ_lt : β < L x₀ := half_lt_self hα_pos
    let V : Set X := {x ∈ S' | L x ≤ β}
    have hV_sub_S' : V ⊆ S' := fun _ hx ↦ hx.1
    have hV_sub_U : V ⊆ U := (hV_sub_S'.trans hS'_U').trans Set.inter_subset_left
    have hV_sub_N : V ⊆ N := hV_sub_S'.trans hS'_N
    have hV_comp : IsCompact V := by
      let C : Set S' := {x : S' | L x.1 ≤ β}
      have hC_closed : IsClosed C :=
        isClosed_le (hL_cont.comp_continuous continuous_subtype_val fun x ↦ hS'_N x.2)
          continuous_const
      have : CompactSpace S' := isCompact_iff_compactSpace.mp hS'_comp
      have hV_eq : V = Subtype.val '' C := by
        ext x
        simp only [V, C, mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨hxS, hxL⟩ ↦ ⟨hxS, hxL⟩, fun ⟨hxS, hxL⟩ ↦ ⟨hxS, hxL⟩⟩
      rw [hV_eq]
      exact hC_closed.isCompact.image continuous_subtype_val
    have hM_sub_V : M ⊆ V := by
      intro m hm
      exact ⟨Metric.self_subset_cthickening M hm,
        by rw [hL_zero m hm]; exact hβ_pos.le⟩
    have hV_nhds : V ∈ 𝓝ˢ M := by
      rw [mem_nhdsSet_iff_exists]
      let W : Set X := {x : X | x ∈ Metric.thickening ε' M ∧ L x < β}
      have hthick_N : Metric.thickening ε' M ⊆ N :=
        (Metric.thickening_subset_cthickening ε' M).trans hS'_N
      have hW_open : IsOpen W := by
        rw [isOpen_iff_mem_nhds]
        intro z hz
        have hz_nhds : Metric.thickening ε' M ∈ 𝓝 z := Metric.isOpen_thickening.mem_nhds hz.1
        have hL_at : ContinuousAt L z :=
          hL_cont.continuousAt (Filter.mem_of_superset hz_nhds hthick_N)
        have hL_lt : {y : X | L y < β} ∈ 𝓝 z := hL_at (Iio_mem_nhds hz.2)
        exact Filter.inter_mem hz_nhds hL_lt
      refine ⟨W, hW_open, fun m hm ↦ ?_, fun z hz ↦ ?_⟩
      · exact ⟨Metric.self_subset_thickening hε'_pos M hm, by rw [hL_zero m hm]; exact hβ_pos⟩
      · exact ⟨Metric.thickening_subset_cthickening ε' M hz.1, hz.2.le⟩
    have hV_inv : IsForwardInvariant φ V := by
      intro t ht x hxV
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simpa only [φ.map_zero_apply] using hxV
      · by_cases hxM : x ∈ M
        · exact hM_sub_V (hM_inv ht hxM)
        · have hx_diff : x ∈ N \ M := ⟨hV_sub_N hxV, hxM⟩
          have hall_S' : ∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ S' := by
            by_contra hnot
            push Not at hnot
            let E : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | φ s x ∉ S'}
            obtain ⟨t₂, ht₂_Icc, ht₂_notS⟩ := hnot
            have ht₂_E : t₂ ∈ E := ⟨ht₂_Icc, ht₂_notS⟩
            have hE_ne : E.Nonempty := ⟨t₂, ht₂_E⟩
            have hE_bdd : BddBelow E := ⟨(0 : ℝ), fun s (hs : s ∈ E) ↦ hs.1.1⟩
            let tstar : ℝ := sInf E
            have htstar_nonneg : 0 ≤ tstar := le_csInf hE_ne fun s (hs : s ∈ E) ↦ hs.1.1
            have htstar_le_t : tstar ≤ t := (csInf_le hE_bdd ht₂_E).trans ht₂_Icc.2
            have hIco_S' : ∀ r ∈ Set.Ico (0 : ℝ) tstar, φ r x ∈ S' := by
              intro r hr
              by_contra hr_notS
              have hr_mem : r ∈ E := ⟨⟨hr.1, hr.2.le.trans htstar_le_t⟩, hr_notS⟩
              have hle := csInf_le hE_bdd hr_mem
              linarith [hr.2]
            have htstar_pos : 0 < tstar := by
              rcases eq_or_lt_of_le htstar_nonneg with h0 | hpos
              · exfalso
                have hx_int : x ∈ interior S' := by
                  have hlt : L x < L x₀ := lt_of_le_of_lt hxV.2 hβ_lt
                  have hx_notH : x ∉ H := fun hxH ↦
                    not_lt_of_ge (hα_lb ⟨x, hxH, rfl⟩) hlt
                  have hx_not_front : x ∉ frontier S' := fun hfront ↦
                    hx_notH (frontier_cthickening_subset_infDistSphere hne hε'_pos.le hfront)
                  by_contra hx_not_int
                  exact hx_not_front ⟨subset_closure hxV.1, hx_not_int⟩
                have hpre_open : IsOpen ((fun s : ℝ ↦ φ s x) ⁻¹' interior S') :=
                  isOpen_interior.preimage (φ.continuous continuous_id continuous_const)
                have h0_mem : (0 : ℝ) ∈ (fun s : ℝ ↦ φ s x) ⁻¹' interior S' := by
                  change φ 0 x ∈ interior S'
                  rwa [φ.map_zero_apply]
                obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
                have hlb : δ ≤ tstar := by
                  refine le_csInf hE_ne fun s hs ↦ ?_
                  by_contra hlt_δ
                  push Not at hlt_δ
                  have hs_int : φ s x ∈ interior S' := by
                    refine hδ_sub (Metric.mem_ball.mpr ?_)
                    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.1]
                    exact hlt_δ
                  exact hs.2 (interior_subset hs_int)
                linarith
              · exact hpos
            have htstar_in_S' : φ tstar x ∈ S' := by
              have ht_lim : Filter.Tendsto (fun r : ℝ ↦ φ r x) (𝓝[<] tstar) (𝓝 (φ tstar x)) :=
                ((φ.continuous continuous_id continuous_const).tendsto tstar).mono_left
                  nhdsWithin_le_nhds
              have hev : ∀ᶠ r in 𝓝[<] tstar, φ r x ∈ S' := by
                filter_upwards [Ioo_mem_nhdsLT htstar_pos] with r hr using
                  hIco_S' r ⟨hr.1.le, hr.2⟩
              exact Metric.isClosed_cthickening.mem_of_tendsto ht_lim hev
            have htstar_cl_compl : φ tstar x ∈ closure (S'ᶜ) := by
              rw [Metric.mem_closure_iff]
              intro η hη
              have hcont_at : ContinuousAt (fun s : ℝ ↦ φ s x) tstar :=
                (φ.continuous continuous_id continuous_const).continuousAt
              obtain ⟨δ, hδ, hδ_dist⟩ := Metric.continuousAt_iff.mp hcont_at η hη
              obtain ⟨s, hsE, hs_lt⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right tstar hδ)
              have hs_ge : tstar ≤ s := csInf_le hE_bdd hsE
              refine ⟨φ s x, hsE.2, ?_⟩
              rw [dist_comm]
              refine hδ_dist ?_
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
              linarith
            have htstar_front : φ tstar x ∈ frontier S' := by
              rw [frontier, Metric.isClosed_cthickening.closure_eq]
              refine ⟨htstar_in_S', fun h_int ↦ ?_⟩
              obtain ⟨w, hw_int, hw_compl⟩ :=
                mem_closure_iff.mp htstar_cl_compl (interior S') isOpen_interior h_int
              exact hw_compl (interior_subset hw_int)
            have htstar_H : φ tstar x ∈ H :=
              frontier_cthickening_subset_infDistSphere hne hε'_pos.le htstar_front
            have hIcc_N : ∀ r ∈ Set.Icc (0 : ℝ) tstar, φ r x ∈ N := by
              intro r hr
              rcases eq_or_lt_of_le hr.2 with rfl | hlt
              · exact hS'_N htstar_in_S'
              · exact hS'_N (hIco_S' r ⟨hr.1, hlt⟩)
            have hdec := hL_dec x hx_diff tstar htstar_pos hIcc_N
            have hge : L x₀ ≤ L (φ tstar x) := hα_lb ⟨φ tstar x, htstar_H, rfl⟩
            linarith [hxV.2]
          have hIcc_N : ∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ N := fun s hs ↦ hS'_N (hall_S' s hs)
          have hdec := hL_dec x hx_diff t ht_pos hIcc_N
          exact ⟨hall_S' t (right_mem_Icc.mpr ht_pos.le), le_trans hdec.le hxV.2⟩
    exact ⟨V, hV_nhds, hV_comp, hV_inv, hV_sub_U, hV_sub_N⟩
  · push Not at hcase
    have hcthick_eq : Metric.cthickening ε M = M := by
      refine Subset.antisymm (fun x hx ↦ ?_)
        (fun x hx ↦ Metric.self_subset_cthickening M hx)
      by_contra hxM
      have hr_pos : 0 < Metric.infDist x M :=
        (hM.isClosed.notMem_iff_infDist_pos hne).mp hxM
      have hr_le : Metric.infDist x M ≤ ε :=
        (TauCeti.mem_cthickening_iff_infDist_le hne hε.le).mp hx
      have hemp : infDistSphere M (Metric.infDist x M) = ∅ :=
        hcase (Metric.infDist x M) ⟨hr_pos, hr_le⟩
      exact Set.eq_empty_iff_forall_notMem.mp hemp x rfl
    have hM_nhds : M ∈ 𝓝ˢ M := by
      rw [show (M ∈ 𝓝ˢ M) = (Metric.cthickening ε M ∈ 𝓝ˢ M) by rw [hcthick_eq]]
      exact Metric.cthickening_mem_nhdsSet M hε
    have hM_U' : M ⊆ U' := by
      rw [← hcthick_eq]
      exact hε_sub
    exact ⟨M, hM_nhds, hM, hM_inv, hM_U'.trans Set.inter_subset_left,
      hM_U'.trans Set.inter_subset_right⟩

/-- **Converse Lyapunov theorem (sufficiency)**: if a nonempty compact subset $M \subseteq X$ of a
locally compact metric space admits a continuous function $L$ on a neighborhood $N$ of $M$ such
that $L = 0$ on $M$, $L > 0$ on $N \setminus M$, and $L(\varphi(x, t)) < L(x)$ whenever
$x \in N \setminus M$, $t > 0$, and $\varphi(x, [0, t]) \subseteq N$, then $M$ is asymptotically
stable under $\varphi$. -/
theorem isAsymptoticallyStable_of_lyapunov {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hL : ∃ N ∈ 𝓝ˢ M, ∃ L : X → ℝ,
      ContinuousOn L N ∧
      (∀ x ∈ M, L x = 0) ∧
      (∀ x ∈ N \ M, 0 < L x) ∧
      (∀ x ∈ N \ M, ∀ t > (0 : ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ N) → L (φ t x) < L x)) :
    IsAsymptoticallyStable φ M := by
  obtain ⟨N, hN, L, hL_cont, hL_zero, hL_pos, hL_dec⟩ := hL
  have hM_inv : IsForwardInvariant φ M :=
    isForwardInvariant_of_lyapunov hM.isClosed hN hL_cont hL_zero hL_pos hL_dec
  refine ⟨?_, ?_⟩
  · rw [isLyapunovStable_iff_forall_nhdsSet_exists_isForwardInvariant]
    intro U hU
    obtain ⟨V, hV_nhds, _, hV_inv, hVU, _⟩ :=
      exists_compact_forwardInvariant_nhdsSet hM hne hN hL_cont hL_zero hL_pos hL_dec hM_inv hU
    exact ⟨V, hV_nhds, hV_inv, hVU⟩
  · obtain ⟨V, hV_nhds, hV_comp, hV_inv, _, hVN⟩ :=
      exists_compact_forwardInvariant_nhdsSet hM hne hN hL_cont hL_zero hL_pos hL_dec hM_inv
        Filter.univ_mem
    rw [isAttractor_iff]
    refine Filter.mem_of_superset hV_nhds fun x hxV ↦ ?_
    have horb_sub : closure (φ.forwardOrbit x) ⊆ V := by
      refine closure_minimal ?_ hV_comp.isClosed
      rw [forwardOrbit_eq_image_Ici]
      rintro _ ⟨t, ht, rfl⟩
      exact hV_inv ht hxV
    have hcl_comp : IsCompact (closure (φ.forwardOrbit x)) :=
      hV_comp.of_isClosed_subset isClosed_closure horb_sub
    rw [mem_regionOfAttraction_iff]
    refine ⟨((nonempty_and_isCompact_omegaLimit_iff_isCompact_closure_forwardOrbit φ x).mpr
      hcl_comp).1, fun y hyΩ ↦ ?_⟩
    by_contra hyM
    have hyV : y ∈ V := horb_sub (omegaLimit_singleton_subset_closure_forwardOrbit φ x hyΩ)
    have hL_antitone : ∀ z ∈ V, ∀ t ≥ (0 : ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) t, φ s z ∈ V) → L (φ t z) ≤ L z := by
      intro z hzV t ht hseg
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · by_cases hzM : z ∈ M
        · rw [hL_zero z hzM, hL_zero (φ t z) (hM_inv ht hzM)]
        · exact (hL_dec z ⟨hVN hzV, hzM⟩ t ht_pos fun s hs ↦ hVN (hseg s hs)).le
    have hy1_Ω : φ 1 y ∈ omegaLimit Filter.atTop φ {x} :=
      isInvariant_omegaLimit_singleton φ x 1 hyΩ
    have heq : L (φ 1 y) = L y :=
      eqOn_omegaLimit_of_antitone_along_orbit (hL_cont.mono hVN) hL_antitone horb_sub hy1_Ω hyΩ
    have hseg1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s y ∈ N := fun s _ ↦
      hVN (horb_sub (omegaLimit_singleton_subset_closure_forwardOrbit φ x
        (isInvariant_omegaLimit_singleton φ x s hyΩ)))
    have hlt := hL_dec y ⟨hVN hyV, hyM⟩ 1 zero_lt_one hseg1
    linarith

end Sufficiency

/-! ### Converse Lyapunov theorem: necessity and full equivalence -/

section Necessity

private noncomputable def orbitMaxDist {X : Type*} [PseudoMetricSpace X] (φ : Flow ℝ X)
    (M : Set X) (x : X) : ℝ :=
  sSup ((fun t : ℝ ↦ Metric.infDist (φ t x) M) '' Set.Ici 0)

private lemma orbitMaxDist_bddAbove {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    {x : X} (hx : x ∈ regionOfAttraction φ M) :
    BddAbove ((fun t : ℝ ↦ Metric.infDist (φ t x) M) '' Set.Ici 0) := by
  have htend := (mem_regionOfAttraction_iff_tendsto_infDist hM hne).mp hx
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  have hcomp : IsCompact ((fun t : ℝ ↦ Metric.infDist (φ t x) M) '' Set.Icc 0 T) :=
    isCompact_Icc.image ((Metric.continuous_infDist_pt M).comp
      (φ.continuous continuous_id continuous_const))
  obtain ⟨C, hC⟩ := hcomp.bddAbove
  refine ⟨max C 1, ?_⟩
  rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
  rcases le_total t T with hle | hge
  · exact (hC ⟨t, ⟨ht, hle⟩, rfl⟩).trans (le_max_left C 1)
  · have hlt := hT₀ t ((le_max_left T₀ 0).trans hge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
    exact hlt.le.trans (le_max_right C 1)

private lemma infDist_le_orbitMaxDist {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    {x : X} (hx : x ∈ regionOfAttraction φ M) {t : ℝ} (ht : 0 ≤ t) :
    Metric.infDist (φ t x) M ≤ orbitMaxDist φ M x :=
  le_csSup (orbitMaxDist_bddAbove hM hne hx) ⟨t, ht, rfl⟩

private lemma orbitMaxDist_nonneg {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    {x : X} (hx : x ∈ regionOfAttraction φ M) :
    0 ≤ orbitMaxDist φ M x :=
  Metric.infDist_nonneg.trans (infDist_le_orbitMaxDist hM hne hx le_rfl)

private lemma orbitMaxDist_eq_zero_of_mem {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hasymp : IsAsymptoticallyStable φ M) {x : X} (hx : x ∈ M) :
    orbitMaxDist φ M x = 0 := by
  have hxA : x ∈ regionOfAttraction φ M := subset_of_mem_nhdsSet hasymp.2 hx
  have hinv := hasymp.1.isForwardInvariant hM hne
  refine le_antisymm ?_ (orbitMaxDist_nonneg hM hne hxA)
  refine csSup_le (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
  exact (Metric.infDist_zero_of_mem (hinv ht hx)).le

private lemma orbitMaxDist_pos_of_notMem {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    {x : X} (hx : x ∈ regionOfAttraction φ M \ M) :
    0 < orbitMaxDist φ M x := by
  have hpos : 0 < Metric.infDist x M := (hM.isClosed.notMem_iff_infDist_pos hne).mp hx.2
  have hle := infDist_le_orbitMaxDist hM hne hx.1 le_rfl
  rw [φ.map_zero_apply] at hle
  linarith

private lemma orbitMaxDist_antitone {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    {x : X} (hx : x ∈ regionOfAttraction φ M) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) :
    orbitMaxDist φ M (φ t₂ x) ≤ orbitMaxDist φ M (φ t₁ x) := by
  have hx₁ : φ t₁ x ∈ regionOfAttraction φ M := isInvariant_regionOfAttraction φ M t₁ hx
  refine csSup_le_csSup (orbitMaxDist_bddAbove hM hne hx₁) (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨s, hs : 0 ≤ s, rfl⟩
  refine ⟨s + (t₂ - t₁), add_nonneg hs (sub_nonneg.mpr ht₁₂), ?_⟩
  dsimp only
  rw [← φ.map_add, ← φ.map_add]
  congr 2
  ring

private lemma continuousOn_orbitMaxDist {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hasymp : IsAsymptoticallyStable φ M) :
    ContinuousOn (orbitMaxDist φ M) (regionOfAttraction φ M) := by
  rw [Metric.continuousOn_iff]
  intro x hxA ε hε
  by_cases hxM : x ∈ M
  · obtain ⟨δ, hδ, hstep⟩ :=
      (isLyapunovStable_iff_forall_eps_exists_delta hM hne).mp hasymp.1 (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hyA hyx ↦ ?_⟩
    have hy_dist : Metric.infDist y M < δ :=
      lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hxM) hyx
    have hy_le : orbitMaxDist φ M y ≤ ε / 2 := by
      refine csSup_le (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
      exact (hstep y hy_dist t ht).le
    rw [orbitMaxDist_eq_zero_of_mem hM hne hasymp hxM, Real.dist_eq, sub_zero,
      abs_of_nonneg (orbitMaxDist_nonneg hM hne hyA)]
    linarith
  · let d_x : ℝ := Metric.infDist x M
    have hd_x : 0 < d_x := (hM.isClosed.notMem_iff_infDist_pos hne).mp hxM
    obtain ⟨C_x, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds x
    obtain ⟨r_x, hr_x, hr_x_sub⟩ := Metric.mem_nhds_iff.mp hC_nhds
    obtain ⟨r_A, hr_A, hr_A_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_regionOfAttraction hasymp.2) x hxA
    let r : ℝ := min (min r_x r_A) (d_x / 2) / 2
    have hr_pos : 0 < r := half_pos (lt_min (lt_min hr_x hr_A) (half_pos hd_x))
    have hr_lt_rx : r < r_x :=
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr_x hr_A) (half_pos hd_x)))
        ((min_le_left _ _).trans (min_le_left _ _))
    have hr_lt_rA : r < r_A :=
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr_x hr_A) (half_pos hd_x)))
        ((min_le_left _ _).trans (min_le_right _ _))
    have hr_lt_dx : r < d_x / 2 :=
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min hr_x hr_A) (half_pos hd_x)))
        (min_le_right _ _)
    let B_x : Set X := Metric.closedBall x r
    have hBx_comp : IsCompact B_x :=
      hC_comp.of_isClosed_subset Metric.isClosed_closedBall
        ((Metric.closedBall_subset_ball hr_lt_rx).trans hr_x_sub)
    have hBx_sub_A : B_x ⊆ regionOfAttraction φ M :=
      (Metric.closedBall_subset_ball hr_lt_rA).trans hr_A_sub
    obtain ⟨T, hT_pos, hT_unif⟩ :=
      hasymp.uniform_attraction_on_isCompact hM hne hBx_comp hBx_sub_A
        (Metric.thickening_mem_nhdsSet M (half_pos hd_x))
    have h_eq_Icc : ∀ y ∈ B_x,
        orbitMaxDist φ M y = sSup ((fun t : ℝ ↦ Metric.infDist (φ t y) M) '' Set.Icc 0 T) := by
      intro y hyB
      have hyA : y ∈ regionOfAttraction φ M := hBx_sub_A hyB
      have hy_dist : d_x / 2 < Metric.infDist y M := by
        have htri : Metric.infDist x M - dist y x ≤ Metric.infDist y M := by
          refine (Metric.le_infDist hne).mpr fun m hm ↦ ?_
          have h1 : Metric.infDist x M ≤ dist x m := Metric.infDist_le_dist_of_mem hm
          have h2 : dist x m ≤ dist y x + dist y m := by
            rw [dist_comm y x]
            exact dist_triangle x y m
          linarith
        have hd_eq : d_x = Metric.infDist x M := rfl
        linarith [show dist y x ≤ r from Metric.mem_closedBall.mp hyB]
      refine le_antisymm ?_ ?_
      · refine csSup_le (Set.nonempty_Ici.image _) ?_
        rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
        rcases le_total t T with hle | hge
        · refine le_csSup ?_ ⟨t, ⟨ht, hle⟩, rfl⟩
          exact (isCompact_Icc.image ((Metric.continuous_infDist_pt M).comp
            (φ.continuous continuous_id continuous_const))).bddAbove
        · have hlt : Metric.infDist (φ t y) M < d_x / 2 := by
            rw [← Metric.mem_thickening_iff_infDist_lt hne]
            exact hT_unif y hyB t hge
          have h0_le : Metric.infDist (φ 0 y) M ≤
              sSup ((fun s : ℝ ↦ Metric.infDist (φ s y) M) '' Set.Icc 0 T) := by
            refine le_csSup ?_ ⟨0, left_mem_Icc.mpr hT_pos.le, rfl⟩
            exact (isCompact_Icc.image ((Metric.continuous_infDist_pt M).comp
              (φ.continuous continuous_id continuous_const))).bddAbove
          rw [φ.map_zero_apply] at h0_le
          linarith
      · exact csSup_le_csSup (orbitMaxDist_bddAbove hM hne hyA)
          ((Set.nonempty_Icc.mpr hT_pos.le).image _)
          (Set.image_mono Set.Icc_subset_Ici_self)
    let f : X × ℝ → ℝ := fun p ↦ Metric.infDist (φ p.2 p.1) M
    have hf_cont : Continuous f :=
      (Metric.continuous_infDist_pt M).comp (φ.continuous continuous_snd continuous_fst)
    have huc := uniformContinuousOn_sSup_image hBx_comp
      (isCompact_Icc (a := (0 : ℝ)) (b := T)) hf_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁, hstep⟩ := huc ε hε
    refine ⟨min δ₁ r, lt_min hδ₁ hr_pos, fun y _ hyx ↦ ?_⟩
    have hyB : y ∈ B_x := Metric.mem_closedBall.mpr ((lt_min_iff.mp hyx).2.le)
    have hxB : x ∈ B_x := Metric.mem_closedBall_self hr_pos.le
    rw [h_eq_Icc y hyB, h_eq_Icc x hxB]
    exact hstep y hyB x hxB (lt_min_iff.mp hyx).1

private noncomputable def lyapunovIntegral {X : Type*} [PseudoMetricSpace X] (φ : Flow ℝ X)
    (M : Set X) (x : X) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * orbitMaxDist φ M (φ t x)

private lemma integrableOn_lyapunovIntegrand {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hasymp : IsAsymptoticallyStable φ M) {x : X} (hx : x ∈ regionOfAttraction φ M) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * orbitMaxDist φ M (φ t x)) (Set.Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t) * orbitMaxDist φ M (φ t x)) :=
    (Real.continuous_exp.comp continuous_neg).mul
      ((continuousOn_orbitMaxDist hM hne hasymp).comp_continuous
        (φ.continuous continuous_id continuous_const)
        fun t ↦ isInvariant_regionOfAttraction φ M t hx)
  refine ((integrableOn_exp_neg_Ioi 0).const_mul (orbitMaxDist φ M x)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hx_t : φ t x ∈ regionOfAttraction φ M := isInvariant_regionOfAttraction φ M t hx
  have hnonneg : 0 ≤ Real.exp (-t) * orbitMaxDist φ M (φ t x) :=
    mul_nonneg (Real.exp_pos _).le (orbitMaxDist_nonneg hM hne hx_t)
  rw [Real.norm_of_nonneg hnonneg, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  simpa only [φ.map_zero_apply] using orbitMaxDist_antitone hM hne hx ht0

private lemma continuousOn_lyapunovIntegral {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hasymp : IsAsymptoticallyStable φ M) :
    ContinuousOn (lyapunovIntegral φ M) (regionOfAttraction φ M) := by
  rw [Metric.continuousOn_iff]
  intro x hxA ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ y ∈ regionOfAttraction φ M,
      dist y x < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (lyapunovIntegral φ M y) (lyapunovIntegral φ M x) :=
    fun n ↦ hnot (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (by positivity))
  choose u huA hu_dist hu_far using hseq
  have hux : Filter.Tendsto u Filter.atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu_dist n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let K : Set X := insert x (Set.range u)
  have hK_comp : IsCompact K := hux.isCompact_insert_range
  have hK_sub : K ⊆ regionOfAttraction φ M := by
    rintro z (rfl | ⟨n, rfl⟩)
    · exact hxA
    · exact huA n
  have hLK_comp : IsCompact (orbitMaxDist φ M '' K) :=
    hK_comp.image_of_continuousOn ((continuousOn_orbitMaxDist hM hne hasymp).mono hK_sub)
  obtain ⟨C₀, hC₀⟩ := hLK_comp.bddAbove
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖Real.exp (-t) * orbitMaxDist φ M (φ t (u n))‖ ≤ C * Real.exp (-t) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hun_t : φ t (u n) ∈ regionOfAttraction φ M :=
      isInvariant_regionOfAttraction φ M t (huA n)
    have hnonneg : 0 ≤ Real.exp (-t) * orbitMaxDist φ M (φ t (u n)) :=
      mul_nonneg (Real.exp_pos _).le (orbitMaxDist_nonneg hM hne hun_t)
    rw [Real.norm_of_nonneg hnonneg, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hle1 : orbitMaxDist φ M (φ t (u n)) ≤ orbitMaxDist φ M (u n) := by
      simpa only [φ.map_zero_apply] using orbitMaxDist_antitone hM hne (huA n) ht0
    have hle2 : orbitMaxDist φ M (u n) ≤ C :=
      (hC₀ ⟨u n, Or.inr ⟨n, rfl⟩, rfl⟩).trans (le_max_left C₀ 0)
    exact hle1.trans hle2
  have hlim : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Filter.Tendsto (fun n : ℕ ↦ Real.exp (-t) * orbitMaxDist φ M (φ t (u n)))
        Filter.atTop (𝓝 (Real.exp (-t) * orbitMaxDist φ M (φ t x))) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    refine tendsto_const_nhds.mul ?_
    have hcont_at : ContinuousAt (orbitMaxDist φ M) (φ t x) :=
      (continuousOn_orbitMaxDist hM hne hasymp).continuousAt
        ((isOpen_regionOfAttraction hasymp.2).mem_nhds
          (isInvariant_regionOfAttraction φ M t hxA))
    have hφ_lim : Filter.Tendsto (fun n : ℕ ↦ φ t (u n)) Filter.atTop (𝓝 (φ t x)) :=
      ((φ.continuous_toFun t).tendsto x).comp hux
    exact hcont_at.tendsto.comp hφ_lim
  have hint_lim : Filter.Tendsto (fun n : ℕ ↦ lyapunovIntegral φ M (u n))
      Filter.atTop (𝓝 (lyapunovIntegral φ M x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ C * Real.exp (-t))
      (Filter.Eventually.of_forall fun n ↦
        (integrableOn_lyapunovIntegrand hM hne hasymp (huA n)).aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound)
      ((integrableOn_exp_neg_Ioi 0).const_mul C)
      hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hint_lim ε hε
  linarith [hN N le_rfl, hu_far N]

private lemma setIntegral_Ioi_pos_of_continuous_of_nonneg {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ g t)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hg_pos : 0 < g t₀) :
    0 < ∫ t in Set.Ioi (0 : ℝ), g t := by
  obtain ⟨δ, hδ, hδ_lt⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt (g t₀ / 2) (half_pos hg_pos)
  let c : ℝ := g t₀ / 2
  have hc_pos : 0 < c := half_pos hg_pos
  have hIoc_sub : Set.Ioc t₀ (t₀ + δ / 2) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_le_of_lt ht₀ ht.1
  have hle1 : ∫ t in Set.Ioc t₀ (t₀ + δ / 2), g t ≤ ∫ t in Set.Ioi (0 : ℝ), g t := by
    refine setIntegral_mono_set hg_int ?_ hIoc_sub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hg_nonneg t ht.le
  have hle2 : ∫ t in Set.Ioc t₀ (t₀ + δ / 2), c ≤ ∫ t in Set.Ioc t₀ (t₀ + δ / 2), g t := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hg_int.mono_set hIoc_sub) measurableSet_Ioc fun t ht ↦ ?_
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      have hle_half : t - t₀ ≤ δ / 2 := sub_le_iff_le_add'.mpr ht.2
      linarith
    have hgt := hδ_lt hdist
    rw [Real.dist_eq, abs_lt] at hgt
    change g t₀ / 2 ≤ g t
    linarith [hgt.1]
  have hconst : ∫ t in Set.Ioc t₀ (t₀ + δ / 2), c = (δ / 2) * c := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
      ENNReal.toReal_ofReal (half_pos hδ).le, smul_eq_mul]
  have hprod : 0 < (δ / 2) * c := mul_pos (half_pos hδ) hc_pos
  linarith

/-- **Converse Lyapunov theorem (necessity)**: if a nonempty compact subset $M \subseteq X$ of a
locally compact metric space is asymptotically stable under $\varphi$, then there exist an open
neighborhood $N$ of $M$ (namely $N = A(M)$) and a continuous function $L : X \to \mathbb{R}$ on $N$
that vanishes on $M$, is strictly positive on $N \setminus M$, and strictly decreases along
trajectories in $N \setminus M$. -/
theorem exists_lyapunov_of_isAsymptoticallyStable {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hasymp : IsAsymptoticallyStable φ M) :
    ∃ N ∈ 𝓝ˢ M, IsOpen N ∧ ∃ L : X → ℝ,
      ContinuousOn L N ∧
      (∀ x ∈ M, L x = 0) ∧
      (∀ x ∈ N \ M, 0 < L x) ∧
      (∀ x ∈ N \ M, ∀ t > (0 : ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ N) → L (φ t x) < L x) := by
  refine ⟨regionOfAttraction φ M, hasymp.2, isOpen_regionOfAttraction hasymp.2,
    lyapunovIntegral φ M, continuousOn_lyapunovIntegral hM hne hasymp, ?_, ?_, ?_⟩
  · intro x hxM
    have hinv := hasymp.1.isForwardInvariant hM hne
    unfold lyapunovIntegral
    have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-t) * orbitMaxDist φ M (φ t x))
        (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      intro t ht
      simp [orbitMaxDist_eq_zero_of_mem hM hne hasymp (hinv (le_of_lt ht) hxM)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_zero]
  · intro x hx
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t) * orbitMaxDist φ M (φ t x)) :=
      (Real.continuous_exp.comp continuous_neg).mul
        ((continuousOn_orbitMaxDist hM hne hasymp).comp_continuous
          (φ.continuous continuous_id continuous_const)
          fun t ↦ isInvariant_regionOfAttraction φ M t hx.1)
    have hnonneg : ∀ t ≥ (0 : ℝ), 0 ≤ Real.exp (-t) * orbitMaxDist φ M (φ t x) := fun t _ ↦
      mul_nonneg (Real.exp_pos _).le
        (orbitMaxDist_nonneg hM hne (isInvariant_regionOfAttraction φ M t hx.1))
    have hpos0 : 0 < Real.exp (-(0 : ℝ)) * orbitMaxDist φ M (φ 0 x) := by
      rw [neg_zero, Real.exp_zero, one_mul, φ.map_zero_apply]
      exact orbitMaxDist_pos_of_notMem hM hne hx
    exact setIntegral_Ioi_pos_of_continuous_of_nonneg hcont hnonneg
      (integrableOn_lyapunovIntegrand hM hne hasymp hx.1) le_rfl hpos0
  · intro x hx t ht _
    have hxt : φ t x ∈ regionOfAttraction φ M := isInvariant_regionOfAttraction φ M t hx.1
    have hle : lyapunovIntegral φ M (φ t x) ≤ lyapunovIntegral φ M x := by
      refine setIntegral_mono_on (integrableOn_lyapunovIntegrand hM hne hasymp hxt)
        (integrableOn_lyapunovIntegrand hM hne hasymp hx.1) measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 ≤ s := le_of_lt hs
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← φ.map_add]
      exact orbitMaxDist_antitone hM hne hx.1 (by linarith)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let g : ℝ → ℝ := fun s ↦
      Real.exp (-s) * (orbitMaxDist φ M (φ s x) - orbitMaxDist φ M (φ s (φ t x)))
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp continuous_neg).mul
        (((continuousOn_orbitMaxDist hM hne hasymp).comp_continuous
            (φ.continuous continuous_id continuous_const)
            fun s ↦ isInvariant_regionOfAttraction φ M s hx.1).sub
          ((continuousOn_orbitMaxDist hM hne hasymp).comp_continuous
            (φ.continuous continuous_id continuous_const)
            fun s ↦ isInvariant_regionOfAttraction φ M s hxt))
    have hg_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ g s := by
      intro s hs
      refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
      rw [← φ.map_add]
      exact orbitMaxDist_antitone hM hne hx.1 (by linarith)
    have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
      have heq_fn : g = (fun s ↦ Real.exp (-s) * orbitMaxDist φ M (φ s x)) -
          (fun s ↦ Real.exp (-s) * orbitMaxDist φ M (φ s (φ t x))) := by
        ext s
        simp [g, mul_sub]
      rw [heq_fn]
      exact (integrableOn_lyapunovIntegrand hM hne hasymp hx.1).sub
        (integrableOn_lyapunovIntegrand hM hne hasymp hxt)
    have hg_int_zero : ∫ s in Set.Ioi (0 : ℝ), g s = 0 := by
      have heq_fn : g = (fun s ↦ Real.exp (-s) * orbitMaxDist φ M (φ s x)) -
          (fun s ↦ Real.exp (-s) * orbitMaxDist φ M (φ s (φ t x))) := by
        ext s
        simp [g, mul_sub]
      rw [heq_fn]
      simp only [Pi.sub_apply]
      rw [integral_sub (integrableOn_lyapunovIntegrand hM hne hasymp hx.1)
        (integrableOn_lyapunovIntegrand hM hne hasymp hxt)]
      exact sub_eq_zero.mpr heq.symm
    have hg_zero : ∀ s ≥ (0 : ℝ), g s = 0 := by
      intro s hs
      by_contra hne0
      have hpos := lt_of_le_of_ne (hg_nonneg s hs) (Ne.symm hne0)
      linarith [setIntegral_Ioi_pos_of_continuous_of_nonneg hg_cont hg_nonneg hg_int hs hpos]
    have hstep_eq : ∀ s ≥ (0 : ℝ), orbitMaxDist φ M (φ (s + t) x) = orbitMaxDist φ M (φ s x) := by
      intro s hs
      have hgs := hg_zero s hs
      have hexp_ne : Real.exp (-s) ≠ 0 := (Real.exp_pos _).ne'
      have hsub0 : orbitMaxDist φ M (φ s x) - orbitMaxDist φ M (φ s (φ t x)) = 0 :=
        (mul_eq_zero.mp hgs).resolve_left hexp_ne
      rw [← φ.map_add] at hsub0
      linarith
    have hnat_eq : ∀ n : ℕ, orbitMaxDist φ M (φ ((n : ℝ) * t) x) = orbitMaxDist φ M x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : ((n + 1 : ℕ) : ℝ) * t = (n : ℝ) * t + t := by push_cast; ring
        rw [h1, hstep_eq ((n : ℝ) * t) (mul_nonneg (Nat.cast_nonneg n) ht.le), ih]
    have htend := (mem_regionOfAttraction_iff_tendsto_infDist hM hne).mp hx.1
    have hε_pos : 0 < orbitMaxDist φ M x := orbitMaxDist_pos_of_notMem hM hne hx
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend (orbitMaxDist φ M x / 2) (half_pos hε_pos)
    obtain ⟨n, hn⟩ := exists_nat_ge (T₀ / t)
    have hnt_ge : T₀ ≤ (n : ℝ) * t := (div_le_iff₀ ht).mp hn
    have h_sup_le : orbitMaxDist φ M (φ ((n : ℝ) * t) x) ≤ orbitMaxDist φ M x / 2 := by
      refine csSup_le (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨s, hs : 0 ≤ s, rfl⟩
      dsimp only
      rw [← φ.map_add]
      have hlt := hT₀ (s + (n : ℝ) * t) (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
      exact hlt.le
    linarith [hnat_eq n]

/-- **Converse Lyapunov theorem (`\thlabel{T18}`)**: a nonempty compact subset $M \subseteq X$ of
a locally compact metric space is asymptotically stable under $\varphi$ if and only if there exist
a neighborhood $N$ of $M$ and a continuous function $L : X \to \mathbb{R}$ on $N$ such that
$L = 0$ on $M$, $L > 0$ on $N \setminus M$, and $L(\varphi(x, t)) < L(x)$ whenever
$x \in N \setminus M$, $t > 0$, and $\varphi(x, [0, t]) \subseteq N$. -/
theorem isAsymptoticallyStable_iff_exists_lyapunov {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {φ : Flow ℝ X} {M : Set X} (hM : IsCompact M) (hne : M.Nonempty) :
    IsAsymptoticallyStable φ M ↔
      ∃ N ∈ 𝓝ˢ M, ∃ L : X → ℝ,
        ContinuousOn L N ∧
        (∀ x ∈ M, L x = 0) ∧
        (∀ x ∈ N \ M, 0 < L x) ∧
        (∀ x ∈ N \ M, ∀ t > (0 : ℝ),
          (∀ s ∈ Set.Icc (0 : ℝ) t, φ s x ∈ N) → L (φ t x) < L x) := by
  constructor
  · intro hasymp
    obtain ⟨N, hN, _, L, hL_cont, hL_zero, hL_pos, hL_dec⟩ :=
      exists_lyapunov_of_isAsymptoticallyStable hM hne hasymp
    exact ⟨N, hN, L, hL_cont, hL_zero, hL_pos, hL_dec⟩
  · exact isAsymptoticallyStable_of_lyapunov hM hne

end Necessity

end Papers.arxiv_2412_07100
