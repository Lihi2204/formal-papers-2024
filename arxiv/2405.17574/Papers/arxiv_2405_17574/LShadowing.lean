module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, José Cueto, "Gluing-orbit property, local stable/unstable sets, and
   induced dynamics on hyperspace", arXiv:2405.17574, https://arxiv.org/abs/2405.17574. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.SubsystemSpace
public import Papers.arxiv_2405_17574.Defs

/-!
# L-Shadowing Spectral Decomposition, Positive Countable Expansivity Bridges, and Witnesses

This module develops the standard Lean axioms chain-recurrence and Artigue–Carvalho–Cordeiro–Vieitez
spectral
decomposition machinery for homeomorphisms with the L-shadowing property, together with bridge
lemmas for positive countable expansivity and concrete finite and infinite L-shadowing witnesses:

1. **Chain relation and chain-recurrent set (`ChainRel`, `ChainEquiv`, `chainRecurrentSet`)**:
   transitivity and arbitrarily long chains, inclusion `nonwanderingSet f ⊆ chainRecurrentSet f` and
   closedness `isClosed_chainRecurrentSet` for continuous maps, and exact invariance and orbit
   chain-equivalence for homeomorphisms on compact pseudometric spaces.
2. **Spectral decomposition under `HasLShadowing`**:
   bi-infinite loop concatenation proving `nonwanderingSet (⇑f) = chainRecurrentSet (⇑f)`; the
   asymptotic tail-chain lemma connecting unstable/stable tails to `ChainRel`; local constancy of
   `ChainEquiv` on `chainRecurrentSet (⇑f)`; closed invariant basic classes in `SubsystemSpace f`
   satisfying `HasGluingOrbit` on their restrictions; and the finite basic decomposition
   `HasLShadowing.exists_finset_subsystemSpace_nonwanderingSet`.
3. **Countability bridge lemmas**:
   restriction of `IsPositivelyCountablyExpansive` to any `Y : SubsystemSpace f`, and asymptotic
   capture `exists_mem_nonwanderingSet_and_mem_stableSet_of_finite` when `nonwanderingSet (⇑f)` is
   finite on a compact metric space.
4. **Concrete `HasLShadowing` witnesses**:
   cyclic shift `Homeomorph.addRight (1 : ZMod 3)` on `ZMod 3` (under `zmodDiscreteMetricSpace 3`)
   and bilateral full shift `twoSidedShift Bool` on the infinite compact space `ℤ → Bool`.

## Main declarations

- `Dynamics.ChainRel`, `Dynamics.ChainEquiv`, `Dynamics.chainRecurrentSet`: `δ`-chain relation,
  mutual chain equivalence, and chain-recurrent locus.
- `Dynamics.ChainRel.trans`, `Dynamics.exists_chain_gt_of_mem_chainRecurrentSet`,
  `Dynamics.nonwanderingSet_subset_chainRecurrentSet`, `Dynamics.isClosed_chainRecurrentSet`,
  `Dynamics.chainEquiv_apply_self`, `Dynamics.mem_chainRecurrentSet_apply_iff`: foundational
  chain-recurrence properties.
- `Dynamics.chainRecurrentSet_subset_nonwanderingSet`,
  `Dynamics.HasLShadowing.nonwanderingSet_eq_chainRecurrentSet`,
  `Dynamics.chainRel_of_tendsto_zpow`, `Dynamics.HasLShadowing.exists_chainEquiv_of_dist_le`,
  `Dynamics.HasLShadowing.exists_finset_subsystemSpace_nonwanderingSet`: L-shadowing equality
  `Ω(f) = CR(f)`, asymptotic tail-chain bridge, and finite gluing-orbit basic decomposition.
- `Dynamics.IsPositivelyCountablyExpansive.restrictHomeomorph`,
  `Dynamics.exists_mem_nonwanderingSet_and_mem_stableSet_of_finite`: subsystem heredity of positive
  countable expansivity and global stable-set capture by a finite nonwandering set.
- `Dynamics.hasLShadowing_add_one_zmod_three`, `Dynamics.hasLShadowing_twoSidedShift`,
  `Dynamics.hasLShadowing_twoSidedShift_bool`: finite and infinite intended-domain witnesses for
  `Dynamics.HasLShadowing`.

## Source correspondence

Corresponds to `subm_arxiv.tex`:
- Theorem 2.6(2) (lines 348–358) and lines 775–782: L-shadowing spectral
  decomposition into finitely many gluing-orbit subsystems and finite-`Ω(f)` stable-set cover
  supporting countability of positively countably expansive homeomorphisms with L-shadowing.
-/

@[expose] public section

namespace Papers.arxiv_2405_17574

open Dynamics Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Chain relation, chain equivalence, and the chain-recurrent set -/

section ChainRecurrence

variable {X : Type*} [PseudoMetricSpace X]

/-- Existence of finite `δ`-chains of `f : X → X` from `x` to `y` for every `δ > 0`. -/
def ChainRel (f : X → X) (x y : X) : Prop :=
  ∀ δ > 0, ∃ (m : ℕ) (w : ℕ → X),
    1 ≤ m ∧ w 0 = x ∧ w m = y ∧ ∀ j < m, dist (f (w j)) (w (j + 1)) ≤ δ

/-- Definitional unfolding of `Dynamics.ChainRel`. -/
lemma chainRel_def (f : X → X) (x y : X) :
    ChainRel f x y = (∀ δ > 0, ∃ (m : ℕ) (w : ℕ → X),
      1 ≤ m ∧ w 0 = x ∧ w m = y ∧ ∀ j < m, dist (f (w j)) (w (j + 1)) ≤ δ) := rfl

/-- Characterization of `Dynamics.ChainRel`. -/
@[simp, grind =]
lemma chainRel_iff {f : X → X} {x y : X} :
    ChainRel f x y ↔ ∀ δ > 0, ∃ (m : ℕ) (w : ℕ → X),
      1 ≤ m ∧ w 0 = x ∧ w m = y ∧ ∀ j < m, dist (f (w j)) (w (j + 1)) ≤ δ := Iff.rfl

/-- Mutual chain equivalence `ChainRel f x y ∧ ChainRel f y x` under `f : X → X`. -/
def ChainEquiv (f : X → X) (x y : X) : Prop :=
  ChainRel f x y ∧ ChainRel f y x

/-- Definitional unfolding of `Dynamics.ChainEquiv`. -/
lemma chainEquiv_def (f : X → X) (x y : X) :
    ChainEquiv f x y = (ChainRel f x y ∧ ChainRel f y x) := rfl

/-- Characterization of `Dynamics.ChainEquiv`. -/
@[simp, grind =]
lemma chainEquiv_iff {f : X → X} {x y : X} :
    ChainEquiv f x y ↔ ChainRel f x y ∧ ChainRel f y x := Iff.rfl

/-- The chain-recurrent set `CR(f) = {x : X | ChainRel f x x}` of `f : X → X`. -/
def chainRecurrentSet (f : X → X) : Set X :=
  {x : X | ChainRel f x x}

/-- Definitional unfolding of `Dynamics.chainRecurrentSet`. -/
lemma chainRecurrentSet_def (f : X → X) :
    chainRecurrentSet f = {x : X | ChainRel f x x} := rfl

/-- Membership characterization for `Dynamics.chainRecurrentSet`. -/
@[simp, grind =]
lemma mem_chainRecurrentSet_iff {f : X → X} {x : X} :
    x ∈ chainRecurrentSet f ↔ ChainRel f x x := Iff.rfl

private lemma concat_chain {f : X → X} {δ : ℝ} {x y z : X} {m₁ m₂ : ℕ} {w₁ w₂ : ℕ → X}
    (hw₁0 : w₁ 0 = x) (hw₁m : w₁ m₁ = y)
    (hw₁ : ∀ j < m₁, dist (f (w₁ j)) (w₁ (j + 1)) ≤ δ)
    (hm₂ : 1 ≤ m₂) (hw₂0 : w₂ 0 = y) (hw₂m : w₂ m₂ = z)
    (hw₂ : ∀ j < m₂, dist (f (w₂ j)) (w₂ (j + 1)) ≤ δ) :
    ∃ w : ℕ → X, w 0 = x ∧ w (m₁ + m₂) = z ∧
      ∀ j < m₁ + m₂, dist (f (w j)) (w (j + 1)) ≤ δ := by
  let w : ℕ → X := fun j ↦ if j ≤ m₁ then w₁ j else w₂ (j - m₁)
  refine ⟨w, by dsimp only [w]; rw [ite_eq_left (Nat.zero_le m₁), hw₁0],
    by dsimp only [w]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hw₂m], fun j hj ↦ ?_⟩
  dsimp only [w]
  by_cases hj1 : j + 1 ≤ m₁
  · rw [ite_eq_left (by omega), ite_eq_left hj1]; exact hw₁ j hj1
  · rcases eq_or_lt_of_le (show m₁ ≤ j by omega) with rfl | hlt
    · rw [ite_eq_left le_rfl, ite_eq_right hj1, hw₁m, ← hw₂0, Nat.add_sub_cancel_left]
      exact hw₂ 0 (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right hj1, show j + 1 - m₁ = j - m₁ + 1 by omega]
      exact hw₂ (j - m₁) (by omega)

private lemma replace_chain_endpoints {f : X → X} {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} {u : ℕ → X}
    (hm : 1 ≤ m) (hu : ∀ j < m, dist (f (u j)) (u (j + 1)) ≤ δ / 3) {x' y' : X}
    (hx : dist (f x') (f (u 0)) ≤ δ / 3) (hy : dist (u m) y' ≤ δ / 3) :
    ∃ w : ℕ → X, w 0 = x' ∧ w m = y' ∧ ∀ j < m, dist (f (w j)) (w (j + 1)) ≤ δ := by
  let w : ℕ → X := fun j ↦ if j = 0 then x' else if j = m then y' else u j
  refine ⟨w, rfl, by dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_left rfl], fun j hj ↦ ?_⟩
  dsimp only [w]
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [ite_eq_left rfl, zero_add, ite_eq_right one_ne_zero]
    rcases eq_or_ne 1 m with h1m | h1m
    · rw [ite_eq_left h1m]
      have hu0 : dist (f (u 0)) (u m) ≤ δ / 3 := h1m ▸ hu 0 hm
      linarith [dist_triangle (f x') (f (u 0)) y', dist_triangle (f (u 0)) (u m) y']
    · rw [ite_eq_right h1m]
      linarith [dist_triangle (f x') (f (u 0)) (u 1), hu 0 hm, hδ]
  · rw [ite_eq_right hj0, ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases eq_or_ne (j + 1) m with hjm | hjm
    · rw [ite_eq_left hjm]
      have huj : dist (f (u j)) (u m) ≤ δ / 3 := hjm ▸ hu j hj
      linarith [dist_triangle (f (u j)) (u m) y', hδ]
    · rw [ite_eq_right hjm]
      linarith [hu j hj, hδ]

/-- Transitivity of `Dynamics.ChainRel` by concatenating finite `δ`-chains. -/
theorem ChainRel.trans {f : X → X} {x y z : X} (hxy : ChainRel f x y) (hyz : ChainRel f y z) :
    ChainRel f x z := by
  intro δ hδ
  obtain ⟨m₁, w₁, hm₁, hw₁0, hw₁m, hw₁⟩ := hxy δ hδ
  obtain ⟨m₂, w₂, hm₂, hw₂0, hw₂m, hw₂⟩ := hyz δ hδ
  obtain ⟨w, hw0, hwm, hw⟩ := concat_chain hw₁0 hw₁m hw₁ hm₂ hw₂0 hw₂m hw₂
  exact ⟨m₁ + m₂, w, by omega, hw0, hwm, hw⟩

/-- Symmetry of `Dynamics.ChainEquiv`. -/
theorem ChainEquiv.symm {f : X → X} {x y : X} (h : ChainEquiv f x y) : ChainEquiv f y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `Dynamics.ChainEquiv`. -/
theorem ChainEquiv.trans {f : X → X} {x y z : X} (hxy : ChainEquiv f x y)
    (hyz : ChainEquiv f y z) : ChainEquiv f x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- Every chain-recurrent point admits `δ`-chains from itself to itself of arbitrarily large length
`M > N`. -/
theorem exists_chain_gt_of_mem_chainRecurrentSet {f : X → X} {x : X}
    (hx : x ∈ chainRecurrentSet f) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (w : ℕ → X), N < M ∧ w 0 = x ∧ w M = x ∧
      ∀ j < M, dist (f (w j)) (w (j + 1)) ≤ δ := by
  induction N with
  | zero => exact hx δ hδ
  | succ N ih =>
    obtain ⟨m₁, w₁, hm₁, hw₁0, hw₁m, hw₁⟩ := ih
    obtain ⟨m₂, w₂, hm₂, hw₂0, hw₂m, hw₂⟩ := hx δ hδ
    obtain ⟨w, hw0, hwm, hw⟩ := concat_chain hw₁0 hw₁m hw₁ hm₂ hw₂0 hw₂m hw₂
    exact ⟨m₁ + m₂, w, by omega, hw0, hwm, hw⟩

/-- For a continuous map `f : X → X`, every nonwandering point is chain recurrent:
`nonwanderingSet f ⊆ chainRecurrentSet f`. -/
theorem nonwanderingSet_subset_chainRecurrentSet {f : X → X} (hf : Continuous f) :
    nonwanderingSet f ⊆ chainRecurrentSet f := by
  intro x hx δ hδ
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hf.continuousAt (δ / 3) hδ3
  let r : ℝ := min r₀ (δ / 3)
  obtain ⟨m, hm, y, hy_ball, hfy_ball⟩ :=
    isNonwanderingPt_iff.mp hx (Metric.ball x r) (Metric.ball_mem_nhds x (lt_min hr₀_pos hδ3))
  rw [Metric.mem_ball] at hy_ball
  rw [mem_preimage, Metric.mem_ball] at hfy_ball
  have hfx : dist (f x) (f y) ≤ δ / 3 := by
    rw [dist_comm]; exact (hr₀ (hy_ball.trans_le (min_le_left _ _))).le
  obtain ⟨w, hw0, hwm, hw⟩ := replace_chain_endpoints (u := fun j ↦ f^[j] y) hδ.le hm
    (fun j _ ↦ by rw [Function.iterate_succ_apply' f j y, dist_self]; exact hδ3.le) hfx
    ((hfy_ball.trans_le (min_le_right _ _)).le)
  exact ⟨m, w, hm, hw0, hwm, hw⟩

/-- For a continuous map `f : X → X`, `chainRecurrentSet f` is closed in `X`. -/
theorem isClosed_chainRecurrentSet {f : X → X} (hf : Continuous f) :
    IsClosed (chainRecurrentSet f) := by
  refine isClosed_of_closure_subset fun x hx δ hδ ↦ ?_
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hf.continuousAt (δ / 3) hδ3
  let r : ℝ := min r₀ (δ / 3)
  obtain ⟨y, hy_ball, hy_cr⟩ :=
    mem_closure_iff_nhds.mp hx (Metric.ball x r) (Metric.ball_mem_nhds x (lt_min hr₀_pos hδ3))
  rw [Metric.mem_ball] at hy_ball
  obtain ⟨m, u, hm, hu0, hum, hu⟩ := hy_cr (δ / 3) hδ3
  have hfx : dist (f x) (f (u 0)) ≤ δ / 3 := by
    rw [hu0, dist_comm]; exact (hr₀ (hy_ball.trans_le (min_le_left _ _))).le
  have hyx : dist (u m) x ≤ δ / 3 := by
    rw [hum]; exact (hy_ball.trans_le (min_le_right _ _)).le
  obtain ⟨w, hw0, hwm, hw⟩ := replace_chain_endpoints hδ.le hm hu hfx hyx
  exact ⟨m, w, hm, hw0, hwm, hw⟩

/-- Under a continuous map `f : X → X`, every chain-recurrent point `x` is chain-equivalent to its
image `f x`. -/
theorem chainEquiv_apply_self {f : X → X} (hf : Continuous f) {x : X}
    (hx : x ∈ chainRecurrentSet f) : ChainEquiv f x (f x) := by
  refine ⟨fun δ hδ ↦ ⟨1, fun j ↦ if j = 0 then x else f x, le_rfl, rfl, rfl, fun j hj ↦ ?_⟩,
    fun δ hδ ↦ ?_⟩
  · obtain rfl : j = 0 := by omega
    simp [hδ.le]
  · obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
      Metric.continuousAt_iff.mp hf.continuousAt (δ / 2) (half_pos hδ)
    let η : ℝ := min (η₀ / 2) (δ / 2)
    obtain ⟨M, u, hM, hu0, huM, hu⟩ :=
      exists_chain_gt_of_mem_chainRecurrentSet hx 1 (lt_min (half_pos hη₀_pos) (half_pos hδ))
    let v : ℕ → X := fun j ↦ if j = 0 then f x else u (j + 1)
    refine ⟨M - 1, v, by omega, rfl,
      by dsimp only [v]; rw [ite_eq_right (by omega), show M - 1 + 1 = M by omega, huM],
      fun j hj ↦ ?_⟩
    dsimp only [v]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [ite_eq_left rfl, zero_add, ite_eq_right one_ne_zero]
      have hu01 : dist (u 1) (f x) < η₀ := by
        have hle : dist (f x) (u 1) ≤ η := by simpa only [hu0] using hu 0 (by omega)
        rw [dist_comm]; exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₀_pos))
      have hf1 : dist (f (u 1)) (f (f x)) < δ / 2 := hη₀ hu01
      have hu12 : dist (f (u 1)) (u 2) ≤ δ / 2 := (hu 1 (by omega)).trans (min_le_right _ _)
      linarith [dist_triangle_left (f (f x)) (u 2) (f (u 1))]
    · rw [ite_eq_right hj0, ite_eq_right (by omega)]
      exact (hu (j + 1) (by omega)).trans ((min_le_right _ _).trans (half_le_self hδ.le))

/-- On a compact pseudometric space, a self-homeomorphism `f : X ≃ₜ X` preserves `ChainRel`
equivariantly. -/
theorem chainRel_apply_iff [CompactSpace X] {f : X ≃ₜ X} {x y : X} :
    ChainRel (⇑f) (f x) (f y) ↔ ChainRel (⇑f) x y := by
  constructor
  · intro h δ hδ
    obtain ⟨η, hη_pos, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.symm.continuous) δ hδ
    obtain ⟨m, w, hm, hw0, hwm, hw⟩ := h (η / 2) (half_pos hη_pos)
    refine ⟨m, fun j ↦ f.symm (w j), hm, by simp [hw0], by simp [hwm], fun j hj ↦ ?_⟩
    simpa only [f.symm_apply_apply, f.apply_symm_apply] using
      (huc ((hw j hj).trans_lt (half_lt_self hη_pos))).le
  · intro h δ hδ
    obtain ⟨η, hη_pos, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) δ hδ
    obtain ⟨m, w, hm, hw0, hwm, hw⟩ := h (η / 2) (half_pos hη_pos)
    exact ⟨m, fun j ↦ f (w j), hm, congrArg f hw0, congrArg f hwm,
      fun j hj ↦ (huc ((hw j hj).trans_lt (half_lt_self hη_pos))).le⟩

/-- On a compact pseudometric space, `x ∈ chainRecurrentSet (⇑f)` if and only if
`f x ∈ chainRecurrentSet (⇑f)`. -/
theorem mem_chainRecurrentSet_apply_iff [CompactSpace X] {f : X ≃ₜ X} {x : X} :
    f x ∈ chainRecurrentSet (⇑f) ↔ x ∈ chainRecurrentSet (⇑f) :=
  chainRel_apply_iff

end ChainRecurrence

/-! ### 2. Spectral decomposition of `Ω(f) = CR(f)` under `HasLShadowing` -/

section LShadowingDecomposition

section EqualityOfRecurrentLoci

variable {X : Type*} [PseudoMetricSpace X]

/-- Under `Dynamics.HasLShadowing`, every chain-recurrent point is nonwandering via bi-infinite
concatenation of `(δ / (m + 1))`-loops. -/
theorem chainRecurrentSet_subset_nonwanderingSet {f : X ≃ₜ X} (hL : HasLShadowing f) :
    chainRecurrentSet (⇑f) ⊆ nonwanderingSet (⇑f) := by
  intro z hz
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff]
  intro U hU
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ_pos, hshad⟩ := hL (r / 2) (half_pos hr_pos)
  choose M L hM_pos hL0 hLM hL_step using
    fun m : ℕ ↦ hz (δ / ((m : ℝ) + 1)) (by positivity)
  let S : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.range m, M i
  have hS0 : S 0 = 0 := by simp [S]
  have hS_succ : ∀ m : ℕ, S (m + 1) = S m + M m := fun m ↦ Finset.sum_range_succ M m
  have hS_strict : StrictMono S := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hS_succ]; have := hM_pos m; omega
  have hex_blk : ∀ n : ℕ, ∃ m : ℕ, n < S (m + 1) := fun n ↦
    ⟨n, (Nat.lt_succ_self n).trans_le (hS_strict.id_le (n + 1))⟩
  classical
  let blk : ℕ → ℕ := fun n ↦ Nat.find (hex_blk n)
  have hblk_lt : ∀ n : ℕ, n < S (blk n + 1) := fun n ↦ Nat.find_spec (hex_blk n)
  have hblk_le : ∀ n : ℕ, S (blk n) ≤ n := fun n ↦ by
    rcases eq_or_ne (blk n) 0 with h0 | hne
    · rw [h0, hS0]; exact Nat.zero_le n
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hmin := Nat.find_min (hex_blk n) (show m < blk n by omega)
      rw [hm]; exact not_lt.mp hmin
  have hblk_eq : ∀ {n m : ℕ}, S m ≤ n → n < S (m + 1) → blk n = m := by
    intro n m hle hlt
    rcases lt_trichotomy (blk n) m with h1 | heq | h2
    · have := hS_strict.monotone (show blk n + 1 ≤ m by omega)
      have := hblk_lt n; omega
    · exact heq
    · have := hS_strict.monotone (show m + 1 ≤ blk n by omega)
      have := hblk_le n; omega
  let ξ_pos : ℕ → X := fun n ↦ L (blk n) (n - S (blk n))
  have hξ_pos_S : ∀ m : ℕ, ξ_pos (S m) = z := fun m ↦ by
    have hb : blk (S m) = m := hblk_eq le_rfl (by rw [hS_succ]; have := hM_pos m; omega)
    dsimp only [ξ_pos]; rw [hb, Nat.sub_self, hL0]
  have hξ_pos_step : ∀ n : ℕ, dist (f (ξ_pos n)) (ξ_pos (n + 1)) ≤ δ / ((blk n : ℝ) + 1) := by
    intro n
    have hle := hblk_le n; have hlt := hblk_lt n
    have hlt' : n - S (blk n) < M (blk n) := by rw [hS_succ] at hlt; omega
    rcases lt_or_eq_of_le (show n + 1 ≤ S (blk n + 1) by omega) with hlt1 | heq1
    · have hb1 : blk (n + 1) = blk n := hblk_eq (by omega) hlt1
      dsimp only [ξ_pos]
      rw [hb1, show n + 1 - S (blk n) = n - S (blk n) + 1 by omega]
      exact hL_step (blk n) (n - S (blk n)) hlt'
    · rw [heq1, hξ_pos_S (blk n + 1)]
      dsimp only [ξ_pos]
      have hsub : n - S (blk n) + 1 = M (blk n) := by have := hS_succ (blk n); omega
      simpa only [hsub, hLM] using hL_step (blk n) (n - S (blk n)) hlt'
  let ξ_neg : ℕ → X := fun n ↦ L (blk n) (S (blk n + 1) - (n + 1))
  have hξ_neg_zero : dist (f (ξ_neg 0)) (ξ_pos 0) ≤ δ / ((blk 0 : ℝ) + 1) := by
    have hb0 : blk 0 = 0 :=
      hblk_eq (by simp [hS0]) (by rw [hS_succ, hS0, zero_add]; exact hM_pos 0)
    have hS1 : S 1 = M 0 := by rw [hS_succ, hS0, zero_add]
    have hξ0 : ξ_pos 0 = z := by simpa only [hS0] using hξ_pos_S 0
    rw [hξ0]; dsimp only [ξ_neg]; rw [hb0, zero_add, hS1]
    have hsub : M 0 - 1 + 1 = M 0 := by have := hM_pos 0; omega
    simpa only [hsub, hLM] using hL_step 0 (M 0 - 1) (by have := hM_pos 0; omega)
  have hξ_neg_step : ∀ n : ℕ,
      dist (f (ξ_neg (n + 1))) (ξ_neg n) ≤ δ / ((blk (n + 1) : ℝ) + 1) := by
    intro n
    have hle := hblk_le (n + 1); have hlt := hblk_lt (n + 1)
    have hj_lt : S (blk (n + 1) + 1) - (n + 2) < M (blk (n + 1)) := by
      rw [hS_succ] at hlt ⊢; omega
    rcases lt_or_eq_of_le hle with hlt_prev | heq_prev
    · have hb : blk n = blk (n + 1) := hblk_eq (Nat.le_of_lt_succ hlt_prev) (by omega)
      dsimp only [ξ_neg]
      rw [hb, show S (blk (n + 1) + 1) - (n + 1) = S (blk (n + 1) + 1) - (n + 2) + 1 by omega]
      exact hL_step (blk (n + 1)) _ hj_lt
    · have hm_pos : 1 ≤ blk (n + 1) := by
        by_contra! h0
        have h0' : blk (n + 1) = 0 := by omega
        rw [h0', hS0] at heq_prev; omega
      let m' : ℕ := blk (n + 1) - 1
      have hm'_succ : m' + 1 = blk (n + 1) := by omega
      have hSm' : S (m' + 1) = n + 1 := by rw [hm'_succ]; exact heq_prev
      have hb_prev : blk n = m' := hblk_eq
        (by have := hS_succ m'; have := hM_pos m'; omega) (by omega)
      have htarget : ξ_neg n = z := by
        dsimp only [ξ_neg]; rw [hb_prev, hSm', Nat.sub_self, hL0]
      rw [htarget]; dsimp only [ξ_neg]
      have hsub : S (blk (n + 1) + 1) - (n + 2) + 1 = M (blk (n + 1)) := by
        have := hS_succ (blk (n + 1)); omega
      simpa only [hsub, hLM] using hL_step (blk (n + 1)) _ hj_lt
  let ξ : ℤ → X := fun | Int.ofNat n => ξ_pos n | Int.negSucc n => ξ_neg n
  let idx : ℤ → ℕ := fun | Int.ofNat n => blk n | Int.negSucc n => blk n
  have hξ_step : ∀ k : ℤ, dist (f (ξ k)) (ξ (k + 1)) ≤ δ / ((idx k : ℝ) + 1) := by
    intro k
    cases k with
    | ofNat n => exact hξ_pos_step n
    | negSucc n =>
      cases n with
      | zero => exact hξ_neg_zero
      | succ n => exact hξ_neg_step n
  have hidx_abs : ∀ k : ℤ, k.natAbs ≤ S (idx k + 1) := by
    intro k
    cases k with
    | ofNat n => exact (hblk_lt n).le
    | negSucc n => exact Nat.succ_le_of_lt (hblk_lt n)
  have hξ_pseudo : IsLPseudoOrbit f δ ξ := by
    refine ⟨hδ_pos, fun k ↦ (hξ_step k).trans (div_le_self hδ_pos.le ?_),
      Metric.tendsto_nhds.mpr fun ε' hε' ↦ ?_⟩
    · linarith [Nat.cast_nonneg (α := ℝ) (idx k)]
    · obtain ⟨B, hB⟩ := exists_nat_gt (δ / ε')
      rw [eventually_comap]
      filter_upwards [eventually_ge_atTop (S B + 1)] with a ha k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      have hB_le : B ≤ idx k := by
        have hlt := hS_strict.lt_iff_lt.mp (show S B < S (idx k + 1) by have := hidx_abs k; omega)
        omega
      refine (hξ_step k).trans_lt ?_
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (idx k : ℝ) + 1)]
      have h1 : δ < (B : ℝ) * ε' := (div_lt_iff₀ hε').mp hB
      have h2 : (B : ℝ) ≤ (idx k : ℝ) := Nat.cast_le.mpr hB_le
      nlinarith
  obtain ⟨w, -, hw_le, -⟩ := hshad ξ hξ_pseudo
  have hw0 : w ∈ U := by
    refine hrU (Metric.mem_ball.mpr ?_)
    have h0 := hw_le 0
    have hξ0 : ξ 0 = z := by change ξ_pos 0 = z; rw [← hS0, hξ_pos_S 0]
    rw [zpow_zero, Homeomorph.one_apply, hξ0] at h0
    exact h0.trans_lt (half_lt_self hr_pos)
  have hwM : (⇑f)^[M 0] w ∈ U := by
    refine hrU (Metric.mem_ball.mpr ?_)
    have hM := hw_le (M 0 : ℤ)
    have hξM : ξ (M 0 : ℤ) = z := by
      have hS1 : S 1 = M 0 := by rw [hS_succ, hS0, zero_add]
      change ξ_pos (M 0) = z; rw [← hS1, hξ_pos_S 1]
    rw [homeomorph_zpow_natCast_eq_iterate, hξM] at hM
    exact hM.trans_lt (half_lt_self hr_pos)
  exact ⟨M 0, hM_pos 0, w, hw0, hwM⟩

/-- Every homeomorphism satisfying `Dynamics.HasLShadowing` has coinciding nonwandering and
chain-recurrent sets: `nonwanderingSet (⇑f) = chainRecurrentSet (⇑f)`. -/
theorem HasLShadowing.nonwanderingSet_eq_chainRecurrentSet {f : X ≃ₜ X} (hL : HasLShadowing f) :
    nonwanderingSet (⇑f) = chainRecurrentSet (⇑f) :=
  Subset.antisymm (nonwanderingSet_subset_chainRecurrentSet f.continuous)
    (chainRecurrentSet_subset_nonwanderingSet hL)

end EqualityOfRecurrentLoci

section SpectralPieces

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

private lemma exists_backward_chain_track (f : X ≃ₜ X) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (w : ℕ → X) (s : ℕ),
      (∀ i < k, dist (f (w (s + i))) (w (s + i + 1)) ≤ γ) →
        dist (w s) ((f ^ (-(k : ℤ))) (w (s + k))) < ε := by
  induction k generalizing ε with
  | zero => exact ⟨1, zero_lt_one, fun w s _ ↦ by simp [hε]⟩
  | succ k ih =>
    obtain ⟨γ₁, hγ₁_pos, huc₁⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.symm.continuous) (ε / 2) (half_pos hε)
    obtain ⟨γ₂, hγ₂_pos, hih⟩ := ih (half_pos hγ₁_pos)
    refine ⟨min (γ₁ / 2) γ₂, lt_min (half_pos hγ₁_pos) hγ₂_pos, fun w s hw ↦ ?_⟩
    have hstep0 : dist (f (w s)) (w (s + 1)) < γ₁ := by
      have h0 : dist (f (w s)) (w (s + 1)) ≤ min (γ₁ / 2) γ₂ := by
        simpa only [add_zero] using hw 0 (Nat.succ_pos k)
      exact h0.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hγ₁_pos))
    have hd1 : dist (w s) (f.symm (w (s + 1))) < ε / 2 := by
      simpa only [f.symm_apply_apply] using huc₁ hstep0
    have htail : dist (w (s + 1)) ((f ^ (-(k : ℤ))) (w (s + 1 + k))) < γ₁ := by
      refine (hih w (s + 1) fun i hi ↦ ?_).trans (half_lt_self hγ₁_pos)
      rw [show s + 1 + i = s + (i + 1) by omega]
      exact (hw (i + 1) (Nat.succ_lt_succ hi)).trans (min_le_right _ _)
    have hd2 :
        dist (f.symm (w (s + 1))) ((f ^ (-((k + 1 : ℕ) : ℤ))) (w (s + (k + 1)))) < ε / 2 := by
      have hzpow : f.symm ((f ^ (-(k : ℤ))) (w (s + 1 + k))) =
          (f ^ (-((k + 1 : ℕ) : ℤ))) (w (s + (k + 1))) := by
        rw [show s + 1 + k = s + (k + 1) by omega,
          show -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(k : ℤ) by omega,
          homeomorph_zpow_add_apply, zpow_neg_one]; rfl
      rw [← hzpow]; exact huc₁ htail
    linarith [dist_triangle (w s) (f.symm (w (s + 1)))
      ((f ^ (-((k + 1 : ℕ) : ℤ))) (w (s + (k + 1))))]

private lemma exists_forward_chain_track (f : X ≃ₜ X) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ u : ℕ → X,
      (∀ i < k, dist (f (u i)) (u (i + 1)) ≤ γ) → dist ((⇑f)^[k] (u 0)) (u k) < ε := by
  induction k generalizing ε with
  | zero => exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [hε]⟩
  | succ k ih =>
    obtain ⟨ε', hε'_pos, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
    obtain ⟨γ₁, hγ₁_pos, hih⟩ := ih hε'_pos
    refine ⟨min γ₁ (ε / 3), lt_min hγ₁_pos (by positivity), fun u hu ↦ ?_⟩
    have hd1 : dist ((⇑f)^[k + 1] (u 0)) (f (u k)) < ε / 2 := by
      rw [Function.iterate_succ_apply']
      exact huc (hih u fun i hi ↦ (hu i (Nat.lt_succ_of_lt hi)).trans (min_le_left _ _))
    have hd2 : dist (f (u k)) (u (k + 1)) ≤ ε / 3 :=
      (hu k (Nat.lt_succ_self k)).trans (min_le_right _ _)
    linarith [dist_triangle ((⇑f)^[k + 1] (u 0)) (f (u k)) (u (k + 1))]

/-- Asymptotic tail-chain lemma: if `p, q ∈ chainRecurrentSet (⇑f)` and `z : X` is backward
asymptotic to `p` and forward asymptotic to `q`, then `ChainRel (⇑f) p z` and
`ChainRel (⇑f) z q`. -/
theorem chainRel_of_tendsto_zpow {f : X ≃ₜ X} {p q z : X}
    (hp : p ∈ chainRecurrentSet (⇑f)) (hq : q ∈ chainRecurrentSet (⇑f))
    (hzp : Tendsto (fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) z) ((f ^ (-(n : ℤ))) p)) atTop (𝓝 0))
    (hzq : Tendsto (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) z) ((f ^ (n : ℤ)) q)) atTop (𝓝 0)) :
    ChainRel (⇑f) p z ∧ ChainRel (⇑f) z q := by
  constructor
  · intro δ hδ
    have hη : 0 < δ / 3 := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hzp (δ / 3) hη
    let N : ℕ := max N₀ 1
    have hzp_N : dist ((f ^ (-(N : ℤ))) z) ((f ^ (-(N : ℤ))) p) < δ / 3 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN₀ N (le_max_left N₀ 1)
    obtain ⟨γ, hγ_pos, htrack⟩ := exists_backward_chain_track f N hη
    obtain ⟨M, u, hMN, hu0, huM, hu⟩ :=
      exists_chain_gt_of_mem_chainRecurrentSet hp N (lt_min hγ_pos hη)
    have hu_mid : dist (u (M - N)) ((f ^ (-(N : ℤ))) p) < δ / 3 := by
      have h := htrack u (M - N) fun i hi ↦ (hu (M - N + i) (by omega)).trans (min_le_left _ _)
      rwa [show M - N + N = M by omega, huM] at h
    let v : ℕ → X := fun j ↦ if j < M - N then u j else (f ^ ((j : ℤ) - (M : ℤ))) z
    refine ⟨M, v, by omega, by dsimp only [v]; rw [ite_eq_left (by omega), hu0],
      by dsimp only [v]; rw [ite_eq_right (by omega), sub_self, zpow_zero, Homeomorph.one_apply],
      fun j hj ↦ ?_⟩
    dsimp only [v]
    by_cases hj1 : j + 1 < M - N
    · rw [ite_eq_left (by omega), ite_eq_left hj1]
      exact (hu j hj).trans ((min_le_right _ _).trans (by linarith))
    · by_cases hj0 : j < M - N
      · rw [ite_eq_left hj0, ite_eq_right hj1, show ((j + 1 : ℕ) : ℤ) - (M : ℤ) = -(N : ℤ) by omega]
        have h1 : dist (f (u j)) (u (M - N)) ≤ δ / 3 := by
          rw [show M - N = j + 1 by omega]; exact (hu j hj).trans (min_le_right _ _)
        rw [dist_comm] at hzp_N
        linarith [dist_triangle (f (u j)) (u (M - N)) ((f ^ (-(N : ℤ))) z),
          dist_triangle (u (M - N)) ((f ^ (-(N : ℤ))) p) ((f ^ (-(N : ℤ))) z)]
      · rw [ite_eq_right hj0, ite_eq_right hj1]
        have hstep : f ((f ^ ((j : ℤ) - (M : ℤ))) z) = (f ^ (((j + 1 : ℕ) : ℤ) - (M : ℤ))) z := by
          rw [show ((j + 1 : ℕ) : ℤ) - (M : ℤ) = 1 + ((j : ℤ) - (M : ℤ)) by omega,
            homeomorph_zpow_add_apply, zpow_one]
        rw [hstep, dist_self]; exact hδ.le
  · intro δ hδ
    have hη : 0 < δ / 3 := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hzq (δ / 3) hη
    let N : ℕ := max N₀ 1
    have hzq_N : dist ((⇑f)^[N] z) ((⇑f)^[N] q) < δ / 3 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
        homeomorph_zpow_natCast_eq_iterate] using hN₀ N (le_max_left N₀ 1)
    obtain ⟨γ, hγ_pos, htrack⟩ := exists_forward_chain_track f N hη
    obtain ⟨M, u, hMN, hu0, huM, hu⟩ :=
      exists_chain_gt_of_mem_chainRecurrentSet hq N (lt_min hγ_pos hη)
    have hu_mid : dist ((⇑f)^[N] q) (u N) < δ / 3 := by
      rw [← hu0]; exact htrack u fun i hi ↦ (hu i (hi.trans hMN)).trans (min_le_left _ _)
    let v : ℕ → X := fun j ↦ if j < N then (⇑f)^[j] z else u j
    refine ⟨M, v, by omega,
      by dsimp only [v]; rw [ite_eq_left (show 0 < N by have := le_max_right N₀ 1; omega)]; rfl,
      by dsimp only [v]; rw [ite_eq_right (by omega), huM], fun j hj ↦ ?_⟩
    dsimp only [v]
    by_cases hj1 : j + 1 < N
    · rw [ite_eq_left (by omega), ite_eq_left hj1, Function.iterate_succ_apply', dist_self]
      exact hδ.le
    · by_cases hj0 : j < N
      · rw [ite_eq_left hj0, ite_eq_right hj1]
        have hiter : f ((⇑f)^[j] z) = (⇑f)^[N] z := by
          rw [show N = j + 1 by omega]; exact (Function.iterate_succ_apply' (⇑f) j z).symm
        rw [hiter, show j + 1 = N by omega]
        linarith [dist_triangle ((⇑f)^[N] z) ((⇑f)^[N] q) (u N)]
      · rw [ite_eq_right hj0, ite_eq_right hj1]
        exact (hu j hj).trans ((min_le_right _ _).trans (by linarith))

private lemma tendsto_neg_natCast_natAbs :
    Tendsto (fun n : ℕ ↦ -(n : ℤ)) atTop (comap Int.natAbs atTop) := by
  rw [tendsto_comap_iff]
  simpa only [show (Int.natAbs ∘ fun n : ℕ ↦ -(n : ℤ)) = id from funext fun _ ↦ by simp]
    using tendsto_id

private lemma tendsto_natCast_natAbs :
    Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop (comap Int.natAbs atTop) := by
  rw [tendsto_comap_iff]
  simpa only [show (Int.natAbs ∘ fun n : ℕ ↦ (n : ℤ)) = id from funext fun _ ↦ by simp]
    using tendsto_id

private lemma exists_lShadow_splice {f : X ≃ₜ X} {δ ε : ℝ} (hδ_pos : 0 < δ)
    (hshad : ∀ ξ : ℤ → X, IsLPseudoOrbit f δ ξ → ∃ z : X, LShadows f ε z ξ)
    {p q : X} (hp : p ∈ chainRecurrentSet (⇑f)) (hq : q ∈ chainRecurrentSet (⇑f))
    {S : ℕ} {w : ℕ → X} (hw0 : w 0 = p) (hwS : w S = (f ^ (S : ℤ)) q)
    (hw_step : ∀ n < S, dist (f (w n)) (w (n + 1)) ≤ δ) :
    ∃ z : X, ChainRel (⇑f) p z ∧ ChainRel (⇑f) z q ∧
      ∀ n ≤ S, dist ((⇑f)^[n] z) (w n) ≤ ε := by
  let ξ : ℤ → X := fun k ↦
    if k < 0 then (f ^ k) p else if k ≤ (S : ℤ) then w k.toNat else (f ^ k) q
  have hξ_out : ∀ k : ℤ, k < 0 ∨ (S : ℤ) ≤ k → dist (f (ξ k)) (ξ (k + 1)) = 0 := fun k hout ↦ by
    dsimp only [ξ]
    rcases hout with hneg | hge
    · rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hlt
      · rw [ite_eq_left (by omega), neg_add_cancel, ite_eq_right (by omega),
          ite_eq_left (by omega), zpow_neg_one, show f⁻¹ = f.symm from rfl,
          f.apply_symm_apply, Int.toNat_zero, hw0, dist_self]
      · rw [ite_eq_left hneg, ite_eq_left (by omega), show k + 1 = 1 + k by omega,
          homeomorph_zpow_add_apply, zpow_one, dist_self]
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right (by omega),
          ite_eq_right (by omega), Int.toNat_natCast, hwS, add_comm (S : ℤ) 1,
          homeomorph_zpow_add_apply, zpow_one, dist_self]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), show k + 1 = 1 + k by omega,
          homeomorph_zpow_add_apply, zpow_one, dist_self]
  have hξ : IsLPseudoOrbit f δ ξ := by
    refine ⟨hδ_pos, fun k ↦ ?_, tendsto_const_nhds.congr' ?_⟩
    · by_cases hneg : k < 0
      · rw [hξ_out k (Or.inl hneg)]; exact hδ_pos.le
      · by_cases hge : (S : ℤ) ≤ k
        · rw [hξ_out k (Or.inr hge)]; exact hδ_pos.le
        · dsimp only [ξ]
          rw [ite_eq_right hneg, ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), show (k + 1).toNat = k.toNat + 1 by omega]
          exact hw_step k.toNat (by omega)
    · rw [EventuallyEq, eventually_comap]
      filter_upwards [eventually_ge_atTop (S + 1)] with a ha k hk
      exact (hξ_out k (by omega)).symm
  obtain ⟨z, -, hz_le, hz_tend⟩ := hshad ξ hξ
  have hzp : Tendsto (fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) z) ((f ^ (-(n : ℤ))) p))
      atTop (𝓝 0) := by
    refine (hz_tend.comp tendsto_neg_natCast_natAbs).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply, ξ]; rw [ite_eq_left (by omega)]
  have hzq : Tendsto (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) z) ((f ^ (n : ℤ)) q)) atTop (𝓝 0) := by
    refine (hz_tend.comp tendsto_natCast_natAbs).congr' ?_
    filter_upwards [eventually_ge_atTop (S + 1)] with n hn
    dsimp only [Function.comp_apply, ξ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨hpz, hzq_rel⟩ := chainRel_of_tendsto_zpow hp hq hzp hzq
  refine ⟨z, hpz, hzq_rel, fun n hn ↦ ?_⟩
  have hξn : ξ (n : ℤ) = w n := by
    dsimp only [ξ]; rw [ite_eq_right (by omega), ite_eq_left (by exact_mod_cast hn),
      Int.toNat_natCast]
  simpa only [homeomorph_zpow_natCast_eq_iterate, hξn] using hz_le (n : ℤ)

/-- Local constancy of `Dynamics.ChainEquiv` on `chainRecurrentSet (⇑f)` under
`Dynamics.HasLShadowing`. -/
theorem HasLShadowing.exists_chainEquiv_of_dist_le {f : X ≃ₜ X} (hL : HasLShadowing f) :
    ∃ δ₀ > 0, ∀ x ∈ chainRecurrentSet (⇑f), ∀ y ∈ chainRecurrentSet (⇑f),
      dist x y ≤ δ₀ → ChainEquiv (⇑f) x y := by
  obtain ⟨δ₀, hδ₀_pos, hshad⟩ := hL 1 zero_lt_one
  have hrel : ∀ x ∈ chainRecurrentSet (⇑f), ∀ y ∈ chainRecurrentSet (⇑f),
      dist x y ≤ δ₀ → ChainRel (⇑f) x y := by
    intro x hx y hy hxy
    have hp : f.symm x ∈ chainRecurrentSet (⇑f) := by
      rwa [← mem_chainRecurrentSet_apply_iff, f.apply_symm_apply]
    have hq : f.symm y ∈ chainRecurrentSet (⇑f) := by
      rwa [← mem_chainRecurrentSet_apply_iff, f.apply_symm_apply]
    obtain ⟨z, hpz, hzq, -⟩ := exists_lShadow_splice hδ₀_pos hshad hp hq
      (S := 1) (w := fun n ↦ if n = 0 then f.symm x else y) rfl
      (by simp [f.apply_symm_apply])
      (fun n hn ↦ by
        obtain rfl : n = 0 := by omega
        rwa [ite_eq_left rfl, zero_add, ite_eq_right one_ne_zero, f.apply_symm_apply])
    have hxp : ChainRel (⇑f) x (f.symm x) :=
      (by simpa [f.apply_symm_apply] using chainEquiv_apply_self f.continuous hp :
        ChainEquiv (⇑f) (f.symm x) x).2
    have hqy : ChainRel (⇑f) (f.symm y) y :=
      (by simpa [f.apply_symm_apply] using chainEquiv_apply_self f.continuous hq :
        ChainEquiv (⇑f) (f.symm y) y).1
    exact hxp.trans (hpz.trans (hzq.trans hqy))
  exact ⟨δ₀, hδ₀_pos, fun x hx y hy hxy ↦
    ⟨hrel x hx y hy hxy, hrel y hy x hx (dist_comm x y ▸ hxy)⟩⟩

private def chainClassSubsystem {f : X ≃ₜ X} (hL : HasLShadowing f) {x : X}
    (hx : x ∈ chainRecurrentSet (⇑f)) : SubsystemSpace f where
  carrier := {y : X | ChainEquiv (⇑f) x y}
  isCompact' := by
    obtain ⟨δ₀, hδ₀_pos, hloc⟩ := hL.exists_chainEquiv_of_dist_le
    refine (isClosed_of_closure_subset fun y hy ↦ ?_).isCompact
    have hsub : {z : X | ChainEquiv (⇑f) x z} ⊆ chainRecurrentSet (⇑f) :=
      fun _ hz ↦ hz.2.trans hz.1
    have hy_cr : y ∈ chainRecurrentSet (⇑f) :=
      (isClosed_chainRecurrentSet f.continuous).closure_subset_iff.mpr hsub hy
    obtain ⟨w, hw_ball, hxw⟩ :=
      mem_closure_iff_nhds.mp hy (Metric.ball y δ₀) (Metric.ball_mem_nhds y hδ₀_pos)
    exact hxw.trans (hloc w (hsub hxw) y hy_cr (Metric.mem_ball.mp hw_ball).le)
  nonempty' := ⟨x, hx, hx⟩
  image_eq' := by
    ext y
    refine ⟨fun ⟨u, hu, hfu⟩ ↦
      hfu ▸ hu.trans (chainEquiv_apply_self f.continuous (hu.2.trans hu.1)), fun hy ↦ ?_⟩
    have hpre_cr : f.symm y ∈ chainRecurrentSet (⇑f) := by
      rw [← mem_chainRecurrentSet_apply_iff, f.apply_symm_apply]; exact hy.2.trans hy.1
    have hpre_eq : ChainEquiv (⇑f) (f.symm y) y := by
      simpa only [f.apply_symm_apply] using chainEquiv_apply_self f.continuous hpre_cr
    exact ⟨f.symm y, hy.trans hpre_eq.symm, f.apply_symm_apply y⟩

private lemma hasGluingOrbit_chainClassSubsystem {f : X ≃ₜ X} (hL : HasLShadowing f) {x : X}
    (hx : x ∈ chainRecurrentSet (⇑f)) :
    HasGluingOrbit ⇑(chainClassSubsystem hL hx).restrictHomeomorph := by
  let Y : SubsystemSpace f := chainClassSubsystem hL hx
  have hY_mem : ∀ {z : X}, z ∈ (Y : Set X) ↔ ChainEquiv (⇑f) x z := Iff.rfl
  rw [hasGluingOrbit_iff_finite Y.restrictHomeomorph.continuous]
  intro ε hε
  obtain ⟨δ, hδ_pos, hshad⟩ := hL ε hε
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨η₀, hη₀_pos, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ / 3) hδ3
  let η : ℝ := min η₀ (δ / 3)
  classical
  obtain ⟨F, hF_cover⟩ := isCompact_univ.elim_finite_subcover (fun a : Y ↦ Metric.ball a η)
    (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self (lt_min hη₀_pos hδ3)⟩)
  have hnear : ∀ y : Y, ∃ a ∈ F, dist (y : X) (a : X) < η := fun y ↦ by
    obtain ⟨a, ha, hy⟩ := mem_iUnion₂.mp (hF_cover (mem_univ y))
    exact ⟨a, ha, Metric.mem_ball.mp hy⟩
  choose near hnear_mem hnear_dist using hnear
  choose τ γ hτ_pos hγ0 hγ_end hγ_step using fun a b : Y ↦
    ((hY_mem.mp a.2).2.trans (hY_mem.mp b.2).1) (δ / 3) hδ3
  let M : ℕ := (F ×ˢ F).sup (fun p ↦ τ p.1 p.2) + 1
  have hbridge : ∀ y₁ y₂ : Y, ∃ (g : ℕ) (γ' : ℕ → X),
      1 ≤ g ∧ g ≤ M ∧ γ' 0 = y₁.1 ∧ γ' g = y₂.1 ∧
        ∀ i < g, dist (f (γ' i)) (γ' (i + 1)) ≤ δ := by
    intro y₁ y₂
    let a := near y₁; let b := near y₂
    have hle_sup : τ a b ≤ (F ×ˢ F).sup (fun p ↦ τ p.1 p.2) :=
      Finset.le_sup (f := fun p : Y × Y ↦ τ p.1 p.2) (b := (a, b))
        (Finset.mem_product.mpr ⟨hnear_mem y₁, hnear_mem y₂⟩)
    have hg_le : τ a b ≤ M := Nat.le_succ_of_le hle_sup
    have hfa : dist (f y₁.1) (f (γ a b 0)) ≤ δ / 3 := by
      rw [hγ0]; exact (huc ((hnear_dist y₁).trans_le (min_le_left _ _))).le
    have hbv : dist (γ a b (τ a b)) y₂.1 ≤ δ / 3 := by
      rw [hγ_end, dist_comm]; exact (hnear_dist y₂).le.trans (min_le_right _ _)
    obtain ⟨γ', h0, hend, hstep⟩ :=
      replace_chain_endpoints hδ_pos.le (hτ_pos a b) (hγ_step a b) hfa hbv
    exact ⟨τ a b, γ', hτ_pos a b, hg_le, h0, hend, hstep⟩
  have hseg : ∀ (k : ℕ) (hk : 1 ≤ k) (C : Fin k → Y × ℕ),
      ∃ (t : Fin k → ℕ) (w : ℕ → X),
        (∀ j : Fin k, 1 ≤ t j ∧ t j ≤ M) ∧
          w 0 = ((C ⟨0, hk⟩).1 : X) ∧
          (∀ n < finGluingStartTime (fun i ↦ (C i).2) t ⟨k - 1, by omega⟩ +
              (C ⟨k - 1, by omega⟩).2, dist (f (w n)) (w (n + 1)) ≤ δ) ∧
          ∀ (j : Fin k) (l : ℕ), l ≤ (C j).2 →
            finGluingStartTime (fun i ↦ (C i).2) t j + l ≤
              finGluingStartTime (fun i ↦ (C i).2) t ⟨k - 1, by omega⟩ +
                (C ⟨k - 1, by omega⟩).2 ∧
              w (finGluingStartTime (fun i ↦ (C i).2) t j + l) = (⇑f)^[l] ((C j).1 : X) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro C
      let t : Fin 1 → ℕ := fun _ ↦ 1
      refine ⟨t, fun n ↦ (⇑f)^[n] ((C 0).1 : X), fun _ ↦ ⟨le_rfl, Nat.succ_pos _⟩, rfl,
        fun n _ ↦ by dsimp only; rw [Function.iterate_succ_apply', dist_self]; exact hδ_pos.le,
        fun j l hl ↦ ?_⟩
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      have h0_eq : (0 : Fin 1) = ⟨0, by omega⟩ := rfl
      have h1_eq : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := rfl
      rw [h1_eq, h0_eq, finGluingStartTime_zero (by omega), zero_add, zero_add]
      exact ⟨hl, rfl⟩
    | succ k hk ih =>
      intro C
      let C' : Fin k → Y × ℕ := fun i ↦ C i.castSucc
      obtain ⟨t', w', ht', hw'0, hw'_step, hw'_hit⟩ := ih C'
      let s' : Fin k → ℕ := finGluingStartTime (fun i ↦ (C' i).2) t'
      let j_prev : Fin k := ⟨k - 1, by omega⟩
      let S' : ℕ := s' j_prev + (C' j_prev).2
      let y_end : Y := (⇑Y.restrictHomeomorph)^[(C' j_prev).2] (C' j_prev).1
      let y_next : Y := (C (Fin.last k)).1
      obtain ⟨g, γ', hg_pos, hg_le, hγ'0, hγ'g, hγ'_step⟩ := hbridge y_end y_next
      let t : Fin (k + 1) → ℕ := fun j ↦
        if hj : j.1 < k - 1 then t' ⟨j.1, by omega⟩ else if j.1 = k - 1 then g else 1
      have ht_bounds : ∀ j : Fin (k + 1), 1 ≤ t j ∧ t j ≤ M := fun j ↦ by
        dsimp only [t]; split_ifs <;> [exact ht' ⟨j.1, by omega⟩; exact ⟨hg_pos, hg_le⟩;
          exact ⟨le_rfl, Nat.succ_pos _⟩]
      let s : Fin (k + 1) → ℕ := finGluingStartTime (fun i ↦ (C i).2) t
      have hs_cast : ∀ j : Fin k, s j.castSucc = s' j := fun j ↦ by
        dsimp only [s, s', C']; rw [finGluingStartTime_def, finGluingStartTime_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [t, Fin.val_castSucc]; rw [dite_eq_left (by omega)]; rfl
      have hs_last : s (Fin.last k) = S' + g := by
        have hsucc := finGluingStartTime_succ (fun i ↦ (C i).2) t (j := k - 1) (by omega)
        have hlast_eq : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (by simp; omega)
        have hprev_eq : (⟨k - 1, by omega⟩ : Fin (k + 1)) = j_prev.castSucc := rfl
        have ht_prev : t j_prev.castSucc = g := by
          dsimp only [t, j_prev, Fin.val_castSucc]
          rw [dite_eq_right (by omega), ite_eq_left rfl]
        change s ⟨k - 1 + 1, by omega⟩ =
          s ⟨k - 1, by omega⟩ + ((C ⟨k - 1, by omega⟩).2 + t ⟨k - 1, by omega⟩) at hsucc
        rw [hlast_eq, hprev_eq, hs_cast j_prev, ht_prev] at hsucc
        dsimp only [S', s', j_prev] at hsucc ⊢
        change s (Fin.last k) =
          finGluingStartTime (fun i ↦ (C' i).2) t' ⟨k - 1, by omega⟩ +
            ((C' ⟨k - 1, by omega⟩).2 + g) at hsucc
        omega
      let w : ℕ → X := fun n ↦
        if n ≤ S' then w' n
        else if n ≤ S' + g then γ' (n - S')
        else (⇑f)^[n - (S' + g)] (y_next : X)
      have hk_last : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
      have hw'S' : w' S' = γ' 0 := by
        rw [hγ'0]
        dsimp only [S', s', j_prev, y_end]
        rw [Y.coe_restrictHomeomorph_iterate]
        exact (hw'_hit ⟨k - 1, by omega⟩ (C' ⟨k - 1, by omega⟩).2 le_rfl).2
      refine ⟨t, w, ht_bounds, by dsimp only [w]; rw [ite_eq_left (Nat.zero_le S'), hw'0]; rfl,
        fun n hn ↦ ?_, fun j l hl ↦ ?_⟩
      · rw [hk_last] at hn
        change n < s (Fin.last k) + (C (Fin.last k)).2 at hn
        rw [hs_last] at hn
        dsimp only [w]
        by_cases hn1 : n + 1 ≤ S'
        · rw [ite_eq_left (by omega), ite_eq_left hn1]
          exact hw'_step n (by dsimp only [S', s', j_prev] at hn1; omega)
        · rcases eq_or_lt_of_le (show S' ≤ n by omega) with rfl | hgt
          · rw [ite_eq_left le_rfl, ite_eq_right hn1, ite_eq_left (by omega), hw'S',
              show S' + 1 - S' = 1 by omega]
            exact hγ'_step 0 hg_pos
          · rw [ite_eq_right (by omega), ite_eq_right hn1]
            by_cases hn_gap : n + 1 ≤ S' + g
            · rw [ite_eq_left (by omega), ite_eq_left hn_gap,
                show n + 1 - S' = n - S' + 1 by omega]
              exact hγ'_step (n - S') (by omega)
            · rcases eq_or_lt_of_le (show S' + g ≤ n by omega) with rfl | hgt2
              · rw [ite_eq_left le_rfl, ite_eq_right hn_gap, Nat.add_sub_cancel_left, hγ'g,
                  show S' + g + 1 - (S' + g) = 1 by omega, Function.iterate_one, dist_self]
                exact hδ_pos.le
              · rw [ite_eq_right (by omega), ite_eq_right hn_gap,
                  show n + 1 - (S' + g) = n - (S' + g) + 1 by omega,
                  Function.iterate_succ_apply', dist_self]
                exact hδ_pos.le
      · rw [hk_last]
        change s j + l ≤ s (Fin.last k) + (C (Fin.last k)).2 ∧
          w (s j + l) = (⇑f)^[l] ((C j).1 : X)
        revert hl
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro hl
          rw [hs_last]
          refine ⟨by omega, ?_⟩
          dsimp only [w]
          rcases eq_or_ne l 0 with rfl | hl0
          · rw [add_zero, ite_eq_right (by omega), ite_eq_left le_rfl, Nat.add_sub_cancel_left,
              hγ'g, Function.iterate_zero_apply]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega),
              show S' + g + l - (S' + g) = l by omega]
        · intro hl
          rw [hs_cast j', hs_last]
          obtain ⟨hle_S', hhit'⟩ := hw'_hit j' l hl
          have hle_S'' : s' j' + l ≤ S' := hle_S'
          refine ⟨by omega, ?_⟩
          dsimp only [w]; rw [ite_eq_left hle_S'', hhit']
  refine ⟨M, Nat.succ_pos _, fun k hk C ↦ ?_⟩
  obtain ⟨t, w, ht_bounds, hw0, hw_step, hw_hit⟩ := hseg k hk C
  let s : Fin k → ℕ := finGluingStartTime (fun i ↦ (C i).2) t
  let j_last : Fin k := ⟨k - 1, by omega⟩
  let S_end : ℕ := s j_last + (C j_last).2
  let p : X := ((C ⟨0, hk⟩).1 : X)
  let x_last : X := (⇑f)^[(C j_last).2] ((C j_last).1 : X)
  let q : X := (f ^ (-(S_end : ℤ))) x_last
  have hpY : p ∈ (Y : Set X) := (C ⟨0, hk⟩).1.2
  have hqY : q ∈ (Y : Set X) := by
    have hx_last_Y : x_last ∈ (Y : Set X) := by
      rw [show x_last = (((⇑Y.restrictHomeomorph)^[(C j_last).2] (C j_last).1 : Y) : X) from
        (Y.coe_restrictHomeomorph_iterate _ _).symm]
      exact Subtype.prop _
    exact Y.mapsTo_zpow (-(S_end : ℤ)) hx_last_Y
  have hp_cr : p ∈ chainRecurrentSet (⇑f) := (hY_mem.mp hpY).2.trans (hY_mem.mp hpY).1
  have hq_cr : q ∈ chainRecurrentSet (⇑f) := (hY_mem.mp hqY).2.trans (hY_mem.mp hqY).1
  have hwS : w S_end = (f ^ (S_end : ℤ)) q := by
    dsimp only [q]
    rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    exact (hw_hit j_last (C j_last).2 le_rfl).2
  obtain ⟨z, hpz, hzq, hz_hit⟩ :=
    exists_lShadow_splice hδ_pos hshad hp_cr hq_cr hw0 hwS hw_step
  have hzY : z ∈ (Y : Set X) :=
    hY_mem.mpr ⟨(hY_mem.mp hpY).1.trans hpz, hzq.trans (hY_mem.mp hqY).2⟩
  refine ⟨t, ht_bounds, ⟨z, hzY⟩, fun j l hl ↦ ?_⟩
  obtain ⟨hle_end, hhit⟩ := hw_hit j l hl
  rw [Subtype.dist_eq, Y.coe_restrictHomeomorph_iterate, Y.coe_restrictHomeomorph_iterate, ← hhit]
  exact hz_hit (s j + l) hle_end

/-- Artigue–Carvalho–Cordeiro–Vieitez finite spectral decomposition for L-shadowing: on a compact
pseudometric space, if `f : X ≃ₜ X` has the L-shadowing property, then `nonwanderingSet (⇑f)` is a
finite union of compact invariant subsystems `Y : SubsystemSpace f`, on each of which the
restriction `Y.restrictHomeomorph` satisfies `Dynamics.HasGluingOrbit`. -/
theorem HasLShadowing.exists_finset_subsystemSpace_nonwanderingSet {f : X ≃ₜ X}
    (hL : HasLShadowing f) :
    ∃ S : Finset (SubsystemSpace f),
      nonwanderingSet (⇑f) = (⋃ Y ∈ S, (Y : Set X)) ∧
        ∀ Y ∈ S, HasGluingOrbit ⇑Y.restrictHomeomorph := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hloc⟩ := hL.exists_chainEquiv_of_dist_le
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ :=
    (isClosed_chainRecurrentSet f.continuous).isCompact.elim_finite_subcover_image
      (c := fun x ↦ Metric.ball x (δ₀ / 2)) (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (half_pos hδ₀_pos)))
  let F : Finset X := ht_fin.toFinset
  have hF_sub : ∀ x ∈ F, x ∈ chainRecurrentSet (⇑f) :=
    fun x hx ↦ ht_sub (ht_fin.mem_toFinset.mp hx)
  let S : Finset (SubsystemSpace f) :=
    F.attach.image fun x ↦ chainClassSubsystem hL (hF_sub x.1 x.2)
  refine ⟨S, ?_, fun Y hY ↦ ?_⟩
  · rw [hL.nonwanderingSet_eq_chainRecurrentSet]
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun Y hY z hz ↦ ?_)
    · obtain ⟨x, hxt, hy_ball⟩ := mem_iUnion₂.mp (ht_cover hy)
      have hxF : x ∈ F := ht_fin.mem_toFinset.mpr hxt
      have hxy : dist x y ≤ δ₀ := by
        rw [dist_comm]; exact (Metric.mem_ball.mp hy_ball).le.trans (half_le_self hδ₀_pos.le)
      have hYx_mem : chainClassSubsystem hL (hF_sub x hxF) ∈ S :=
        Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, rfl⟩
      exact mem_biUnion hYx_mem (hloc x (hF_sub x hxF) y hy hxy)
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hY
      exact hz.2.trans hz.1
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hY
    exact hasGluingOrbit_chainClassSubsystem hL (hF_sub u.1 u.2)

end SpectralPieces

end LShadowingDecomposition

/-! ### 3. Bridge lemmas for positive countable expansivity and finite `Ω(f)` -/

section CountablyExpansiveBridges

/-- Positive countable expansivity passes from `f : X ≃ₜ X` to the restriction
`Y.restrictHomeomorph` on any compact invariant subsystem `Y : SubsystemSpace f`. -/
theorem IsPositivelyCountablyExpansive.restrictHomeomorph {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} (hexp : IsPositivelyCountablyExpansive f) (Y : SubsystemSpace f) :
    IsPositivelyCountablyExpansive Y.restrictHomeomorph := by
  obtain ⟨ε, hε_pos, hcnt⟩ := hexp
  refine ⟨ε, hε_pos, fun y ↦ ((hcnt y.1).preimage Subtype.val_injective).mono fun z hz ↦ ?_⟩
  rw [mem_localStableSet_iff] at hz
  rw [mem_preimage, mem_localStableSet_iff]
  intro n
  simpa only [Subtype.dist_eq, Y.coe_restrictHomeomorph_zpow] using hz n

private lemma mem_nonwanderingSet_homeomorph_zpow_iff {X : Type*} [TopologicalSpace X]
    {f : X ≃ₜ X} {x : X} (n : ℤ) :
    (f ^ n) x ∈ nonwanderingSet (⇑f) ↔ x ∈ nonwanderingSet (⇑f) := by
  have hstep : ∀ y : X, f y ∈ nonwanderingSet (⇑f) ↔ y ∈ nonwanderingSet (⇑f) := fun y ↦ by
    refine ⟨fun hfy ↦ ?_, fun hy ↦ hy.map f.continuous⟩
    rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff] at hfy ⊢
    intro U hU
    have hU' : f.symm ⁻¹' U ∈ 𝓝 (f y) :=
      f.symm.continuous.continuousAt (by simpa only [mem_preimage, f.symm_apply_apply] using hU)
    obtain ⟨m, hm, w, hwU, hfwU⟩ := hfy (f.symm ⁻¹' U) hU'
    have hcomm : Semiconj f.symm (⇑f) (⇑f) :=
      fun u ↦ by rw [f.symm_apply_apply, f.apply_symm_apply]
    exact ⟨m, hm, f.symm w, hwU, by rw [mem_preimage, ← hcomm.iterate_right m w]; exact hfwU⟩
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hstep]; exact ih
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate]
    induction k with
    | zero =>
      simp only [Nat.reduceAdd, Function.iterate_one]
      rw [← hstep (f.symm x), f.apply_symm_apply]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hstep (f.symm ((⇑f.symm)^[k + 1] x)),
        f.apply_symm_apply]
      exact ih

private lemma mem_nonwanderingSet_of_tendsto_subseq {X : Type*} [TopologicalSpace X] {f : X → X}
    {x p : X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (htend : Tendsto (fun k : ℕ ↦ f^[φ k] x) atTop (𝓝 p)) :
    p ∈ nonwanderingSet f := by
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_isOpen]
  intro U hU hpU
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (hU.mem_nhds hpU))
  have hlt : φ K < φ (K + 1) := hφ (Nat.lt_succ_self K)
  refine ⟨φ (K + 1) - φ K, by omega, f^[φ K] x, hK K le_rfl, ?_⟩
  rw [mem_preimage, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
  exact hK (K + 1) (Nat.le_succ K)

/-- On a compact metric space, if a homeomorphism `f : X ≃ₜ X` has a finite nonwandering set
`nonwanderingSet (⇑f)`, then every point `x : X` belongs to the global stable set `stableSet f z`
of some `z ∈ nonwanderingSet (⇑f)`. -/
theorem exists_mem_nonwanderingSet_and_mem_stableSet_of_finite {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hfin : (nonwanderingSet (⇑f)).Finite) (x : X) :
    ∃ z ∈ nonwanderingSet (⇑f), x ∈ stableSet f z := by
  classical
  let F : Finset X := hfin.toFinset
  have hmem_F : ∀ {q : X}, q ∈ F ↔ q ∈ nonwanderingSet (⇑f) := fun {_} ↦ hfin.mem_toFinset
  have happroach : ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ q ∈ F, dist ((⇑f)^[n] x) q < r := by
    intro r hr
    by_contra! hbad
    choose step hstep_ge hstep_far using hbad
    let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hstep_ge (φ k + 1)
    have hφ_far : ∀ (k : ℕ), ∀ q ∈ F, r ≤ dist ((⇑f)^[φ k] x) q := by
      rintro (_ | k); exacts [hstep_far 0, hstep_far (φ k + 1)]
    obtain ⟨p, -, ψ, hψ_strict, htend⟩ :=
      isCompact_univ.tendsto_subseq fun k : ℕ ↦ mem_univ ((⇑f)^[φ k] x)
    have hpF : p ∈ F :=
      hmem_F.mpr (mem_nonwanderingSet_of_tendsto_subseq (hφ_strict.comp hψ_strict) htend)
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend) r hr
    exact ((hφ_far (ψ J) p hpF).trans_lt (hJ J le_rfl)).false
  let P : Finset (X × X) := (F ×ˢ F).filter fun ab ↦ ab.1 ≠ ab.2
  let sep : ℝ := if hP : P.Nonempty then (P.inf' hP fun ab ↦ dist ab.1 ab.2) / 3 else 1
  have hsep_pos : 0 < sep := by
    dsimp only [sep]; split_ifs with hP
    · have hinf : 0 < P.inf' hP fun ab ↦ dist ab.1 ab.2 :=
        (Finset.lt_inf'_iff hP).mpr fun ab hab ↦ dist_pos.mpr (Finset.mem_filter.mp hab).2
      positivity
    · exact zero_lt_one
  have hF_sep : ∀ {q₁ q₂ : X}, q₁ ∈ F → q₂ ∈ F → dist q₁ q₂ < 2 * sep → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hdist; by_contra hne
    have hmemP : (q₁, q₂) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, hne⟩
    have hP : P.Nonempty := ⟨(q₁, q₂), hmemP⟩
    have hle : (P.inf' hP fun ab ↦ dist ab.1 ab.2) ≤ dist q₁ q₂ := by
      simpa only using Finset.inf'_le (fun ab : X × X ↦ dist ab.1 ab.2) hmemP
    have hsep_eq : sep = (P.inf' hP fun ab ↦ dist ab.1 ab.2) / 3 := dite_eq_left hP
    linarith
  obtain ⟨δ₁, hδ₁_pos, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) sep hsep_pos
  let δ : ℝ := min δ₁ sep
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hsep_pos
  obtain ⟨N₀, hN₀⟩ := happroach δ hδ_pos
  obtain ⟨q₀, hq₀F, hq₀_dist⟩ := hN₀ N₀ le_rfl
  let z : X := (f ^ (-(N₀ : ℤ))) q₀
  have hz_nw : z ∈ nonwanderingSet (⇑f) :=
    (mem_nonwanderingSet_homeomorph_zpow_iff (-(N₀ : ℤ))).mpr (hmem_F.mp hq₀F)
  have hz_N₀ : (⇑f)^[N₀] z = q₀ := by
    rw [← homeomorph_zpow_natCast_eq_iterate]; dsimp only [z]
    rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
  have hlock : ∀ k : ℕ, dist ((⇑f)^[N₀ + k] x) ((⇑f)^[N₀ + k] z) < δ := by
    intro k
    induction k with
    | zero => simpa only [add_zero, hz_N₀] using hq₀_dist
    | succ k ih =>
      have hstep_z : dist ((⇑f)^[N₀ + (k + 1)] x) ((⇑f)^[N₀ + (k + 1)] z) < sep := by
        rw [← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact huc (ih.trans_le (min_le_left _ _))
      obtain ⟨q', hq'F, hq'_dist⟩ := hN₀ (N₀ + (k + 1)) (by omega)
      have hzk_F : (⇑f)^[N₀ + (k + 1)] z ∈ F := by
        rw [hmem_F, ← homeomorph_zpow_natCast_eq_iterate]
        exact (mem_nonwanderingSet_homeomorph_zpow_iff _).mpr hz_nw
      have hzk_eq : (⇑f)^[N₀ + (k + 1)] z = q' := hF_sep hzk_F hq'F (by
        have hq'_sep : dist ((⇑f)^[N₀ + (k + 1)] x) q' < sep :=
          hq'_dist.trans_le (min_le_right _ _)
        linarith [dist_triangle_left ((⇑f)^[N₀ + (k + 1)] z) q' ((⇑f)^[N₀ + (k + 1)] x)])
      rwa [hzk_eq]
  refine ⟨z, hz_nw, ?_⟩
  rw [mem_stableSet_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := happroach (min ε δ) (lt_min hε hδ_pos)
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
    homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate, dist_comm]
  obtain ⟨q', hq'F, hq'_dist⟩ := hN₁ n ((le_max_right N₀ N₁).trans hn)
  have hn_lock : dist ((⇑f)^[n] x) ((⇑f)^[n] z) < δ := by
    simpa only [Nat.add_sub_of_le ((le_max_left N₀ N₁).trans hn)] using hlock (n - N₀)
  have hzn_F : (⇑f)^[n] z ∈ F := by
    rw [hmem_F, ← homeomorph_zpow_natCast_eq_iterate]
    exact (mem_nonwanderingSet_homeomorph_zpow_iff _).mpr hz_nw
  have hzn_eq : (⇑f)^[n] z = q' := hF_sep hzn_F hq'F (by
    have h1 : dist ((⇑f)^[n] x) ((⇑f)^[n] z) < sep := hn_lock.trans_le (min_le_right _ _)
    have h2 : dist ((⇑f)^[n] x) q' < sep :=
      hq'_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [dist_triangle_left ((⇑f)^[n] z) q' ((⇑f)^[n] x)])
  rw [hzn_eq]; exact hq'_dist.trans_le (min_le_left _ _)

end CountablyExpansiveBridges

/-! ### 4. Concrete finite and infinite `HasLShadowing` witnesses -/

section Witnesses

/-- On `ZMod 3` equipped with `Dynamics.zmodDiscreteMetricSpace 3`, the cyclic shift
`Homeomorph.addRight (1 : ZMod 3)` satisfies `Dynamics.HasLShadowing`. -/
theorem hasLShadowing_add_one_zmod_three :
    let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
    HasLShadowing (Homeomorph.addRight (1 : ZMod 3)) :=
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  fun ε hε ↦ by
    let f : ZMod 3 ≃ₜ ZMod 3 := Homeomorph.addRight (1 : ZMod 3)
    let P : Finset (ZMod 3 × ZMod 3) := (Finset.univ ×ˢ Finset.univ).filter fun ab ↦ ab.1 ≠ ab.2
    have hP_ne : P.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by decide⟩⟩
    let δ : ℝ := (P.inf' hP_ne fun ab ↦ dist ab.1 ab.2) / 2
    have hδ_pos : 0 < δ := by
      have hinf : 0 < P.inf' hP_ne fun ab ↦ dist ab.1 ab.2 :=
        (Finset.lt_inf'_iff hP_ne).mpr fun ab hab ↦ dist_pos.mpr (Finset.mem_filter.mp hab).2
      positivity
    have heq_of_le : ∀ {a b : ZMod 3}, dist a b ≤ δ → a = b := fun {a b} hab ↦ by
      by_contra hne
      have hmem : (a, b) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩
      have hle : (P.inf' hP_ne fun p ↦ dist p.1 p.2) ≤ dist a b := by
        simpa only using Finset.inf'_le (fun p : ZMod 3 × ZMod 3 ↦ dist p.1 p.2) hmem
      dsimp only [δ] at hab hδ_pos; linarith
    refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
    have hstep : ∀ k : ℤ, f (ξ k) = ξ (k + 1) := fun k ↦ heq_of_le (hξ.2.1 k)
    have horb : ∀ k : ℤ, ξ k = (f ^ k) (ξ 0) := fun k ↦ by
      cases k with
      | ofNat n =>
        induction n with
        | zero => simp
        | succ n ih =>
          have hn1 : Int.ofNat (n + 1) = 1 + Int.ofNat n := by
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          have hn_step : ξ (Int.ofNat (n + 1)) = f (ξ (Int.ofNat n)) :=
            (hstep (Int.ofNat n)).symm
          rw [hn_step, ih, hn1, homeomorph_zpow_add_apply, zpow_one]
      | negSucc n =>
        induction n with
        | zero =>
          have h0 := hstep (-1); rw [neg_add_cancel] at h0
          change ξ (-1) = (f ^ (-1 : ℤ)) (ξ 0)
          rw [zpow_neg_one, show f⁻¹ = f.symm from rfl]
          exact f.injective (by rw [f.apply_symm_apply, h0])
        | succ n ih =>
          have hprev := hstep (Int.negSucc (n + 1))
          have h1 : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
          rw [h1, ih] at hprev
          have h2 : ξ (Int.negSucc (n + 1)) = f.symm ((f ^ Int.negSucc n) (ξ 0)) :=
            f.injective (by rw [f.apply_symm_apply, hprev])
          rw [h2, show Int.negSucc (n + 1) = (-1 : ℤ) + Int.negSucc n by omega,
            homeomorph_zpow_add_apply, zpow_neg_one]; rfl
    refine ⟨ξ 0, hε, fun k ↦ by rw [horb k, dist_self]; exact hε.le, ?_⟩
    have hzero : (fun k : ℤ ↦ dist ((f ^ k) (ξ 0)) (ξ k)) = fun _ ↦ (0 : ℝ) :=
      funext fun k ↦ by rw [horb k, dist_self]
    rw [hzero]; exact tendsto_const_nhds

section TwoSidedShiftLShadowing

attribute [local instance] twoSidedShiftMetricSpace

private lemma dist_twoSidedShift_le_pow {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {x y : ℤ → A} {N : ℕ}
    (heq : ∀ m : ℕ, m < N → x (intNatEquiv.symm m) = y (intNatEquiv.symm m)) :
    dist x y ≤ (1 / 2 : ℝ) ^ N := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  change dist (φ x) (φ y) ≤ (1 / 2 : ℝ) ^ N
  exact PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr heq)

private lemma apply_eq_of_dist_twoSidedShift_lt {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {x y : ℤ → A} {M : ℕ}
    (hlt : dist x y < (1 / 2 : ℝ) ^ M) {j : ℤ} (hj : intNatEquiv j ≤ M) : x j = y j := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  have hlt' : dist (φ x) (φ y) < (1 / 2 : ℝ) ^ M := hlt
  simpa only [φ, Equiv.symm_apply_apply] using PiNat.apply_eq_of_dist_lt hlt' hj

/-- Over any discrete alphabet `A`, the bilateral full shift `Dynamics.twoSidedShift A` equipped
with `Dynamics.twoSidedShiftMetricSpace A` satisfies `Dynamics.HasLShadowing`. -/
theorem hasLShadowing_twoSidedShift (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    HasLShadowing (twoSidedShift A) := by
  intro ε hε
  let ε' : ℝ := min (ε / 2) (1 / 3)
  obtain ⟨δ', hδ'_pos, hshad⟩ :=
    hasTwoSidedShadowing_twoSidedShift A ε' (lt_min (half_pos hε) (by norm_num))
  let δ : ℝ := min (δ' / 2) (1 / 3)
  refine ⟨δ, lt_min (half_pos hδ'_pos) (by norm_num), fun ξ hξ ↦ ?_⟩
  obtain ⟨z, -, hz_lt⟩ := hshad ξ
    ⟨hδ'_pos, fun k ↦ (hξ.2.1 k).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ'_pos))⟩
  have hz_coord : ∀ k : ℤ, z k = ξ k 0 := fun k ↦ by
    have hlt0 : dist ((twoSidedShift A ^ k) z) (ξ k) < (1 / 2 : ℝ) ^ 0 :=
      (hz_lt k).trans_le ((min_le_right _ _).trans (by norm_num))
    simpa only [twoSidedShift_zpow_apply, zero_add] using
      apply_eq_of_dist_twoSidedShift_lt hlt0 (j := 0) (by simp)
  refine ⟨z, hε, fun k ↦ (hz_lt k).le.trans ((min_le_left _ _).trans (half_le_self hε.le)),
    Metric.tendsto_nhds.mpr fun r hr ↦ ?_⟩
  obtain ⟨N, hN_lt⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < r := exists_pow_lt_of_lt_one hr (by norm_num)
  let M : ℕ := (Finset.range N).sup fun m ↦ (intNatEquiv.symm m).natAbs
  let W : ℕ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).sup intNatEquiv
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventually_comap.mp (Metric.tendsto_nhds.mp hξ.2.2 ((1 / 2 : ℝ) ^ W) (by positivity)))
  have hstep_coord : ∀ (m j : ℤ), K ≤ m.natAbs → |j| ≤ (M : ℤ) → ξ m (j + 1) = ξ (m + 1) j :=
    fun m j hm hj ↦ by
      have hd : dist (twoSidedShift A (ξ m)) (ξ (m + 1)) < (1 / 2 : ℝ) ^ W := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hK m.natAbs hm m rfl
      exact apply_eq_of_dist_twoSidedShift_lt hd
        (Finset.le_sup (f := intNatEquiv) (Finset.mem_Icc.mpr (abs_le.mp hj)))
  have hz_tail : ∀ d : ℕ, d ≤ M → ∀ k : ℤ, K + d ≤ k.natAbs →
      ξ k (d : ℤ) = z (k + (d : ℤ)) ∧ ξ k (-(d : ℤ)) = z (k - (d : ℤ)) := by
    intro d hd
    induction d with
    | zero => intro k _; simp [hz_coord k]
    | succ d ih =>
      intro k hk
      have hd_lt : d < M := Nat.lt_of_succ_le hd
      have habs1 : |(d : ℤ)| ≤ (M : ℤ) := by rw [abs_of_nonneg (Nat.cast_nonneg d)]; omega
      have habs2 : |-((d + 1 : ℕ) : ℤ)| ≤ (M : ℤ) := by
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; omega
      have hback := hstep_coord (k - 1) (-((d + 1 : ℕ) : ℤ)) (by omega) habs2
      rw [show -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) by omega, show k - 1 + 1 = k by omega] at hback
      refine ⟨?_, ?_⟩
      · rw [show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; rfl,
          hstep_coord k (d : ℤ) (by omega) habs1, (ih hd_lt.le (k + 1) (by omega)).1]
        exact congrArg z (by omega)
      · rw [← hback, (ih hd_lt.le (k - 1) (by omega)).2]
        exact congrArg z (by omega)
  rw [eventually_comap]
  filter_upwards [eventually_ge_atTop (K + M)] with a ha k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  refine (dist_twoSidedShift_le_pow fun m hm ↦ ?_).trans_lt hN_lt
  set j : ℤ := intNatEquiv.symm m
  have hj_le : j.natAbs ≤ M :=
    Finset.le_sup (f := fun idx ↦ (intNatEquiv.symm idx).natAbs) (Finset.mem_range.mpr hm)
  rw [twoSidedShift_zpow_apply]
  rcases Int.natAbs_eq j with hj_pos | hj_neg
  · rw [hj_pos, (hz_tail j.natAbs hj_le k (by omega)).1, add_comm]
  · rw [hj_neg, (hz_tail j.natAbs hj_le k (by omega)).2]; exact congrArg z (by omega)

/-- On the infinite compact metric space `ℤ → Bool` equipped with
`Dynamics.twoSidedShiftMetricSpace Bool`, the bilateral full shift `Dynamics.twoSidedShift Bool`
satisfies `Dynamics.HasLShadowing`. -/
theorem hasLShadowing_twoSidedShift_bool :
    HasLShadowing (twoSidedShift Bool) :=
  hasLShadowing_twoSidedShift Bool

end TwoSidedShiftLShadowing

end Witnesses

end Papers.arxiv_2405_17574
