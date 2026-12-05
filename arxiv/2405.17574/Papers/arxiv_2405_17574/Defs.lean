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

public import PaperLib.Dynamics.Topological.GluingOrbit
public import Mathlib.Topology.MetricSpace.Perfect

/-!
# Positive Countable Expansivity, L-Shadowing, and Uncountability of Nonempty Perfect Sets

Shared definitions and foundational lemmas for Section 2 of `arxiv-2405.17574`:
1. **Uncountability of nonempty perfect subsets in complete metric spaces**:
   `Dynamics.not_countable_of_perfect_nonempty` via `Perfect.exists_nat_bool_injection`.
2. **Positive countable expansivity (`\label{def_countably_exp}`)**:
   `Dynamics.IsPositivelyCountablyExpansiveWith` and `Dynamics.IsPositivelyCountablyExpansive`,
   monotonicity in the scale, countability of global stable sets `Dynamics.stableSet`, and iterate
   power preservation `(f ^ k)` (`k ≥ 1`) on compact metric spaces.
3. **The L-shadowing property (`subm_arxiv.tex` lines 353–358 and 775–782)**:
   `Dynamics.IsLPseudoOrbit`, `Dynamics.LShadows`, and `Dynamics.HasLShadowing`.

## Main declarations

- `Dynamics.not_countable_of_perfect_nonempty`: every nonempty perfect set in a complete metric
  space is uncountable.
- `Dynamics.IsPositivelyCountablyExpansiveWith`, `Dynamics.IsPositivelyCountablyExpansive`,
  `Dynamics.IsPositivelyCountablyExpansive.countable_stableSet`,
  `Dynamics.IsPositivelyCountablyExpansive.pow`: positive countable expansivity and global/iterate
  consequences.
- `Dynamics.IsLPseudoOrbit`, `Dynamics.LShadows`, `Dynamics.HasLShadowing`: $(\delta, L)$-pseudo
  orbits, $(\varepsilon, L)$-shadowing, and the L-shadowing property.

## Source correspondence

Corresponds to `subm_arxiv.tex`:
- Definition 2.5: `Papers.arxiv_2405_17574.IsPositivelyCountablyExpansiveWith`,
  `Papers.arxiv_2405_17574.IsPositivelyCountablyExpansive`.
- Lines 353–358 and 775–782 (L-shadowing property): `Papers.arxiv_2405_17574.IsLPseudoOrbit`,
  `Papers.arxiv_2405_17574.LShadows`, `Papers.arxiv_2405_17574.HasLShadowing`.
-/

@[expose] public section

namespace Papers.arxiv_2405_17574

open Dynamics Set Filter Topology

section UncountablePerfect

/-- Every nonempty perfect subset `C` of a complete metric space `X` is uncountable. -/
theorem not_countable_of_perfect_nonempty {X : Type*} [MetricSpace X] [CompleteSpace X]
    {C : Set X} (hC : Perfect C) (hne : C.Nonempty) : ¬ C.Countable := by
  obtain ⟨φ, hrange, _, hinj⟩ := hC.exists_nat_bool_injection hne
  intro hcnt
  have : Countable (Set.range φ) := (hcnt.mono hrange).to_subtype
  have hbool : Countable (ℕ → Bool) :=
    Function.Injective.countable (Set.rangeFactorization_injective.mpr hinj)
  obtain ⟨ψ, hψ⟩ := countable_iff_exists_surjective.mp hbool
  obtain ⟨n, hn⟩ := hψ fun k ↦ !(ψ k k)
  have h := congrFun hn n
  cases hval : ψ n n <;> simp [hval] at h

end UncountablePerfect

section CountablyExpansive

variable {X : Type*} [PseudoMetricSpace X]

/-- A homeomorphism `f : X ≃ₜ X` is positively countably expansive with constant `ε` if `0 < ε`
and every `ε`-local stable set `Dynamics.localStableSet f ε x` is countable. -/
def IsPositivelyCountablyExpansiveWith (f : X ≃ₜ X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x : X, (localStableSet f ε x).Countable

/-- Definitional unfolding of `Dynamics.IsPositivelyCountablyExpansiveWith`. -/
lemma isPositivelyCountablyExpansiveWith_def (f : X ≃ₜ X) (ε : ℝ) :
    IsPositivelyCountablyExpansiveWith f ε =
      (0 < ε ∧ ∀ x : X, (localStableSet f ε x).Countable) := rfl

/-- Characterization of `Dynamics.IsPositivelyCountablyExpansiveWith`. -/
@[simp, grind =]
lemma isPositivelyCountablyExpansiveWith_iff {f : X ≃ₜ X} {ε : ℝ} :
    IsPositivelyCountablyExpansiveWith f ε ↔
      0 < ε ∧ ∀ x : X, (localStableSet f ε x).Countable := Iff.rfl

/-- A homeomorphism `f : X ≃ₜ X` is positively countably expansive if there exists `ε > 0` such
that `Dynamics.localStableSet f ε x` is countable for every `x : X`. -/
def IsPositivelyCountablyExpansive (f : X ≃ₜ X) : Prop :=
  ∃ ε : ℝ, IsPositivelyCountablyExpansiveWith f ε

/-- Definitional unfolding of `Dynamics.IsPositivelyCountablyExpansive`. -/
lemma isPositivelyCountablyExpansive_def (f : X ≃ₜ X) :
    IsPositivelyCountablyExpansive f = ∃ ε : ℝ, IsPositivelyCountablyExpansiveWith f ε := rfl

/-- Characterization of `Dynamics.IsPositivelyCountablyExpansive`. -/
@[simp, grind =]
lemma isPositivelyCountablyExpansive_iff {f : X ≃ₜ X} :
    IsPositivelyCountablyExpansive f ↔ ∃ ε : ℝ, IsPositivelyCountablyExpansiveWith f ε := Iff.rfl

/-- Positivity of the scale in `Dynamics.IsPositivelyCountablyExpansiveWith`. -/
theorem IsPositivelyCountablyExpansiveWith.pos {f : X ≃ₜ X} {ε : ℝ}
    (h : IsPositivelyCountablyExpansiveWith f ε) : 0 < ε := h.1

/-- Bundled existence from a witnessed positive countable expansivity constant. -/
theorem IsPositivelyCountablyExpansiveWith.isPositivelyCountablyExpansive {f : X ≃ₜ X} {ε : ℝ}
    (h : IsPositivelyCountablyExpansiveWith f ε) : IsPositivelyCountablyExpansive f := ⟨ε, h⟩

/-- Downward monotonicity of `Dynamics.IsPositivelyCountablyExpansiveWith` in the positive scale. -/
theorem IsPositivelyCountablyExpansiveWith.mono {f : X ≃ₜ X} {ε₁ ε₂ : ℝ} (hpos : 0 < ε₁)
    (hle : ε₁ ≤ ε₂) (h : IsPositivelyCountablyExpansiveWith f ε₂) :
    IsPositivelyCountablyExpansiveWith f ε₁ := by
  refine ⟨hpos, fun x ↦ (h.2 x).mono ?_⟩
  rw [← forwardLocalStableSet_homeomorph, ← forwardLocalStableSet_homeomorph]
  exact forwardLocalStableSet_mono hle x

/-- Every positively countably expansive homeomorphism has countable global stable sets `W^s(x)`. -/
theorem IsPositivelyCountablyExpansive.countable_stableSet {f : X ≃ₜ X}
    (hf : IsPositivelyCountablyExpansive f) (x : X) : (stableSet f x).Countable := by
  obtain ⟨ε, hε_pos, hcnt⟩ := hf
  have hsub : stableSet f x ⊆
      ⋃ N : ℕ, (⇑(f ^ (N : ℤ))) ⁻¹' localStableSet f ε ((f ^ (N : ℤ)) x) := by
    intro y hy
    rw [mem_stableSet_iff, Metric.tendsto_atTop] at hy
    obtain ⟨N, hN⟩ := hy ε hε_pos
    refine mem_iUnion.mpr ⟨N, ?_⟩
    rw [mem_preimage, ← forwardLocalStableSet_homeomorph, mem_forwardLocalStableSet_iff]
    intro k
    rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate,
      ← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, ← Nat.cast_add, dist_comm]
    have hlt := hN (k + N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
    exact hlt.le
  refine (countable_iUnion fun N ↦ ?_).mono hsub
  exact (hcnt ((f ^ (N : ℤ)) x)).preimage (f ^ (N : ℤ)).injective

/-- On a compact pseudometric space, positive iterate powers `f ^ k` (`1 ≤ k`) inherit positive
countable expansivity from `f`. -/
theorem IsPositivelyCountablyExpansive.pow [CompactSpace X] {f : X ≃ₜ X}
    (hf : IsPositivelyCountablyExpansive f) {k : ℕ} (hk : 1 ≤ k) :
    IsPositivelyCountablyExpansive (f ^ k) := by
  obtain ⟨ε, hε_pos, hcnt⟩ := hf
  have huc : ∀ r < k, ∃ δ > 0, ∀ u v : X, dist u v ≤ δ → dist ((⇑f)^[r] u) ((⇑f)^[r] v) ≤ ε := by
    intro r _
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (f.continuous.iterate r)) ε hε_pos
    exact ⟨δ / 2, half_pos hδ_pos, fun u v huv ↦ (hδ (huv.trans_lt (half_lt_self hδ_pos))).le⟩
  choose δ hδ_pos hδ_le using fun r : Fin k ↦ huc r.1 r.2
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hδ_pos r
  refine ⟨δ₀, hδ₀_pos, fun x ↦ (hcnt x).mono ?_⟩
  rw [← forwardLocalStableSet_homeomorph, ← forwardLocalStableSet_homeomorph]
  intro y hy
  rw [mem_forwardLocalStableSet_iff] at hy ⊢
  intro n
  have hdiv : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  let r : Fin k := ⟨n % k, Nat.mod_lt n hk⟩
  have hbase : dist ((⇑(f ^ k))^[n / k] y) ((⇑(f ^ k))^[n / k] x) ≤ δ r :=
    (hy (n / k)).trans (Finset.inf'_le δ (Finset.mem_univ r))
  have hit : ∀ w : X, (⇑f)^[r.1] ((⇑(f ^ k))^[n / k] w) = (⇑f)^[n] w := fun w ↦ by
    rw [show ⇑(f ^ k) = (⇑f)^[k] by ext z; exact homeomorph_zpow_natCast_eq_iterate f k z,
      ← Function.iterate_mul, ← Function.iterate_add_apply, add_comm, ← hdiv]
  simpa only [hit y, hit x] using hδ_le r _ _ hbase

end CountablyExpansive

section LShadowing

variable {X : Type*} [PseudoMetricSpace X]

/-- A bi-infinite sequence `ξ : ℤ → X` is a `(δ, L)`-pseudo-orbit of `f : X ≃ₜ X` if `0 < δ`,
`dist (f (ξ k)) (ξ (k + 1)) ≤ δ` for all `k : ℤ`, and `dist (f (ξ k)) (ξ (k + 1)) → 0` as
`|k| → ∞`. -/
def IsLPseudoOrbit (f : X ≃ₜ X) (δ : ℝ) (ξ : ℤ → X) : Prop :=
  0 < δ ∧ (∀ k : ℤ, dist (f (ξ k)) (ξ (k + 1)) ≤ δ) ∧
    Tendsto (fun k : ℤ ↦ dist (f (ξ k)) (ξ (k + 1))) (comap Int.natAbs atTop) (𝓝 0)

/-- Definitional unfolding of `Dynamics.IsLPseudoOrbit`. -/
lemma isLPseudoOrbit_def (f : X ≃ₜ X) (δ : ℝ) (ξ : ℤ → X) :
    IsLPseudoOrbit f δ ξ = (0 < δ ∧ (∀ k : ℤ, dist (f (ξ k)) (ξ (k + 1)) ≤ δ) ∧
      Tendsto (fun k : ℤ ↦ dist (f (ξ k)) (ξ (k + 1))) (comap Int.natAbs atTop) (𝓝 0)) := rfl

/-- Characterization of `Dynamics.IsLPseudoOrbit`. -/
@[simp, grind =]
lemma isLPseudoOrbit_iff {f : X ≃ₜ X} {δ : ℝ} {ξ : ℤ → X} :
    IsLPseudoOrbit f δ ξ ↔ 0 < δ ∧ (∀ k : ℤ, dist (f (ξ k)) (ξ (k + 1)) ≤ δ) ∧
      Tendsto (fun k : ℤ ↦ dist (f (ξ k)) (ξ (k + 1))) (comap Int.natAbs atTop) (𝓝 0) := Iff.rfl

/-- A point `z : X` `(ε, L)`-shadows `ξ : ℤ → X` under `f : X ≃ₜ X` if `0 < ε`,
`dist ((f ^ k) z) (ξ k) ≤ ε` for all `k : ℤ`, and `dist ((f ^ k) z) (ξ k) → 0` as `|k| → ∞`. -/
def LShadows (f : X ≃ₜ X) (ε : ℝ) (z : X) (ξ : ℤ → X) : Prop :=
  0 < ε ∧ (∀ k : ℤ, dist ((f ^ k) z) (ξ k) ≤ ε) ∧
    Tendsto (fun k : ℤ ↦ dist ((f ^ k) z) (ξ k)) (comap Int.natAbs atTop) (𝓝 0)

/-- Definitional unfolding of `Dynamics.LShadows`. -/
lemma lShadows_def (f : X ≃ₜ X) (ε : ℝ) (z : X) (ξ : ℤ → X) :
    LShadows f ε z ξ = (0 < ε ∧ (∀ k : ℤ, dist ((f ^ k) z) (ξ k) ≤ ε) ∧
      Tendsto (fun k : ℤ ↦ dist ((f ^ k) z) (ξ k)) (comap Int.natAbs atTop) (𝓝 0)) := rfl

/-- Characterization of `Dynamics.LShadows`. -/
@[simp, grind =]
lemma lShadows_iff {f : X ≃ₜ X} {ε : ℝ} {z : X} {ξ : ℤ → X} :
    LShadows f ε z ξ ↔ 0 < ε ∧ (∀ k : ℤ, dist ((f ^ k) z) (ξ k) ≤ ε) ∧
      Tendsto (fun k : ℤ ↦ dist ((f ^ k) z) (ξ k)) (comap Int.natAbs atTop) (𝓝 0) := Iff.rfl

/-- A homeomorphism `f : X ≃ₜ X` satisfies the L-shadowing property if for every `ε > 0` there
exists `δ > 0` such that every `(δ, L)`-pseudo-orbit of `f` is `(ε, L)`-shadowed by some `z : X`. -/
def HasLShadowing (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsLPseudoOrbit f δ ξ → ∃ z : X, LShadows f ε z ξ

/-- Definitional unfolding of `Dynamics.HasLShadowing`. -/
lemma hasLShadowing_def (f : X ≃ₜ X) :
    HasLShadowing f =
      (∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsLPseudoOrbit f δ ξ → ∃ z : X, LShadows f ε z ξ) := rfl

/-- Characterization of `Dynamics.HasLShadowing`. -/
@[simp, grind =]
lemma hasLShadowing_iff {f : X ≃ₜ X} :
    HasLShadowing f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → X, IsLPseudoOrbit f δ ξ → ∃ z : X, LShadows f ε z ξ := Iff.rfl

end LShadowing

end Papers.arxiv_2405_17574
