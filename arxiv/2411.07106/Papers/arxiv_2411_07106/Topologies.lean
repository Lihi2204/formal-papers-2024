module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07106.Defs
public import PaperLib.Topology.MetricSpace.SequenceDistance

/-!
# Execution View Distances and Uniform/Non-Uniform Topologies

Point-set topological structures on admissible executions of a `SystemModel`:
the $p$-view distance `viewDist` (`eq:Pviewpseudometric`, `lem:Pseudometricproperties` with
sharp obedience characterization `viewDist_self_eq_zero_iff`), the uniform minimum distance
`unifDist` (`eq:dunif`) and `unifTopology`, the non-uniform minimum distance `nonunifDist`
(`eq:dnonunif`) and `nonunifTopology`, together with convergence transfer lemmas for zero-distance
limit pairs (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Function Set
open scoped Topology

lemma exists_inv_two_pow_lt {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, (2 : ℝ) ^ (-(N : ℤ)) < r := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N, lt_of_le_of_lt ?_ hN⟩
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N)))

lemma tendsto_weakMetricTopology_of_lt_inv_two_pow {X : Type*} {d : X → X → ℝ}
    {u : ℕ → X} {x : X} (hlim : ∀ k : ℕ, d x (u k) < (2 : ℝ) ^ (-(k : ℤ))) :
    Filter.Tendsto u Filter.atTop (@nhds X (Metric.weakMetricTopology d) x) := by
  rw [@tendsto_nhds X (Metric.weakMetricTopology d)]
  intro U hU hxU
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hU) x hxU
  obtain ⟨K, hK⟩ := exists_inv_two_pow_lt hr
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ hball ?_⟩
  rw [QuasiUniformity.mem_forwardOpenBall]
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(K : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact (hlim k).trans (hpow.trans_lt hK)

namespace SystemModel

/-! ### $p$-View Distance Function -/

section ViewDistance

variable {P C V : Type*} (M : SystemModel P C V)

/-- Configuration-level $p$-view distance $d_p(C_1, C_2)$: `0` when `C_1 ~_p C_2` and
`p ∈ M.ob C_1 ∩ M.ob C_2`, and `1` otherwise. -/
noncomputable def configViewDist (p : P) (C₁ C₂ : C) : ℝ := by
  classical exact if M.indist p C₁ C₂ ∧ p ∈ M.ob C₁ ∧ p ∈ M.ob C₂ then 0 else 1

/-- Definitional unfolding of `configViewDist`. -/
theorem configViewDist_def (p : P) :
    M.configViewDist p = fun C₁ C₂ ↦ by
      classical exact if M.indist p C₁ C₂ ∧ p ∈ M.ob C₁ ∧ p ∈ M.ob C₂ then 0 else 1 := by rfl

/-- Pointwise evaluation of `configViewDist`. -/
theorem configViewDist_apply (p : P) (C₁ C₂ : C) :
    M.configViewDist p C₁ C₂ = by
      classical exact if M.indist p C₁ C₂ ∧ p ∈ M.ob C₁ ∧ p ∈ M.ob C₂ then 0 else 1 := by rfl

/-- Nonnegativity of `configViewDist`. -/
theorem configViewDist_nonneg (p : P) (C₁ C₂ : C) : 0 ≤ M.configViewDist p C₁ C₂ := by
  classical rw [configViewDist_apply]; split_ifs <;> norm_num

/-- Upper bound `configViewDist ≤ 1`. -/
theorem configViewDist_le_one (p : P) (C₁ C₂ : C) : M.configViewDist p C₁ C₂ ≤ 1 := by
  classical rw [configViewDist_apply]; split_ifs <;> norm_num

/-- Symmetry of `configViewDist`. -/
theorem configViewDist_symm (p : P) (C₁ C₂ : C) :
    M.configViewDist p C₁ C₂ = M.configViewDist p C₂ C₁ := by
  classical
  simp only [configViewDist_apply]
  have heqv : (M.indist p C₁ C₂ ∧ p ∈ M.ob C₁ ∧ p ∈ M.ob C₂) ↔
      (M.indist p C₂ C₁ ∧ p ∈ M.ob C₂ ∧ p ∈ M.ob C₁) :=
    ⟨fun ⟨h, h₁, h₂⟩ ↦ ⟨M.indist_symm h, h₂, h₁⟩, fun ⟨h, h₁, h₂⟩ ↦ ⟨M.indist_symm h, h₂, h₁⟩⟩
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ (heqv.mp h₁))
  · exact False.elim (h₁ (heqv.mpr h₂))
  · rfl

/-- `configViewDist p C₁ C₂ = 0` iff `C₁ ~_p C₂` and `p ∈ M.ob C₁ ∩ M.ob C₂`. -/
@[simp, grind =]
theorem configViewDist_eq_zero_iff (p : P) (C₁ C₂ : C) :
    M.configViewDist p C₁ C₂ = 0 ↔ M.indist p C₁ C₂ ∧ p ∈ M.ob C₁ ∧ p ∈ M.ob C₂ := by
  classical rw [configViewDist_apply]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ by norm_num at h1, fun h' ↦ False.elim (h h')⟩

/-- Strict positivity characterization of `configViewDist`. -/
@[simp, grind =]
theorem configViewDist_pos_iff (p : P) (C₁ C₂ : C) :
    0 < M.configViewDist p C₁ C₂ ↔ ¬ (M.indist p C₁ C₂ ∧ p ∈ M.ob C₁ ∧ p ∈ M.ob C₂) := by
  classical rw [configViewDist_apply]; split_ifs with h
  · exact ⟨fun h0 ↦ by norm_num at h0, fun h' ↦ False.elim (h' h)⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ zero_lt_one⟩

/-- `configViewDist` only takes values `0` or `1`. -/
theorem configViewDist_eq_zero_or_one (p : P) (C₁ C₂ : C) :
    M.configViewDist p C₁ C₂ = 0 ∨ M.configViewDist p C₁ C₂ = 1 := by
  classical rw [configViewDist_apply]; split_ifs <;> simp

/-- `configViewDist p C' C' = 0` whenever `p ∈ M.ob C'`. -/
theorem configViewDist_self_eq_zero {p : P} {C' : C} (hp : p ∈ M.ob C') :
    M.configViewDist p C' C' = 0 :=
  (M.configViewDist_eq_zero_iff p C' C').mpr ⟨M.indist_refl p C', hp, hp⟩

/-- Transitivity of zero configuration distance. -/
theorem configViewDist_zero_trans {p : P} {C₁ C₂ C₃ : C}
    (h₁₂ : M.configViewDist p C₁ C₂ = 0) (h₂₃ : M.configViewDist p C₂ C₃ = 0) :
    M.configViewDist p C₁ C₃ = 0 := by
  rw [configViewDist_eq_zero_iff] at h₁₂ h₂₃ ⊢
  exact ⟨M.indist_trans h₁₂.1 h₂₃.1, h₁₂.2.1, h₂₃.2.2⟩

/-- Execution-level $p$-view distance `d_p(γ, δ)` extending `configViewDist p` via
`Metric.sequenceMinDist`. -/
noncomputable def viewDist (p : P) (γ δ : ℕ → C) : ℝ :=
  Metric.sequenceMinDist (M.configViewDist p) γ δ

/-- Definitional unfolding of `viewDist`. -/
theorem viewDist_def (p : P) :
    M.viewDist p = Metric.sequenceMinDist (M.configViewDist p) := by rfl

/-- Pointwise evaluation of `viewDist`. -/
theorem viewDist_apply (p : P) (γ δ : ℕ → C) :
    M.viewDist p γ δ = Metric.sequenceMinDist (M.configViewDist p) γ δ := by rfl

/-- Nonnegativity of `viewDist`. -/
theorem viewDist_nonneg (p : P) (γ δ : ℕ → C) : 0 ≤ M.viewDist p γ δ :=
  Metric.sequenceMinDist_nonneg

/-- Upper bound `viewDist ≤ 1`. -/
theorem viewDist_le_one (p : P) (γ δ : ℕ → C) : M.viewDist p γ δ ≤ 1 :=
  Metric.sequenceMinDist_le_one _ γ δ

/-- Symmetry of `viewDist`. -/
theorem viewDist_symm (p : P) (γ δ : ℕ → C) : M.viewDist p γ δ = M.viewDist p δ γ :=
  Metric.sequenceMinDist_symm (M.configViewDist_symm p) γ δ

/-- Ultrametric inequality for `viewDist`. -/
theorem viewDist_ultrametric (p : P) (β γ δ : ℕ → C) :
    M.viewDist p β δ ≤ max (M.viewDist p β γ) (M.viewDist p γ δ) :=
  Metric.sequenceMinDist_ultrametric_of_zero_trans
    (M.configViewDist_nonneg p) (fun _ _ _ ↦ M.configViewDist_zero_trans) β γ δ

/-- Triangle inequality for `viewDist`. -/
theorem viewDist_triangle (p : P) (β γ δ : ℕ → C) :
    M.viewDist p β δ ≤ M.viewDist p β γ + M.viewDist p γ δ :=
  Metric.sequenceMinDist_triangle_of_zero_trans
    (M.configViewDist_nonneg p) (fun _ _ _ ↦ M.configViewDist_zero_trans) β γ δ

/-- Dyadic ball characterization for `viewDist`. -/
theorem viewDist_lt_inv_two_pow_iff (p : P) (γ δ : ℕ → C) (k : ℕ) :
    M.viewDist p γ δ < (2 : ℝ) ^ (-(k : ℤ)) ↔
      ∀ t ≤ k, M.indist p (γ t) (δ t) ∧ p ∈ M.ob (γ t) ∧ p ∈ M.ob (δ t) := by
  rw [viewDist_apply, Metric.sequenceMinDist_lt_inv_two_pow_iff]
  refine forall₂_congr fun t _ ↦ ⟨fun h ↦ (M.configViewDist_eq_zero_iff p (γ t) (δ t)).mp
    (le_antisymm h (M.configViewDist_nonneg p (γ t) (δ t))),
    fun h ↦ ((M.configViewDist_eq_zero_iff p (γ t) (δ t)).mpr h).le⟩

/-- Zero characterization for `viewDist`. -/
@[simp, grind =]
theorem viewDist_eq_zero_iff (p : P) (γ δ : ℕ → C) :
    M.viewDist p γ δ = 0 ↔
      ∀ t : ℕ, M.indist p (γ t) (δ t) ∧ p ∈ M.ob (γ t) ∧ p ∈ M.ob (δ t) := by
  rw [viewDist_apply, Metric.sequenceMinDist_eq_zero_iff]
  refine forall_congr' fun t ↦ ⟨fun h ↦ (M.configViewDist_eq_zero_iff p (γ t) (δ t)).mp
    (le_antisymm h (M.configViewDist_nonneg p (γ t) (δ t))),
    fun h ↦ ((M.configViewDist_eq_zero_iff p (γ t) (δ t)).mpr h).le⟩

/-- Zero `viewDist p γ δ` in terms of everywhere indistinguishability and `obExec`. -/
theorem viewDist_eq_zero_iff_obExec (p : P) (γ δ : ℕ → C) :
    M.viewDist p γ δ = 0 ↔
      (∀ t : ℕ, M.indist p (γ t) (δ t)) ∧ p ∈ M.obExec γ ∧ p ∈ M.obExec δ := by
  rw [viewDist_eq_zero_iff, mem_obExec_iff, mem_obExec_iff]
  exact ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2.1, fun t ↦ (h t).2.2⟩,
    fun ⟨h₁, h₂, h₃⟩ t ↦ ⟨h₁ t, h₂ t, h₃ t⟩⟩

/-- Sharp diagonal characterization of `viewDist`: `M.viewDist p γ γ = 0` iff `p ∈ M.obExec γ`. -/
theorem viewDist_self_eq_zero_iff (p : P) (γ : ℕ → C) :
    M.viewDist p γ γ = 0 ↔ p ∈ M.obExec γ := by
  rw [viewDist_eq_zero_iff_obExec]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨fun t ↦ M.indist_refl p (γ t), h, h⟩⟩

/-- Diagonal vanishing of `viewDist` when `p` is obedient throughout `γ`. -/
theorem viewDist_self_eq_zero {p : P} {γ : ℕ → C} (hp : p ∈ M.obExec γ) :
    M.viewDist p γ γ = 0 :=
  (M.viewDist_self_eq_zero_iff p γ).mpr hp

/-- Lower bound on `viewDist` when `p` is not obedient at round `t`. -/
theorem inv_two_pow_le_viewDist_self_of_not_ob {p : P} {γ : ℕ → C} {t : ℕ}
    (hp : p ∉ M.ob (γ t)) : (2 : ℝ) ^ (-(t : ℤ)) ≤ M.viewDist p γ γ := by
  refine Metric.inv_two_pow_le_sequenceMinDist_of_pos ?_
  rw [configViewDist_pos_iff]
  exact fun h ↦ hp h.2.1

/-- When `p` is obedient throughout every admissible execution, `viewDist p` is a genuine
pseudometric on `M.admissible`. -/
theorem isPseudometric_admissibleViewDist_of_ob {p : P}
    (hob : ∀ γ ∈ M.admissible, p ∈ M.obExec γ) :
    QuasiUniformity.IsPseudometric (fun γ δ : M.admissible ↦ M.viewDist p γ.1 δ.1) :=
  ⟨⟨⟨fun γ δ ↦ M.viewDist_nonneg p γ.1 δ.1, fun γ ↦ M.viewDist_self_eq_zero (hob γ.1 γ.2)⟩,
    fun β γ δ ↦ M.viewDist_triangle p β.1 γ.1 δ.1⟩, fun γ δ ↦ M.viewDist_symm p γ.1 δ.1⟩

end ViewDistance

/-! ### Uniform and Non-Uniform Minimum Distances and Topologies -/

section MinTopologies

variable {P C V : Type*} (M : SystemModel P C V)

/-- Uniform minimum distance `dunif(γ, δ) = min_{p ∈ P} d_p(γ, δ)`. -/
noncomputable def unifDist (γ δ : ℕ → C) : ℝ :=
  sInf (Set.range fun p : P ↦ M.viewDist p γ δ)

/-- Definitional unfolding of `unifDist`. -/
theorem unifDist_def :
    M.unifDist = fun γ δ ↦ sInf (Set.range fun p : P ↦ M.viewDist p γ δ) := by rfl

/-- Pointwise evaluation of `unifDist`. -/
theorem unifDist_apply (γ δ : ℕ → C) :
    M.unifDist γ δ = sInf (Set.range fun p : P ↦ M.viewDist p γ δ) := by rfl

/-- Nonnegativity of `unifDist`. -/
theorem unifDist_nonneg (γ δ : ℕ → C) : 0 ≤ M.unifDist γ δ := by
  rw [unifDist_apply]; exact Real.sInf_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ M.viewDist_nonneg p γ δ

/-- `unifDist` is bounded above by each `viewDist p`. -/
theorem unifDist_le_viewDist (p : P) (γ δ : ℕ → C) :
    M.unifDist γ δ ≤ M.viewDist p γ δ := by
  rw [unifDist_apply]
  exact csInf_le ⟨0, fun _ ⟨q, hq⟩ ↦ hq ▸ M.viewDist_nonneg q γ δ⟩ ⟨p, rfl⟩

/-- The minimum in `unifDist` is attained by some process `p : P`. -/
theorem exists_viewDist_eq_unifDist [Finite P] [Nonempty P] (γ δ : ℕ → C) :
    ∃ p : P, M.viewDist p γ δ = M.unifDist γ δ :=
  (Set.range_nonempty (fun p : P ↦ M.viewDist p γ δ)).csInf_mem (Set.finite_range _)

/-- Strict upper-bound characterization of `unifDist`. -/
theorem unifDist_lt_iff [Finite P] [Nonempty P] {γ δ : ℕ → C} {r : ℝ} :
    M.unifDist γ δ < r ↔ ∃ p : P, M.viewDist p γ δ < r := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (M.unifDist_le_viewDist p γ δ).trans_lt hp⟩
  obtain ⟨p, hp⟩ := M.exists_viewDist_eq_unifDist γ δ
  exact ⟨p, hp.symm ▸ h⟩

/-- Lower-bound characterization of `unifDist`. -/
theorem le_unifDist_iff [Nonempty P] {γ δ : ℕ → C} {r : ℝ} :
    r ≤ M.unifDist γ δ ↔ ∀ p : P, r ≤ M.viewDist p γ δ := by
  have hbdd : BddBelow (Set.range fun q : P ↦ M.viewDist q γ δ) :=
    ⟨0, fun _ ⟨q, hq⟩ ↦ hq ▸ M.viewDist_nonneg q γ δ⟩
  rw [unifDist_apply, le_csInf_iff hbdd (Set.range_nonempty _)]
  exact ⟨fun h p ↦ h _ ⟨p, rfl⟩, fun h _ ⟨p, hp⟩ ↦ hp ▸ h p⟩

/-- Symmetry of `unifDist`. -/
theorem unifDist_symm (γ δ : ℕ → C) :
    M.unifDist γ δ = M.unifDist δ γ := by
  simp only [unifDist_apply]; congr 1; ext r; simp only [Set.mem_range]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, (M.viewDist_symm p δ γ).trans hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, (M.viewDist_symm p γ δ).trans hp⟩⟩

/-- Upper bound `unifDist ≤ 1`. -/
theorem unifDist_le_one [Nonempty P] (γ δ : ℕ → C) : M.unifDist γ δ ≤ 1 :=
  (M.unifDist_le_viewDist (Classical.arbitrary P) γ δ).trans
    (M.viewDist_le_one (Classical.arbitrary P) γ δ)

/-- Self-distance vanishes for `unifDist` on every admissible execution. -/
theorem unifDist_self {γ : ℕ → C} (hγ : γ ∈ M.admissible) :
    M.unifDist γ γ = 0 := by
  obtain ⟨p, hp⟩ := M.nonempty_obExec hγ
  exact le_antisymm ((M.unifDist_le_viewDist p γ γ).trans_eq (M.viewDist_self_eq_zero hp))
    (M.unifDist_nonneg γ γ)

/-- `unifDist` defines a symmetric premetric on `M.admissible`. -/
theorem isSymmetricPremetric_unifDist :
    QuasiUniformity.IsSymmetricPremetric (fun γ δ : M.admissible ↦ M.unifDist γ.1 δ.1) :=
  ⟨⟨fun γ δ ↦ M.unifDist_nonneg γ.1 δ.1, fun γ ↦ M.unifDist_self γ.2⟩,
    fun γ δ ↦ M.unifDist_symm γ.1 δ.1⟩

/-- The uniform topology on the set `M.admissible` of admissible executions, induced by
`unifDist`. -/
@[instance_reducible]
noncomputable def unifTopology : TopologicalSpace M.admissible :=
  Metric.weakMetricTopology (fun γ δ ↦ M.unifDist γ.1 δ.1)

/-- Definitional unfolding of `unifTopology`. -/
theorem unifTopology_def :
    M.unifTopology = Metric.weakMetricTopology (fun γ δ ↦ M.unifDist γ.1 δ.1) := by rfl

/-- Non-uniform minimum distance `dnonunif(γ, δ)`: the minimum of `d_p(γ, δ)` over
`p ∈ M.obExec γ ∩ M.obExec δ`, or `1` when that intersection is empty. -/
noncomputable def nonunifDist (γ δ : ℕ → C) : ℝ := by
  classical
  exact if (M.obExec γ ∩ M.obExec δ).Nonempty then
    sInf ((fun p ↦ M.viewDist p γ δ) '' (M.obExec γ ∩ M.obExec δ)) else 1

/-- Definitional unfolding of `nonunifDist`. -/
theorem nonunifDist_def :
    M.nonunifDist = fun γ δ ↦ by
      classical
      exact if (M.obExec γ ∩ M.obExec δ).Nonempty then
        sInf ((fun p ↦ M.viewDist p γ δ) '' (M.obExec γ ∩ M.obExec δ)) else 1 := by rfl

/-- Pointwise evaluation of `nonunifDist`. -/
theorem nonunifDist_apply (γ δ : ℕ → C) :
    M.nonunifDist γ δ = by
      classical
      exact if (M.obExec γ ∩ M.obExec δ).Nonempty then
        sInf ((fun p ↦ M.viewDist p γ δ) '' (M.obExec γ ∩ M.obExec δ)) else 1 := by rfl

/-- Nonnegativity of `nonunifDist`. -/
theorem nonunifDist_nonneg (γ δ : ℕ → C) : 0 ≤ M.nonunifDist γ δ := by
  classical rw [nonunifDist_apply]; split_ifs
  · exact Real.sInf_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸ M.viewDist_nonneg p γ δ
  · exact zero_le_one

/-- Upper bound `nonunifDist ≤ 1`. -/
theorem nonunifDist_le_one (γ δ : ℕ → C) : M.nonunifDist γ δ ≤ 1 := by
  classical rw [nonunifDist_apply]; split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have hbdd : BddBelow ((fun q ↦ M.viewDist q γ δ) '' (M.obExec γ ∩ M.obExec δ)) :=
      ⟨0, fun _ ⟨q, _, hq⟩ ↦ hq ▸ M.viewDist_nonneg q γ δ⟩
    exact (csInf_le hbdd ⟨p, hp, rfl⟩).trans (M.viewDist_le_one p γ δ)
  · exact le_rfl

/-- Symmetry of `nonunifDist`. -/
theorem nonunifDist_symm (γ δ : ℕ → C) : M.nonunifDist γ δ = M.nonunifDist δ γ := by
  classical
  simp only [nonunifDist_apply]
  have hint : M.obExec γ ∩ M.obExec δ = M.obExec δ ∩ M.obExec γ := Set.inter_comm _ _
  have him : ((fun p ↦ M.viewDist p γ δ) '' (M.obExec γ ∩ M.obExec δ)) =
      ((fun p ↦ M.viewDist p δ γ) '' (M.obExec δ ∩ M.obExec γ)) := by
    rw [hint]; ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, (M.viewDist_symm p δ γ).trans h⟩,
      fun ⟨p, hp, h⟩ ↦ ⟨p, hp, (M.viewDist_symm p γ δ).trans h⟩⟩
  split_ifs with h₁ h₂ h₂
  · rw [him]
  · exact False.elim (h₂ (hint ▸ h₁))
  · exact False.elim (h₁ (hint ▸ h₂))
  · rfl

/-- Self-distance vanishes for `nonunifDist` on every admissible execution. -/
theorem nonunifDist_self_eq_zero {γ : ℕ → C} (hγ : γ ∈ M.admissible) :
    M.nonunifDist γ γ = 0 := by
  classical
  obtain ⟨p, hp⟩ := M.nonempty_obExec hγ
  refine le_antisymm ?_ (M.nonunifDist_nonneg γ γ)
  rw [nonunifDist_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨p, hp, hp⟩)]
  have hbdd : BddBelow ((fun q ↦ M.viewDist q γ γ) '' (M.obExec γ ∩ M.obExec γ)) :=
    ⟨0, fun _ ⟨q, _, hq⟩ ↦ hq ▸ M.viewDist_nonneg q γ γ⟩
  exact (csInf_le hbdd ⟨p, ⟨hp, hp⟩, rfl⟩).trans_eq (M.viewDist_self_eq_zero hp)

/-- `nonunifDist` is bounded above by `viewDist p` for any `p ∈ M.obExec γ ∩ M.obExec δ`. -/
theorem nonunifDist_le_viewDist {p : P} {γ δ : ℕ → C} (hp : p ∈ M.obExec γ ∩ M.obExec δ) :
    M.nonunifDist γ δ ≤ M.viewDist p γ δ := by
  classical
  rw [nonunifDist_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨p, hp⟩)]
  have hbdd : BddBelow ((fun q ↦ M.viewDist q γ δ) '' (M.obExec γ ∩ M.obExec δ)) :=
    ⟨0, fun _ ⟨q, _, hq⟩ ↦ hq ▸ M.viewDist_nonneg q γ δ⟩
  exact csInf_le hbdd ⟨p, hp, rfl⟩

/-- When `P` is finite and `M.obExec γ ∩ M.obExec δ` is nonempty, `nonunifDist` attains its
minimum at some `p ∈ M.obExec γ ∩ M.obExec δ`. -/
theorem exists_viewDist_eq_nonunifDist [Finite P] {γ δ : ℕ → C}
    (h : (M.obExec γ ∩ M.obExec δ).Nonempty) :
    ∃ p ∈ M.obExec γ ∩ M.obExec δ, M.viewDist p γ δ = M.nonunifDist γ δ := by
  classical
  rw [nonunifDist_apply, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]
  exact (h.image _).csInf_mem ((Set.toFinite _).image _)

/-- Strict upper-bound characterization of `nonunifDist` for `r ≤ 1`. -/
theorem nonunifDist_lt_iff [Finite P] {γ δ : ℕ → C} {r : ℝ} (hr : r ≤ 1) :
    M.nonunifDist γ δ < r ↔ ∃ p ∈ M.obExec γ ∩ M.obExec δ, M.viewDist p γ δ < r := by
  classical
  refine ⟨fun hlt ↦ ?_, fun ⟨p, hp, hlt⟩ ↦ (M.nonunifDist_le_viewDist hp).trans_lt hlt⟩
  by_cases hne : (M.obExec γ ∩ M.obExec δ).Nonempty
  · obtain ⟨p, hp, heq⟩ := M.exists_viewDist_eq_nonunifDist hne
    exact ⟨p, hp, heq.symm ▸ hlt⟩
  · rw [nonunifDist_apply, ite_eq_right_iff.mpr fun h' ↦ False.elim (hne h')] at hlt
    linarith

/-- Lower-bound characterization of `nonunifDist` for `r ≤ 1`. -/
theorem le_nonunifDist_iff {γ δ : ℕ → C} {r : ℝ} (hr : r ≤ 1) :
    r ≤ M.nonunifDist γ δ ↔ ∀ p ∈ M.obExec γ ∩ M.obExec δ, r ≤ M.viewDist p γ δ := by
  classical
  rw [nonunifDist_apply]
  split_ifs with hne
  · have hbdd : BddBelow ((fun q ↦ M.viewDist q γ δ) '' (M.obExec γ ∩ M.obExec δ)) :=
      ⟨0, fun _ ⟨q, _, hq⟩ ↦ hq ▸ M.viewDist_nonneg q γ δ⟩
    rw [le_csInf_iff hbdd (hne.image _)]
    exact ⟨fun h p hp ↦ h _ ⟨p, hp, rfl⟩, fun h _ ⟨p, hp, heq⟩ ↦ heq ▸ h p hp⟩
  · exact ⟨fun _ p hp ↦ False.elim (hne ⟨p, hp⟩), fun _ ↦ hr⟩

/-- `unifDist` is always bounded above by `nonunifDist`. -/
theorem unifDist_le_nonunifDist [Nonempty P] (γ δ : ℕ → C) :
    M.unifDist γ δ ≤ M.nonunifDist γ δ := by
  classical
  rw [nonunifDist_apply]
  split_ifs with hne
  · exact le_csInf (hne.image _) fun _ ⟨p, _, hp⟩ ↦ hp ▸ M.unifDist_le_viewDist p γ δ
  · exact M.unifDist_le_one γ δ

/-- `nonunifDist` defines a symmetric premetric on `M.admissible`. -/
theorem isSymmetricPremetric_nonunifDist :
    QuasiUniformity.IsSymmetricPremetric (fun γ δ : M.admissible ↦ M.nonunifDist γ.1 δ.1) :=
  ⟨⟨fun γ δ ↦ M.nonunifDist_nonneg γ.1 δ.1, fun γ ↦ M.nonunifDist_self_eq_zero γ.2⟩,
    fun γ δ ↦ M.nonunifDist_symm γ.1 δ.1⟩

/-- The non-uniform topology on the set `M.admissible` of admissible executions, induced by
`nonunifDist`. -/
@[instance_reducible]
noncomputable def nonunifTopology : TopologicalSpace M.admissible :=
  Metric.weakMetricTopology (fun γ δ ↦ M.nonunifDist γ.1 δ.1)

/-- Definitional unfolding of `nonunifTopology`. -/
theorem nonunifTopology_def :
    M.nonunifTopology = Metric.weakMetricTopology (fun γ δ ↦ M.nonunifDist γ.1 δ.1) := by rfl

/-- The non-uniform topology is finer than the uniform topology on `M.admissible`. -/
theorem nonunifTopology_le_unifTopology [Nonempty P] :
    M.nonunifTopology ≤ M.unifTopology := by
  intro U hU
  rw [nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]
  rw [unifTopology_def, Metric.isOpen_weakMetricTopology_iff] at hU
  intro γ hγ
  obtain ⟨r, hr, hball⟩ := hU γ hγ
  exact ⟨r, hr, fun δ hδ ↦ hball (lt_of_le_of_lt (M.unifDist_le_nonunifDist γ.1 δ.1) hδ)⟩

private lemma isOpen_forwardOpenBall_viewDist (p : P) (x : ℕ → C) (r : ℝ) :
    @IsOpen (ℕ → C) (Metric.weakMetricTopology (M.viewDist p))
      (QuasiUniformity.forwardOpenBall (M.viewDist p) x r) := by
  rw [Metric.isOpen_weakMetricTopology_iff]
  intro z hz
  have hlt : M.viewDist p x z < r := QuasiUniformity.mem_forwardOpenBall.mp hz
  refine ⟨r - M.viewDist p x z, sub_pos.mpr hlt, fun y hy ↦ ?_⟩
  rw [QuasiUniformity.mem_forwardOpenBall] at hy ⊢
  exact (M.viewDist_triangle p x z y).trans_lt (by linarith)

/-- In the $p$-view pseudometric topology, if `viewDist p ρ ρ' = 0` and `β k → ρ'`, then
`β k → ρ`. -/
theorem tendsto_viewDist_of_viewDist_eq_zero {p : P} {ρ ρ' : ℕ → C} {β : ℕ → ℕ → C}
    (h0 : M.viewDist p ρ ρ' = 0)
    (hlim : Filter.Tendsto β Filter.atTop
      (@nhds (ℕ → C) (Metric.weakMetricTopology (M.viewDist p)) ρ')) :
    Filter.Tendsto β Filter.atTop
      (@nhds (ℕ → C) (Metric.weakMetricTopology (M.viewDist p)) ρ) := by
  have hpρ' : p ∈ M.obExec ρ' := ((M.viewDist_eq_zero_iff_obExec p ρ ρ').mp h0).2.2
  rw [@tendsto_nhds (ℕ → C) (Metric.weakMetricTopology (M.viewDist p))] at hlim ⊢
  intro U hU hρU
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hU) ρ hρU
  have hρ'B : ρ' ∈ QuasiUniformity.forwardOpenBall (M.viewDist p) ρ' r := by
    rw [QuasiUniformity.mem_forwardOpenBall, M.viewDist_self_eq_zero hpρ']; exact hr
  refine Filter.mem_of_superset (hlim _ (M.isOpen_forwardOpenBall_viewDist p ρ' r) hρ'B) ?_
  intro k hk
  refine hball ?_
  rw [Set.mem_preimage, QuasiUniformity.mem_forwardOpenBall] at hk
  rw [QuasiUniformity.mem_forwardOpenBall]
  exact (M.viewDist_triangle p ρ ρ' (β k)).trans_lt (by linarith)

private lemma tendsto_weakMetricTopology_of_viewDist_tendsto {d : M.admissible → M.admissible → ℝ}
    {p : P} {ρ : M.admissible} {ρ' : ℕ → C} {β : ℕ → M.admissible}
    (h0 : M.viewDist p ρ.1 ρ' = 0) (hle : ∀ k, d ρ (β k) ≤ M.viewDist p ρ.1 (β k).1)
    (hlim : Filter.Tendsto (fun k ↦ (β k).1) Filter.atTop
      (@nhds (ℕ → C) (Metric.weakMetricTopology (M.viewDist p)) ρ')) :
    Filter.Tendsto β Filter.atTop (@nhds M.admissible (Metric.weakMetricTopology d) ρ) := by
  have hρlim := M.tendsto_viewDist_of_viewDist_eq_zero h0 hlim
  have hpρ : p ∈ M.obExec ρ.1 := ((M.viewDist_eq_zero_iff_obExec p ρ.1 ρ').mp h0).2.1
  rw [@tendsto_nhds (ℕ → C) (Metric.weakMetricTopology (M.viewDist p))] at hρlim
  rw [@tendsto_nhds M.admissible (Metric.weakMetricTopology d)]
  intro U hU hρU
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hU) ρ hρU
  have hρB : ρ.1 ∈ QuasiUniformity.forwardOpenBall (M.viewDist p) ρ.1 r := by
    rw [QuasiUniformity.mem_forwardOpenBall, M.viewDist_self_eq_zero hpρ]; exact hr
  refine Filter.mem_of_superset (hρlim _ (M.isOpen_forwardOpenBall_viewDist p ρ.1 r) hρB) ?_
  intro k hk
  rw [Set.mem_preimage, QuasiUniformity.mem_forwardOpenBall] at hk
  exact hball (by rw [QuasiUniformity.mem_forwardOpenBall]; exact (hle k).trans_lt hk)

/-- A sequence converging to `ρ'` in the $p$-view topology with `viewDist p ρ ρ' = 0` also
converges to `ρ` in `unifTopology`. -/
theorem tendsto_unifTopology_of_viewDist_eq_zero {p : P}
    {ρ : M.admissible} {ρ' : ℕ → C} {β : ℕ → M.admissible}
    (h0 : M.viewDist p ρ.1 ρ' = 0)
    (hlim : Filter.Tendsto (fun k ↦ (β k).1) Filter.atTop
      (@nhds (ℕ → C) (Metric.weakMetricTopology (M.viewDist p)) ρ')) :
    Filter.Tendsto β Filter.atTop (@nhds M.admissible M.unifTopology ρ) := by
  rw [unifTopology_def]
  exact M.tendsto_weakMetricTopology_of_viewDist_tendsto h0
    (fun k ↦ M.unifDist_le_viewDist p ρ.1 (β k).1) hlim

/-- A sequence converging to `ρ'` in the $p$-view topology with `viewDist p ρ ρ' = 0` and
`p ∈ obExec (β k)` also converges to `ρ` in `nonunifTopology`. -/
theorem tendsto_nonunifTopology_of_viewDist_eq_zero {p : P}
    {ρ : M.admissible} {ρ' : ℕ → C} {β : ℕ → M.admissible}
    (h0 : M.viewDist p ρ.1 ρ' = 0) (hpβ : ∀ k, p ∈ M.obExec (β k).1)
    (hlim : Filter.Tendsto (fun k ↦ (β k).1) Filter.atTop
      (@nhds (ℕ → C) (Metric.weakMetricTopology (M.viewDist p)) ρ')) :
    Filter.Tendsto β Filter.atTop (@nhds M.admissible M.nonunifTopology ρ) := by
  have hpρ : p ∈ M.obExec ρ.1 := ((M.viewDist_eq_zero_iff_obExec p ρ.1 ρ').mp h0).2.1
  rw [nonunifTopology_def]
  exact M.tendsto_weakMetricTopology_of_viewDist_tendsto h0
    (fun k ↦ M.nonunifDist_le_viewDist ⟨hpρ, hpβ k⟩) hlim

end MinTopologies

end SystemModel

end Papers.arxiv_2411_07106
