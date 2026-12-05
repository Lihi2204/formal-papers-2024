module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, G. Gkyzis, A. Karakoulakis,
   A. Kyprianidis, "A Game Theoretic Analysis of the Three-Gambler Ruin Game", arXiv:2406.07878
   (v1), https://arxiv.org/abs/2406.07878v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07878.Game
public import Papers.arxiv_2406_07878.CaseK3
public import Papers.arxiv_2406_07878.MarkovAnalysis

/-!
# Computation of Stationary Equilibria

Formalization of Section 5 ("Computation of Stationary Equilibria") of
*A Game Theoretic Analysis of the Three-Gambler Ruin Game* (`arXiv:2406.07878v1`),
verified under standard Lean axioms:

1. The Bellman optimality operator $\mathbf{F}_n(\mathbf{V} \mid \mathbf{x})$ (`bellmanOp`,
   `eq04044`) and equilibrium residual objective $J(\mathbf{x})$ (`bellmanResidual`, `eq04048` /
   `eq04050`), with the characterization of stationary Nash equilibria as Bellman fixed points
   (`isStationaryNE_iff_bellmanFixedPoint`, `eq04045`) and zero-residual profiles
   (`isStationaryNE_iff_bellmanResidual_eq_zero`).
2. Exact exhaustive enumeration counts $g(K) = \frac{(K+1)(K+2)}{2} - 3K$ and
   $h(K) = 2^{3g(K)}$ (`choiceStateCount`, `pureStrategyComboCount`) together with the Table 1
   values for $K \in \{3, 4, 5, 6, 7\}$ (`table1_values`).
3. Continuity of the Bellman operator (`continuous_bellmanOp`) and consistency of MultiValue
   Iteration (`isStationaryNE_of_mvi_tendsto`, `eq04049`): any convergent trajectory yields a
   stationary Nash equilibrium.
4. Nonnegativity of unilateral equilibrium gain $\overline{\delta V}_n \ge 0$ and uniform-play
   regret $\widetilde{\delta V}_n \ge 0$ (`equilibriumGain_nonneg`, `uniformRegret_nonneg`).
5. A concrete joint non-vacuity witness (`exists_joint_domain_stationaryNE`) exhibiting a
   non-degenerate game instance and deterministic stationary Nash equilibrium with zero Bellman
   residual and strictly positive uniform-play regret.

## References
* Ath. Kehagias, G. Gkyzis, A. Karakoulakis, A. Kyprianidis,
  *A Game Theoretic Analysis of the Three-Gambler Ruin Game* (`arXiv:2406.07878v1`), Section 5.
-/

public section

namespace Papers.arxiv_2406_07878

open Filter Matrix
open scoped Topology

/-! ### Bellman Optimality Operator and Residual Objective -/

private lemma transitionMatrix_eq_of_not_isInterior (G : GameParams)
    (x y : StationaryProfile G.K) {s : State G.K} (hs : ¬ IsInterior s) (s' : State G.K) :
    transitionMatrix G x s s' = transitionMatrix G y s s' := by
  by_cases ht : s ∈ terminalSet G.K
  · rw [mem_terminalSet_iff] at ht
    rcases ht with ⟨m, rfl⟩
    rw [transitionMatrix_terminal, transitionMatrix_terminal]
  · have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = G.K := s.2
    have hK := G.hK
    rw [isInterior_def] at hs
    push Not at hs
    by_cases h0 : s.1.1 = 0
    · have h1 : 0 < s.1.2.1 := by
        by_contra h1z
        exact ht ((mem_terminalSet_iff_cap_eq s).mpr ⟨2, by rw [cap_two]; omega⟩)
      have h2 : 0 < s.1.2.2 := by
        by_contra h2z
        exact ht ((mem_terminalSet_iff_cap_eq s).mpr ⟨1, by rw [cap_one]; omega⟩)
      have h1lt : s.1.2.1 < G.K := by omega
      have hs_eq : s = ⟨(0, s.1.2.1, G.K - s.1.2.1), by dsimp only; omega⟩ :=
        Subtype.ext (Prod.ext h0 (Prod.ext rfl (by dsimp only; omega)))
      rw [hs_eq, transitionMatrix_boundary23 G x h1 h1lt s',
        transitionMatrix_boundary23 G y h1 h1lt s']
    · by_cases h1 : s.1.2.1 = 0
      · have h0' : 0 < s.1.1 := Nat.pos_of_ne_zero h0
        have h2 : 0 < s.1.2.2 := by
          by_contra h2z
          exact ht ((mem_terminalSet_iff_cap_eq s).mpr ⟨0, by rw [cap_zero]; omega⟩)
        have h0lt : s.1.1 < G.K := by omega
        have hs_eq : s = ⟨(s.1.1, 0, G.K - s.1.1), by dsimp only; omega⟩ :=
          Subtype.ext (Prod.ext rfl (Prod.ext h1 (by dsimp only; omega)))
        rw [hs_eq, transitionMatrix_boundary13 G x h0' h0lt s',
          transitionMatrix_boundary13 G y h0' h0lt s']
      · have h2 : s.1.2.2 = 0 := by omega
        have h0' : 0 < s.1.1 := Nat.pos_of_ne_zero h0
        have h1' : 0 < s.1.2.1 := Nat.pos_of_ne_zero h1
        have h0lt : s.1.1 < G.K := by omega
        have hs_eq : s = ⟨(s.1.1, G.K - s.1.1, 0), by dsimp only; omega⟩ :=
          Subtype.ext (Prod.ext rfl (Prod.ext (by dsimp only; omega) h2))
        rw [hs_eq, transitionMatrix_boundary12 G x h0' h0lt s',
          transitionMatrix_boundary12 G y h0' h0lt s']

private lemma transitionMatrix_update_interior_affine (G : GameParams)
    (x : StationaryProfile G.K) (n : Fin 3)
    (y : {s : State G.K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1)
    (si : {s : State G.K // IsInterior s}) (s' : State G.K) :
    transitionMatrix G (x.update n y hy) si.1 s' =
      y si *
        transitionMatrix G (x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)) si.1 s' +
      (1 - y si) *
        transitionMatrix G (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) si.1 s' := by
  let y₁ : {s : State G.K // IsInterior s} → ℝ := fun _ ↦ 1
  let hy₁ : ∀ s, y₁ s ∈ Set.Icc 0 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  let y₀ : {s : State G.K // IsInterior s} → ℝ := fun _ ↦ 0
  let hy₀ : ∀ s, y₀ s ∈ Set.Icc 0 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  let x₁' := x.update n y₁ hy₁
  let x₀' := x.update n y₀ hy₀
  have h1 : (x.update n y hy).x₁ si = y si * x₁'.x₁ si + (1 - y si) * x₀'.x₁ si := by
    dsimp only [x₁', x₀']
    simp only [← StationaryProfile.coord_zero]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [StationaryProfile.coord_update_self, y₁, y₀]
      ring
    · simp only [StationaryProfile.coord_update_of_ne x (Ne.symm hn0)]
      ring
  have h2 : (x.update n y hy).x₂ si = y si * x₁'.x₂ si + (1 - y si) * x₀'.x₂ si := by
    dsimp only [x₁', x₀']
    simp only [← StationaryProfile.coord_one]
    by_cases hn1 : n = 1
    · subst hn1
      simp only [StationaryProfile.coord_update_self, y₁, y₀]
      ring
    · simp only [StationaryProfile.coord_update_of_ne x (Ne.symm hn1)]
      ring
  have h3 : (x.update n y hy).x₃ si = y si * x₁'.x₃ si + (1 - y si) * x₀'.x₃ si := by
    dsimp only [x₁', x₀']
    simp only [← StationaryProfile.coord_two]
    by_cases hn2 : n = 2
    · subst hn2
      simp only [StationaryProfile.coord_update_self, y₁, y₀]
      ring
    · simp only [StationaryProfile.coord_update_of_ne x (Ne.symm hn2)]
      ring
  have h1' : ∀ p : IsInterior si.1,
      (x.update n y hy).x₁ ⟨si.1, p⟩ = y si * x₁'.x₁ ⟨si.1, p⟩ + (1 - y si) * x₀'.x₁ ⟨si.1, p⟩ :=
    fun _ ↦ h1
  have h2' : ∀ p : IsInterior si.1,
      (x.update n y hy).x₂ ⟨si.1, p⟩ = y si * x₁'.x₂ ⟨si.1, p⟩ + (1 - y si) * x₀'.x₂ ⟨si.1, p⟩ :=
    fun _ ↦ h2
  have h3' : ∀ p : IsInterior si.1,
      (x.update n y hy).x₃ ⟨si.1, p⟩ = y si * x₁'.x₃ ⟨si.1, p⟩ + (1 - y si) * x₀'.x₃ ⟨si.1, p⟩ :=
    fun _ ↦ h3
  change transitionMatrix G (x.update n y hy) si.1 s' =
    y si * transitionMatrix G x₁' si.1 s' + (1 - y si) * transitionMatrix G x₀' si.1 s'
  rw [transitionMatrix_interior_eq G (x.update n y hy) si.2 s',
    transitionMatrix_interior_eq G x₁' si.2 s',
    transitionMatrix_interior_eq G x₀' si.2 s',
    h1', h2', h3']
  simp only [mul_add]
  have hrearr :
      ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ,
        (((((y si * a1 + y si * a2) + y si * a3) + y si * a4) + y si * a5) + y si * a6) +
        ((((((1 - y si) * b1 + (1 - y si) * b2) + (1 - y si) * b3) + (1 - y si) * b4) +
          (1 - y si) * b5) + (1 - y si) * b6) =
        (((((y si * a1 + (1 - y si) * b1) + (y si * a2 + (1 - y si) * b2)) +
          (y si * a3 + (1 - y si) * b3)) + (y si * a4 + (1 - y si) * b4)) +
          (y si * a5 + (1 - y si) * b5)) + (y si * a6 + (1 - y si) * b6) := by
    intros; ring
  rw [hrearr]
  repeat (first | apply congrArg₂ (· + ·) | (split_ifs <;> ring))

private lemma truncated_mulVec_add_interior_eq_sum (G : GameParams)
    (x : StationaryProfile G.K) (n : Fin 3) (V : State G.K → ℝ)
    (si : {s : State G.K // IsInterior s}) :
    (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) si.1 =
      ∑ s' : State G.K, transitionMatrix G x si.1 s' * V s' := by
  have hnt : si.1 ∉ terminalSet G.K := not_mem_terminalSet_of_isInterior G.hK si.2
  have hne : si.1 ≠ terminalState G.K n :=
    fun h ↦ hnt (h ▸ terminalState_mem_terminalSet G.K n)
  simp [Matrix.mulVec, dotProduct, hnt, hne]

private lemma truncated_mulVec_add_not_interior_eq (G : GameParams)
    (x z : StationaryProfile G.K) (n : Fin 3) (V : State G.K → ℝ)
    {s : State G.K} (hs : ¬ IsInterior s) :
    (truncatedTransitionMatrix G z *ᵥ V + payoffBoundaryVec G.K n) s =
      (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) s := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, truncatedTransitionMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  split_ifs with ht
  · rfl
  · rw [transitionMatrix_eq_of_not_isInterior G z x hs s']

/-- Maximum one-step Bellman value at an interior state $\mathbf{s} \in S_i$ over player $n$'s
choice $y_n(\mathbf{s}) \in [0, 1]$, attained at the extreme actions $0$ and $1$. -/
noncomputable def bellmanInteriorMax (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (V : State G.K → ℝ) (si : {s : State G.K // IsInterior s}) : ℝ :=
  max
    (∑ s' : State G.K,
      transitionMatrix G (x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)) si.1 s' * V s')
    (∑ s' : State G.K,
      transitionMatrix G (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) si.1 s' * V s')

lemma bellmanInteriorMax_def (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (V : State G.K → ℝ) (si : {s : State G.K // IsInterior s}) :
    bellmanInteriorMax G x n V si =
      max
        (∑ s' : State G.K,
          transitionMatrix G
            (x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)) si.1 s' * V s')
        (∑ s' : State G.K,
          transitionMatrix G
            (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) si.1 s' * V s') := by
  unfold bellmanInteriorMax
  rfl

/-- At every interior state $\mathbf{s} \in S_i$, `bellmanInteriorMax` upper-bounds the one-step
Bellman expression for all $y_n(\mathbf{s}) \in [0, 1]$ and is attained by either $y_n \equiv 1$
or $y_n \equiv 0$. -/
theorem bellmanInteriorMax_eq_sup (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (V : State G.K → ℝ) (si : {s : State G.K // IsInterior s}) :
    (∀ (y : {s : State G.K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1),
      (truncatedTransitionMatrix G (x.update n y hy) *ᵥ V + payoffBoundaryVec G.K n) si.1 ≤
        bellmanInteriorMax G x n V si) ∧
    (bellmanInteriorMax G x n V si =
        (truncatedTransitionMatrix G
            (x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)) *ᵥ V +
          payoffBoundaryVec G.K n) si.1 ∨
      bellmanInteriorMax G x n V si =
        (truncatedTransitionMatrix G
            (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) *ᵥ V +
          payoffBoundaryVec G.K n) si.1) := by
  let x₁' := x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  let x₀' := x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  let A : ℝ := ∑ s' : State G.K, transitionMatrix G x₁' si.1 s' * V s'
  let B : ℝ := ∑ s' : State G.K, transitionMatrix G x₀' si.1 s' * V s'
  constructor
  · intro y hy
    rw [truncated_mulVec_add_interior_eq_sum]
    have hsum :
        (∑ s' : State G.K, transitionMatrix G (x.update n y hy) si.1 s' * V s') =
          y si * A + (1 - y si) * B := by
      simp_rw [transitionMatrix_update_interior_affine G x n y hy si, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [A, B, x₁', x₀']
    rw [hsum, bellmanInteriorMax_def]
    have hy0 : 0 ≤ y si := (hy si).1
    have hy1 : 0 ≤ 1 - y si := by linarith [(hy si).2]
    calc y si * A + (1 - y si) * B
        ≤ y si * max A B + (1 - y si) * max A B :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B) hy0)
            (mul_le_mul_of_nonneg_left (le_max_right A B) hy1)
      _ = max A B := by ring
  · rw [truncated_mulVec_add_interior_eq_sum, truncated_mulVec_add_interior_eq_sum,
      bellmanInteriorMax_def]
    rcases le_total A B with hAB | hBA
    · right; exact max_eq_right hAB
    · left; exact max_eq_left hBA

/-- Bellman optimality operator $\mathbf{F}_n(\mathbf{V} \mid \mathbf{x})$ (`eq04044`) acting on
candidate payoff vectors $\mathbf{V} : S \to \mathbb{R}$. -/
noncomputable def bellmanOp (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (V : State G.K → ℝ) (s : State G.K) : ℝ :=
  if hs : IsInterior s then
    bellmanInteriorMax G x n V ⟨s, hs⟩
  else
    (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) s

lemma bellmanOp_def (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (V : State G.K → ℝ) (s : State G.K) :
    bellmanOp G x n V s =
      if hs : IsInterior s then
        bellmanInteriorMax G x n V ⟨s, hs⟩
      else
        (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) s := by
  unfold bellmanOp
  rfl

@[simp]
lemma bellmanOp_of_isInterior (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (V : State G.K → ℝ) {s : State G.K} (hs : IsInterior s) :
    bellmanOp G x n V s = bellmanInteriorMax G x n V ⟨s, hs⟩ := by
  rw [bellmanOp_def, dite_eq_left hs]

@[simp]
lemma bellmanOp_of_not_isInterior (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (V : State G.K → ℝ) {s : State G.K} (hs : ¬ IsInterior s) :
    bellmanOp G x n V s = (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) s := by
  rw [bellmanOp_def, dite_eq_right hs]

private lemma truncated_mulVec_add_le_bellmanOp (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (V : State G.K → ℝ) (y : {s : State G.K // IsInterior s} → ℝ)
    (hy : ∀ s, y s ∈ Set.Icc 0 1) (s : State G.K) :
    (truncatedTransitionMatrix G (x.update n y hy) *ᵥ V + payoffBoundaryVec G.K n) s ≤
      bellmanOp G x n V s := by
  by_cases hs : IsInterior s
  · rw [bellmanOp_of_isInterior G x n V hs]
    exact (bellmanInteriorMax_eq_sup G x n V ⟨s, hs⟩).1 y hy
  · rw [bellmanOp_of_not_isInterior G x n V hs,
      truncated_mulVec_add_not_interior_eq G x (x.update n y hy) n V hs]

private noncomputable def bellmanGreedyAction (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (V : State G.K → ℝ) (si : {s : State G.K // IsInterior s}) : ℝ :=
  if
    (∑ s' : State G.K,
      transitionMatrix G (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) si.1 s' * V s') ≤
    (∑ s' : State G.K,
      transitionMatrix G (x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)) si.1 s' * V s')
  then 1 else 0

private lemma bellmanGreedyAction_mem_Icc (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (V : State G.K → ℝ) (si : {s : State G.K // IsInterior s}) :
    bellmanGreedyAction G x n V si ∈ Set.Icc 0 1 := by
  dsimp only [bellmanGreedyAction]
  split_ifs <;> simp

private lemma bellmanOp_eq_truncated_mulVec_add_greedy (G : GameParams)
    (x : StationaryProfile G.K) (n : Fin 3) (V : State G.K → ℝ) (s : State G.K) :
    bellmanOp G x n V s =
      (truncatedTransitionMatrix G
          (x.update n (bellmanGreedyAction G x n V) (bellmanGreedyAction_mem_Icc G x n V)) *ᵥ V +
        payoffBoundaryVec G.K n) s := by
  let yOpt := bellmanGreedyAction G x n V
  let hyOpt := bellmanGreedyAction_mem_Icc G x n V
  by_cases hs : IsInterior s
  · let si : {s : State G.K // IsInterior s} := ⟨s, hs⟩
    rw [bellmanOp_of_isInterior G x n V hs, truncated_mulVec_add_interior_eq_sum G _ n V si]
    have hsum :
        (∑ s' : State G.K, transitionMatrix G (x.update n yOpt hyOpt) si.1 s' * V s') =
          yOpt si *
            (∑ s' : State G.K,
              transitionMatrix G
                (x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)) si.1 s' * V s') +
          (1 - yOpt si) *
            (∑ s' : State G.K,
              transitionMatrix G
                (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) si.1 s' * V s') := by
      simp_rw [transitionMatrix_update_interior_affine G x n yOpt hyOpt si, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, bellmanInteriorMax_def]
    dsimp only [yOpt, bellmanGreedyAction]
    split_ifs with hle
    · rw [one_mul, sub_self, zero_mul, add_zero, max_eq_left hle]
    · push Not at hle
      rw [zero_mul, sub_zero, one_mul, zero_add, max_eq_right hle.le]
  · rw [bellmanOp_of_not_isInterior G x n V hs,
      truncated_mulVec_add_not_interior_eq G x (x.update n yOpt hyOpt) n V hs]

private lemma transitionMatrix_interior_eq_of_coord_eq (G : GameParams)
    (x y : StationaryProfile G.K) (si : {s : State G.K // IsInterior s})
    (h1 : x.x₁ si = y.x₁ si) (h2 : x.x₂ si = y.x₂ si) (h3 : x.x₃ si = y.x₃ si)
    (s' : State G.K) :
    transitionMatrix G x si.1 s' = transitionMatrix G y si.1 s' := by
  rw [transitionMatrix_interior_eq G x si.2 s', transitionMatrix_interior_eq G y si.2 s']
  simp only [h1, h2, h3]

private lemma truncated_mulVec_add_mono (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    {V W : State G.K → ℝ} (hVW : ∀ s, V s ≤ W s) (s : State G.K) :
    (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) s ≤
      (truncatedTransitionMatrix G x *ᵥ W + payoffBoundaryVec G.K n) s := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, truncatedTransitionMatrix_apply]
  by_cases ht : s ∈ terminalSet G.K
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    have hsum :
        (∑ s' : State G.K, transitionMatrix G x s s' * V s') ≤
          ∑ s' : State G.K, transitionMatrix G x s s' * W s' :=
      Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (hVW s') ((isStochasticMatrix_transitionMatrix G x).nonneg s s')
    clear hVW
    linarith

private lemma payoffIter_le_of_step_le (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    {V : State G.K → ℝ}
    (hstep : ∀ s, (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) s ≤ V s)
    (t : ℕ) (s : State G.K) :
    payoffIter G x n V t s ≤ V s := by
  induction t generalizing s with
  | zero => exact le_rfl
  | succ t ih =>
    rw [payoffIter_succ]
    exact le_trans (truncated_mulVec_add_mono G x n ih s) (hstep s)

private lemma le_payoffIter_of_le_step (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    {V : State G.K → ℝ}
    (hstep : ∀ s, V s ≤ (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) s)
    (t : ℕ) (s : State G.K) :
    V s ≤ payoffIter G x n V t s := by
  induction t generalizing s with
  | zero => exact le_rfl
  | succ t ih =>
    rw [payoffIter_succ]
    exact le_trans (hstep s) (truncated_mulVec_add_mono G x n ih s)

private lemma stationaryPayoff_le_of_step_le (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) {V : State G.K → ℝ}
    (hstep : ∀ s, (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) s ≤ V s)
    (s : State G.K) :
    stationaryPayoff G x n s ≤ V s := by
  have hlim := tendsto_pi_nhds.mp (tendsto_payoffIter_stationaryPayoff G x n V) s
  exact le_of_tendsto' hlim fun t ↦ payoffIter_le_of_step_le G x n hstep t s

/-- Player $n$'s stationary expected payoff vector never exceeds its image under the Bellman
optimality operator: $V_n(\mathbf{s}; \mathbf{x}) \le
F_{n,\mathbf{s}}(\mathbf{V}_n(\mathbf{x}) \mid \mathbf{x})$. -/
theorem stationaryPayoff_le_bellmanOp (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (s : State G.K) :
    stationaryPayoff G x n s ≤ bellmanOp G x n (stationaryPayoff G x n) s := by
  have hself : x.update n (x.coord n) (x.coord_mem_Icc n) = x := by
    ext si <;> fin_cases n <;> simp
  have hstep := congrFun (stationaryPayoff_eq_truncated_mulVec_add G x n) s
  rw [hstep]
  have hle := truncated_mulVec_add_le_bellmanOp G x n (stationaryPayoff G x n)
    (x.coord n) (x.coord_mem_Icc n) s
  rwa [hself] at hle

/-- Fixed-point characterization (`eq04042` $\iff$ `eq04045`): $\widehat{\mathbf{x}}$ is a
stationary Nash equilibrium iff $\mathbf{V}_n(\widehat{\mathbf{x}}) =
\mathbf{F}_n(\mathbf{V}_n(\widehat{\mathbf{x}}) \mid \widehat{\mathbf{x}})$ for every player
$n \in \{0, 1, 2\}$. -/
theorem isStationaryNE_iff_bellmanFixedPoint (G : GameParams) (x : StationaryProfile G.K) :
    IsStationaryNE G x ↔
      ∀ n : Fin 3, stationaryPayoff G x n = bellmanOp G x n (stationaryPayoff G x n) := by
  rw [isStationaryNE_def]
  constructor
  · intro hx n
    ext s
    refine le_antisymm (stationaryPayoff_le_bellmanOp G x n s) ?_
    by_contra hlt
    push Not at hlt
    let V := stationaryPayoff G x n
    have hs_int : IsInterior s := by
      by_contra hni
      have hstep := congrFun (stationaryPayoff_eq_truncated_mulVec_add G x n) s
      rw [bellmanOp_of_not_isInterior G x n V hni] at hlt
      exact absurd hstep (ne_of_lt hlt)
    let yOpt := bellmanGreedyAction G x n V
    let hyOpt := bellmanGreedyAction_mem_Icc G x n V
    let ySingle : {u : State G.K // IsInterior u} → ℝ :=
      fun u ↦ if u.1 = s then yOpt u else x.coord n u
    have hySingle : ∀ u, ySingle u ∈ Set.Icc 0 1 := by
      intro u
      dsimp only [ySingle]
      split_ifs
      · exact hyOpt u
      · exact x.coord_mem_Icc n u
    let z := x.update n ySingle hySingle
    have hstep_z :
        ∀ u : State G.K,
          V u ≤ (truncatedTransitionMatrix G z *ᵥ V + payoffBoundaryVec G.K n) u := by
      intro u
      by_cases hu_eq : u = s
      · subst hu_eq
        have hagree :
            (truncatedTransitionMatrix G z *ᵥ V + payoffBoundaryVec G.K n) u =
              (truncatedTransitionMatrix G (x.update n yOpt hyOpt) *ᵥ V +
                payoffBoundaryVec G.K n) u := by
          rw [truncated_mulVec_add_interior_eq_sum G z n V ⟨u, hs_int⟩,
            truncated_mulVec_add_interior_eq_sum G (x.update n yOpt hyOpt) n V ⟨u, hs_int⟩]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [transitionMatrix_interior_eq_of_coord_eq G z (x.update n yOpt hyOpt) ⟨u, hs_int⟩
            (by fin_cases n <;> dsimp only <;> simp [z, ySingle])
            (by fin_cases n <;> dsimp only <;> simp [z, ySingle])
            (by fin_cases n <;> dsimp only <;> simp [z, ySingle]) s']
        rw [hagree, ← bellmanOp_eq_truncated_mulVec_add_greedy]
        exact hlt.le
      · have hagree :
            (truncatedTransitionMatrix G z *ᵥ V + payoffBoundaryVec G.K n) u =
              (truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) u := by
          by_cases hu_int : IsInterior u
          · rw [truncated_mulVec_add_interior_eq_sum G z n V ⟨u, hu_int⟩,
              truncated_mulVec_add_interior_eq_sum G x n V ⟨u, hu_int⟩]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [transitionMatrix_interior_eq_of_coord_eq G z x ⟨u, hu_int⟩
              (by fin_cases n <;> simp [z, ySingle, hu_eq])
              (by fin_cases n <;> simp [z, ySingle, hu_eq])
              (by fin_cases n <;> simp [z, ySingle, hu_eq]) s']
          · exact truncated_mulVec_add_not_interior_eq G x z n V hu_int
        rw [hagree, ← congrFun (stationaryPayoff_eq_truncated_mulVec_add G x n) u]
    have hstrict_z :
        V s < (truncatedTransitionMatrix G z *ᵥ V + payoffBoundaryVec G.K n) s := by
      have hagree :
          (truncatedTransitionMatrix G z *ᵥ V + payoffBoundaryVec G.K n) s =
            (truncatedTransitionMatrix G (x.update n yOpt hyOpt) *ᵥ V +
              payoffBoundaryVec G.K n) s := by
        rw [truncated_mulVec_add_interior_eq_sum G z n V ⟨s, hs_int⟩,
          truncated_mulVec_add_interior_eq_sum G (x.update n yOpt hyOpt) n V ⟨s, hs_int⟩]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [transitionMatrix_interior_eq_of_coord_eq G z (x.update n yOpt hyOpt) ⟨s, hs_int⟩
          (by fin_cases n <;> dsimp only <;> simp [z, ySingle])
          (by fin_cases n <;> dsimp only <;> simp [z, ySingle])
          (by fin_cases n <;> dsimp only <;> simp [z, ySingle]) s']
      rw [hagree, ← bellmanOp_eq_truncated_mulVec_add_greedy]
      exact hlt
    have hlim := tendsto_pi_nhds.mp (tendsto_payoffIter_stationaryPayoff G z n V) s
    have hge :
        ∀ᶠ t : ℕ in atTop,
          (truncatedTransitionMatrix G z *ᵥ V + payoffBoundaryVec G.K n) s ≤
            payoffIter G z n V t s := by
      rw [eventually_atTop]
      refine ⟨1, fun t ht ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
      rw [payoffIter_succ]
      exact truncated_mulVec_add_mono G z n (le_payoffIter_of_le_step G z n hstep_z k) s
    have hle_lim :
        (truncatedTransitionMatrix G z *ᵥ V + payoffBoundaryVec G.K n) s ≤
          stationaryPayoff G z n s :=
      ge_of_tendsto hlim hge
    exact not_lt_of_ge (hx n s ySingle hySingle) (lt_of_lt_of_le hstrict_z hle_lim)
  · intro hfp n s₀ y hy
    let V := stationaryPayoff G x n
    have hstep :
        ∀ s, (truncatedTransitionMatrix G (x.update n y hy) *ᵥ V + payoffBoundaryVec G.K n) s ≤
          V s := by
      intro s
      calc (truncatedTransitionMatrix G (x.update n y hy) *ᵥ V + payoffBoundaryVec G.K n) s
          ≤ bellmanOp G x n V s := truncated_mulVec_add_le_bellmanOp G x n V y hy s
        _ = V s := (congrFun (hfp n) s).symm
    exact stationaryPayoff_le_of_step_le G (x.update n y hy) n hstep s₀

/-- Equilibrium residual objective $J(\mathbf{x}) = \sum_{n=1}^3
\|\mathbf{V}_n(\mathbf{x}) - \mathbf{F}_n(\mathbf{V}_n(\mathbf{x}) \mid \mathbf{x})\|_2^2$
(`eq04048` / `eq04050`). -/
noncomputable def bellmanResidual (G : GameParams) (x : StationaryProfile G.K) : ℝ :=
  ∑ n : Fin 3, ∑ s : State G.K,
    (stationaryPayoff G x n s - bellmanOp G x n (stationaryPayoff G x n) s) ^ 2

lemma bellmanResidual_def (G : GameParams) (x : StationaryProfile G.K) :
    bellmanResidual G x =
      ∑ n : Fin 3, ∑ s : State G.K,
        (stationaryPayoff G x n s - bellmanOp G x n (stationaryPayoff G x n) s) ^ 2 := by
  unfold bellmanResidual
  rfl

/-- Nonnegativity of the Bellman residual $J(\mathbf{x}) \ge 0$. -/
theorem bellmanResidual_nonneg (G : GameParams) (x : StationaryProfile G.K) :
    0 ≤ bellmanResidual G x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-residual characterization (`eq04042` $\iff$ `eq04050`): $\mathbf{x}$ is a stationary
Nash equilibrium iff $J(\mathbf{x}) = 0$. -/
theorem isStationaryNE_iff_bellmanResidual_eq_zero (G : GameParams) (x : StationaryProfile G.K) :
    IsStationaryNE G x ↔ bellmanResidual G x = 0 := by
  rw [isStationaryNE_iff_bellmanFixedPoint, bellmanResidual_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero,
    funext_iff]

/-! ### Exhaustive Enumeration Counts and Table 1 -/

/-- Number of interior choice states $g(K) = \frac{(K+1)(K+2)}{2} - 3K$. -/
def choiceStateCount (K : ℕ) : ℕ :=
  (K + 1) * (K + 2) / 2 - 3 * K

lemma choiceStateCount_def (K : ℕ) :
    choiceStateCount K = (K + 1) * (K + 2) / 2 - 3 * K := by
  unfold choiceStateCount
  rfl

/-- Number of pure stationary strategy combinations $h(K) = 2^{3g(K)}$. -/
def pureStrategyComboCount (K : ℕ) : ℕ :=
  2 ^ (3 * choiceStateCount K)

lemma pureStrategyComboCount_def (K : ℕ) :
    pureStrategyComboCount K = 2 ^ (3 * choiceStateCount K) := by
  unfold pureStrategyComboCount
  rfl

/-- For every $K \ge 3$, $g(K) = |S_i|$ equals the number of interior states. -/
theorem choiceStateCount_eq_card_interiorSet {K : ℕ} (hK : 3 ≤ K) :
    choiceStateCount K = (interiorSet K).card := by
  rw [choiceStateCount_def, card_interiorSet hK]
  have he1 : 2 ∣ (K + 1) * (K + 2) := by
    rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m + 1, by ring⟩ _
    · exact dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ _
  have he2 : 2 ∣ (K - 1) * (K - 2) := by
    rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m - 1, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
  have h1 : 2 * ((K + 1) * (K + 2) / 2) = (K + 1) * (K + 2) := Nat.mul_div_cancel' he1
  have h2 : 2 * ((K - 1) * (K - 2) / 2) = (K - 1) * (K - 2) := Nat.mul_div_cancel' he2
  have hle : 3 * K ≤ (K + 1) * (K + 2) / 2 := by
    have : 6 * K ≤ (K + 1) * (K + 2) := by nlinarith
    omega
  zify [hK, show 1 ≤ K by omega, show 2 ≤ K by omega, hle] at h1 h2 ⊢
  linarith

/-- For every $K \ge 3$, $h(K) = 2^{3g(K)}$ equals the cardinality of the finite set of pure
stationary strategy profiles. -/
theorem pureStrategyComboCount_eq_card {K : ℕ} (hK : 3 ≤ K) :
    pureStrategyComboCount K = Fintype.card (PureStationaryProfile K) := by
  rw [pureStrategyComboCount_def, choiceStateCount_eq_card_interiorSet hK,
    card_pureStationaryProfile hK, card_interiorSet hK]
  have heven : 2 ∣ (K - 1) * (K - 2) := by
    rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m - 1, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
  rw [← Nat.mul_div_assoc 3 heven, Nat.mul_assoc]

/-- Exact values of $g(K)$ and $h(K)$ in Table 1 of Section 5 for $K \in \{3, 4, 5, 6, 7\}$. -/
theorem table1_values :
    choiceStateCount 3 = 1 ∧ pureStrategyComboCount 3 = 8 ∧
    choiceStateCount 4 = 3 ∧ pureStrategyComboCount 4 = 512 ∧
    choiceStateCount 5 = 6 ∧ pureStrategyComboCount 5 = 262144 ∧
    choiceStateCount 6 = 10 ∧ pureStrategyComboCount 6 = 1073741824 ∧
    choiceStateCount 7 = 15 ∧ pureStrategyComboCount 7 = 35184372088832 := by
  decide

/-! ### MultiValue Iteration (MVI) Convergence Consistency -/

private lemma continuous_ite_const_real {α : Type*} [TopologicalSpace α] (P : Prop) [Decidable P]
    {f : α → ℝ} (hf : Continuous f) : Continuous (fun x ↦ if P then f x else 0) := by
  by_cases hP : P
  · simpa [hP] using hf
  · simpa [hP] using continuous_const

private lemma continuous_transitionMatrix_entry (G : GameParams) (s s' : State G.K) :
    Continuous (fun x : StationaryProfile G.K ↦ transitionMatrix G x s s') := by
  by_cases hs : IsInterior s
  · let si : {s : State G.K // IsInterior s} := ⟨s, hs⟩
    have hx : Continuous (fun x : StationaryProfile G.K ↦ (x.x₁, x.x₂, x.x₃)) :=
      continuous_induced_dom
    have hx1 : Continuous (fun x : StationaryProfile G.K ↦ x.x₁ si) :=
      (continuous_apply si).comp hx.fst
    have hx2 : Continuous (fun x : StationaryProfile G.K ↦ x.x₂ si) :=
      (continuous_apply si).comp hx.snd.fst
    have hx3 : Continuous (fun x : StationaryProfile G.K ↦ x.x₃ si) :=
      (continuous_apply si).comp hx.snd.snd
    simp_rw [transitionMatrix_interior_eq G _ hs s']
    refine (((((continuous_ite_const_real _ (by fun_prop)).add
      (continuous_ite_const_real _ (by fun_prop))).add
      (continuous_ite_const_real _ (by fun_prop))).add
      (continuous_ite_const_real _ (by fun_prop))).add
      (continuous_ite_const_real _ (by fun_prop))).add
      (continuous_ite_const_real _ (by fun_prop))
  · exact continuous_iff_continuousAt.mpr fun x ↦
      (continuousAt_const (y := transitionMatrix G x s s')).congr
        (Filter.Eventually.of_forall fun y ↦ transitionMatrix_eq_of_not_isInterior G x y hs s')

private lemma continuous_stationaryProfile_update_const {K : ℕ} (n : Fin 3)
    (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    Continuous (fun x : StationaryProfile K ↦ x.update n y hy) := by
  have hx : Continuous (fun x : StationaryProfile K ↦ (x.x₁, x.x₂, x.x₃)) :=
    continuous_induced_dom
  refine continuous_induced_rng.mpr ?_
  rcases n with ⟨_ | _ | _ | _, hn⟩
  · change Continuous (fun x : StationaryProfile K ↦
      ((x.update 0 y hy).x₁, (x.update 0 y hy).x₂, (x.update 0 y hy).x₃))
    simp only [StationaryProfile.update_zero]
    exact continuous_const.prodMk (hx.snd.fst.prodMk hx.snd.snd)
  · change Continuous (fun x : StationaryProfile K ↦
      ((x.update 1 y hy).x₁, (x.update 1 y hy).x₂, (x.update 1 y hy).x₃))
    simp only [StationaryProfile.update_one]
    exact hx.fst.prodMk (continuous_const.prodMk hx.snd.snd)
  · change Continuous (fun x : StationaryProfile K ↦
      ((x.update 2 y hy).x₁, (x.update 2 y hy).x₂, (x.update 2 y hy).x₃))
    simp only [StationaryProfile.update_two]
    exact hx.fst.prodMk (hx.snd.fst.prodMk continuous_const)
  · omega

private lemma continuous_sum_transitionMatrix_comp (G : GameParams) (s : State G.K)
    {g : StationaryProfile G.K → StationaryProfile G.K} (hg : Continuous g) :
    Continuous (fun p : (State G.K → ℝ) × StationaryProfile G.K ↦
      ∑ s' : State G.K, transitionMatrix G (g p.2) s s' * p.1 s') := by
  have hsum : ∀ S : Finset (State G.K),
      Continuous (fun p : (State G.K → ℝ) × StationaryProfile G.K ↦
        ∑ s' ∈ S, transitionMatrix G (g p.2) s s' * p.1 s') := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a S' ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_transitionMatrix_entry G s a).comp (hg.comp continuous_snd)).mul
        ((continuous_apply a).comp continuous_fst)).add ih
  exact hsum Finset.univ

private lemma continuous_truncated_mulVec_add_comp (G : GameParams) (n : Fin 3) (s : State G.K)
    {g : StationaryProfile G.K → StationaryProfile G.K} (hg : Continuous g) :
    Continuous (fun p : (State G.K → ℝ) × StationaryProfile G.K ↦
      (truncatedTransitionMatrix G (g p.2) *ᵥ p.1 + payoffBoundaryVec G.K n) s) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, truncatedTransitionMatrix_apply]
  refine Continuous.add ?_ continuous_const
  by_cases ht : s ∈ terminalSet G.K
  · simp [ht, continuous_const]
  · simp only [ht, ↓reduceIte]
    exact continuous_sum_transitionMatrix_comp G s hg

private lemma continuous_bellmanInteriorMaxOp (G : GameParams) (n : Fin 3)
    (si : {s : State G.K // IsInterior s}) :
    Continuous
      (fun p : (State G.K → ℝ) × StationaryProfile G.K ↦ bellmanInteriorMax G p.2 n p.1 si) := by
  unfold bellmanInteriorMax
  exact (continuous_sum_transitionMatrix_comp G si.1
      (continuous_stationaryProfile_update_const n (fun _ ↦ 1)
        (fun _ ↦ ⟨zero_le_one, le_rfl⟩))).max
    (continuous_sum_transitionMatrix_comp G si.1
      (continuous_stationaryProfile_update_const n (fun _ ↦ 0)
        (fun _ ↦ ⟨le_rfl, zero_le_one⟩)))

/-- Continuity of the Bellman optimality operator $(\mathbf{V}, \mathbf{x}) \mapsto
F_{n,\mathbf{s}}(\mathbf{V} \mid \mathbf{x})$ with respect to the product topologies on
$\mathbb{R}^S$ and stationary strategy profiles. -/
theorem continuous_bellmanOp (G : GameParams) (n : Fin 3) (s : State G.K) :
    Continuous (fun p : (State G.K → ℝ) × StationaryProfile G.K ↦ bellmanOp G p.2 n p.1 s) := by
  by_cases hs : IsInterior s
  · have hfn :
        (fun p : (State G.K → ℝ) × StationaryProfile G.K ↦ bellmanOp G p.2 n p.1 s) =
          fun p : (State G.K → ℝ) × StationaryProfile G.K ↦
            bellmanInteriorMax G p.2 n p.1 ⟨s, hs⟩ :=
      funext fun p ↦ bellmanOp_of_isInterior G p.2 n p.1 hs
    rw [hfn]
    exact continuous_bellmanInteriorMaxOp G n ⟨s, hs⟩
  · have hfn :
        (fun p : (State G.K → ℝ) × StationaryProfile G.K ↦ bellmanOp G p.2 n p.1 s) =
          fun p : (State G.K → ℝ) × StationaryProfile G.K ↦
            (truncatedTransitionMatrix G p.2 *ᵥ p.1 + payoffBoundaryVec G.K n) s :=
      funext fun p ↦ bellmanOp_of_not_isInterior G p.2 n p.1 hs
    rw [hfn]
    exact continuous_truncated_mulVec_add_comp G n s continuous_id

private lemma tendsto_comp_pair_apply {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α × β → γ} (hf : Continuous f) {u : ℕ → α} {v : ℕ → β}
    {a : α} {b : β} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun t ↦ f (u t, v t)) atTop (𝓝 (f (a, b))) :=
  (hf.tendsto (a, b)).comp (hu.prodMk_nhds hv)

/-- MultiValue Iteration (MVI) convergence consistency (`eq04049`): if iterates
$\mathbf{V}_n^{(t+1)} = \mathbf{F}_n(\mathbf{V}_n^{(t)} \mid \mathbf{x}^{(t)})$ satisfy
$\mathbf{x}^{(t)} \to \mathbf{x}^*$ and $\mathbf{V}_n^{(t)} \to \mathbf{V}_n(\mathbf{x}^*)$ as
$t \to \infty$, then $\mathbf{x}^*$ is a stationary Nash equilibrium. -/
theorem isStationaryNE_of_mvi_tendsto (G : GameParams)
    (V : ℕ → Fin 3 → State G.K → ℝ) (x : ℕ → StationaryProfile G.K)
    (xStar : StationaryProfile G.K)
    (hstep : ∀ t n, V (t + 1) n = bellmanOp G (x t) n (V t n))
    (hx : Tendsto x atTop (𝓝 xStar))
    (hV : ∀ n, Tendsto (fun t ↦ V t n) atTop (𝓝 (stationaryPayoff G xStar n))) :
    IsStationaryNE G xStar := by
  rw [isStationaryNE_iff_bellmanFixedPoint]
  intro n
  ext s
  have h1 : Tendsto (fun t ↦ V (t + 1) n s) atTop (𝓝 (stationaryPayoff G xStar n s)) :=
    (tendsto_pi_nhds.mp (hV n) s).comp (tendsto_add_atTop_nat 1)
  have h2 :
      Tendsto (fun t ↦ bellmanOp G (x t) n (V t n) s) atTop
        (𝓝 (bellmanOp G xStar n (stationaryPayoff G xStar n) s)) :=
    tendsto_comp_pair_apply (continuous_bellmanOp G n s) (hV n) hx
  have hfn :
      (fun t ↦ V (t + 1) n s) = fun t ↦ bellmanOp G (x t) n (V t n) s :=
    funext fun t ↦ congr_fun (hstep t n) s
  rw [hfn] at h1
  exact tendsto_nhds_unique h1 h2

/-- Stronger MultiValue Iteration (MVI) convergence theorem (`eq04049`): if iterates
$\mathbf{V}_n^{(t+1)} = \mathbf{F}_n(\mathbf{V}_n^{(t)} \mid \mathbf{x}^{(t)})$ use greedy
policies $\mathbf{x}^{(t+1)}$ attaining the stage Bellman optimum at each step, and
$\mathbf{x}^{(t)} \to \mathbf{x}^*$, $\mathbf{V}_n^{(t)} \to \mathbf{V}_n^*$ as $t \to \infty$,
then automatically $\mathbf{V}_n^* = \mathbf{V}_n(\mathbf{x}^*)$ for all $n$ and
$\mathbf{x}^*$ is a stationary Nash equilibrium. -/
theorem isStationaryNE_of_greedy_mvi_tendsto (G : GameParams)
    (V : ℕ → Fin 3 → State G.K → ℝ) (x : ℕ → StationaryProfile G.K)
    (VStar : Fin 3 → State G.K → ℝ) (xStar : StationaryProfile G.K)
    (hstep : ∀ t n, V (t + 1) n = bellmanOp G (x t) n (V t n))
    (hgreedy : ∀ t n s,
      (truncatedTransitionMatrix G
          ((x t).update n ((x (t + 1)).coord n) ((x (t + 1)).coord_mem_Icc n)) *ᵥ V t n +
        payoffBoundaryVec G.K n) s =
        bellmanOp G (x t) n (V t n) s)
    (hx : Tendsto x atTop (𝓝 xStar))
    (hV : ∀ n, Tendsto (fun t ↦ V t n) atTop (𝓝 (VStar n))) :
    (∀ n, VStar n = stationaryPayoff G xStar n) ∧ IsStationaryNE G xStar := by
  have hval : ∀ n, VStar n = stationaryPayoff G xStar n := by
    intro n
    have hfix : ∀ s : State G.K,
        (truncatedTransitionMatrix G xStar *ᵥ VStar n + payoffBoundaryVec G.K n) s =
          VStar n s := by
      intro s
      have h1 : Tendsto (fun t ↦ V (t + 1) n s) atTop (𝓝 (VStar n s)) :=
        (tendsto_pi_nhds.mp (hV n) s).comp (tendsto_add_atTop_nat 1)
      have hx1 : Tendsto (fun t ↦ x (t + 1)) atTop (𝓝 xStar) :=
        hx.comp (tendsto_add_atTop_nat 1)
      have hx_upd :
          Tendsto
            (fun t ↦ (x t).update n ((x (t + 1)).coord n) ((x (t + 1)).coord_mem_Icc n))
            atTop (𝓝 xStar) := by
        rw [(isInducing_stationaryProfile_coords G.K).tendsto_nhds_iff]
        have hc := (isInducing_stationaryProfile_coords G.K).tendsto_nhds_iff.mp hx
        have hc1 := (isInducing_stationaryProfile_coords G.K).tendsto_nhds_iff.mp hx1
        have hx0_1 : Tendsto (fun t ↦ (x t).x₁) atTop (𝓝 xStar.x₁) :=
          continuous_fst.continuousAt.tendsto.comp hc
        have hx0_2 : Tendsto (fun t ↦ (x t).x₂) atTop (𝓝 xStar.x₂) :=
          (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hc
        have hx0_3 : Tendsto (fun t ↦ (x t).x₃) atTop (𝓝 xStar.x₃) :=
          (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hc
        have hx1_1 : Tendsto (fun t ↦ (x (t + 1)).x₁) atTop (𝓝 xStar.x₁) :=
          continuous_fst.continuousAt.tendsto.comp hc1
        have hx1_2 : Tendsto (fun t ↦ (x (t + 1)).x₂) atTop (𝓝 xStar.x₂) :=
          (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hc1
        have hx1_3 : Tendsto (fun t ↦ (x (t + 1)).x₃) atTop (𝓝 xStar.x₃) :=
          (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hc1
        fin_cases n
        · simpa [Function.comp_def, StationaryProfile.update_zero,
            StationaryProfile.coord_zero] using hx1_1.prodMk_nhds (hx0_2.prodMk_nhds hx0_3)
        · simpa [Function.comp_def, StationaryProfile.update_one,
            StationaryProfile.coord_one] using hx0_1.prodMk_nhds (hx1_2.prodMk_nhds hx0_3)
        · simpa [Function.comp_def, StationaryProfile.update_two,
            StationaryProfile.coord_two] using hx0_1.prodMk_nhds (hx0_2.prodMk_nhds hx1_3)
      have h2 :
          Tendsto
            (fun t ↦
              (truncatedTransitionMatrix G
                  ((x t).update n ((x (t + 1)).coord n) ((x (t + 1)).coord_mem_Icc n)) *ᵥ V t n +
                payoffBoundaryVec G.K n) s)
            atTop
            (𝓝 ((truncatedTransitionMatrix G xStar *ᵥ VStar n + payoffBoundaryVec G.K n) s)) :=
        tendsto_comp_pair_apply (continuous_truncated_mulVec_add_comp G n s continuous_id)
          (hV n) hx_upd
      have hfn :
          (fun t ↦
            (truncatedTransitionMatrix G
                ((x t).update n ((x (t + 1)).coord n) ((x (t + 1)).coord_mem_Icc n)) *ᵥ V t n +
              payoffBoundaryVec G.K n) s) =
          fun t ↦ V (t + 1) n s :=
        funext fun t ↦ (hgreedy t n s).trans (congr_fun (hstep t n) s).symm
      rw [hfn] at h2
      exact tendsto_nhds_unique h2 h1
    exact eq_stationaryPayoff_of_payoffSystem G xStar n (funext fun s ↦ (hfix s).symm)
  refine ⟨hval, isStationaryNE_of_mvi_tendsto G V x xStar hstep hx fun n ↦ ?_⟩
  simpa only [hval n] using hV n

/-! ### Equilibrium Incentive and Regret Inequalities -/

/-- Uniform deviation profile $\widetilde{\mathbf{x}}_n$ obtained from $\mathbf{x}$ by assigning
probability $1/2$ to each surviving opponent at every interior state. -/
noncomputable def uniformDeviationProfile {K : ℕ} (x : StationaryProfile K) (n : Fin 3) :
    StationaryProfile K :=
  x.update n (fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩)

lemma uniformDeviationProfile_def {K : ℕ} (x : StationaryProfile K) (n : Fin 3) :
    uniformDeviationProfile x n =
      x.update n (fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) := by
  unfold uniformDeviationProfile
  rfl

@[simp]
lemma uniformDeviationProfile_coord_self {K : ℕ} (x : StationaryProfile K) (n : Fin 3) :
    (uniformDeviationProfile x n).coord n = fun _ ↦ 1 / 2 := by
  unfold uniformDeviationProfile
  exact StationaryProfile.coord_update_self x n _ _

lemma uniformDeviationProfile_coord_of_ne {K : ℕ} (x : StationaryProfile K) {m n : Fin 3}
    (hmn : m ≠ n) :
    (uniformDeviationProfile x n).coord m = x.coord m := by
  unfold uniformDeviationProfile
  exact StationaryProfile.coord_update_of_ne x hmn _ _

/-- Unilateral equilibrium gain $\overline{\delta V}_n(\mathbf{s}_0) =
V_n(\widehat{\mathbf{x}})(\mathbf{s}_0) - V_n(y_n, \widehat{\mathbf{x}}_{-n})(\mathbf{s}_0)$
against an alternative stationary strategy $y_n$. -/
noncomputable def equilibriumGain (G : GameParams) (xHat : StationaryProfile G.K) (n : Fin 3)
    (y : {s : State G.K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1)
    (s₀ : State G.K) : ℝ :=
  stationaryPayoff G xHat n s₀ - stationaryPayoff G (xHat.update n y hy) n s₀

lemma equilibriumGain_def (G : GameParams) (xHat : StationaryProfile G.K) (n : Fin 3)
    (y : {s : State G.K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1)
    (s₀ : State G.K) :
    equilibriumGain G xHat n y hy s₀ =
      stationaryPayoff G xHat n s₀ - stationaryPayoff G (xHat.update n y hy) n s₀ := by
  unfold equilibriumGain
  rfl

/-- Uniform-play regret $\widetilde{\delta V}_n(\mathbf{s}_0) =
V_n(\widehat{\mathbf{x}})(\mathbf{s}_0) -
V_n(\widetilde{\mathbf{x}}_n, \widehat{\mathbf{x}}_{-n})(\mathbf{s}_0)$ comparing equilibrium
play to equiprobable opponent selection. -/
noncomputable def uniformRegret (G : GameParams) (xHat : StationaryProfile G.K) (n : Fin 3)
    (s₀ : State G.K) : ℝ :=
  stationaryPayoff G xHat n s₀ - stationaryPayoff G (uniformDeviationProfile xHat n) n s₀

lemma uniformRegret_def (G : GameParams) (xHat : StationaryProfile G.K) (n : Fin 3)
    (s₀ : State G.K) :
    uniformRegret G xHat n s₀ =
      stationaryPayoff G xHat n s₀ - stationaryPayoff G (uniformDeviationProfile xHat n) n s₀ := by
  unfold uniformRegret
  rfl

/-- At any stationary Nash equilibrium $\widehat{\mathbf{x}}$, player $n$'s unilateral
equilibrium gain $\overline{\delta V}_n(\mathbf{s}_0) \ge 0$ against any stationary deviation
$y_n$. -/
theorem equilibriumGain_nonneg (G : GameParams) {xHat : StationaryProfile G.K}
    (hx : IsStationaryNE G xHat) (n : Fin 3)
    (y : {s : State G.K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1)
    (s₀ : State G.K) :
    0 ≤ equilibriumGain G xHat n y hy s₀ := by
  rw [isStationaryNE_def] at hx
  exact sub_nonneg.mpr (hx n s₀ y hy)

/-- At any stationary Nash equilibrium $\widehat{\mathbf{x}}$, player $n$'s uniform-play regret
$\widetilde{\delta V}_n(\mathbf{s}_0) \ge 0$. -/
theorem uniformRegret_nonneg (G : GameParams) {xHat : StationaryProfile G.K}
    (hx : IsStationaryNE G xHat) (n : Fin 3) (s₀ : State G.K) :
    0 ≤ uniformRegret G xHat n s₀ :=
  equilibriumGain_nonneg G hx n (fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) s₀

/-! ### Joint Non-Vacuity Witness -/

private lemma joint_domain_stationaryNE_of_params (G : GameParams) (hK3 : G.K = 3)
    (hp1 : G.p₁ = 3 / 4) (hp2 : G.p₂ = 2 / 3) (hp3 : G.p₃ = 1 / 2) :
    let xHat : StationaryProfile G.K := k3OptProfile G hK3
    IsDeterministicStrategy xHat.toStrategyProfile ∧
    IsStationaryNE G xHat ∧
    bellmanResidual G xHat = 0 ∧
    0 < uniformRegret G xHat 0 (hK3 ▸ state3_111.1) := by
  let xHat : StationaryProfile G.K := k3OptProfile G hK3
  have hne : IsStationaryNE G xHat := isStationaryNE_k3OptProfile G hK3
  let y1 : {s : State G.K // IsInterior s} → ℝ := fun _ ↦ 1
  let hy1 : ∀ s, y1 s ∈ Set.Icc 0 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hxHat1 : xHat.x₁ (hK3 ▸ state3_111) = 1 := by
    have h0 := (isStationaryNE_def G xHat).mp hne 0 (hK3 ▸ state3_111.1) y1 hy1
    rw [v1_111_factored G hK3, v1_111_factored G hK3] at h0
    simp only [StationaryProfile.update_zero, y1] at h0
    rw [hp1, hp2, hp3] at h0
    simp only [div_eq_mul_inv] at h0
    norm_num at h0
    have hge1 : 1 ≤ xHat.x₁ (hK3 ▸ state3_111) := by linarith
    exact le_antisymm (xHat.hx₁ (hK3 ▸ state3_111)).2 hge1
  have hu1 : (uniformDeviationProfile xHat 0).x₁ (hK3 ▸ state3_111) = 1 / 2 := by
    rw [← StationaryProfile.coord_zero, uniformDeviationProfile_coord_self]
  have hu2 :
      (uniformDeviationProfile xHat 0).x₂ (hK3 ▸ state3_111) = xHat.x₂ (hK3 ▸ state3_111) := by
    rw [← StationaryProfile.coord_one, uniformDeviationProfile_coord_of_ne xHat (by decide),
      StationaryProfile.coord_one]
  have hu3 :
      (uniformDeviationProfile xHat 0).x₃ (hK3 ▸ state3_111) = xHat.x₃ (hK3 ▸ state3_111) := by
    rw [← StationaryProfile.coord_two, uniformDeviationProfile_coord_of_ne xHat (by decide),
      StationaryProfile.coord_two]
  refine ⟨isDeterministicStrategy_k3OptProfile G hK3,
    hne,
    (isStationaryNE_iff_bellmanResidual_eq_zero G xHat).mp hne, ?_⟩
  rw [uniformRegret_def, v1_111_factored G hK3 xHat,
    v1_111_factored G hK3 (uniformDeviationProfile xHat 0),
    hu1, hu2, hu3, hxHat1, hp1, hp2, hp3, div_eq_mul_inv, div_eq_mul_inv]
  norm_num
  linarith

/-- Concrete joint non-vacuity witness on a non-degenerate three-gambler ruin game
($K = 3$, $p_1 = 3/4$, $p_2 = 2/3$, $p_3 = 1/2$): $\widehat{\mathbf{x}}$ is a deterministic
stationary Nash equilibrium with zero Bellman residual $J(\widehat{\mathbf{x}}) = 0$ and strictly
positive uniform-play regret $\widetilde{\delta V}_1(1, 1, 1) > 0$. -/
theorem exists_joint_domain_stationaryNE :
    ∃ (G : GameParams) (xHat : StationaryProfile G.K) (s₀ : State G.K),
      G.K = 3 ∧
      IsDeterministicStrategy xHat.toStrategyProfile ∧
      IsStationaryNE G xHat ∧
      bellmanResidual G xHat = 0 ∧
      0 < uniformRegret G xHat 0 s₀ := by
  let G : GameParams :=
    { p₁ := 3 / 4
      p₂ := 2 / 3
      p₃ := 1 / 2
      hp₁ := by norm_num
      hp₂ := by norm_num
      hp₃ := by norm_num
      K := 3
      hK := le_rfl }
  obtain ⟨hdet, hne, hres, hreg⟩ :=
    joint_domain_stationaryNE_of_params G rfl rfl rfl rfl
  exact ⟨G, k3OptProfile G rfl, state3_111.1, rfl, hdet, hne, hres, hreg⟩

end Papers.arxiv_2406_07878
