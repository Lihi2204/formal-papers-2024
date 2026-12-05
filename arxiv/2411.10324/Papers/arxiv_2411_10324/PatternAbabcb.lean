module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.Model
public import Papers.arxiv_2411_10324.PatternAbabcb.Certificates
public import Papers.arxiv_2411_10324.PatternAbabcb.Algebra
public import Papers.arxiv_2411_10324.PatternAbabcb.Homography
public import Papers.arxiv_2411_10324.PatternAbabcb.Trajectory
public import Papers.arxiv_2411_10324.PatternAbabcb.Identities
public import Papers.arxiv_2411_10324.PatternAbabcb.Continuity

/-!
# Main Theorem for the Asymmetric `ababcb` Pattern (`THEORPatteAsyme`)

Complete formalization of Theorem `THEORPatteAsyme` from Section 3 of the source paper:

1. **Existence and exact classification (`0 < r < 1`)**: Self-similar initial data
   `(p 0 = !₂[1, 0, x], q 0 = !₂[-1, u, v])` generating six binary collisions `a, b, a, b, c, b`
   with `q 6 = λ • q 0` (`λ > 0`) and `p 6 = μ • p 0` (`μ > 0`) exist if and only if
   `r < ababcbCritR` (`5 - 2√6`), and on `(0, ababcbCritR)` there are exactly two solutions
   corresponding to `λ = ababcbUpperLam r` (`μ = ababcbLowerLam r`) and
   `λ = ababcbLowerLam r` (`μ = ababcbUpperLam r`), with explicit `(u, v, x)`.
   We also prove the scale-normalization theorem for arbitrary unnormalized self-similar data.
2. **Full periodic orbits, collapse, and divergence**: Iterated scaling of the 6-step block yields
   an infinite periodic trajectory `GeneratesCollisionPattern r p q dt ababcbSeq` of period `6`
   on both branches; the upper branch satisfies `HasInelasticCollapse r p q dt` (`μ < λ`),
   while the lower branch diverges (`¬ HasInelasticCollapse r p q dt`, `λ < μ`).
3. **Instability on `(0, 5 - 2√6)`**: On the upper branch the fixed point `x_+` of the position
   homography `ababcbFixedPtMap` is strictly repelling (`1 < f'(x_+)` with explicit topological
   escape of arbitrarily nearby perturbations), while on the lower branch `λ_lo < λ_up` so
   arbitrarily small velocity perturbations toward the dominant eigenvector grow exponentially
   relative to `λ_lo ^ n` and converge directionally to the upper eigenvector.
4. **Source discrepancy counterexamples**: Disproofs of the misprint `c > 0 for r > 5 - 2√6`
   (`asymmetric_patterns_eleni.tex:240`), the `q = 1 ↔ d^2 + 4bc = 0` criterion and its claim of
   non-vanishing below `5 - 2√6` (`:303`), and the reciprocal stability inequality `|q| > 1` vs
   `|q| < 1` (`:300–313`).

All results hold under standard Lean axioms.

## Source correspondence

- `asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`):
  Theorem `\label{THEORPatteAsyme}` (lines 37–72) and Steps 1–4 (lines 77–320).

## Formalization Notes

- `asymmetric_patterns_eleni.tex:240`: `c > 0` misprint for `c < 0` on `r > 5 - 2√6`.
- `asymmetric_patterns_eleni.tex:300–313`: `q = (cx_+ + d)/(cx_- + d)` is `f'(x_+)⁻¹`, so
  `0 < q < 1 < f'(x_+)` on the upper branch and `0 < f'(x_+) < 1 < q` on the lower branch;
  and `q = 1` corresponds to `(a - d)^2 + 4bc = 0`, whereas `d^2 + 4bc = 0` actually occurs on
  the middle branch below `5 - 2√6`.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2411_10324

section DefinitionsAndNormalization

/-- The six-step collision block `a, b, a, b, c, b`. -/
def ababcbBlock : Fin 6 → CollisionType
  | 0 => .a
  | 1 => .b
  | 2 => .a
  | 3 => .b
  | 4 => .c
  | 5 => .b

@[simp, grind =] theorem ababcbBlock_zero : ababcbBlock 0 = .a := by rfl
@[simp, grind =] theorem ababcbBlock_one : ababcbBlock 1 = .b := by rfl
@[simp, grind =] theorem ababcbBlock_two : ababcbBlock 2 = .a := by rfl
@[simp, grind =] theorem ababcbBlock_three : ababcbBlock 3 = .b := by rfl
@[simp, grind =] theorem ababcbBlock_four : ababcbBlock 4 = .c := by rfl
@[simp, grind =] theorem ababcbBlock_five : ababcbBlock 5 = .b := by rfl

/-- Infinite periodic collision sequence `(a, b, a, b, c, b, ...)`. -/
def ababcbSeq (k : ℕ) : CollisionType := ababcbBlock ⟨k % 6, Nat.mod_lt k (by decide)⟩

theorem ababcbSeq_def (k : ℕ) :
    ababcbSeq k = ababcbBlock ⟨k % 6, Nat.mod_lt k (by decide)⟩ := by rfl

@[simp] theorem ababcbSeq_add_six (k : ℕ) : ababcbSeq (k + 6) = ababcbSeq k := by
  simp [ababcbSeq_def, Nat.add_mod_right]

theorem ababcbSeq_periodic : IsEventuallyPeriodicPattern ababcbSeq 6 0 := by
  rw [isEventuallyPeriodicPattern_def]
  exact ⟨by decide, fun i _ ↦ ababcbSeq_add_six i⟩

private lemma ababcbStepP0_eq (x : ℝ) : ababcbStepP0 x = !₂[1, 0, x] := by
  ext i; fin_cases i <;> simp

private lemma ababcbStepQ0_eq (u v : ℝ) : ababcbStepQ0 u v = !₂[-1, u, v] := by
  ext i; fin_cases i <;> simp

/-- Normalized self-similar 6-step `ababcb` binary collision data with parameter `r`,
velocity scaling `lam > 0`, position scaling `μ > 0`, initial velocity `!₂[-1, u, v]`, and
initial position `!₂[1, 0, x]`. -/
def IsAbabcbSelfSimilarData (r lam μ u v x : ℝ) : Prop :=
  0 < lam ∧ 0 < μ ∧ HasNoTripleContact !₂[1, 0, x] ∧
    ∃ p q : Fin 7 → EuclideanSpace ℝ (Fin 3), ∃ dt : Fin 6 → ℝ,
      p 0 = !₂[1, 0, x] ∧ q 0 = !₂[-1, u, v] ∧
      (∀ i : Fin 6, IsBinaryCollisionStep r (ababcbBlock i)
        (p i.castSucc) (q i.castSucc) (p i.succ) (q i.succ) (dt i)) ∧
      q 6 = lam • q 0 ∧ p 6 = μ • p 0

theorem isAbabcbSelfSimilarData_def (r lam μ u v x : ℝ) :
    IsAbabcbSelfSimilarData r lam μ u v x ↔
      0 < lam ∧ 0 < μ ∧ HasNoTripleContact !₂[1, 0, x] ∧
        ∃ p q : Fin 7 → EuclideanSpace ℝ (Fin 3), ∃ dt : Fin 6 → ℝ,
          p 0 = !₂[1, 0, x] ∧ q 0 = !₂[-1, u, v] ∧
          (∀ i : Fin 6, IsBinaryCollisionStep r (ababcbBlock i)
            (p i.castSucc) (q i.castSucc) (p i.succ) (q i.succ) (dt i)) ∧
          q 6 = lam • q 0 ∧ p 6 = μ • p 0 := by
  exact Iff.rfl

/-- Unnormalized self-similar 6-step `ababcb` binary collision data starting from a non-triple
`.b`-contact configuration `(p₀, q₀)` with `q₀ 0 < 0` reduces by scaling invariance to
`IsAbabcbSelfSimilarData`. -/
theorem isAbabcbSelfSimilarData_of_unnormalized {r lam μ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < μ)
    {p q : Fin 7 → EuclideanSpace ℝ (Fin 3)} {dt : Fin 6 → ℝ}
    (hp0_in : InFirstOctant (p 0)) (hp0_b : p 0 1 = 0)
    (hp0_nt : HasNoTripleContact (p 0)) (hq0_neg : q 0 0 < 0)
    (hstep : ∀ i : Fin 6, IsBinaryCollisionStep r (ababcbBlock i)
      (p i.castSucc) (q i.castSucc) (p i.succ) (q i.succ) (dt i))
    (hq6 : q 6 = lam • q 0) (hp6 : p 6 = μ • p 0) :
    IsAbabcbSelfSimilarData r lam μ
      (q 0 1 / (-q 0 0)) (q 0 2 / (-q 0 0)) (p 0 2 / p 0 0) := by
  have hp0_nt' := (hasNoTripleContact_iff (p 0)).mp hp0_nt
  have hp0_in' := (inFirstOctant_iff (p 0)).mp hp0_in
  have hp0_ne : p 0 0 ≠ 0 := fun h0 ↦ hp0_nt'.1 ⟨h0, hp0_b⟩
  have hp0_pos : 0 < p 0 0 := lt_of_le_of_ne hp0_in'.1 hp0_ne.symm
  have hnq : 0 < -q 0 0 := neg_pos.mpr hq0_neg
  set α : ℝ := (p 0 0)⁻¹
  set β : ℝ := (-q 0 0)⁻¹
  have hα : 0 < α := inv_pos.mpr hp0_pos
  have hβ : 0 < β := inv_pos.mpr hnq
  have hp0_eq : α • p 0 = !₂[1, 0, p 0 2 / p 0 0] := by
    ext i; fin_cases i
    · simp [α, inv_mul_cancel₀ hp0_pos.ne']
    · simp [hp0_b]
    · simp [α, div_eq_inv_mul]
  have hq0_eq : β • q 0 = !₂[-1, q 0 1 / (-q 0 0), q 0 2 / (-q 0 0)] := by
    ext i; fin_cases i
    · have : β * q 0 0 = -1 := by
        calc β * q 0 0 = -((-q 0 0)⁻¹ * (-q 0 0)) := by dsimp [β]; ring
          _ = -1 := by rw [inv_mul_cancel₀ hnq.ne']
      simpa using this
    · simp [β, div_eq_inv_mul]
    · simp [β, div_eq_inv_mul]
  have hnt' : HasNoTripleContact !₂[1, 0, p 0 2 / p 0 0] := by
    refine (hasNoTripleContact_iff _).mpr ⟨by intro ⟨h0, _⟩; norm_num at h0, fun ⟨_, h2⟩ ↦ ?_⟩
    simp at h2; exact hp0_nt'.2 ⟨hp0_b, h2.resolve_right hp0_pos.ne'⟩
  refine ⟨hlam, hmu, hnt', fun k ↦ α • p k, fun k ↦ β • q k, fun i ↦ (α / β) * dt i,
    hp0_eq, hq0_eq, fun i ↦ (hstep i).smul hα hβ (ababcbBlock i), ?_, ?_⟩
  · dsimp only; rw [hq6, smul_comm]
  · dsimp only; rw [hp6, smul_comm]

end DefinitionsAndNormalization

section ClassificationAndOrbits

/-- Explicit identity `ababcbUExpr = ababcbU` and `ababcbVExpr = ababcbV`. -/
theorem ababcbUExpr_eq_ababcbU (r lam : ℝ) : ababcbUExpr r lam = ababcbU r lam := by
  rw [ababcbUExpr_apply, ababcbU_apply, ababcbEigDenExpr_apply, ababcbEigDen_apply]

theorem ababcbVExpr_eq_ababcbV (r lam : ℝ) : ababcbVExpr r lam = ababcbV r lam := by
  rw [ababcbVExpr_apply, ababcbV_apply, ababcbEigDenExpr_apply, ababcbEigDen_apply]

private lemma selfSimilar_steps_and_constraints {r lam μ u v x : ℝ}
    (h : IsAbabcbSelfSimilarData r lam μ u v x) :
    0 < x ∧ 0 < u ∧
    ababcbStepQ1 r u v 1 < 0 ∧ ababcbStepQ2 r u v 0 < 0 ∧
    ababcbStepQ3 r u v 1 < 0 ∧ ababcbStepQ4 r u v 2 < 0 ∧ ababcbStepQ5 r u v 1 < 0 ∧
    ababcbOp r !₂[-1, u, v] = lam • !₂[-1, u, v] ∧
    ababcbCharPolyNum r lam = 0 ∧
    ababcbStepP6 r u v x 0 = μ ∧ ababcbStepP6 r u v x 2 = μ * x := by
  rcases h with ⟨hlam, hmu, hnt, p, q, dt, hp0, hq0, hstep, hq6, hp6⟩
  have hx_nonneg : 0 ≤ x := by
    have := (isBinaryCollisionStep_iff r .a (p 0) (q 0) (p 1) (q 1) (dt 0)).mp (hstep 0)
    have h0 := ((inFirstOctant_iff _).mp this.1).2.2
    rw [hp0] at h0; simpa using h0
  have hx_ne : x ≠ 0 := fun hx0 ↦
    ((hasNoTripleContact_iff _).mp hnt).2 ⟨by simp, by simpa using hx0⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg hx_ne.symm
  have h0_iff := (isBinaryCollisionStep_iff r .a (p 0) (q 0) (p 1) (q 1) (dt 0)).mp (hstep 0)
  have hu_pos : 0 < u := by
    have := h0_iff.2.1 1 (by simp [hp0])
    simpa [hq0] using this
  have hp0_eq : p 0 = ababcbStepP0 x := hp0.trans (ababcbStepP0_eq x).symm
  have hq0_eq : q 0 = ababcbStepQ0 u v := hq0.trans (ababcbStepQ0_eq u v).symm
  have hq1_eq : q 1 = ababcbStepQ1 r u v := by
    rw [h0_iff.2.2.2.2.2.2.2, hq0_eq, ababcbStepQ1_def]
  have hp1_eq : p 1 = ababcbStepP1 r u v x := by
    rw [h0_iff.2.2.2.2.2.1, h0_iff.2.2.2.2.1, hp0_eq, hq0_eq, ababcbStepP1_def]
    simp only [CollisionType.pairIndex_a]
  have h1_iff := (isBinaryCollisionStep_iff r .b (p 1) (q 1) (p 2) (q 2) (dt 1)).mp (hstep 1)
  have hq11_neg : ababcbStepQ1 r u v 1 < 0 := by
    simpa [hq1_eq] using h1_iff.2.2.2.1
  have hq2_eq : q 2 = ababcbStepQ2 r u v := by
    rw [h1_iff.2.2.2.2.2.2.2, hq1_eq, ababcbStepQ2_def]
  have hp2_eq : p 2 = ababcbStepP2 r u v x := by
    rw [h1_iff.2.2.2.2.2.1, h1_iff.2.2.2.2.1, hp1_eq, hq1_eq, ababcbStepP2_def]
    simp only [CollisionType.pairIndex_b]
  have h2_iff := (isBinaryCollisionStep_iff r .a (p 2) (q 2) (p 3) (q 3) (dt 2)).mp (hstep 2)
  have hq20_neg : ababcbStepQ2 r u v 0 < 0 := by
    simpa [hq2_eq] using h2_iff.2.2.2.1
  have hq3_eq : q 3 = ababcbStepQ3 r u v := by
    rw [h2_iff.2.2.2.2.2.2.2, hq2_eq, ababcbStepQ3_def]
  have hp3_eq : p 3 = ababcbStepP3 r u v x := by
    rw [h2_iff.2.2.2.2.2.1, h2_iff.2.2.2.2.1, hp2_eq, hq2_eq, ababcbStepP3_def]
    simp only [CollisionType.pairIndex_a]
  have h3_iff := (isBinaryCollisionStep_iff r .b (p 3) (q 3) (p 4) (q 4) (dt 3)).mp (hstep 3)
  have hq31_neg : ababcbStepQ3 r u v 1 < 0 := by
    simpa [hq3_eq] using h3_iff.2.2.2.1
  have hq4_eq : q 4 = ababcbStepQ4 r u v := by
    rw [h3_iff.2.2.2.2.2.2.2, hq3_eq, ababcbStepQ4_def]
  have hp4_eq : p 4 = ababcbStepP4 r u v x := by
    rw [h3_iff.2.2.2.2.2.1, h3_iff.2.2.2.2.1, hp3_eq, hq3_eq, ababcbStepP4_def]
    simp only [CollisionType.pairIndex_b]
  have h4_iff := (isBinaryCollisionStep_iff r .c (p 4) (q 4) (p 5) (q 5) (dt 4)).mp (hstep 4)
  have hq42_neg : ababcbStepQ4 r u v 2 < 0 := by
    simpa [hq4_eq] using h4_iff.2.2.2.1
  have hq5_eq : q 5 = ababcbStepQ5 r u v := by
    rw [h4_iff.2.2.2.2.2.2.2, hq4_eq, ababcbStepQ5_def]
  have hp5_eq : p 5 = ababcbStepP5 r u v x := by
    rw [h4_iff.2.2.2.2.2.1, h4_iff.2.2.2.2.1, hp4_eq, hq4_eq, ababcbStepP5_def]
    simp only [CollisionType.pairIndex_c]
  have h5_iff := (isBinaryCollisionStep_iff r .b (p 5) (q 5) (p 6) (q 6) (dt 5)).mp (hstep 5)
  have hq51_neg : ababcbStepQ5 r u v 1 < 0 := by
    simpa [hq5_eq] using h5_iff.2.2.2.1
  have hq6_eq : q 6 = ababcbStepQ6 r u v := by
    rw [h5_iff.2.2.2.2.2.2.2, hq5_eq, ababcbStepQ6_def]
  have hp6_eq : p 6 = ababcbStepP6 r u v x := by
    rw [h5_iff.2.2.2.2.2.1, h5_iff.2.2.2.2.1, hp5_eq, hq5_eq, ababcbStepP6_def]
    simp only [CollisionType.pairIndex_b]
  have hop_eq : ababcbStepQ6 r u v = ababcbOp r !₂[-1, u, v] := by
    simp [ababcbStepQ6_def, ababcbStepQ5_def, ababcbStepQ4_def, ababcbStepQ3_def,
      ababcbStepQ2_def, ababcbStepQ1_def, ababcbStepQ0_eq, ababcbOp_eq_comp]
  have heig : ababcbOp r !₂[-1, u, v] = lam • !₂[-1, u, v] := by
    rw [← hop_eq, ← hq6_eq, hq6, hq0]
  have hne0 : (!₂[-1, u, v] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0; have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0; norm_num at this
  have hcp := ababcbCharPolyNum_eq_zero_of_eigenvec hne0 heig
  have hp60 : ababcbStepP6 r u v x 0 = μ := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) (hp6_eq.symm.trans hp6)
    simpa [hp0] using this
  have hp62 : ababcbStepP6 r u v x 2 = μ * x := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) (hp6_eq.symm.trans hp6)
    simpa [hp0] using this
  exact ⟨hx_pos, hu_pos, hq11_neg, hq20_neg, hq31_neg, hq42_neg, hq51_neg, heig, hcp, hp60, hp62⟩

private lemma fixedPt_quad_of_selfSimilar {r lam μ u v x : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : IsAbabcbSelfSimilarData r lam μ u v x)
    (hden : ababcbEigDen r lam ≠ 0) :
    u = ababcbUExpr r lam ∧ v = ababcbVExpr r lam ∧
      ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x - ababcbB r lam = 0 := by
  obtain ⟨_, hu_pos, hq1, hq2, hq3, hq4, _, heig, _, hp60, hp62⟩ :=
    selfSimilar_steps_and_constraints h
  obtain ⟨hu_eq, hv_eq⟩ := eq_ababcbU_and_ababcbV_of_eigenvec hr hden heig
  have hu' : u = ababcbUExpr r lam := hu_eq.trans (ababcbUExpr_eq_ababcbU r lam).symm
  have hv' : v = ababcbVExpr r lam := hv_eq.trans (ababcbVExpr_eq_ababcbV r lam).symm
  have hden' : ababcbEigDenExpr r lam ≠ 0 := by
    simpa [ababcbEigDenExpr_apply, ababcbEigDen_apply] using hden
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.2.ne
  have hrn1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hlam : lam ≠ 0 := h.1.ne'
  have hmu : μ ≠ 0 := h.2.1.ne'
  obtain ⟨eu, eq1, eq2, eq3, eq4, _⟩ := ababcbStepQ_coords_expr hrn1 hden'
  rw [← hu'] at eu eq1 eq2 eq3 eq4
  rw [← hv'] at eq1 eq2 eq3 eq4
  have huc : ababcbVelUCore r lam ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_div] at eu; linarith
  have hq1c : ababcbVelQ1Core r lam ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_div] at eq1; linarith
  have hq2c : ababcbVelQ2Core r lam ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at eq2; linarith
  have hq3c : ababcbVelQ3Core r lam ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at eq3; linarith
  have hq4c : ababcbVelQ4Core r lam ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, zero_div] at eq4; linarith
  obtain ⟨_, _, hhom⟩ := ababcbStepP6_coords_and_homog (x := x) hr1 hrn1 hlam hden' huc
    hq1c hq2c hq3c hq4c
  rw [← hu', ← hv', hp60, hp62] at hhom
  refine ⟨hu', hv', ?_⟩
  apply mul_left_cancel₀ hmu
  rw [mul_zero]; linear_combination hhom

/-- Non-existence of self-similar `ababcb` initial data for `r ∈ [ababcbCritR, 1)`. -/
theorem not_isAbabcbSelfSimilarData_of_ge_critR {r lam μ u v x : ℝ}
    (hr : r ∈ Set.Ico ababcbCritR 1) (h : IsAbabcbSelfSimilarData r lam μ u v x) : False := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨ababcbCritR_pos.trans_le hr.1, hr.2⟩
  obtain ⟨hx_pos, hu_pos, _, hq2, _, _, _, heig, hcp, hp60, _⟩ :=
    selfSimilar_steps_and_constraints h
  have hcp64 : ababcbCp64 r lam = 0 := by
    simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using hcp
  rcases hr.1.eq_or_lt with rfl | hr_gt
  · by_cases hmid : lam = ababcbCritR ^ 2
    · rw [hmid] at heig
      linarith [ababcbCritR_middle_eigenvec_u_neg heig]
    · have hden : ababcbEigDen ababcbCritR lam ≠ 0 := by
        rw [ne_eq, ababcbEigDen_ababcbCritR_eq_zero_iff]; exact hmid
      obtain ⟨_, _, hfix⟩ := fixedPt_quad_of_selfSimilar hr01 h hden
      linarith [(ababcbCritR_nonmiddle_no_nonneg_fixedPt hcp64 hmid).2.2.2 x hx_pos.le]
  · have hden : ababcbEigDen r lam ≠ 0 :=
      ababcbEigDen_ne_zero_of_ne_critR hr01 hr_gt.ne' hcp
    obtain ⟨hu_eq, hv_eq, hfix⟩ := fixedPt_quad_of_selfSimilar hr01 h hden
    by_cases hdbl : r = ababcbDoubleRootR
    · subst hdbl
      obtain ⟨_, _, _, _, hq2_pos, _, _⟩ :=
        ababcb_doubleRootR_infeasible h.1 hcp64 hx_pos.le hfix
      rw [← hu_eq, ← hv_eq] at hq2_pos
      linarith
    · exact ababcb_no_fixedPt_of_mem_Ioo_ne_doubleRootR ⟨hr_gt, hr.2⟩ hdbl hcp64 hx_pos.le hfix

private lemma build_block_of_signs {r lam u v x μ : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hmu : 0 < μ) (hx : 0 < x) (hu : 0 < u)
    (hq1 : ababcbStepQ1 r u v 1 < 0) (hq2 : ababcbStepQ2 r u v 0 < 0)
    (hq3 : ababcbStepQ3 r u v 1 < 0) (hq4 : ababcbStepQ4 r u v 2 < 0)
    (hq5 : ababcbStepQ5 r u v 1 < 0)
    (hp10 : ababcbStepP1 r u v x 0 = 0) (hp11 : ababcbStepP1 r u v x 1 = u)
    (hp12 : 0 < ababcbStepP1 r u v x 2)
    (hp20 : 0 < ababcbStepP2 r u v x 0) (hp21 : ababcbStepP2 r u v x 1 = 0)
    (hp22 : 0 < ababcbStepP2 r u v x 2)
    (hp30 : ababcbStepP3 r u v x 0 = 0) (hp31 : 0 < ababcbStepP3 r u v x 1)
    (hp32 : 0 < ababcbStepP3 r u v x 2)
    (hp40 : 0 < ababcbStepP4 r u v x 0) (hp41 : ababcbStepP4 r u v x 1 = 0)
    (hp42 : 0 < ababcbStepP4 r u v x 2)
    (hp50 : 0 < ababcbStepP5 r u v x 0) (hp51 : 0 < ababcbStepP5 r u v x 1)
    (hp52 : ababcbStepP5 r u v x 2 = 0)
    (hp60 : ababcbStepP6 r u v x 0 = μ) (hp61 : ababcbStepP6 r u v x 1 = 0)
    (hp62 : ababcbStepP6 r u v x 2 = μ * x)
    (hq6_eq : ababcbStepQ6 r u v = lam • ababcbStepQ0 u v) :
    IsAbabcbSelfSimilarData r lam μ u v x := by
  have hnt : HasNoTripleContact !₂[1, 0, x] :=
    (hasNoTripleContact_iff _).mpr
      ⟨by intro ⟨h0, _⟩; norm_num at h0, fun ⟨_, h2⟩ ↦ by simp at h2; linarith⟩
  let p : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
    ![ababcbStepP0 x, ababcbStepP1 r u v x, ababcbStepP2 r u v x, ababcbStepP3 r u v x,
      ababcbStepP4 r u v x, ababcbStepP5 r u v x, ababcbStepP6 r u v x]
  let q : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
    ![ababcbStepQ0 u v, ababcbStepQ1 r u v, ababcbStepQ2 r u v, ababcbStepQ3 r u v,
      ababcbStepQ4 r u v, ababcbStepQ5 r u v, ababcbStepQ6 r u v]
  let dt : Fin 6 → ℝ :=
    ![-ababcbStepP0 x 0 / ababcbStepQ0 u v 0,
      -ababcbStepP1 r u v x 1 / ababcbStepQ1 r u v 1,
      -ababcbStepP2 r u v x 0 / ababcbStepQ2 r u v 0,
      -ababcbStepP3 r u v x 1 / ababcbStepQ3 r u v 1,
      -ababcbStepP4 r u v x 2 / ababcbStepQ4 r u v 2,
      -ababcbStepP5 r u v x 1 / ababcbStepQ5 r u v 1]
  have hq1_0 : 0 < ababcbStepQ1 r u v 0 := by simp [ababcbStepQ1_def, hr]
  have hq2_1 : 0 < ababcbStepQ2 r u v 1 := by
    simp only [ababcbStepQ2_def, collisionOp_b_one]; nlinarith
  have hq3_0 : 0 < ababcbStepQ3 r u v 0 := by
    simp only [ababcbStepQ3_def, collisionOp_a_zero]; nlinarith
  have hq4_1 : 0 < ababcbStepQ4 r u v 1 := by
    simp only [ababcbStepQ4_def, collisionOp_b_one]; nlinarith
  have hq5_2 : 0 < ababcbStepQ5 r u v 2 := by
    simp only [ababcbStepQ5_def, collisionOp_c_two]; nlinarith
  refine ⟨hlam, hmu, hnt, p, q, dt, ababcbStepP0_eq x, ababcbStepQ0_eq u v, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · change IsBinaryCollisionStep r .a (ababcbStepP0 x) (ababcbStepQ0 u v)
        (ababcbStepP1 r u v x) (ababcbStepQ1 r u v) (-ababcbStepP0 x 0 / ababcbStepQ0 u v 0)
      rw [isBinaryCollisionStep_iff, inFirstOctant_iff]
      simp only [CollisionType.pairIndex_a]
      refine ⟨⟨by simp, by simp, by simp [hx.le]⟩, ?_,
        by simp, by simp, trivial, ababcbStepP1_def r u v x, ?_, ababcbStepQ1_def r u v⟩
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          ababcbStepP0_zero, ababcbStepP0_one, ababcbStepP0_two, ababcbStepQ0_zero,
          ababcbStepQ0_one, ababcbStepQ0_two] at hj ⊢
        · norm_num at hj
        · exact hu
        · linarith
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · exact absurd rfl hj
        · rw [hp11]; exact hu
        · exact hp12
    · change IsBinaryCollisionStep r .b (ababcbStepP1 r u v x) (ababcbStepQ1 r u v)
        (ababcbStepP2 r u v x) (ababcbStepQ2 r u v)
        (-ababcbStepP1 r u v x 1 / ababcbStepQ1 r u v 1)
      rw [isBinaryCollisionStep_iff, inFirstOctant_iff]
      simp only [CollisionType.pairIndex_b]
      refine ⟨⟨hp10.symm.le, by rw [hp11]; exact hu.le, hp12.le⟩, ?_,
        by rw [hp11]; exact hu, hq1, trivial, ababcbStepP2_def r u v x, ?_, ababcbStepQ2_def r u v⟩
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
        · exact hq1_0
        · linarith
        · linarith
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · exact hp20
        · exact absurd rfl hj
        · exact hp22
    · change IsBinaryCollisionStep r .a (ababcbStepP2 r u v x) (ababcbStepQ2 r u v)
        (ababcbStepP3 r u v x) (ababcbStepQ3 r u v)
        (-ababcbStepP2 r u v x 0 / ababcbStepQ2 r u v 0)
      rw [isBinaryCollisionStep_iff, inFirstOctant_iff]
      simp only [CollisionType.pairIndex_a]
      refine ⟨⟨hp20.le, hp21.symm.le, hp22.le⟩, ?_,
        hp20, hq2, trivial, ababcbStepP3_def r u v x, ?_, ababcbStepQ3_def r u v⟩
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
        · linarith
        · exact hq2_1
        · linarith
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · exact absurd rfl hj
        · exact hp31
        · exact hp32
    · change IsBinaryCollisionStep r .b (ababcbStepP3 r u v x) (ababcbStepQ3 r u v)
        (ababcbStepP4 r u v x) (ababcbStepQ4 r u v)
        (-ababcbStepP3 r u v x 1 / ababcbStepQ3 r u v 1)
      rw [isBinaryCollisionStep_iff, inFirstOctant_iff]
      simp only [CollisionType.pairIndex_b]
      refine ⟨⟨hp30.symm.le, hp31.le, hp32.le⟩, ?_,
        hp31, hq3, trivial, ababcbStepP4_def r u v x, ?_, ababcbStepQ4_def r u v⟩
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
        · exact hq3_0
        · linarith
        · linarith
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · exact hp40
        · exact absurd rfl hj
        · exact hp42
    · change IsBinaryCollisionStep r .c (ababcbStepP4 r u v x) (ababcbStepQ4 r u v)
        (ababcbStepP5 r u v x) (ababcbStepQ5 r u v)
        (-ababcbStepP4 r u v x 2 / ababcbStepQ4 r u v 2)
      rw [isBinaryCollisionStep_iff, inFirstOctant_iff]
      simp only [CollisionType.pairIndex_c]
      refine ⟨⟨hp40.le, hp41.symm.le, hp42.le⟩, ?_,
        hp42, hq4, trivial, ababcbStepP5_def r u v x, ?_, ababcbStepQ5_def r u v⟩
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
        · linarith
        · exact hq4_1
        · linarith
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · exact hp50
        · exact hp51
        · exact absurd rfl hj
    · change IsBinaryCollisionStep r .b (ababcbStepP5 r u v x) (ababcbStepQ5 r u v)
        (ababcbStepP6 r u v x) (ababcbStepQ6 r u v)
        (-ababcbStepP5 r u v x 1 / ababcbStepQ5 r u v 1)
      rw [isBinaryCollisionStep_iff, inFirstOctant_iff]
      simp only [CollisionType.pairIndex_b]
      refine ⟨⟨hp50.le, hp51.le, hp52.symm.le⟩, ?_,
        hp51, hq5, trivial, ababcbStepP6_def r u v x, ?_, ababcbStepQ6_def r u v⟩
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
        · linarith
        · linarith
        · exact hq5_2
      · intro j hj; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [hp60]; exact hmu
        · exact absurd rfl hj
        · rw [hp62]; exact mul_pos hmu hx
  · change ababcbStepQ6 r u v = lam • ababcbStepQ0 u v; exact hq6_eq
  · change ababcbStepP6 r u v x = μ • ababcbStepP0 x
    ext j; fin_cases j <;> simp [hp60, hp61, hp62]

/-- Existence of the upper-branch self-similar data on `(0, ababcbCritR)`. -/
theorem isAbabcbSelfSimilarData_upper {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let lam := ababcbUpperLam r
    let μ := ababcbLowerLam r
    IsAbabcbSelfSimilarData r lam μ (ababcbUExpr r lam) (ababcbVExpr r lam)
      (ababcbFixedPtPlus r lam) := by
  dsimp only
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hlam : 0 < ababcbUpperLam r := ababcbUpperLam_pos hr01
  have hs := ababcbUpper_signs_of_mem_Ioo_crit hr
  rcases hs with ⟨_, _, _, _, _, hx, _, _, hden, hu, hq1, hq2, hq3, hq4, hq5, hp42, hp50, hp10,
    hp11, hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32, _, _, hmu_eq, _,
    hmu0, _, _, hp60, _, hp61, hp62, _⟩
  have hcp : ababcbCp64 r (ababcbUpperLam r) = 0 := by
    simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using
      ababcbCharPolyNum_ababcbUpperLam hr01
  have hq6 := ababcbStepQ6_eq_smul (by linarith [hr.1])
    (by simpa [ababcbEigDenExpr_apply] using hden.ne') hcp
  rw [hmu_eq] at hmu0 hp60 hp62
  exact build_block_of_signs hr.1 hlam hmu0 hx hu hq1 hq2 hq3 hq4 hq5 hp10 hp11 hp12 hp20 hp21
    hp22 hp30 hp31 hp32 hp40 hp41 hp42 hp50 hp51 hp52 hp60 hp61 hp62 hq6

/-- Existence of the lower-branch self-similar data on `(0, ababcbCritR)`. -/
theorem isAbabcbSelfSimilarData_lower {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let lam := ababcbLowerLam r
    let μ := ababcbUpperLam r
    IsAbabcbSelfSimilarData r lam μ (ababcbUExpr r lam) (ababcbVExpr r lam)
      (ababcbFixedPtPlus r lam) := by
  dsimp only
  have hspec : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
    ⟨hr.1, hr.2.trans ababcbCritR_lt_ababcbSpecSplitR⟩
  have hlam : 0 < ababcbLowerLam r := ababcbLowerLam_pos hspec
  have hs := ababcbLower_signs_of_mem_Ioo_crit hr
  rcases hs with ⟨_, _, _, _, _, hx, _, _, hden, hu, hq1, hq2, hq3, hq4, hq5, hp42, hp50, hp10,
    hp11, hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32, _, _, hmu_eq, _,
    hmu0, _, _, _, hp60, _, hp61, hp62, _⟩
  have hcp : ababcbCp64 r (ababcbLowerLam r) = 0 := by
    simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using
      ababcbCharPolyNum_ababcbLowerLam hspec
  have hq6 := ababcbStepQ6_eq_smul (by linarith [hr.1])
    (by simpa [ababcbEigDenExpr_apply] using hden.ne) hcp
  rw [hmu_eq] at hmu0 hp60 hp62
  exact build_block_of_signs hr.1 hlam hmu0 hx hu hq1 hq2 hq3 hq4 hq5 hp10 hp11 hp12 hp20 hp21
    hp22 hp30 hp31 hp32 hp40 hp41 hp42 hp50 hp51 hp52 hp60 hp61 hp62 hq6

/-- Exact classification of all self-similar `ababcb` solutions on `(0, ababcbCritR)`:
only the upper and lower branches occur. -/
theorem isAbabcbSelfSimilarData_iff_branches {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR)
    (lam μ u v x : ℝ) :
    IsAbabcbSelfSimilarData r lam μ u v x ↔
      ((lam = ababcbUpperLam r ∧ μ = ababcbLowerLam r) ∨
        (lam = ababcbLowerLam r ∧ μ = ababcbUpperLam r)) ∧
      u = ababcbUExpr r lam ∧ v = ababcbVExpr r lam ∧ x = ababcbFixedPtPlus r lam := by
  constructor
  · intro h
    have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
    have hspec : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
      ⟨hr.1, hr.2.trans ababcbCritR_lt_ababcbSpecSplitR⟩
    obtain ⟨hx_pos, _, _, _, _, _, _, _, hcp, hp60, _⟩ := selfSimilar_steps_and_constraints h
    have hden : ababcbEigDen r lam ≠ 0 :=
      ababcbEigDen_ne_zero_of_ne_critR hr01 (hr.2.ne) hcp
    obtain ⟨hu_eq, hv_eq, hfix⟩ := fixedPt_quad_of_selfSimilar hr01 h hden
    obtain ⟨_, _, _, _, hset, _⟩ := ababcbCharPolyNum_factor_of_mem_Ioo hspec
    have hmem : lam = ababcbLowerLam r ∨ lam = ababcbMiddleLam r ∨ lam = ababcbUpperLam r := by
      have hm : lam ∈ ({ababcbLowerLam r, ababcbMiddleLam r, ababcbUpperLam r} : Set ℝ) := by
        rw [← hset]; exact hcp
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
    have hnot_mid : lam ≠ ababcbMiddleLam r := fun hm ↦ by
      rw [hm] at hfix; exact ababcbMiddle_no_nonneg_fixedPt hr hx_pos.le hfix
    have hl_or : lam = ababcbUpperLam r ∨ lam = ababcbLowerLam r := by
      rcases hmem with h1 | h2 | h3
      · exact Or.inr h1
      · exact absurd h2 hnot_mid
      · exact Or.inl h3
    have hcp64 : ababcbCp64 r lam = 0 := by
      simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using hcp
    obtain ⟨_, hu_c, hq1_c, hq2_c, hq3_c, hq4_c⟩ := ababcb_velCores_ne_zero_of_mem_Ioo_crit hr hcp64
    have hden' : ababcbEigDenExpr r lam ≠ 0 := by
      simpa [ababcbEigDenExpr_apply, ababcbEigDen_apply] using hden
    obtain ⟨hp60_eq, _, _⟩ := ababcbStepP6_coords_and_homog (x := x)
      (sub_ne_zero.mpr hr01.2.ne) (by linarith [hr.1]) h.1.ne' hden' hu_c hq1_c hq2_c hq3_c hq4_c
    rcases hl_or with rfl | rfl
    · have hs := ababcbUpper_signs_of_mem_Ioo_crit hr
      have hc : 0 < ababcbC r (ababcbUpperLam r) := hs.2.2.2.1
      have hΔ : 0 < ababcbDiscF r (ababcbUpperLam r) := hs.1
      have hxm : ababcbFixedPtMinus r (ababcbUpperLam r) < 0 := hs.2.2.2.2.2.2.1
      have hx_eq : x = ababcbFixedPtPlus r (ababcbUpperLam r) := by
        rcases (ababcbFixedPt_quad_eq_zero_iff hc.ne' hΔ.le).mp hfix with hxp | hxm_eq
        · exact hxp
        · linarith
      have hmu_swap : ababcbP1t6Num r (ababcbUpperLam r)
          (ababcbFixedPtPlus r (ababcbUpperLam r)) / ababcbP1t6Den r (ababcbUpperLam r) =
          ababcbLowerLam r := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hmu_eq : μ = ababcbLowerLam r := by
        rw [← hp60, hu_eq, hv_eq, hp60_eq, hx_eq]; exact hmu_swap
      exact ⟨Or.inl ⟨rfl, hmu_eq⟩, hu_eq, hv_eq, hx_eq⟩
    · have hs := ababcbLower_signs_of_mem_Ioo_crit hr
      have hc : 0 < ababcbC r (ababcbLowerLam r) := hs.2.2.2.1
      have hΔ : 0 < ababcbDiscF r (ababcbLowerLam r) := hs.1
      have hxm : ababcbFixedPtMinus r (ababcbLowerLam r) < 0 := hs.2.2.2.2.2.2.1
      have hx_eq : x = ababcbFixedPtPlus r (ababcbLowerLam r) := by
        rcases (ababcbFixedPt_quad_eq_zero_iff hc.ne' hΔ.le).mp hfix with hxp | hxm_eq
        · exact hxp
        · linarith
      have hmu_swap : ababcbP1t6Num r (ababcbLowerLam r)
          (ababcbFixedPtPlus r (ababcbLowerLam r)) / ababcbP1t6Den r (ababcbLowerLam r) =
          ababcbUpperLam r := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hmu_eq : μ = ababcbUpperLam r := by
        rw [← hp60, hu_eq, hv_eq, hp60_eq, hx_eq]; exact hmu_swap
      exact ⟨Or.inr ⟨rfl, hmu_eq⟩, hu_eq, hv_eq, hx_eq⟩
  · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl, rfl⟩
    · exact isAbabcbSelfSimilarData_upper hr
    · exact isAbabcbSelfSimilarData_lower hr

/-- Existence of self-similar initial data for `ababcb` on `(0, 1)` iff `r < 5 - 2√6`. -/
theorem ababcb_selfSimilar_iff_lt_critR {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ lam μ u v x : ℝ, IsAbabcbSelfSimilarData r lam μ u v x) ↔ r < ababcbCritR := by
  constructor
  · rintro ⟨lam, μ, u, v, x, h⟩
    by_contra hge; push Not at hge
    exact not_isAbabcbSelfSimilarData_of_ge_critR ⟨hge, hr.2⟩ h
  · intro hlt
    exact ⟨ababcbUpperLam r, ababcbLowerLam r, ababcbUExpr r (ababcbUpperLam r),
      ababcbVExpr r (ababcbUpperLam r), ababcbFixedPtPlus r (ababcbUpperLam r),
      isAbabcbSelfSimilarData_upper ⟨hr.1, hlt⟩⟩

private noncomputable def blockP (r u v x : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  ![ababcbStepP0 x, ababcbStepP1 r u v x, ababcbStepP2 r u v x, ababcbStepP3 r u v x,
    ababcbStepP4 r u v x, ababcbStepP5 r u v x, ababcbStepP6 r u v x]

private noncomputable def blockQ (r u v : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  ![ababcbStepQ0 u v, ababcbStepQ1 r u v, ababcbStepQ2 r u v, ababcbStepQ3 r u v,
    ababcbStepQ4 r u v, ababcbStepQ5 r u v, ababcbStepQ6 r u v]

private noncomputable def blockDt (r u v x : ℝ) : Fin 6 → ℝ :=
  ![-ababcbStepP0 x 0 / ababcbStepQ0 u v 0,
    -ababcbStepP1 r u v x 1 / ababcbStepQ1 r u v 1,
    -ababcbStepP2 r u v x 0 / ababcbStepQ2 r u v 0,
    -ababcbStepP3 r u v x 1 / ababcbStepQ3 r u v 1,
    -ababcbStepP4 r u v x 2 / ababcbStepQ4 r u v 2,
    -ababcbStepP5 r u v x 1 / ababcbStepQ5 r u v 1]

private lemma isBinaryCollisionStep_dt_pos {r : ℝ} {ct : CollisionType}
    {p q p' q' : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (h : IsBinaryCollisionStep r ct p q p' q' dt) : 0 < dt :=
  ((isCollisionStep_def _ _ _ _ _ _).mp h.isCollisionStep).1

/-- Full infinite self-similar position sequence generated by repeating a 6-step `ababcb` block. -/
noncomputable def ababcbOrbitP (r μ u v x : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (μ ^ (k / 6)) • blockP r u v x ⟨k % 6, by omega⟩

/-- Full infinite self-similar velocity sequence generated by repeating a 6-step `ababcb` block. -/
noncomputable def ababcbOrbitQ (r lam u v : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (lam ^ (k / 6)) • blockQ r u v ⟨k % 6, by omega⟩

/-- Collision time steps `(dt k)` along the full infinite self-similar `ababcb` trajectory. -/
noncomputable def ababcbOrbitDt (r lam μ u v x : ℝ) (k : ℕ) : ℝ :=
  (μ / lam) ^ (k / 6) * blockDt r u v x ⟨k % 6, by omega⟩

private lemma full_orbit_of_selfSimilar {r lam μ u v x : ℝ}
    (h : IsAbabcbSelfSimilarData r lam μ u v x) :
    GeneratesCollisionPattern r (ababcbOrbitP r μ u v x) (ababcbOrbitQ r lam u v)
      (ababcbOrbitDt r lam μ u v x) ababcbSeq ∧
    (μ < lam → HasInelasticCollapse r (ababcbOrbitP r μ u v x) (ababcbOrbitQ r lam u v)
      (ababcbOrbitDt r lam μ u v x)) ∧
    (lam ≤ μ → ¬ HasInelasticCollapse r (ababcbOrbitP r μ u v x) (ababcbOrbitQ r lam u v)
      (ababcbOrbitDt r lam μ u v x)) := by
  have hlam := h.1; have hmu := h.2.1; have hnt := h.2.2.1
  rcases h.2.2.2 with ⟨p, q, dt, hp0, hq0, hstep, hq6, hp6⟩
  have h0 := (isBinaryCollisionStep_iff r .a (p 0) (q 0) (p 1) (q 1) (dt 0)).mp (hstep 0)
  have h1 := (isBinaryCollisionStep_iff r .b (p 1) (q 1) (p 2) (q 2) (dt 1)).mp (hstep 1)
  have h2 := (isBinaryCollisionStep_iff r .a (p 2) (q 2) (p 3) (q 3) (dt 2)).mp (hstep 2)
  have h3 := (isBinaryCollisionStep_iff r .b (p 3) (q 3) (p 4) (q 4) (dt 3)).mp (hstep 3)
  have h4 := (isBinaryCollisionStep_iff r .c (p 4) (q 4) (p 5) (q 5) (dt 4)).mp (hstep 4)
  have h5 := (isBinaryCollisionStep_iff r .b (p 5) (q 5) (p 6) (q 6) (dt 5)).mp (hstep 5)
  have hp0_eq : p 0 = ababcbStepP0 x := hp0.trans (ababcbStepP0_eq x).symm
  have hq0_eq : q 0 = ababcbStepQ0 u v := hq0.trans (ababcbStepQ0_eq u v).symm
  have hq1 : q 1 = ababcbStepQ1 r u v := by rw [h0.2.2.2.2.2.2.2, hq0_eq, ababcbStepQ1_def]
  have hp1 : p 1 = ababcbStepP1 r u v x := by
    rw [h0.2.2.2.2.2.1, h0.2.2.2.2.1, hp0_eq, hq0_eq, ababcbStepP1_def]
    simp only [CollisionType.pairIndex_a]
  have hq2 : q 2 = ababcbStepQ2 r u v := by rw [h1.2.2.2.2.2.2.2, hq1, ababcbStepQ2_def]
  have hp2 : p 2 = ababcbStepP2 r u v x := by
    rw [h1.2.2.2.2.2.1, h1.2.2.2.2.1, hp1, hq1, ababcbStepP2_def]
    simp only [CollisionType.pairIndex_b]
  have hq3 : q 3 = ababcbStepQ3 r u v := by rw [h2.2.2.2.2.2.2.2, hq2, ababcbStepQ3_def]
  have hp3 : p 3 = ababcbStepP3 r u v x := by
    rw [h2.2.2.2.2.2.1, h2.2.2.2.2.1, hp2, hq2, ababcbStepP3_def]
    simp only [CollisionType.pairIndex_a]
  have hq4 : q 4 = ababcbStepQ4 r u v := by rw [h3.2.2.2.2.2.2.2, hq3, ababcbStepQ4_def]
  have hp4 : p 4 = ababcbStepP4 r u v x := by
    rw [h3.2.2.2.2.2.1, h3.2.2.2.2.1, hp3, hq3, ababcbStepP4_def]
    simp only [CollisionType.pairIndex_b]
  have hq5 : q 5 = ababcbStepQ5 r u v := by rw [h4.2.2.2.2.2.2.2, hq4, ababcbStepQ5_def]
  have hp5 : p 5 = ababcbStepP5 r u v x := by
    rw [h4.2.2.2.2.2.1, h4.2.2.2.2.1, hp4, hq4, ababcbStepP5_def]
    simp only [CollisionType.pairIndex_c]
  have hq6' : q 6 = ababcbStepQ6 r u v := by rw [h5.2.2.2.2.2.2.2, hq5, ababcbStepQ6_def]
  have hp6' : p 6 = ababcbStepP6 r u v x := by
    rw [h5.2.2.2.2.2.1, h5.2.2.2.2.1, hp5, hq5, ababcbStepP6_def]
    simp only [CollisionType.pairIndex_b]
  have hpk : ∀ k : Fin 7, p k = blockP r u v x k := by
    intro k; fin_cases k <;> [exact hp0_eq; exact hp1; exact hp2; exact hp3; exact hp4;
      exact hp5; exact hp6']
  have hqk : ∀ k : Fin 7, q k = blockQ r u v k := by
    intro k; fin_cases k <;> [exact hq0_eq; exact hq1; exact hq2; exact hq3; exact hq4;
      exact hq5; exact hq6']
  have hdtk : ∀ i : Fin 6, dt i = blockDt r u v x i := by
    intro i; fin_cases i
    · exact h0.2.2.2.2.1.trans (by simp [hp0_eq, hq0_eq, blockDt])
    · exact h1.2.2.2.2.1.trans (by simp [hp1, hq1, blockDt])
    · exact h2.2.2.2.2.1.trans (by simp [hp2, hq2, blockDt])
    · exact h3.2.2.2.2.1.trans (by simp [hp3, hq3, blockDt])
    · exact h4.2.2.2.2.1.trans (by simp [hp4, hq4, blockDt])
    · exact h5.2.2.2.2.1.trans (by simp [hp5, hq5, blockDt])
  have hp_wrap : blockP r u v x 6 = μ • blockP r u v x 0 := by rw [← hpk 6, ← hpk 0, hp6]
  have hq_wrap : blockQ r u v 6 = lam • blockQ r u v 0 := by rw [← hqk 6, ← hqk 0, hq6]
  have hsteps_full : ∀ k : ℕ, IsBinaryCollisionStep r (ababcbSeq k)
      (ababcbOrbitP r μ u v x k) (ababcbOrbitQ r lam u v k)
      (ababcbOrbitP r μ u v x (k + 1)) (ababcbOrbitQ r lam u v (k + 1))
      (ababcbOrbitDt r lam μ u v x k) := by
    intro k
    set n := k / 6
    set j := k % 6
    have hj6 : j < 6 := Nat.mod_lt k (Nat.zero_lt_succ 5)
    let jf : Fin 6 := ⟨j, hj6⟩
    have hk_eq : ababcbSeq k = ababcbBlock jf := rfl
    have hstep_j : IsBinaryCollisionStep r (ababcbBlock jf)
        (blockP r u v x jf.castSucc) (blockQ r u v jf.castSucc)
        (blockP r u v x jf.succ) (blockQ r u v jf.succ) (blockDt r u v x jf) := by
      simpa [hpk, hqk, hdtk] using hstep jf
    have hscl := hstep_j.smul (pow_pos hmu n) (pow_pos hlam n) (ababcbBlock jf)
    have hdiv_eq : (μ ^ n / lam ^ n) * blockDt r u v x jf = ababcbOrbitDt r lam μ u v x k := by
      simp [ababcbOrbitDt, div_pow, jf, n, j]
    have hp_lhs : μ ^ n • blockP r u v x jf.castSucc = ababcbOrbitP r μ u v x k := by
      simp [ababcbOrbitP, jf, n, j]
    have hq_lhs : lam ^ n • blockQ r u v jf.castSucc = ababcbOrbitQ r lam u v k := by
      simp [ababcbOrbitQ, jf, n, j]
    have hp_rhs : μ ^ n • blockP r u v x jf.succ = ababcbOrbitP r μ u v x (k + 1) := by
      by_cases hj5 : j = 5
      · have hk1_div : (k + 1) / 6 = n + 1 := by omega
        have hk1_mod : (k + 1) % 6 = 0 := by omega
        have hj_succ : jf.succ = 6 := by ext; simp [jf, hj5]
        simp only [ababcbOrbitP, hk1_div, hk1_mod, hj_succ, hp_wrap, smul_smul, ← pow_succ]
        rfl
      · have hk1_div : (k + 1) / 6 = n := by omega
        have hk1_mod : (k + 1) % 6 = j + 1 := by omega
        simp [ababcbOrbitP, hk1_div, hk1_mod, jf]
    have hq_rhs : lam ^ n • blockQ r u v jf.succ = ababcbOrbitQ r lam u v (k + 1) := by
      by_cases hj5 : j = 5
      · have hk1_div : (k + 1) / 6 = n + 1 := by omega
        have hk1_mod : (k + 1) % 6 = 0 := by omega
        have hj_succ : jf.succ = 6 := by ext; simp [jf, hj5]
        simp only [ababcbOrbitQ, hk1_div, hk1_mod, hj_succ, hq_wrap, smul_smul, ← pow_succ]
        rfl
      · have hk1_div : (k + 1) / 6 = n := by omega
        have hk1_mod : (k + 1) % 6 = j + 1 := by omega
        simp [ababcbOrbitQ, hk1_div, hk1_mod, jf]
    rw [hk_eq, ← hp_lhs, ← hq_lhs, ← hp_rhs, ← hq_rhs, ← hdiv_eq]
    exact hscl
  have hcon0 : HasContact (ababcbOrbitP r μ u v x 0) :=
    (hasContact_iff _).mpr (Or.inr (Or.inl (by simp [ababcbOrbitP, blockP, ababcbStepP0_one])))
  have hnt0 : HasNoTripleContact (ababcbOrbitP r μ u v x 0) := by
    simpa [ababcbOrbitP, blockP, ababcbStepP0_eq] using hnt
  have hgen := generatesCollisionPattern_of_binary hcon0 hnt0 hsteps_full
  refine ⟨hgen, ?_, ?_⟩
  · intro hml
    rw [hasInelasticCollapse_def]
    refine ⟨((generatesCollisionPattern_def _ _ _ _ _).mp hgen).1, ?_⟩
    set M : ℝ := ∑ j : Fin 6, blockDt r u v x j
    have hdt_nn : ∀ i : ℕ, 0 ≤ ababcbOrbitDt r lam μ u v x i := fun i ↦
      (isBinaryCollisionStep_dt_pos (hsteps_full i)).le
    have hle : ∀ i : ℕ, ababcbOrbitDt r lam μ u v x i ≤ M * (μ / lam) ^ (i / 6) := fun i ↦ by
      have hmem : blockDt r u v x ⟨i % 6, Nat.mod_lt i (Nat.zero_lt_succ 5)⟩ ≤ M := by
        refine Finset.single_le_sum (fun j _ ↦ ?_) (Finset.mem_univ _)
        rw [← hdtk]; exact (isBinaryCollisionStep_dt_pos (hstep j)).le
      rw [ababcbOrbitDt, mul_comm ((μ / lam) ^ (i / 6))]
      exact mul_le_mul_of_nonneg_right hmem (pow_nonneg (div_pos hmu hlam).le _)
    have hratio : ‖μ / lam‖ < 1 := by
      rw [Real.norm_of_nonneg (div_pos hmu hlam).le, div_lt_one hlam]; exact hml
    have hgeom : Summable (fun n : ℕ ↦ M * (μ / lam) ^ n) :=
      (summable_geometric_of_norm_lt_one hratio).mul_left M
    have hsum6 : Summable (fun i : ℕ ↦ M * (μ / lam) ^ (i / 6)) := by
      have hfib : (fun n : ℕ ↦ ∑ _j : Fin 6, M * (μ / lam) ^ n) =
          fun n : ℕ ↦ 6 * (M * (μ / lam) ^ n) := by ext n; simp [Finset.sum_const]
      have hsum_blk : Summable (fun n ↦ ∑ _j : Fin 6, M * (μ / lam) ^ n) :=
        hfib ▸ hgeom.mul_left 6
      have hinj : Function.Injective (fun p : ℕ × Fin 6 ↦ 6 * p.1 + p.2.1) := by
        intro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
        dsimp only at heq
        have h1 : a1 = a2 := by omega
        subst h1; congr 1; ext; omega
      have hsurj : Function.Surjective (fun p : ℕ × Fin 6 ↦ 6 * p.1 + p.2.1) := fun i ↦ by
        refine ⟨⟨i / 6, ⟨i % 6, by omega⟩⟩, ?_⟩
        dsimp only; omega
      let e : ℕ × Fin 6 ≃ ℕ := Equiv.ofBijective _ ⟨hinj, hsurj⟩
      rw [← e.summable_iff]
      have heq_f : ((fun i : ℕ ↦ M * (μ / lam) ^ (i / 6)) ∘ ⇑e) =
          fun p : ℕ × Fin 6 ↦ M * (μ / lam) ^ p.1 := by
        ext p
        have he : e p = 6 * p.1 + p.2.1 := rfl
        rw [Function.comp_apply, he, show (6 * p.1 + p.2.1) / 6 = p.1 by omega]
      rw [heq_f]
      exact (summable_prod_of_nonneg fun p ↦ mul_nonneg (Finset.sum_nonneg fun j _ ↦ by
        rw [← hdtk]; exact (isBinaryCollisionStep_dt_pos (hstep j)).le)
        (pow_nonneg (div_pos hmu hlam).le _)).mpr
        ⟨fun n ↦ (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hsum_blk⟩
    exact Summable.of_nonneg_of_le hdt_nn hle hsum6
  · intro hlm hcol
    have hdt0 : 0 < blockDt r u v x 0 := by
      rw [← hdtk]; exact isBinaryCollisionStep_dt_pos (hstep 0)
    have hratio : 1 ≤ μ / lam := (one_le_div hlam).mpr hlm
    have hlb : ∀ n : ℕ, blockDt r u v x 0 ≤ ababcbOrbitDt r lam μ u v x (6 * n) := fun n ↦ by
      have hd : (6 * n) / 6 = n := by omega
      have hm : (6 * n) % 6 = 0 := by omega
      simp only [ababcbOrbitDt, hd, hm]
      exact le_mul_of_one_le_left hdt0.le (one_le_pow₀ hratio)
    have hsub : Summable (fun n : ℕ ↦ ababcbOrbitDt r lam μ u v x (6 * n)) :=
      ((hasInelasticCollapse_def _ _ _ _).mp hcol).2.comp_injective fun a b h ↦ by omega
    have htend := hsub.tendsto_atTop_zero
    have hge : (0 : ℝ) ≥ blockDt r u v x 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hlb)
    linarith

/-- Upper-branch full infinite trajectory collapses in finite time (`HasInelasticCollapse`) and
generates the periodic `ababcb` pattern. -/
theorem ababcb_upper_branch_collapse {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let lam := ababcbUpperLam r
    let μ := ababcbLowerLam r
    let u := ababcbUExpr r lam
    let v := ababcbVExpr r lam
    let x := ababcbFixedPtPlus r lam
    GeneratesCollisionPattern r (ababcbOrbitP r μ u v x) (ababcbOrbitQ r lam u v)
      (ababcbOrbitDt r lam μ u v x) ababcbSeq ∧
    HasInelasticCollapse r (ababcbOrbitP r μ u v x) (ababcbOrbitQ r lam u v)
      (ababcbOrbitDt r lam μ u v x) := by
  dsimp only
  have hdata := isAbabcbSelfSimilarData_upper hr
  have hspec : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
    ⟨hr.1, hr.2.trans ababcbCritR_lt_ababcbSpecSplitR⟩
  have hml : ababcbLowerLam r < ababcbUpperLam r :=
    (ababcbLowerLam_lt_middleLam hspec).trans (ababcbMiddleLam_lt_upperLam hspec)
  obtain ⟨hgen, hcol, _⟩ := full_orbit_of_selfSimilar hdata
  exact ⟨hgen, hcol hml⟩

/-- Lower-branch full infinite trajectory generates the periodic `ababcb` pattern with
non-summable (diverging) collision times (`¬ HasInelasticCollapse`). -/
theorem ababcb_lower_branch_diverges {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let lam := ababcbLowerLam r
    let μ := ababcbUpperLam r
    let u := ababcbUExpr r lam
    let v := ababcbVExpr r lam
    let x := ababcbFixedPtPlus r lam
    GeneratesCollisionPattern r (ababcbOrbitP r μ u v x) (ababcbOrbitQ r lam u v)
      (ababcbOrbitDt r lam μ u v x) ababcbSeq ∧
    ¬ HasInelasticCollapse r (ababcbOrbitP r μ u v x) (ababcbOrbitQ r lam u v)
      (ababcbOrbitDt r lam μ u v x) := by
  dsimp only
  have hdata := isAbabcbSelfSimilarData_lower hr
  have hspec : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
    ⟨hr.1, hr.2.trans ababcbCritR_lt_ababcbSpecSplitR⟩
  have hlm : ababcbLowerLam r < ababcbUpperLam r :=
    (ababcbLowerLam_lt_middleLam hspec).trans (ababcbMiddleLam_lt_upperLam hspec)
  obtain ⟨hgen, _, hdiv⟩ := full_orbit_of_selfSimilar hdata
  exact ⟨hgen, hdiv hlm.le⟩

end ClassificationAndOrbits

section Instability

/-- Upper-branch position instability on `(0, ababcbCritR)`: `1 < f'(x_+)` and arbitrarily
small perturbations of `x_+` escape a uniform neighborhood under iteration of
`ababcbFixedPtMap r (ababcbUpperLam r)`. -/
theorem ababcb_upper_branch_repelling_instability {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let lam := ababcbUpperLam r
    let x := ababcbFixedPtPlus r lam
    1 < (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
        (ababcbC r lam * x + ababcbD r lam) ^ 2 ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ δ : ℝ, 0 < δ →
        ∃ x₀ : ℝ, 0 < |x₀ - x| ∧ |x₀ - x| < δ ∧
          ∃ n : ℕ, ε₀ ≤ |Nat.iterate (ababcbFixedPtMap r lam) n x₀ - x| := by
  dsimp only
  set lam := ababcbUpperLam r
  set x := ababcbFixedPtPlus r lam
  rcases ababcbUpper_signs_of_mem_Ioo_crit hr with ⟨_, _, _, hc, hdet, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcd_ne, hmap, _, _, _, _, hd_gt, _, _, _, _,
    _⟩
  have hcd_ne' : ababcbC r lam * x + ababcbD r lam ≠ 0 := hcd_ne
  have hmap' : ababcbFixedPtMap r lam x = x := hmap
  refine ⟨hd_gt, ?_⟩
  set K : ℝ := (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
    (ababcbC r lam * x + ababcbD r lam) ^ 2
  set γ : ℝ := (1 + K) / 2
  have hγ : 1 < γ := by dsimp [γ]; linarith
  have hg_cont : ContinuousAt
      (fun y : ℝ ↦ (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
        ((ababcbC r lam * y + ababcbD r lam) * (ababcbC r lam * x + ababcbD r lam))) x := by
    refine ContinuousAt.div continuousAt_const
      (((continuousAt_const.mul continuousAt_id).add continuousAt_const).mul continuousAt_const) ?_
    rw [← sq]; exact pow_ne_zero 2 hcd_ne'
  have hg_val : (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
      ((ababcbC r lam * x + ababcbD r lam) * (ababcbC r lam * x + ababcbD r lam)) = K := by
    rw [← sq]
  have hd_cont : ContinuousAt (fun y : ℝ ↦ ababcbC r lam * y + ababcbD r lam) x :=
    (continuousAt_const.mul continuousAt_id).add continuousAt_const
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp hd_cont
    (|ababcbC r lam * x + ababcbD r lam| / 2) (half_pos (abs_pos.mpr hcd_ne'))
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.continuousAt_iff.mp hg_cont (K - γ) (by dsimp [γ]; linarith)
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun δ hδ ↦ ?_⟩
  set d := min (δ / 2) (min ε₁ ε₂ / 2)
  have hd_pos : 0 < d := by positivity
  refine ⟨x + d,
    by rw [add_sub_cancel_left, abs_of_pos hd_pos]; exact hd_pos,
    by rw [add_sub_cancel_left, abs_of_pos hd_pos]
       exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ), ?_⟩
  by_contra hstay; push Not at hstay
  have hstep_grow : ∀ n : ℕ, γ ^ n * d ≤ |Nat.iterate (ababcbFixedPtMap r lam) n (x + d) - x| := by
    intro n
    induction n with
    | zero => simp [abs_of_pos hd_pos]
    | succ k ih =>
      set y := Nat.iterate (ababcbFixedPtMap r lam) k (x + d)
      have hy_lt : |y - x| < min ε₁ ε₂ := hstay k
      have hy_e1 : ababcbC r lam * y + ababcbD r lam ≠ 0 := by
        have h1 := hε₁ (by simpa [Real.dist_eq] using hy_lt.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at h1
        intro h0; rw [h0, zero_sub, abs_neg] at h1; linarith [abs_pos.mpr hcd_ne']
      have hy_e2 : γ ≤ (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
          ((ababcbC r lam * y + ababcbD r lam) * (ababcbC r lam * x + ababcbD r lam)) := by
        have h2 := hε₂ (by simpa [Real.dist_eq] using hy_lt.trans_le (min_le_right _ _))
        rw [hg_val, Real.dist_eq, abs_lt] at h2; linarith
      have hsucc : Nat.iterate (ababcbFixedPtMap r lam) (k + 1) (x + d) - x =
          ababcbFixedPtMap r lam y - ababcbFixedPtMap r lam x := by
        rw [Function.iterate_succ_apply', hmap']
      rw [hsucc, ababcbFixedPtMap_sub hcd_ne' hy_e1, mul_div_right_comm, abs_mul,
        abs_of_nonneg ((by linarith [hγ] : (0 : ℝ) ≤ γ).trans hy_e2)]
      calc γ ^ (k + 1) * d = γ * (γ ^ k * d) := by ring
        _ ≤ ((ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
            ((ababcbC r lam * y + ababcbD r lam) * (ababcbC r lam * x + ababcbD r lam))) *
              |y - x| :=
          mul_le_mul hy_e2 ih (mul_nonneg (pow_nonneg (by linarith) _) hd_pos.le)
            (le_trans (by linarith) hy_e2)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((min ε₁ ε₂) / d) hγ
  have h1 : min ε₁ ε₂ < γ ^ N * d := (div_lt_iff₀ hd_pos).mp hN
  linarith [hstay N, hstep_grow N]

/-- Lower-branch velocity instability on `(0, ababcbCritR)`: `ababcbLowerLam r < ababcbUpperLam r`
is strictly non-dominant, and arbitrarily small perturbations toward the upper eigenvector grow
under iteration of `ababcbOp r` and converge directionally (modulo `λ_up^n`) to the upper
eigenvector while the normalized directions of `q_lo` and `q_up` remain distinct. -/
theorem ababcb_lower_branch_velocity_instability {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let lamLo := ababcbLowerLam r
    let lamUp := ababcbUpperLam r
    let qLo := ababcbInitVel r lamLo
    let qUp := ababcbInitVel r lamUp
    lamLo < lamUp ∧ ‖qLo‖⁻¹ • qLo ≠ ‖qUp‖⁻¹ • qUp ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ n : ℕ, (ababcbOp r)^[n] (qLo + δ • qUp) =
          (lamLo ^ n) • qLo + (δ * lamUp ^ n) • qUp) ∧
        Filter.Tendsto (fun n : ℕ ↦ ‖(lamUp⁻¹ ^ n) • (ababcbOp r)^[n] (qLo + δ • qUp) - δ • qUp‖)
          Filter.atTop (nhds 0) := by
  dsimp only
  set lamLo := ababcbLowerLam r
  set lamUp := ababcbUpperLam r
  set qLo := ababcbInitVel r lamLo
  set qUp := ababcbInitVel r lamUp
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hspec : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
    ⟨hr.1, hr.2.trans ababcbCritR_lt_ababcbSpecSplitR⟩
  have hl_pos : 0 < lamLo := ababcbLowerLam_pos hspec
  have hu_pos : 0 < lamUp := ababcbUpperLam_pos hr01
  have hlt : lamLo < lamUp :=
    (ababcbLowerLam_lt_middleLam hspec).trans (ababcbMiddleLam_lt_upperLam hspec)
  have hcp_lo : ababcbCharPolyNum r lamLo = 0 := ababcbCharPolyNum_ababcbLowerLam hspec
  have hcp_up : ababcbCharPolyNum r lamUp = 0 := ababcbCharPolyNum_ababcbUpperLam hr01
  have heig_lo : ababcbOp r qLo = lamLo • qLo :=
    ababcbOp_ababcbInitVel hr01 hcp_lo (ababcbEigDen_ababcbLowerLam_ne_zero hspec)
  have heig_up : ababcbOp r qUp = lamUp • qUp :=
    ababcbOp_ababcbInitVel hr01 hcp_up (ababcbEigDen_ababcbUpperLam_ne_zero hr01)
  have hq_ne : ‖qLo‖⁻¹ • qLo ≠ ‖qUp‖⁻¹ • qUp := by
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq
    have hn_lo : ‖qLo‖ ≠ 0 := norm_ne_zero_iff.mpr (ababcbInitVel_ne_zero r lamLo)
    have hn_up : ‖qUp‖ ≠ 0 := norm_ne_zero_iff.mpr (ababcbInitVel_ne_zero r lamUp)
    have hnorms : ‖qLo‖ = ‖qUp‖ := by
      simp only [qLo, qUp, PiLp.smul_apply, smul_eq_mul, ababcbInitVel_zero,
        mul_neg_one, neg_inj] at h0
      exact inv_injective h0
    have hq_eq : qLo = qUp := by
      calc qLo = ‖qLo‖ • (‖qLo‖⁻¹ • qLo) := (smul_inv_smul₀ hn_lo qLo).symm
        _ = ‖qUp‖ • (‖qUp‖⁻¹ • qUp) := by rw [heq, hnorms]
        _ = qUp := smul_inv_smul₀ hn_up qUp
    have hl_eq : lamLo • qUp = lamUp • qUp := by
      rw [hq_eq] at heig_lo
      rw [← heig_lo, heig_up]
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hl_eq
    simp only [qUp, PiLp.smul_apply, smul_eq_mul, ababcbInitVel_zero] at h0'
    linarith
  have hiter_eig : ∀ (L : ℝ) (v : EuclideanSpace ℝ (Fin 3)), ababcbOp r v = L • v →
      ∀ n : ℕ, (ababcbOp r)^[n] v = (L ^ n) • v := by
    intro L v hv n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hv, smul_smul, ← pow_succ]
  have hiter_add : ∀ n : ℕ, ∀ v w : EuclideanSpace ℝ (Fin 3),
      (ababcbOp r)^[n] (v + w) = (ababcbOp r)^[n] v + (ababcbOp r)^[n] w := by
    intro n; induction n with
    | zero => simp
    | succ k ih => intro v w; rw [Function.iterate_succ_apply', ih, map_add,
        ← Function.iterate_succ_apply' (ababcbOp r) k v,
        ← Function.iterate_succ_apply' (ababcbOp r) k w]
  have hiter_smul : ∀ (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (n : ℕ),
      (ababcbOp r)^[n] (a • v) = a • (ababcbOp r)^[n] v := by
    intro a v n; induction n with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
  refine ⟨hlt, hq_ne, fun δ _ ↦ ⟨?_, ?_⟩⟩
  · intro n
    rw [hiter_add, hiter_eig lamLo qLo heig_lo n, hiter_smul,
      hiter_eig lamUp qUp heig_up n, smul_smul]
  · have hsimp : (fun n : ℕ ↦ ‖(lamUp⁻¹ ^ n) • (ababcbOp r)^[n] (qLo + δ • qUp) - δ • qUp‖) =
        fun n : ℕ ↦ (lamLo / lamUp) ^ n * ‖qLo‖ := by
      ext n
      rw [hiter_add, hiter_eig lamLo qLo heig_lo n, hiter_smul,
        hiter_eig lamUp qUp heig_up n, smul_smul, smul_add, smul_smul, smul_smul]
      have h1 : lamUp⁻¹ ^ n * lamLo ^ n = (lamLo / lamUp) ^ n := by
        rw [div_pow, inv_pow]; ring
      have h2 : lamUp⁻¹ ^ n * (δ * lamUp ^ n) = δ := by
        rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero n hu_pos.ne'), mul_one]
      rw [h1, h2, add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (div_pos hl_pos hu_pos).le n)]
    rw [hsimp]
    have htend : Filter.Tendsto (fun n : ℕ ↦ (lamLo / lamUp) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hl_pos hu_pos).le
        ((div_lt_one hu_pos).mpr hlt)
    simpa using htend.mul_const ‖qLo‖

end Instability

section ErrataCounterexamples

/-- Source erratum (`asymmetric_patterns_eleni.tex:240`): `c(r, λ)` is strictly negative (not
positive) for `r > 5 - 2√6` and `λ > 0`; concrete witness at `r = 1/2`. -/
theorem ababcbC_neg_at_half_counterexample :
    (1 : ℝ) / 2 ∈ Set.Ioo ababcbCritR 1 ∧
      0 < ababcbUpperLam (1 / 2) ∧
      ababcbC (1 / 2) (ababcbUpperLam (1 / 2)) < 0 := by
  have hr : (1 : ℝ) / 2 ∈ Set.Ioo ababcbCritR 1 := ⟨by linarith [ababcbCritR_bounds.2], by norm_num⟩
  have hr01 : (1 : ℝ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlam : 0 < ababcbUpperLam (1 / 2) := ababcbUpperLam_pos hr01
  have hq : (1 / 2 : ℝ) ^ 2 - 10 * (1 / 2) + 1 < 0 := by norm_num
  refine ⟨hr, hlam, ?_⟩
  rw [ababcbC_apply]
  nlinarith [mul_pos (show (0 : ℝ) < 16 * (1 / 2 - 1) ^ 2 * (1 / 2 + 1) ^ 2 by norm_num) hlam]

/-- Source erratum (`asymmetric_patterns_eleni.tex:300–313`): the paper's multiplier
`q = (cx_+ + d)/(cx_- + d)` is the reciprocal `f'(x_+)⁻¹`, so on `(0, 5 - 2√6)` we have
`0 < q < 1 < f'(x_+)` on the upper branch and `0 < f'(x_+) < 1 < q` on the lower branch. -/
theorem ababcb_q_multiplier_reciprocal_erratum {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let q_fn := fun lam : ℝ ↦
      (ababcbA r lam + ababcbD r lam + Real.sqrt (ababcbDiscF r lam)) /
      (ababcbA r lam + ababcbD r lam - Real.sqrt (ababcbDiscF r lam))
    0 < q_fn (ababcbUpperLam r) ∧ q_fn (ababcbUpperLam r) < 1 ∧
      1 < q_fn (ababcbLowerLam r) := by
  dsimp only
  rcases ababcbUpper_signs_of_mem_Ioo_crit hr with ⟨hu_Δ_lt, _, _, hu_c_pos, hu_det, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu_p, _, _, _, _, _, hdu_gt, _, _,
    _, _, _⟩
  rcases ababcbLower_signs_of_mem_Ioo_crit hr with ⟨hl_Δ_lt, _, _, hl_c_pos, hl_det, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl_p, _, _, _, _, _, hdl_pos,
    hdl_lt, _, _, _, _, _⟩
  have hu_c : ababcbC r (ababcbUpperLam r) ≠ 0 := hu_c_pos.ne'
  have hu_Δ : 0 ≤ ababcbDiscF r (ababcbUpperLam r) := hu_Δ_lt.le
  have hu_m : ababcbC r (ababcbUpperLam r) * ababcbFixedPtMinus r (ababcbUpperLam r) +
      ababcbD r (ababcbUpperLam r) ≠ 0 := by
    intro h0
    have hprod := ababcb_cx_add_d_mul hu_c hu_Δ
    rw [h0, mul_zero] at hprod
    linarith [hu_det]
  have hq_u : ((ababcbA r (ababcbUpperLam r) + ababcbD r (ababcbUpperLam r) +
      Real.sqrt (ababcbDiscF r (ababcbUpperLam r))) /
      (ababcbA r (ababcbUpperLam r) + ababcbD r (ababcbUpperLam r) -
      Real.sqrt (ababcbDiscF r (ababcbUpperLam r))))⁻¹ =
      (ababcbA r (ababcbUpperLam r) * ababcbD r (ababcbUpperLam r) -
        ababcbB r (ababcbUpperLam r) * ababcbC r (ababcbUpperLam r)) /
      (ababcbC r (ababcbUpperLam r) * ababcbFixedPtPlus r (ababcbUpperLam r) +
        ababcbD r (ababcbUpperLam r)) ^ 2 :=
    (deriv_eq_q_inv hu_c hu_Δ hu_p hu_m).2.symm
  have hqu_inv_gt : 1 < ((ababcbA r (ababcbUpperLam r) + ababcbD r (ababcbUpperLam r) +
      Real.sqrt (ababcbDiscF r (ababcbUpperLam r))) /
      (ababcbA r (ababcbUpperLam r) + ababcbD r (ababcbUpperLam r) -
      Real.sqrt (ababcbDiscF r (ababcbUpperLam r))))⁻¹ := hq_u ▸ hdu_gt
  have hqu_pos : 0 < (ababcbA r (ababcbUpperLam r) + ababcbD r (ababcbUpperLam r) +
      Real.sqrt (ababcbDiscF r (ababcbUpperLam r))) /
      (ababcbA r (ababcbUpperLam r) + ababcbD r (ababcbUpperLam r) -
      Real.sqrt (ababcbDiscF r (ababcbUpperLam r))) :=
    inv_pos.mp (zero_lt_one.trans hqu_inv_gt)
  have hqu_lt : (ababcbA r (ababcbUpperLam r) + ababcbD r (ababcbUpperLam r) +
      Real.sqrt (ababcbDiscF r (ababcbUpperLam r))) /
      (ababcbA r (ababcbUpperLam r) + ababcbD r (ababcbUpperLam r) -
      Real.sqrt (ababcbDiscF r (ababcbUpperLam r))) < 1 := by
    rw [← inv_inv ((ababcbA r _ + _ + _) / _)]
    exact inv_lt_one_of_one_lt₀ hqu_inv_gt
  have hl_c : ababcbC r (ababcbLowerLam r) ≠ 0 := hl_c_pos.ne'
  have hl_Δ : 0 ≤ ababcbDiscF r (ababcbLowerLam r) := hl_Δ_lt.le
  have hl_m : ababcbC r (ababcbLowerLam r) * ababcbFixedPtMinus r (ababcbLowerLam r) +
      ababcbD r (ababcbLowerLam r) ≠ 0 := by
    intro h0
    have hprod := ababcb_cx_add_d_mul hl_c hl_Δ
    rw [h0, mul_zero] at hprod
    linarith [hl_det]
  have hq_l : ((ababcbA r (ababcbLowerLam r) + ababcbD r (ababcbLowerLam r) +
      Real.sqrt (ababcbDiscF r (ababcbLowerLam r))) /
      (ababcbA r (ababcbLowerLam r) + ababcbD r (ababcbLowerLam r) -
      Real.sqrt (ababcbDiscF r (ababcbLowerLam r))))⁻¹ =
      (ababcbA r (ababcbLowerLam r) * ababcbD r (ababcbLowerLam r) -
        ababcbB r (ababcbLowerLam r) * ababcbC r (ababcbLowerLam r)) /
      (ababcbC r (ababcbLowerLam r) * ababcbFixedPtPlus r (ababcbLowerLam r) +
        ababcbD r (ababcbLowerLam r)) ^ 2 :=
    (deriv_eq_q_inv hl_c hl_Δ hl_p hl_m).2.symm
  have hql_inv_pos : 0 < ((ababcbA r (ababcbLowerLam r) + ababcbD r (ababcbLowerLam r) +
      Real.sqrt (ababcbDiscF r (ababcbLowerLam r))) /
      (ababcbA r (ababcbLowerLam r) + ababcbD r (ababcbLowerLam r) -
      Real.sqrt (ababcbDiscF r (ababcbLowerLam r))))⁻¹ := hq_l ▸ hdl_pos
  have hql_inv_lt : ((ababcbA r (ababcbLowerLam r) + ababcbD r (ababcbLowerLam r) +
      Real.sqrt (ababcbDiscF r (ababcbLowerLam r))) /
      (ababcbA r (ababcbLowerLam r) + ababcbD r (ababcbLowerLam r) -
      Real.sqrt (ababcbDiscF r (ababcbLowerLam r))))⁻¹ < 1 := hq_l ▸ hdl_lt
  refine ⟨hqu_pos, hqu_lt, ?_⟩
  rw [← inv_inv ((ababcbA r _ + _ + _) / _)]
  exact one_lt_inv₀ hql_inv_pos |>.mpr hql_inv_lt

/-- Source erratum (`asymmetric_patterns_eleni.tex:303`): `q = 1` corresponds to
`(a - d)^2 + 4bc = 0` (not `d^2 + 4bc = 0`). Concrete counterexamples: at `(a, b, c, d) =
(1, 0, 1, 1)` we have `q = 1` with `d^2 + 4bc = 1 ≠ 0`, and on the actual `ababcb` middle branch
at `r = 1/20` we have `ababcbDiscF > 0` (so `q ≠ 1`) while `d^2 + 4bc` vs `(a - d)^2 + 4bc`
differ; moreover `d^2 + 4bc = 0` occurs on the middle branch in `(98/1000, 100/1000)`. -/
theorem ababcb_q_eq_one_criterion_counterexample :
    (∃ a b c d : ℝ, a + d - Real.sqrt ((a - d) ^ 2 + 4 * b * c) ≠ 0 ∧
      (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) /
        (a + d - Real.sqrt ((a - d) ^ 2 + 4 * b * c)) = 1 ∧
      d ^ 2 + 4 * b * c ≠ 0) ∧
    (∃ r ∈ Set.Ioo (0 : ℝ) ababcbCritR,
      let lam := ababcbMiddleLam r
      ababcbCharPolyNum r lam = 0 ∧
      ababcbD r lam ^ 2 + 4 * ababcbB r lam * ababcbC r lam = 0 ∧
      0 < ababcbDiscF r lam) := by
  constructor
  · refine ⟨1, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · have hr98 : (98 : ℝ) / 1000 ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
      ⟨by norm_num, lt_trans (by norm_num) ababcbSpecSplitR_bounds.1⟩
    have hr100 : (100 : ℝ) / 1000 ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
      ⟨by norm_num, lt_trans (by norm_num) ababcbSpecSplitR_bounds.1⟩
    have hmid_bracket : ∀ {r a b : ℝ}, r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR →
        0 < a → a < b → 0 < ababcbCharPolyNum r a → ababcbCharPolyNum r b < 0 →
        a < ababcbMiddleLam r ∧ ababcbMiddleLam r < b := by
      intro r a b hr ha hab hfa hfb
      obtain ⟨hl1, hl12, hl23, _, _, hfac⟩ := ababcbCharPolyNum_factor_of_mem_Ioo hr
      rw [hfac a] at hfa; rw [hfac b] at hfb
      set l1 := ababcbLowerLam r; set m := ababcbMiddleLam r; set l2 := ababcbUpperLam r
      have hlt : a < m := by
        by_contra hle; push Not at hle
        have hbl2 : b - l2 < 0 := by
          by_contra h0; push Not at h0
          have h12 : 0 < 64 * (b - l1) * (b - m) :=
            mul_pos (by linarith : 0 < 64 * (b - l1)) (by linarith : 0 < b - m)
          nlinarith
        have : 64 * (a - l1) * (a - m) * (a - l2) ≤ 0 := by
          have h1 : 0 < a - l1 := by linarith
          have h2 : 0 ≤ a - m := by linarith
          have h3 : a - l2 < 0 := by linarith
          have h12 : 0 ≤ 64 * (a - l1) * (a - m) := by nlinarith
          nlinarith
        linarith
      have hgt : m < b := by
        by_contra hle; push Not at hle
        have hal1 : l1 ≤ b := by
          by_contra hbl1; push Not at hbl1
          have : 64 * (a - l1) * (a - m) * (a - l2) < 0 := by
            have h1 : a - l1 < 0 := by linarith
            have h2 : a - m < 0 := by linarith
            have h3 : a - l2 < 0 := by linarith
            have h12 : 0 < 64 * (a - l1) * (a - m) := by nlinarith
            nlinarith
          linarith
        have : 0 ≤ 64 * (b - l1) * (b - m) * (b - l2) := by
          have h1 : 0 ≤ b - l1 := by linarith
          have h2 : b - m ≤ 0 := by linarith
          have h3 : b - l2 < 0 := by linarith
          have h23 : 0 ≤ (b - m) * (b - l2) := by nlinarith
          nlinarith [mul_nonneg (by linarith : 0 ≤ 64 * (b - l1)) h23]
        linarith
      exact ⟨hlt, hgt⟩
    have hm98 : ababcbMiddleLam (98 / 1000) ∈ Set.Ioo ((1140 : ℝ) / 10 ^ 5) (1141 / 10 ^ 5) :=
      hmid_bracket hr98 (by norm_num) (by norm_num)
        (by rw [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num)
        (by rw [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num)
    have hm100 :
        ababcbMiddleLam (100 / 1000) ∈ Set.Ioo ((1061 : ℝ) / 10 ^ 5) (1062 / 10 ^ 5) :=
      hmid_bracket hr100 (by norm_num) (by norm_num)
        (by rw [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num)
        (by rw [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num)
    have hE98 : 0 < ababcbD (98 / 1000) (ababcbMiddleLam (98 / 1000)) ^ 2 +
        4 * ababcbB (98 / 1000) (ababcbMiddleLam (98 / 1000)) *
          ababcbC (98 / 1000) (ababcbMiddleLam (98 / 1000)) := by
      set m := ababcbMiddleLam (98 / 1000)
      have hsq_lo : ((1140 : ℝ) / 10 ^ 5) ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hm98.1.le 2
      have hsq_hi : m ^ 2 ≤ ((1141 : ℝ) / 10 ^ 5) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hm98.1]) hm98.2.le 2
      have hD_lo : (17672 : ℝ) / 10 ^ 7 < ababcbD (98 / 1000) m := by
        rw [ababcbD_apply]; linarith [hm98.1, hm98.2, hsq_lo, hsq_hi]
      have hB_lo : -(1412 : ℝ) / 10 ^ 7 < ababcbB (98 / 1000) m := by
        rw [ababcbB_apply]; linarith [hm98.1, hm98.2, hsq_lo, hsq_hi]
      have hB_hi : ababcbB (98 / 1000) m < 0 := by
        rw [ababcbB_apply]; linarith [hm98.1, hm98.2, hsq_lo, hsq_hi]
      have hC_lo : 0 < ababcbC (98 / 1000) m := by rw [ababcbC_apply]; linarith [hm98.1]
      have hC_hi : ababcbC (98 / 1000) m < 5302 / 10 ^ 6 := by rw [ababcbC_apply]; linarith [hm98.2]
      nlinarith
    have hE100 : ababcbD (100 / 1000) (ababcbMiddleLam (100 / 1000)) ^ 2 +
        4 * ababcbB (100 / 1000) (ababcbMiddleLam (100 / 1000)) *
          ababcbC (100 / 1000) (ababcbMiddleLam (100 / 1000)) < 0 := by
      set m := ababcbMiddleLam (100 / 1000)
      have hsq_lo : ((1061 : ℝ) / 10 ^ 5) ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hm100.1.le 2
      have hsq_hi : m ^ 2 ≤ ((1062 : ℝ) / 10 ^ 5) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hm100.1]) hm100.2.le 2
      have hD_lo : 0 < ababcbD (100 / 1000) m := by
        rw [ababcbD_apply]; linarith [hm100.1, hm100.2, hsq_lo, hsq_hi]
      have hD_hi : ababcbD (100 / 1000) m < 5567 / 10 ^ 7 := by
        rw [ababcbD_apply]; linarith [hm100.1, hm100.2, hsq_lo, hsq_hi]
      have hB_hi : ababcbB (100 / 1000) m < -481 / 10 ^ 7 := by
        rw [ababcbB_apply]; linarith [hm100.1, hm100.2, hsq_lo, hsq_hi]
      have hC_lo : (1663 : ℝ) / 10 ^ 6 < ababcbC (100 / 1000) m := by
        rw [ababcbC_apply]; linarith [hm100.1]
      nlinarith
    let fE : ℝ → ℝ := fun r ↦
      ababcbD r (ababcbMiddleLam r) ^ 2 +
        4 * ababcbB r (ababcbMiddleLam r) * ababcbC r (ababcbMiddleLam r)
    have hsub_icc : Set.Icc ((98 : ℝ) / 1000) (100 / 1000) ⊆ Set.Ioo (0 : ℝ) ababcbCritR :=
      fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt (by linarith [ababcbCritR_bounds.1])⟩
    have hsub_spec : Set.Icc ((98 : ℝ) / 1000) (100 / 1000) ⊆ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
      hsub_icc.trans (Set.Ioo_subset_Ioo_right ababcbCritR_lt_ababcbSpecSplitR.le)
    have hfE_cont : ContinuousOn fE (Set.Icc ((98 : ℝ) / 1000) (100 / 1000)) := by
      have hm_cont : ContinuousOn (fun r ↦ (r, ababcbMiddleLam r))
          (Set.Icc ((98 : ℝ) / 1000) (100 / 1000)) :=
        continuousOn_id.prodMk (continuousOn_ababcbMiddleLam.mono hsub_spec)
      exact (by simp only [ababcbB_apply, ababcbC_apply, ababcbD_apply]; fun_prop :
        Continuous fun p : ℝ × ℝ ↦ ababcbD p.1 p.2 ^ 2 +
          4 * ababcbB p.1 p.2 * ababcbC p.1 p.2).comp_continuousOn hm_cont
    obtain ⟨r, hr_icc, hr_z⟩ := intermediate_value_Icc'
      (by norm_num : (98 : ℝ) / 1000 ≤ 100 / 1000) hfE_cont ⟨hE100.le, hE98.le⟩
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) ababcbCritR := hsub_icc hr_icc
    have hcp : ababcbCharPolyNum r (ababcbMiddleLam r) = 0 :=
      ababcbCharPolyNum_ababcbMiddleLam ⟨hr_ioo.1, hr_ioo.2.trans ababcbCritR_lt_ababcbSpecSplitR⟩
    have hdisc_pos : 0 < ababcbDiscF r (ababcbMiddleLam r) := by
      have hdisc_cont : ContinuousOn (fun s ↦ ababcbDiscF s (ababcbMiddleLam s))
          (Set.Ioo (0 : ℝ) ababcbCritR) := by
        have hm_cont : ContinuousOn (fun s ↦ (s, ababcbMiddleLam s))
            (Set.Ioo (0 : ℝ) ababcbCritR) :=
          continuousOn_id.prodMk (continuousOn_ababcbMiddleLam.mono
            (Set.Ioo_subset_Ioo_right ababcbCritR_lt_ababcbSpecSplitR.le))
        exact (by simp only [ababcbDiscF_apply, ababcbA_apply, ababcbB_apply, ababcbC_apply,
            ababcbD_apply]; fun_prop :
          Continuous fun p : ℝ × ℝ ↦ ababcbDiscF p.1 p.2).comp_continuousOn hm_cont
      have hdisc_ne : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR,
          ababcbDiscF s (ababcbMiddleLam s) ≠ 0 := fun s hs ↦ by
        have hcp64 : ababcbCp64 s (ababcbMiddleLam s) = 0 := by
          simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using
            ababcbCharPolyNum_ababcbMiddleLam ⟨hs.1, hs.2.trans ababcbCritR_lt_ababcbSpecSplitR⟩
        exact (ababcb_homog_ne_zero_of_mem_Ioo_crit hs hcp64).2.2.2.2.2
      have hm20 := ababcbMiddleLam_one_twentieth_mem
      have hsq_lo : ((282 : ℝ) / 10 ^ 4) ^ 2 ≤ ababcbMiddleLam (1 / 20) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hm20.1.le 2
      have hsq_hi : ababcbMiddleLam (1 / 20) ^ 2 ≤ ((283 : ℝ) / 10 ^ 4) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hm20.1]) hm20.2.le 2
      have hA20 : ababcbA (1 / 20) (ababcbMiddleLam (1 / 20)) < 0 := by
        rw [ababcbA_apply]; linarith [hm20.1]
      have hD20 : (8 : ℝ) / 100 < ababcbD (1 / 20) (ababcbMiddleLam (1 / 20)) := by
        rw [ababcbD_apply]; linarith [hm20.1, hm20.2, hsq_lo, hsq_hi]
      have hB20_lo : -(1 : ℝ) / 1000 < ababcbB (1 / 20) (ababcbMiddleLam (1 / 20)) := by
        rw [ababcbB_apply]; linarith [hm20.1, hm20.2, hsq_lo, hsq_hi]
      have hB20_hi : ababcbB (1 / 20) (ababcbMiddleLam (1 / 20)) < 0 := by
        rw [ababcbB_apply]; linarith [hm20.1, hm20.2, hsq_lo, hsq_hi]
      have hC20_lo : 0 < ababcbC (1 / 20) (ababcbMiddleLam (1 / 20)) := by
        rw [ababcbC_apply]; linarith [hm20.1]
      have hC20_hi : ababcbC (1 / 20) (ababcbMiddleLam (1 / 20)) < 25 / 100 := by
        rw [ababcbC_apply]; linarith [hm20.2]
      have hdisc20 : 0 < ababcbDiscF (1 / 20) (ababcbMiddleLam (1 / 20)) := by
        rw [ababcbDiscF_apply]; nlinarith
      by_contra hle; push Not at hle
      have hr20 : (1 : ℝ) / 20 ∈ Set.Ioo (0 : ℝ) ababcbCritR :=
        ⟨by norm_num, lt_trans (by norm_num) ababcbCritR_bounds.1⟩
      rcases le_total r (1 / 20) with hr_le | h20_le
      · have hsub : Set.Icc r (1 / 20) ⊆ Set.Ioo (0 : ℝ) ababcbCritR := fun s hs ↦
          ⟨hr_ioo.1.trans_le hs.1, hs.2.trans_lt hr20.2⟩
        obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hr_le (hdisc_cont.mono hsub)
          ⟨hle, hdisc20.le⟩
        exact hdisc_ne c (hsub hc) hcz
      · have hsub : Set.Icc (1 / 20) r ⊆ Set.Ioo (0 : ℝ) ababcbCritR := fun s hs ↦
          ⟨hr20.1.trans_le hs.1, hs.2.trans_lt hr_ioo.2⟩
        obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' h20_le (hdisc_cont.mono hsub)
          ⟨hle, hdisc20.le⟩
        exact hdisc_ne c (hsub hc) hcz
    exact ⟨r, hr_ioo, hcp, hr_z, hdisc_pos⟩

end ErrataCounterexamples

end Papers.arxiv_2411_10324
