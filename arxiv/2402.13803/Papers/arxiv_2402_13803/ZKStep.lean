module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13803.ZKRecurrence

/-!
# Discrete Zhou–Kadanoff Map, Invariant, and Step Estimates

Formalization of the colliding/spectator discrete iteration (`zkStep`, `zkStateSeq`), explicit
initial collapse conditions (`ZKInitCond`), bootstrap recurrence invariant (`ZKStepInv`), and
one-step geometric and velocity-drift estimates from Section 4.3 of Théophile Dolmaire and Juan
J. L. Velázquez, *Collapse
of inelastic hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803v1`).

## Main declarations

- Discrete colliding/spectator map and orbit: `zkStep`, `zkStateSeq`.
- Initial collapse region and recurrence invariant: `ZKInitCond`, `ZKStepInv`.
- One-step bootstrap estimates: `nextSep_le_three_mul`, `sep12_gt_one_of_bounds`,
  `abs_inner_ω_step_le`, `cos_telescopic_bound_le`, `abs_vel_drift_step`.

## Source correspondence

Corresponds to `main.tex`, Section 4.3 (proof of
`\label{THEORSS4.1ExistenCollapse}`):
- Colliding/spectator iteration (`\eqref{EQUATSS4.1SysteDynamColSp}`): `zkStep`, `zkStateSeq`.
- Initial collapsing regime (`\eqref{EQUATSS4.1DescrDoIniColla}`): `ZKInitCond`.
- Bootstrap conditions (`\eqref{EQUATSS4.1Recurrence_Cnd1}`–`\eqref{EQUATSS4.1Recurrence_Cnd10}`,
  `\eqref{EQUATSS4.1Recurrence_CndT}`): `ZKStepInv`.

All proofs rely only on standard Lean axioms.

## Formalization Notes

Uses the repaired bootstrap constants and two-sided velocity-drift estimates documented in
`Papers.arxiv_2402_13803.ZKRecurrence`.
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

section ZKDiscreteMap

variable {d : ℕ}

/-- Single colliding/spectator step `c ↦ (collisionMap r c).swap`, exchanging the post-collisional
pair `(0, 2)` and spectator pair `(0, 1)` so that coordinate `1` always tracks the spectator and
coordinate `2` always tracks the next colliding particle. -/
noncomputable def zkStep (r : ℝ) (c : CollisionState d) : CollisionState d :=
  (collisionMap r c).swap

theorem zkStep_def (r : ℝ) (c : CollisionState d) :
    zkStep r c = (collisionMap r c).swap := by rfl

@[simp, grind =] theorem zkStep_ω₁ (r : ℝ) (c : CollisionState d) :
    (zkStep r c).ω₁ = (collisionMap r c).ω₂ := by rfl

@[simp, grind =] theorem zkStep_vel₁ (r : ℝ) (c : CollisionState d) :
    (zkStep r c).vel₁ = (collisionMap r c).vel₂ := by rfl

@[simp, grind =] theorem zkStep_sep (r : ℝ) (c : CollisionState d) :
    (zkStep r c).sep = nextSep c := by rfl

@[simp, grind =] theorem zkStep_ω₂ (r : ℝ) (c : CollisionState d) :
    (zkStep r c).ω₂ = (collisionMap r c).ω₁ := by rfl

@[simp, grind =] theorem zkStep_vel₂ (r : ℝ) (c : CollisionState d) :
    (zkStep r c).vel₂ = (collisionMap r c).vel₁ := by rfl

@[simp, grind =] theorem zkStep_eta₁ (r : ℝ) (c : CollisionState d) :
    (zkStep r c).eta₁ = (collisionMap r c).eta₂ := by rfl

@[simp, grind =] theorem zkStep_eta₂ (r : ℝ) (c : CollisionState d) :
    (zkStep r c).eta₂ = (collisionMap r c).eta₁ := by rfl

theorem neg_inner_zkStep_ω (r : ℝ) (c : CollisionState d) :
    -⟪(zkStep r c).ω₁, (zkStep r c).ω₂⟫ = -⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ := by
  rw [zkStep_ω₁, zkStep_ω₂, real_inner_comm]

/-- Discrete colliding/spectator state sequence `c_n = (zkStep r)^[n] c₀`. -/
noncomputable def zkStateSeq (r : ℝ) (c₀ : CollisionState d) (n : ℕ) : CollisionState d :=
  (zkStep r)^[n] c₀

theorem zkStateSeq_def (r : ℝ) (c₀ : CollisionState d) (n : ℕ) :
    zkStateSeq r c₀ n = (zkStep r)^[n] c₀ := by rfl

@[simp, grind =] theorem zkStateSeq_zero (r : ℝ) (c₀ : CollisionState d) :
    zkStateSeq r c₀ 0 = c₀ := by rfl

@[simp, grind =] theorem zkStateSeq_succ (r : ℝ) (c₀ : CollisionState d) (n : ℕ) :
    zkStateSeq r c₀ (n + 1) = zkStep r (zkStateSeq r c₀ n) := by
  rw [zkStateSeq_def, zkStateSeq_def, Function.iterate_succ_apply']

/-- Initial reduced-state domain leading to Zhou–Kadanoff collapse, incorporating post-collisional
separation `0 < c₀.eta₁` of `(0, 1)` and initial cosine tolerance
`|(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| ≤ zkDeltaTheta r cosNeg δθ / 4`. -/
def ZKInitCond (r cosNeg δθ : ℝ) (c₀ : CollisionState d) : Prop :=
  c₀.IsAdmissible ∧
  0 < c₀.eta₁ ∧
  c₀.eta₂ < 0 ∧
  -c₀.eta₂ ≤ zkEtaBar r cosNeg δθ ∧
  |c₀.eta₁ / (-c₀.eta₂) - zkPhiMinus r cosNeg| ≤ zkX₀Bound r cosNeg ∧
  c₀.sep ≤ zkSepBar r cosNeg δθ ∧
  c₀.sep ≤ zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * c₀.eta₂ ^ 2 ∧
  zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ≤ ‖c₀.vel₁‖ ^ 2 ∧
  ‖c₀.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
  zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ≤ ‖c₀.vel₂‖ ^ 2 ∧
  ‖c₀.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
  |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| ≤ zkDeltaTheta r cosNeg δθ / 4

theorem zkInitCond_def (r cosNeg δθ : ℝ) (c₀ : CollisionState d) :
    ZKInitCond r cosNeg δθ c₀ ↔
      c₀.IsAdmissible ∧
      0 < c₀.eta₁ ∧
      c₀.eta₂ < 0 ∧
      -c₀.eta₂ ≤ zkEtaBar r cosNeg δθ ∧
      |c₀.eta₁ / (-c₀.eta₂) - zkPhiMinus r cosNeg| ≤ zkX₀Bound r cosNeg ∧
      c₀.sep ≤ zkSepBar r cosNeg δθ ∧
      c₀.sep ≤ zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * c₀.eta₂ ^ 2 ∧
      zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ≤ ‖c₀.vel₁‖ ^ 2 ∧
      ‖c₀.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
      zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ≤ ‖c₀.vel₂‖ ^ 2 ∧
      ‖c₀.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ∧
      |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| ≤ zkDeltaTheta r cosNeg δθ / 4 := by rfl

namespace ZKInitCond

variable {r cosNeg δθ : ℝ} {c₀ : CollisionState d}

theorem isAdmissible (h : ZKInitCond r cosNeg δθ c₀) : c₀.IsAdmissible := h.1
theorem sep_pos (h : ZKInitCond r cosNeg δθ c₀) : 0 < c₀.sep := h.1.2.2
theorem eta₁_pos (h : ZKInitCond r cosNeg δθ c₀) : 0 < c₀.eta₁ := h.2.1
theorem eta₂_neg (h : ZKInitCond r cosNeg δθ c₀) : c₀.eta₂ < 0 := h.2.2.1
theorem neg_eta₂_le (h : ZKInitCond r cosNeg δθ c₀) :
    -c₀.eta₂ ≤ zkEtaBar r cosNeg δθ := h.2.2.2.1
theorem abs_ratio_x₀_le (h : ZKInitCond r cosNeg δθ c₀) :
    |c₀.eta₁ / (-c₀.eta₂) - zkPhiMinus r cosNeg| ≤ zkX₀Bound r cosNeg := h.2.2.2.2.1
theorem sep_le_sepBar (h : ZKInitCond r cosNeg δθ c₀) :
    c₀.sep ≤ zkSepBar r cosNeg δθ := h.2.2.2.2.2.1
theorem sep_le_zeta_mul_sq (h : ZKInitCond r cosNeg δθ c₀) :
    c₀.sep ≤ zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * c₀.eta₂ ^ 2 := h.2.2.2.2.2.2.1
theorem vel₁_sq_ge (h : ZKInitCond r cosNeg δθ c₀) :
    zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ≤ ‖c₀.vel₁‖ ^ 2 := h.2.2.2.2.2.2.2.1
theorem vel₁_sq_le (h : ZKInitCond r cosNeg δθ c₀) :
    ‖c₀.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 :=
  h.2.2.2.2.2.2.2.2.1
theorem vel₂_sq_ge (h : ZKInitCond r cosNeg δθ c₀) :
    zkV₀ r cosNeg + (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 ≤ ‖c₀.vel₂‖ ^ 2 :=
  h.2.2.2.2.2.2.2.2.2.1
theorem vel₂_sq_le (h : ZKInitCond r cosNeg δθ c₀) :
    ‖c₀.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg - (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 :=
  h.2.2.2.2.2.2.2.2.2.2.1
theorem abs_cos_sub_le (h : ZKInitCond r cosNeg δθ c₀) :
    |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| ≤ zkDeltaTheta r cosNeg δθ / 4 :=
  h.2.2.2.2.2.2.2.2.2.2.2

end ZKInitCond

/-- Complete discrete bootstrap invariant at collision step `n`, bundling admissibility, excess
separation, normal approach contraction, Zhou–Kadanoff parameter smallness, spectator separation
along free flight, relative speed bounds, telescopic angle stability, and homography ratio bounds.
-/
def ZKStepInv (r cosNeg δθ : ℝ) (c₀ : CollisionState d) (n : ℕ) : Prop :=
  let cn := zkStateSeq r c₀ n
  let cn1 := zkStateSeq r c₀ (n + 1)
  cn.IsAdmissible ∧
  cn.sep ≤ zkSepBar r cosNeg δθ ∧
  0 < cn.eta₁ ∧
  cn.eta₂ < 0 ∧
  (∀ k ≤ n, -(zkStateSeq r c₀ k).eta₂ ≤ zkEtaBar r cosNeg δθ) ∧
  (∀ k < n, -(zkStateSeq r c₀ (k + 1)).eta₂ ≤ zkCη r cosNeg * (-(zkStateSeq r c₀ k).eta₂)) ∧
  cn.zkParam ≤ zkZetaBar r cosNeg ∧
  (∀ s ∈ Set.Icc (0 : ℝ) (collisionTime cn),
    1 < ‖(1 + cn.sep) • cn.ω₂ - cn.ω₁ + s • (cn.vel₂ - cn.vel₁)‖) ∧
  zkV₀ r cosNeg ≤ ‖cn.vel₁‖ ^ 2 ∧
  ‖cn.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg ∧
  zkV₀ r cosNeg ≤ ‖cn.vel₂‖ ^ 2 ∧
  ‖cn.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg ∧
  |‖cn.vel₁‖ ^ 2 - (if Even n then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2)| ≤
    4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
      (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) * (-c₀.eta₂) ∧
  |‖cn.vel₂‖ ^ 2 - (if Even n then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2)| ≤
    4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
      (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) * (-c₀.eta₂) ∧
  |(-⟪cn1.ω₁, cn1.ω₂⟫) - cosNeg| ≤
    |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| + c₀.sep +
      (14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ n) *
        (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c₀.eta₂) ∧
  |cn.eta₁ / (-cn.eta₂) - zkPhiMinus r cosNeg| ≤ zkDeltaX r cosNeg ∧
  |(-cn1.eta₂) / (-cn.eta₂) - (zkAlpha r cosNeg - zkPhiMinus r cosNeg)| ≤ zkDeltaX r cosNeg

theorem zkStepInv_def (r cosNeg δθ : ℝ) (c₀ : CollisionState d) (n : ℕ) :
    ZKStepInv r cosNeg δθ c₀ n ↔
      let cn := zkStateSeq r c₀ n
      let cn1 := zkStateSeq r c₀ (n + 1)
      cn.IsAdmissible ∧
      cn.sep ≤ zkSepBar r cosNeg δθ ∧
      0 < cn.eta₁ ∧
      cn.eta₂ < 0 ∧
      (∀ k ≤ n, -(zkStateSeq r c₀ k).eta₂ ≤ zkEtaBar r cosNeg δθ) ∧
      (∀ k < n,
        -(zkStateSeq r c₀ (k + 1)).eta₂ ≤ zkCη r cosNeg * (-(zkStateSeq r c₀ k).eta₂)) ∧
      cn.zkParam ≤ zkZetaBar r cosNeg ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (collisionTime cn),
        1 < ‖(1 + cn.sep) • cn.ω₂ - cn.ω₁ + s • (cn.vel₂ - cn.vel₁)‖) ∧
      zkV₀ r cosNeg ≤ ‖cn.vel₁‖ ^ 2 ∧
      ‖cn.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg ∧
      zkV₀ r cosNeg ≤ ‖cn.vel₂‖ ^ 2 ∧
      ‖cn.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg ∧
      |‖cn.vel₁‖ ^ 2 - (if Even n then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2)| ≤
        4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
          (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) * (-c₀.eta₂) ∧
      |‖cn.vel₂‖ ^ 2 - (if Even n then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2)| ≤
        4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
          (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) * (-c₀.eta₂) ∧
      |(-⟪cn1.ω₁, cn1.ω₂⟫) - cosNeg| ≤
        |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| + c₀.sep +
          (14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ n) *
            (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c₀.eta₂) ∧
      |cn.eta₁ / (-cn.eta₂) - zkPhiMinus r cosNeg| ≤ zkDeltaX r cosNeg ∧
      |(-cn1.eta₂) / (-cn.eta₂) - (zkAlpha r cosNeg - zkPhiMinus r cosNeg)| ≤
        zkDeltaX r cosNeg := by rfl

namespace ZKStepInv

variable {r cosNeg δθ : ℝ} {c₀ : CollisionState d} {n : ℕ}

theorem isAdmissible (h : ZKStepInv r cosNeg δθ c₀ n) :
    (zkStateSeq r c₀ n).IsAdmissible := h.1
theorem sep_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    (zkStateSeq r c₀ n).sep ≤ zkSepBar r cosNeg δθ := h.2.1
theorem eta₁_pos (h : ZKStepInv r cosNeg δθ c₀ n) :
    0 < (zkStateSeq r c₀ n).eta₁ := h.2.2.1
theorem eta₂_neg (h : ZKStepInv r cosNeg δθ c₀ n) :
    (zkStateSeq r c₀ n).eta₂ < 0 := h.2.2.2.1
theorem neg_eta₂_le (h : ZKStepInv r cosNeg δθ c₀ n) {k : ℕ} (hk : k ≤ n) :
    -(zkStateSeq r c₀ k).eta₂ ≤ zkEtaBar r cosNeg δθ := h.2.2.2.2.1 k hk
theorem neg_eta₂_step_le (h : ZKStepInv r cosNeg δθ c₀ n) {k : ℕ} (hk : k < n) :
    -(zkStateSeq r c₀ (k + 1)).eta₂ ≤ zkCη r cosNeg * (-(zkStateSeq r c₀ k).eta₂) :=
  h.2.2.2.2.2.1 k hk
theorem zkParam_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    (zkStateSeq r c₀ n).zkParam ≤ zkZetaBar r cosNeg := h.2.2.2.2.2.2.1
theorem isNextCollision02 (h : ZKStepInv r cosNeg δθ c₀ n) :
    (zkStateSeq r c₀ n).IsNextCollision02 :=
  ⟨h.isAdmissible, h.eta₁_pos, h.eta₂_neg, h.zkParam_le.trans_lt zkZetaBar_lt_one⟩
theorem sep12_gt_one (h : ZKStepInv r cosNeg δθ c₀ n) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (collisionTime (zkStateSeq r c₀ n))) :
    1 < ‖(1 + (zkStateSeq r c₀ n).sep) • (zkStateSeq r c₀ n).ω₂ - (zkStateSeq r c₀ n).ω₁ +
      s • ((zkStateSeq r c₀ n).vel₂ - (zkStateSeq r c₀ n).vel₁)‖ :=
  h.2.2.2.2.2.2.2.1 s hs
theorem vel₁_sq_ge (h : ZKStepInv r cosNeg δθ c₀ n) :
    zkV₀ r cosNeg ≤ ‖(zkStateSeq r c₀ n).vel₁‖ ^ 2 := h.2.2.2.2.2.2.2.2.1
theorem vel₁_sq_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    ‖(zkStateSeq r c₀ n).vel₁‖ ^ 2 ≤ zkV₁ r cosNeg := h.2.2.2.2.2.2.2.2.2.1
theorem vel₂_sq_ge (h : ZKStepInv r cosNeg δθ c₀ n) :
    zkV₀ r cosNeg ≤ ‖(zkStateSeq r c₀ n).vel₂‖ ^ 2 := h.2.2.2.2.2.2.2.2.2.2.1
theorem vel₂_sq_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    ‖(zkStateSeq r c₀ n).vel₂‖ ^ 2 ≤ zkV₁ r cosNeg := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem abs_vel₁_drift_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    |‖(zkStateSeq r c₀ n).vel₁‖ ^ 2 - (if Even n then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2)| ≤
      4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
        (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) * (-c₀.eta₂) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem abs_vel₂_drift_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    |‖(zkStateSeq r c₀ n).vel₂‖ ^ 2 - (if Even n then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2)| ≤
      4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
        (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) * (-c₀.eta₂) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem abs_cos_succ_sub_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    |(-⟪(zkStateSeq r c₀ (n + 1)).ω₁, (zkStateSeq r c₀ (n + 1)).ω₂⟫) - cosNeg| ≤
      |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| + c₀.sep +
        (14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ n) *
          (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c₀.eta₂) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem abs_ratio_x_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    |(zkStateSeq r c₀ n).eta₁ / (-(zkStateSeq r c₀ n).eta₂) - zkPhiMinus r cosNeg| ≤
      zkDeltaX r cosNeg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem abs_ratio_y_le (h : ZKStepInv r cosNeg δθ c₀ n) :
    |(-(zkStateSeq r c₀ (n + 1)).eta₂) / (-(zkStateSeq r c₀ n).eta₂) -
        (zkAlpha r cosNeg - zkPhiMinus r cosNeg)| ≤ zkDeltaX r cosNeg :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end ZKStepInv

end ZKDiscreteMap

section BootstrapEstimates

variable {d : ℕ} {r cosNeg δθ : ℝ}

theorem zkDeltaX_le_1 : zkDeltaX r cosNeg ≤ zkDelta₁ r cosNeg := by
  rw [zkDeltaX_def]; exact min_le_left _ _
theorem zkDeltaX_le_2 : zkDeltaX r cosNeg ≤ zkDelta₂ r cosNeg := by
  rw [zkDeltaX_def]; exact (min_le_right _ _).trans (min_le_left _ _)
theorem zkDeltaX_le_3 : zkDeltaX r cosNeg ≤ zkDelta₃ r cosNeg := by
  rw [zkDeltaX_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
theorem zkDeltaX_le_4 : zkDeltaX r cosNeg ≤ zkDelta₄ r cosNeg := by
  rw [zkDeltaX_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
theorem zkDeltaX_le_5 : zkDeltaX r cosNeg ≤ zkDelta₅ r cosNeg := by
  rw [zkDeltaX_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
theorem zkDeltaX_le_6 : zkDeltaX r cosNeg ≤
    zkV₀ r cosNeg / zkV₁ r cosNeg * (zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / 12) := by
  rw [zkDeltaX_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))

theorem zkDeltaTheta_le_1 : zkDeltaTheta r cosNeg δθ ≤ cosNeg / 2 := by
  rw [zkDeltaTheta_def]; exact min_le_left _ _
theorem zkDeltaTheta_le_2 :
    zkDeltaTheta r cosNeg δθ ≤ zkH₄ r cosNeg / 8 * zkDeltaX r cosNeg := by
  rw [zkDeltaTheta_def]; exact (min_le_right _ _).trans (min_le_left _ _)
theorem zkDeltaTheta_le_3 : zkDeltaTheta r cosNeg δθ ≤ δθ := by
  rw [zkDeltaTheta_def]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem zkZetaBar_le_1 : zkZetaBar r cosNeg ≤ 2 * (Real.sqrt 2 - 1) := by
  rw [zkZetaBar_def]; exact min_le_left _ _
theorem zkZetaBar_le_2 : zkZetaBar r cosNeg ≤
    zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg /
      (6 * zkV₁ r cosNeg * (zkAlpha r cosNeg + 8 * zkV₁ r cosNeg / zkV₀ r cosNeg)) := by
  rw [zkZetaBar_def]; exact (min_le_right _ _).trans (min_le_left _ _)
theorem zkZetaBar_le_3 :
    zkZetaBar r cosNeg ≤ zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2 := by
  rw [zkZetaBar_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
theorem zkZetaBar_le_4 :
    zkZetaBar r cosNeg ≤ zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by
  rw [zkZetaBar_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
theorem zkZetaBar_le_5 : zkZetaBar r cosNeg ≤
    zkV₀ r cosNeg * zkH₄ r cosNeg * zkDeltaX r cosNeg / (16 * zkV₁ r cosNeg) := by
  rw [zkZetaBar_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))

theorem zkSepBar_le_1 : zkSepBar r cosNeg δθ ≤ (Real.sqrt 2 - 1) / 4 := by
  rw [zkSepBar_def]; exact min_le_left _ _
theorem zkSepBar_le_2 : zkSepBar r cosNeg δθ ≤ zkDeltaTheta r cosNeg δθ / 4 := by
  rw [zkSepBar_def]; exact (min_le_right _ _).trans (min_le_left _ _)
theorem zkSepBar_le_3 :
    zkSepBar r cosNeg δθ ≤ zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2 := by
  rw [zkSepBar_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
theorem zkSepBar_le_4 :
    zkSepBar r cosNeg δθ ≤ zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by
  rw [zkSepBar_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
theorem zkSepBar_le_5 : zkSepBar r cosNeg δθ ≤
    zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / (6 * zkV₁ r cosNeg) := by
  rw [zkSepBar_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))

theorem zkEtaBar_le_1 : zkEtaBar r cosNeg δθ ≤ 1 := by
  rw [zkEtaBar_def]; exact min_le_left _ _
theorem zkEtaBar_le_2 :
    zkEtaBar r cosNeg δθ ≤ zkV₀ r cosNeg / (2 * Real.sqrt (zkV₁ r cosNeg)) := by
  rw [zkEtaBar_def]; exact (min_le_right _ _).trans (min_le_left _ _)
theorem zkEtaBar_le_3 : zkEtaBar r cosNeg δθ ≤
    (Real.sqrt 2 - 1) / 16 * (zkV₀ r cosNeg / Real.sqrt (zkV₁ r cosNeg)) := by
  rw [zkEtaBar_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
theorem zkEtaBar_le_4 : zkEtaBar r cosNeg δθ ≤
    (1 - zkCη r cosNeg) / 56 * (zkV₀ r cosNeg / Real.sqrt (zkV₁ r cosNeg)) *
      zkDeltaTheta r cosNeg δθ := by
  rw [zkEtaBar_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
theorem zkEtaBar_le_5 : zkEtaBar r cosNeg δθ ≤
    (1 - zkCη r cosNeg) * (zkV₁ r cosNeg - zkV₀ r cosNeg) /
      (12 * (Real.sqrt (zkV₁ r cosNeg) + 2)) := by
  rw [zkEtaBar_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
theorem zkEtaBar_le_6 : zkEtaBar r cosNeg δθ ≤
    zkV₀ r cosNeg / (3 * Real.sqrt (zkV₁ r cosNeg)) * zkSepBar r cosNeg δθ := by
  rw [zkEtaBar_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

theorem sum_geom_le_one_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q) := by
  have h1 : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ h1]
  have hid : ∀ m : ℕ, (∑ k ∈ Finset.range m, q ^ k) * (1 - q) = 1 - q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [hid n]
  linarith [pow_nonneg hq0 n]

theorem sqrt_one_add_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt (1 + u) - 1 ≤ u / 2 := by
  have hsq : 1 + u ≤ (1 + u / 2) ^ 2 := by nlinarith [sq_nonneg u]
  have hrt : Real.sqrt (1 + u) ≤ 1 + u / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  linarith

theorem abs_one_add_mul_sqrt_sub_one_le {s ζ : ℝ} (hs : 0 ≤ s) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) :
    |(1 + s) * Real.sqrt (1 - ζ) - 1| ≤ max s ζ := by
  have hrt_le : Real.sqrt (1 - ζ) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have hup : (1 + s) * Real.sqrt (1 - ζ) - 1 ≤ s := by
    nlinarith [Real.sqrt_nonneg (1 - ζ)]
  have hlo_rt : 1 - ζ ≤ Real.sqrt (1 - ζ) := by
    linarith [one_sub_sqrt_le hζ0 hζ1]
  have hlo : -ζ ≤ (1 + s) * Real.sqrt (1 - ζ) - 1 := by
    nlinarith [Real.sqrt_nonneg (1 - ζ)]
  exact abs_le.mpr ⟨by linarith [le_max_right s ζ], hup.trans (le_max_left s ζ)⟩

theorem collisionTime_le_two_div_zkV₀_mul {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hc : c.IsNextCollision02) (hsep : c.sep ≤ 1) (hv2 : zkV₀ r cosNeg ≤ ‖c.vel₂‖ ^ 2) :
    collisionTime c ≤ 2 * (-c.eta₂) / zkV₀ r cosNeg * c.zkParam := by
  have hv0 : 0 < zkV₀ r cosNeg := zkV₀_pos hr0 hr1 hcos0
  have h1 := collisionTime_le_two_mul_zkParam hc hsep
  have h2 : 2 * (-c.eta₂) / ‖c.vel₂‖ ^ 2 ≤ 2 * (-c.eta₂) / zkV₀ r cosNeg :=
    div_le_div_of_nonneg_left (by linarith [hc.eta₂_neg]) hv0 hv2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (CollisionState.zkParam_nonneg hc.sep_pos.le))

theorem collisionTime_le_two_div_zkV₀ {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hc : c.IsNextCollision02) (hsep : c.sep ≤ 1) (hv2 : zkV₀ r cosNeg ≤ ‖c.vel₂‖ ^ 2) :
    collisionTime c ≤ 2 * (-c.eta₂) / zkV₀ r cosNeg := by
  have hv0 : 0 < zkV₀ r cosNeg := zkV₀_pos hr0 hr1 hcos0
  have h1 := collisionTime_le_two_div_zkV₀_mul hr0 hr1 hcos0 hc hsep hv2
  have hpos : 0 ≤ 2 * (-c.eta₂) / zkV₀ r cosNeg :=
    div_nonneg (by linarith [hc.eta₂_neg]) hv0.le
  exact h1.trans (mul_le_of_le_one_right hpos hc.zkParam_lt_one.le)

theorem nextSep_le_quadratic {c : CollisionState d} (hc : c.IsNextCollision02) :
    nextSep c ≤ c.eta₁ * collisionTime c + (1 / 2 : ℝ) * ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 := by
  have hτ : 0 < collisionTime c := collisionTime_pos hc
  have hu : 0 ≤ 2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg two_pos.le hc.eta₁_pos.le) hτ.le)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [nextSep_def, show 1 + 2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 =
    1 + (2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2) by ring]
  linarith [sqrt_one_add_sub_one_le hu]

theorem norm_vel_le_sqrt_of_sq_le {v : EuclideanSpace ℝ (Fin d)} {V : ℝ}
    (hv : ‖v‖ ^ 2 ≤ V) : ‖v‖ ≤ Real.sqrt V := by
  rw [← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt hv

theorem nextSep_le_three_mul {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hc : c.IsNextCollision02) (hsep : c.sep ≤ 1)
    (hv1 : ‖c.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg) (hv2 : zkV₀ r cosNeg ≤ ‖c.vel₂‖ ^ 2)
    (hη : -c.eta₂ ≤ zkEtaBar r cosNeg δθ) :
    Real.sqrt (zkV₁ r cosNeg) * collisionTime c ≤ 1 ∧
      nextSep c ≤ 3 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) ∧
      nextSep c ≤ zkSepBar r cosNeg δθ := by
  have hv0 : 0 < zkV₀ r cosNeg := zkV₀_pos hr0 hr1 hcos0
  have hv1_pos : 0 < zkV₁ r cosNeg := zkV₁_pos hr0 hr1 hcos0
  have hrt_pos : 0 < Real.sqrt (zkV₁ r cosNeg) := Real.sqrt_pos.mpr hv1_pos
  have hτ_pos : 0 < collisionTime c := collisionTime_pos hc
  have hτ_le : collisionTime c ≤ 2 * (-c.eta₂) / zkV₀ r cosNeg :=
    collisionTime_le_two_div_zkV₀ hr0 hr1 hcos0 hc hsep hv2
  have hrt_τ_le : Real.sqrt (zkV₁ r cosNeg) * collisionTime c ≤
      2 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by
    calc Real.sqrt (zkV₁ r cosNeg) * collisionTime c
        ≤ Real.sqrt (zkV₁ r cosNeg) * (2 * (-c.eta₂) / zkV₀ r cosNeg) :=
          mul_le_mul_of_nonneg_left hτ_le hrt_pos.le
      _ = 2 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by ring
  have hrt_τ_one : Real.sqrt (zkV₁ r cosNeg) * collisionTime c ≤ 1 := by
    have hη2 : -c.eta₂ ≤ zkV₀ r cosNeg / (2 * Real.sqrt (zkV₁ r cosNeg)) :=
      hη.trans zkEtaBar_le_2
    calc Real.sqrt (zkV₁ r cosNeg) * collisionTime c
        ≤ 2 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) *
            (zkV₀ r cosNeg / (2 * Real.sqrt (zkV₁ r cosNeg))) :=
          hrt_τ_le.trans (mul_le_mul_of_nonneg_left hη2 (by positivity))
      _ = 1 := by field_simp [hv0.ne', hrt_pos.ne']
  have hη1_le : c.eta₁ ≤ Real.sqrt (zkV₁ r cosNeg) := by
    have hcs : c.eta₁ ≤ ‖c.vel₁‖ * ‖c.ω₁‖ := (le_abs_self c.eta₁).trans
      (by rw [CollisionState.eta₁_def]; exact abs_real_inner_le_norm c.vel₁ c.ω₁)
    rw [hc.norm_ω₁, mul_one] at hcs
    exact hcs.trans (norm_vel_le_sqrt_of_sq_le hv1)
  have hsq_τ : ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 ≤
      Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by
    calc ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2
        ≤ zkV₁ r cosNeg * collisionTime c ^ 2 :=
          mul_le_mul_of_nonneg_right hv1 (sq_nonneg _)
      _ = (Real.sqrt (zkV₁ r cosNeg) * collisionTime c) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hv1_pos.le]
      _ ≤ Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by
          nlinarith [mul_pos hrt_pos hτ_pos]
  have hd_three : nextSep c ≤ 3 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by
    have hq := nextSep_le_quadratic hc
    have h1 : c.eta₁ * collisionTime c ≤ Real.sqrt (zkV₁ r cosNeg) * collisionTime c :=
      mul_le_mul_of_nonneg_right hη1_le hτ_pos.le
    calc nextSep c
        ≤ (3 / 2 : ℝ) * (Real.sqrt (zkV₁ r cosNeg) * collisionTime c) := by linarith
      _ ≤ (3 / 2 : ℝ) * (2 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂)) :=
          mul_le_mul_of_nonneg_left hrt_τ_le (by norm_num)
      _ = 3 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by ring
  have hd_bar : nextSep c ≤ zkSepBar r cosNeg δθ := by
    have hη6 := hη.trans zkEtaBar_le_6
    calc nextSep c
        ≤ 3 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) *
            (zkV₀ r cosNeg / (3 * Real.sqrt (zkV₁ r cosNeg)) * zkSepBar r cosNeg δθ) :=
          hd_three.trans (mul_le_mul_of_nonneg_left hη6 (by positivity))
      _ = zkSepBar r cosNeg δθ := by field_simp [hv0.ne', hrt_pos.ne']
  exact ⟨hrt_τ_one, hd_three, hd_bar⟩

theorem sep12_gt_one_of_bounds {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hc : c.IsNextCollision02) (hsep : c.sep ≤ zkSepBar r cosNeg δθ)
    (hη : -c.eta₂ ≤ zkEtaBar r cosNeg δθ)
    (hv1 : ‖c.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg)
    (hv2_lo : zkV₀ r cosNeg ≤ ‖c.vel₂‖ ^ 2) (hv2_hi : ‖c.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg)
    (hcos_nn : 0 ≤ -⟪c.ω₁, c.ω₂⟫)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (collisionTime c)) :
    1 < ‖(1 + c.sep) • c.ω₂ - c.ω₁ + s • (c.vel₂ - c.vel₁)‖ := by
  have hv0 : 0 < zkV₀ r cosNeg := zkV₀_pos hr0 hr1 hcos0
  have hv1_pos : 0 < zkV₁ r cosNeg := zkV₁_pos hr0 hr1 hcos0
  have hrt_pos : 0 < Real.sqrt (zkV₁ r cosNeg) := Real.sqrt_pos.mpr hv1_pos
  have hob : Real.sqrt 2 ≤ ‖c.ω₂ - c.ω₁‖ := by
    have hsq : 2 ≤ ‖c.ω₂ - c.ω₁‖ ^ 2 := by
      rw [norm_sub_sq_real, hc.norm_ω₂, hc.norm_ω₁, real_inner_comm c.ω₁ c.ω₂]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
  let w := (1 + c.sep) • c.ω₂ - c.ω₁ + s • (c.vel₂ - c.vel₁)
  let err := c.sep • c.ω₂ + s • (c.vel₂ - c.vel₁)
  have hdecomp : w = (c.ω₂ - c.ω₁) + err := by dsimp [w, err]; module
  have hrev : ‖c.ω₂ - c.ω₁‖ ≤ ‖w‖ + ‖err‖ := by
    have heq : c.ω₂ - c.ω₁ = w - err := by rw [hdecomp]; abel
    rw [heq]; exact norm_sub_le w err
  have herr_le : ‖err‖ ≤ c.sep + 2 * Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by
    have h1 : ‖c.sep • c.ω₂‖ = c.sep := by
      rw [norm_smul, hc.norm_ω₂, mul_one, Real.norm_of_nonneg hc.sep_pos.le]
    have hv_sum : ‖c.vel₂ - c.vel₁‖ ≤ 2 * Real.sqrt (zkV₁ r cosNeg) :=
      (norm_sub_le _ _).trans (by
        linarith [norm_vel_le_sqrt_of_sq_le hv2_hi, norm_vel_le_sqrt_of_sq_le hv1])
    have h2 : ‖s • (c.vel₂ - c.vel₁)‖ ≤ 2 * Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖c.vel₂ - c.vel₁‖
          ≤ s * (2 * Real.sqrt (zkV₁ r cosNeg)) := mul_le_mul_of_nonneg_left hv_sum hs.1
        _ ≤ collisionTime c * (2 * Real.sqrt (zkV₁ r cosNeg)) :=
            mul_le_mul_of_nonneg_right hs.2 (by positivity)
        _ = 2 * Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hτ_le := collisionTime_le_two_div_zkV₀ hr0 hr1 hcos0 hc
    (hsep.trans zkSepBar_lt_one.le) hv2_lo
  have h2rt_τ : 2 * Real.sqrt (zkV₁ r cosNeg) * collisionTime c ≤ (Real.sqrt 2 - 1) / 4 := by
    have hη3 := hη.trans zkEtaBar_le_3
    calc 2 * Real.sqrt (zkV₁ r cosNeg) * collisionTime c
        ≤ 2 * Real.sqrt (zkV₁ r cosNeg) * (2 * (-c.eta₂) / zkV₀ r cosNeg) :=
          mul_le_mul_of_nonneg_left hτ_le (by positivity)
      _ = 4 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by ring
      _ ≤ 4 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) *
            ((Real.sqrt 2 - 1) / 16 * (zkV₀ r cosNeg / Real.sqrt (zkV₁ r cosNeg))) :=
          mul_le_mul_of_nonneg_left hη3 (by positivity)
      _ = (Real.sqrt 2 - 1) / 4 := by field_simp [hv0.ne', hrt_pos.ne']; ring
  have hd_le : c.sep ≤ (Real.sqrt 2 - 1) / 4 := hsep.trans zkSepBar_le_1
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem abs_inner_ω_step_le {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hc : c.IsNextCollision02) (hsep : c.sep ≤ 1)
    (hη : -c.eta₂ ≤ zkEtaBar r cosNeg δθ)
    (hv1 : ‖c.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg)
    (hv2_lo : zkV₀ r cosNeg ≤ ‖c.vel₂‖ ^ 2) (hv2_hi : ‖c.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg) :
    |(-⟪(zkStep r c).ω₁, (zkStep r c).ω₂⟫) - (-⟪c.ω₁, c.ω₂⟫)| ≤
      c.sep + 11 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by
  have hd' : 0 < nextSep c := nextSep_pos hc
  have h1d' : 1 < 1 + nextSep c := by linarith
  have hτ_pos : 0 < collisionTime c := collisionTime_pos hc
  rcases nextSep_le_three_mul hr0 hr1 hcos0 hc hsep hv1 hv2_lo hη with ⟨hrt_τ_one, hd'_three, _⟩
  have hid : (-⟪(zkStep r c).ω₁, (zkStep r c).ω₂⟫) - (-⟪c.ω₁, c.ω₂⟫) =
      ((c.sep - nextSep c) / (1 + nextSep c)) * (-⟪c.ω₁, c.ω₂⟫) +
        (-(1 / (1 + nextSep c) * collisionTime c * ⟪c.ω₁, c.vel₂⟫)) +
        (-((1 + c.sep) / (1 + nextSep c) * collisionTime c * ⟪c.ω₂, c.vel₁⟫)) +
        (-(1 / (1 + nextSep c) * collisionTime c ^ 2 * ⟪c.vel₁, c.vel₂⟫)) := by
    rw [neg_inner_zkStep_ω, neg_collisionMap_inner_ω r hc]
    field_simp [(show 1 + nextSep c ≠ 0 by linarith)]
    ring
  have hcos_abs : |-⟪c.ω₁, c.ω₂⟫| ≤ 1 := by
    rw [abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hc.norm_ω₁, hc.norm_ω₂, mul_one])
  have ht1 : |((c.sep - nextSep c) / (1 + nextSep c)) * (-⟪c.ω₁, c.ω₂⟫)| ≤
      c.sep + nextSep c := by
    rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < 1 + nextSep c)]
    have hsub : |c.sep - nextSep c| ≤ c.sep + nextSep c :=
      abs_le.mpr ⟨by linarith [hc.sep_pos], by linarith [hd']⟩
    have hdiv : |c.sep - nextSep c| / (1 + nextSep c) ≤ |c.sep - nextSep c| :=
      div_le_self (abs_nonneg _) h1d'.le
    calc (|c.sep - nextSep c| / (1 + nextSep c)) * |-⟪c.ω₁, c.ω₂⟫|
        ≤ |c.sep - nextSep c| * 1 := mul_le_mul hdiv hcos_abs (abs_nonneg _) (abs_nonneg _)
      _ ≤ c.sep + nextSep c := by linarith
  have hn1 := norm_vel_le_sqrt_of_sq_le hv1
  have hn2 := norm_vel_le_sqrt_of_sq_le hv2_hi
  have ht2 : |-(1 / (1 + nextSep c) * collisionTime c * ⟪c.ω₁, c.vel₂⟫)| ≤
      Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + nextSep c)),
      abs_of_pos hτ_pos]
    have hdiv : 1 / (1 + nextSep c) ≤ 1 := div_le_self zero_le_one h1d'.le
    have hcs : |⟪c.ω₁, c.vel₂⟫| ≤ Real.sqrt (zkV₁ r cosNeg) :=
      (abs_real_inner_le_norm _ _).trans (by rw [hc.norm_ω₁, one_mul]; exact hn2)
    calc 1 / (1 + nextSep c) * collisionTime c * |⟪c.ω₁, c.vel₂⟫|
        ≤ 1 * collisionTime c * Real.sqrt (zkV₁ r cosNeg) := by gcongr
      _ = Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by ring
  have ht3 : |-((1 + c.sep) / (1 + nextSep c) * collisionTime c * ⟪c.ω₂, c.vel₁⟫)| ≤
      2 * (Real.sqrt (zkV₁ r cosNeg) * collisionTime c) := by
    rw [abs_neg, abs_mul, abs_mul,
      abs_of_pos (div_pos (by linarith [hc.sep_pos]) (by linarith)), abs_of_pos hτ_pos]
    have hdiv : (1 + c.sep) / (1 + nextSep c) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hcs : |⟪c.ω₂, c.vel₁⟫| ≤ Real.sqrt (zkV₁ r cosNeg) :=
      (abs_real_inner_le_norm _ _).trans (by rw [hc.norm_ω₂, one_mul]; exact hn1)
    calc (1 + c.sep) / (1 + nextSep c) * collisionTime c * |⟪c.ω₂, c.vel₁⟫|
        ≤ 2 * collisionTime c * Real.sqrt (zkV₁ r cosNeg) := by gcongr
      _ = 2 * (Real.sqrt (zkV₁ r cosNeg) * collisionTime c) := by ring
  have ht4 : |-(1 / (1 + nextSep c) * collisionTime c ^ 2 * ⟪c.vel₁, c.vel₂⟫)| ≤
      Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + nextSep c)),
      abs_of_pos (sq_pos_of_pos hτ_pos)]
    have hdiv : 1 / (1 + nextSep c) ≤ 1 := div_le_self zero_le_one h1d'.le
    have hcs : |⟪c.vel₁, c.vel₂⟫| ≤ zkV₁ r cosNeg := by
      have h1 := (abs_real_inner_le_norm c.vel₁ c.vel₂).trans
        (mul_le_mul hn1 hn2 (norm_nonneg _) (Real.sqrt_nonneg _))
      rwa [Real.mul_self_sqrt (zkV₁_pos hr0 hr1 hcos0).le] at h1
    have hsq : collisionTime c ^ 2 * zkV₁ r cosNeg =
        (Real.sqrt (zkV₁ r cosNeg) * collisionTime c) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (zkV₁_pos hr0 hr1 hcos0).le]; ring
    calc 1 / (1 + nextSep c) * collisionTime c ^ 2 * |⟪c.vel₁, c.vel₂⟫|
        ≤ 1 * collisionTime c ^ 2 * zkV₁ r cosNeg := by gcongr
      _ = (Real.sqrt (zkV₁ r cosNeg) * collisionTime c) ^ 2 := by rw [one_mul, hsq]
      _ ≤ Real.sqrt (zkV₁ r cosNeg) * collisionTime c := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg (zkV₁ r cosNeg)) hτ_pos.le]
  have hτ_le := collisionTime_le_two_div_zkV₀ hr0 hr1 hcos0 hc hsep hv2_lo
  have h4rt_τ : 4 * (Real.sqrt (zkV₁ r cosNeg) * collisionTime c) ≤
      8 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by
    calc 4 * (Real.sqrt (zkV₁ r cosNeg) * collisionTime c)
        ≤ 4 * (Real.sqrt (zkV₁ r cosNeg) * (2 * (-c.eta₂) / zkV₀ r cosNeg)) := by gcongr
      _ = 8 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by ring
  rw [hid]
  have habs4 : ∀ a b e f : ℝ, |a + b + e + f| ≤ |a| + |b| + |e| + |f| := fun a b e f ↦ by
    linarith [abs_add_le (a + b + e) f, abs_add_le (a + b) e, abs_add_le a b]
  calc |((c.sep - nextSep c) / (1 + nextSep c)) * (-⟪c.ω₁, c.ω₂⟫) +
          (-(1 / (1 + nextSep c) * collisionTime c * ⟪c.ω₁, c.vel₂⟫)) +
          (-((1 + c.sep) / (1 + nextSep c) * collisionTime c * ⟪c.ω₂, c.vel₁⟫)) +
          (-(1 / (1 + nextSep c) * collisionTime c ^ 2 * ⟪c.vel₁, c.vel₂⟫))|
      ≤ (c.sep + nextSep c) + Real.sqrt (zkV₁ r cosNeg) * collisionTime c +
          2 * (Real.sqrt (zkV₁ r cosNeg) * collisionTime c) +
          Real.sqrt (zkV₁ r cosNeg) * collisionTime c :=
        (habs4 _ _ _ _).trans (by linarith)
    _ ≤ c.sep + 11 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c.eta₂) := by linarith

theorem cos_telescopic_bound_le {c₀ : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| + c₀.sep +
        (14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ n) *
          (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c₀.eta₂) ≤
      (3 / 4 : ℝ) * zkDeltaTheta r cosNeg δθ := by
  have hcη0 : 0 < zkCη r cosNeg := zkCη_pos hr0 hr1 hcos0
  have hcη1 : zkCη r cosNeg < 1 := zkCη_lt_one hr0 hr1 hcos0 hcos1
  have hv0 : 0 < zkV₀ r cosNeg := zkV₀_pos hr0 hr1 hcos0
  have hrt_pos : 0 < Real.sqrt (zkV₁ r cosNeg) := Real.sqrt_pos.mpr (zkV₁_pos hr0 hr1 hcos0)
  have hsum_le : 14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ n ≤
      14 * (1 / (1 - zkCη r cosNeg)) := by
    have hpow : 0 ≤ zkCη r cosNeg ^ n := pow_nonneg hcη0.le n
    calc 14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ n
        ≤ 14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k + zkCη r cosNeg ^ n) := by linarith
      _ = 14 * (∑ k ∈ Finset.range (n + 1), zkCη r cosNeg ^ k) := by rw [Finset.sum_range_succ]
      _ ≤ 14 * (1 / (1 - zkCη r cosNeg)) :=
          mul_le_mul_of_nonneg_left (sum_geom_le_one_div hcη0.le hcη1 (n + 1)) (by norm_num)
  have hη4 := hinit.neg_eta₂_le.trans zkEtaBar_le_4
  have hterm3 : (14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ n) *
      (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c₀.eta₂) ≤
      zkDeltaTheta r cosNeg δθ / 4 := by
    have h1mc : 0 < 1 - zkCη r cosNeg := sub_pos.mpr hcη1
    calc (14 * (∑ k ∈ Finset.range n, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ n) *
            (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c₀.eta₂)
        ≤ (14 * (1 / (1 - zkCη r cosNeg))) *
            (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) *
            ((1 - zkCη r cosNeg) / 56 * (zkV₀ r cosNeg / Real.sqrt (zkV₁ r cosNeg)) *
              zkDeltaTheta r cosNeg δθ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hsum_le (by positivity))
            hη4 (by linarith [hinit.eta₂_neg]) (by positivity)
      _ = zkDeltaTheta r cosNeg δθ / 4 := by
          field_simp [h1mc.ne', hv0.ne', hrt_pos.ne']; ring
  linarith [hinit.abs_cos_sub_le, hinit.sep_le_sepBar.trans zkSepBar_le_2]

theorem abs_vel_drift_step {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hc : c.IsNextCollision02) (hsep : c.sep ≤ 1) (hη : -c.eta₂ ≤ 1)
    (hv1 : ‖c.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg) :
    |‖(zkStep r c).vel₁‖ ^ 2 - ‖c.vel₂‖ ^ 2| ≤
        4 * (Real.sqrt (zkV₁ r cosNeg) + 2) * (-c.eta₂) ∧
      |‖(zkStep r c).vel₂‖ ^ 2 - ‖c.vel₁‖ ^ 2| ≤
        4 * (Real.sqrt (zkV₁ r cosNeg) + 2) * (-c.eta₂) := by
  have hr_lt1 : r < 1 := r_lt_one_of_lt_stabi hr1
  let u := ⟪c.vel₂, (collisionMap r c).ω₂⟫
  have hu_abs : |u| ≤ 2 * (-c.eta₂) := by
    have hu_eq : u = (1 + c.sep) * c.eta₂ * Real.sqrt (1 - c.zkParam) :=
      inner_vel₂_collisionMap_ω₂_eq r hc
    have hrt_le : Real.sqrt (1 - c.zkParam) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hc.zkParam_pos]⟩
    rw [hu_eq, abs_mul, abs_mul, abs_of_pos (by linarith [hc.sep_pos] : 0 < 1 + c.sep),
      abs_of_neg hc.eta₂_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc (1 + c.sep) * (-c.eta₂) * Real.sqrt (1 - c.zkParam)
        ≤ 2 * (-c.eta₂) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hc.eta₂_neg]))
            hrt_le (Real.sqrt_nonneg _) (by linarith [hc.eta₂_neg])
      _ = 2 * (-c.eta₂) := mul_one _
  have hu_sq : u ^ 2 ≤ 4 * (-c.eta₂) := by
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (2 * (-c.eta₂)) ^ 2 := by nlinarith [abs_nonneg u]
      _ = 4 * (-c.eta₂) ^ 2 := by ring
      _ ≤ 4 * (-c.eta₂) := by nlinarith [hc.eta₂_neg]
  constructor
  · have hid : ‖(zkStep r c).vel₁‖ ^ 2 - ‖c.vel₂‖ ^ 2 = (r ^ 2 - 1) * u ^ 2 := by
      rw [zkStep_vel₁, collisionMap_normSq_vel₂ r hc]; ring
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg u)]
    have hr2 : |r ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    calc |r ^ 2 - 1| * u ^ 2 ≤ 1 * (4 * (-c.eta₂)) :=
          mul_le_mul hr2 hu_sq (sq_nonneg u) zero_le_one
      _ ≤ 4 * (Real.sqrt (zkV₁ r cosNeg) + 2) * (-c.eta₂) := by
          nlinarith [Real.sqrt_nonneg (zkV₁ r cosNeg), hc.eta₂_neg]
  · have hid : ‖(zkStep r c).vel₂‖ ^ 2 - ‖c.vel₁‖ ^ 2 =
        -(1 + r) * u * ⟪c.vel₁, (collisionMap r c).ω₂⟫ + (1 + r) ^ 2 / 4 * u ^ 2 := by
      rw [zkStep_vel₂, collisionMap_normSq_vel₁ r hc]; ring
    have hcs : |⟪c.vel₁, (collisionMap r c).ω₂⟫| ≤ Real.sqrt (zkV₁ r cosNeg) :=
      (abs_real_inner_le_norm _ _).trans
        (by rw [norm_collisionMap_ω₂ hc, mul_one]; exact norm_vel_le_sqrt_of_sq_le hv1)
    have ht1 : |-(1 + r) * u * ⟪c.vel₁, (collisionMap r c).ω₂⟫| ≤
        4 * Real.sqrt (zkV₁ r cosNeg) * (-c.eta₂) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 1 + r)]
      calc (1 + r) * |u| * |⟪c.vel₁, (collisionMap r c).ω₂⟫|
          ≤ 2 * (2 * (-c.eta₂)) * Real.sqrt (zkV₁ r cosNeg) := by
            refine mul_le_mul (mul_le_mul (by linarith) hu_abs (abs_nonneg u) two_pos.le)
              hcs (abs_nonneg _) (by linarith [hc.eta₂_neg])
        _ = 4 * Real.sqrt (zkV₁ r cosNeg) * (-c.eta₂) := by ring
    have ht2 : |(1 + r) ^ 2 / 4 * u ^ 2| ≤ 4 * (-c.eta₂) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + r) ^ 2 / 4), abs_of_nonneg (sq_nonneg u)]
      have h1r : (1 + r) ^ 2 / 4 ≤ 1 := by nlinarith
      calc (1 + r) ^ 2 / 4 * u ^ 2 ≤ 1 * (4 * (-c.eta₂)) :=
            mul_le_mul h1r hu_sq (sq_nonneg u) zero_le_one
        _ = 4 * (-c.eta₂) := one_mul _
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith [hc.eta₂_neg])

end BootstrapEstimates

end Papers.arxiv_2402_13803
