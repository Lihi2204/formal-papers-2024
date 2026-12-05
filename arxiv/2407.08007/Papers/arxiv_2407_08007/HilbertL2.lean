module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Van Hien, Nguyen Viet Quan, "On the
   Coderivative of the Projection Operator onto the Positive Cone in Hilbert spaces",
   arXiv:2407.08007, https://arxiv.org/abs/2407.08007. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ReflexiveCone
public import Papers.arxiv_2407_08007.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# Coderivatives of the Metric Projection onto the Positive Cone in `ℓ²`

Formalizes Section 4 of Le Van Hien and Nguyen Viet Quan, "On the Coderivative of the Projection
Operator onto the Positive Cone in Hilbert spaces" (`arXiv:2407.08007`):

1. **Metric projection onto `ProperCone.nonnegL2Cone`**: coordinatewise formula `max (x i) 0`,
   non-expansiveness, positive homogeneity, index partitions `l2PosIdx`, `l2NegIdx`, `l2ZeroIdx`,
   and the strict sign cones `l2PosCone`, `l2NegCone`, `l2SplitCone`.
2. **Directional and Fréchet differentiability**: Gâteaux directional differentiability everywhere
   (`hasGateauxDirDerivAt_nonnegL2Cone_proj`) and everywhere failure of Fréchet differentiability
   (`not_differentiableAt_nonnegL2Cone_proj`), including on `l2PosCone`, `l2NegCone`, and
   `l2SplitCone`.
3. **Regular coderivative formula**: exact characterization of
   `VariationalAnalysis.innerRegularCoderivative` of `ProperCone.nonnegL2Cone.proj`
   (`innerRegularCoderivative_proj_nonnegL2Cone`), partial-cone specializations
   (`innerRegularCoderivative_proj_nonnegL2Cone_zero`,
   `mem_l2PartialCone_compl_iff_mem_innerRegularCoderivative_self`,
   `innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2SupportPos`,
   `innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2PartialBoundary`), dropping the
   unused `M.Nonempty` and `M.Finite` hypotheses.
4. **Limiting and Mordukhovich coderivatives**: exact unconditional characterizations of both
   `VariationalAnalysis.innerLimitingCoderivative` and `innerMordukhovichCoderivative` for
   `ProperCone.nonnegL2Cone.proj`, exact coincidence iff `l2ZeroIdx xBar ∩ l2NegIdx y = ∅`,
   conditional coincidence, and explicit counterexamples to the unguarded statements in the
   source paper.

## Main declarations

- `Papers.arxiv_2407_08007.nonnegL2Cone_proj_apply`,
  `Papers.arxiv_2407_08007.nonnegL2Cone_proj_apply_of_pos`,
  `Papers.arxiv_2407_08007.nonnegL2Cone_proj_apply_of_nonpos`,
  `Papers.arxiv_2407_08007.hasGateauxDirDerivAt_nonnegL2Cone_proj`,
  `Papers.arxiv_2407_08007.not_differentiableAt_nonnegL2Cone_proj`.
- `Papers.arxiv_2407_08007.l2PosIdx`, `Papers.arxiv_2407_08007.l2NegIdx`,
  `Papers.arxiv_2407_08007.l2ZeroIdx`, `Papers.arxiv_2407_08007.l2PosCone`,
  `Papers.arxiv_2407_08007.l2NegCone`, `Papers.arxiv_2407_08007.l2SplitCone`.
- `Papers.arxiv_2407_08007.innerRegularCoderivative_proj_nonnegL2Cone`,
  `Papers.arxiv_2407_08007.innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2SupportPos`.
- `Papers.arxiv_2407_08007.innerLimitingCoderivative_proj_nonnegL2Cone`,
  `Papers.arxiv_2407_08007.innerMordukhovichCoderivative_proj_nonnegL2Cone`,
  `Papers.arxiv_2407_08007.innerMordukhovichCoderivative_eq_innerRegularCoderivative_iff`.

## Source correspondence

Anchored to `main.tex` (Section 4, lines 494–670):

- Projection formula, Lipschitz continuity, positive homogeneity, and sign cones:
  `nonnegL2Cone_proj_apply`, `nonnegL2Cone_proj_apply_of_pos`,
  `nonnegL2Cone_proj_apply_of_nonpos`, `nonnegL2Cone_proj_lipschitz`, `nonnegL2Cone_proj_smul`,
  `l2PosCone`, `l2NegCone`, `l2SplitCone`, `l2PosIdx`, `l2NegIdx`, `l2ZeroIdx`.
- Gâteaux differentiability and non-Fréchet-differentiability (citing Li 2024, Theorem 5.3):
  `nonnegL2ConeProjDirDeriv`, `hasGateauxDirDerivAt_nonnegL2Cone_proj`,
  `not_differentiableAt_nonnegL2Cone_proj`,
  `exists_mem_l2PosCone_not_differentiableAt`,
  `exists_mem_l2NegCone_not_differentiableAt`,
  `exists_mem_l2SplitCone_not_differentiableAt`.
- Theorem 4.1 (`\label{Thm41}`): `innerRegularCoderivative_proj_nonnegL2Cone`,
  `innerRegularCoderivative_proj_nonnegL2Cone_eq`.
- Subsets and Corollary 4.2: `l2Subspace`, `l2PartialCone`, `l2PartialBoundary`,
  `l2SupportPos`, `l2CoordOrder`, `innerRegularCoderivative_proj_nonnegL2Cone_zero`,
  `mem_l2PartialCone_compl_iff_mem_innerRegularCoderivative_self`,
  `innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2SupportPos`,
  `innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2PartialBoundary`.
- Theorem 4.3 (`\label{Thm43}`): `innerLimitingCoderivative_proj_nonnegL2Cone`,
  `innerMordukhovichCoderivative_proj_nonnegL2Cone`,
  `innerLimitingCoderivative_eq_innerRegularCoderivative_iff`,
  `innerMordukhovichCoderivative_eq_innerRegularCoderivative_iff`,
  `innerLimitingCoderivative_eq_innerRegularCoderivative_of_disjoint`,
  `innerMordukhovichCoderivative_eq_innerRegularCoderivative_of_disjoint`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2407_08007

private lemma abs_max_zero_le_abs (a : ℝ) : |max a 0| ≤ |a| := by
  rw [abs_of_nonneg (le_max_right a 0)]
  exact max_le (le_abs_self a) (abs_nonneg a)

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.2 (ha.trans hb)), neg_sub]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.2 (hb.trans ha))]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]

private lemma inv_nat_add_one_memℓp :
    Memℓp (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 2 := by
  refine memℓp_gen ?_
  have h0 := (Real.summable_one_div_nat_add_rpow 1 2).mpr one_lt_two
  refine h0.congr fun n ↦ ?_
  simp only [ENNReal.toReal_ofNat, one_div, Real.norm_eq_abs, abs_inv,
    Real.inv_rpow (abs_nonneg _)]

private lemma lp_norm_sq_eq_tsum (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖v‖ ^ 2 = ∑' i, (v i) ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp v
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using h

private lemma lp_hasSum_sq (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasSum (fun i : ℕ ↦ (v i) ^ 2) (‖v‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.hasSum_norm hp v
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using h

/-! ### Coordinatewise Metric Projection and Sign Sets on `ℓ²(ℕ)` -/

section ProjectionAndSets

/-- Coordinatewise formula for the metric projection onto `ProperCone.nonnegL2Cone`:
`ProperCone.nonnegL2Cone.proj x i = max (x i) 0`. -/
@[simp]
theorem nonnegL2Cone_proj_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    ProperCone.nonnegL2Cone.proj x i = max (x i) 0 := by
  let p : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨fun j ↦ max (x j) 0, (lp.memℓp x).mono' fun j ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_max_zero_le_abs (x j)⟩
  suffices hp : p = ProperCone.nonnegL2Cone.proj x by rw [← hp]
  rw [ProperCone.eq_proj_iff]
  refine ⟨ProperCone.mem_nonnegL2Cone_iff.2 fun j ↦ le_max_right _ _, ?_, ?_⟩
  · rw [lp.inner_eq_tsum]
    have hzero : ∀ j, ⟪(x - p) j, p j⟫_ℝ = 0 := fun j ↦ by
      simp only [RCLike.inner_apply, conj_trivial, lp.coeFn_sub, Pi.sub_apply]
      change max (x j) 0 * (x j - max (x j) 0) = 0
      rcases le_total (x j) 0 with hxj | hxj
      · rw [max_eq_right hxj, zero_mul]
      · rw [max_eq_left hxj, sub_self, mul_zero]
    simp only [hzero, tsum_zero]
  · rw [ProperCone.mem_polar_iff]
    intro w hw
    rw [ProperCone.mem_nonnegL2Cone_iff] at hw
    rw [lp.inner_eq_tsum]
    refine tsum_nonpos fun j ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, lp.coeFn_sub, Pi.sub_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_max_left _ _)) (hw j)

/-- Positive-coordinate formula for `ProperCone.nonnegL2Cone.proj`. -/
theorem nonnegL2Cone_proj_apply_of_pos {x : lp (fun _ : ℕ ↦ ℝ) 2} {i : ℕ} (hi : 0 < x i) :
    ProperCone.nonnegL2Cone.proj x i = x i := by
  rw [nonnegL2Cone_proj_apply, max_eq_left hi.le]

/-- Nonpositive-coordinate formula for `ProperCone.nonnegL2Cone.proj`. -/
theorem nonnegL2Cone_proj_apply_of_nonpos {x : lp (fun _ : ℕ ↦ ℝ) 2} {i : ℕ} (hi : x i ≤ 0) :
    ProperCone.nonnegL2Cone.proj x i = 0 := by
  rw [nonnegL2Cone_proj_apply, max_eq_right hi]

/-- The metric projection onto `ProperCone.nonnegL2Cone` is `1`-Lipschitz. -/
theorem nonnegL2Cone_proj_lipschitz :
    LipschitzWith 1 (ProperCone.nonnegL2Cone.proj :
      lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) :=
  ProperCone.nonnegL2Cone.lipschitzWith_one_proj

/-- Positive homogeneity of the metric projection onto `ProperCone.nonnegL2Cone`. -/
theorem nonnegL2Cone_proj_smul {c : ℝ} (hc : 0 ≤ c) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ProperCone.nonnegL2Cone.proj (c • x) = c • ProperCone.nonnegL2Cone.proj x :=
  ProperCone.nonnegL2Cone.proj_smul_of_nonneg hc x

/-- Set of strictly positive coordinates of `x : lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2PosIdx (x : lp (fun _ : ℕ ↦ ℝ) 2) : Set ℕ := {i | 0 < x i}

/-- Definitional unfolding of `l2PosIdx`. -/
theorem l2PosIdx_def (x : lp (fun _ : ℕ ↦ ℝ) 2) : l2PosIdx x = {i | 0 < x i} := rfl

/-- Membership characterization for `l2PosIdx`. -/
@[simp, grind =]
theorem mem_l2PosIdx_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} {i : ℕ} : i ∈ l2PosIdx x ↔ 0 < x i := Iff.rfl

/-- Set of strictly negative coordinates of `x : lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2NegIdx (x : lp (fun _ : ℕ ↦ ℝ) 2) : Set ℕ := {i | x i < 0}

/-- Definitional unfolding of `l2NegIdx`. -/
theorem l2NegIdx_def (x : lp (fun _ : ℕ ↦ ℝ) 2) : l2NegIdx x = {i | x i < 0} := rfl

/-- Membership characterization for `l2NegIdx`. -/
@[simp, grind =]
theorem mem_l2NegIdx_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} {i : ℕ} : i ∈ l2NegIdx x ↔ x i < 0 := Iff.rfl

/-- Set of zero coordinates of `x : lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2ZeroIdx (x : lp (fun _ : ℕ ↦ ℝ) 2) : Set ℕ := {i | x i = 0}

/-- Definitional unfolding of `l2ZeroIdx`. -/
theorem l2ZeroIdx_def (x : lp (fun _ : ℕ ↦ ℝ) 2) : l2ZeroIdx x = {i | x i = 0} := rfl

/-- Membership characterization for `l2ZeroIdx`. -/
@[simp, grind =]
theorem mem_l2ZeroIdx_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} {i : ℕ} :
    i ∈ l2ZeroIdx x ↔ x i = 0 := Iff.rfl

/-- Literally printed `x^•` formula (`{i | x i < 0}`), recorded solely to formalize the source
erratum on zero-index notation. -/
def l2ZeroIdxTypo (x : lp (fun _ : ℕ ↦ ℝ) 2) : Set ℕ := {i | x i < 0}

/-- Definitional unfolding of `l2ZeroIdxTypo`. -/
theorem l2ZeroIdxTypo_def (x : lp (fun _ : ℕ ↦ ℝ) 2) : l2ZeroIdxTypo x = {i | x i < 0} := rfl

/-- Membership characterization for `l2ZeroIdxTypo`. -/
@[simp, grind =]
theorem mem_l2ZeroIdxTypo_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} {i : ℕ} :
    i ∈ l2ZeroIdxTypo x ↔ x i < 0 := Iff.rfl

/-- Set of sequences in `lp (fun _ : ℕ ↦ ℝ) 2` with all coordinates strictly positive. -/
def l2PosCone : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | ∀ i, 0 < x i}

/-- Definitional unfolding of `l2PosCone`. -/
theorem l2PosCone_def : l2PosCone = {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ i, 0 < x i} := rfl

/-- Membership characterization for `l2PosCone`. -/
@[simp, grind =]
theorem mem_l2PosCone_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} : x ∈ l2PosCone ↔ ∀ i, 0 < x i := Iff.rfl

/-- Set of sequences in `lp (fun _ : ℕ ↦ ℝ) 2` with all coordinates strictly negative. -/
def l2NegCone : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | ∀ i, x i < 0}

/-- Definitional unfolding of `l2NegCone`. -/
theorem l2NegCone_def : l2NegCone = {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ i, x i < 0} := rfl

/-- Membership characterization for `l2NegCone`. -/
@[simp, grind =]
theorem mem_l2NegCone_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} : x ∈ l2NegCone ↔ ∀ i, x i < 0 := Iff.rfl

/-- Set of sequences in `lp (fun _ : ℕ ↦ ℝ) 2` with all coordinates nonzero and at least two
coordinates of opposite signs. -/
def l2SplitCone : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | (∀ i, x i ≠ 0) ∧ ∃ j k, x j * x k < 0}

/-- Definitional unfolding of `l2SplitCone`. -/
theorem l2SplitCone_def :
    l2SplitCone = {x : lp (fun _ : ℕ ↦ ℝ) 2 | (∀ i, x i ≠ 0) ∧ ∃ j k, x j * x k < 0} := rfl

/-- Membership characterization for `l2SplitCone`. -/
@[simp, grind =]
theorem mem_l2SplitCone_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2SplitCone ↔ (∀ i, x i ≠ 0) ∧ ∃ j k, x j * x k < 0 := Iff.rfl

/-- Equivalent sign characterization of `l2SplitCone`. -/
theorem mem_l2SplitCone_iff_pos_neg {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2SplitCone ↔ l2ZeroIdx x = ∅ ∧ (l2PosIdx x).Nonempty ∧ (l2NegIdx x).Nonempty := by
  rw [mem_l2SplitCone_iff]
  constructor
  · rintro ⟨hne, j, k, hjk⟩
    refine ⟨Set.eq_empty_iff_forall_notMem.2 hne, ?_⟩
    rcases mul_neg_iff.1 hjk with ⟨hj, hk⟩ | ⟨hj, hk⟩
    · exact ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    · exact ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
  · rintro ⟨hz, ⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨fun i ↦ Set.eq_empty_iff_forall_notMem.1 hz i, j, k, mul_neg_of_pos_of_neg hj hk⟩

end ProjectionAndSets

/-! ### Gâteaux Directional Differentiability and Everywhere Non-Differentiability -/

section Differentiability

/-- Explicit Gâteaux directional derivative of `ProperCone.nonnegL2Cone.proj` at `x` along `w`. -/
noncomputable def nonnegL2ConeProjDirDeriv (x w : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun i ↦ if 0 < x i ∨ (x i = 0 ∧ 0 < w i) then w i else 0,
    (lp.memℓp w).mono' fun i ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      split_ifs <;> simp⟩

/-- Definitional coordinate formula for `nonnegL2ConeProjDirDeriv`. -/
@[simp, grind =]
theorem nonnegL2ConeProjDirDeriv_apply (x w : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    nonnegL2ConeProjDirDeriv x w i =
      if 0 < x i ∨ (x i = 0 ∧ 0 < w i) then w i else 0 := rfl

/-- `ProperCone.nonnegL2Cone.proj` is Gâteaux directionally differentiable everywhere on `ℓ²(ℕ)`. -/
theorem hasGateauxDirDerivAt_nonnegL2Cone_proj (x w : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasGateauxDirDerivAt ProperCone.nonnegL2Cone.proj x w (nonnegL2ConeProjDirDeriv x w) := by
  rw [hasGateauxDirDerivAt_iff, tendsto_iff_norm_sub_tendsto_zero]
  let d := nonnegL2ConeProjDirDeriv x w
  let f : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦
    t⁻¹ • (ProperCone.nonnegL2Cone.proj (x + t • w) - ProperCone.nonnegL2Cone.proj x) - d
  let g : ℝ → ℕ → ℝ := fun t i ↦ (f t i) ^ 2
  have hf_eq : ∀ (t : ℝ) (i : ℕ),
      f t i = t⁻¹ * (max (x i + t * w i) 0 - max (x i) 0) - d i := fun t i ↦ by
    change t⁻¹ * (ProperCone.nonnegL2Cone.proj (x + t • w) i -
      ProperCone.nonnegL2Cone.proj x i) - d i = _
    rw [nonnegL2Cone_proj_apply, nonnegL2Cone_proj_apply]
    rfl
  have hbound : Summable (fun i : ℕ ↦ (2 * |w i|) ^ 2) := by
    have h4 : Summable (fun i : ℕ ↦ (4 : ℝ) * |w i| ^ 2) :=
      ((lp.memℓp w).summable (by norm_num)).mul_left 4 |>.congr fun i ↦ by
        simp [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    exact h4.congr fun i ↦ by ring
  have hpt : ∀ i : ℕ, Tendsto (fun t ↦ g t i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro i
    refine Tendsto.congr' ?_ tendsto_const_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ * (max (x i + t * w i) 0 - max (x i) 0) = d i := by
      rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
      · by_cases hw : w i = 0
        · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
          simp [d, hw, hneg.le, hneg.not_gt, hneg.ne]
        · have hw_pos : 0 < |w i| := abs_pos.2 hw
          filter_upwards [Ioo_mem_nhdsGT (div_pos (neg_pos.2 hneg) hw_pos)] with t ht
          have htw : t * w i ≤ |t * w i| := le_abs_self _
          have hlt : |t * w i| < -x i := by
            rw [abs_mul, abs_of_pos ht.1]
            exact (lt_div_iff₀ hw_pos).1 ht.2
          have hneg' : x i + t * w i ≤ 0 := by linarith
          simp [d, hneg.le, hneg', hneg.not_gt, hneg.ne]
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        by_cases hw : 0 < w i
        · have htw : 0 ≤ t * w i := mul_nonneg ht.le hw.le
          simp only [d, nonnegL2ConeProjDirDeriv_apply, hzero, lt_self_iff_false, true_and, hw,
            or_true, ite_true, zero_add, max_eq_left htw, max_self (0 : ℝ), sub_zero]
          rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
        · have htw : t * w i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.1 hw)
          simp [d, hzero, hw, max_eq_right htw]
      · by_cases hw : w i = 0
        · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
          simp [d, hw, hpos, hpos.le]
        · have hw_pos : 0 < |w i| := abs_pos.2 hw
          filter_upwards [Ioo_mem_nhdsGT (div_pos hpos hw_pos)] with t ht
          have htw : -(t * w i) ≤ |t * w i| := neg_le_abs _
          have hlt : |t * w i| < x i := by
            rw [abs_mul, abs_of_pos ht.1]
            exact (lt_div_iff₀ hw_pos).1 ht.2
          have hpos' : 0 ≤ x i + t * w i := by linarith
          simp only [d, nonnegL2ConeProjDirDeriv_apply, hpos, true_or, ite_true,
            max_eq_left hpos', max_eq_left hpos.le, add_sub_cancel_left]
          rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
    filter_upwards [hev] with t ht
    change 0 = (f t i) ^ 2
    rw [hf_eq, ht, sub_self, sq, mul_zero]
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ‖g t i‖ ≤ (2 * |w i|) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) i
    have hdiff : |t⁻¹ * (max (x i + t * w i) 0 - max (x i) 0)| ≤ |w i| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 ht)]
      have hsub := abs_max_zero_sub_max_zero_le (x i + t * w i) (x i)
      rw [add_sub_cancel_left, abs_mul, abs_of_pos ht] at hsub
      calc t⁻¹ * |max (x i + t * w i) 0 - max (x i) 0|
          ≤ t⁻¹ * (t * |w i|) := mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 ht.le)
        _ = |w i| := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    have hd : |d i| ≤ |w i| := by dsimp [d]; split_ifs <;> simp
    have hsum_abs : |f t i| ≤ 2 * |w i| := by
      rw [hf_eq]
      calc |t⁻¹ * (max (x i + t * w i) 0 - max (x i) 0) - d i|
          ≤ |t⁻¹ * (max (x i + t * w i) 0 - max (x i) 0)| + |d i| := abs_sub _ _
        _ ≤ |w i| + |w i| := add_le_add hdiff hd
        _ = 2 * |w i| := by ring
    change |(f t i) ^ 2| ≤ (2 * |w i|) ^ 2
    rw [abs_of_nonneg (sq_nonneg _)]
    have hsq : |f t i| ^ 2 ≤ (2 * |w i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    simpa [sq_abs] using hsq
  have htsum : Tendsto (fun t ↦ ∑' i, g t i) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hbound hpt hle
  have hnorm_sq : Tendsto (fun t ↦ ‖f t‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    htsum.congr fun t ↦ (lp_norm_sq_eq_tsum (f t)).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (f t))

/-- `ProperCone.nonnegL2Cone.proj` is nowhere Fréchet differentiable on `ℓ²(ℕ)`. -/
theorem not_differentiableAt_nonnegL2Cone_proj (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ¬ DifferentiableAt ℝ ProperCone.nonnegL2Cone.proj x := by
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hz
    let w₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 i (1 : ℝ)
    let w₂ : lp (fun _ : ℕ ↦ ℝ) 2 := -lp.single 2 i (1 : ℝ)
    refine not_differentiableAt_of_hasGateauxDirDerivAt_add_ne
      (hasGateauxDirDerivAt_nonnegL2Cone_proj x w₁)
      (hasGateauxDirDerivAt_nonnegL2Cone_proj x w₂)
      (hasGateauxDirDerivAt_nonnegL2Cone_proj x (w₁ + w₂)) ?_
    intro hadd
    have hi_eq := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v i) hadd
    simp only [lp.coeFn_add, Pi.add_apply, nonnegL2ConeProjDirDeriv_apply, w₁, w₂,
      lp.coeFn_neg, Pi.neg_apply, lp.single_apply_self, add_neg_cancel, lp.coeFn_zero,
      Pi.zero_apply, hi, lt_self_iff_false, true_and, zero_lt_one, or_true, ↓reduceIte] at hi_eq
    norm_num at hi_eq
  · push Not at hz
    intro hdiff
    let L := fderiv ℝ ProperCone.nonnegL2Cone.proj x
    have hL : HasFDerivAt ProperCone.nonnegL2Cone.proj L x := hdiff.hasFDerivAt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hL.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 8))
    have htend : Tendsto (fun n : ℕ ↦ (x n) ^ 2) atTop (𝓝 0) :=
      (((lp.memℓp x).summable (by norm_num)).congr fun n ↦ by
        simp [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs]).tendsto_atTop_zero
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 htend ((δ / 2) ^ 2) (sq_pos_of_pos (half_pos hδ))
    have hxn_sq : (x n) ^ 2 < (δ / 2) ^ 2 := by
      have hnn : 0 ≤ (x n) ^ 2 := sq_nonneg (x n)
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hn n le_rfl
    have hxn_abs : |x n| < δ / 2 := by
      have hsq : |x n| ^ 2 < (δ / 2) ^ 2 := by simpa [sq_abs] using hxn_sq
      nlinarith [abs_nonneg (x n), half_pos hδ]
    let u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (-2 * x n)
    let v : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (-(1 / 2 : ℝ) * x n)
    have huv : u = (4 : ℝ) • v := by
      ext j
      simp only [u, v, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      rcases eq_or_ne j n with rfl | hne
      · simp; ring
      · simp [Pi.single_eq_of_ne hne]
    have hu_norm : ‖u‖ = 2 * |x n| := by
      dsimp [u]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, abs_mul]
      norm_num
    have hv_norm : ‖v‖ = (1 / 2 : ℝ) * |x n| := by
      dsimp [v]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, abs_mul]
      norm_num
    have hu_ball : x + u ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hu_norm]; linarith
    have hv_ball : x + v ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith
    let P := ProperCone.nonnegL2Cone.proj
    have hLu : ‖P (x + u) - P x - L u‖ ≤ (1 / 8 : ℝ) * ‖u‖ := by
      simpa [P, add_sub_cancel_left] using hball hu_ball
    have hLv : ‖P (x + v) - P x - L v‖ ≤ (1 / 8 : ℝ) * ‖v‖ := by
      simpa [P, add_sub_cancel_left] using hball hv_ball
    have hcomb : P (x + u) - P x - (4 : ℝ) • (P (x + v) - P x) =
        (P (x + u) - P x - L u) - (4 : ℝ) • (P (x + v) - P x - L v) := by
      rw [huv, map_smul, smul_sub]; module
    have hle_rhs : ‖P (x + u) - P x - (4 : ℝ) • (P (x + v) - P x)‖ ≤ (1 / 2 : ℝ) * |x n| := by
      rw [hcomb]
      calc ‖(P (x + u) - P x - L u) - (4 : ℝ) • (P (x + v) - P x - L v)‖
          ≤ ‖P (x + u) - P x - L u‖ + ‖(4 : ℝ) • (P (x + v) - P x - L v)‖ := norm_sub_le _ _
        _ = ‖P (x + u) - P x - L u‖ + 4 * ‖P (x + v) - P x - L v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 8 : ℝ) * ‖u‖ + 4 * ((1 / 8 : ℝ) * ‖v‖) := by gcongr
        _ = (1 / 2 : ℝ) * |x n| := by rw [hu_norm, hv_norm]; ring
    have hexact : P (x + u) - P x - (4 : ℝ) • (P (x + v) - P x) =
        lp.single 2 n (if 0 < x n then x n else -x n) := by
      ext j
      simp only [P, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, Pi.sub_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, nonnegL2Cone_proj_apply, u, v, lp.single_apply]
      rcases eq_or_ne j n with rfl | hne
      · simp only [Pi.single_eq_same]
        rcases lt_or_gt_of_ne (hz j) with hneg | hpos
        · have hx1 : 0 ≤ x j + -2 * x j := by linarith
          have hx2 : x j + -(1 / 2 : ℝ) * x j ≤ 0 := by linarith
          rw [ite_eq_right hneg.not_gt, max_eq_left hx1, max_eq_right hneg.le,
            max_eq_right hx2]
          ring
        · have hx1 : x j + -2 * x j ≤ 0 := by linarith
          have hx2 : 0 ≤ x j + -(1 / 2 : ℝ) * x j := by linarith
          rw [ite_eq_left hpos, max_eq_right hx1, max_eq_left hpos.le, max_eq_left hx2]
          ring
      · simp [Pi.single_eq_of_ne hne]
    have hnorm_lhs : ‖P (x + u) - P x - (4 : ℝ) • (P (x + v) - P x)‖ = |x n| := by
      rw [hexact, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]
      split_ifs <;> simp
    have hxn_pos : 0 < |x n| := abs_pos.2 (hz n)
    linarith

/-- Non-vacuity witness on `l2PosCone`: there exists `x ∈ l2PosCone` where
`ProperCone.nonnegL2Cone.proj` is Gâteaux directionally differentiable along every direction
yet not Fréchet differentiable. -/
theorem exists_mem_l2PosCone_not_differentiableAt :
    ∃ x ∈ l2PosCone,
      (∀ w, HasGateauxDirDerivAt ProperCone.nonnegL2Cone.proj x w
        (nonnegL2ConeProjDirDeriv x w)) ∧
      ¬ DifferentiableAt ℝ ProperCone.nonnegL2Cone.proj x := by
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ (1 : ℝ) / ((i : ℝ) + 1), inv_nat_add_one_memℓp⟩
  refine ⟨x, fun i ↦ by change 0 < (1 : ℝ) / ((i : ℝ) + 1); positivity,
    fun w ↦ hasGateauxDirDerivAt_nonnegL2Cone_proj x w,
    not_differentiableAt_nonnegL2Cone_proj x⟩

/-- Non-vacuity witness on `l2NegCone`: there exists `x ∈ l2NegCone` where
`ProperCone.nonnegL2Cone.proj` is Gâteaux directionally differentiable along every direction
yet not Fréchet differentiable. -/
theorem exists_mem_l2NegCone_not_differentiableAt :
    ∃ x ∈ l2NegCone,
      (∀ w, HasGateauxDirDerivAt ProperCone.nonnegL2Cone.proj x w
        (nonnegL2ConeProjDirDeriv x w)) ∧
      ¬ DifferentiableAt ℝ ProperCone.nonnegL2Cone.proj x := by
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ -((1 : ℝ) / ((i : ℝ) + 1)), inv_nat_add_one_memℓp.neg⟩
  refine ⟨x, fun i ↦ neg_lt_zero.2 (by positivity),
    fun w ↦ hasGateauxDirDerivAt_nonnegL2Cone_proj x w,
    not_differentiableAt_nonnegL2Cone_proj x⟩

/-- Non-vacuity witness on `l2SplitCone`: there exists `x ∈ l2SplitCone` where
`ProperCone.nonnegL2Cone.proj` is Gâteaux directionally differentiable along every direction
yet not Fréchet differentiable. -/
theorem exists_mem_l2SplitCone_not_differentiableAt :
    ∃ x ∈ l2SplitCone,
      (∀ w, HasGateauxDirDerivAt ProperCone.nonnegL2Cone.proj x w
        (nonnegL2ConeProjDirDeriv x w)) ∧
      ¬ DifferentiableAt ℝ ProperCone.nonnegL2Cone.proj x := by
  let invN : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ (1 : ℝ) / ((i : ℝ) + 1), inv_nat_add_one_memℓp⟩
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := invN - (2 : ℝ) • lp.single 2 0 (1 : ℝ)
  have hx_apply : ∀ j, x j = (1 : ℝ) / ((j : ℝ) + 1) -
      2 * lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) j := fun _ ↦ rfl
  have hx0 : x 0 = -1 := by
    rw [hx_apply, lp.single_apply_self]
    norm_num
  have hx1 : x 1 = 1 / 2 := by
    rw [hx_apply, lp.single_apply_ne (j := 1) (hij := by omega)]
    norm_num
  refine ⟨x, ⟨fun i ↦ ?_, 0, 1, ?_⟩,
    fun w ↦ hasGateauxDirDerivAt_nonnegL2Cone_proj x w,
    not_differentiableAt_nonnegL2Cone_proj x⟩
  · rcases eq_or_ne i 0 with rfl | hne
    · rw [hx0]; norm_num
    · rw [hx_apply, lp.single_apply_ne (j := i) (hij := hne), mul_zero, sub_zero]
      positivity
  · rw [hx0, hx1]
    norm_num

end Differentiability

/-! ### Regular Coderivative of `ProperCone.nonnegL2Cone.proj` -/

section RegularCoderivative

private lemma inner_sub_proj_single_perturb (xBar y z : lp (fun _ : ℕ ↦ ℝ) 2) (j : ℕ) (t : ℝ) :
    ⟪z, (xBar + t • lp.single 2 j (1 : ℝ)) - xBar⟫_ℝ -
      ⟪y, ProperCone.nonnegL2Cone.proj (xBar + t • lp.single 2 j (1 : ℝ)) -
        ProperCone.nonnegL2Cone.proj xBar⟫_ℝ =
      t * z j - (max (xBar j + t) 0 - max (xBar j) 0) * y j := by
  have hfst : ⟪z, (xBar + t • lp.single 2 j (1 : ℝ)) - xBar⟫_ℝ = t * z j := by
    rw [add_sub_cancel_left, inner_smul_right, lp.inner_single_right (𝕜 := ℝ)]
    simp [RCLike.inner_apply, conj_trivial]
  have hproj : ProperCone.nonnegL2Cone.proj (xBar + t • lp.single 2 j (1 : ℝ)) -
      ProperCone.nonnegL2Cone.proj xBar =
      (max (xBar j + t) 0 - max (xBar j) 0) • lp.single 2 j (1 : ℝ) := by
    ext i
    simp only [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, nonnegL2Cone_proj_apply, lp.single_apply]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [Pi.single_eq_of_ne hne]
  rw [hfst, hproj, inner_smul_right, lp.inner_single_right (𝕜 := ℝ)]
  simp [RCLike.inner_apply, conj_trivial]

private lemma single_perturb_norm {xBar : lp (fun _ : ℕ ↦ ℝ) 2} {j : ℕ} {t : ℝ} :
    ‖(xBar + t • lp.single 2 j (1 : ℝ)) - xBar‖ = |t| := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]

private lemma single_step_coord_bound {xn : lp (fun _ : ℕ ↦ ℝ) 2}
    {εn : ℝ} {un dn : lp (fun _ : ℕ ↦ ℝ) 2}
    (hstep : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ w, ‖w - xn‖ < δ →
      ‖ProperCone.nonnegL2Cone.proj w - ProperCone.nonnegL2Cone.proj xn‖ < δ →
      ⟪un, w - xn⟫_ℝ -
        ⟪dn, ProperCone.nonnegL2Cone.proj w - ProperCone.nonnegL2Cone.proj xn⟫_ℝ ≤
        (εn + η) * max ‖w - xn‖
          ‖ProperCone.nonnegL2Cone.proj w - ProperCone.nonnegL2Cone.proj xn‖)
    (j : ℕ) :
    (0 < xn j → |un j - dn j| ≤ εn) ∧ (xn j < 0 → |un j| ≤ εn) ∧
      (xn j = 0 → -εn ≤ un j ∧ un j ≤ dn j + εn) := by
  have hsingle : ∀ (η : ℝ), 0 < η → ∃ δ > (0 : ℝ), ∀ t : ℝ, |t| < δ →
      t * un j - (max (xn j + t) 0 - max (xn j) 0) * dn j ≤ (εn + η) * |t| := by
    intro η hη
    obtain ⟨δ, hδ, hball⟩ := hstep η hη
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have norm_proj_le : ∀ w : lp (fun _ : ℕ ↦ ℝ) 2,
        ‖ProperCone.nonnegL2Cone.proj w - ProperCone.nonnegL2Cone.proj xn‖ ≤ ‖w - xn‖ := fun w ↦ by
      simpa [dist_eq_norm] using nonnegL2Cone_proj_lipschitz.dist_le_mul w xn
    have hw : ‖(xn + t • lp.single 2 j (1 : ℝ)) - xn‖ < δ := by rwa [single_perturb_norm]
    have hle := hball _ hw ((norm_proj_le _).trans_lt hw)
    rwa [inner_sub_proj_single_perturb, max_eq_left (norm_proj_le _), single_perturb_norm] at hle
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun hzero ↦ ?_⟩
  · refine le_of_forall_pos_le_add (α := ℝ) fun η hη ↦ ?_
    obtain ⟨δ, hδ, hs⟩ := hsingle η hη
    let t : ℝ := min (δ / 2) (xn j / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hpos)
    have h1 := hs t (by rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have h2 := hs (-t) (by
      rw [abs_neg, abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    rw [max_eq_left (by linarith : 0 ≤ xn j + t), max_eq_left hpos.le, add_sub_cancel_left,
      abs_of_pos ht_pos] at h1
    rw [max_eq_left (by linarith [min_le_right (δ / 2) (xn j / 2)] : 0 ≤ xn j + -t),
      max_eq_left hpos.le, add_sub_cancel_left, abs_neg, abs_of_pos ht_pos] at h2
    exact abs_sub_le_iff.2 ⟨(mul_le_mul_iff_right₀ ht_pos).1 (by linarith),
      (mul_le_mul_iff_right₀ ht_pos).1 (by linarith)⟩
  · refine le_of_forall_pos_le_add (α := ℝ) fun η hη ↦ ?_
    obtain ⟨δ, hδ, hs⟩ := hsingle η hη
    let t : ℝ := min (δ / 2) (-xn j / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos (neg_pos.2 hneg))
    have h1 := hs t (by rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have h2 := hs (-t) (by
      rw [abs_neg, abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    rw [max_eq_right (by linarith [min_le_right (δ / 2) (-xn j / 2)] : xn j + t ≤ 0),
      max_eq_right hneg.le, sub_self, zero_mul, sub_zero, abs_of_pos ht_pos] at h1
    rw [max_eq_right (by linarith : xn j + -t ≤ 0), max_eq_right hneg.le, sub_self, zero_mul,
      sub_zero, abs_neg, abs_of_pos ht_pos] at h2
    have ha : un j * t ≤ (εn + η) * t := by linarith
    have hb : (-un j) * t ≤ (εn + η) * t := by linarith
    exact abs_le.2 ⟨by linarith [(mul_le_mul_iff_left₀ ht_pos).1 hb],
      (mul_le_mul_iff_left₀ ht_pos).1 ha⟩
  · constructor
    · refine neg_le.1 (le_of_forall_pos_le_add (α := ℝ) fun η hη ↦ ?_)
      obtain ⟨δ, hδ, hs⟩ := hsingle η hη
      let t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ
      have h2 := hs (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact half_lt_self hδ)
      rw [hzero, zero_add, max_self (0 : ℝ), max_eq_right (neg_nonpos.2 ht_pos.le), sub_self,
        zero_mul, sub_zero, abs_neg, abs_of_pos ht_pos] at h2
      have hb : (-un j) * t ≤ (εn + η) * t := by linarith
      linarith [(mul_le_mul_iff_left₀ ht_pos).1 hb]
    · refine le_of_forall_pos_le_add (α := ℝ) fun η hη ↦ ?_
      obtain ⟨δ, hδ, hs⟩ := hsingle η hη
      let t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ
      have h1 := hs t (by rw [abs_of_pos ht_pos]; exact half_lt_self hδ)
      rw [hzero, zero_add, max_self (0 : ℝ), max_eq_left ht_pos.le, sub_zero,
        abs_of_pos ht_pos] at h1
      have ha : (un j - dn j) * t ≤ (εn + η) * t := by linarith
      linarith [(mul_le_mul_iff_left₀ ht_pos).1 ha]

private lemma reg_coderiv_single_bound {xBar y z : lp (fun _ : ℕ ↦ ℝ) 2}
    (hz : z ∈ VariationalAnalysis.innerRegularCoderivative
      (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y)
    (j : ℕ) :
    (0 < xBar j → z j = y j) ∧ (xBar j < 0 → z j = 0) ∧
      (xBar j = 0 → 0 ≤ z j ∧ z j ≤ y j) := by
  have hreg := (mem_innerRegularCoderivative_singleton_iff_forall_pos
    nonnegL2Cone_proj_lipschitz).1 hz
  have hstep : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ w, ‖w - xBar‖ < δ →
      ‖ProperCone.nonnegL2Cone.proj w - ProperCone.nonnegL2Cone.proj xBar‖ < δ →
      ⟪z, w - xBar⟫_ℝ -
        ⟪y, ProperCone.nonnegL2Cone.proj w - ProperCone.nonnegL2Cone.proj xBar⟫_ℝ ≤
        ((0 : ℝ) + η) * max ‖w - xBar‖
          ‖ProperCone.nonnegL2Cone.proj w - ProperCone.nonnegL2Cone.proj xBar‖ := by
    intro η hη
    obtain ⟨δ, hδ, hball⟩ := hreg η hη
    refine ⟨δ, hδ, fun w hw _ ↦ (hball w hw).trans ?_⟩
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le
  have hbd := single_step_coord_bound hstep j
  refine ⟨fun hpos ↦ sub_eq_zero.1 (abs_nonpos_iff.1 (hbd.1 hpos)),
    fun hneg ↦ abs_nonpos_iff.1 (hbd.2.1 hneg),
    fun hzero ↦ by simpa only [neg_zero, add_zero] using hbd.2.2 hzero⟩

private lemma term_le_tail_of_reg_conds {xBar y z u : lp (fun _ : ℕ ↦ ℝ) 2}
    (hpos : ∀ i ∈ l2PosIdx xBar, z i = y i) (hneg : ∀ i ∈ l2NegIdx xBar, z i = 0)
    (hzero : ∀ i ∈ l2ZeroIdx xBar, 0 ≤ z i ∧ z i ≤ y i) {S : Finset ℕ} {δ : ℝ}
    (hδ : ∀ i ∈ S, xBar i ≠ 0 → δ ≤ |xBar i|) (hu : ‖u - xBar‖ < δ) (i : ℕ) :
    z i * (u i - xBar i) - y i * (max (u i) 0 - max (xBar i) 0) ≤
      if i ∈ S then 0 else |y i| * |u i - xBar i| := by
  have hi_norm : |u i - xBar i| ≤ ‖u - xBar‖ := by
    simpa [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u - xBar) i
  have hzero_le : ∀ j, xBar j = 0 →
      z j * (u j - xBar j) - y j * (max (u j) 0 - max (xBar j) 0) ≤ 0 := fun j hj ↦ by
    obtain ⟨hz0, hzy⟩ := hzero j hj
    rw [hj, sub_zero, max_self (0 : ℝ), sub_zero]
    rcases le_total (u j) 0 with huj | huj
    · rw [max_eq_right huj, mul_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hz0 huj
    · rw [max_eq_left huj]
      nlinarith
  split_ifs with hiS
  · rcases lt_trichotomy (xBar i) 0 with hxi | hxi | hxi
    · have hui : u i < 0 := by
        have hlt : |u i - xBar i| < |xBar i| :=
          (hi_norm.trans_lt hu).trans_le (hδ i hiS hxi.ne)
        rw [abs_of_neg hxi] at hlt
        linarith [(abs_lt.1 hlt).2]
      rw [hneg i hxi, zero_mul, zero_sub, max_eq_right hui.le, max_eq_right hxi.le,
        sub_self, mul_zero, neg_zero]
    · exact hzero_le i hxi
    · have hui : 0 < u i := by
        have hlt : |u i - xBar i| < |xBar i| :=
          (hi_norm.trans_lt hu).trans_le (hδ i hiS hxi.ne')
        rw [abs_of_pos hxi] at hlt
        linarith [(abs_lt.1 hlt).1]
      rw [hpos i hxi, max_eq_left hui.le, max_eq_left hxi.le, sub_self]
  · rcases lt_trichotomy (xBar i) 0 with hxi | hxi | hxi
    · rw [hneg i hxi, zero_mul, zero_sub, max_eq_right hxi.le, sub_zero]
      rcases le_total (u i) 0 with hui | hui
      · rw [max_eq_right hui, mul_zero, neg_zero]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      · rw [max_eq_left hui]
        have hu_le : u i ≤ |u i - xBar i| := by
          have : u i ≤ u i - xBar i := by linarith
          exact this.trans (le_abs_self _)
        calc -(y i * u i) ≤ |y i * u i| := neg_le_abs _
          _ = |y i| * |u i| := abs_mul _ _
          _ = |y i| * u i := by rw [abs_of_nonneg hui]
          _ ≤ |y i| * |u i - xBar i| := mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
    · exact (hzero_le i hxi).trans (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · rw [hpos i hxi, max_eq_left hxi.le]
      rcases le_total (u i) 0 with hui | hui
      · rw [max_eq_right hui]
        have heq : y i * (u i - xBar i) - y i * (0 - xBar i) = y i * u i := by ring
        rw [heq]
        have hnu_le : -u i ≤ |u i - xBar i| := by
          have : -u i ≤ -(u i - xBar i) := by linarith
          exact this.trans (neg_le_abs _)
        calc y i * u i ≤ |y i * u i| := le_abs_self _
          _ = |y i| * |u i| := abs_mul _ _
          _ = |y i| * (-u i) := by rw [abs_of_nonpos hui]
          _ ≤ |y i| * |u i - xBar i| := mul_le_mul_of_nonneg_left hnu_le (abs_nonneg _)
      · rw [max_eq_left hui, sub_self]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma lp_summable_mul (a b : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun i ↦ a i * b i := by
  simpa [RCLike.inner_apply, conj_trivial, mul_comm] using lp.summable_inner (𝕜 := ℝ) a b

/-- Exact characterization of the regular coderivative of `ProperCone.nonnegL2Cone.proj` in
`ℓ²(ℕ)`. -/
theorem innerRegularCoderivative_proj_nonnegL2Cone (xBar y z : lp (fun _ : ℕ ↦ ℝ) 2) :
    z ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ↔
      (∀ i ∈ l2PosIdx xBar, z i = y i) ∧ (∀ i ∈ l2NegIdx xBar, z i = 0) ∧
        (∀ i ∈ l2ZeroIdx xBar, 0 ≤ z i ∧ z i ≤ y i) := by
  constructor
  · intro hz
    refine ⟨fun i hi ↦ (reg_coderiv_single_bound hz i).1 hi,
      fun i hi ↦ (reg_coderiv_single_bound hz i).2.1 hi,
      fun i hi ↦ (reg_coderiv_single_bound hz i).2.2 hi⟩
  · rintro ⟨hpos, hneg, hzero⟩
    rw [mem_innerRegularCoderivative_singleton_iff_forall_pos nonnegL2Cone_proj_lipschitz]
    intro ε hε
    have hsum_y := lp_hasSum_sq y
    rw [HasSum, Metric.tendsto_nhds] at hsum_y
    obtain ⟨S, hS⟩ := (hsum_y (ε ^ 2) (sq_pos_of_pos hε)).exists
    let yAbs : lp (fun _ : ℕ ↦ ℝ) 2 := lp.toNorm y
    let yTail : lp (fun _ : ℕ ↦ ℝ) 2 := yAbs - ∑ i ∈ S, lp.single 2 i (yAbs i)
    have hyAbs_apply : ∀ i, yAbs i = |y i| := fun i ↦ rfl
    have hyTail_norm : ‖yTail‖ ≤ ε := by
      have hsq : ‖yTail‖ ^ 2 = ‖yAbs‖ ^ 2 - ∑ i ∈ S, ‖yAbs i‖ ^ 2 := by
        have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have h := lp.norm_compl_sum_single hp yAbs S
        simpa [yTail, ENNReal.toReal_ofNat] using h
      have htail_lt : ‖yTail‖ ^ 2 < ε ^ 2 := by
        rw [hsq, lp.norm_toNorm]
        have hsum_eq : ∑ i ∈ S, ‖yAbs i‖ ^ 2 = ∑ i ∈ S, (y i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hyAbs_apply, Real.norm_eq_abs, abs_abs, sq_abs]
        rw [hsum_eq]
        rw [Real.dist_eq, abs_sub_comm] at hS
        exact (le_abs_self _).trans_lt hS
      nlinarith [norm_nonneg yTail, hε]
    let T : Finset ℕ := S.filter (fun i ↦ xBar i ≠ 0)
    let δ : ℝ := if hT : T.Nonempty then T.inf' hT (fun i ↦ |xBar i|) else 1
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hT
      · rw [Finset.lt_inf'_iff]
        intro i hi
        exact abs_pos.2 (Finset.mem_filter.1 hi).2
      · exact zero_lt_one
    have hδ_le : ∀ i ∈ S, xBar i ≠ 0 → δ ≤ |xBar i| := by
      intro i hiS hxi
      have hiT : i ∈ T := Finset.mem_filter.2 ⟨hiS, hxi⟩
      have hT : T.Nonempty := ⟨i, hiT⟩
      dsimp [δ]
      rw [dite_eq_left hT]
      exact Finset.inf'_le (fun j ↦ |xBar j|) hiT
    refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
    have hyTail_apply : ∀ i, yTail i = if i ∈ S then 0 else |y i| := fun i ↦ by
      simp only [yTail, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_single, Pi.sub_apply,
        Finset.sum_apply, Finset.sum_pi_single, hyAbs_apply]
      split_ifs <;> simp
    have hsum1 : Summable (fun i ↦ z i * (u i - xBar i) -
        y i * (max (u i) 0 - max (xBar i) 0)) := by
      have hs := (lp_summable_mul z (u - xBar)).sub
        (lp_summable_mul y (ProperCone.nonnegL2Cone.proj u - ProperCone.nonnegL2Cone.proj xBar))
      refine hs.congr fun i ↦ ?_
      change z i * (u i - xBar i) -
        y i * (ProperCone.nonnegL2Cone.proj u i - ProperCone.nonnegL2Cone.proj xBar i) = _
      rw [nonnegL2Cone_proj_apply, nonnegL2Cone_proj_apply]
    have hsum2 : Summable (fun i ↦ if i ∈ S then (0 : ℝ) else |y i| * |u i - xBar i|) :=
      (lp_summable_mul yTail (lp.toNorm (u - xBar))).congr fun i ↦ by
        have hnorm_apply : (lp.toNorm (u - xBar)) i = |u i - xBar i| := rfl
        rw [hyTail_apply, hnorm_apply]
        split_ifs <;> simp
    have hinner_eq : ⟪z, u - xBar⟫_ℝ -
        ⟪y, ProperCone.nonnegL2Cone.proj u - ProperCone.nonnegL2Cone.proj xBar⟫_ℝ =
        ∑' i, (z i * (u i - xBar i) - y i * (max (u i) 0 - max (xBar i) 0)) := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
        ← (lp.summable_inner (𝕜 := ℝ) z (u - xBar)).tsum_sub
          (lp.summable_inner (𝕜 := ℝ) y (ProperCone.nonnegL2Cone.proj u -
            ProperCone.nonnegL2Cone.proj xBar))]
      refine tsum_congr fun i ↦ ?_
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
      change (u i - xBar i) * z i -
        (ProperCone.nonnegL2Cone.proj u i - ProperCone.nonnegL2Cone.proj xBar i) * y i = _
      rw [nonnegL2Cone_proj_apply, nonnegL2Cone_proj_apply]
      ring
    have hcs : ∑' i, (if i ∈ S then (0 : ℝ) else |y i| * |u i - xBar i|) =
        ⟪yTail, lp.toNorm (u - xBar)⟫_ℝ := by
      rw [lp.inner_eq_tsum]
      refine tsum_congr fun i ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, hyTail_apply]
      have hnorm_apply : (lp.toNorm (u - xBar)) i = |u i - xBar i| := rfl
      rw [hnorm_apply]
      split_ifs <;> simp [mul_comm]
    calc ⟪z, u - xBar⟫_ℝ -
          ⟪y, ProperCone.nonnegL2Cone.proj u - ProperCone.nonnegL2Cone.proj xBar⟫_ℝ
        = ∑' i, (z i * (u i - xBar i) - y i * (max (u i) 0 - max (xBar i) 0)) := hinner_eq
      _ ≤ ∑' i, (if i ∈ S then (0 : ℝ) else |y i| * |u i - xBar i|) :=
          hsum1.tsum_le_tsum (term_le_tail_of_reg_conds hpos hneg hzero hδ_le hu) hsum2
      _ = ⟪yTail, lp.toNorm (u - xBar)⟫_ℝ := hcs
      _ ≤ ‖yTail‖ * ‖lp.toNorm (u - xBar)‖ := real_inner_le_norm _ _
      _ = ‖yTail‖ * ‖u - xBar‖ := by rw [lp.norm_toNorm]
      _ ≤ ε * ‖u - xBar‖ := mul_le_mul_of_nonneg_right hyTail_norm (norm_nonneg _)

/-- Set-equality form of the regular coderivative characterization for
`ProperCone.nonnegL2Cone.proj`. -/
theorem innerRegularCoderivative_proj_nonnegL2Cone_eq (xBar y : lp (fun _ : ℕ ↦ ℝ) 2) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      {z : lp (fun _ : ℕ ↦ ℝ) 2 | (∀ i ∈ l2PosIdx xBar, z i = y i) ∧
        (∀ i ∈ l2NegIdx xBar, z i = 0) ∧ (∀ i ∈ l2ZeroIdx xBar, 0 ≤ z i ∧ z i ≤ y i)} := by
  ext z
  exact innerRegularCoderivative_proj_nonnegL2Cone xBar y z

/-- Counterexample demonstrating that replacing `l2ZeroIdx` by `l2ZeroIdxTypo` renders the regular
coderivative formula false. -/
theorem erratum_l2ZeroIdxTypo_counterexample :
    ∃ xBar y z : lp (fun _ : ℕ ↦ ℝ) 2,
      z ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ∧
      ¬ ((∀ i ∈ l2PosIdx xBar, z i = y i) ∧ (∀ i ∈ l2NegIdx xBar, z i = 0) ∧
        (∀ i ∈ l2ZeroIdxTypo xBar, 0 ≤ z i ∧ z i ≤ y i)) := by
  let xBar : lp (fun _ : ℕ ↦ ℝ) 2 := -lp.single 2 0 (1 : ℝ)
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := -lp.single 2 0 (1 : ℝ)
  refine ⟨xBar, y, 0, ?_, ?_⟩
  · rw [innerRegularCoderivative_proj_nonnegL2Cone]
    refine ⟨fun i hi ↦ ?_, fun i _ ↦ rfl, fun i hi ↦ ?_⟩
    · simp only [mem_l2PosIdx_iff, xBar, lp.coeFn_neg, Pi.neg_apply, lp.single_apply] at hi
      exfalso
      rcases eq_or_ne i 0 with rfl | hne
      · simp at hi
        norm_num at hi
      · simp [Pi.single_eq_of_ne hne] at hi
    · simp only [mem_l2ZeroIdx_iff, xBar, lp.coeFn_neg, Pi.neg_apply, lp.single_apply] at hi
      rcases eq_or_ne i 0 with rfl | hne
      · simp at hi
      · simp [y, Pi.single_eq_of_ne hne]
  · rintro ⟨_, _, htypo⟩
    have h0 : (0 : ℕ) ∈ l2ZeroIdxTypo xBar := by
      simp [xBar]
    have hineq := (htypo 0 h0).2
    simp only [lp.coeFn_zero, Pi.zero_apply, y, lp.coeFn_neg, Pi.neg_apply,
      lp.single_apply_self] at hineq
    norm_num at hineq

/-- Counterexample demonstrating that the global quotient inequality `(⟪z, u - x̄⟫ - ⟪y, P(u) -
P(x̄)⟫) / ‖u - x̄‖ ≤ 0` fails for some `u ≠ x̄` even when `z` lies in the regular coderivative. -/
theorem erratum_global_quotient_nonpos_counterexample :
    ∃ xBar y z u : lp (fun _ : ℕ ↦ ℝ) 2,
      z ∈ VariationalAnalysis.innerRegularCoderivative
        (fun w ↦ {ProperCone.nonnegL2Cone.proj w}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ∧
      u ≠ xBar ∧
      0 < (⟪z, u - xBar⟫_ℝ -
        ⟪y, ProperCone.nonnegL2Cone.proj u - ProperCone.nonnegL2Cone.proj xBar⟫_ℝ) /
          ‖u - xBar‖ := by
  let xBar : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ (1 : ℝ) / ((i : ℝ) + 1), inv_nat_add_one_memℓp⟩
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := -xBar
  let z : lp (fun _ : ℕ ↦ ℝ) 2 := -xBar
  let u : lp (fun _ : ℕ ↦ ℝ) 2 := xBar - (2 : ℝ) • lp.single 2 0 (1 : ℝ)
  have hx0 : xBar 0 = 1 := by dsimp [xBar]; norm_num
  have hu0 : u 0 = -1 := by
    have h0 : u 0 = xBar 0 - 2 * lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) 0 := rfl
    rw [h0, hx0, lp.single_apply_self]; norm_num
  refine ⟨xBar, y, z, u, ?_, ?_, ?_⟩
  · rw [innerRegularCoderivative_proj_nonnegL2Cone]
    refine ⟨fun _ _ ↦ rfl, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exfalso
      have hpos : 0 < xBar i := by change 0 < (1 : ℝ) / ((i : ℝ) + 1); positivity
      exact hi.not_ge hpos.le
    · exfalso
      have hpos : 0 < xBar i := by change 0 < (1 : ℝ) / ((i : ℝ) + 1); positivity
      exact hpos.ne' hi
  · intro hux
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) hux
    rw [hu0, hx0] at h0; norm_num at h0
  · have hnorm : ‖u - xBar‖ = 2 := by
      rw [show u - xBar = -(2 : ℝ) • lp.single 2 0 (1 : ℝ) by dsimp [u]; module,
        norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg,
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
    have hnum : ⟪z, u - xBar⟫_ℝ -
        ⟪y, ProperCone.nonnegL2Cone.proj u - ProperCone.nonnegL2Cone.proj xBar⟫_ℝ = 1 := by
      have hu_sub : u - xBar = (-2 : ℝ) • lp.single 2 0 (1 : ℝ) := by dsimp [u]; module
      have hproj_sub : ProperCone.nonnegL2Cone.proj u - ProperCone.nonnegL2Cone.proj xBar =
          (-1 : ℝ) • lp.single 2 0 (1 : ℝ) := by
        ext i
        have hlhs : (ProperCone.nonnegL2Cone.proj u - ProperCone.nonnegL2Cone.proj xBar) i =
            max (u i) 0 - max (xBar i) 0 := by
          change ProperCone.nonnegL2Cone.proj u i - ProperCone.nonnegL2Cone.proj xBar i = _
          rw [nonnegL2Cone_proj_apply, nonnegL2Cone_proj_apply]
        have hrhs : ((-1 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) i =
            (-1 : ℝ) * lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) i := rfl
        rw [hlhs, hrhs]
        rcases eq_or_ne i 0 with rfl | hne
        · rw [lp.single_apply_self, hu0, hx0]; norm_num
        · have hui : u i = xBar i := by
            have hi' : u i = xBar i - 2 * lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) i := rfl
            rw [hi', lp.single_apply_ne (j := i) (hij := hne), mul_zero, sub_zero]
          rw [hui, lp.single_apply_ne (j := i) (hij := hne), sub_self, mul_zero]
      rw [hu_sub, hproj_sub, inner_smul_right, inner_smul_right, lp.inner_single_right (𝕜 := ℝ)]
      have hz0 : ⟪z 0, (1 : ℝ)⟫_ℝ = -1 := by
        rw [RCLike.inner_apply, conj_trivial, one_mul]
        change -xBar 0 = -1
        rw [hx0]
      rw [hz0]; norm_num
    rw [hnum, hnorm]
    norm_num

end RegularCoderivative

/-! ### Subset Characterizations and Special Cases -/

section SubsetsAndSpecialCases

/-- Subspace of sequences in `lp (fun _ : ℕ ↦ ℝ) 2` supported on `N : Set ℕ`. -/
def l2Subspace (N : Set ℕ) : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | ∀ i ∈ Nᶜ, x i = 0}

/-- Definitional unfolding of `l2Subspace`. -/
theorem l2Subspace_def (N : Set ℕ) :
    l2Subspace N = {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ i ∈ Nᶜ, x i = 0} := rfl

/-- Membership characterization for `l2Subspace`. -/
@[simp, grind =]
theorem mem_l2Subspace_iff {N : Set ℕ} {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2Subspace N ↔ ∀ i ∈ Nᶜ, x i = 0 := Iff.rfl

/-- Partial positive cone `{x ∈ ℓ² | ∀ i ∈ N, 0 ≤ x i}`. -/
def l2PartialCone (N : Set ℕ) : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | ∀ i ∈ N, 0 ≤ x i}

/-- Definitional unfolding of `l2PartialCone`. -/
theorem l2PartialCone_def (N : Set ℕ) :
    l2PartialCone N = {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ i ∈ N, 0 ≤ x i} := rfl

/-- Membership characterization for `l2PartialCone`. -/
@[simp, grind =]
theorem mem_l2PartialCone_iff {N : Set ℕ} {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2PartialCone N ↔ ∀ i ∈ N, 0 ≤ x i := Iff.rfl

/-- Boundary subset `{x ∈ l2PartialCone N | ∀ i ∈ N, x i = 0}` in `ℓ²(ℕ)`. -/
def l2PartialBoundary (N : Set ℕ) : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | x ∈ l2PartialCone N ∧ ∀ i ∈ N, x i = 0}

/-- Definitional unfolding of `l2PartialBoundary`. -/
theorem l2PartialBoundary_def (N : Set ℕ) :
    l2PartialBoundary N =
      {x : lp (fun _ : ℕ ↦ ℝ) 2 | x ∈ l2PartialCone N ∧ ∀ i ∈ N, x i = 0} := rfl

/-- Membership characterization for `l2PartialBoundary`. -/
@[simp, grind =]
theorem mem_l2PartialBoundary_iff {N : Set ℕ} {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2PartialBoundary N ↔ x ∈ l2PartialCone N ∧ ∀ i ∈ N, x i = 0 := Iff.rfl

/-- Set of sequences strictly positive on `N` and zero on `Nᶜ`. -/
def l2SupportPos (N : Set ℕ) : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | (∀ i ∈ N, 0 < x i) ∧ ∀ i ∈ Nᶜ, x i = 0}

/-- Definitional unfolding of `l2SupportPos`. -/
theorem l2SupportPos_def (N : Set ℕ) :
    l2SupportPos N =
      {x : lp (fun _ : ℕ ↦ ℝ) 2 | (∀ i ∈ N, 0 < x i) ∧ ∀ i ∈ Nᶜ, x i = 0} := rfl

/-- Membership characterization for `l2SupportPos`. -/
@[simp, grind =]
theorem mem_l2SupportPos_iff {N : Set ℕ} {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2SupportPos N ↔ (∀ i ∈ N, 0 < x i) ∧ ∀ i ∈ Nᶜ, x i = 0 := Iff.rfl

/-- Coordinatewise partial ordering `z ⪯_N y`: `z i ≤ y i` on `N` and `z i = y i` on `Nᶜ`. -/
def l2CoordOrder (N : Set ℕ) (z y : lp (fun _ : ℕ ↦ ℝ) 2) : Prop :=
  (∀ i ∈ N, z i ≤ y i) ∧ ∀ i ∈ Nᶜ, z i = y i

/-- Definitional unfolding of `l2CoordOrder`. -/
theorem l2CoordOrder_def (N : Set ℕ) (z y : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2CoordOrder N z y = ((∀ i ∈ N, z i ≤ y i) ∧ ∀ i ∈ Nᶜ, z i = y i) := rfl

/-- Logical characterization of `l2CoordOrder`. -/
@[simp, grind =]
theorem l2CoordOrder_iff {N : Set ℕ} {z y : lp (fun _ : ℕ ↦ ℝ) 2} :
    l2CoordOrder N z y ↔ (∀ i ∈ N, z i ≤ y i) ∧ ∀ i ∈ Nᶜ, z i = y i := Iff.rfl

/-- At `y = 0`, the regular coderivative of `ProperCone.nonnegL2Cone.proj` at any `xBar` equals
`{0}`. -/
theorem innerRegularCoderivative_proj_nonnegL2Cone_zero (xBar : lp (fun _ : ℕ ↦ ℝ) 2) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) 0 =
      {0} := by
  ext z
  rw [innerRegularCoderivative_proj_nonnegL2Cone, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hneg, hzero⟩
    ext i
    rcases lt_trichotomy (xBar i) 0 with hxi | hxi | hxi
    · exact hneg i hxi
    · exact le_antisymm (hzero i hxi).2 (hzero i hxi).1
    · exact hpos i hxi
  · rintro rfl
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

private lemma l2SupportPos_idx_sets {M : Set ℕ} {xBar : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : xBar ∈ l2SupportPos M) :
    l2PosIdx xBar = M ∧ l2NegIdx xBar = ∅ ∧ l2ZeroIdx xBar = Mᶜ := by
  rw [mem_l2SupportPos_iff] at hx
  refine ⟨Set.ext fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ hx.1 i hi⟩,
    Set.eq_empty_iff_forall_notMem.2 fun i hi ↦ ?_,
    Set.ext fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ hx.2 i hi⟩⟩
  · by_contra hiM
    exact (hi.ne' (hx.2 i hiM))
  · by_cases hiM : i ∈ M
    · exact hi.not_ge (hx.1 i hiM).le
    · exact hi.ne (hx.2 i hiM)
  · intro hiM
    exact (hx.1 i hiM).ne' hi

/-- When `xBar ∈ l2SupportPos M`, `y ∈ l2PartialCone Mᶜ` iff
`y ∈ innerRegularCoderivative ... xBar ... y`. -/
theorem mem_l2PartialCone_compl_iff_mem_innerRegularCoderivative_self {M : Set ℕ}
    {xBar : lp (fun _ : ℕ ↦ ℝ) 2} (hx : xBar ∈ l2SupportPos M) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    y ∈ l2PartialCone Mᶜ ↔ y ∈ VariationalAnalysis.innerRegularCoderivative
      (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y := by
  obtain ⟨hpos, hneg, hzero⟩ := l2SupportPos_idx_sets hx
  rw [innerRegularCoderivative_proj_nonnegL2Cone, hpos, hneg, hzero, mem_l2PartialCone_iff]
  constructor
  · intro hy
    refine ⟨fun _ _ ↦ rfl, fun i hi ↦ False.elim hi, fun i hi ↦ ⟨hy i hi, le_rfl⟩⟩
  · rintro ⟨_, _, hyz⟩ i hi
    exact (hyz i hi).1

/-- Exact formula for the regular coderivative when `xBar ∈ l2SupportPos M` for all `y`,
using the complement index on `l2CoordOrder`. -/
theorem innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2SupportPos {M : Set ℕ}
    {xBar : lp (fun _ : ℕ ↦ ℝ) 2} (hx : xBar ∈ l2SupportPos M) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      {z ∈ l2PartialCone Mᶜ | l2CoordOrder Mᶜ z y} := by
  obtain ⟨hpos, hneg, hzero⟩ := l2SupportPos_idx_sets hx
  ext z
  rw [innerRegularCoderivative_proj_nonnegL2Cone, hpos, hneg, hzero]
  simp only [Set.mem_ofPred_eq, mem_l2PartialCone_iff, l2CoordOrder_iff, compl_compl]
  constructor
  · rintro ⟨hM, _, hMc⟩
    exact ⟨fun i hi ↦ (hMc i hi).1, fun i hi ↦ (hMc i hi).2, hM⟩
  · rintro ⟨hz0, hzy, hM⟩
    exact ⟨hM, fun i hi ↦ False.elim hi, fun i hi ↦ ⟨hz0 i hi, hzy i hi⟩⟩

/-- When `xBar ∈ l2SupportPos M` and `y ∈ l2PartialBoundary Mᶜ`, the regular coderivative reduces
to `{y}`. -/
theorem innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2PartialBoundary {M : Set ℕ}
    {xBar : lp (fun _ : ℕ ↦ ℝ) 2} (hx : xBar ∈ l2SupportPos M) {y : lp (fun _ : ℕ ↦ ℝ) 2}
    (hy : y ∈ l2PartialBoundary Mᶜ) :
    VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      {y} := by
  rw [mem_l2PartialBoundary_iff] at hy
  rw [innerRegularCoderivative_proj_nonnegL2Cone_of_mem_l2SupportPos hx y]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_l2PartialCone_iff, l2CoordOrder_iff,
    compl_compl]
  constructor
  · rintro ⟨hz0, hzy, hM⟩
    ext i
    by_cases hi : i ∈ M
    · exact hM i hi
    · have hy0 : y i = 0 := hy.2 i hi
      linarith [hz0 i hi, hzy i hi]
  · rintro rfl
    exact ⟨fun i hi ↦ hy.1 i hi, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

/-- Counterexample showing that writing `l2CoordOrder M` instead of `l2CoordOrder Mᶜ` fails even
for nonempty finite `M`, `xBar ∈ l2SupportPos M`, and `y ∈ l2PartialCone Mᶜ`. -/
theorem erratum_l2CoordOrder_compl_counterexample :
    ∃ (M : Set ℕ) (xBar y z : lp (fun _ : ℕ ↦ ℝ) 2),
      M.Nonempty ∧ M.Finite ∧ xBar ∈ l2SupportPos M ∧ y ∈ l2PartialCone Mᶜ ∧
      z ∈ VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ∧
      ¬ (z ∈ l2PartialCone Mᶜ ∧ l2CoordOrder M z y) := by
  let M : Set ℕ := {0}
  let xBar : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  refine ⟨M, xBar, y, 0, ⟨0, rfl⟩, Set.finite_singleton 0, ?_, ?_, ?_, ?_⟩
  · rw [mem_l2SupportPos_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Set.mem_singleton_iff.1 hi]
      simp [xBar]
    · simp [xBar, Pi.single_eq_of_ne (show i ≠ 0 from hi)]
  · rw [mem_l2PartialCone_iff]
    intro i _
    simp [y, Pi.single_apply]
    split_ifs <;> norm_num
  · rw [innerRegularCoderivative_proj_nonnegL2Cone]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i _ ↦ ?_⟩
    · have hi0 : i = 0 := by
        by_contra hne
        simp [xBar, Pi.single_eq_of_ne hne] at hi
      simp [y, hi0]
    · exfalso
      rcases eq_or_ne i 0 with rfl | hne
      · simp [xBar] at hi
        norm_num at hi
      · simp [xBar, Pi.single_eq_of_ne hne] at hi
    · refine ⟨le_rfl, ?_⟩
      simp [y, Pi.single_apply]
      split_ifs <;> norm_num
  · rintro ⟨_, hord⟩
    have h1 : (1 : ℕ) ∈ Mᶜ := by simp [M]
    have heq := (l2CoordOrder_iff.1 hord).2 1 h1
    simp [y] at heq

end SubsetsAndSpecialCases

/-! ### Limiting and Mordukhovich Coderivatives of `ProperCone.nonnegL2Cone.proj` -/

section LimitingAndMordukhovich

private lemma mem_mordukhovich_proj_nonnegL2Cone_mp {xBar y z : lp (fun _ : ℕ ↦ ℝ) 2}
    (hz : z ∈ innerMordukhovichCoderivative (fun u ↦ {ProperCone.nonnegL2Cone.proj u})
      xBar (ProperCone.nonnegL2Cone.proj xBar) y) :
    (∀ i ∈ l2PosIdx xBar, z i = y i) ∧ (∀ i ∈ l2NegIdx xBar, z i = 0) ∧
      (∀ i ∈ l2ZeroIdx xBar, (0 ≤ z i ∧ z i ≤ y i) ∨ z i = 0 ∨ z i = y i) := by
  obtain ⟨xn, ε, un, dn, _, hε_lim, hx_lim, hun_weak, hdn_weak, hstep⟩ :=
    innerMordukhovichCoderivative_singleton_seq_eval hz
  have hcoord : ∀ j : ℕ,
      Tendsto (fun n ↦ xn n j) atTop (𝓝 (xBar j)) ∧
      Tendsto (fun n ↦ un n j) atTop (𝓝 (z j)) ∧
      Tendsto (fun n ↦ dn n j) atTop (𝓝 (y j)) := by
    intro j
    refine ⟨?_, ?_, ?_⟩
    · have hcont : Continuous (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v j) :=
        (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℝ) 2 j).continuous
      exact (hcont.tendsto xBar).comp hx_lim
    · simpa [lp.inner_single_right (𝕜 := ℝ), RCLike.inner_apply, conj_trivial] using
        hun_weak (lp.single 2 j (1 : ℝ))
    · simpa [lp.inner_single_right (𝕜 := ℝ), RCLike.inner_apply, conj_trivial] using
        hdn_weak (lp.single 2 j (1 : ℝ))
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j _ ↦ ?_⟩
  · obtain ⟨hxj, huj, hdj⟩ := hcoord j
    have hev_pos : ∀ᶠ n in atTop, 0 < xn n j := hxj.eventually (Ioi_mem_nhds hj)
    have hbd : ∀ᶠ n in atTop, |un n j - dn n j| ≤ ε n :=
      hev_pos.mono fun n hn ↦ (single_step_coord_bound (hstep n) j).1 hn
    have hlim : |z j - y j| ≤ 0 :=
      le_of_tendsto_of_tendsto (huj.sub hdj).abs hε_lim hbd
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hlim)
  · obtain ⟨hxj, huj, _⟩ := hcoord j
    have hev_neg : ∀ᶠ n in atTop, xn n j < 0 := hxj.eventually (Iio_mem_nhds hj)
    have hbd : ∀ᶠ n in atTop, |un n j| ≤ ε n :=
      hev_neg.mono fun n hn ↦ (single_step_coord_bound (hstep n) j).2.1 hn
    have hlim : |z j| ≤ 0 := le_of_tendsto_of_tendsto huj.abs hε_lim hbd
    exact abs_nonpos_iff.1 hlim
  · by_contra hnot
    push Not at hnot
    obtain ⟨hnot_bd, hz0, hzy⟩ := hnot
    obtain ⟨_, huj, hdj⟩ := hcoord j
    have hpos_z : 0 < |z j| := abs_pos.2 hz0
    have hpos_zy : 0 < |z j - y j| := abs_pos.2 (sub_ne_zero.2 hzy)
    have hev_z : ∀ᶠ n in atTop, ε n < |un n j| := by
      have hlim : Tendsto (fun n ↦ |un n j| - ε n) atTop (𝓝 (|z j| - 0)) :=
        huj.abs.sub hε_lim
      rw [sub_zero] at hlim
      exact (hlim.eventually (Ioi_mem_nhds hpos_z)).mono fun n hn ↦ sub_pos.1 hn
    have hev_zy : ∀ᶠ n in atTop, ε n < |un n j - dn n j| := by
      have hlim : Tendsto (fun n ↦ |un n j - dn n j| - ε n) atTop (𝓝 (|z j - y j| - 0)) :=
        (huj.sub hdj).abs.sub hε_lim
      rw [sub_zero] at hlim
      exact (hlim.eventually (Ioi_mem_nhds hpos_zy)).mono fun n hn ↦ sub_pos.1 hn
    have hev_zero : ∀ᶠ n in atTop, xn n j = 0 := by
      filter_upwards [hev_z, hev_zy] with n hnz hnzy
      rcases lt_trichotomy (xn n j) 0 with hneg | hzero | hpos
      · exact False.elim (hnz.not_ge ((single_step_coord_bound (hstep n) j).2.1 hneg))
      · exact hzero
      · exact False.elim (hnzy.not_ge ((single_step_coord_bound (hstep n) j).1 hpos))
    have hev_ge : ∀ᶠ n in atTop, -ε n ≤ un n j :=
      hev_zero.mono fun n hn ↦ ((single_step_coord_bound (hstep n) j).2.2 hn).1
    have hev_le : ∀ᶠ n in atTop, un n j ≤ dn n j + ε n :=
      hev_zero.mono fun n hn ↦ ((single_step_coord_bound (hstep n) j).2.2 hn).2
    have hz_ge : 0 ≤ z j := by
      simpa using le_of_tendsto_of_tendsto hε_lim.neg huj hev_ge
    have hz_le : z j ≤ y j := by
      simpa using le_of_tendsto_of_tendsto huj (hdj.add hε_lim) hev_le
    exact (hnot_bd hz_ge).not_ge hz_le

private noncomputable def mprStepFn (xBar y z : lp (fun _ : ℕ ↦ ℝ) 2) (n i : ℕ) : ℝ :=
  if xBar i = 0 then
    if 0 ≤ z i ∧ z i ≤ y i then 0
    else if z i = 0 then -((1 : ℝ) / (((n : ℝ) + 1) * ((i : ℝ) + 1)))
    else (1 : ℝ) / (((n : ℝ) + 1) * ((i : ℝ) + 1))
  else 0

private lemma abs_mprStepFn_le (xBar y z : lp (fun _ : ℕ ↦ ℝ) 2) (n i : ℕ) :
    |mprStepFn xBar y z n i| ≤ ((n : ℝ) + 1)⁻¹ * ((1 : ℝ) / ((i : ℝ) + 1)) := by
  have hterm : (1 : ℝ) / (((n : ℝ) + 1) * ((i : ℝ) + 1)) =
      ((n : ℝ) + 1)⁻¹ * ((1 : ℝ) / ((i : ℝ) + 1)) := by
    rw [one_div, mul_inv, one_div]
  dsimp [mprStepFn]
  split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_neg, abs_of_nonneg (by positivity), hterm]
  · rw [abs_of_nonneg (by positivity), hterm]
  · rw [abs_zero]; positivity

private lemma mem_limiting_proj_nonnegL2Cone_mpr {xBar y z : lp (fun _ : ℕ ↦ ℝ) 2}
    (hpos : ∀ i ∈ l2PosIdx xBar, z i = y i) (hneg : ∀ i ∈ l2NegIdx xBar, z i = 0)
    (hzero : ∀ i ∈ l2ZeroIdx xBar, (0 ≤ z i ∧ z i ≤ y i) ∨ z i = 0 ∨ z i = y i) :
    z ∈ VariationalAnalysis.innerLimitingCoderivative
      (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y := by
  classical
  let invN : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ (1 : ℝ) / ((i : ℝ) + 1), inv_nat_add_one_memℓp⟩
  have hsmul_apply : ∀ (n i : ℕ),
      (((n : ℝ) + 1)⁻¹ • invN) i = ((n : ℝ) + 1)⁻¹ * ((1 : ℝ) / ((i : ℝ) + 1)) :=
    fun _ _ ↦ rfl
  let δvec (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨mprStepFn xBar y z n, (lp.memℓp (((n : ℝ) + 1)⁻¹ • invN)).mono' fun i ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hsmul_apply,
        abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹ * ((1 : ℝ) / ((i : ℝ) + 1)))]
      exact abs_mprStepFn_le xBar y z n i⟩
  let xn (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := xBar + δvec n
  have hδ_norm : ∀ n : ℕ, ‖δvec n‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖invN‖ := fun n ↦ by
    have hmono : ‖δvec n‖ ≤ ‖((n : ℝ) + 1)⁻¹ • invN‖ :=
      lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hsmul_apply,
          abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹ * ((1 : ℝ) / ((i : ℝ) + 1)))]
        exact abs_mprStepFn_le xBar y z n i
    refine hmono.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
  have hx_lim : Tendsto xn atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖invN‖) atTop (𝓝 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).mul_const ‖invN‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hinv_lim
    simpa [xn, add_sub_cancel_left] using hδ_norm n
  have hy_lim : Tendsto (fun n ↦ ProperCone.nonnegL2Cone.proj (xn n)) atTop
      (𝓝 (ProperCone.nonnegL2Cone.proj xBar)) :=
    (ProperCone.nonnegL2Cone.continuous_proj.tendsto xBar).comp hx_lim
  rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_exists_seq]
  refine ⟨xn, fun _ ↦ z, fun n ↦ ProperCone.nonnegL2Cone.proj (xn n), fun _ ↦ y,
    fun n ↦ ?_, hx_lim, hy_lim, tendsto_const_nhds, tendsto_const_nhds⟩
  rw [innerRegularCoderivative_proj_nonnegL2Cone]
  have hstep_pos : ∀ (n i : ℕ), (0 : ℝ) < (1 : ℝ) / (((n : ℝ) + 1) * ((i : ℝ) + 1)) :=
    fun n i ↦ by positivity
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · change 0 < xBar i + mprStepFn xBar y z n i at hi
    rcases lt_trichotomy (xBar i) 0 with hxi | hxi | hxi
    · have h0 : mprStepFn xBar y z n i = 0 := ite_eq_right hxi.ne
      rw [h0, add_zero] at hi
      exact False.elim (hi.not_ge hxi.le)
    · have hcase := hzero i hxi
      simp only [mprStepFn, hxi, ite_true] at hi
      split_ifs at hi with hbd hz0
      · rw [zero_add] at hi; exact False.elim (lt_irrefl 0 hi)
      · exact False.elim (hi.not_ge (by linarith [hstep_pos n i]))
      · rcases hcase with h1 | h2 | h3
        · exact False.elim (hbd h1)
        · exact False.elim (hz0 h2)
        · exact h3
    · exact hpos i hxi
  · change xBar i + mprStepFn xBar y z n i < 0 at hi
    rcases lt_trichotomy (xBar i) 0 with hxi | hxi | hxi
    · exact hneg i hxi
    · have hcase := hzero i hxi
      simp only [mprStepFn, hxi, ite_true] at hi
      split_ifs at hi with hbd hz0
      · rw [zero_add] at hi; exact False.elim (lt_irrefl 0 hi)
      · exact hz0
      · exact False.elim (hi.not_ge (by linarith [hstep_pos n i]))
    · have h0 : mprStepFn xBar y z n i = 0 := ite_eq_right hxi.ne'
      rw [h0, add_zero] at hi
      exact False.elim (hi.not_ge hxi.le)
  · change xBar i + mprStepFn xBar y z n i = 0 at hi
    rcases lt_trichotomy (xBar i) 0 with hxi | hxi | hxi
    · have h0 : mprStepFn xBar y z n i = 0 := ite_eq_right hxi.ne
      rw [h0, add_zero] at hi
      exact False.elim (hxi.ne hi)
    · have hcase := hzero i hxi
      simp only [mprStepFn, hxi, ite_true] at hi
      split_ifs at hi with hbd hz0
      · exact hbd
      · exact False.elim ((hstep_pos n i).ne (by linarith))
      · exact False.elim ((hstep_pos n i).ne' (by linarith))
    · have h0 : mprStepFn xBar y z n i = 0 := ite_eq_right hxi.ne'
      rw [h0, add_zero] at hi
      exact False.elim (hxi.ne' hi)

/-- Exact characterization of `VariationalAnalysis.innerLimitingCoderivative` for
`ProperCone.nonnegL2Cone.proj` in `ℓ²(ℕ)`. -/
theorem innerLimitingCoderivative_proj_nonnegL2Cone (xBar y z : lp (fun _ : ℕ ↦ ℝ) 2) :
    z ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ↔
      (∀ i ∈ l2PosIdx xBar, z i = y i) ∧ (∀ i ∈ l2NegIdx xBar, z i = 0) ∧
        (∀ i ∈ l2ZeroIdx xBar, (0 ≤ z i ∧ z i ≤ y i) ∨ z i = 0 ∨ z i = y i) :=
  ⟨fun hz ↦ mem_mordukhovich_proj_nonnegL2Cone_mp
      (innerLimitingCoderivative_subset_innerMordukhovichCoderivative
        (F := fun u ↦ {ProperCone.nonnegL2Cone.proj u}) (Set.mem_singleton _) y hz),
    fun ⟨hpos, hneg, hzero⟩ ↦ mem_limiting_proj_nonnegL2Cone_mpr hpos hneg hzero⟩

/-- Exact characterization of `innerMordukhovichCoderivative` for
`ProperCone.nonnegL2Cone.proj` in `ℓ²(ℕ)`. -/
theorem innerMordukhovichCoderivative_proj_nonnegL2Cone (xBar y z : lp (fun _ : ℕ ↦ ℝ) 2) :
    z ∈ innerMordukhovichCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ↔
      (∀ i ∈ l2PosIdx xBar, z i = y i) ∧ (∀ i ∈ l2NegIdx xBar, z i = 0) ∧
        (∀ i ∈ l2ZeroIdx xBar, (0 ≤ z i ∧ z i ≤ y i) ∨ z i = 0 ∨ z i = y i) :=
  ⟨mem_mordukhovich_proj_nonnegL2Cone_mp,
    fun ⟨hpos, hneg, hzero⟩ ↦
      innerLimitingCoderivative_subset_innerMordukhovichCoderivative
        (F := fun u ↦ {ProperCone.nonnegL2Cone.proj u}) (Set.mem_singleton _) y
        (mem_limiting_proj_nonnegL2Cone_mpr hpos hneg hzero)⟩

/-- Set-equality form of `VariationalAnalysis.innerLimitingCoderivative` for
`ProperCone.nonnegL2Cone.proj`. -/
theorem innerLimitingCoderivative_proj_nonnegL2Cone_eq (xBar y : lp (fun _ : ℕ ↦ ℝ) 2) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      {z : lp (fun _ : ℕ ↦ ℝ) 2 | (∀ i ∈ l2PosIdx xBar, z i = y i) ∧
        (∀ i ∈ l2NegIdx xBar, z i = 0) ∧
        (∀ i ∈ l2ZeroIdx xBar, (0 ≤ z i ∧ z i ≤ y i) ∨ z i = 0 ∨ z i = y i)} := by
  ext z
  exact innerLimitingCoderivative_proj_nonnegL2Cone xBar y z

/-- Set-equality form of `innerMordukhovichCoderivative` for `ProperCone.nonnegL2Cone.proj`. -/
theorem innerMordukhovichCoderivative_proj_nonnegL2Cone_eq (xBar y : lp (fun _ : ℕ ↦ ℝ) 2) :
    innerMordukhovichCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      {z : lp (fun _ : ℕ ↦ ℝ) 2 | (∀ i ∈ l2PosIdx xBar, z i = y i) ∧
        (∀ i ∈ l2NegIdx xBar, z i = 0) ∧
        (∀ i ∈ l2ZeroIdx xBar, (0 ≤ z i ∧ z i ≤ y i) ∨ z i = 0 ∨ z i = y i)} := by
  ext z
  exact innerMordukhovichCoderivative_proj_nonnegL2Cone xBar y z

private lemma zero_cut_mem_innerLimitingCoderivative (xBar y : lp (fun _ : ℕ ↦ ℝ) 2) :
    (⟨fun i ↦ if 0 < xBar i then y i else 0, (lp.memℓp y).mono' fun i ↦ by
      rw [Real.norm_eq_abs]; split_ifs <;> simp⟩ : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y := by
  rw [innerLimitingCoderivative_proj_nonnegL2Cone]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi' : 0 < xBar i := mem_l2PosIdx_iff.1 hi
    change (if 0 < xBar i then y i else 0) = y i
    rw [ite_eq_left hi']
  · have hi' : xBar i < 0 := mem_l2NegIdx_iff.1 hi
    change (if 0 < xBar i then y i else 0) = 0
    rw [ite_eq_right hi'.not_gt]
  · have hi' : xBar i = 0 := mem_l2ZeroIdx_iff.1 hi
    change (0 ≤ (if 0 < xBar i then y i else 0) ∧
      (if 0 < xBar i then y i else 0) ≤ y i) ∨
      (if 0 < xBar i then y i else 0) = 0 ∨ (if 0 < xBar i then y i else 0) = y i
    rw [ite_eq_right (show ¬ 0 < xBar i from hi'.not_gt)]
    exact Or.inr (Or.inl rfl)

/-- Necessary and sufficient condition for `VariationalAnalysis.innerLimitingCoderivative` and
`VariationalAnalysis.innerRegularCoderivative` of `ProperCone.nonnegL2Cone.proj` to coincide at
`(xBar, y)`. -/
theorem innerLimitingCoderivative_eq_innerRegularCoderivative_iff
    (xBar y : lp (fun _ : ℕ ↦ ℝ) 2) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ↔
      l2ZeroIdx xBar ∩ l2NegIdx y = ∅ := by
  constructor
  · intro heq
    rw [Set.eq_empty_iff_forall_notMem]
    rintro i ⟨hi0, hiy⟩
    have hmem := zero_cut_mem_innerLimitingCoderivative xBar y
    rw [heq, innerRegularCoderivative_proj_nonnegL2Cone] at hmem
    have hle := hmem.2.2 i hi0
    have hi0' : xBar i = 0 := mem_l2ZeroIdx_iff.1 hi0
    change (0 : ℝ) ≤ (if 0 < xBar i then y i else 0) ∧
      (if 0 < xBar i then y i else 0) ≤ y i at hle
    rw [ite_eq_right (show ¬ 0 < xBar i from hi0'.not_gt)] at hle
    exact (mem_l2NegIdx_iff.1 hiy).not_ge (hle.1.trans hle.2)
  · intro hdisj
    ext z
    rw [innerLimitingCoderivative_proj_nonnegL2Cone, innerRegularCoderivative_proj_nonnegL2Cone]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun i hi0 ↦ ⟨fun hor ↦ ?_, fun h ↦ Or.inl h⟩
    have hy0 : 0 ≤ y i := not_lt.1 fun hy_neg ↦
      Set.eq_empty_iff_forall_notMem.1 hdisj i ⟨hi0, hy_neg⟩
    rcases hor with h | hzi | hzi
    · exact h
    · rw [hzi]; exact ⟨le_rfl, hy0⟩
    · rw [hzi]; exact ⟨hy0, le_rfl⟩

/-- Necessary and sufficient condition for `innerMordukhovichCoderivative` and
`VariationalAnalysis.innerRegularCoderivative` of `ProperCone.nonnegL2Cone.proj` to coincide at
`(xBar, y)`. -/
theorem innerMordukhovichCoderivative_eq_innerRegularCoderivative_iff
    (xBar y : lp (fun _ : ℕ ↦ ℝ) 2) :
    innerMordukhovichCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ↔
      l2ZeroIdx xBar ∩ l2NegIdx y = ∅ := by
  have heq : innerMordukhovichCoderivative
      (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y := by
    ext z
    rw [innerMordukhovichCoderivative_proj_nonnegL2Cone,
      innerLimitingCoderivative_proj_nonnegL2Cone]
  rw [heq]
  exact innerLimitingCoderivative_eq_innerRegularCoderivative_iff xBar y

/-- Under `l2ZeroIdx xBar ∩ l2NegIdx y = ∅`, `VariationalAnalysis.innerLimitingCoderivative`
coincides with `VariationalAnalysis.innerRegularCoderivative`. -/
theorem innerLimitingCoderivative_eq_innerRegularCoderivative_of_disjoint
    {xBar y : lp (fun _ : ℕ ↦ ℝ) 2} (hdisj : l2ZeroIdx xBar ∩ l2NegIdx y = ∅) :
    VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y :=
  (innerLimitingCoderivative_eq_innerRegularCoderivative_iff xBar y).2 hdisj

/-- Under `l2ZeroIdx xBar ∩ l2NegIdx y = ∅`, `innerMordukhovichCoderivative` coincides with
`VariationalAnalysis.innerRegularCoderivative`. -/
theorem innerMordukhovichCoderivative_eq_innerRegularCoderivative_of_disjoint
    {xBar y : lp (fun _ : ℕ ↦ ℝ) 2} (hdisj : l2ZeroIdx xBar ∩ l2NegIdx y = ∅) :
    innerMordukhovichCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y :=
  (innerMordukhovichCoderivative_eq_innerRegularCoderivative_iff xBar y).2 hdisj

/-- Counterexample showing that at `xBar = 0` and `y = -lp.single 2 0 1`, `0` lies in both the
norm-limiting and weak Mordukhovich coderivatives while the regular coderivative is empty. -/
theorem erratum_l2_mordukhovich_ne_regular_counterexample :
    ∃ xBar y z : lp (fun _ : ℕ ↦ ℝ) 2,
      z ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ∧
      z ∈ innerMordukhovichCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y ∧
      VariationalAnalysis.innerRegularCoderivative
        (fun u ↦ {ProperCone.nonnegL2Cone.proj u}) xBar (ProperCone.nonnegL2Cone.proj xBar) y =
        ∅ := by
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := -lp.single 2 0 (1 : ℝ)
  refine ⟨0, y, 0, ?_, ?_, ?_⟩
  · rw [innerLimitingCoderivative_proj_nonnegL2Cone]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun _ _ ↦ Or.inr (Or.inl rfl)⟩
    · simp at hi
    · simp at hi
  · rw [innerMordukhovichCoderivative_proj_nonnegL2Cone]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun _ _ ↦ Or.inr (Or.inl rfl)⟩
    · simp at hi
    · simp at hi
  · rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    rw [innerRegularCoderivative_proj_nonnegL2Cone] at hz
    have h0 := hz.2.2 0 rfl
    simp [y] at h0
    linarith

end LimitingAndMordukhovich

end Papers.arxiv_2407_08007
