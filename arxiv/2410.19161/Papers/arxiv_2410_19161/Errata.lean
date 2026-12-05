module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2410_19161.AdmissiblePaths
public import Papers.arxiv_2410_19161.Duality
public import Papers.arxiv_2410_19161.Preorder
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import Mathlib.Tactic.FinCases

/-!
# Genuine-Carrier Witnesses for Boundary Hypotheses

This module constructs concrete operator-theoretic examples on standard Banach and Hilbert spaces
(`lp (fun _ : ℕ ↦ ℂ) 2`, `C₀(ℕ, ℂ)`, `EuclideanSpace ℂ (Fin n)`, `EuclideanSpace ℂ (Fin 1)`, and
`EuclideanSpace ℂ (Fin 2)`) illustrating the exact hypotheses under which statements in Falkowski
and Lidgren (`arXiv:2410.19161v1`) require additional boundary conditions or fail as stated, under
standard Lean axioms:

1. **Closure-of-units condition (`Z ∈ closure {U | IsUnit U}`)**: on `ℓ²(ℕ)`, the left shift
   `leftShiftL2` is singular and at distance at least `1` from every invertible operator, so
   `frakSIdCap leftShiftL2 = Set.univ`, `frakSIdCup leftShiftL2 = ∅`, and `frakNIdCap` vanishes
   even on operators failing kernel invariance.
2. **Non-zero operator condition (`Z ≠ 0`)**: on `EuclideanSpace ℂ (Fin n)` (`n ≥ 1`), the singular
   zero operator satisfies `frakSIdCup 0 = Set.univ` and `frakNIdCup A 0 < ⊤` for every `A`.
3. **Closed-range / Hilbert-space condition**: on the non-reflexive Banach space `C₀(ℕ, ℂ)`,
   `c0Z = 1 - rightShiftC0` lies in the closure of invertible operators and `c0A` fails to map
   `range c0Z` into `range c0Z`, yet `c0A ∈ frakSCupDual c0Z` with `frakNCupDual c0A c0Z ≤ 1`.
4. **Non-trivial subspace condition (`{U, U'} ≠ {⊥, ⊤}`)**: on `EuclideanSpace ℂ (Fin 1)`, `⊤`
   and `⊥` have identical invariant-operator sets `Set.univ`, and `Z = 0, C = 0` satisfy
   `IsGenIndexZero`, `(frakCInv Z).Nonempty`, and `frakSIdCup Z = frakSCupDual C`, while
   `range C ≠ ker Z` and `C ∉ frakCInv Z`.
5. **Dual local supremum at `0` (Remark, Section 3.3)**: on `EuclideanSpace ℂ (Fin 2)`, the dual
   local sup-boundedness set `frakSCapDual 0` (built from `‖U⁻¹ * A * U‖` on `‖U‖ < r`) does not
   equal all of `End(ℂ²)`, contrary to the Remark on `frakS_∩^*(0)` (`frakSCupDual 0 = Set.univ`
   holds for the infimum version instead).
6. **Countable diagonal interleaving (Remark, Section 2.4)**: on `EuclideanSpace ℂ (Fin 1)` with
   `Z = 0`, `diagNonConvUnits` converges rowwise to `0` while its countable diagonal interleaving
   `countableInterleaveUnits diagNonConvUnits` fails to converge; on `EuclideanSpace ℂ (Fin 2)`
   with `Z = 0`, `diagStrictUnits` converges uniformly along `Filter.cofinite` to `0` (so
   `countableInterleaveUnits diagStrictUnits → 0`), yet `basisRankOne2 0 1` lies in
   `⋂ n, frakSIdPw (diagStrictUnits n)` without belonging to
   `frakSIdPw (countableInterleaveUnits diagStrictUnits)`.

The corank-`2` counterexamples and Case-2 disproofs live in
`Papers/arxiv-2410.19161/Refutations.lean`.

## Source correspondence

* Closure-of-units boundary (`prop:local-erik` lines 317–324, `thm:kernel-invariant-algebra`
  lines 350–357, `thm:S(singular)-is-cI` lines 1759–1773, Intro Theorem lines 198–202):
  `leftShiftL2`, `rightShiftL2`, `not_isUnit_leftShiftL2`, `one_le_norm_unit_sub_leftShiftL2`,
  `notMem_closure_isUnit_leftShiftL2`, `frakSIdCap_leftShiftL2`,
  `frakSIdCap_leftShiftL2_ne_scalars`, `frakSIdCup_leftShiftL2`,
  `not_frakSIdCap_subset_frakSIdCup_leftShiftL2`,
  `exists_not_mapsTo_ker_and_frakNIdCap_eq_zero_leftShiftL2`.
* Non-zero singular boundary (`corollary:blow-up-for-almost-all` lines 530–538):
  `not_isUnit_zero_euclidean`, `frakNIdCup_zero_le_nnnorm`, `frakSIdCup_zero_eq_univ`,
  `setOf_frakNIdCup_zero_eq_top_empty`.
* Non-closed range on `C₀(ℕ, ℂ)` (`lemma:image-criterion` lines 615–629):
  `rightShiftC0`, `c0Z`, `c0A`, `c0Z_mem_closure_isUnit`, `not_mapsTo_range_c0A_c0Z`,
  `frakNCupDual_c0A_c0Z_le_one`, `c0A_mem_frakSCupDual_diff_frakSImg`.
* Trivial subspaces `{⊥, ⊤}` (`lemma:same-invariant-matrices-imply-equal` lines 707–719,
  `thm:vee=vee*-iff-img=ker` lines 721–739, `corollary:fun-suggestive-but-useless-form`
  lines 928–934): `mapsTo_top_eq_mapsTo_bot_fin1`, `zero_pair_duality_counterexample_fin1`.
* Dual local supremum at `0` (Remark, Section 3.3, lines 1787–1790):
  `frakNCapDual`, `frakSCapDual`, `frakSCapDual_zero_ne_univ_fin2`.
* Countable diagonal interleaving (Remark, Section 2.4, lines 1057–1059):
  `diagNonConvUnits`, `tendsto_diagNonConvUnits_row`,
  `not_tendsto_countableInterleaveUnits_diagNonConvUnits`, `diagStrictUnits`,
  `tendsto_diagStrictUnits_cofinite`, `tendsto_diagStrictUnits_row`,
  `tendsto_countableInterleaveUnits_diagStrictUnits`,
  `mem_iInter_frakSIdPw_diagStrictUnits`,
  `notMem_frakSIdPw_countableInterleaveUnits_diagStrictUnits`,
  `frakSIdPw_countableInterleaveUnits_ne_iInter_diagStrictUnits`,
  `frakSIdPw_countableInterleaveUnits_ssubset_iInter_diagStrictUnits`.
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty

/-! ### 1. Left and Right Shifts on `ℓ²(ℕ)` and Closure of Invertible Operators -/

section ShiftL2

private lemma hp2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma memℓp_leftShift (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun k : ℕ ↦ u (k + 1)) 2 :=
  memℓp_gen (((hasSum_nat_add_iff' 1).mpr (lp.hasSum_norm hp2_pos u)).summable)

private def rightShiftSeq (u : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ :=
  fun k ↦ if k = 0 then 0 else u (k - 1)

private lemma memℓp_rightShift (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (rightShiftSeq u) 2 := by
  refine memℓp_gen ?_
  let f : ℕ → ℝ := fun k ↦ ‖rightShiftSeq u k‖ ^ (2 : ℝ≥0∞).toReal
  have h0 : ∑ i ∈ Finset.range 1, f i = 0 := by simp [f, rightShiftSeq]
  have hshift :
      HasSum (fun k : ℕ ↦ f (k + 1))
        (‖u‖ ^ (2 : ℝ≥0∞).toReal - ∑ i ∈ Finset.range 1, f i) := by
    rw [h0, sub_zero]
    exact lp.hasSum_norm hp2_pos u
  exact ((hasSum_nat_add_iff' 1).mp hshift).summable

/-- Bounded left-shift operator `(u 0, u 1, u 2, ...) ↦ (u 1, u 2, ...)` on `ℓ²(ℕ)`. -/
def leftShiftL2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ u (k + 1), memℓp_leftShift u⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1
    (fun u ↦ by
      rw [one_mul]
      let g : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ u (k + 1), memℓp_leftShift u⟩
      have hg := lp.hasSum_norm hp2_pos g
      have hu := (hasSum_nat_add_iff' 1).mpr (lp.hasSum_norm hp2_pos u)
      have heq : ‖g‖ ^ (2 : ℝ) = ‖u‖ ^ (2 : ℝ) - ‖u 0‖ ^ (2 : ℝ) := by
        simpa [g, Finset.sum_range_one] using hg.unique hu
      have hle_sq : ‖g‖ ^ (2 : ℝ) ≤ ‖u‖ ^ (2 : ℝ) := by
        have h0 : (0 : ℝ) ≤ ‖u 0‖ ^ (2 : ℝ) := by positivity
        linarith
      exact (Real.rpow_le_rpow_iff (norm_nonneg g) (norm_nonneg u) zero_lt_two).mp hle_sq)

@[simp, grind =]
theorem leftShiftL2_apply (u : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    leftShiftL2 u k = u (k + 1) := by rfl

/-- Bounded right-shift operator `(u 0, u 1, ...) ↦ (0, u 0, u 1, ...)` on `ℓ²(ℕ)`. -/
def rightShiftL2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨rightShiftSeq u, memℓp_rightShift u⟩
      map_add' := fun u v ↦ by
        ext k
        change rightShiftSeq (u + v) k = rightShiftSeq u k + rightShiftSeq v k
        by_cases hk : k = 0 <;> simp [rightShiftSeq, hk]
      map_smul' := fun c u ↦ by
        ext k; by_cases hk : k = 0 <;> simp [rightShiftSeq, hk, Pi.smul_apply] }
    1
    (fun u ↦ by
      rw [one_mul]
      let g : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨rightShiftSeq u, memℓp_rightShift u⟩
      have hg := (hasSum_nat_add_iff' 1).mpr (lp.hasSum_norm hp2_pos g)
      have h0 : ∑ i ∈ Finset.range 1, ‖g i‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
        simp [g, rightShiftSeq]
      have hu : HasSum (fun k : ℕ ↦ ‖g (k + 1)‖ ^ (2 : ℝ≥0∞).toReal)
          (‖u‖ ^ (2 : ℝ≥0∞).toReal) := lp.hasSum_norm hp2_pos u
      have huniq := hg.unique hu
      rw [h0, sub_zero] at huniq
      exact (Real.rpow_le_rpow_iff (norm_nonneg g) (norm_nonneg u) zero_lt_two).mp huniq.le)

@[simp]
theorem rightShiftL2_apply_zero (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    rightShiftL2 u 0 = 0 := by simp [rightShiftL2, rightShiftSeq]

@[simp]
theorem rightShiftL2_apply_succ (u : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    rightShiftL2 u (k + 1) = u k := by simp [rightShiftL2, rightShiftSeq]

/-- The operator norm of `rightShiftL2` is bounded above by `1`. -/
theorem norm_rightShiftL2_le_one : ‖rightShiftL2‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `leftShiftL2` is a left inverse to `rightShiftL2`. -/
@[simp]
theorem leftShiftL2_mul_rightShiftL2 : leftShiftL2 * rightShiftL2 = 1 := by
  ext u k; simp

/-- The right shift `rightShiftL2` on `ℓ²(ℕ)` is not invertible. -/
theorem not_isUnit_rightShiftL2 : ¬ IsUnit rightShiftL2 := by
  intro h
  let u := h.unit
  have h1 : (rightShiftL2 * ↑u⁻¹) (lp.single 2 0 (1 : ℂ)) 0 = 1 := by
    have hmul : rightShiftL2 * ↑u⁻¹ = 1 := u.val_inv
    rw [hmul]; simp [lp.single_apply]
  have h0 : (rightShiftL2 * ↑u⁻¹) (lp.single 2 0 (1 : ℂ)) 0 = 0 :=
    rightShiftL2_apply_zero _
  exact zero_ne_one (h0.symm.trans h1)

/-- The left shift `leftShiftL2` on `ℓ²(ℕ)` is singular (`¬ IsUnit leftShiftL2`). -/
theorem not_isUnit_leftShiftL2 : ¬ IsUnit leftShiftL2 := by
  intro h
  let u := h.unit
  have hker : leftShiftL2 (lp.single 2 0 (1 : ℂ)) = 0 := by
    ext k; simp [lp.single_apply]
  have h1 : ((↑u⁻¹ * leftShiftL2) (lp.single 2 0 (1 : ℂ))) 0 = 1 := by
    have hmul : (↑u⁻¹ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * leftShiftL2 = 1 :=
      u.inv_val
    rw [hmul]; simp [lp.single_apply]
  have h0 : ((↑u⁻¹ * leftShiftL2) (lp.single 2 0 (1 : ℂ))) 0 = 0 := by
    change (↑u⁻¹ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (leftShiftL2 (lp.single 2 0 (1 : ℂ))) 0 = 0
    rw [hker, map_zero]; rfl
  exact zero_ne_one (h0.symm.trans h1)

/-- Every invertible operator `U` on `ℓ²(ℕ)` lies at distance at least `1` from `leftShiftL2`. -/
theorem one_le_norm_unit_sub_leftShiftL2
    (U : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ˣ) :
    1 ≤ ‖(U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - leftShiftL2‖ := by
  by_contra! hlt
  let D := leftShiftL2 - (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  have hid : 1 - (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * rightShiftL2 =
      D * rightShiftL2 := by
    dsimp [D]; rw [sub_mul, leftShiftL2_mul_rightShiftL2]
  have hnorm : ‖1 - (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * rightShiftL2‖ < 1 := by
    rw [hid]
    calc
      ‖D * rightShiftL2‖ ≤ ‖D‖ * ‖rightShiftL2‖ := norm_mul_le _ _
      _ ≤ ‖D‖ * 1 := mul_le_mul_of_nonneg_left norm_rightShiftL2_le_one (norm_nonneg D)
      _ = ‖(U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - leftShiftL2‖ := by
        dsimp [D]; rw [mul_one, norm_sub_rev]
      _ < 1 := hlt
  let V := Units.oneSub _ hnorm
  have hV : (V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
      (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * rightShiftL2 := by
    simp [V]
  have hR_eq : rightShiftL2 = ↑U⁻¹ * (V : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [hV, ← mul_assoc, Units.inv_mul, one_mul]
  exact not_isUnit_rightShiftL2 (hR_eq ▸ U⁻¹.isUnit.mul V.isUnit)

/-- `leftShiftL2` does not belong to the closure of invertible operators on `ℓ²(ℕ)`. -/
theorem notMem_closure_isUnit_leftShiftL2 :
    leftShiftL2 ∉
      closure {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 | IsUnit T} := by
  intro hmem
  obtain ⟨T, hT_unit, hdist⟩ := Metric.mem_closure_iff.mp hmem 1 zero_lt_one
  let U := hT_unit.unit
  have hlt : ‖(U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - leftShiftL2‖ < 1 := by
    rw [IsUnit.unit_spec hT_unit, ← dist_eq_norm, dist_comm]
    exact hdist
  exact not_le_of_gt hlt (one_le_norm_unit_sub_leftShiftL2 U)

/-- Every bounded operator on `ℓ²(ℕ)` lies in `frakSIdCap leftShiftL2`. -/
theorem frakSIdCap_leftShiftL2 : frakSIdCap leftShiftL2 = Set.univ := by
  ext A
  simp only [Set.mem_univ, iff_true, mem_frakSIdCap_iff, frakNIdCap_lt_top_iff]
  exact ⟨1, zero_lt_one, 0, fun u hu ↦
    absurd hu (not_lt_of_ge (one_le_norm_unit_sub_leftShiftL2 u))⟩

/-- Although `leftShiftL2` is singular on the Hilbert space `ℓ²(ℕ)`, `frakSIdCap leftShiftL2` is
strictly larger than the scalar multiples of the identity. -/
theorem frakSIdCap_leftShiftL2_ne_scalars :
    frakSIdCap leftShiftL2 ≠
      Set.range (fun c : ℂ ↦ c • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro heq
  have hmem : rightShiftL2 ∈ frakSIdCap leftShiftL2 := by rw [frakSIdCap_leftShiftL2]; trivial
  rw [heq] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 : rightShiftL2 (lp.single 2 0 (1 : ℂ)) 0 = c := by
    rw [← hc]; simp [lp.single_apply]
  have h1 : rightShiftL2 (lp.single 2 0 (1 : ℂ)) 1 = 0 := by
    rw [← hc]; simp [lp.single_apply]
  rw [rightShiftL2_apply_zero] at h0
  have h1' : rightShiftL2 (lp.single 2 0 (1 : ℂ)) 1 = 1 := by
    rw [rightShiftL2_apply_succ]; simp [lp.single_apply]
  exact zero_ne_one (h1.symm.trans h1')

/-- No bounded operator on `ℓ²(ℕ)` belongs to `frakSIdCup leftShiftL2`. -/
theorem frakSIdCup_leftShiftL2 : frakSIdCup leftShiftL2 = ∅ := by
  ext A
  simp only [Set.mem_empty_iff_false, iff_false, mem_frakSIdCup_iff, frakNIdCup_lt_top_iff]
  rintro ⟨M, hM⟩
  obtain ⟨u, hu, -⟩ := hM 1 zero_lt_one
  exact not_lt_of_ge (one_le_norm_unit_sub_leftShiftL2 u) hu

/-- Without `Z ∈ closure {U | IsUnit U}`, `frakSIdCap leftShiftL2` is not contained in
`frakSIdCup leftShiftL2`. -/
theorem not_frakSIdCap_subset_frakSIdCup_leftShiftL2 :
    ¬ (frakSIdCap leftShiftL2 ⊆ frakSIdCup leftShiftL2) := by
  rw [frakSIdCap_leftShiftL2, frakSIdCup_leftShiftL2]
  intro h
  exact h (Set.mem_univ (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))

/-- `rightShiftL2` fails to preserve `ker leftShiftL2`, yet `frakNIdCap rightShiftL2 leftShiftL2`
equals `0`. -/
theorem exists_not_mapsTo_ker_and_frakNIdCap_eq_zero_leftShiftL2 :
    ∃ A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ¬ Set.MapsTo A
          (LinearMap.ker
            (leftShiftL2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
          (LinearMap.ker
            (leftShiftL2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        frakNIdCap A leftShiftL2 = 0 := by
  refine ⟨rightShiftL2, ?_, ?_⟩
  · intro hmaps
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    have he₀ : e₀ ∈ LinearMap.ker
        (leftShiftL2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
      rw [LinearMap.mem_ker]; ext k; simp [e₀, lp.single_apply]
    have hRe₀ := hmaps he₀
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hRe₀
    have hval : leftShiftL2 (rightShiftL2 e₀) 0 = 1 := by
      rw [leftShiftL2_apply, rightShiftL2_apply_succ]
      simp [e₀, lp.single_apply]
    have hzero : leftShiftL2 (rightShiftL2 e₀) 0 = 0 := by rw [hRe₀]; rfl
    exact zero_ne_one (hzero.symm.trans hval)
  · rw [frakNIdCap_def, frakNCap_def]
    have hev :
        (fun r : ℝ ↦
          ⨆ (u : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)ˣ)
            (_ : ‖(u : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - leftShiftL2‖ < r),
            (‖ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
              ((u : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * rightShiftL2 *
                ↑u⁻¹)‖₊ : ℝ≥0∞)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      refine le_antisymm (iSup₂_le fun u hu ↦ ?_) zero_le
      exact absurd (hu.trans hr.2) (not_lt_of_ge (one_le_norm_unit_sub_leftShiftL2 u))
    rw [Filter.limsup_congr hev, Filter.limsup_const]

end ShiftL2

/-! ### 2. The Singular Zero Operator on `EuclideanSpace ℂ (Fin n)` (`n ≥ 1`) -/

section SingularZero

/-- On `EuclideanSpace ℂ (Fin n)` for `n ≥ 1`, the zero operator is singular (`¬ IsUnit 0`). -/
theorem not_isUnit_zero_euclidean {n : ℕ} [NeZero n] :
    ¬ IsUnit (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  intro h
  let u := h.unit
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ (1 : ℂ)
  have h1 : ((↑u⁻¹ * (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) e₀)
      ⟨0, NeZero.pos n⟩ = 1 := by
    have hmul : (↑u⁻¹ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) * 0 = 1 :=
      u.inv_val
    rw [hmul]; simp [e₀, EuclideanSpace.single]
  have h0 : ((↑u⁻¹ * (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) e₀)
      ⟨0, NeZero.pos n⟩ = 0 := by simp
  exact zero_ne_one (h0.symm.trans h1)

/-- At `Z = 0` on any complex normed space `X`, `frakNIdCup A 0 ≤ ‖A‖₊` for every bounded
operator `A`. -/
theorem frakNIdCup_zero_le_nnnorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) :
    frakNIdCup A (0 : X →L[ℂ] X) ≤ ‖A‖₊ := by
  rw [frakNIdCup_def, frakNCup_def]
  refine (Filter.limsup_le_limsup ?_).trans (Filter.limsup_const _).le
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let c : ℝ := r / 2
  have hc_pos : 0 < c := half_pos hr
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let u : (X →L[ℂ] X)ˣ :=
    { val := (c : ℂ) • (1 : X →L[ℂ] X)
      inv := (c : ℂ)⁻¹ • (1 : X →L[ℂ] X)
      val_inv := by rw [smul_mul_smul, mul_inv_cancel₀ hc_ne, mul_one, one_smul]
      inv_val := by rw [smul_mul_smul, inv_mul_cancel₀ hc_ne, mul_one, one_smul] }
  have hu_norm : ‖(u : X →L[ℂ] X) - 0‖ < r := by
    rw [sub_zero]
    have hle : ‖(c : ℂ) • (1 : X →L[ℂ] X)‖ ≤ c := by
      refine ContinuousLinearMap.opNorm_le_bound _ hc_pos.le fun x ↦ ?_
      rw [smul_apply, one_apply_eq_self, norm_smul, Complex.norm_of_nonneg hc_pos.le]
    exact hle.trans_lt (half_lt_self hr)
  have hconj : (u : X →L[ℂ] X) * A * ↑u⁻¹ = A := by
    change ((c : ℂ) • (1 : X →L[ℂ] X)) * A * ((c : ℂ)⁻¹ • (1 : X →L[ℂ] X)) = A
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hc_ne,
      one_smul]
  refine iInf₂_le_of_le u hu_norm ?_
  simp [hconj]

/-- On `EuclideanSpace ℂ (Fin n)`, every operator is inf-bounded at `0`: `frakSIdCup 0 =
Set.univ`. -/
theorem frakSIdCup_zero_eq_univ (n : ℕ) :
    frakSIdCup (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = Set.univ := by
  ext A
  simp only [Set.mem_univ, iff_true, mem_frakSIdCup_iff]
  exact (frakNIdCup_zero_le_nnnorm A).trans_lt ENNReal.coe_lt_top

/-- On `EuclideanSpace ℂ (Fin n)`, the blow-up set `{A | frakNIdCup A 0 = ⊤}` is empty. -/
theorem setOf_frakNIdCup_zero_eq_top_empty (n : ℕ) :
    {A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) |
      frakNIdCup A (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = ⊤} = ∅ := by
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact ((frakNIdCup_zero_le_nnnorm A).trans_lt ENNReal.coe_lt_top).ne

end SingularZero

/-! ### 3. Non-Closed Range Witness on the Banach Space `C₀(ℕ, ℂ)` -/

section NonClosedRangeC0

/-- Right-shift operator `u ↦ (0, u 0, u 1, ...)` on the complex Banach space `C₀(ℕ, ℂ)`. -/
def rightShiftC0 : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := ZeroAtInftyContinuousMap.cons 0
      map_add' := fun f g ↦ by simpa using ZeroAtInftyContinuousMap.cons_add (0 : ℂ) 0 f g
      map_smul' := fun c f ↦ by simpa using ZeroAtInftyContinuousMap.cons_smul c (0 : ℂ) f }
    1
    (fun f ↦ by simp)

@[simp]
theorem rightShiftC0_apply_zero (f : C₀(ℕ, ℂ)) : rightShiftC0 f 0 = 0 := by
  simp [rightShiftC0]

@[simp]
theorem rightShiftC0_apply_succ (f : C₀(ℕ, ℂ)) (k : ℕ) : rightShiftC0 f (k + 1) = f k := by
  simp [rightShiftC0]

theorem norm_rightShiftC0_le_one : ‖rightShiftC0‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Operator `c0Z = 1 - rightShiftC0` on `C₀(ℕ, ℂ)`, whose range is dense but not closed. -/
def c0Z : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) := 1 - rightShiftC0

theorem c0Z_def : c0Z = 1 - rightShiftC0 := by rfl

/-- First coordinate vector `e₀ = single 0 1` in `C₀(ℕ, ℂ)`. -/
def c0E0 : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.single 0 (1 : ℂ)

theorem c0E0_def : c0E0 = ZeroAtInftyContinuousMap.single 0 (1 : ℂ) := by rfl

/-- Rank-one operator `c0A u = u 0 • e₀` on `C₀(ℕ, ℂ)`. -/
def c0A : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  (ZeroAtInftyContinuousMap.evalCLM ℂ (0 : ℕ)).smulRight c0E0

@[simp, grind =]
theorem c0A_apply (u : C₀(ℕ, ℂ)) : c0A u = u 0 • c0E0 := by simp [c0A]

private def c0PerturbUnit {t : ℝ} (ht : 0 < t) : (C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))ˣ :=
  let α : ℝ := 1 + t
  have hα_gt : 1 < α := by dsimp [α]; linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hinv_lt : ‖(α : ℂ)⁻¹ • rightShiftC0‖ < 1 := by
    have hle : ‖(α : ℂ)⁻¹ • rightShiftC0‖ ≤ α⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα_pos.le) fun f ↦ ?_
      rw [smul_apply, norm_smul, norm_inv, Complex.norm_of_nonneg hα_pos.le]
      exact mul_le_mul_of_nonneg_left
        ((rightShiftC0.le_opNorm f).trans
          (by simpa using mul_le_mul_of_nonneg_right norm_rightShiftC0_le_one (norm_nonneg f)))
        (inv_nonneg.mpr hα_pos.le)
    exact hle.trans_lt (inv_lt_one_of_one_lt₀ hα_gt)
  let sUnit : (C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))ˣ :=
    { val := (α : ℂ) • (1 : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))
      inv := (α : ℂ)⁻¹ • (1 : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))
      val_inv := by
        ext f k; simp; field_simp [hα_ne]
      inv_val := by
        ext f k; simp; field_simp [hα_ne] }
  sUnit * Units.oneSub ((α : ℂ)⁻¹ • rightShiftC0) hinv_lt

private lemma val_c0PerturbUnit {t : ℝ} (ht : 0 < t) :
    (c0PerturbUnit ht : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) =
      ((1 + t : ℝ) : ℂ) • (1 : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) - rightShiftC0 := by
  have hα_ne : (1 : ℂ) + (t : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 : ℝ) + t ≠ 0)
  ext f k
  simp [c0PerturbUnit]
  field_simp [hα_ne]

private lemma norm_c0PerturbUnit_sub_le {t : ℝ} (ht : 0 < t) :
    ‖(c0PerturbUnit ht : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) - c0Z‖ ≤ t := by
  have hsub : (c0PerturbUnit ht : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) - c0Z =
      (t : ℂ) • (1 : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) := by
    rw [val_c0PerturbUnit ht, c0Z_def]
    ext f k
    simp [Complex.ofReal_add]
    ring
  rw [hsub]
  refine ContinuousLinearMap.opNorm_le_bound _ ht.le fun f ↦ ?_
  rw [smul_apply, one_apply_eq_self, norm_smul, Complex.norm_of_nonneg ht.le]

/-- `c0Z = 1 - rightShiftC0` belongs to the closure of the invertible operators on `C₀(ℕ, ℂ)`. -/
theorem c0Z_mem_closure_isUnit :
    c0Z ∈ closure {U : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) | IsUnit U} := by
  let linComb : ℂ × ℂ →ₗ[ℂ] (C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) :=
    { toFun := fun p ↦ p.1 • c0Z + p.2 • (1 : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))
      map_add' := fun p q ↦ by ext f k; simp; ring
      map_smul' := fun c p ↦ by ext f k; simp; ring }
  have hcont_lin : Continuous linComb :=
    ContinuousLinearMap.continuous_of_continuous_uncurry (𝕜₁ := ℂ) linComb
      (by
        have hc : Continuous (fun q : (ℂ × ℂ) × C₀(ℕ, ℂ) ↦
            q.1.1 • c0Z q.2 + q.1.2 • q.2) :=
          (continuous_fst.fst.smul (c0Z.continuous.comp continuous_snd)).add
            (continuous_fst.snd.smul continuous_snd)
        simpa [linComb] using hc)
  let γ : ℝ → (C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) := fun t ↦ linComb (1, (t : ℂ))
  have hcont_γ : Continuous γ :=
    hcont_lin.comp (continuous_const.prodMk Complex.continuous_ofReal)
  have hγ0 : γ 0 = c0Z := by
    ext f k
    simp [γ, linComb]
  have hlim : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c0Z) := by
    rw [← hγ0]
    exact hcont_γ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hγt : γ t = (c0PerturbUnit ht : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) := by
    rw [val_c0PerturbUnit ht]
    ext f k
    simp [γ, linComb, c0Z_def, Complex.ofReal_add]
    ring
  exact hγt ▸ (c0PerturbUnit ht).isUnit

/-- `c0A` does not map `range c0Z` into `range c0Z` (`c0A ∉ frakSImg c0Z`). -/
theorem not_mapsTo_range_c0A_c0Z :
    ¬ Set.MapsTo c0A
      (LinearMap.range (c0Z : C₀(ℕ, ℂ) →ₗ[ℂ] C₀(ℕ, ℂ)))
      (LinearMap.range (c0Z : C₀(ℕ, ℂ) →ₗ[ℂ] C₀(ℕ, ℂ))) := by
  intro hmaps
  have hx_mem : c0Z c0E0 ∈ LinearMap.range (c0Z : C₀(ℕ, ℂ) →ₗ[ℂ] C₀(ℕ, ℂ)) :=
    LinearMap.mem_range_self _ c0E0
  have hAx_eq : c0A (c0Z c0E0) = c0E0 := by
    have h0 : (c0Z c0E0) 0 = 1 := by
      simp [c0Z_def, c0E0_def, ZeroAtInftyContinuousMap.single_eq_same]
    rw [c0A_apply, h0, one_smul]
  obtain ⟨w, hw⟩ := hmaps hx_mem
  rw [ContinuousLinearMap.coe_coe, hAx_eq] at hw
  have hw_const : ∀ k : ℕ, w k = 1 := by
    intro k
    induction k with
    | zero =>
      have h0 := congr($hw 0)
      simpa [c0Z_def, c0E0_def] using h0
    | succ k ih =>
      have hk := congr($hw (k + 1))
      have hsub : w (k + 1) - w k = 0 := by
        simpa [c0Z_def, c0E0_def,
          ZeroAtInftyContinuousMap.single_eq_of_ne (Nat.succ_ne_zero k)] using hk
      exact sub_eq_zero.mp hsub |>.trans ih
  have hlim : Filter.Tendsto (fun k : ℕ ↦ w k) Filter.atTop (𝓝 (0 : ℂ)) := by
    simpa [Nat.cofinite_eq_atTop] using w.tendsto_cofinite
  have hlim1 : Filter.Tendsto (fun k : ℕ ↦ w k) Filter.atTop (𝓝 (1 : ℂ)) := by
    simp [hw_const]
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim)

/-- Along `c0PerturbUnit ht` (`t > 0`), the dual similarity conjugate of `c0A` has operator norm
at most `1`, so `frakNCupDual c0A c0Z ≤ 1`. -/
theorem frakNCupDual_c0A_c0Z_le_one : frakNCupDual c0A c0Z ≤ 1 := by
  rw [frakNCupDual_def, frakNCupModDual_def]
  refine (Filter.limsup_le_limsup ?_).trans (Filter.limsup_const _).le
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let t : ℝ := r / 2
  have ht : 0 < t := half_pos hr
  let u := c0PerturbUnit ht
  have hu_dist : ‖(u : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) - c0Z‖ < r :=
    (norm_c0PerturbUnit_sub_le ht).trans_lt (half_lt_self hr)
  let qR : ℝ := (1 + t)⁻¹
  have hqR_pos : 0 < qR := by dsimp [qR]; positivity
  have hqR_lt : qR < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hq_lim : Filter.Tendsto (fun k : ℕ ↦ ((qR ^ k : ℝ) : ℂ)) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, ← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqR_pos.le hqR_lt)
  let qVec : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ ((qR ^ k : ℝ) : ℂ)) hq_lim
  have hq_norm : ‖qVec‖ ≤ 1 := by
    refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun k ↦ ?_
    rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, Complex.norm_of_nonneg (pow_nonneg hqR_pos.le k)]
    exact pow_le_one₀ hqR_pos.le hqR_lt.le
  let hVec : C₀(ℕ, ℂ) := (qR : ℂ) • qVec
  have huh : (u : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) hVec = c0E0 := by
    have hmulC : ((1 + t : ℝ) : ℂ) * (qR : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
    rw [val_c0PerturbUnit ht]
    ext k
    rcases k with _ | k
    · simp only [sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
        rightShiftC0_apply_zero, sub_zero, hVec, qVec, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
        pow_zero, Complex.ofReal_one, mul_one, c0E0_def, ZeroAtInftyContinuousMap.single_eq_same]
      exact hmulC
    · simp only [sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
        rightShiftC0_apply_succ, hVec, qVec, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
        pow_succ, Complex.ofReal_mul, c0E0_def,
        ZeroAtInftyContinuousMap.single_eq_of_ne (Nat.succ_ne_zero k)]
      linear_combination ((qR : ℂ) * ((qR ^ k : ℝ) : ℂ)) * hmulC
  have hinv_e0 : (↑u⁻¹ : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) c0E0 = hVec := by
    rw [← huh]
    change ((↑u⁻¹ * (u : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))) : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) hVec = hVec
    rw [Units.inv_mul]; rfl
  have hconj_norm :
      ‖(↑u⁻¹ : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) * c0A * (u : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    have huw0 : ((u : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) w) 0 = ((1 + t : ℝ) : ℂ) * w 0 := by
      rw [val_c0PerturbUnit ht]; simp
    have happly : ((↑u⁻¹ : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) * c0A *
        (u : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))) w = w 0 • qVec := by
      change (↑u⁻¹ : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) (c0A ((u : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) w)) =
        w 0 • qVec
      rw [c0A_apply, huw0, map_smul, hinv_e0]
      have hmul1 : ((1 + t : ℝ) : ℂ) * (qR : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
      ext k
      simp only [hVec, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      linear_combination (w 0 * qVec k) * hmul1
    rw [happly, norm_smul, one_mul]
    calc
      ‖w 0‖ * ‖qVec‖ ≤ ‖w 0‖ * 1 := mul_le_mul_of_nonneg_left hq_norm (norm_nonneg _)
      _ = ‖w 0‖ := mul_one _
      _ ≤ ‖w‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm w 0
  refine iInf₂_le_of_le u hu_dist ?_
  simpa using ENNReal.coe_le_coe.mpr (show ‖(↑u⁻¹ : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)) * c0A *
    (u : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ))‖₊ ≤ 1 by exact_mod_cast hconj_norm)

/-- On the Banach space `C₀(ℕ, ℂ)`, `c0A` belongs to `frakSCupDual c0Z \ frakSImg c0Z`. -/
theorem c0A_mem_frakSCupDual_diff_frakSImg :
    c0A ∈ frakSCupDual c0Z \ frakSImg c0Z :=
  ⟨frakNCupDual_c0A_c0Z_le_one.trans_lt ENNReal.one_lt_top, not_mapsTo_range_c0A_c0Z⟩

end NonClosedRangeC0

/-! ### 4. Trivial Subspaces `{⊥, ⊤}` and Zero-Operator Duality on `EuclideanSpace ℂ (Fin 1)` -/

section TrivialSubspacesFin1

/-- On `EuclideanSpace ℂ (Fin 1)`, `⊤` and `⊥` have the same invariant-operator algebra `Set.univ`
even though `¬ (⊤ ≤ ⊥)` and `⊤ ≠ ⊥`. -/
theorem mapsTo_top_eq_mapsTo_bot_fin1 :
    {A : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) |
      Set.MapsTo A (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1)))
        (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1)))} =
    {A : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) |
      Set.MapsTo A (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 1)))
        (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 1)))} ∧
    ¬ ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) ≤ ⊥) ∧
    (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) ≠ ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · ext A
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun _ x hx ↦ ?_, fun _ _ _ ↦ Submodule.mem_top⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  · intro hle
    have hmem : EuclideanSpace.single 0 (1 : ℂ) ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) :=
      hle Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) 0 = 0 := by rw [hmem]; rfl
    simp [EuclideanSpace.single] at h1
  · intro heq
    have hmem : EuclideanSpace.single 0 (1 : ℂ) ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) :=
      heq ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) 0 = 0 := by rw [hmem]; rfl
    simp [EuclideanSpace.single] at h1

private def zeroGoodPathFin1 :
    GoodPath (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) :=
  GoodPath.mk'
    (fun _ ↦ 1) (constFormalMultilinearSeries ℝ ℝ 1) hasFPowerSeriesAt_const
    1 (fun _ ↦ 0) (constFormalMultilinearSeries ℝ ℝ 0) hasFPowerSeriesAt_const
    (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, add_zero, ← Complex.coe_smul, ← Complex.coe_smul, smul_mul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_smul, mul_one])
    (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, add_zero, ← Complex.coe_smul, ← Complex.coe_smul, smul_mul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_smul, mul_one])

/-- On `EuclideanSpace ℂ (Fin 1)`, `Z = 0` and `C = 0` both have generalized index zero and
nonempty `frakCInv`, and satisfy `frakSIdCup Z = frakSCupDual C` and
`frakSIdCup C = frakSCupDual Z`, while `range C ≠ ker Z` and `C ∉ frakCInv Z`. -/
theorem zero_pair_duality_counterexample_fin1 :
    let Z : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) := 0
    let C : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) := 0
    IsGenIndexZero Z ∧
      IsGenIndexZero C ∧
      (frakCInv Z).Nonempty ∧
      frakSIdCup Z = frakSCupDual C ∧
      frakSIdCup C = frakSCupDual Z ∧
      LinearMap.range (C : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1)) ≠
        LinearMap.ker (Z : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1)) ∧
      C ∉ frakCInv Z := by
  dsimp only
  let Z : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) := 0
  have hgen : IsGenIndexZero Z := by
    rw [isGenIndexZero_iff]
    let R := LinearMap.range (Z : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1))
    have : IsClosed (R : Set (EuclideanSpace ℂ (Fin 1))) := R.isClosed_of_finiteDimensional
    let eₗ : LinearMap.ker (Z : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1)) ≃ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 1) ⧸ R) :=
      (LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans
        (Submodule.topEquiv.trans (Submodule.quotEquivOfEqBot _ LinearMap.range_zero).symm)
    exact ⟨eₗ.toContinuousLinearEquiv⟩
  have hdual_univ : frakSCupDual Z = Set.univ := by
    refine Set.eq_univ_of_forall fun A ↦ zeroGoodPathFin1.frakSCDual_subset_frakSCupDual ?_
    rw [mem_frakSCDual_iff]
    simp
  have hcup_eq : frakSIdCup Z = frakSCupDual Z := by
    rw [frakSIdCup_zero_eq_univ 1, hdual_univ]
  refine ⟨hgen, hgen, ⟨1, zeroGoodPathFin1, rfl⟩, hcup_eq, hcup_eq, ?_, ?_⟩
  · rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, LinearMap.ker_zero]
    exact mapsTo_top_eq_mapsTo_bot_fin1.2.2.symm
  · rintro ⟨g, hg0⟩
    have hid := g.mul_c_zero_add_e_zero_mul
    rw [hg0, zero_mul, mul_zero, add_zero] at hid
    exact not_isUnit_zero_euclidean (n := 1) (hid ▸ isUnit_one)

end TrivialSubspacesFin1

/-! ### 6. Dual Local Supremum at `0` on `EuclideanSpace ℂ (Fin 2)` -/

section DualSupAtZero

/-- Dual asymptotic local supremum of `‖u⁻¹ * a * u‖₊` over units `u` within distance `r → 0⁺`
of `z`. -/
def frakNCapDual {V : Type*} [NormedRing V] (a z : V) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ ↦
      ⨆ (u : Vˣ) (_ : ‖(u : V) - z‖ < r), (‖(↑u⁻¹ : V) * a * (u : V)‖₊ : ℝ≥0∞))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Dual local sup-boundedness set `frakSCapDual z = {a | frakNCapDual a z < ⊤}`. -/
def frakSCapDual {V : Type*} [NormedRing V] (z : V) : Set V :=
  {a : V | frakNCapDual a z < ⊤}

/-- Standard orthonormal basis vector `e_i` of `EuclideanSpace ℂ (Fin 2)`. -/
abbrev e2Basis (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single i (1 : ℂ)

/-- Rank-one operator `|e_i⟩⟨e_j|` on `EuclideanSpace ℂ (Fin 2)`. -/
def basisRankOne2 (i j : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (e2Basis i) (e2Basis j)

theorem basisRankOne2_def (i j : Fin 2) :
    basisRankOne2 i j = InnerProductSpace.rankOne ℂ (e2Basis i) (e2Basis j) := by rfl

private lemma inner_e2Basis_self (i j : Fin 2) :
    ⟪e2Basis i, e2Basis j⟫_ℂ = if j = i then 1 else 0 := by
  simp [e2Basis, EuclideanSpace.inner_single_left, EuclideanSpace.single, eq_comm]

private lemma basisRankOne2_apply_basis (i j k : Fin 2) :
    basisRankOne2 i j (e2Basis k) = if k = j then e2Basis i else 0 := by
  rw [basisRankOne2, InnerProductSpace.rankOne_apply, inner_e2Basis_self]
  split_ifs <;> simp

private lemma norm_e2Basis (i : Fin 2) : ‖e2Basis i‖ = 1 := by
  have hsqC : ((‖e2Basis i‖ : ℂ) ^ 2) = 1 := by simp [e2Basis]
  have hsq : ‖e2Basis i‖ ^ 2 = 1 := by exact_mod_cast hsqC
  nlinarith [norm_nonneg (e2Basis i)]

private lemma norm_basisRankOne2 (i j : Fin 2) : ‖basisRankOne2 i j‖ = 1 := by
  rw [basisRankOne2, InnerProductSpace.norm_rankOne, norm_e2Basis i, norm_e2Basis j, mul_one]

private lemma e2_eq_sum_basis (v : EuclideanSpace ℂ (Fin 2)) :
    v = v 0 • e2Basis 0 + v 1 • e2Basis 1 := by
  ext k
  fin_cases k <;> simp [e2Basis, EuclideanSpace.single]

private lemma clm2_eq_of_basis_eq
    {S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (h : ∀ j : Fin 2, S (e2Basis j) = T (e2Basis j)) : S = T := by
  ext v i
  rw [e2_eq_sum_basis v, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h 0, h 1]

private def dualSupUnit {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 0 < k) :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ where
  val := ((r : ℂ) / 4) • (basisRankOne2 0 0 + ((k : ℂ)⁻¹) • basisRankOne2 1 1)
  inv := ((4 : ℂ) / (r : ℂ)) • (basisRankOne2 0 0 + (k : ℂ) • basisRankOne2 1 1)
  val_inv := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    refine clm2_eq_of_basis_eq fun j ↦ ?_
    fin_cases j <;>
      simp only [Fin.isValue, smul_add, smul_smul, Fin.zero_eta, mul_apply_eq_comp, add_apply,
        smul_apply, basisRankOne2_apply_basis, ↓reduceIte, zero_ne_one, smul_zero, add_zero,
        map_smul, one_apply_eq_self, Fin.mk_one, one_ne_zero, zero_add]
    · simp [hrC]
    · conv_rhs => rw [← one_smul ℂ (e2Basis 1)]
      congr 1
      field_simp [hrC, hkC]
  inv_val := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    refine clm2_eq_of_basis_eq fun j ↦ ?_
    fin_cases j <;>
      simp only [Fin.isValue, smul_add, smul_smul, Fin.zero_eta, mul_apply_eq_comp, add_apply,
        smul_apply, basisRankOne2_apply_basis, ↓reduceIte, zero_ne_one, smul_zero, add_zero,
        map_smul, one_apply_eq_self, Fin.mk_one, one_ne_zero, zero_add]
    · simp [hrC]
    · conv_rhs => rw [← one_smul ℂ (e2Basis 1)]
      congr 1
      field_simp [hrC, hkC]

private lemma norm_dualSupUnit_lt {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 0 < k) :
    ‖(dualSupUnit hr hk : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ < r := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hinner :
      ‖basisRankOne2 0 0 + ((k : ℂ)⁻¹) • basisRankOne2 1 1‖ ≤ 2 := by
    calc
      ‖basisRankOne2 0 0 + ((k : ℂ)⁻¹) • basisRankOne2 1 1‖
          ≤ ‖basisRankOne2 0 0‖ + ‖((k : ℂ)⁻¹) • basisRankOne2 1 1‖ :=
        norm_add_le _ _
      _ = 1 + (k : ℝ)⁻¹ := by
        rw [norm_basisRankOne2, norm_smul, norm_inv, Complex.norm_natCast,
          norm_basisRankOne2, mul_one]
      _ ≤ 2 := by linarith
  change ‖((r : ℂ) / 4) • (basisRankOne2 0 0 + ((k : ℂ)⁻¹) • basisRankOne2 1 1)‖ < r
  rw [norm_smul, norm_div, Complex.norm_ofNat, Complex.norm_of_nonneg hr.le]
  calc
    r / 4 * ‖basisRankOne2 0 0 + ((k : ℂ)⁻¹) • basisRankOne2 1 1‖
        ≤ r / 4 * 2 := mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = r / 2 := by ring
    _ < r := half_lt_self hr

private lemma le_norm_conj_dualSupUnit {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ≤ ‖(↑(dualSupUnit hr hk)⁻¹ :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * basisRankOne2 1 0 *
      (dualSupUnit hr hk : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ := by
  let u := dualSupUnit hr hk
  have hu_conj :
      ((↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        basisRankOne2 1 0 * (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        (e2Basis 0) = (k : ℂ) • e2Basis 1 := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    dsimp [u, dualSupUnit]
    ext i
    fin_cases i <;>
      simp [basisRankOne2_apply_basis, e2Basis, EuclideanSpace.single]
    field_simp [hrC]
  calc
    (k : ℝ) = ‖(k : ℂ) • e2Basis 1‖ := by
      rw [norm_smul, Complex.norm_natCast, norm_e2Basis, mul_one]
    _ = ‖((↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
          basisRankOne2 1 0 *
          (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (e2Basis 0)‖ := by
      rw [hu_conj]
    _ ≤ ‖(↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
          basisRankOne2 1 0 *
          (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ * ‖e2Basis 0‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖(↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
          basisRankOne2 1 0 *
          (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ := by
      rw [norm_e2Basis, mul_one]

/-- On `EuclideanSpace ℂ (Fin 2)`, the off-diagonal rank-one operator `basisRankOne2 1 0` does not
belong to `frakSCapDual 0`; hence `frakSCapDual 0 ≠ Set.univ`, refuting the Remark in Section 3.3
claiming `frakS_∩^*(0) = B(X)`. -/
theorem frakSCapDual_zero_ne_univ_fin2 :
    frakSCapDual (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ Set.univ := by
  intro huniv
  have hmem : basisRankOne2 1 0 ∈
      frakSCapDual (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    huniv.symm ▸ Set.mem_univ _
  change frakNCapDual (basisRankOne2 1 0) 0 < ⊤ at hmem
  have htop : frakNCapDual (basisRankOne2 1 0) 0 = ⊤ := by
    rw [frakNCapDual]
    have hconst : (fun r : ℝ ↦
        ⨆ (u : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ)
          (_ : ‖(u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - 0‖ < r),
          (‖(↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
            basisRankOne2 1 0 *
            (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖₊ : ℝ≥0∞)) =ᶠ[
          nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (⊤ : ℝ≥0∞) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
      let k : ℕ := Nat.floor c.toReal + 1
      have hk : 0 < k := Nat.succ_pos _
      have hk_gt : c.toReal < (k : ℝ) := by
        simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one c.toReal
      have hu_lt : ‖(dualSupUnit hr hk :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - 0‖ < r := by
        rw [sub_zero]
        exact norm_dualSupUnit_lt hr hk
      have hc_le : c ≤ (‖(↑(dualSupUnit hr hk)⁻¹ :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * basisRankOne2 1 0 *
          (dualSupUnit hr hk :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (hk_gt.le.trans (le_norm_conj_dualSupUnit hr hk))
      exact hc_le.trans (le_iSup_of_le (dualSupUnit hr hk) (le_iSup_of_le hu_lt le_rfl))
    rw [Filter.limsup_congr hconst, Filter.limsup_const]
  exact lt_irrefl ⊤ (htop ▸ hmem)

end DualSupAtZero

/-! ### 7. Countable Diagonal Interleaving Witnesses on `ℂ¹` and `ℂ²` -/

section CountableDiagonalInterleave

/-- Unit family `((n + 1) / (k + 1)) • 1` on `EuclideanSpace ℂ (Fin 1)` whose rows converge to `0`
while the diagonal interleaving fails to converge. -/
def diagNonConvUnits (n k : ℕ) :
    (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))ˣ where
  val := ((n + 1 : ℂ) / (k + 1 : ℂ)) •
    (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))
  inv := ((k + 1 : ℂ) / (n + 1 : ℂ)) •
    (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))
  val_inv := by
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    ext x i
    simp [smul_eq_mul]
    field_simp [hn, hk]
  inv_val := by
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    ext x i
    simp [smul_eq_mul]
    field_simp [hn, hk]

@[simp, grind =]
theorem coe_diagNonConvUnits (n k : ℕ) :
    (diagNonConvUnits n k : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) =
      ((n + 1 : ℂ) / (k + 1 : ℂ)) •
        (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) := by rfl

private lemma norm_one_fin1 :
    ‖(1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))‖ = 1 := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp) ?_
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℂ)).1 0
  calc
    1 = ‖e₀‖ := he₀.symm
    _ = ‖(1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) e₀‖ := by simp
    _ ≤ ‖(1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))‖ * ‖e₀‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖(1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))‖ := by rw [he₀, mul_one]

/-- Each row `k ↦ diagNonConvUnits n k` converges to `0` on `EuclideanSpace ℂ (Fin 1)`. -/
theorem tendsto_diagNonConvUnits_row (n : ℕ) :
    Filter.Tendsto
      (fun k ↦ (diagNonConvUnits n k :
        EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
      Filter.atTop (𝓝 0) := by
  simp_rw [coe_diagNonConvUnits]
  rw [← zero_smul ℂ (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))]
  refine Filter.Tendsto.smul ?_ tendsto_const_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun k : ℕ ↦ ‖(n + 1 : ℂ) / (k + 1 : ℂ)‖) =
      fun k : ℕ ↦ ((n : ℝ) + 1) / ((k : ℝ) + 1) := by
    ext k
    rw [norm_div, ← Nat.cast_succ n, ← Nat.cast_succ k,
      Complex.norm_natCast, Complex.norm_natCast, Nat.cast_succ, Nat.cast_succ]
  rw [hnorm]
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Despite rowwise convergence, `countableInterleaveUnits diagNonConvUnits` fails to converge
to `0` because `‖diagNonConvUnits n 0‖ = n + 1` occurs at `m = diagIndex n 0`. -/
theorem not_tendsto_countableInterleaveUnits_diagNonConvUnits :
    ¬ Filter.Tendsto
      (fun m ↦ (countableInterleaveUnits diagNonConvUnits m :
        EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
      Filter.atTop (𝓝 0) := by
  intro hlim
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hm_ge : M ≤ diagIndex M 0 := by rw [diagIndex_def]; omega
  have hlt : ‖(countableInterleaveUnits diagNonConvUnits (diagIndex M 0) :
      EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))‖ < 1 := by
    simpa [dist_eq_norm] using hM (diagIndex M 0) hm_ge
  have hval : (countableInterleaveUnits diagNonConvUnits (diagIndex M 0) :
      EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) =
      ((M + 1 : ℂ)) • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) := by
    rw [countableInterleaveUnits_diagIndex, coe_diagNonConvUnits]
    simp
  have hnorm : ‖((M + 1 : ℂ)) •
      (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))‖ = (M : ℝ) + 1 := by
    rw [norm_smul, norm_one_fin1, mul_one, ← Nat.cast_succ M, Complex.norm_natCast, Nat.cast_succ]
  rw [hval, hnorm] at hlt
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  linarith

/-- Diagonal unit family `diag(1 / (n + k + 2), 1 / ((n + 1) * (n + k + 2)))` on
`EuclideanSpace ℂ (Fin 2)` converging uniformly along `Filter.cofinite` to `0`. -/
def diagStrictUnits (n k : ℕ) :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ where
  val := ((n + k + 2 : ℂ)⁻¹) • basisRankOne2 0 0 +
    (((n + 1 : ℂ) * (n + k + 2 : ℂ))⁻¹) • basisRankOne2 1 1
  inv := (n + k + 2 : ℂ) • basisRankOne2 0 0 +
    ((n + 1 : ℂ) * (n + k + 2 : ℂ)) • basisRankOne2 1 1
  val_inv := by
    have ha : (n + k + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + k + 1)
    have hb : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hab : (n + 1 : ℂ) * (n + k + 2 : ℂ) ≠ 0 := mul_ne_zero hb ha
    refine clm2_eq_of_basis_eq fun j ↦ ?_
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, mul_apply_eq_comp, add_apply,
        smul_apply, basisRankOne2_apply_basis, ↓reduceIte, zero_ne_one, one_ne_zero,
        smul_zero, add_zero, zero_add, map_smul, one_apply_eq_self, smul_smul]
    · rw [mul_inv_cancel₀ ha, one_smul]
    · rw [mul_inv_cancel₀ hab, one_smul]
  inv_val := by
    have ha : (n + k + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + k + 1)
    have hb : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hab : (n + 1 : ℂ) * (n + k + 2 : ℂ) ≠ 0 := mul_ne_zero hb ha
    refine clm2_eq_of_basis_eq fun j ↦ ?_
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, mul_apply_eq_comp, add_apply,
        smul_apply, basisRankOne2_apply_basis, ↓reduceIte, zero_ne_one, one_ne_zero,
        smul_zero, add_zero, zero_add, map_smul, one_apply_eq_self, smul_smul]
    · rw [inv_mul_cancel₀ ha, one_smul]
    · rw [inv_mul_cancel₀ hab, one_smul]

@[simp, grind =]
theorem coe_diagStrictUnits (n k : ℕ) :
    (diagStrictUnits n k : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      ((n + k + 2 : ℂ)⁻¹) • basisRankOne2 0 0 +
        (((n + 1 : ℂ) * (n + k + 2 : ℂ))⁻¹) • basisRankOne2 1 1 := by rfl

private lemma norm_diagStrictUnits_le (n k : ℕ) :
    ‖(diagStrictUnits n k : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤
      2 / ((n : ℝ) + (k : ℝ) + 2) := by
  rw [coe_diagStrictUnits]
  have ha_pos : (0 : ℝ) < (n : ℝ) + (k : ℝ) + 2 := by positivity
  have hb_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm0 : ‖((n + k + 2 : ℂ)⁻¹) • basisRankOne2 0 0‖ = ((n : ℝ) + (k : ℝ) + 2)⁻¹ := by
    have hcast : (n + k + 2 : ℂ) = (((n + k + 2 : ℕ) : ℂ)) := by push_cast; rfl
    rw [norm_smul, norm_inv, norm_basisRankOne2, mul_one, hcast, Complex.norm_natCast]
    push_cast; rfl
  have hnorm1 : ‖(((n + 1 : ℂ) * (n + k + 2 : ℂ))⁻¹) • basisRankOne2 1 1‖ =
      (((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2))⁻¹ := by
    have hcast1 : (n + 1 : ℂ) = (((n + 1 : ℕ) : ℂ)) := by push_cast; rfl
    have hcast2 : (n + k + 2 : ℂ) = (((n + k + 2 : ℕ) : ℂ)) := by push_cast; rfl
    rw [norm_smul, norm_inv, norm_mul, norm_basisRankOne2, mul_one, hcast1, hcast2,
      Complex.norm_natCast, Complex.norm_natCast]
    push_cast; rfl
  have hle : (((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2))⁻¹ ≤ ((n : ℝ) + (k : ℝ) + 2)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le ha_pos (by nlinarith)
  calc
    ‖((n + k + 2 : ℂ)⁻¹) • basisRankOne2 0 0 +
        (((n + 1 : ℂ) * (n + k + 2 : ℂ))⁻¹) • basisRankOne2 1 1‖
        ≤ ‖((n + k + 2 : ℂ)⁻¹) • basisRankOne2 0 0‖ +
          ‖(((n + 1 : ℂ) * (n + k + 2 : ℂ))⁻¹) • basisRankOne2 1 1‖ := norm_add_le _ _
    _ = ((n : ℝ) + (k : ℝ) + 2)⁻¹ + (((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2))⁻¹ := by
        rw [hnorm0, hnorm1]
    _ ≤ ((n : ℝ) + (k : ℝ) + 2)⁻¹ + ((n : ℝ) + (k : ℝ) + 2)⁻¹ := by linarith
    _ = 2 / ((n : ℝ) + (k : ℝ) + 2) := by ring

/-- `diagStrictUnits` converges uniformly along `Filter.cofinite` on `ℕ × ℕ` to `0`. -/
theorem tendsto_diagStrictUnits_cofinite :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ (diagStrictUnits p.1 p.2 :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      Filter.cofinite (𝓝 0) := by
  rw [tendsto_units_cofinite_iff_add]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨N, fun n k hnk ↦ ?_⟩
  rw [dist_zero_right]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
  have hle_den : (N : ℝ) + 1 ≤ (n : ℝ) + (k : ℝ) + 2 := by
    have : (N : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hnk
    linarith
  have hinv_le : 1 / ((n : ℝ) + (k : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le hpos hle_den
  calc
    ‖(diagStrictUnits n k : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖
        ≤ 2 / ((n : ℝ) + (k : ℝ) + 2) := norm_diagStrictUnits_le n k
    _ = 2 * (1 / ((n : ℝ) + (k : ℝ) + 2)) := by ring
    _ ≤ 2 * (1 / ((N : ℝ) + 1)) := by linarith
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- Each row `k ↦ diagStrictUnits n k` converges to `0` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem tendsto_diagStrictUnits_row (n : ℕ) :
    Filter.Tendsto
      (fun k ↦ (diagStrictUnits n k :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_units_cofinite_iff_add diagStrictUnits).mp
    tendsto_diagStrictUnits_cofinite ε hε
  exact ⟨N, fun k hk ↦ hN n k (by omega)⟩

/-- The countable diagonal interleaving `countableInterleaveUnits diagStrictUnits` converges to `0`
on `EuclideanSpace ℂ (Fin 2)`. -/
theorem tendsto_countableInterleaveUnits_diagStrictUnits :
    Filter.Tendsto
      (fun m ↦ (countableInterleaveUnits diagStrictUnits m :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      Filter.atTop (𝓝 0) :=
  tendsto_countableInterleaveUnits tendsto_diagStrictUnits_cofinite

private lemma basisRankOne2_mul_basisRankOne2 (i j k l : Fin 2) :
    basisRankOne2 i j * basisRankOne2 k l =
      if j = k then basisRankOne2 i l else 0 := by
  refine clm2_eq_of_basis_eq fun m ↦ ?_
  rw [mul_apply_eq_comp, basisRankOne2_apply_basis]
  split_ifs with hm hjk hjk
  · rw [basisRankOne2_apply_basis, basisRankOne2_apply_basis,
      ite_eq_left_iff.mpr (fun h ↦ absurd hjk.symm h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
  · rw [basisRankOne2_apply_basis, zero_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Eq.symm h) hjk)]
  · rw [map_zero, basisRankOne2_apply_basis, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
  · rw [map_zero, zero_apply]

private lemma smul_basisRankOne2 (c : ℂ) (i j : Fin 2)
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    (c • basisRankOne2 i j) * T = c • (basisRankOne2 i j * T) :=
  ContinuousLinearMap.smul_comp c (basisRankOne2 i j) T

private lemma basisRankOne2_mul_smul (i j : Fin 2) (c : ℂ)
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    basisRankOne2 i j * (c • T) = c • (basisRankOne2 i j * T) :=
  ContinuousLinearMap.comp_smul (basisRankOne2 i j) c T

private lemma conj_diagStrictUnits_basisRankOne2 (n k : ℕ) :
    (diagStrictUnits n k : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
      basisRankOne2 0 1 *
      (↑(diagStrictUnits n k)⁻¹ :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (n + 1 : ℂ) • basisRankOne2 0 1 := by
  have ha : (n + k + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + k + 1)
  have hinv : (↑(diagStrictUnits n k)⁻¹ :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (n + k + 2 : ℂ) • basisRankOne2 0 0 +
        ((n + 1 : ℂ) * (n + k + 2 : ℂ)) • basisRankOne2 1 1 := rfl
  have h00 : (0 : Fin 2) = 0 := rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h11 : (1 : Fin 2) = 1 := rfl
  rw [coe_diagStrictUnits, hinv, add_mul, smul_basisRankOne2, smul_basisRankOne2,
    basisRankOne2_mul_basisRankOne2, basisRankOne2_mul_basisRankOne2,
    ite_eq_left_iff.mpr (fun h ↦ absurd h00 h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
    smul_zero, add_zero, mul_add, smul_basisRankOne2, basisRankOne2_mul_smul,
    smul_basisRankOne2, basisRankOne2_mul_smul,
    basisRankOne2_mul_basisRankOne2, basisRankOne2_mul_basisRankOne2,
    ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
    ite_eq_left_iff.mpr (fun h ↦ absurd h11 h),
    smul_zero, smul_zero, zero_add, smul_smul]
  congr 1
  field_simp [ha]

/-- Every row `n` conjugates `basisRankOne2 0 1` constantly to `(n + 1 : ℂ) • basisRankOne2 0 1`,
so `basisRankOne2 0 1 ∈ ⋂ n, frakSIdPw (diagStrictUnits n)`. -/
theorem mem_iInter_frakSIdPw_diagStrictUnits :
    basisRankOne2 0 1 ∈ ⋂ n : ℕ, frakSIdPw (diagStrictUnits n) := by
  refine Set.mem_iInter.mpr fun n ↦ ?_
  rw [mem_frakSIdPw_iff]
  refine ⟨‖(n + 1 : ℂ) • basisRankOne2 0 1‖₊, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [conj_diagStrictUnits_basisRankOne2 n k]

/-- Along `countableInterleaveUnits diagStrictUnits`, the conjugate of `basisRankOne2 0 1` at
`diagIndex n 0` has norm `n + 1`, so `basisRankOne2 0 1 ∉ frakSIdPw ...`. -/
theorem notMem_frakSIdPw_countableInterleaveUnits_diagStrictUnits :
    basisRankOne2 0 1 ∉ frakSIdPw (countableInterleaveUnits diagStrictUnits) := by
  intro hmem
  rw [mem_frakSIdPw_iff] at hmem
  obtain ⟨M, hM⟩ := hmem
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hM
  let n : ℕ := Nat.floor (M : ℝ) + K₀ + 1
  have hm_ge : K₀ ≤ diagIndex n 0 := by
    have hn_ge : K₀ ≤ n := by omega
    have hdiag : n ≤ diagIndex n 0 := by rw [diagIndex_def]; omega
    exact hn_ge.trans hdiag
  have hle := hK₀ (diagIndex n 0) hm_ge
  have hconj : (countableInterleaveUnits diagStrictUnits (diagIndex n 0) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
      basisRankOne2 0 1 *
      (↑(countableInterleaveUnits diagStrictUnits (diagIndex n 0))⁻¹ :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (n + 1 : ℂ) • basisRankOne2 0 1 := by
    rw [countableInterleaveUnits_diagIndex]
    exact conj_diagStrictUnits_basisRankOne2 n 0
  rw [hconj, ← NNReal.coe_le_coe, coe_nnNorm, norm_smul, norm_basisRankOne2, mul_one,
    ← Nat.cast_succ n, Complex.norm_natCast, Nat.cast_succ] at hle
  have hlt : (M : ℝ) < (n : ℝ) + 1 := by
    have hfl := Nat.lt_floor_add_one (M : ℝ)
    have hcast : (Nat.floor (M : ℝ) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.floor (M : ℝ) + 1 ≤ n)
    linarith
  linarith

/-- Strict inclusion witness: `frakSIdPw (countableInterleaveUnits diagStrictUnits)` differs from
`⋂ n, frakSIdPw (diagStrictUnits n)` even though `diagStrictUnits` converges uniformly to `0`. -/
theorem frakSIdPw_countableInterleaveUnits_ne_iInter_diagStrictUnits :
    frakSIdPw (countableInterleaveUnits diagStrictUnits) ≠
      ⋂ n : ℕ, frakSIdPw (diagStrictUnits n) := by
  intro heq
  exact notMem_frakSIdPw_countableInterleaveUnits_diagStrictUnits
    (heq ▸ mem_iInter_frakSIdPw_diagStrictUnits)

/-- Strict subset witness `frakSIdPw (countableInterleaveUnits diagStrictUnits) ⊂
⋂ n, frakSIdPw (diagStrictUnits n)`. -/
theorem frakSIdPw_countableInterleaveUnits_ssubset_iInter_diagStrictUnits :
    frakSIdPw (countableInterleaveUnits diagStrictUnits) ⊂
      ⋂ n : ℕ, frakSIdPw (diagStrictUnits n) :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨frakSIdPw_countableInterleaveUnits_subset diagStrictUnits,
      frakSIdPw_countableInterleaveUnits_ne_iInter_diagStrictUnits⟩

end CountableDiagonalInterleave

end

end Papers.arxiv_2410_19161
