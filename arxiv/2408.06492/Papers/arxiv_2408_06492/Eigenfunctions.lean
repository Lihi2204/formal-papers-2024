module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.Defs
public import Papers.arxiv_2408_06492.HilbertOperators
public import Papers.arxiv_2408_06492.HilbertSpaces
public import Papers.arxiv_2408_06492.MatrixMainRelation
public import Papers.arxiv_2408_06492.MomentsLimit
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.TriangularPoset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Eigenfunctions of $\delta_0$ and $\Delta_0$, Lower-Set Spans, and Leading-Term Asymptotics

Intertwining relation $\Delta_0 \circ \mathbf{Moment} = \mathbf{Moment} \circ \delta_0$
(`relationfrompresentation`, `basis`), upper-triangularity and unitriangular eigenbasis $e_F$ of
$\delta_0$ (`lem:delistriangular`, `lem:explicitdel`), explicit eigenfunctions $E_F =
\mathbf{Moment}(e_F)$ of $\Delta_0$ (`eqn:mo`, `lem:span`, `lem:generator`), leading-term
asymptotics of $\Delta_0^N \nu$ (`thm:leadingtermone:mainbody`, `eqn:orthogonality`), spectral
norm bounds on $\mathcal{H}_\lambda$ (`lem:lambdanorm`), and the preliminary Second Main Theorem
$\mathcal{H}_\infty = \ker(\Delta_0) \cap L^2(X_0, \mu_0)^*$ (`thm:secondmainprothm`) from
Sections 1.4 and 4.2–4.6 of Nikita Lvov, *A Random Walk on the Category of Finite Abelian
$p$-groups*
(`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* **Intertwining $\Delta_0 \circ \mathbf{Moment} = \mathbf{Moment} \circ \delta_0$**:
  `Papers.arxiv_2408_06492.trivLiftL2`, `Papers.arxiv_2408_06492.pow_delta0CLM_finsupp`,
  `Papers.arxiv_2408_06492.delta0L1_momentOpL1`,
  `Papers.arxiv_2408_06492.delta0CLM_momentOpL2`,
  `Papers.arxiv_2408_06492.delta0CLM_momentMeasureL2_eq_sum_hom`.
* **Eigenfunctions $e_F$ of $\delta_0$ and $E_F$ of $\Delta_0$**:
  `Papers.arxiv_2408_06492.smallDeltaEigen`,
  `Papers.arxiv_2408_06492.smallDelta0Linear_smallDeltaEigen`,
  `Papers.arxiv_2408_06492.eigenMeasureL2`,
  `Papers.arxiv_2408_06492.delta0CLM_eigenMeasureL2`,
  `Papers.arxiv_2408_06492.eigenMeasureL2_expansion`,
  `Papers.arxiv_2408_06492.linearIndependent_eigenMeasureL2`,
  `Papers.arxiv_2408_06492.momentSpanLe`, `Papers.arxiv_2408_06492.momentSpanLt`,
  `Papers.arxiv_2408_06492.mem_momentSpanLe_ortho_momentSpanLt_iff`.
* **Leading-term asymptotics and $\mathcal{H}_\lambda$ bounds**:
  `Papers.arxiv_2408_06492.leading_term_pow_delta0CLM`,
  `Papers.arxiv_2408_06492.inner_leading_term_pos_of_ne_zero`,
  `Papers.arxiv_2408_06492.hilbertSubspaceLe`,
  `Papers.arxiv_2408_06492.norm_restrict_delta0CLM_hilbertSubspaceLe`,
  `Papers.arxiv_2408_06492.hilbertSubspaceInf`,
  `Papers.arxiv_2408_06492.hilbertSubspaceInf_eq_ker_delta0CLM`,
  `Papers.arxiv_2408_06492.orthogonal_span_eigenMeasureL2_eq_ker_delta0CLM`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* Section 1.4 and Section 4.2.
* Section 4.3.
* Section 4.4 and Section 4.5.
* Section 4.6.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function MeasureTheory Set
open scoped InnerProduct InnerProductSpace Topology

/-! ### 1. Intertwining $\Delta_0 \circ \mathbf{Moment} = \mathbf{Moment} \circ \delta_0$ -/

section Intertwining

/-- Linear lift sending a finitely supported measure $\eta$ on `X0 p` to
$\sum_B \eta(B)\, d^N(\mathbb{Z}_p^N \times B)$ in $L^2(X_0, \mu_0)^*$. -/
noncomputable def trivLiftL2 (p N : ℕ) [Fact p.Prime] :
    (X0 p →₀ ℝ) →ₗ[ℝ] DualMeasureL2X0 p :=
  Finsupp.linearCombination ℝ (probDkTrivialL2 p N)

lemma trivLiftL2_def (p N : ℕ) [Fact p.Prime] :
    trivLiftL2 p N = Finsupp.linearCombination ℝ (probDkTrivialL2 p N) := by rfl

@[simp, grind =]
lemma trivLiftL2_single (p N : ℕ) [Fact p.Prime] (B : X0 p) (c : ℝ) :
    trivLiftL2 p N (Finsupp.single B c) = c • probDkTrivialL2 p N B := by
  rw [trivLiftL2_def, Finsupp.linearCombination_single]

private lemma smallDelta0Finsupp_eq_sum (p : ℕ) [Fact p.Prime] (B : X0 p) :
    smallDelta0Finsupp p B =
      ∑ B' ∈ icFinsetX0 B, probSmallDelta0 p B B' • Finsupp.single B' 1 := by
  ext x
  rw [smallDelta0Finsupp_apply]
  have hsum : (∑ B' ∈ icFinsetX0 B,
      (probSmallDelta0 p B B' • Finsupp.single B' (1 : ℝ))) x =
      ∑ B' ∈ icFinsetX0 B, (probSmallDelta0 p B B' • Finsupp.single B' (1 : ℝ)) x :=
    map_sum (Finsupp.lapply (R := ℝ) x) _ _
  rw [hsum]
  by_cases hx : x ∈ icFinsetX0 B
  · rw [Finset.sum_eq_single x
      (fun B' _ hBx ↦ by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hBx.symm, smul_zero])
      (fun hnot ↦ absurd hx hnot)]
    simp
  · rw [mem_icFinsetX0] at hx
    rw [probSmallDelta0_eq_zero_of_not_le hx]
    exact (Finset.sum_eq_zero fun B' hB' ↦ by
      have hBx : x ≠ B' := fun h ↦ hx (h ▸ (mem_icFinsetX0.mp hB'))
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hBx, smul_zero]).symm

private lemma delta0CLM_probDkTrivialL2 (p N : ℕ) [Fact p.Prime] (B : X0 p) :
    delta0CLM p (probDkTrivialL2 p N B) = trivLiftL2 p (N + 1) (smallDelta0Finsupp p B) := by
  ext G'
  rw [delta0CLM_apply]
  have h1 : (∑' G₁ : X0 p, probDkTrivialL2 p N B G₁ * probDelta0 p G₁ G') =
      ∑' G₁ : X0 p, probDk p N ⟨B⟩ G₁ * probDelta0 p G₁ G' :=
    tsum_congr fun G₁ ↦ by rw [probDkTrivialL2_apply]
  rw [h1, probDelta0_comp_probDk_trivial N B G']
  have hfin : (∑' B' : X0 p, probSmallDelta0 p B B' * probDk p (N + 1) ⟨B'⟩ G') =
      ∑ B' ∈ icFinsetX0 B, probSmallDelta0 p B B' * probDk p (N + 1) ⟨B'⟩ G' := by
    refine tsum_eq_sum fun B' hB' ↦ ?_
    rw [mem_icFinsetX0] at hB'
    rw [probSmallDelta0_eq_zero_of_not_le hB', zero_mul]
  rw [hfin]
  conv_rhs => rw [smallDelta0Finsupp_eq_sum p B, map_sum]
  induction (icFinsetX0 B) using Finset.induction_on with
  | empty => simp
  | insert B' s hB' ih =>
    rw [Finset.sum_insert hB', Finset.sum_insert hB', SimpleGraph.weightedL2_apply_add, ih,
      map_smul, trivLiftL2_single, one_smul, SimpleGraph.weightedL2_apply_smul,
      probDkTrivialL2_apply, add_comm]

private lemma delta0CLM_trivLiftL2 (p N : ℕ) [Fact p.Prime] (η : X0 p →₀ ℝ) :
    delta0CLM p (trivLiftL2 p N η) = trivLiftL2 p (N + 1) (smallDelta0Linear p η) := by
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single B c => simp [delta0CLM_probDkTrivialL2]

/-- Exact finite-$N$ intertwining between $\Delta_0^N$ and $\delta_0^N$ via
$d^N(\mathbb{Z}_p^N \times \cdot)$ (used in `\label{thm:leadingtermone:mainbody}`, L4702). -/
theorem pow_delta0CLM_finsupp (p N : ℕ) [Fact p.Prime] (ν : X0 p →₀ ℝ) :
    ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν) =
      trivLiftL2 p N ((smallDelta0Linear p ^ N) ν) := by
  induction N with
  | zero =>
    rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single B c =>
      ext G'
      rw [SimpleGraph.finsuppToWeightedL2_apply, trivLiftL2_def, Finsupp.linearCombination_single,
        SimpleGraph.weightedL2_apply_smul, probDkTrivialL2_apply, probDk_zero_apply]
      dsimp only
      by_cases hBG : B = G'
      · subst hBG; simp
      · simp [hBG, Finsupp.single_eq_of_ne (Ne.symm hBG)]
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, delta0CLM_trivLiftL2, pow_succ', mul_apply_eq_comp]

/-- Convergence of `trivLiftL2 p N η` to `momentOpL2 p η` in $L^2(X_0, \mu_0)^*$ as
$N \to \infty$. -/
theorem tendsto_trivLiftL2 (p : ℕ) [Fact p.Prime] (η : X0 p →₀ ℝ) :
    Tendsto (fun N : ℕ ↦ trivLiftL2 p N η) atTop (𝓝 (momentOpL2 p η)) := by
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simpa only [map_add] using hf.add hg
  | single B c =>
    simpa only [trivLiftL2_single, momentOpL2_single] using
      (tendsto_const_nhds (x := c)).smul (tendsto_probDkTrivialL2 B)

/-- **Theorem (`\label{relationfrompresentation}`, in $L^1(X_0)$, L4285–4292)**:
$\Delta_0(\mathbf{Moment}(\nu)) = \mathbf{Moment}(\delta_0(\nu))$ for every finitely supported
measure $\nu$ on $X_0$. -/
theorem delta0L1_momentOpL1 (p : ℕ) [Fact p.Prime] (ν : X0 p →₀ ℝ) :
    delta0L1 p (momentOpL1 p ν) = momentOpL1 p (smallDelta0Linear p ν) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single G c =>
    simp only [map_smul, momentOpL1_single, smallDelta0Linear_single]
    congr 1
    ext G'
    have hL1_tend : Tendsto (fun k : ℕ ↦ delta0L1 p (probDkTrivialL1 p k G)) atTop
        (𝓝 (delta0L1 p (momentMeasureL1 p G))) :=
      (delta0L1 p).continuous.tendsto _ |>.comp (tendsto_probDkTrivialL1 G)
    have hpt_lhs : Tendsto (fun k : ℕ ↦ (delta0L1 p (probDkTrivialL1 p k G)) G') atTop
        (𝓝 ((delta0L1 p (momentMeasureL1 p G)) G')) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_norm_sub_tendsto_zero.mp hL1_tend) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hlp := lp.norm_apply_le_norm (p := 1) one_ne_zero
        (delta0L1 p (probDkTrivialL1 p k G) - delta0L1 p (momentMeasureL1 p G)) G'
      simpa using hlp
    have hpt_rhs : Tendsto (fun k : ℕ ↦
        ∑ B ∈ icFinsetX0 G, probSmallDelta0 p G B * probDk p (k + 1) ⟨B⟩ G') atTop
        (𝓝 (∑ B ∈ icFinsetX0 G, probSmallDelta0 p G B * momentMeasure p B G')) := by
      have hterm : ∀ B : X0 p, Tendsto
          (fun k : ℕ ↦ probSmallDelta0 p G B * probDk p (k + 1) ⟨B⟩ G') atTop
          (𝓝 (probSmallDelta0 p G B * momentMeasure p B G')) := fun B ↦
        (tendsto_const_nhds (x := probSmallDelta0 p G B)).mul
          ((tendsto_probDk_trivial_pointwise B G').comp (tendsto_add_atTop_nat 1))
      induction (icFinsetX0 G) using Finset.induction_on with
      | empty => simp
      | insert B s hB ih =>
        simpa only [Finset.sum_insert hB] using (hterm B).add ih
    have hseq_eq : ∀ k : ℕ, (delta0L1 p (probDkTrivialL1 p k G)) G' =
        ∑ B ∈ icFinsetX0 G, probSmallDelta0 p G B * probDk p (k + 1) ⟨B⟩ G' := fun k ↦ by
      rw [delta0L1_apply]
      have h1 : (∑' G₁ : X0 p, probDkTrivialL1 p k G G₁ * probDelta0 p G₁ G') =
          ∑' G₁ : X0 p, probDk p k ⟨G⟩ G₁ * probDelta0 p G₁ G' :=
        tsum_congr fun G₁ ↦ by rw [probDkTrivialL1_apply]
      rw [h1, probDelta0_comp_probDk_trivial k G G']
      refine tsum_eq_sum fun B hB ↦ ?_
      rw [mem_icFinsetX0] at hB
      rw [probSmallDelta0_eq_zero_of_not_le hB, zero_mul]
    have hlim_eq : (delta0L1 p (momentMeasureL1 p G)) G' =
        ∑ B ∈ icFinsetX0 G, probSmallDelta0 p G B * momentMeasure p B G' :=
      tendsto_nhds_unique (hpt_lhs.congr hseq_eq) hpt_rhs
    rw [hlim_eq]
    conv_rhs => rw [smallDelta0Finsupp_eq_sum p G, map_sum]
    induction (icFinsetX0 G) using Finset.induction_on with
    | empty => simp
    | insert B s hB ih =>
      rw [Finset.sum_insert hB, Finset.sum_insert hB, lp.coeFn_add, Pi.add_apply, ih,
        map_smul, momentOpL1_single, one_smul, lp.coeFn_smul, Pi.smul_apply,
        momentMeasureL1_apply, smul_eq_mul, add_comm]

/-- **Theorem (`\label{relationfrompresentation}`, in $L^2(X_0, \mu_0)^*$, L4285–4292)**:
$\Delta_0(\mathbf{Moment}(\nu)) = \mathbf{Moment}(\delta_0(\nu))$ for every finitely supported
measure $\nu$ on $X_0$. -/
theorem delta0CLM_momentOpL2 (p : ℕ) [Fact p.Prime] (ν : X0 p →₀ ℝ) :
    delta0CLM p (momentOpL2 p ν) = momentOpL2 p (smallDelta0Linear p ν) := by
  ext G
  have h1 := congrArg (fun x : MeasureL1 (X0 p) ↦ x G) (delta0L1_momentOpL1 p ν)
  have hL : (delta0L1 p (momentOpL1 p ν)) G = (delta0CLM p (momentOpL2 p ν)) G := by
    rw [← dualMeasureL2ToL1CLM_momentOpL2 p ν]
    have hcomp := congrArg (fun f : DualMeasureL2X0 p →L[ℝ] MeasureL1 (X0 p) ↦
      f (momentOpL2 p ν) G) (delta0L1_comp_dualMeasureL2ToL1 p)
    simpa only [ContinuousLinearMap.comp_apply, dualMeasureL2ToL1X0_apply] using hcomp
  have hR : (momentOpL1 p (smallDelta0Linear p ν)) G =
      (momentOpL2 p (smallDelta0Linear p ν)) G := by
    rw [← dualMeasureL2ToL1CLM_momentOpL2 p (smallDelta0Linear p ν), dualMeasureL2ToL1X0_apply]
  rw [← hL, ← hR, h1]

private noncomputable def padicIntLinearMapEquiv (p : ℕ) [Fact p.Prime] (A : Type*)
    [AddCommGroup A] [Module ℤ_[p] A] (_hA : IsAddPGroup p A) : (ℤ_[p] →ₗ[ℤ_[p]] A) ≃ A where
  toFun φ := φ 1
  invFun a :=
    { toFun := fun z ↦ z • a
      map_add' := fun z₁ z₂ ↦ add_smul z₁ z₂ a
      map_smul' := fun c z ↦ by rw [RingHom.id_apply, smul_eq_mul, mul_smul] }
  left_inv φ := LinearMap.ext fun z ↦ by
    change z • φ 1 = φ z
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv a := one_smul ℤ_[p] a

private lemma range_padicIntLinearMap_eq_zmultiples {p : ℕ} [Fact p.Prime] {A : Type*}
    [AddCommGroup A] [Module ℤ_[p] A] (hA : IsAddPGroup p A) (φ : ℤ_[p] →ₗ[ℤ_[p]] A) :
    (LinearMap.range φ).toAddSubgroup = AddSubgroup.zmultiples (φ 1) := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have hz : φ z = z • φ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    obtain ⟨m, hm⟩ := hA (φ 1)
    exact ⟨(z.appr m : ℤ), by rw [hz, padicInt_smul_eq_appr_nsmul z hm, ← natCast_zsmul]⟩
  · rintro ⟨k, rfl⟩
    have h1 : (k : ℤ_[p]) = (k : ℤ_[p]) * 1 := (mul_one _).symm
    exact ⟨(k : ℤ_[p]), by rw [h1, ← smul_eq_mul, map_smul, Int.cast_smul_eq_zsmul]⟩

private lemma isAddPGroup_quot_range {p : ℕ} [Fact p.Prime] (F : X0 p)
    (φ : ℤ_[p] →ₗ[ℤ_[p]] Group0 F) :
    IsAddPGroup p (Group0 F ⧸ LinearMap.range φ) := fun q ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨m, hm⟩ := isAddPGroup_group0 F x
  exact ⟨m, by rw [← Submodule.Quotient.mk_smul, hm, Submodule.Quotient.mk_zero]⟩

private lemma isAddPGroup_quot_zmultiples {p : ℕ} [Fact p.Prime] (F : X0 p) (y : Group0 F) :
    IsAddPGroup p (Group0 F ⧸ AddSubgroup.zmultiples y) := fun q ↦ by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨m, hm⟩ := isAddPGroup_group0 F x
  exact ⟨m, by rw [← QuotientAddGroup.mk_nsmul, hm, QuotientAddGroup.mk_zero]⟩

/-- **Theorem 1.1 (`\label{basis}`, L1077–1082)**:
$\Delta_0(\mathbf{Moment}[F]) = \frac{1}{|F|} \sum_{\varphi \in \mathrm{Hom}(\mathbb{Z}_p, F)}
\mathbf{Moment}[\mathrm{coker}(\varphi)]$. -/
theorem delta0CLM_momentMeasureL2_eq_sum_hom (p : ℕ) [Fact p.Prime] (F : X0 p) :
    delta0CLM p (momentMeasureL2 p F) =
      (Nat.card (Group0 F) : ℝ)⁻¹ •
        ∑' φ : ℤ_[p] →ₗ[ℤ_[p]] Group0 F,
          momentMeasureL2 p
            (classOf0 p (Group0 F ⧸ LinearMap.range φ) fun q ↦ by
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
              obtain ⟨m, hm⟩ := isAddPGroup_group0 F x
              exact ⟨m, by rw [← Submodule.Quotient.mk_smul, hm, Submodule.Quotient.mk_zero]⟩) := by
  classical
  have h1 : delta0CLM p (momentMeasureL2 p F) = momentOpL2 p (smallDelta0Finsupp p F) := by
    simpa only [momentOpL2_single, one_smul, smallDelta0Linear_single] using
      delta0CLM_momentOpL2 p (Finsupp.single F 1)
  rw [h1, smallDelta0Finsupp_eq_sum p F, map_sum]
  simp_rw [map_smul, momentOpL2_single, smul_smul, probSmallDelta0_eq_card_quot_div]
  let eqv := padicIntLinearMapEquiv p (Group0 F) (isAddPGroup_group0 F)
  have hquot_iso : ∀ φ : ℤ_[p] →ₗ[ℤ_[p]] Group0 F,
      Nonempty ((Group0 F ⧸ LinearMap.range φ) ≃+
        (Group0 F ⧸ AddSubgroup.zmultiples (eqv φ))) := fun φ ↦
    ⟨QuotientAddGroup.quotientAddEquivOfEq
      (range_padicIntLinearMap_eq_zmultiples (isAddPGroup_group0 F) φ)⟩
  have hclass_eq : ∀ φ : ℤ_[p] →ₗ[ℤ_[p]] Group0 F,
      classOf0 p (Group0 F ⧸ LinearMap.range φ) (isAddPGroup_quot_range F φ) =
        classOf0 p (Group0 F ⧸ AddSubgroup.zmultiples (eqv φ))
          (isAddPGroup_quot_zmultiples F (eqv φ)) :=
    fun φ ↦ (classOf0_eq_iff p _ (isAddPGroup_quot_range F φ) _
      (isAddPGroup_quot_zmultiples F (eqv φ))).mpr (hquot_iso φ)
  have hsum_eq :
      (∑' φ : ℤ_[p] →ₗ[ℤ_[p]] Group0 F,
        momentMeasureL2 p (classOf0 p (Group0 F ⧸ LinearMap.range φ)
          (isAddPGroup_quot_range F φ))) =
      ∑ y : Group0 F, momentMeasureL2 p
        (classOf0 p (Group0 F ⧸ AddSubgroup.zmultiples y) (isAddPGroup_quot_zmultiples F y)) := by
    have hsum_congr :
        (∑' φ : ℤ_[p] →ₗ[ℤ_[p]] Group0 F,
          momentMeasureL2 p (classOf0 p (Group0 F ⧸ LinearMap.range φ)
            (isAddPGroup_quot_range F φ))) =
        ∑' φ : ℤ_[p] →ₗ[ℤ_[p]] Group0 F,
          momentMeasureL2 p (classOf0 p (Group0 F ⧸ AddSubgroup.zmultiples (eqv φ))
            (isAddPGroup_quot_zmultiples F (eqv φ))) :=
      tsum_congr fun φ ↦ congrArg (momentMeasureL2 p) (hclass_eq φ)
    rw [hsum_congr]
    exact (eqv.tsum_eq fun y ↦ momentMeasureL2 p
      (classOf0 p (Group0 F ⧸ AddSubgroup.zmultiples y)
        (isAddPGroup_quot_zmultiples F y))).trans (tsum_fintype _)
  rw [hsum_eq]
  let f : Group0 F → X0 p := fun y ↦
    classOf0 p (Group0 F ⧸ AddSubgroup.zmultiples y) (isAddPGroup_quot_zmultiples F y)
  have hfib : (∑ y : Group0 F, momentMeasureL2 p (f y)) =
      ∑ B ∈ icFinsetX0 F,
        (Nat.card {y : Group0 F // f y = B} : ℝ) • momentMeasureL2 p B := by
    have himg : ∀ y : Group0 F, f y ∈ icFinsetX0 F := fun y ↦ by
      rw [mem_icFinsetX0, x0_le_iff]
      obtain ⟨eQ⟩ := nonempty_addEquiv_group0_classOf0 p
        (Group0 F ⧸ AddSubgroup.zmultiples y) (isAddPGroup_quot_zmultiples F y)
      exact ⟨eQ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' _),
        eQ.symm.surjective.comp (QuotientAddGroup.mk'_surjective _)⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun y _ ↦ himg y)
      (fun y ↦ momentMeasureL2 p (f y))]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.sum_congr rfl (fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← Fintype.card_subtype,
      Nat.card_eq_fintype_card]
  rw [hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hcard_eq : Nat.card {y : Group0 F // Nonempty ((Group0 F ⧸ AddSubgroup.zmultiples y) ≃+
      Group0 B)} = Nat.card {y : Group0 F // f y = B} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
    rw [← classOf0_group0 B (isAddPGroup_group0 B), classOf0_eq_iff,
      classOf0_group0 B (isAddPGroup_group0 B)]
  rw [hcard_eq, smul_smul, div_eq_inv_mul, mul_one]

end Intertwining

/-! ### 2. Unitriangular Eigenfunctions of $\delta_0$ and $\Delta_0$ -/

section Eigenfunctions

/-- Diagonal eigenvalue $1 / |F|$ of $\delta_0$ and $\Delta_0$ at $F \in X_0$. -/
noncomputable def smallDeltaDiag (p : ℕ) (F : X0 p) : ℝ :=
  (Nat.card (Group0 F) : ℝ)⁻¹

lemma smallDeltaDiag_def (p : ℕ) (F : X0 p) :
    smallDeltaDiag p F = (Nat.card (Group0 F) : ℝ)⁻¹ := by rfl

lemma smallDeltaDiag_pos {p : ℕ} [Fact p.Prime] (F : X0 p) : 0 < smallDeltaDiag p F := by
  rw [smallDeltaDiag_def, inv_pos, natCard_group0 Fact.out F, Nat.cast_pow]
  exact pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

/-- **Lemma (`\label{lem:delistriangular}`, L4347–4350)**: $\delta_0$ is upper-triangular on
`X0 p` with diagonal entry $|F|^{-1}$ and strictly distinct diagonal entries on comparable
groups. -/
theorem smallDelta0Linear_triangular (p : ℕ) [Fact p.Prime] :
    (∀ F B : X0 p, smallDelta0Linear p (Finsupp.single F 1) B ≠ 0 → B ≤ F) ∧
      (∀ F : X0 p, smallDelta0Linear p (Finsupp.single F 1) F = smallDeltaDiag p F) ∧
      (∀ ⦃F' F : X0 p⦄, F' < F → smallDeltaDiag p F' ≠ smallDeltaDiag p F) := by
  refine ⟨fun F B hne ↦ ?_, fun F ↦ ?_, fun F' F hlt heq ↦ ?_⟩
  · rw [smallDelta0Linear_single_apply] at hne
    by_contra hnot
    exact hne (probSmallDelta0_eq_zero_of_not_le hnot)
  · rw [smallDelta0Linear_single_apply, probSmallDelta0_self, smallDeltaDiag_def]
  · have hlt_card : (Nat.card (Group0 F') : ℝ) < (Nat.card (Group0 F) : ℝ) :=
      Nat.cast_lt.mpr (natCard_lt_of_lt hlt)
    have hpos : (0 : ℝ) < (Nat.card (Group0 F') : ℝ) := by
      rw [natCard_group0 Fact.out F', Nat.cast_pow]
      exact pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
    exact (inv_strictAnti₀ hpos hlt_card).ne heq.symm

/-- Canonical unitriangular eigenfunction
$e_F = \mathbf{1}_F + \sum_{F' < F} a_{F'} \mathbf{1}_{F'}$ of $\delta_0$
(`\label{lem:explicitdel}`, L4377–4386). -/
noncomputable def smallDeltaEigen (p : ℕ) [Fact p.Prime] (F : X0 p) : X0 p →₀ ℝ :=
  triangularEigenbasis (icFinsetX0 (p := p)) (fun _ _ ↦ mem_icFinsetX0)
    (smallDelta0Linear p) (smallDeltaDiag p) F

lemma smallDeltaEigen_def (p : ℕ) [Fact p.Prime] (F : X0 p) :
    smallDeltaEigen p F =
      triangularEigenbasis (icFinsetX0 (p := p)) (fun _ _ ↦ mem_icFinsetX0)
        (smallDelta0Linear p) (smallDeltaDiag p) F := by rfl

@[simp, grind =]
theorem smallDeltaEigen_self (p : ℕ) [Fact p.Prime] (F : X0 p) :
    smallDeltaEigen p F F = 1 :=
  triangularEigenbasis_apply_self _ _ _ _ F

theorem smallDeltaEigen_eq_zero_of_not_le (p : ℕ) [Fact p.Prime] {F B : X0 p} (h : ¬ B ≤ F) :
    smallDeltaEigen p F B = 0 :=
  triangularEigenbasis_apply_eq_zero_of_not_le _ _ _ _ h

/-- Unitriangular expansion $e_F = \mathbf{1}_F + \sum_{F' < F} e_F(F') \mathbf{1}_{F'}$
(`\label{lem:explicitdel}` (1)). -/
theorem smallDeltaEigen_expansion (p : ℕ) [Fact p.Prime] (F : X0 p) :
    smallDeltaEigen p F =
      Finsupp.single F 1 +
        ∑ F' ∈ (icFinsetX0 F).erase F, (smallDeltaEigen p F F') • Finsupp.single F' 1 :=
  triangularEigenbasis_eq_single_add_sum_erase _ _ _ _ F

/-- Eigenvalue equation $\delta_0(e_F) = |F|^{-1} e_F$ (`\label{lem:explicitdel}` (2)). -/
theorem smallDelta0Linear_smallDeltaEigen (p : ℕ) [Fact p.Prime] (F : X0 p) :
    smallDelta0Linear p (smallDeltaEigen p F) = (Nat.card (Group0 F) : ℝ)⁻¹ • smallDeltaEigen p F :=
  map_triangularEigenbasis _ (fun _ _ ↦ mem_icFinsetX0) _ _
    (smallDelta0Linear_triangular p).1 (smallDelta0Linear_triangular p).2.1
    (fun _ _ h ↦ (smallDelta0Linear_triangular p).2.2 h) F

/-- The eigenfunctions $e_F$ span all finitely supported measures on $X_0$
(`\label{lem:explicitdel}` (3)). -/
theorem span_range_smallDeltaEigen (p : ℕ) [Fact p.Prime] :
    Submodule.span ℝ (Set.range (smallDeltaEigen p)) = ⊤ :=
  span_range_triangularEigenbasis _ (fun _ _ ↦ mem_icFinsetX0) _ _

/-- Linear independence of the eigenfunctions $e_F$. -/
theorem linearIndependent_smallDeltaEigen (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℝ (smallDeltaEigen p) :=
  linearIndependent_triangularEigenbasis _ (fun _ _ ↦ mem_icFinsetX0) _ _

/-- Explicit iterate expansion $\delta_0^N(\nu) = \sum_{F \in \mathrm{supp}(a)} a_F |F|^{-N} e_F$
for any finitely supported measure $\nu$ (`\label{explicitdel}`, L4413–4424). -/
theorem exists_finsupp_pow_smallDelta0Linear (p : ℕ) [Fact p.Prime] (ν : X0 p →₀ ℝ) :
    ∃ a : X0 p →₀ ℝ, ∀ N : ℕ,
      (smallDelta0Linear p ^ N) ν =
        ∑ F ∈ a.support, (a F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N) • smallDeltaEigen p F :=
  exists_finsupp_pow_eq_sum_triangularEigenbasis _ (fun _ _ ↦ mem_icFinsetX0) _ _
    (smallDelta0Linear_triangular p).1 (smallDelta0Linear_triangular p).2.1
    (fun _ _ h ↦ (smallDelta0Linear_triangular p).2.2 h) ν

/-- Explicit eigenfunction $E_F = \mathbf{Moment}(e_F)$ of $\Delta_0$ in $L^2(X_0, \mu_0)^*$
(`\label{eqn:mo}`, L4446; Lemma L4618). -/
noncomputable def eigenMeasureL2 (p : ℕ) [Fact p.Prime] (F : X0 p) : DualMeasureL2X0 p :=
  momentOpL2 p (smallDeltaEigen p F)

lemma eigenMeasureL2_def (p : ℕ) [Fact p.Prime] (F : X0 p) :
    eigenMeasureL2 p F = momentOpL2 p (smallDeltaEigen p F) := by rfl

/-- **Lemma (`\label{eqn:mo}`, L4441–4447)**: $\Delta_0 E_F = |F|^{-1} E_F$ in
$L^2(X_0, \mu_0)^*$. -/
theorem delta0CLM_eigenMeasureL2 (p : ℕ) [Fact p.Prime] (F : X0 p) :
    delta0CLM p (eigenMeasureL2 p F) =
      (Nat.card (Group0 F) : ℝ)⁻¹ • eigenMeasureL2 p F := by
  rw [eigenMeasureL2_def, delta0CLM_momentOpL2, smallDelta0Linear_smallDeltaEigen, map_smul]

/-- **Corollary (L4459–4469)**:
$E_F = \mathbf{Moment}(F) + \sum_{F' < F} a_{F'} \mathbf{Moment}(F')$. -/
theorem eigenMeasureL2_expansion (p : ℕ) [Fact p.Prime] (F : X0 p) :
    eigenMeasureL2 p F =
      momentMeasureL2 p F +
        ∑ F' ∈ (icFinsetX0 F).erase F, (smallDeltaEigen p F F') • momentMeasureL2 p F' := by
  rw [eigenMeasureL2_def]
  conv_lhs => rw [smallDeltaEigen_expansion p F, map_add, map_sum, momentOpL2_single, one_smul]
  simp_rw [map_smul, momentOpL2_single, one_smul]

/-- Linear independence of the eigenfunctions $E_F$ in $L^2(X_0, \mu_0)^*$ (Corollary L1121). -/
theorem linearIndependent_eigenMeasureL2 (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℝ (eigenMeasureL2 p) := by
  rw [linearIndependent_iff]
  intro l hl
  have h1 : Finsupp.linearCombination ℝ (momentMeasureL2 p)
      (Finsupp.linearCombination ℝ (smallDeltaEigen p) l) = 0 := by
    rw [← momentOpL2_def, Finsupp.linearCombination_apply, map_finsuppSum]
    simpa only [Finsupp.linearCombination_apply, map_smul, eigenMeasureL2_def] using hl
  have h2 : Finsupp.linearCombination ℝ (smallDeltaEigen p) l = 0 :=
    (linearIndependent_iff.mp (linearIndependent_momentMeasureL2 p)) _ h1
  exact (linearIndependent_iff.mp (linearIndependent_smallDeltaEigen p)) l h2

/-- Principal lower-set moment span $V^{\le G} = \mathrm{span}\{\mathbf{Moment}(F) \mid F \le G\}$
(Definition L4539). -/
noncomputable def momentSpanLe (p : ℕ) [Fact p.Prime] (G : X0 p) :
    Submodule ℝ (DualMeasureL2X0 p) :=
  Submodule.span ℝ (momentMeasureL2 p '' {F | F ≤ G})

/-- Strict lower-set moment span $V^{< G} = \mathrm{span}\{\mathbf{Moment}(F) \mid F < G\}$
(Definition L4544). -/
noncomputable def momentSpanLt (p : ℕ) [Fact p.Prime] (G : X0 p) :
    Submodule ℝ (DualMeasureL2X0 p) :=
  Submodule.span ℝ (momentMeasureL2 p '' {F | F < G})

lemma momentSpanLe_def (p : ℕ) [Fact p.Prime] (G : X0 p) :
    momentSpanLe p G = Submodule.span ℝ (momentMeasureL2 p '' {F | F ≤ G}) := by rfl

lemma momentSpanLt_def (p : ℕ) [Fact p.Prime] (G : X0 p) :
    momentSpanLt p G = Submodule.span ℝ (momentMeasureL2 p '' {F | F < G}) := by rfl

/-- **Sublemma (`\label{lem:span}`, L4561–4565)**: $V^{\le G}$ is spanned by $\{E_F \mid F \le G\}$.
-/
theorem momentSpanLe_eq_span_eigen (p : ℕ) [Fact p.Prime] (G : X0 p) :
    momentSpanLe p G = Submodule.span ℝ (eigenMeasureL2 p '' {F | F ≤ G}) := by
  have h := span_map_triangularEigenbasis_ic_eq (icFinsetX0 (p := p))
    (fun _ _ ↦ mem_icFinsetX0) (smallDelta0Linear p) (smallDeltaDiag p) (momentOpL2 p) G
  simpa only [momentSpanLe_def, eigenMeasureL2_def, smallDeltaEigen_def, momentOpL2_single,
    one_smul] using h.symm

/-- **Sublemma (`\label{lem:span}`, L4561–4565)**: $V^{< G}$ is spanned by $\{E_F \mid F < G\}$.
-/
theorem momentSpanLt_eq_span_eigen (p : ℕ) [Fact p.Prime] (G : X0 p) :
    momentSpanLt p G = Submodule.span ℝ (eigenMeasureL2 p '' {F | F < G}) := by
  have h := span_map_triangularEigenbasis_io_eq (icFinsetX0 (p := p))
    (fun _ _ ↦ mem_icFinsetX0) (smallDelta0Linear p) (smallDeltaDiag p) (momentOpL2 p) G
  simpa only [momentSpanLt_def, eigenMeasureL2_def, smallDeltaEigen_def, momentOpL2_single,
    one_smul] using h.symm

/-- Every moment measure $\mathbf{Moment}(F)$ lies in $\mathrm{span}\{E_{F'} \mid F' \le F\}$
(Corollary L4464–4468). -/
theorem momentMeasureL2_mem_span_eigen_ic (p : ℕ) [Fact p.Prime] (F : X0 p) :
    momentMeasureL2 p F ∈ Submodule.span ℝ (eigenMeasureL2 p '' {F' | F' ≤ F}) := by
  rw [← momentSpanLe_eq_span_eigen, momentSpanLe_def]
  exact Submodule.subset_span ⟨F, show F ≤ F from le_rfl, rfl⟩

/-- Global span equality $\mathrm{span}\{E_F \mid F \in X_0\} = \mathrm{span}\{\mathbf{Moment}(F)
\mid F \in X_0\}$. -/
theorem span_range_eigenMeasureL2_eq (p : ℕ) [Fact p.Prime] :
    Submodule.span ℝ (Set.range (eigenMeasureL2 p)) =
      Submodule.span ℝ (Set.range (momentMeasureL2 p)) := by
  have hfn1 : eigenMeasureL2 p = ⇑(momentOpL2 p) ∘ smallDeltaEigen p :=
    funext (eigenMeasureL2_def p)
  have hfn2 : momentMeasureL2 p = ⇑(momentOpL2 p) ∘ fun F : X0 p ↦ Finsupp.single F (1 : ℝ) :=
    funext fun F ↦ by rw [Function.comp_apply, momentOpL2_single, one_smul]
  rw [hfn1, hfn2, Set.range_comp, Set.range_comp, ← LinearMap.map_span, ← LinearMap.map_span,
    span_range_smallDeltaEigen]
  congr 1
  symm
  rw [eq_top_iff]
  intro ν _
  have hν : ν = ∑ F ∈ ν.support, ν F • Finsupp.single F 1 := by
    simpa [Finsupp.sum] using (Finsupp.sum_single ν).symm
  rw [hν]
  exact Submodule.sum_mem _ fun F _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)

/-- If $F < G$ in `X0 p`, then $\langle E_G, E_F \rangle = 0$. -/
theorem inner_eigenMeasureL2_eq_zero_of_lt (p : ℕ) [Fact p.Prime] {F G : X0 p} (hFG : F < G) :
    ⟪eigenMeasureL2 p G, eigenMeasureL2 p F⟫_ℝ = 0 := by
  have hsa : ⟪delta0CLM p (eigenMeasureL2 p G), eigenMeasureL2 p F⟫_ℝ =
      ⟪eigenMeasureL2 p G, delta0CLM p (eigenMeasureL2 p F)⟫_ℝ :=
    (isSelfAdjoint_delta0CLM p).isSymmetric.apply_clm _ _
  rw [delta0CLM_eigenMeasureL2, delta0CLM_eigenMeasureL2, real_inner_smul_left,
    real_inner_smul_right] at hsa
  have hne : (Nat.card (Group0 F) : ℝ)⁻¹ ≠ (Nat.card (Group0 G) : ℝ)⁻¹ :=
    (smallDelta0Linear_triangular p).2.2 hFG
  by_contra hinner
  exact hne (mul_right_cancel₀ hinner hsa.symm)

/-- **Lemma (`\label{lem:generator}`, L4552–4555)**: $E_G$ generates the orthogonal complement of
$V^{< G}$ in $V^{\le G}$. -/
theorem mem_momentSpanLe_ortho_momentSpanLt_iff (p : ℕ) [Fact p.Prime] (G : X0 p)
    {u : DualMeasureL2X0 p} (hu : u ∈ momentSpanLe p G) :
    (∀ w ∈ momentSpanLt p G, ⟪u, w⟫_ℝ = 0) ↔
      u ∈ Submodule.span ℝ ({eigenMeasureL2 p G} : Set (DualMeasureL2X0 p)) := by
  rw [momentSpanLe_eq_span_eigen] at hu
  rw [momentSpanLt_eq_span_eigen]
  refine mem_span_singleton_of_mem_span_ic_of_ortho_io (fun w hw ↦ ?_) hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
  rintro _ ⟨F, hFG, rfl⟩
  exact inner_eigenMeasureL2_eq_zero_of_lt p hFG

end Eigenfunctions

/-! ### 3. Leading-Term Asymptotics and $\mathcal{H}_\lambda$ Norm Bounds -/

section LeadingTermAndHilbertSubspaces

/-- **Theorem (`\label{thm:leadingtermone:mainbody}`, L4672–4682)**:
For any finitely supported measure $\nu$ on $X_0$, there exist $T \in \mathbb{N}$ ($0 < T$),
finitely many $F_i \in X_0$ with $|F_i| = T$, and coefficients $a_{F_i} \in \mathbb{R}$ (nonzero
whenever $\nu \neq 0$) such that $T^N \Delta_0^N \nu \to \sum_i a_{F_i} E_{F_i}$ in
$L^2(X_0, \mu_0)^*$ as $N \to \infty$, i.e.,
$\Delta_0^N \nu = T^{-N} \sum_i a_{F_i} E_{F_i} + o(T^{-N})$. -/
theorem leading_term_pow_delta0CLM (p : ℕ) [Fact p.Prime] (ν : X0 p →₀ ℝ) :
    ∃ (T : ℕ) (S : Finset (X0 p)) (a : X0 p → ℝ),
      0 < T ∧
      (∀ F ∈ S, Nat.card (Group0 F) = T) ∧
      (ν ≠ 0 → S.Nonempty ∧ ∀ F ∈ S, a F ≠ 0) ∧
      Tendsto
        (fun N : ℕ ↦
          (T : ℝ) ^ N •
            ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν))
        atTop (𝓝 (∑ F ∈ S, a F • eigenMeasureL2 p F)) ∧
      Tendsto
        (fun N : ℕ ↦
          (T : ℝ) ^ N *
            ‖((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν) -
              ((T : ℝ)⁻¹) ^ N • ∑ F ∈ S, a F • eigenMeasureL2 p F‖)
        atTop (𝓝 0) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc⟩ := exists_finsupp_pow_smallDelta0Linear p ν
  have hcard_pos : ∀ F : X0 p, 0 < Nat.card (Group0 F) := fun F ↦ by
    rw [natCard_group0 hp F]; exact pow_pos hp.pos _
  by_cases hν : ν = 0
  · subst hν
    refine ⟨1, ∅, fun _ ↦ 0, one_pos, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun h ↦ absurd rfl h, by simp, by simp⟩
  · have hc_ne : c ≠ 0 := by
      rintro rfl
      have h0 := hc 0
      simp only [pow_zero, one_apply_eq_self, Finsupp.support_zero, Finset.sum_empty] at h0
      exact hν h0
    have hsupp_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
    obtain ⟨F₀, hF₀_mem, hF₀_min⟩ :=
      c.support.exists_min_image (fun F ↦ Nat.card (Group0 F)) hsupp_ne
    let T : ℕ := Nat.card (Group0 F₀)
    have hT_pos : 0 < T := hcard_pos F₀
    have hT_real_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    let S : Finset (X0 p) := c.support.filter fun F ↦ Nat.card (Group0 F) = T
    have hS_ne : S.Nonempty := ⟨F₀, Finset.mem_filter.mpr ⟨hF₀_mem, rfl⟩⟩
    have hS_card : ∀ F ∈ S, Nat.card (Group0 F) = T := fun F hF ↦ (Finset.mem_filter.mp hF).2
    have hS_coeff : ∀ F ∈ S, c F ≠ 0 := fun F hF ↦
      Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hF).1
    have hterm_lim : ∀ F ∈ c.support,
        Tendsto
          (fun N : ℕ ↦
            ((T : ℝ) ^ N * (c F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N)) •
              trivLiftL2 p N (smallDeltaEigen p F))
          atTop (𝓝 (if Nat.card (Group0 F) = T then c F • eigenMeasureL2 p F else 0)) := by
      intro F hF
      have hF_pos : (0 : ℝ) < (Nat.card (Group0 F) : ℝ) := Nat.cast_pos.mpr (hcard_pos F)
      have hscale : ∀ N : ℕ,
          (T : ℝ) ^ N * (c F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N) =
            c F * ((T : ℝ) / (Nat.card (Group0 F) : ℝ)) ^ N := fun N ↦ by
        rw [div_pow]; ring
      simp_rw [hscale]
      split_ifs with hFT
      · have hratio : (T : ℝ) / (Nat.card (Group0 F) : ℝ) = 1 := by
          rw [hFT, div_self hT_real_pos.ne']
        simp_rw [hratio, one_pow, mul_one]
        exact (tendsto_const_nhds (x := c F)).smul (tendsto_trivLiftL2 p (smallDeltaEigen p F))
      · have hle_nat : T ≤ Nat.card (Group0 F) := hF₀_min F hF
        have hlt_nat : T < Nat.card (Group0 F) := lt_of_le_of_ne hle_nat (Ne.symm hFT)
        have hlt_real : (T : ℝ) / (Nat.card (Group0 F) : ℝ) < 1 :=
          (div_lt_one hF_pos).mpr (Nat.cast_lt.mpr hlt_nat)
        have hpow_lim : Tendsto (fun N : ℕ ↦ ((T : ℝ) / (Nat.card (Group0 F) : ℝ)) ^ N)
            atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hT_real_pos.le hF_pos.le) hlt_real
        have hcoeff_lim : Tendsto
            (fun N : ℕ ↦ c F * ((T : ℝ) / (Nat.card (Group0 F) : ℝ)) ^ N) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x := c F)).mul hpow_lim
        simpa only [zero_smul] using hcoeff_lim.smul (tendsto_trivLiftL2 p (smallDeltaEigen p F))
    have hsum_finset : ∀ s : Finset (X0 p),
        (∀ F ∈ s, Tendsto
          (fun N : ℕ ↦
            ((T : ℝ) ^ N * (c F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N)) •
              trivLiftL2 p N (smallDeltaEigen p F))
          atTop (𝓝 (if Nat.card (Group0 F) = T then c F • eigenMeasureL2 p F else 0))) →
        Tendsto
          (fun N : ℕ ↦
            ∑ F ∈ s,
              ((T : ℝ) ^ N * (c F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N)) •
                trivLiftL2 p N (smallDeltaEigen p F))
          atTop
          (𝓝 (∑ F ∈ s,
            if Nat.card (Group0 F) = T then c F • eigenMeasureL2 p F else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert F s hF ih =>
        intro hs
        have ih' := ih fun G hG ↦ hs G (Finset.mem_insert_of_mem hG)
        simpa only [Finset.sum_insert hF] using
          (hs F (Finset.mem_insert_self F s)).add ih'
    have hsum_lim := hsum_finset c.support hterm_lim
    have hsum_eq_S :
        (∑ F ∈ c.support,
          if Nat.card (Group0 F) = T then c F • eigenMeasureL2 p F else 0) =
        ∑ F ∈ S, c F • eigenMeasureL2 p F := by
      rw [← Finset.sum_filter]
    have hseq_eq : ∀ N : ℕ,
        (T : ℝ) ^ N •
          ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν) =
        ∑ F ∈ c.support,
          ((T : ℝ) ^ N * (c F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N)) •
            trivLiftL2 p N (smallDeltaEigen p F) := fun N ↦ by
      rw [pow_delta0CLM_finsupp p N ν, hc N, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [map_smul, smul_smul]
    have htend : Tendsto
        (fun N : ℕ ↦
          (T : ℝ) ^ N •
            ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν))
        atTop (𝓝 (∑ F ∈ S, c F • eigenMeasureL2 p F)) :=
      (hsum_eq_S ▸ hsum_lim).congr fun N ↦ (hseq_eq N).symm
    refine ⟨T, S, c, hT_pos, hS_card, fun _ ↦ ⟨hS_ne, hS_coeff⟩, htend, ?_⟩
    have hnorm : Tendsto
        (fun N : ℕ ↦
          ‖(T : ℝ) ^ N •
              ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν) -
            ∑ F ∈ S, c F • eigenMeasureL2 p F‖)
        atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend
    refine hnorm.congr fun N ↦ ?_
    have hpow_ne : (T : ℝ) ^ N ≠ 0 := pow_ne_zero N hT_real_pos.ne'
    have hvec : (T : ℝ) ^ N •
        (((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν) -
          ((T : ℝ)⁻¹) ^ N • ∑ F ∈ S, c F • eigenMeasureL2 p F) =
        (T : ℝ) ^ N •
          ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν) -
        ∑ F ∈ S, c F • eigenMeasureL2 p F := by
      rw [smul_sub, smul_smul, ← mul_pow, mul_inv_cancel₀ hT_real_pos.ne', one_pow, one_smul]
    rw [← hvec, norm_smul, Real.norm_of_nonneg (pow_nonneg hT_real_pos.le N)]

/-- **Remark (`\label{eqn:orthogonality}`, L4725–4743)**: For any nonzero finitely supported measure
$\nu$, the leading-term eigenfunction sum $v = \sum_{F \in S} a_F E_F$ satisfies
$\langle v, \nu \rangle = \|v\|^2 > 0$ (hence $\langle v, \nu \rangle \neq 0$). -/
theorem inner_leading_term_pos_of_ne_zero (p : ℕ) [Fact p.Prime] {ν : X0 p →₀ ℝ} (_hν : ν ≠ 0)
    {T : ℕ} {S : Finset (X0 p)} {a : X0 p → ℝ}
    (hS_ne : S.Nonempty) (ha : ∀ F ∈ S, a F ≠ 0)
    (hS_card : ∀ F ∈ S, Nat.card (Group0 F) = T)
    (htend : Tendsto
      (fun N : ℕ ↦
        (T : ℝ) ^ N •
          ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν))
      atTop (𝓝 (∑ F ∈ S, a F • eigenMeasureL2 p F))) :
    0 < ⟪∑ F ∈ S, a F • eigenMeasureL2 p F,
      finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν⟫_ℝ := by
  classical
  let v : DualMeasureL2X0 p := ∑ F ∈ S, a F • eigenMeasureL2 p F
  let νL2 : DualMeasureL2X0 p := finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν
  have hv_ne : v ≠ 0 := by
    intro hv0
    let l : X0 p →₀ ℝ := ∑ F ∈ S, Finsupp.single F (a F)
    have hl_sum : Finsupp.linearCombination ℝ (eigenMeasureL2 p) l = v := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun F _ ↦ Finsupp.linearCombination_single _ _ _
    have hl0 : l = 0 := (linearIndependent_iff.mp (linearIndependent_eigenMeasureL2 p)) l
      (hl_sum.trans hv0)
    obtain ⟨F, hFS⟩ := hS_ne
    have hF0 : l F = 0 := congr_fun (congrArg DFunLike.coe hl0) F
    have hlF : l F = a F := by
      have hsum : (∑ G ∈ S, Finsupp.single G (a G)) F =
          ∑ G ∈ S, (Finsupp.single G (a G)) F :=
        map_sum (Finsupp.lapply (R := ℝ) F) _ _
      rw [show l = ∑ G ∈ S, Finsupp.single G (a G) from rfl, hsum,
        Finset.sum_eq_single F (fun G _ hGF ↦ Finsupp.single_eq_of_ne hGF.symm)
          (fun hnot ↦ absurd hFS hnot), Finsupp.single_eq_same]
    exact ha F hFS (hlF ▸ hF0)
  have hv_inner :
      Tendsto (fun N : ℕ ↦ ⟪v, (T : ℝ) ^ N • ((delta0CLM p) ^ N) νL2⟫_ℝ) atTop (𝓝 ⟪v, v⟫_ℝ) :=
    (tendsto_const_nhds (x := v)).inner htend
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    obtain ⟨F, hFS⟩ := hS_ne
    rw [← hS_card F hFS, natCard_group0 Fact.out F, Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hpow_v : ∀ N : ℕ, ((delta0CLM p) ^ N) v = ((T : ℝ)⁻¹) ^ N • v := fun N ↦ by
    induction N with
    | zero => simp [one_apply_eq_self]
    | succ N ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      have hdv : delta0CLM p v = (T : ℝ)⁻¹ • v := by
        rw [show v = ∑ F ∈ S, a F • eigenMeasureL2 p F from rfl, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun F hFS ↦ ?_
        rw [map_smul, delta0CLM_eigenMeasureL2, hS_card F hFS, smul_smul, mul_comm (a F),
          ← smul_smul]
      rw [hdv, smul_smul, pow_succ]
  have hconst : ∀ N : ℕ, ⟪v, (T : ℝ) ^ N • ((delta0CLM p) ^ N) νL2⟫_ℝ = ⟪v, νL2⟫_ℝ := fun N ↦ by
    rw [real_inner_smul_right, ← ((isSelfAdjoint_delta0CLM p).pow N).isSymmetric.apply_clm v νL2,
      hpow_v N, real_inner_smul_left, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hT_pos.ne', one_pow, one_mul]
  have heq : ⟪v, νL2⟫_ℝ = ⟪v, v⟫_ℝ :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun N ↦ (hconst N).symm) hv_inner
  rw [heq]
  exact real_inner_self_pos.mpr hv_ne

/-- Orthogonal complement $\mathcal{H}_\lambda = \{E_F \mid |F| \le \lambda\}^\perp$ in
$L^2(X_0, \mu_0)^*$ (Definition L4751). -/
noncomputable def hilbertSubspaceLe (p : ℕ) [Fact p.Prime] (lam : ℝ) :
    Submodule ℝ (DualMeasureL2X0 p) :=
  (Submodule.span ℝ {x | ∃ F : X0 p, (Nat.card (Group0 F) : ℝ) ≤ lam ∧ x = eigenMeasureL2 p F})ᗮ

lemma hilbertSubspaceLe_def (p : ℕ) [Fact p.Prime] (lam : ℝ) :
    hilbertSubspaceLe p lam =
      (Submodule.span ℝ
        {x | ∃ F : X0 p, (Nat.card (Group0 F) : ℝ) ≤ lam ∧ x = eigenMeasureL2 p F})ᗮ := by
  rfl

theorem isClosed_hilbertSubspaceLe (p : ℕ) [Fact p.Prime] (lam : ℝ) :
    IsClosed (hilbertSubspaceLe p lam : Set (DualMeasureL2X0 p)) :=
  Submodule.isClosed_orthogonal _

theorem delta0CLM_mem_hilbertSubspaceLe (p : ℕ) [Fact p.Prime] (lam : ℝ)
    {w : DualMeasureL2X0 p} (hw : w ∈ hilbertSubspaceLe p lam) :
    delta0CLM p w ∈ hilbertSubspaceLe p lam := by
  rw [hilbertSubspaceLe_def, Submodule.mem_orthogonal] at hw ⊢
  intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, zero_add])
    (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨F, hFle, rfl⟩
  rw [← (isSelfAdjoint_delta0CLM p).isSymmetric.apply_clm, delta0CLM_eigenMeasureL2,
    real_inner_smul_left, hw _ (Submodule.subset_span ⟨F, hFle, rfl⟩), mul_zero]

private theorem finite_card_le_x0 (p : ℕ) [Fact p.Prime] (lam : ℝ) :
    Set.Finite {F : X0 p | (Nat.card (Group0 F) : ℝ) ≤ lam} := by
  have hp : p.Prime := Fact.out
  let N : ℕ := Nat.floor (max lam 0)
  let emb : (Σ k : Fin (N + 1), k.val.Partition) → X0 p := fun s ↦ ⟨⟨s.1.val, s.2⟩⟩
  refine (Set.finite_range emb).subset fun F hF ↦ ?_
  have hpow_le : ((p ^ F.part.1 : ℕ) : ℝ) ≤ lam := by
    simpa only [Set.mem_ofPred_eq, natCard_group0 hp F] using hF
  have hn_le_pow : F.part.1 ≤ p ^ F.part.1 := Nat.lt_pow_self hp.one_lt (n := F.part.1) |>.le
  have hreal_le : (F.part.1 : ℝ) ≤ max lam 0 :=
    (Nat.cast_le.mpr hn_le_pow).trans (hpow_le.trans (le_max_left lam 0))
  have hlt : F.part.1 < N + 1 :=
    Nat.lt_succ_of_le ((Nat.le_floor_iff (le_max_right lam 0)).mpr hreal_le)
  exact ⟨⟨⟨F.part.1, hlt⟩, F.part.2⟩, rfl⟩

private instance instFiniteQuotHilbertSubspaceLe (p : ℕ) [Fact p.Prime] (lam : ℝ) :
    Module.Finite ℝ (DualMeasureL2X0 p ⧸ hilbertSubspaceLe p lam) := by
  let S₀ : Set (DualMeasureL2X0 p) :=
    {x | ∃ F : X0 p, (Nat.card (Group0 F) : ℝ) ≤ lam ∧ x = eigenMeasureL2 p F}
  have hS₀_fin : S₀.Finite :=
    (finite_card_le_x0 p lam).image (eigenMeasureL2 p) |>.subset
      (by rintro _ ⟨F, hFle, rfl⟩; exact ⟨F, hFle, rfl⟩)
  let W₀ : Submodule ℝ (DualMeasureL2X0 p) := Submodule.span ℝ S₀
  have hW₀_fin : Module.Finite ℝ W₀ := Module.Finite.span_of_finite ℝ hS₀_fin
  have hW₀_closed : IsClosed (W₀ : Set (DualMeasureL2X0 p)) :=
    W₀.isClosed_of_finiteDimensional
  have : CompleteSpace W₀ := hW₀_closed.completeSpace_coe
  have hW₀_ortho : W₀ᗮᗮ = W₀ := Submodule.orthogonal_orthogonal W₀
  have heqv : (DualMeasureL2X0 p ⧸ W₀ᗮ) ≃ₗ[ℝ] W₀ :=
    W₀.orthogonal.quotientEquivOrthogonal.toLinearEquiv.trans
      (LinearEquiv.ofEq W₀ᗮᗮ W₀ hW₀_ortho)
  exact Module.Finite.equiv heqv.symm

/-- **Lemma (`\label{lem:lambdanorm}`, L4763–4786)**:
For every $\lambda > 0$, the restriction of $\Delta_0$ to $\mathcal{H}_\lambda$ has operator norm
at most $\lambda^{-1}$. -/
theorem norm_restrict_delta0CLM_hilbertSubspaceLe (p : ℕ) [Fact p.Prime]
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ w ∈ hilbertSubspaceLe p lam, ‖delta0CLM p w‖ ≤ lam⁻¹ * ‖w‖) ∧
      ‖(delta0CLM p).restrict (fun _ hw ↦ delta0CLM_mem_hilbertSubspaceLe p lam hw)‖ ≤ lam⁻¹ := by
  let Hlam := hilbertSubspaceLe p lam
  let D : Set Hlam := {w : Hlam | (w : DualMeasureL2X0 p) ∈
    Set.range (SimpleGraph.finsuppToWeightedL2 (fun G ↦ (Real.sqrt (mu0 p G))⁻¹)
      (fun G ↦ inv_pos.mpr (Real.sqrt_pos.mpr (mu0_pos G))))}
  have hD_dense : Dense D :=
    dense_subtype_finsupp_of_isClosed_finite_codim
      (fun G ↦ (Real.sqrt (mu0 p G))⁻¹)
      (fun G ↦ inv_pos.mpr (Real.sqrt_pos.mpr (mu0_pos G)))
      Hlam (isClosed_hilbertSubspaceLe p lam)
  refine norm_restrict_le_inv_of_isSelfAdjoint_tendsto (delta0CLM p) (isSelfAdjoint_delta0CLM p)
    Hlam (isClosed_hilbertSubspaceLe p lam) (fun _ hw ↦ delta0CLM_mem_hilbertSubspaceLe p lam hw)
    hlam hD_dense fun w hw ↦ ?_
  rcases hw with ⟨ν, hν⟩
  have hw_eq : (w : DualMeasureL2X0 p) = finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν :=
    hν.symm
  by_cases hν0 : ν = 0
  · subst hν0
    have hw0 : (w : DualMeasureL2X0 p) = 0 := by rw [hw_eq, map_zero]
    simp [hw0]
  · obtain ⟨T, S, a, hT_pos, hS_card, hS_ne_a, htend, _⟩ := leading_term_pow_delta0CLM p ν
    obtain ⟨hS_ne, ha⟩ := hS_ne_a hν0
    have hinner_pos := inner_leading_term_pos_of_ne_zero p hν0 hS_ne ha hS_card htend
    have hT_gt : lam < (T : ℝ) := by
      by_contra! hT_le
      have hv_in : (∑ F ∈ S, a F • eigenMeasureL2 p F) ∈
          Submodule.span ℝ {x : DualMeasureL2X0 p |
            ∃ F : X0 p, (Nat.card (Group0 F) : ℝ) ≤ lam ∧ x = eigenMeasureL2 p F} := by
        refine Submodule.sum_mem _ fun F hFS ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨F, ?_, rfl⟩
        rw [hS_card F hFS]
        exact hT_le
      have h0 : ⟪∑ F ∈ S, a F • eigenMeasureL2 p F, (w : DualMeasureL2X0 p)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp w.2 _ hv_in
      rw [hw_eq] at h0
      linarith
    have hT_real_pos : (0 : ℝ) < (T : ℝ) := hlam.trans hT_gt
    have hratio_lt : lam / (T : ℝ) < 1 := (div_lt_one hT_real_pos).mpr hT_gt
    have hpow_lim : Tendsto (fun N : ℕ ↦ (lam / (T : ℝ)) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlam.le hT_real_pos.le) hratio_lt
    have hprod := hpow_lim.smul htend
    rw [zero_smul] at hprod
    refine hprod.congr fun N ↦ ?_
    rw [hw_eq, smul_smul, ← mul_pow, div_mul_cancel₀ _ hT_real_pos.ne']

/-- The intersection $\mathcal{H}_\infty = \bigcap_{\lambda > 0} \mathcal{H}_\lambda$ in
$L^2(X_0, \mu_0)^*$ (Definition L4791). -/
noncomputable def hilbertSubspaceInf (p : ℕ) [Fact p.Prime] :
    Submodule ℝ (DualMeasureL2X0 p) :=
  ⨅ n : ℕ, hilbertSubspaceLe p (n + 1 : ℝ)

lemma hilbertSubspaceInf_def (p : ℕ) [Fact p.Prime] :
    hilbertSubspaceInf p = ⨅ n : ℕ, hilbertSubspaceLe p (n + 1 : ℝ) := by rfl

/-- Characterization of membership in `hilbertSubspaceInf p` across all real $\lambda > 0$. -/
theorem mem_hilbertSubspaceInf_iff_forall_pos (p : ℕ) [Fact p.Prime]
    {w : DualMeasureL2X0 p} :
    w ∈ hilbertSubspaceInf p ↔ ∀ lam : ℝ, 0 < lam → w ∈ hilbertSubspaceLe p lam := by
  rw [hilbertSubspaceInf_def, Submodule.mem_iInf]
  refine ⟨fun h lam _ ↦ ?_, fun h n ↦ h (n + 1 : ℝ) (by positivity)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt lam
  have hle : hilbertSubspaceLe p (n + 1 : ℝ) ≤ hilbertSubspaceLe p lam := by
    refine Submodule.orthogonal_le (Submodule.span_mono ?_)
    rintro _ ⟨F, hFle, rfl⟩
    exact ⟨F, hFle.trans (hn.le.trans (by linarith)), rfl⟩
  exact hle (h n)

/-- **Theorem (`\label{thm:secondmainprothm}`, Second Main Theorem, preliminary version,
L4802–4832)**: $\mathcal{H}_\infty = \ker(\Delta_0)$ in $L^2(X_0, \mu_0)^*$. -/
theorem hilbertSubspaceInf_eq_ker_delta0CLM (p : ℕ) [Fact p.Prime] :
    hilbertSubspaceInf p =
      LinearMap.ker (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) := by
  ext w
  rw [mem_hilbertSubspaceInf_iff_forall_pos, LinearMap.mem_ker]
  constructor
  · intro hw
    have hnorm : ∀ n : ℕ, ‖delta0CLM p w‖ ≤ ((n + 1 : ℝ))⁻¹ * ‖w‖ := fun n ↦
      (norm_restrict_delta0CLM_hilbertSubspaceLe p (by positivity : (0 : ℝ) < (n + 1 : ℝ))).1
        w (hw (n + 1 : ℝ) (by positivity))
    have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * ‖w‖) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) |>.mul_const ‖w‖
    have hle0 : ‖delta0CLM p w‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall hnorm)
    exact norm_le_zero_iff.mp hle0
  · intro hw lam _
    change delta0CLM p w = 0 at hw
    rw [hilbertSubspaceLe_def, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, zero_add])
      (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨F, _, rfl⟩
    have hcard_ne : (Nat.card (Group0 F) : ℝ) ≠ 0 := by
      rw [natCard_group0 Fact.out F, Nat.cast_pow]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have h0 : (Nat.card (Group0 F) : ℝ)⁻¹ * ⟪eigenMeasureL2 p F, w⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, ← delta0CLM_eigenMeasureL2,
        (isSelfAdjoint_delta0CLM p).isSymmetric.apply_clm, hw, inner_zero_right]
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hcard_ne)

/-- The orthogonal complement of $\mathrm{span}\{E_F \mid F \in X_0\}$ equals
$\ker(\Delta_0)$ in $L^2(X_0, \mu_0)^*$. -/
theorem orthogonal_span_eigenMeasureL2_eq_ker_delta0CLM (p : ℕ) [Fact p.Prime] :
    (Submodule.span ℝ (Set.range (eigenMeasureL2 p)))ᗮ =
      LinearMap.ker (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) := by
  rw [← hilbertSubspaceInf_eq_ker_delta0CLM]
  ext w
  rw [mem_hilbertSubspaceInf_iff_forall_pos]
  constructor
  · intro hw lam _
    rw [hilbertSubspaceLe_def, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, zero_add])
      (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨F, _, rfl⟩
    exact (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨F, rfl⟩)
  · intro hw
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, zero_add])
      (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨F, rfl⟩
    have hpos : (0 : ℝ) < max (Nat.card (Group0 F) : ℝ) 1 := by positivity
    exact (Submodule.mem_orthogonal _ _).mp (hw _ hpos) _
      (Submodule.subset_span ⟨F, le_max_left _ _, rfl⟩)

end LeadingTermAndHilbertSubspaces

end Papers.arxiv_2408_06492
