module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks A. Butler, Philip E. Paré,
   "Resilience to Non-Compliance in Coupled Cooperating Systems", arXiv:2410.16280,
   https://arxiv.org/abs/2410.16280v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16280.CapabilityOptimization
public import Papers.arxiv_2410_16280.EpidemicNetwork

/-!
# Resilience to Neighbor Non-Compliance, Tightness, SIS Bridge, and Errata Witnesses

This module formalizes minimum requested neighbor assistance, neighbor and neighborhood compliance
metrics, exact self-capability reserve bounds, resilience to incoming-neighborhood non-compliance
with sharpness, the exact bridge between the general box resilience boundary and the networked SIS
epidemic threshold, tolerance monotonicity, 3-node SIS intended-domain non-vacuity, and concrete
counterexamples under standard Lean axioms for coupled control-affine systems.

## Mathematical overview

1. **Minimum requested assistance and neighbor compliance**: for an incoming neighbor
   $j \in \mathcal{N}_i^+$ and safety commitment $\bar{c}_{ij}$, `minAssistanceSet` models
   $U_j^m(\mathbf{x}_i) = \{u_j \in \overline{\mathcal{U}}_j :
   \langle a_{ij}(\mathbf{x}_i), u_j \rangle_{\mathbb{R}} + \bar{c}_{ij} = 0\}$. We formalize both
   the literal deficiency subtraction `paperNeighborCompliance` / `paperNeighborhoodCompliance` and
   the signed assistance excess `signedNeighborCompliance` / `signedNeighborhoodCompliance`, prove
   exact negation duality and representative independence across $U_j^m(\mathbf{x}_i)$, and define
   `IsNeighborUnderCompliant` and `IsNeighborhoodUnderCompliant`.
2. **Exact capability reserve, repaired resilience theorem, and tightness**: we formalize both the
   literal expression `paperErrorTolerance` and the exact capability difference `capabilityReserve`,
   prove the identity `nodeCapability_linear_sub_eq_capabilityReserve`, establish nonnegativity when
   keeping $\eta_i$ fixed and raising $\kappa_i$ to $\nu_i^* - \eta_i$ under $\psi_i^1 \ge 0$
   (`capabilityReserve_eq_quadGap_add_psi1`, `capabilityReserve_nonneg_of_psi1_nonneg`), prove
   `resilience_to_neighbor_noncompliance` and its turnkey box specialization
   `resilience_to_neighbor_noncompliance_of_box`, and prove exact tightness
   `not_psi2_nonneg_of_gt_capabilityReserve`.
3. **SIS threshold bridge, tolerance antitonicity, and 3-node benchmark non-vacuity**: we prove
   `resilienceBoundary_sisNetwork_eq_sisResilienceThreshold`, establish antitonicity of the optimal
   capability reserve in $\kappa_i$ (`sis_maxCapability_sub_antitone_kappa`), and verify all
   hypotheses jointly on `sisThreeNodeNetwork` (`sisThreeNode_joint_resilience_witness`,
   `sisThreeNode_large_nu_zero_resilience`).
4. **Standing-assumption-compliant counterexamples**: three concrete counterexamples on genuine
   `ControlAffineNetwork`s (`counterexample_eq24_sign_on_sisThreeNode`,
   `counterexample_thm1_eq25_overestimate_on_sisThreeNode`,
   `counterexample_thm1_eq26_negative_rhs`) establish the necessity of each repair.

## Main declarations

* `Papers.arxiv_2410_16280.minAssistanceSet`,
  `Papers.arxiv_2410_16280.paperNeighborCompliance`,
  `Papers.arxiv_2410_16280.paperNeighborhoodCompliance`,
  `Papers.arxiv_2410_16280.signedNeighborCompliance`,
  `Papers.arxiv_2410_16280.signedNeighborhoodCompliance`,
  `Papers.arxiv_2410_16280.paperNeighborCompliance_eq_of_mem_minAssistanceSet`,
  `Papers.arxiv_2410_16280.signedNeighborCompliance_eq_of_mem_minAssistanceSet`,
  `Papers.arxiv_2410_16280.IsNeighborUnderCompliant`,
  `Papers.arxiv_2410_16280.IsNeighborhoodUnderCompliant`
* `Papers.arxiv_2410_16280.paperErrorTolerance`,
  `Papers.arxiv_2410_16280.capabilityReserve`,
  `Papers.arxiv_2410_16280.nodeCapability_linear_sub_eq_capabilityReserve`,
  `Papers.arxiv_2410_16280.capabilityReserve_self_eq_zero`,
  `Papers.arxiv_2410_16280.capabilityReserve_eq_quadGap_add_psi1`,
  `Papers.arxiv_2410_16280.capabilityReserve_nonneg_of_psi1_nonneg`,
  `Papers.arxiv_2410_16280.resilience_to_neighbor_noncompliance`,
  `Papers.arxiv_2410_16280.resilience_to_neighbor_noncompliance_of_box`,
  `Papers.arxiv_2410_16280.not_psi2_nonneg_of_gt_capabilityReserve`
* `Papers.arxiv_2410_16280.sisControlSet_eq_boxControlSet`,
  `Papers.arxiv_2410_16280.boxTrueMaximizer_sisNetwork_eq`,
  `Papers.arxiv_2410_16280.resilienceBoundary_sisNetwork_eq_sisResilienceThreshold`,
  `Papers.arxiv_2410_16280.sis_maxCapability_sub_antitone_kappa`,
  `Papers.arxiv_2410_16280.sisThreeNode_joint_resilience_witness`,
  `Papers.arxiv_2410_16280.sisThreeNode_large_nu_zero_resilience`
* `Papers.arxiv_2410_16280.counterexample_eq24_sign_on_sisThreeNode`,
  `Papers.arxiv_2410_16280.counterexample_thm1_eq25_overestimate_on_sisThreeNode`,
  `Papers.arxiv_2410_16280.counterexample_thm1_eq26_negative_rhs`

## Source correspondence

* `main.tex`, `\label{sec:resiliance}`:
  - Eq. (23), `\label{eq:compliance}` (Eq. 24), and Definition 2 (lines 394–405):
    `minAssistanceSet`, `paperNeighborCompliance`, `paperNeighborhoodCompliance`,
    `signedNeighborCompliance`, `signedNeighborhoodCompliance`,
    `paperNeighborCompliance_eq_of_mem_minAssistanceSet`,
    `signedNeighborCompliance_eq_of_mem_minAssistanceSet`, `IsNeighborUnderCompliant`,
    `IsNeighborhoodUnderCompliant`.
  - `\label{thm:neighbor_error_tol}` (Theorem 1), `\label{eq:error_upper_bound}` (Eq. 25),
    `\label{eq:greater_capability}` (Eq. 26), `\label{eq:equally_satisfied}` (Eq. 27), Eq. (28),
    and `\label{eq:neighbor_error_tol}` (Eq. 29): `paperErrorTolerance`, `capabilityReserve`,
    `nodeCapability_linear_sub_eq_capabilityReserve`, `capabilityReserve_self_eq_zero`,
    `capabilityReserve_eq_quadGap_add_psi1`, `capabilityReserve_nonneg_of_psi1_nonneg`,
    `resilience_to_neighbor_noncompliance`, `resilience_to_neighbor_noncompliance_of_box`,
    `not_psi2_nonneg_of_gt_capabilityReserve`.
* `main.tex`, `\label{sec:simulations}`:
  - Resilience boundary and error-tolerance monotonicity (`\label{fig:eta10_kappa1}`,
    lines 478–486): `resilienceBoundary_sisNetwork_eq_sisResilienceThreshold`,
    `sis_maxCapability_sub_antitone_kappa`, `sisThreeNode_joint_resilience_witness`,
    `sisThreeNode_large_nu_zero_resilience`.

## Formalization Notes

* `\label{eq:compliance}` and Definition 2 (`arXiv:2410.16280v1`, lines 399–405): defining
  $e_{ij}(\mathbf{x}_i) = a_{ij}(\mathbf{x}_i)(u_j^m - u_j)$ makes under-assistance positive rather
  than negative (`counterexample_eq24_sign_on_sisThreeNode`); `signedNeighborCompliance` and
  `signedNeighborhoodCompliance` restore the intended sign $\tilde{e}_i < 0$ for under-compliance.
* `\label{thm:neighbor_error_tol}`, and
  `\label{eq:neighbor_error_tol}` (`arXiv:2410.16280v1`, lines 407–450): replacing
  $(u_i^*)^\top Q_i u_i^* - (u_i^c)^\top Q_i u_i^c$ by $(u_i^* - u_i^c)^\top Q_i (u_i^* - u_i^c)$
  and omitting $(\kappa_i^* \eta_i^* - \kappa_i \eta_i) h_i(x_i) + (\nu_i^* - \nu_i)
  \mathcal{L}_{f_i} h_i(\mathbf{x}_i)$ overestimates resilience on the paper's 3-node SIS benchmark
  (`counterexample_thm1_eq25_overestimate_on_sisThreeNode`).
* `\label{eq:greater_capability}` and `\label{eq:neighbor_error_tol}` (`arXiv:2410.16280v1`,
  lines 420–422 and 443–447): without first-order feasibility $\psi_i^1(\mathbf{x}_i, u_i^c) \ge 0$,
  both $c_i(\mathbf{x}_i^+, u_i^*, \nu_i^*) \ge c_i(\mathbf{x}_i^+, u_i^c, \nu_i)$ and
  $\epsilon_i^{\mathrm{paper}} \ge 0$ can fail (`counterexample_thm1_eq26_negative_rhs`).
-/

@[expose] public section

namespace Papers.arxiv_2410_16280

open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Minimum Requested Assistance and Neighbor Compliance -/

section NeighborCompliance

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Minimum requested assistance control set
$U_j^m(\mathbf{x}_i) = \{u_j \in \overline{\mathcal{U}}_j :
\langle a_{ij}(\mathbf{x}_i), u_j \rangle_{\mathbb{R}} + \bar{c}_{ij} = 0\}$
for an incoming neighbor $j \in \mathcal{N}_i^+$ and safety commitment $\bar{c}_{ij}$. -/
noncomputable def minAssistanceSet (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (Ubar_j : Set (ControlVec M j.1)) (cBar_ij : ℝ) :
    Set (ControlVec M j.1) :=
  {u_j ∈ Ubar_j | ⟪neighborControlEffect net i h_i x1 j, u_j⟫_ℝ + cBar_ij = 0}
/-- Definitional unfolding of `minAssistanceSet`. -/
theorem minAssistanceSet_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (Ubar_j : Set (ControlVec M j.1)) (cBar_ij : ℝ) :
    minAssistanceSet net i h_i x1 j Ubar_j cBar_ij =
      {u_j ∈ Ubar_j | ⟪neighborControlEffect net i h_i x1 j, u_j⟫_ℝ + cBar_ij = 0} := rfl
@[simp, grind =]
theorem mem_minAssistanceSet_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (Ubar_j : Set (ControlVec M j.1)) (cBar_ij : ℝ)
    {u_j : ControlVec M j.1} :
    u_j ∈ minAssistanceSet net i h_i x1 j Ubar_j cBar_ij ↔
      u_j ∈ Ubar_j ∧ ⟪neighborControlEffect net i h_i x1 j, u_j⟫_ℝ + cBar_ij = 0 := Iff.rfl

/-- Pairwise neighbor deficiency expression $\langle a_{ij}(\mathbf{x}_i), u_j^m - u_j
\rangle_{\mathbb{R}}$ with the subtraction order $u_j^m - u_j$, positive when neighbor $j$ provides
less safety assistance than $u_j^m$. -/
noncomputable def paperNeighborCompliance (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (u_jm u_j : ControlVec M j.1) : ℝ :=
  ⟪neighborControlEffect net i h_i x1 j, u_jm - u_j⟫_ℝ
/-- Definitional unfolding of `paperNeighborCompliance`. -/
theorem paperNeighborCompliance_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (u_jm u_j : ControlVec M j.1) :
    paperNeighborCompliance net i h_i x1 j u_jm u_j =
      ⟪neighborControlEffect net i h_i x1 j, u_jm - u_j⟫_ℝ := rfl

/-- Total incoming-neighborhood deficiency $\sum_{j \in \mathcal{N}_i^+}
\langle a_{ij}(\mathbf{x}_i), u_j^m - u_j \rangle_{\mathbb{R}}$ with subtraction order
$u_j^m - u_j$. -/
noncomputable def paperNeighborhoodCompliance (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (u_m u_N : InNeighborControl net.edges M i) : ℝ :=
  ∑ j : inNeighbors net.edges i, paperNeighborCompliance net i h_i x1 j (u_m j) (u_N j)
/-- Definitional unfolding of `paperNeighborhoodCompliance`. -/
theorem paperNeighborhoodCompliance_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (u_m u_N : InNeighborControl net.edges M i) :
    paperNeighborhoodCompliance net i h_i x1 u_m u_N =
      ∑ j : inNeighbors net.edges i, paperNeighborCompliance net i h_i x1 j (u_m j) (u_N j) := rfl

/-- Signed pairwise neighbor compliance excess $\tilde{e}_{ij}(\mathbf{x}_i) =
\langle a_{ij}(\mathbf{x}_i), u_j - u_j^m \rangle_{\mathbb{R}}$, negative precisely when neighbor
$j$ under-complies with the minimum requested assistance $u_j^m$. -/
noncomputable def signedNeighborCompliance (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (u_jm u_j : ControlVec M j.1) : ℝ :=
  ⟪neighborControlEffect net i h_i x1 j, u_j - u_jm⟫_ℝ
/-- Definitional unfolding of `signedNeighborCompliance`. -/
theorem signedNeighborCompliance_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (u_jm u_j : ControlVec M j.1) :
    signedNeighborCompliance net i h_i x1 j u_jm u_j =
      ⟪neighborControlEffect net i h_i x1 j, u_j - u_jm⟫_ℝ := rfl

/-- Signed incoming-neighborhood compliance excess
$\tilde{e}_i(\mathbf{x}_i) = \sum_{j \in \mathcal{N}_i^+} \tilde{e}_{ij}(\mathbf{x}_i)$, negative
precisely when the incoming neighborhood collectively under-assists node `i`. -/
noncomputable def signedNeighborhoodCompliance (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (u_m u_N : InNeighborControl net.edges M i) : ℝ :=
  ∑ j : inNeighbors net.edges i, signedNeighborCompliance net i h_i x1 j (u_m j) (u_N j)
/-- Definitional unfolding of `signedNeighborhoodCompliance`. -/
theorem signedNeighborhoodCompliance_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (u_m u_N : InNeighborControl net.edges M i) :
    signedNeighborhoodCompliance net i h_i x1 u_m u_N =
      ∑ j : inNeighbors net.edges i, signedNeighborCompliance net i h_i x1 j (u_m j) (u_N j) := rfl

/-- Exact sign duality $\tilde{e}_{ij} = -e_{ij}^{\mathrm{paper}}$ for pairwise compliance. -/
theorem signedNeighborCompliance_eq_neg_paperNeighborCompliance
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x1 : OneHopState net.edges N i) (j : inNeighbors net.edges i)
    (u_jm u_j : ControlVec M j.1) :
    signedNeighborCompliance net i h_i x1 j u_jm u_j =
      -paperNeighborCompliance net i h_i x1 j u_jm u_j := by
  rw [signedNeighborCompliance_def, paperNeighborCompliance_def, ← neg_sub u_jm u_j,
    inner_neg_right]

/-- Exact sign duality $\tilde{e}_i = -e_i^{\mathrm{paper}}$ for total neighborhood compliance. -/
theorem signedNeighborhoodCompliance_eq_neg_paperNeighborhoodCompliance
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x1 : OneHopState net.edges N i) (u_m u_N : InNeighborControl net.edges M i) :
    signedNeighborhoodCompliance net i h_i x1 u_m u_N =
      -paperNeighborhoodCompliance net i h_i x1 u_m u_N := by
  rw [signedNeighborhoodCompliance_def, paperNeighborhoodCompliance_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    signedNeighborCompliance_eq_neg_paperNeighborCompliance net i h_i x1 j (u_m j) (u_N j)

/-- Equality of magnitudes $|\tilde{e}_i| = |e_i^{\mathrm{paper}}|$. -/
theorem abs_signedNeighborhoodCompliance_eq_abs_paperNeighborhoodCompliance
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x1 : OneHopState net.edges N i) (u_m u_N : InNeighborControl net.edges M i) :
    |signedNeighborhoodCompliance net i h_i x1 u_m u_N| =
      |paperNeighborhoodCompliance net i h_i x1 u_m u_N| := by
  rw [signedNeighborhoodCompliance_eq_neg_paperNeighborhoodCompliance, abs_neg]

/-- Representative-independent closed form of `paperNeighborCompliance` for any
$u_j^m \in U_j^m(\mathbf{x}_i)$: $e_{ij}^{\mathrm{paper}} = -\bar{c}_{ij} -
\langle a_{ij}(\mathbf{x}_i), u_j \rangle_{\mathbb{R}}$. -/
theorem paperNeighborCompliance_eq_of_mem_minAssistanceSet
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x1 : OneHopState net.edges N i) (j : inNeighbors net.edges i)
    {Ubar_j : Set (ControlVec M j.1)} {cBar_ij : ℝ} {u_jm : ControlVec M j.1}
    (hu_jm : u_jm ∈ minAssistanceSet net i h_i x1 j Ubar_j cBar_ij)
    (u_j : ControlVec M j.1) :
    paperNeighborCompliance net i h_i x1 j u_jm u_j =
      -cBar_ij - ⟪neighborControlEffect net i h_i x1 j, u_j⟫_ℝ := by
  rw [paperNeighborCompliance_def, inner_sub_right]
  linarith [(mem_minAssistanceSet_iff net i h_i x1 j Ubar_j cBar_ij).mp hu_jm |>.2]

/-- Representative-independent closed form of `signedNeighborCompliance` for any
$u_j^m \in U_j^m(\mathbf{x}_i)$: $\tilde{e}_{ij} = \langle a_{ij}(\mathbf{x}_i), u_j
\rangle_{\mathbb{R}} + \bar{c}_{ij}$. -/
theorem signedNeighborCompliance_eq_of_mem_minAssistanceSet
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x1 : OneHopState net.edges N i) (j : inNeighbors net.edges i)
    {Ubar_j : Set (ControlVec M j.1)} {cBar_ij : ℝ} {u_jm : ControlVec M j.1}
    (hu_jm : u_jm ∈ minAssistanceSet net i h_i x1 j Ubar_j cBar_ij)
    (u_j : ControlVec M j.1) :
    signedNeighborCompliance net i h_i x1 j u_jm u_j =
      ⟪neighborControlEffect net i h_i x1 j, u_j⟫_ℝ + cBar_ij := by
  rw [signedNeighborCompliance_def, inner_sub_right]
  linarith [(mem_minAssistanceSet_iff net i h_i x1 j Ubar_j cBar_ij).mp hu_jm |>.2]

/-- Any two minimum-assistance representatives $u_{j,1}^m, u_{j,2}^m \in U_j^m(\mathbf{x}_i)$ define
identical `paperNeighborCompliance` and `signedNeighborCompliance`. -/
theorem compliance_congr_of_mem_minAssistanceSet
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x1 : OneHopState net.edges N i) (j : inNeighbors net.edges i)
    {Ubar₁ Ubar₂ : Set (ControlVec M j.1)} {cBar_ij : ℝ} {u_jm₁ u_jm₂ : ControlVec M j.1}
    (h₁ : u_jm₁ ∈ minAssistanceSet net i h_i x1 j Ubar₁ cBar_ij)
    (h₂ : u_jm₂ ∈ minAssistanceSet net i h_i x1 j Ubar₂ cBar_ij)
    (u_j : ControlVec M j.1) :
    paperNeighborCompliance net i h_i x1 j u_jm₁ u_j =
        paperNeighborCompliance net i h_i x1 j u_jm₂ u_j ∧
      signedNeighborCompliance net i h_i x1 j u_jm₁ u_j =
        signedNeighborCompliance net i h_i x1 j u_jm₂ u_j :=
  ⟨by rw [paperNeighborCompliance_eq_of_mem_minAssistanceSet net i h_i x1 j h₁,
        paperNeighborCompliance_eq_of_mem_minAssistanceSet net i h_i x1 j h₂],
   by rw [signedNeighborCompliance_eq_of_mem_minAssistanceSet net i h_i x1 j h₁,
        signedNeighborCompliance_eq_of_mem_minAssistanceSet net i h_i x1 j h₂]⟩

/-- Representative-independent closed form of `signedNeighborhoodCompliance` when every
$u_m(j) \in U_j^m(\mathbf{x}_i)$. -/
theorem signedNeighborhoodCompliance_eq_of_mem_minAssistanceSet
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x1 : OneHopState net.edges N i)
    {Ubar_N : (j : inNeighbors net.edges i) → Set (ControlVec M j.1)}
    {cBar : inNeighbors net.edges i → ℝ} {u_m : InNeighborControl net.edges M i}
    (hu_m : ∀ j, u_m j ∈ minAssistanceSet net i h_i x1 j (Ubar_N j) (cBar j))
    (u_N : InNeighborControl net.edges M i) :
    signedNeighborhoodCompliance net i h_i x1 u_m u_N =
      (∑ j : inNeighbors net.edges i, ⟪neighborControlEffect net i h_i x1 j, u_N j⟫_ℝ) +
        ∑ j : inNeighbors net.edges i, cBar j := by
  rw [signedNeighborhoodCompliance_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    signedNeighborCompliance_eq_of_mem_minAssistanceSet net i h_i x1 j (hu_m j) (u_N j)

/-- Pairwise under-compliance predicate $\tilde{e}_{ij}(\mathbf{x}_i) < 0$: neighbor $j$ delivers
strictly less safety assistance to node `i` than its minimum requested control $u_j^m$. -/
def IsNeighborUnderCompliant (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (u_jm u_j : ControlVec M j.1) : Prop :=
  signedNeighborCompliance net i h_i x1 j u_jm u_j < 0
/-- Definitional unfolding of `IsNeighborUnderCompliant`. -/
theorem isNeighborUnderCompliant_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) (u_jm u_j : ControlVec M j.1) :
    IsNeighborUnderCompliant net i h_i x1 j u_jm u_j =
      (signedNeighborCompliance net i h_i x1 j u_jm u_j < 0) := rfl
@[simp, grind =]
theorem isNeighborUnderCompliant_iff {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {x1 : OneHopState net.edges N i}
    {j : inNeighbors net.edges i} {u_jm u_j : ControlVec M j.1} :
    IsNeighborUnderCompliant net i h_i x1 j u_jm u_j ↔
      signedNeighborCompliance net i h_i x1 j u_jm u_j < 0 := Iff.rfl

/-- Incoming-neighborhood under-compliance predicate $\tilde{e}_i(\mathbf{x}_i) < 0$: the incoming
neighbors of node `i` collectively deliver strictly less safety assistance than $u_m$. -/
def IsNeighborhoodUnderCompliant (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (u_m u_N : InNeighborControl net.edges M i) : Prop :=
  signedNeighborhoodCompliance net i h_i x1 u_m u_N < 0
/-- Definitional unfolding of `IsNeighborhoodUnderCompliant`. -/
theorem isNeighborhoodUnderCompliant_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (u_m u_N : InNeighborControl net.edges M i) :
    IsNeighborhoodUnderCompliant net i h_i x1 u_m u_N =
      (signedNeighborhoodCompliance net i h_i x1 u_m u_N < 0) := rfl
@[simp, grind =]
theorem isNeighborhoodUnderCompliant_iff {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {x1 : OneHopState net.edges N i}
    {u_m u_N : InNeighborControl net.edges M i} :
    IsNeighborhoodUnderCompliant net i h_i x1 u_m u_N ↔
      signedNeighborhoodCompliance net i h_i x1 u_m u_N < 0 := Iff.rfl

/-- Under `IsNeighborhoodUnderCompliant`, $|\tilde{e}_i| = -\tilde{e}_i = e_i^{\mathrm{paper}}$. -/
theorem IsNeighborhoodUnderCompliant.abs_eq_neg {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {x1 : OneHopState net.edges N i}
    {u_m u_N : InNeighborControl net.edges M i}
    (h : IsNeighborhoodUnderCompliant net i h_i x1 u_m u_N) :
    |signedNeighborhoodCompliance net i h_i x1 u_m u_N| =
      -signedNeighborhoodCompliance net i h_i x1 u_m u_N :=
  abs_of_neg h

/-- When every $u_m(j) \in U_j^m(\mathbf{x}_i)$, collaborative safety $\psi_i^2(\mathbf{x}_i^+, u_c,
u_m) \ge 0$ is equivalent to the commitment budget bound
$\sum_j \bar{c}_{ij} \le c_i(\mathbf{x}_i^+, u_c)$. -/
theorem psi2_nonneg_of_mem_minAssistanceSet_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ → ℝ)
    (x2 : TwoHopState net.edges N i) (u_c : ControlVec M i)
    {Ubar_N : (j : inNeighbors net.edges i) → Set (ControlVec M j.1)}
    {cBar : inNeighbors net.edges i → ℝ} {u_m : InNeighborControl net.edges M i}
    (hu_m : ∀ j, u_m j ∈ minAssistanceSet net i h_i x2.ofLp.1 j (Ubar_N j) (cBar j)) :
    0 ≤ psi2 net i h_i d η_i κ_i x2 u_c u_m ↔
      (∑ j : inNeighbors net.edges i, cBar j) ≤ nodeCapability net i h_i d η_i κ_i x2 u_c := by
  rw [psi2_eq_sum_neighborControlEffect_add_nodeCapability]
  have hsum : (∑ j : inNeighbors net.edges i,
      ⟪neighborControlEffect net i h_i x2.ofLp.1 j, u_m j⟫_ℝ) =
      -(∑ j : inNeighbors net.edges i, cBar j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linarith [(mem_minAssistanceSet_iff net i h_i x2.ofLp.1 j (Ubar_N j) (cBar j)).mp (hu_m j) |>.2]
  rw [hsum]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end NeighborCompliance

/-! ### 2. Capability Reserve, Error-Tolerance Expressions, Resilience, and Tightness -/

section ResilienceBounds

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Literal error-tolerance expression
$(u_i^* - u_i^c)^\top Q_i(x_i) (u_i^* - u_i^c) + \langle q_i(\mathbf{x}_i), u_i^* - u_i^c
\rangle_{\mathbb{R}} + \langle \mathcal{L}_{g_i} h_i(x_i), d(u_i^*) - d(u_i^c) \rangle_{\mathbb{R}}
+ \nu_i^* \langle \mathcal{L}_{g_i} h_i(x_i), u_i^* \rangle_{\mathbb{R}} -
\nu_i \langle \mathcal{L}_{g_i} h_i(x_i), u_i^c \rangle_{\mathbb{R}}$. -/
noncomputable def paperErrorTolerance (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (ν_i νStar : ℝ) (uStar u_c : ControlVec M i) : ℝ :=
  quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) (uStar - u_c) +
    ⟪crossLinearTerm net i h_i x1, uStar - u_c⟫_ℝ +
    ⟪lieActuationH net i h_i x1.ofLp.1, d uStar - d u_c⟫_ℝ +
    νStar * ⟪lieActuationH net i h_i x1.ofLp.1, uStar⟫_ℝ -
    ν_i * ⟪lieActuationH net i h_i x1.ofLp.1, u_c⟫_ℝ

/-- Definitional unfolding of `paperErrorTolerance`. -/
theorem paperErrorTolerance_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (ν_i νStar : ℝ) (uStar u_c : ControlVec M i) :
    paperErrorTolerance net i h_i d x1 ν_i νStar uStar u_c =
      quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) (uStar - u_c) +
        ⟪crossLinearTerm net i h_i x1, uStar - u_c⟫_ℝ +
        ⟪lieActuationH net i h_i x1.ofLp.1, d uStar - d u_c⟫_ℝ +
        νStar * ⟪lieActuationH net i h_i x1.ofLp.1, uStar⟫_ℝ -
        ν_i * ⟪lieActuationH net i h_i x1.ofLp.1, u_c⟫_ℝ := rfl

/-- Exact self-capability reserve $\epsilon_i^{\mathrm{exact}} =
c_i(\mathbf{x}_i^+, u_i^*, \eta_i^*, \kappa_i^*) - c_i(\mathbf{x}_i^+, u_i^c, \eta_i, \kappa_i)$,
depending only on the 1-hop neighborhood state $\mathbf{x}_i$. -/
noncomputable def capabilityReserve (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (η_i κ_i ηStar κStar : ℝ)
    (uStar u_c : ControlVec M i) : ℝ :=
  (quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) uStar -
      quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) u_c) +
    ⟪crossLinearTerm net i h_i x1, uStar - u_c⟫_ℝ +
    ⟪lieActuationH net i h_i x1.ofLp.1, d uStar - d u_c⟫_ℝ +
    (ηStar + κStar) * ⟪lieActuationH net i h_i x1.ofLp.1, uStar⟫_ℝ -
    (η_i + κ_i) * ⟪lieActuationH net i h_i x1.ofLp.1, u_c⟫_ℝ +
    (κStar * ηStar - κ_i * η_i) * h_i x1.ofLp.1 +
    ((ηStar + κStar) - (η_i + κ_i)) * lieDriftH net i h_i x1

/-- Definitional unfolding of `capabilityReserve`. -/
theorem capabilityReserve_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (η_i κ_i ηStar κStar : ℝ)
    (uStar u_c : ControlVec M i) :
    capabilityReserve net i h_i d x1 η_i κ_i ηStar κStar uStar u_c =
      (quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) uStar -
          quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) u_c) +
        ⟪crossLinearTerm net i h_i x1, uStar - u_c⟫_ℝ +
        ⟪lieActuationH net i h_i x1.ofLp.1, d uStar - d u_c⟫_ℝ +
        (ηStar + κStar) * ⟪lieActuationH net i h_i x1.ofLp.1, uStar⟫_ℝ -
        (η_i + κ_i) * ⟪lieActuationH net i h_i x1.ofLp.1, u_c⟫_ℝ +
        (κStar * ηStar - κ_i * η_i) * h_i x1.ofLp.1 +
        ((ηStar + κStar) - (η_i + κ_i)) * lieDriftH net i h_i x1 := rfl

/-- Exact algebraic bridge: the difference of linear-gain node capabilities at
$(u_i^*, \eta_i^*, \kappa_i^*)$ and $(u_i^c, \eta_i, \kappa_i)$ cancels all 2-hop neighbor drift
terms and equals `capabilityReserve` on `x2.ofLp.1`. -/
theorem nodeCapability_linear_sub_eq_capabilityReserve (net : ControlAffineNetwork n N M)
    (i : Fin n) (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (η_i κ_i ηStar κStar : ℝ) (x2 : TwoHopState net.edges N i)
    (uStar u_c : ControlVec M i) :
    nodeCapability net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar -
        nodeCapability net i h_i d (fun z ↦ η_i * z) (fun z ↦ κ_i * z) x2 u_c =
      capabilityReserve net i h_i d x2.ofLp.1 η_i κ_i ηStar κStar uStar u_c := by
  rw [nodeCapability_linear_eq_const_add_quadCapabilityObjective,
    nodeCapability_linear_eq_const_add_quadCapabilityObjective,
    quadCapabilityObjective_eq_base_add_nu, quadCapabilityObjective_eq_base_add_nu,
    baseCapabilityObjective_def, baseCapabilityObjective_def, capabilityReserve_def,
    inner_sub_right, inner_sub_right]
  ring

/-- Zero resilience at matching gains and controls: `capabilityReserve` vanishes identically when
$(\eta_i^*, \kappa_i^*) = (\eta_i, \kappa_i)$ and $u_i^c = u_i^*$. -/
@[simp]
theorem capabilityReserve_self_eq_zero (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (η_i κ_i : ℝ) (uStar : ControlVec M i) :
    capabilityReserve net i h_i d x1 η_i κ_i η_i κ_i uStar uStar = 0 := by
  simp only [capabilityReserve_def, sub_self, inner_zero_right]
  ring

/-- `paperErrorTolerance` vanishes identically at equal gain sums $\nu_i^* = \nu_i$ and equal
controls $u_i^c = u_i^*$. -/
@[simp]
theorem paperErrorTolerance_self_eq_zero (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (ν_i : ℝ) (uStar : ControlVec M i) :
    paperErrorTolerance net i h_i d x1 ν_i ν_i uStar uStar = 0 := by
  have hq0 : quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) 0 = 0 := by
    change dotProduct (0 : Fin (M i) → ℝ) (_ *ᵥ (0 : Fin (M i) → ℝ)) = 0
    simp
  simp only [paperErrorTolerance_def, sub_self, hq0, inner_zero_right]
  ring

/-- Exact decomposition when keeping $\eta_i$ fixed and raising $\kappa_i$ to
$\kappa_i^* = \nu_i^* - \eta_i$: `capabilityReserve` equals the quadratic capability gap at
$\nu_i^*$ plus $(\nu_i^* - (\eta_i + \kappa_i)) \psi_i^1(\mathbf{x}_i, u_i^c)$. -/
theorem capabilityReserve_eq_quadGap_add_psi1 (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (η_i κ_i νStar : ℝ) (uStar u_c : ControlVec M i) :
    capabilityReserve net i h_i d x1 η_i κ_i η_i (νStar - η_i) uStar u_c =
      (quadCapabilityObjective net i h_i d x1 νStar uStar -
          quadCapabilityObjective net i h_i d x1 νStar u_c) +
        (νStar - (η_i + κ_i)) * psi1 net i h_i (fun z ↦ η_i * z) x1 u_c := by
  rw [capabilityReserve_def, quadCapabilityObjective_eq_base_add_nu,
    quadCapabilityObjective_eq_base_add_nu, baseCapabilityObjective_def,
    baseCapabilityObjective_def, psi1_eq_trueSafetyObjective_add, trueSafetyObjective_def,
    inner_sub_right, inner_sub_right]
  ring

/-- Repaired capability-reserve nonnegativity and first-order safety preservation: if
$\eta_i + \kappa_i \le \nu_i^*$, $u_i^c \in \overline{\mathcal{U}}_i$, $u_i^*$ maximizes
`quadCapabilityObjective` at $\nu_i^*$ over $\overline{\mathcal{U}}_i$, and
$\psi_i^1(\mathbf{x}_i, u_i^c) \ge 0$, then `capabilityReserve` at $(\eta_i, \nu_i^* - \eta_i)$ is
nonnegative; if $u_i^*$ also maximizes `trueSafetyObjective` on $\overline{\mathcal{U}}_i$, then
$\psi_i^1(\mathbf{x}_i, u_i^*) \ge 0$. -/
theorem capabilityReserve_nonneg_of_psi1_nonneg (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) {Ubar : Set (ControlVec M i)}
    {η_i κ_i νStar : ℝ} {uStar u_c : ControlVec M i}
    (hν : η_i + κ_i ≤ νStar) (hu_c : u_c ∈ Ubar)
    (hmax_quad : IsMaxOn (quadCapabilityObjective net i h_i d x1 νStar) Ubar uStar)
    (hpsi1 : 0 ≤ psi1 net i h_i (fun z ↦ η_i * z) x1 u_c) :
    0 ≤ capabilityReserve net i h_i d x1 η_i κ_i η_i (νStar - η_i) uStar u_c ∧
      (IsMaxOn (trueSafetyObjective net i h_i x1.ofLp.1) Ubar uStar →
        0 ≤ psi1 net i h_i (fun z ↦ η_i * z) x1 uStar) := by
  refine ⟨?_, fun hmax_true ↦ ?_⟩
  · rw [capabilityReserve_eq_quadGap_add_psi1]
    have hgap : 0 ≤ quadCapabilityObjective net i h_i d x1 νStar uStar -
        quadCapabilityObjective net i h_i d x1 νStar u_c := sub_nonneg.mpr (hmax_quad hu_c)
    exact add_nonneg hgap (mul_nonneg (sub_nonneg.mpr hν) hpsi1)
  · exact hpsi1.trans (((isMaxOn_psi1_iff_trueSafetyObjective net i h_i (fun z ↦ η_i * z)
      x1 Ubar uStar).mpr hmax_true) hu_c)

/-- Exact identity decomposing $\psi_i^2(u_i^*, u_N, \eta_i^*, \kappa_i^*) -
\psi_i^2(u_i^c, u_m, \eta_i, \kappa_i)$ into `signedNeighborhoodCompliance` plus
`capabilityReserve`. -/
theorem psi2_linear_sub_eq_compliance_add_capabilityReserve
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (d : ControlVec M i → ControlVec M i) (η_i κ_i ηStar κStar : ℝ)
    (x2 : TwoHopState net.edges N i) (uStar u_c : ControlVec M i)
    (u_m u_N : InNeighborControl net.edges M i) :
    psi2 net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar u_N -
        psi2 net i h_i d (fun z ↦ η_i * z) (fun z ↦ κ_i * z) x2 u_c u_m =
      signedNeighborhoodCompliance net i h_i x2.ofLp.1 u_m u_N +
        capabilityReserve net i h_i d x2.ofLp.1 η_i κ_i ηStar κStar uStar u_c := by
  rw [psi2_eq_sum_neighborControlEffect_add_nodeCapability,
    psi2_eq_sum_neighborControlEffect_add_nodeCapability]
  have hcap := nodeCapability_linear_sub_eq_capabilityReserve net i h_i d η_i κ_i ηStar κStar
    x2 uStar u_c
  have hsum : (∑ j : inNeighbors net.edges i,
        ⟪neighborControlEffect net i h_i x2.ofLp.1 j, u_N j⟫_ℝ) -
      (∑ j : inNeighbors net.edges i,
        ⟪neighborControlEffect net i h_i x2.ofLp.1 j, u_m j⟫_ℝ) =
      signedNeighborhoodCompliance net i h_i x2.ofLp.1 u_m u_N := by
    rw [← Finset.sum_sub_distrib, signedNeighborhoodCompliance_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [signedNeighborCompliance_def, inner_sub_right]
  linarith

/-- Resilience to incoming-neighborhood non-compliance: if minimum-assistance controls $u_m$
satisfy collaborative safety $\psi_i^2(\mathbf{x}_i^+, u_i^c, u_m) \ge 0$ at $(\eta_i, \kappa_i)$
and actual neighbor controls $u_N$ under-comply (`IsNeighborhoodUnderCompliant`) by at most
`capabilityReserve`, then node `i` satisfies its second-order safety condition
$\psi_i^2(\mathbf{x}_i^+, u_i^*, u_N) \ge 0$ at $(\eta_i^*, \kappa_i^*)$. -/
theorem resilience_to_neighbor_noncompliance (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (η_i κ_i ηStar κStar : ℝ) (x2 : TwoHopState net.edges N i)
    (uStar u_c : ControlVec M i) (u_m u_N : InNeighborControl net.edges M i)
    (hcollab : 0 ≤ psi2 net i h_i d (fun z ↦ η_i * z) (fun z ↦ κ_i * z) x2 u_c u_m)
    (hunder : IsNeighborhoodUnderCompliant net i h_i x2.ofLp.1 u_m u_N)
    (hbound : |signedNeighborhoodCompliance net i h_i x2.ofLp.1 u_m u_N| ≤
      capabilityReserve net i h_i d x2.ofLp.1 η_i κ_i ηStar κStar uStar u_c) :
    0 ≤ psi2 net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar u_N := by
  have hdiff := psi2_linear_sub_eq_compliance_add_capabilityReserve net i h_i d
    η_i κ_i ηStar κStar x2 uStar u_c u_m u_N
  rw [hunder.abs_eq_neg] at hbound
  linarith

/-- Commitment-budget corollary of `resilience_to_neighbor_noncompliance` when each
$u_m(j) \in U_j^m(\mathbf{x}_i)$ and $\sum_j \bar{c}_{ij} \le c_i(\mathbf{x}_i^+, u_i^c)$. -/
theorem resilience_to_neighbor_noncompliance_of_mem_minAssistanceSet
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (d : ControlVec M i → ControlVec M i) (η_i κ_i ηStar κStar : ℝ)
    (x2 : TwoHopState net.edges N i) (uStar u_c : ControlVec M i)
    {Ubar_N : (j : inNeighbors net.edges i) → Set (ControlVec M j.1)}
    {cBar : inNeighbors net.edges i → ℝ}
    (u_m u_N : InNeighborControl net.edges M i)
    (hu_m : ∀ j, u_m j ∈ minAssistanceSet net i h_i x2.ofLp.1 j (Ubar_N j) (cBar j))
    (hbudget : (∑ j : inNeighbors net.edges i, cBar j) ≤
      nodeCapability net i h_i d (fun z ↦ η_i * z) (fun z ↦ κ_i * z) x2 u_c)
    (hunder : IsNeighborhoodUnderCompliant net i h_i x2.ofLp.1 u_m u_N)
    (hbound : |signedNeighborhoodCompliance net i h_i x2.ofLp.1 u_m u_N| ≤
      capabilityReserve net i h_i d x2.ofLp.1 η_i κ_i ηStar κStar uStar u_c) :
    0 ≤ psi2 net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar u_N :=
  resilience_to_neighbor_noncompliance net i h_i d η_i κ_i ηStar κStar x2 uStar u_c u_m u_N
    ((psi2_nonneg_of_mem_minAssistanceSet_iff net i h_i d _ _ x2 u_c hu_m).mpr hbudget)
    hunder hbound

/-- Turnkey box resilience theorem on `boxControlSet lo hi`: under `LocallyLipschitz d`,
`AllEntriesNonzero (lieActuationH ...)`, $u_i^c \in \mathrm{boxControlSet}$,
$\eta_i + \kappa_i \le \nu_i^* = \mathrm{resilienceBoundary}$,
$\psi_i^1(\mathbf{x}_i, u_i^c) \ge 0$, collaborative safety at $(u_i^c, u_m, \eta_i, \kappa_i)$,
and neighborhood under-compliance bounded by `capabilityReserve` at $(\eta_i, \nu_i^* - \eta_i)$
and $u_i^* = \mathrm{boxTrueMaximizer}$, concludes simultaneously nonnegativity of
`capabilityReserve`, first-order safety at $u_i^*$, and second-order collaborative safety at
$(u_i^*, u_N, \eta_i, \nu_i^* - \eta_i)$. -/
theorem resilience_to_neighbor_noncompliance_of_box (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (x2 : TwoHopState net.edges N i) {lo hi : Fin (M i) → ℝ}
    (hd : LocallyLipschitz d)
    (hv : AllEntriesNonzero (lieActuationH net i h_i x2.ofLp.1.ofLp.1))
    {η_i κ_i : ℝ} {u_c : ControlVec M i} (hu_c : u_c ∈ boxControlSet lo hi)
    (hν : η_i + κ_i ≤ resilienceBoundary net i h_i d x2.ofLp.1 (boxControlSet lo hi)
      (boxTrueMaximizer (lieActuationH net i h_i x2.ofLp.1.ofLp.1) lo hi))
    (hpsi1 : 0 ≤ psi1 net i h_i (fun z ↦ η_i * z) x2.ofLp.1 u_c)
    {u_m u_N : InNeighborControl net.edges M i}
    (hcollab : 0 ≤ psi2 net i h_i d (fun z ↦ η_i * z) (fun z ↦ κ_i * z) x2 u_c u_m)
    (hunder : IsNeighborhoodUnderCompliant net i h_i x2.ofLp.1 u_m u_N)
    (hbound : |signedNeighborhoodCompliance net i h_i x2.ofLp.1 u_m u_N| ≤
      capabilityReserve net i h_i d x2.ofLp.1 η_i κ_i η_i
        (resilienceBoundary net i h_i d x2.ofLp.1 (boxControlSet lo hi)
            (boxTrueMaximizer (lieActuationH net i h_i x2.ofLp.1.ofLp.1) lo hi) - η_i)
        (boxTrueMaximizer (lieActuationH net i h_i x2.ofLp.1.ofLp.1) lo hi) u_c) :
    let uStar := boxTrueMaximizer (lieActuationH net i h_i x2.ofLp.1.ofLp.1) lo hi
    let νStar := resilienceBoundary net i h_i d x2.ofLp.1 (boxControlSet lo hi) uStar
    0 ≤ capabilityReserve net i h_i d x2.ofLp.1 η_i κ_i η_i (νStar - η_i) uStar u_c ∧
      0 ≤ psi1 net i h_i (fun z ↦ η_i * z) x2.ofLp.1 uStar ∧
      0 ≤ psi2 net i h_i d (fun z ↦ η_i * z) (fun z ↦ (νStar - η_i) * z) x2 uStar u_N := by
  intro uStar νStar
  have hleast := isLeast_resilienceBoundary_of_box net i h_i x2.ofLp.1 lo hi hd hv
  have hnonneg := capabilityReserve_nonneg_of_psi1_nonneg net i h_i d x2.ofLp.1
    hν hu_c hleast.1.2 hpsi1
  exact ⟨hnonneg.1,
    hnonneg.2 (isMaxOn_trueSafetyObjective_boxTrueMaximizer net i h_i x2.ofLp.1.ofLp.1 lo hi),
    resilience_to_neighbor_noncompliance net i h_i d η_i κ_i η_i (νStar - η_i)
      x2 uStar u_c u_m u_N hcollab hunder hbound⟩

/-- Exact tightness of `capabilityReserve`: when collaborative safety holds with zero surplus
$\psi_i^2(\mathbf{x}_i^+, u_i^c, u_m) = 0$ at $(\eta_i, \kappa_i)$, $u_i^*$ maximizes
`quadCapabilityObjective` at $\eta_i^* + \kappa_i^*$ over $\overline{\mathcal{U}}_i$, and
incoming-neighborhood under-compliance strictly exceeds `capabilityReserve`, no admissible control
$u_i \in \overline{\mathcal{U}}_i$ can satisfy $\psi_i^2(\mathbf{x}_i^+, u_i, u_N) \ge 0$ at
$(\eta_i^*, \kappa_i^*)$. -/
theorem not_psi2_nonneg_of_gt_capabilityReserve (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (η_i κ_i ηStar κStar : ℝ) (x2 : TwoHopState net.edges N i)
    {Ubar : Set (ControlVec M i)} {uStar u_c : ControlVec M i}
    {u_m u_N : InNeighborControl net.edges M i}
    (hbal : psi2 net i h_i d (fun z ↦ η_i * z) (fun z ↦ κ_i * z) x2 u_c u_m = 0)
    (hmax : IsMaxOn (quadCapabilityObjective net i h_i d x2.ofLp.1 (ηStar + κStar)) Ubar uStar)
    (hunder : IsNeighborhoodUnderCompliant net i h_i x2.ofLp.1 u_m u_N)
    (hgt : capabilityReserve net i h_i d x2.ofLp.1 η_i κ_i ηStar κStar uStar u_c <
      |signedNeighborhoodCompliance net i h_i x2.ofLp.1 u_m u_N|) :
    ∀ u_i ∈ Ubar,
      psi2 net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 u_i u_N < 0 := by
  intro u_i hu_i
  have hcap_le : nodeCapability net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 u_i ≤
      nodeCapability net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar :=
    ((isMaxOn_nodeCapability_linear_iff_quadCapabilityObjective net i h_i d ηStar κStar
      x2 Ubar uStar).mpr hmax) hu_i
  have hpsi2_le : psi2 net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 u_i u_N ≤
      psi2 net i h_i d (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar u_N := by
    rw [psi2_eq_sum_neighborControlEffect_add_nodeCapability,
      psi2_eq_sum_neighborControlEffect_add_nodeCapability]
    linarith
  have hdiff := psi2_linear_sub_eq_compliance_add_capabilityReserve net i h_i d
    η_i κ_i ηStar κStar x2 uStar u_c u_m u_N
  rw [hbal, sub_zero] at hdiff
  rw [hunder.abs_eq_neg] at hgt
  linarith

end ResilienceBounds

/-! ### 3. SIS Resilience Bridge, Tolerance Monotonicity, and 3-Node Benchmark Non-Vacuity -/

section SISResilienceAndNonVacuity

/-- Identification of the 1D SIS control interval `sisControlSet uBar_i` with
`boxControlSet (fun _ ↦ 0) (fun _ ↦ uBar_i)`. -/
theorem sisControlSet_eq_boxControlSet (uBar_i : ℝ) :
    sisControlSet uBar_i = boxControlSet (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ uBar_i) := by
  ext u
  rw [mem_sisControlSet_iff, mem_boxControlSet_iff]
  exact ⟨fun h m ↦ by fin_cases m; exact h, fun h ↦ h 0⟩

/-- Whenever $x_{i,0} > 0$, `AllEntriesNonzero` holds for `lieActuationH` on `sisNetwork`. -/
theorem allEntriesNonzero_lieActuationH_sisNetwork {n : ℕ} (γ : Fin n → ℝ)
    (β : Fin n → Fin n → ℝ) (i : Fin n) (xBar_i : ℝ) {x_i : NodeState (sisDim n) i}
    (hx : 0 < x_i 0) :
    AllEntriesNonzero (lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x_i) := by
  rw [allEntriesNonzero_iff, lieActuationH_sisNetwork_ne_zero_iff]
  exact hx.ne'

/-- When $x_{i,0} > 0$, `boxTrueMaximizer` on `[0, uBar_i]` for `sisNetwork` equals
`sisLinearMaxControl uBar_i`. -/
theorem boxTrueMaximizer_sisNetwork_eq {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i uBar_i : ℝ) {x_i : NodeState (sisDim n) i} (hx : 0 < x_i 0) :
    boxTrueMaximizer (lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x_i)
        (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ uBar_i) =
      sisLinearMaxControl uBar_i := by
  ext m
  fin_cases m
  rw [boxTrueMaximizer_apply, lieActuationH_sisNetwork_apply, sisLinearMaxControl_apply]
  split_ifs with h
  · rfl
  · linarith

/-- Exact bridge between the general box `resilienceBoundary` and the closed-form SIS epidemic
threshold `sisResilienceThreshold` when $x_{i,0} > 0$, $\bar{u}_i > 0$, and $d = 0$. -/
theorem resilienceBoundary_sisNetwork_eq_sisResilienceThreshold {n : ℕ} (γ : Fin n → ℝ)
    (β : Fin n → Fin n → ℝ) (i : Fin n) (xBar_i : ℝ)
    (x1 : OneHopState (sisEdges β) (sisDim n) i) {uBar_i : ℝ}
    (hx : 0 < x1.ofLp.1 0) (huBar : 0 < uBar_i) :
    resilienceBoundary (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0) x1
        (sisControlSet uBar_i) (sisLinearMaxControl uBar_i) =
      sisResilienceThreshold γ β i xBar_i x1 uBar_i := by
  have hleast_box := isLeast_resilienceBoundary_of_box (sisNetwork γ β) i (sisBarrier xBar_i) x1
    (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ uBar_i) (LocallyLipschitz.const 0)
    (allEntriesNonzero_lieActuationH_sisNetwork γ β i xBar_i hx)
  rw [← sisControlSet_eq_boxControlSet uBar_i,
    boxTrueMaximizer_sisNetwork_eq γ β i xBar_i uBar_i hx] at hleast_box
  let x2 : TwoHopState (sisNetwork γ β).edges (sisDim n) i := WithLp.toLp 2 (x1, 0)
  have hx2 : x2.ofLp.1 = x1 := rfl
  have hiff : ∀ ν : ℝ, 0 ≤ ν →
      (IsMaxOn (quadCapabilityObjective (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0) x1 ν)
          (sisControlSet uBar_i) (sisLinearMaxControl uBar_i) ↔
        sisResilienceThreshold γ β i xBar_i x1 uBar_i ≤ ν) := fun ν hν ↦ by
    have hquad_iff := (isMaxOn_nodeCapability_linear_iff_quadCapabilityObjective
      (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0) 0 ν x2 (sisControlSet uBar_i)
      (sisLinearMaxControl uBar_i)).symm
    rw [zero_add, hx2] at hquad_iff
    rw [hquad_iff, ← sisCapabilityMaxControl_eq_sisLinearMaxControl_iff γ β i xBar_i x1 hx huBar hν]
    have huniq := sisCapabilityMaxControl_unique_max γ β i xBar_i 0 ν x2 hx huBar.le
    dsimp only at huniq
    rw [zero_add, hx2] at huniq
    refine ⟨fun hmax ↦ ?_, fun heq ↦ ?_⟩
    · by_contra hne
      have hlt := huniq.2 (sisLinearMaxControl uBar_i)
        (sisLinearMaxControl_mem_sisControlSet huBar.le) (Ne.symm hne)
      linarith [isMaxOn_iff.mp hmax _ huniq.1]
    · rw [isMaxOn_iff]
      intro u hu
      by_cases hne : u = sisLinearMaxControl uBar_i
      · subst hne; exact le_rfl
      · have hlt := huniq.2 u hu (heq.symm ▸ hne)
        rw [heq] at hlt
        exact hlt.le
  have hleast_sis : IsLeast {ν : ℝ | 0 ≤ ν ∧
      IsMaxOn (quadCapabilityObjective (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0) x1 ν)
        (sisControlSet uBar_i) (sisLinearMaxControl uBar_i)}
      (sisResilienceThreshold γ β i xBar_i x1 uBar_i) := by
    have hnonneg := sisResilienceThreshold_nonneg γ β i xBar_i x1 uBar_i
    exact ⟨⟨hnonneg, (hiff _ hnonneg).mpr le_rfl⟩, fun ν ⟨hν0, hmax⟩ ↦ (hiff ν hν0).mp hmax⟩
  exact hleast_box.unique hleast_sis

/-- Antitonicity of the optimal SIS capability reserve as $\kappa_i$ increases from $\kappa_1$ to
$\kappa_2$ with fixed $\eta_i$: whenever $x_{i,0} > 0$, $\bar{u}_i \ge 0$, $\kappa_1 \le \kappa_2$,
and first-order safety $\psi_i^1(\mathbf{x}_i, u_i^c(\eta_i + \kappa_1)) \ge 0$ holds at the lower
gain $\kappa_1$, increasing $\kappa_i$ increases the communicated optimal capability and therefore
decreases `capabilityReserve`. -/
theorem sis_maxCapability_sub_antitone_kappa {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i η_i νStar : ℝ) {κ₁ κ₂ uBar_i : ℝ}
    (x2 : TwoHopState (sisEdges β) (sisDim n) i)
    (hx : 0 < x2.ofLp.1.ofLp.1 0) (huBar : 0 ≤ uBar_i) (hκ : κ₁ ≤ κ₂)
    (hpsi1 : 0 ≤ psi1 (sisNetwork γ β) i (sisBarrier xBar_i) (fun z ↦ η_i * z) x2.ofLp.1
      (sisCapabilityMaxControl γ β i xBar_i x2.ofLp.1 (η_i + κ₁) uBar_i)) :
    let uStar := sisLinearMaxControl uBar_i
    let u_c₁ := sisCapabilityMaxControl γ β i xBar_i x2.ofLp.1 (η_i + κ₁) uBar_i
    let u_c₂ := sisCapabilityMaxControl γ β i xBar_i x2.ofLp.1 (η_i + κ₂) uBar_i
    nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
        (fun z ↦ η_i * z) (fun z ↦ κ₁ * z) x2 u_c₁ ≤
      nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
        (fun z ↦ η_i * z) (fun z ↦ κ₂ * z) x2 u_c₂ ∧
      capabilityReserve (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0) x2.ofLp.1
        η_i κ₂ η_i (νStar - η_i) uStar u_c₂ ≤
      capabilityReserve (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0) x2.ofLp.1
        η_i κ₁ η_i (νStar - η_i) uStar u_c₁ := by
  intro uStar u_c₁ u_c₂
  have hstep1 : nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
      (fun z ↦ η_i * z) (fun z ↦ κ₂ * z) x2 u_c₁ -
      nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
        (fun z ↦ η_i * z) (fun z ↦ κ₁ * z) x2 u_c₁ =
      (κ₂ - κ₁) * psi1 (sisNetwork γ β) i (sisBarrier xBar_i) (fun z ↦ η_i * z)
        x2.ofLp.1 u_c₁ := by
    have h := nodeCapability_linear_sub_eq_capabilityReserve (sisNetwork γ β) i
      (sisBarrier xBar_i) (fun _ ↦ 0) η_i κ₁ η_i κ₂ x2 u_c₁ u_c₁
    have hκ₂ : κ₂ = (η_i + κ₂) - η_i := by ring
    rw [h, hκ₂, capabilityReserve_eq_quadGap_add_psi1, sub_self, zero_add]
    ring
  have hstep2 : nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
      (fun z ↦ η_i * z) (fun z ↦ κ₂ * z) x2 u_c₁ ≤
      nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
        (fun z ↦ η_i * z) (fun z ↦ κ₂ * z) x2 u_c₂ := by
    have huniq := sisCapabilityMaxControl_unique_max γ β i xBar_i η_i κ₂ x2 hx huBar
    dsimp only at huniq
    have hmem₁ := sisCapabilityMaxControl_mem_sisControlSet γ β i xBar_i x2.ofLp.1 (η_i + κ₁) huBar
    by_cases hne : u_c₁ = u_c₂
    · rw [hne]
    · exact (huniq.2 u_c₁ hmem₁ hne).le
  have hcap_le : nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
      (fun z ↦ η_i * z) (fun z ↦ κ₁ * z) x2 u_c₁ ≤
      nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
        (fun z ↦ η_i * z) (fun z ↦ κ₂ * z) x2 u_c₂ := by
    linarith [mul_nonneg (sub_nonneg.mpr hκ) hpsi1]
  have hres₁ := nodeCapability_linear_sub_eq_capabilityReserve (sisNetwork γ β) i
    (sisBarrier xBar_i) (fun _ ↦ 0) η_i κ₁ η_i (νStar - η_i) x2 uStar u_c₁
  have hres₂ := nodeCapability_linear_sub_eq_capabilityReserve (sisNetwork γ β) i
    (sisBarrier xBar_i) (fun _ ↦ 0) η_i κ₂ η_i (νStar - η_i) x2 uStar u_c₂
  exact ⟨hcap_le, by linarith⟩

/-! #### 3-Node SIS Benchmark Evaluations and Joint Intended-Domain Non-Vacuity -/

private lemma sisThreeNodePreFailureMax_eq : sisThreeNodePreFailureMax = 3 / 4 := rfl
private lemma sisThreeNodeBoundaryState_apply (k : Fin 3) :
    sisThreeNodeBoundaryState k = 1 / 10 := rfl
private lemma sisThreeNodeGamma_apply (k : Fin 3) : sisThreeNodeGamma k = 3 / 10 := rfl
private lemma sisThreeNodeThreshold_zero : sisThreeNodeThreshold 0 = 1 / 10 := rfl

private lemma sum_sisThreeNodeBeta_boundary (i : Fin 3) :
    (∑ k : Fin 3, sisThreeNodeBeta i k * sisThreeNodeBoundaryState k) = 1 / 10 := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · change (1 / 2 : ℝ) * (1 / 10) + (1 / 4) * (1 / 10) + (1 / 4) * (1 / 10) = 1 / 10; norm_num
  · change (1 / 4 : ℝ) * (1 / 10) + (1 / 2) * (1 / 10) + (1 / 4) * (1 / 10) = 1 / 10; norm_num
  · change (1 / 4 : ℝ) * (1 / 10) + (1 / 4) * (1 / 10) + (1 / 2) * (1 / 10) = 1 / 10; norm_num

private lemma card_inNeighbors_sisThreeNode_zero :
    (inNeighbors sisThreeNodeNetwork.edges 0).card = 2 := by
  rw [inNeighbors_sisThreeNodeNetwork_zero]; decide

private lemma nodeCapability_sisThreeNode_boundary_zero_eq (η κ r : ℝ) :
    nodeCapability sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0)) (fun _ ↦ 0)
        (fun z ↦ η * z) (fun z ↦ κ * z)
        (twoHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0)
        (sisScalarVec r) =
      -3 / 100 - (3 / 50) * (η + κ) - (1 / 10) * r ^ 2 + (13 / 200 + (1 / 10) * (η + κ)) * r := by
  change nodeCapability (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0)) (fun _ ↦ 0) (fun z ↦ η * z) (fun z ↦ κ * z)
      (twoHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0)
      (sisScalarVec r) = _
  rw [nodeCapability_sisNetwork_linear_proj]
  have hnbr : (∑ j : inNeighbors (sisEdges sisThreeNodeBeta) 0,
      -(1 - sisThreeNodeBoundaryState 0) * sisThreeNodeBeta 0 j.1 *
        (-(sisThreeNodeGamma j.1) * sisThreeNodeBoundaryState j.1 +
          (1 - sisThreeNodeBoundaryState j.1) *
            ∑ k : Fin 3, sisThreeNodeBeta j.1 k * sisThreeNodeBoundaryState k)) =
      -27 / 1000 := by
    have hconst : ∀ j : inNeighbors (sisEdges sisThreeNodeBeta) 0,
        -(1 - sisThreeNodeBoundaryState 0) * sisThreeNodeBeta 0 j.1 *
          (-(sisThreeNodeGamma j.1) * sisThreeNodeBoundaryState j.1 +
            (1 - sisThreeNodeBoundaryState j.1) *
              ∑ k : Fin 3, sisThreeNodeBeta j.1 k * sisThreeNodeBoundaryState k) =
        -27 / 2000 := fun j ↦ by
      have hj_ne : (0 : Fin 3) ≠ j.1 := (mem_inNeighbors_sisEdges_iff.mp j.2).1.symm
      have hβ : sisThreeNodeBeta 0 j.1 = 1 / 4 := by
        change (if (0 : Fin 3) = j.1 then (1 / 2 : ℝ) else 1 / 4) = 1 / 4
        split_ifs with h
        · exact absurd h hj_ne
        · rfl
      rw [sum_sisThreeNodeBeta_boundary j.1, hβ, sisThreeNodeBoundaryState_apply,
        sisThreeNodeBoundaryState_apply, sisThreeNodeGamma_apply]
      norm_num
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe]
    change (inNeighbors sisThreeNodeNetwork.edges 0).card • (-27 / 2000 : ℝ) = -27 / 1000
    rw [card_inNeighbors_sisThreeNode_zero]; norm_num
  have hβ00 : sisThreeNodeBeta 0 0 = 1 / 2 := rfl
  rw [hnbr, sum_sisThreeNodeBeta_boundary 0, sisThreeNodeGamma_apply,
    sisThreeNodeBoundaryState_apply, sisThreeNodeThreshold_zero, hβ00, sisScalarVec_apply]
  change -27 / 1000 + _ + _ + _ + _ + (1 / 10) * (0 : ℝ) + _ = _
  ring

private lemma psi1_sisThreeNode_boundary_zero_eq (η r : ℝ) :
    psi1 sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0)) (fun z ↦ η * z)
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0)
        (sisScalarVec r) =
      (1 / 10) * r - 3 / 50 := by
  change psi1 (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0)) (fun z ↦ η * z)
      (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0)
      (sisScalarVec r) = _
  rw [sisNetwork_psi1_proj, sum_sisThreeNodeBeta_boundary 0, sisThreeNodeGamma_apply,
    sisThreeNodeBoundaryState_apply, sisThreeNodeThreshold_zero, sisScalarVec_apply]
  ring

private lemma sum_neighborEffect_sisThreeNode_boundary_zero (r : ℝ) :
    (∑ j : inNeighbors sisThreeNodeNetwork.edges 0,
      ⟪neighborControlEffect sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) j,
        (WithLp.toLp 2 (fun _ : inNeighbors sisThreeNodeNetwork.edges 0 ↦
          sisScalarVec r) : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0) j⟫_ℝ) =
      (9 / 200) * r := by
  have hconst : ∀ j : inNeighbors sisThreeNodeNetwork.edges 0,
      ⟪neighborControlEffect sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) j,
        sisScalarVec r⟫_ℝ = (9 / 400) * r := fun j ↦ by
    rw [neighborControlEffect_sisThreeNode_boundary_zero j, sisInner_eq_mul,
      sisScalarVec_apply, sisScalarVec_apply]
  change (∑ j : inNeighbors sisThreeNodeNetwork.edges 0,
    ⟪neighborControlEffect sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) j,
      sisScalarVec r⟫_ℝ) = _
  rw [Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, card_inNeighbors_sisThreeNode_zero, nsmul_eq_mul]
  ring

private lemma signedNeighborhoodCompliance_sisThreeNode_boundary_eq (r_m r_N : ℝ) :
    signedNeighborhoodCompliance sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0)
        (WithLp.toLp 2 fun _ ↦ sisScalarVec r_m)
        (WithLp.toLp 2 fun _ ↦ sisScalarVec r_N) =
      (9 / 200) * (r_N - r_m) := by
  rw [signedNeighborhoodCompliance_def]
  have hconst : ∀ j : inNeighbors sisThreeNodeNetwork.edges 0,
      signedNeighborCompliance sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) j
        (sisScalarVec r_m) (sisScalarVec r_N) = (9 / 400) * (r_N - r_m) := fun j ↦ by
    rw [signedNeighborCompliance_def, neighborControlEffect_sisThreeNode_boundary_zero j,
      inner_sub_right, sisInner_eq_mul, sisInner_eq_mul]
    simp only [sisScalarVec_apply]
    ring
  change (∑ j : inNeighbors sisThreeNodeNetwork.edges 0,
    signedNeighborCompliance sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) j
      (sisScalarVec r_m) (sisScalarVec r_N)) = _
  rw [Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, card_inNeighbors_sisThreeNode_zero, nsmul_eq_mul]
  ring

/-- Node-`0` barrier function $h_0(x_0) = \bar{x}_0 - x_{0,0}$ on `sisThreeNodeNetwork`. -/
noncomputable def sis3Barrier0 : NodeState (sisDim 3) 0 → ℝ :=
  sisBarrier (sisThreeNodeThreshold 0)

/-- Two-hop neighborhood projection at node `0` of `sisThreeNodeBoundaryState`. -/
noncomputable def sis3TwoHop0 : TwoHopState sisThreeNodeNetwork.edges (sisDim 3) 0 :=
  twoHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0

/-- One-hop neighborhood projection at node `0` of `sisThreeNodeBoundaryState`. -/
noncomputable def sis3OneHop0 : OneHopState sisThreeNodeNetwork.edges (sisDim 3) 0 :=
  sis3TwoHop0.ofLp.1

/-- Pre-failure admissible control interval $[0, 3/4]$ on `sisThreeNodeNetwork`. -/
noncomputable def sis3PreFailureSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  sisControlSet sisThreeNodePreFailureMax

private lemma sis3TwoHop0_fst : sis3TwoHop0.ofLp.1 = sis3OneHop0 := rfl

private lemma sis3OneHop0_pos : 0 < sis3OneHop0.ofLp.1 0 := by
  change 0 < sisThreeNodeBoundaryState 0; rw [sisThreeNodeBoundaryState_apply]; norm_num

private lemma sis3MinAssistance_mem {r c : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 4)
    (hc : (9 / 400) * r + c = 0) (j : inNeighbors sisThreeNodeNetwork.edges 0) :
    sisScalarVec r ∈ minAssistanceSet sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 j
      sis3PreFailureSet c := by
  rw [mem_minAssistanceSet_iff]
  refine ⟨by change sisScalarVec r ∈ sisControlSet (3 / 4)
             rw [sisScalarVec_mem_sisControlSet_iff]; exact ⟨h0, h1⟩, ?_⟩
  change ⟪neighborControlEffect sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) j,
      sisScalarVec r⟫_ℝ + c = 0
  rw [neighborControlEffect_sisThreeNode_boundary_zero j, sisInner_eq_mul,
    sisScalarVec_apply, sisScalarVec_apply]; exact hc

private lemma psi2_sis3_eq (η κ r_self r_nbr : ℝ) :
    psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0) (fun z ↦ η * z) (fun z ↦ κ * z)
        sis3TwoHop0 (sisScalarVec r_self) (WithLp.toLp 2 fun _ ↦ sisScalarVec r_nbr) =
      (9 / 200) * r_nbr + (-3 / 100 - (3 / 50) * (η + κ) - (1 / 10) * r_self ^ 2 +
        (13 / 200 + (1 / 10) * (η + κ)) * r_self) := by
  change psi2 sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0)) (fun _ ↦ 0)
    (fun z ↦ η * z) (fun z ↦ κ * z)
    (twoHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0)
    (sisScalarVec r_self) (WithLp.toLp 2 fun _ ↦ sisScalarVec r_nbr) = _
  rw [psi2_eq_sum_neighborControlEffect_add_nodeCapability, twoHopProj_fst,
    sum_neighborEffect_sisThreeNode_boundary_zero r_nbr,
    nodeCapability_sisThreeNode_boundary_zero_eq η κ r_self]

/-- Joint intended-domain non-vacuity witness on `sisThreeNodeNetwork` at
`sisThreeNodeBoundaryState` ($x = [1/10, 1/10, 1/10]$) with $\mathcal{U}_i = [0, 3/4]$, $d = 0$,
and resilient linear gains $\eta_0 = \kappa_0 = 3/10$ ($\nu_0 = 3/5 < \nu_0^* = 17/20$):
exhibits exact optimal controls $u_0^* = 3/4$ and $u_0^c = 5/8$, positive margin
$\psi_0^1(\mathbf{x}_0, u_0^c) = 1/400$, exact reserve $\epsilon_0^{\mathrm{exact}} = 7/3200$,
minimum-assistance commitments $\bar{c}_{0j} = -431/32000$ realized by $u_j^m = 431/720 \in
[0, 3/4]$ with $\psi_0^2 = 0$, and non-compliant post-perturbation neighbor controls
$u_j = 399/720 \in [0, 3/4]$ with $\tilde{e}_0 = -1/500 < 0$ and $|\tilde{e}_0| \le 7/3200$,
concluding via `resilience_to_neighbor_noncompliance_of_box` that both $\psi_0^1(\mathbf{x}_0,
u_0^*) \ge 0$ and $\psi_0^2(\mathbf{x}_0^+, u_0^*, u_N, 3/10, 11/20) \ge 0$. -/
theorem sisThreeNode_joint_resilience_witness :
    let uStar := sisScalarVec (3 / 4)
    let u_c := sisScalarVec (5 / 8)
    let cBar : inNeighbors sisThreeNodeNetwork.edges 0 → ℝ := fun _ ↦ -431 / 32000
    let u_m : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0 :=
      WithLp.toLp 2 fun _ ↦ sisScalarVec (431 / 720)
    let u_N : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0 :=
      WithLp.toLp 2 fun _ ↦ sisScalarVec (399 / 720)
    IsLocallyLipschitzNetwork sisThreeNodeNetwork ∧ ContDiff ℝ 2 sis3Barrier0 ∧
      resilienceBoundary sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        sis3OneHop0 sis3PreFailureSet uStar = 17 / 20 ∧
      sisCapabilityMaxControl sisThreeNodeGamma sisThreeNodeBeta 0 (sisThreeNodeThreshold 0)
        sis3OneHop0 (3 / 10 + 3 / 10) sisThreeNodePreFailureMax = u_c ∧
      psi1 sisThreeNodeNetwork 0 sis3Barrier0 (fun z ↦ (3 / 10) * z) sis3OneHop0 u_c = 1 / 400 ∧
      capabilityReserve sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0) sis3OneHop0
        (3 / 10) (3 / 10) (3 / 10) (11 / 20) uStar u_c = 7 / 3200 ∧
      (∀ j, u_m j ∈ minAssistanceSet sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 j
        sis3PreFailureSet (cBar j)) ∧
      psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        (fun z ↦ (3 / 10) * z) (fun z ↦ (3 / 10) * z) sis3TwoHop0 u_c u_m = 0 ∧
      (∀ j, u_N j ∈ sis3PreFailureSet) ∧
      signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m u_N =
        -1 / 500 ∧
      IsNeighborhoodUnderCompliant sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m u_N ∧
      |signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m u_N| ≤
        capabilityReserve sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0) sis3OneHop0
          (3 / 10) (3 / 10) (3 / 10) (11 / 20) uStar u_c ∧
      0 ≤ psi1 sisThreeNodeNetwork 0 sis3Barrier0 (fun z ↦ (3 / 10) * z) sis3OneHop0 uStar ∧
      0 ≤ psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        (fun z ↦ (3 / 10) * z) (fun z ↦ (11 / 20) * z) sis3TwoHop0 uStar u_N := by
  intro uStar u_c cBar u_m u_N
  have huBar_pos : 0 < sisThreeNodePreFailureMax := by
    rw [sisThreeNodePreFailureMax_eq]; norm_num
  have hres_bound : resilienceBoundary sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      sis3OneHop0 sis3PreFailureSet uStar = 17 / 20 :=
    (resilienceBoundary_sisNetwork_eq_sisResilienceThreshold sisThreeNodeGamma
      sisThreeNodeBeta 0 (sisThreeNodeThreshold 0) sis3OneHop0
      sis3OneHop0_pos huBar_pos).trans sisResilienceThreshold_sisThreeNode_boundary_preFailure
  have huc_eq : sisCapabilityMaxControl sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) sis3OneHop0 (3 / 10 + 3 / 10) sisThreeNodePreFailureMax = u_c := by
    have hq : crossLinearTerm (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
        (sisBarrier (sisThreeNodeThreshold 0)) sis3OneHop0 0 = 65 / 1000 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) crossLinearTerm_sisThreeNode_boundary_zero
    have hx1_val : sis3OneHop0.ofLp.1 0 = 1 / 10 := rfl
    change sisScalarVec (min sisThreeNodePreFailureMax (max 0
      ((crossLinearTerm (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
        (sisBarrier (sisThreeNodeThreshold 0)) sis3OneHop0 0 +
          (3 / 10 + 3 / 10) * (sis3OneHop0.ofLp.1 0)) /
        (2 * sis3OneHop0.ofLp.1 0)))) = sisScalarVec (5 / 8)
    rw [sisScalarVec_eq_iff, hq, hx1_val, sisThreeNodePreFailureMax_eq]; norm_num
  have hpsi1_uc : psi1 sisThreeNodeNetwork 0 sis3Barrier0 (fun z ↦ (3 / 10) * z)
      sis3OneHop0 u_c = 1 / 400 :=
    (psi1_sisThreeNode_boundary_zero_eq (3 / 10) (5 / 8)).trans (by norm_num)
  have hcap_res : capabilityReserve sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      sis3OneHop0 (3 / 10) (3 / 10) (3 / 10) (11 / 20) uStar u_c = 7 / 3200 := by
    rw [← sis3TwoHop0_fst, ← nodeCapability_linear_sub_eq_capabilityReserve sisThreeNodeNetwork 0
      sis3Barrier0 (fun _ ↦ 0) (3 / 10) (3 / 10) (3 / 10) (11 / 20) sis3TwoHop0 uStar u_c]
    exact ((congrArg₂ (· - ·)
      (nodeCapability_sisThreeNode_boundary_zero_eq (3 / 10) (11 / 20) (3 / 4))
      (nodeCapability_sisThreeNode_boundary_zero_eq (3 / 10) (3 / 10) (5 / 8)))).trans (by norm_num)
  have hum_mem : ∀ j, u_m j ∈ minAssistanceSet sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 j sis3PreFailureSet (cBar j) :=
    fun j ↦ sis3MinAssistance_mem (by norm_num) (by norm_num) (by norm_num) j
  have hpsi2_bal : psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      (fun z ↦ (3 / 10) * z) (fun z ↦ (3 / 10) * z) sis3TwoHop0 u_c u_m = 0 :=
    (psi2_sis3_eq (3 / 10) (3 / 10) (5 / 8) (431 / 720)).trans (by norm_num)
  have huN_mem : ∀ j, u_N j ∈ sis3PreFailureSet := fun _ ↦ by
    change sisScalarVec (399 / 720) ∈ sisControlSet (3 / 4)
    rw [sisScalarVec_mem_sisControlSet_iff]; norm_num
  have hcomp_val : signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 u_m u_N = -1 / 500 :=
    (signedNeighborhoodCompliance_sisThreeNode_boundary_eq (431 / 720) (399 / 720)).trans
      (by norm_num)
  have hunder : IsNeighborhoodUnderCompliant sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 u_m u_N := by rw [isNeighborhoodUnderCompliant_iff, hcomp_val]; norm_num
  have hbound : |signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 u_m u_N| ≤
      capabilityReserve sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        sis3OneHop0 (3 / 10) (3 / 10) (3 / 10) (11 / 20) uStar u_c := by
    rw [hcomp_val, hcap_res]; norm_num
  have hbox_uStar : boxTrueMaximizer
      (lieActuationH sisThreeNodeNetwork 0 sis3Barrier0 sis3TwoHop0.ofLp.1.ofLp.1)
      (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ sisThreeNodePreFailureMax) = uStar :=
    boxTrueMaximizer_sisNetwork_eq sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) sisThreeNodePreFailureMax sis3OneHop0_pos
  have hbox_res : resilienceBoundary sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      sis3TwoHop0.ofLp.1
      (boxControlSet (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ sisThreeNodePreFailureMax))
      (boxTrueMaximizer (lieActuationH sisThreeNodeNetwork 0 sis3Barrier0
        sis3TwoHop0.ofLp.1.ofLp.1)
        (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ sisThreeNodePreFailureMax)) = 17 / 20 := by
    rw [hbox_uStar, sis3TwoHop0_fst, ← sisControlSet_eq_boxControlSet]
    exact hres_bound
  have huc_box : u_c ∈ boxControlSet (fun _ : Fin 1 ↦ 0)
      (fun _ : Fin 1 ↦ sisThreeNodePreFailureMax) := by
    rw [← sisControlSet_eq_boxControlSet]; change sisScalarVec (5 / 8) ∈ sisControlSet (3 / 4)
    rw [sisScalarVec_mem_sisControlSet_iff]; norm_num
  have hκStar_eq : (17 / 20 : ℝ) - 3 / 10 = 11 / 20 := by norm_num
  have hturnkey := resilience_to_neighbor_noncompliance_of_box sisThreeNodeNetwork 0
    sis3Barrier0 sis3TwoHop0
    (lo := fun _ : Fin 1 ↦ 0) (hi := fun _ : Fin 1 ↦ sisThreeNodePreFailureMax)
    (LocallyLipschitz.const 0)
    (allEntriesNonzero_lieActuationH_sisNetwork sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) sis3OneHop0_pos)
    huc_box (by rw [hbox_res]; norm_num : (3 / 10 : ℝ) + 3 / 10 ≤ _)
    (by rw [sis3TwoHop0_fst, hpsi1_uc]; norm_num)
    (by rw [hpsi2_bal]) (by rw [sis3TwoHop0_fst]; exact hunder)
    (by rw [hbox_res, hbox_uStar, hκStar_eq, sis3TwoHop0_fst]; exact hbound)
  dsimp only at hturnkey
  have hpsi1_star : 0 ≤ psi1 sisThreeNodeNetwork 0 sis3Barrier0 (fun z ↦ (3 / 10) * z)
      sis3OneHop0 uStar := by
    have hraw := hturnkey.2.1; rw [hbox_uStar, sis3TwoHop0_fst] at hraw; exact hraw
  have hpsi2_star : 0 ≤ psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      (fun z ↦ (3 / 10) * z) (fun z ↦ (11 / 20) * z) sis3TwoHop0 uStar u_N := by
    have hraw := hturnkey.2.2
    rw [hbox_res, hbox_uStar, hκStar_eq] at hraw; exact hraw
  exact ⟨isLocallyLipschitzNetwork_sisNetwork _ _,
    (contDiff_sisBarrier (sisThreeNodeThreshold 0)).of_le (by simp),
    hres_bound, huc_eq, hpsi1_uc, hcap_res, hum_mem, hpsi2_bal, huN_mem, hcomp_val, hunder,
    hbound, hpsi1_star, hpsi2_star⟩

/-- Non-resilient large-gain regime on `sisThreeNodeNetwork` ($\eta_0 = 10$, $\kappa_0 = 1$,
$\nu_0 = 11 > \nu_0^* = 17/20$): $u_0^c = u_0^* = 3/4$, `capabilityReserve` vanishes identically,
and at zero collaborative surplus $\psi_0^2(\mathbf{x}_0^+, u_0^c, u_m) = 0$, every strictly
under-compliant neighbor control profile $u_N$ violates $\psi_0^2 \ge 0$ across all
$u_0 \in [0, 3/4]$. -/
theorem sisThreeNode_large_nu_zero_resilience :
    let uStar := sisScalarVec (3 / 4)
    sisResilienceThreshold sisThreeNodeGamma sisThreeNodeBeta 0 (sisThreeNodeThreshold 0)
        sis3OneHop0 sisThreeNodePreFailureMax < 10 + 1 ∧
      sisCapabilityMaxControl sisThreeNodeGamma sisThreeNodeBeta 0 (sisThreeNodeThreshold 0)
        sis3OneHop0 (10 + 1) sisThreeNodePreFailureMax = uStar ∧
      capabilityReserve sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        sis3OneHop0 10 1 10 1 uStar uStar = 0 ∧
      ∀ u_m u_N : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0,
        psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
          (fun z ↦ 10 * z) (fun z ↦ 1 * z) sis3TwoHop0 uStar u_m = 0 →
        IsNeighborhoodUnderCompliant sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m u_N →
        ∀ u0 ∈ sis3PreFailureSet,
          psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
            (fun z ↦ 10 * z) (fun z ↦ 1 * z) sis3TwoHop0 u0 u_N < 0 := by
  intro uStar
  have huBar_pos : 0 < sisThreeNodePreFailureMax := by
    rw [sisThreeNodePreFailureMax_eq]; norm_num
  have hgt : sisResilienceThreshold sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) sis3OneHop0 sisThreeNodePreFailureMax < 10 + 1 := by
    have hthresh : sisResilienceThreshold sisThreeNodeGamma sisThreeNodeBeta 0
        (sisThreeNodeThreshold 0) sis3OneHop0 sisThreeNodePreFailureMax = 17 / 20 :=
      sisResilienceThreshold_sisThreeNode_boundary_preFailure
    rw [hthresh]; norm_num
  have huc_eq : sisCapabilityMaxControl sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) sis3OneHop0 (10 + 1) sisThreeNodePreFailureMax = uStar :=
    (sisCapabilityMaxControl_eq_sisLinearMaxControl_iff sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) sis3OneHop0 sis3OneHop0_pos huBar_pos (by norm_num)).mpr hgt.le
  have hmax_quad : IsMaxOn (quadCapabilityObjective sisThreeNodeNetwork 0 sis3Barrier0
      (fun _ ↦ 0) sis3TwoHop0.ofLp.1 (10 + 1)) sis3PreFailureSet uStar := by
    refine (isMaxOn_nodeCapability_linear_iff_quadCapabilityObjective sisThreeNodeNetwork 0
      sis3Barrier0 (fun _ ↦ 0) 10 1 sis3TwoHop0 sis3PreFailureSet uStar).mp ?_
    rw [isMaxOn_iff]; intro u hu
    have huniq := sisCapabilityMaxControl_unique_max sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) 10 1 sis3TwoHop0 sis3OneHop0_pos huBar_pos.le
    dsimp only at huniq
    by_cases hne : u = uStar
    · subst hne; exact le_rfl
    · exact (huc_eq ▸ huniq.2 u hu (huc_eq.symm ▸ hne)).le
  refine ⟨hgt, huc_eq,
    capabilityReserve_self_eq_zero sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      sis3OneHop0 10 1 uStar, ?_⟩
  intro u_m u_N hbal hunder u0 hu0
  refine not_psi2_nonneg_of_gt_capabilityReserve sisThreeNodeNetwork 0 sis3Barrier0
    (fun _ ↦ 0) 10 1 10 1 sis3TwoHop0 hbal hmax_quad (by rw [sis3TwoHop0_fst]; exact hunder) ?_
    u0 hu0
  rw [capabilityReserve_self_eq_zero, sis3TwoHop0_fst]
  exact abs_pos.mpr (isNeighborhoodUnderCompliant_iff.mp hunder).ne

end SISResilienceAndNonVacuity

/-! ### 4. Standing-Assumption-Compliant Counterexamples for Errata -/

section ErrataCounterexamples

private lemma paperErrorTolerance_sisThreeNode_boundary_eq (ν₀ νStar rStar r_c : ℝ) :
    paperErrorTolerance sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0)) (fun _ ↦ 0)
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0)
        ν₀ νStar (sisScalarVec rStar) (sisScalarVec r_c) =
      -(1 / 10) * (rStar - r_c) ^ 2 + (13 / 200) * (rStar - r_c) +
        (1 / 10) * νStar * rStar - (1 / 10) * ν₀ * r_c := by
  rw [paperErrorTolerance_def]
  have hq : quadFormEval
      (lieActuationSqH sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0).ofLp.1)
      (sisScalarVec rStar - sisScalarVec r_c) = -(1 / 10) * (rStar - r_c) ^ 2 := by
    change quadFormEval
      (lieActuationSqH (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
        (sisBarrier (sisThreeNodeThreshold 0)) (sisNetState sisThreeNodeBoundaryState 0))
      (sisScalarVec rStar - sisScalarVec r_c) = _
    rw [quadFormEval_lieActuationSqH_sisNetwork, sisNetState_apply, PiLp.sub_apply,
      sisScalarVec_apply, sisScalarVec_apply, sisScalarVec_apply, sisThreeNodeBoundaryState_apply]
  have hact : lieActuationH sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0).ofLp.1 =
      sisScalarVec (1 / 10) := lieActuationH_sisThreeNode_boundary_zero
  rw [hq, crossLinearTerm_sisThreeNode_boundary_zero, hact]
  simp only [sub_self, inner_zero_right, inner_sub_right, sisInner_eq_mul, sisScalarVec_apply]
  ring

/-- Counterexample on `sisThreeNodeNetwork` at `sisThreeNodeBoundaryState` witnessing the sign
inversion in `paperNeighborhoodCompliance`:
(1) when incoming neighbors reduce healing from $u_j^m = 431/720$ to $u_j = 271/720$ in
$[0, 3/4]$, `paperNeighborhoodCompliance` is $+1/100 > 0$ (not $< 0$) while
`IsNeighborhoodUnderCompliant` holds ($\tilde{e}_0 = -1/100 < 0$) and $\psi_0^2 < 0$ for all
$u_0 \in [0, 3/4]$;
(2) conversely, at $\eta_0 = \kappa_0 = 2/5$ ($\nu_0 = 4/5 \le \nu_0^* = 17/20$), when neighbors
over-assist with $u_j = 3/4 > u_j^m = 407/720$ in $[0, 3/4]$, `paperNeighborhoodCompliance` is
$-133/16000 < 0$ with magnitude strictly exceeding `paperErrorTolerance` ($117/16000$), yet
collaborative safety $\psi_0^2 \ge 0$ holds strictly. -/
theorem counterexample_eq24_sign_on_sisThreeNode :
    let uStar := sisScalarVec (3 / 4)
    let u_m₁ : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0 :=
      WithLp.toLp 2 fun _ ↦ sisScalarVec (431 / 720)
    let u_under : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0 :=
      WithLp.toLp 2 fun _ ↦ sisScalarVec (271 / 720)
    let u_c₂ := sisScalarVec (29 / 40)
    let u_m₂ : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0 :=
      WithLp.toLp 2 fun _ ↦ sisScalarVec (407 / 720)
    let u_over : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0 :=
      WithLp.toLp 2 fun _ ↦ sisScalarVec (3 / 4)
    IsLocallyLipschitzNetwork sisThreeNodeNetwork ∧ ContDiff ℝ 2 sis3Barrier0 ∧
      IsClosed sis3PreFailureSet ∧
      AllEntriesNonzero (lieActuationH sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0.ofLp.1) ∧
      (∀ j, u_m₁ j ∈ minAssistanceSet sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 j
        sis3PreFailureSet (-431 / 32000) ∧ u_under j ∈ sis3PreFailureSet ∧ u_under j 0 < u_m₁ j 0) ∧
      paperNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m₁ u_under =
        1 / 100 ∧
      0 < paperNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m₁ u_under ∧
      IsNeighborhoodUnderCompliant sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m₁ u_under ∧
      (∀ u0 ∈ sis3PreFailureSet, psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        (fun z ↦ (3 / 10) * z) (fun z ↦ (11 / 20) * z) sis3TwoHop0 u0 u_under < 0) ∧
      (∀ j, u_m₂ j ∈ minAssistanceSet sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 j
        sis3PreFailureSet (-407 / 32000) ∧ u_over j ∈ sis3PreFailureSet) ∧
      psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        (fun z ↦ (2 / 5) * z) (fun z ↦ (2 / 5) * z) sis3TwoHop0 u_c₂ u_m₂ = 0 ∧
      paperNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m₂ u_over =
        -133 / 16000 ∧
      paperErrorTolerance sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0) sis3OneHop0
          (2 / 5 + 2 / 5) (17 / 20) uStar u_c₂ <
        |paperNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m₂ u_over| ∧
      0 < psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        (fun z ↦ (2 / 5) * z) (fun z ↦ (9 / 20) * z) sis3TwoHop0 uStar u_over := by
  intro uStar u_m₁ u_under u_c₂ u_m₂ u_over
  have hcomp₁_signed : signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 u_m₁ u_under = -1 / 100 :=
    (signedNeighborhoodCompliance_sisThreeNode_boundary_eq (431 / 720) (271 / 720)).trans
      (by norm_num)
  have hcomp₁_paper : paperNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 u_m₁ u_under = 1 / 100 := by
    linarith [signedNeighborhoodCompliance_eq_neg_paperNeighborhoodCompliance sisThreeNodeNetwork 0
      sis3Barrier0 sis3OneHop0 u_m₁ u_under]
  have hum₁ : ∀ j, u_m₁ j ∈ minAssistanceSet sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 j sis3PreFailureSet (-431 / 32000) ∧
      u_under j ∈ sis3PreFailureSet ∧ u_under j 0 < u_m₁ j 0 := fun j ↦
    ⟨sis3MinAssistance_mem (by norm_num) (by norm_num) (by norm_num) j,
     by change sisScalarVec (271 / 720) ∈ sisControlSet (3 / 4)
        rw [sisScalarVec_mem_sisControlSet_iff]; norm_num,
     by change (271 / 720 : ℝ) < 431 / 720; norm_num⟩
  have hviol₁ : ∀ u0 ∈ sis3PreFailureSet, psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      (fun z ↦ (3 / 10) * z) (fun z ↦ (11 / 20) * z) sis3TwoHop0 u0 u_under < 0 := fun u0 _ ↦ by
    rw [← sisScalarVec_coord_zero u0, psi2_sis3_eq (3 / 10) (11 / 20) (u0 0) (271 / 720)]
    nlinarith [sq_nonneg (u0 0 - 3 / 4)]
  have hum₂ : ∀ j, u_m₂ j ∈ minAssistanceSet sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 j sis3PreFailureSet (-407 / 32000) ∧ u_over j ∈ sis3PreFailureSet := fun j ↦
    ⟨sis3MinAssistance_mem (by norm_num) (by norm_num) (by norm_num) j,
     by change sisScalarVec (3 / 4) ∈ sisControlSet (3 / 4)
        rw [sisScalarVec_mem_sisControlSet_iff]; norm_num⟩
  have hbal₂ : psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      (fun z ↦ (2 / 5) * z) (fun z ↦ (2 / 5) * z) sis3TwoHop0 u_c₂ u_m₂ = 0 :=
    (psi2_sis3_eq (2 / 5) (2 / 5) (29 / 40) (407 / 720)).trans (by norm_num)
  have hcomp₂_signed : signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 u_m₂ u_over = 133 / 16000 :=
    (signedNeighborhoodCompliance_sisThreeNode_boundary_eq (407 / 720) (3 / 4)).trans (by norm_num)
  have hcomp₂_paper : paperNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 u_m₂ u_over = -133 / 16000 := by
    linarith [signedNeighborhoodCompliance_eq_neg_paperNeighborhoodCompliance sisThreeNodeNetwork 0
      sis3Barrier0 sis3OneHop0 u_m₂ u_over]
  have htol₂ : paperErrorTolerance sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      sis3OneHop0 (2 / 5 + 2 / 5) (17 / 20) uStar u_c₂ = 117 / 16000 :=
    (paperErrorTolerance_sisThreeNode_boundary_eq (2 / 5 + 2 / 5) (17 / 20) (3 / 4) (29 / 40)).trans
      (by norm_num)
  have hpsi2_over : 0 < psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      (fun z ↦ (2 / 5) * z) (fun z ↦ (9 / 20) * z) sis3TwoHop0 uStar u_over := by
    rw [psi2_sis3_eq (2 / 5) (9 / 20) (3 / 4) (3 / 4)]; norm_num
  exact ⟨isLocallyLipschitzNetwork_sisNetwork _ _,
    (contDiff_sisBarrier (sisThreeNodeThreshold 0)).of_le (by simp),
    isClosed_sisControlSet _,
    allEntriesNonzero_lieActuationH_sisNetwork sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) sis3OneHop0_pos,
    hum₁, hcomp₁_paper, by rw [hcomp₁_paper]; norm_num,
    by rw [isNeighborhoodUnderCompliant_iff, hcomp₁_signed]; norm_num,
    hviol₁, hum₂, hbal₂, hcomp₂_paper,
    by rw [htol₂, hcomp₂_paper]; norm_num, hpsi2_over⟩

/-- Counterexample on `sisThreeNodeNetwork` at `sisThreeNodeBoundaryState` with
$\eta_0 = \kappa_0 = 3/10$ ($\nu_0 = 3/5 \le \nu_0^* = 17/20$), $\mathcal{U}_i = [0, 3/4]$, and
$d = 0$, proving that `paperErrorTolerance` ($21/640$) strictly overestimates node `0`'s true
resilience ($7/3200$): when $u_j^m = 431/720 \in \mathrm{minAssistanceSet}$ and
$u_j = 271/720 \in [0, 3/4]$, every standing assumption holds and
$|\tilde{e}_0| = 1/100 \le 21/640$, yet $\psi_0^2 < 0$ for every $u_0 \in [0, 3/4]$ both at
$(\eta_0, \kappa_0) = (3/10, 3/10)$ and for every nonnegative gain split
$\eta_0^* + \kappa_0^* = 17/20$. -/
theorem counterexample_thm1_eq25_overestimate_on_sisThreeNode :
    let uStar := sisScalarVec (3 / 4)
    let u_c := sisScalarVec (5 / 8)
    let u_m : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0 :=
      WithLp.toLp 2 fun _ ↦ sisScalarVec (431 / 720)
    let u_N : InNeighborControl sisThreeNodeNetwork.edges (sisDim 3) 0 :=
      WithLp.toLp 2 fun _ ↦ sisScalarVec (271 / 720)
    IsLocallyLipschitzNetwork sisThreeNodeNetwork ∧ ContDiff ℝ 2 sis3Barrier0 ∧
      LocallyLipschitz (fun _ : ControlVec (sisDim 3) 0 ↦ (0 : ControlVec (sisDim 3) 0)) ∧
      IsClosed sis3PreFailureSet ∧ IsCompact sis3PreFailureSet ∧
      AllEntriesNonzero (lieActuationH sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0.ofLp.1) ∧
      3 / 10 + 3 / 10 ≤ resilienceBoundary sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        sis3OneHop0 sis3PreFailureSet uStar ∧
      (∀ j, u_m j ∈ minAssistanceSet sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 j
        sis3PreFailureSet (-431 / 32000) ∧ u_N j ∈ sis3PreFailureSet) ∧
      psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        (fun z ↦ (3 / 10) * z) (fun z ↦ (3 / 10) * z) sis3TwoHop0 u_c u_m = 0 ∧
      IsNeighborhoodUnderCompliant sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m u_N ∧
      paperErrorTolerance sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0) sis3OneHop0
        (3 / 10 + 3 / 10) (17 / 20) uStar u_c = 21 / 640 ∧
      |signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m u_N| =
        1 / 100 ∧
      |signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0 sis3OneHop0 u_m u_N| ≤
        paperErrorTolerance sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0) sis3OneHop0
          (3 / 10 + 3 / 10) (17 / 20) uStar u_c ∧
      (∀ u0 ∈ sis3PreFailureSet, ∀ ηStar κStar : ℝ, 0 ≤ ηStar → 0 ≤ κStar →
        ηStar + κStar = 17 / 20 →
        psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
          (fun z ↦ ηStar * z) (fun z ↦ κStar * z) sis3TwoHop0 u0 u_N < 0) ∧
      (∀ u0 ∈ sis3PreFailureSet, psi2 sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
        (fun z ↦ (3 / 10) * z) (fun z ↦ (3 / 10) * z) sis3TwoHop0 u0 u_N < 0) := by
  intro uStar u_c u_m u_N
  have hw := sisThreeNode_joint_resilience_witness
  dsimp only at hw
  have hcomp_val : signedNeighborhoodCompliance sisThreeNodeNetwork 0 sis3Barrier0
      sis3OneHop0 u_m u_N = -1 / 100 :=
    (signedNeighborhoodCompliance_sisThreeNode_boundary_eq (431 / 720) (271 / 720)).trans
      (by norm_num)
  have htol_val : paperErrorTolerance sisThreeNodeNetwork 0 sis3Barrier0 (fun _ ↦ 0)
      sis3OneHop0 (3 / 10 + 3 / 10) (17 / 20) uStar u_c = 21 / 640 :=
    (paperErrorTolerance_sisThreeNode_boundary_eq (3 / 10 + 3 / 10) (17 / 20) (3 / 4) (5 / 8)).trans
      (by norm_num)
  refine ⟨hw.1, hw.2.1, LocallyLipschitz.const 0, isClosed_sisControlSet _,
    isCompact_sisControlSet _,
    allEntriesNonzero_lieActuationH_sisNetwork sisThreeNodeGamma sisThreeNodeBeta 0
      (sisThreeNodeThreshold 0) sis3OneHop0_pos,
    by rw [hw.2.2.1]; norm_num,
    fun j ↦ ⟨hw.2.2.2.2.2.2.1 j, by
      change sisScalarVec (271 / 720) ∈ sisControlSet (3 / 4)
      rw [sisScalarVec_mem_sisControlSet_iff]; norm_num⟩,
    hw.2.2.2.2.2.2.2.1,
    by rw [isNeighborhoodUnderCompliant_iff, hcomp_val]; norm_num,
    htol_val, by rw [hcomp_val]; norm_num, by rw [hcomp_val, htol_val]; norm_num, ?_, ?_⟩
  · intro u0 _ ηStar κStar _ _ hsum
    rw [← sisScalarVec_coord_zero u0, psi2_sis3_eq ηStar κStar (u0 0) (271 / 720), hsum]
    nlinarith [sq_nonneg (u0 0 - 3 / 4)]
  · intro u0 _
    rw [← sisScalarVec_coord_zero u0, psi2_sis3_eq (3 / 10) (3 / 10) (u0 0) (271 / 720)]
    nlinarith [sq_nonneg (u0 0 - 5 / 8)]

/-- Concrete 2-node scalar `ControlAffineNetwork` counterexample (`sisNetwork` with
$\gamma = [1/2, 1/2]$, $\beta_{ij} = 1$, $\bar{x}_0 = 1$, $x = [1, 1]$, $d = 0$, and compact box
$\mathcal{U}_0 = [-2, -1]$) realizing $\mathcal{L}_{g_0} h_0(x_0) = 1$, $Q_0(x_0) = -1$,
$q_0(\mathbf{x}_0) = -3$, $\nu_0 = 0 \le \nu_0^* = 1$, $u_0^* = -1$, and $u_0^c = -3/2$:
satisfies every standing regularity and non-vanishing assumption, yet simultaneously refutes
unconditional capability monotonicity ($c_0(\mathbf{x}_0^+, u_0^*, \eta^*, \kappa^*) <
c_0(\mathbf{x}_0^+, u_0^c, 0, 0)$ whenever $\eta^* + \kappa^* = 1$, because
$\psi_0^1(\mathbf{x}_0, u_0^c) = -1 < 0$) and exhibits a strictly negative `paperErrorTolerance`
equal to $-11/4 < 0$. -/
theorem counterexample_thm1_eq26_negative_rhs :
    let γ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let net := sisNetwork γ β
    let h0 := sisBarrier (n := 2) (i := 0) 1
    let xVec : Fin 2 → ℝ := fun _ ↦ 1
    let x2 := twoHopProj net.edges (sisNetState xVec) 0
    let x1 := x2.ofLp.1
    let Ubar := boxControlSet (fun _ : Fin 1 ↦ (-2 : ℝ)) (fun _ : Fin 1 ↦ (-1 : ℝ))
    let uStar := sisScalarVec (-1)
    let u_c := sisScalarVec (-3 / 2)
    IsLocallyLipschitzNetwork net ∧ ContDiff ℝ 2 h0 ∧
      LocallyLipschitz (fun _ : ControlVec (sisDim 2) 0 ↦ (0 : ControlVec (sisDim 2) 0)) ∧
      IsCompact Ubar ∧ IsClosed Ubar ∧ sisNetState xVec 0 ∈ nodeSafeSet h0 ∧
      AllEntriesNonzero (lieActuationH net 0 h0 x1.ofLp.1) ∧
      lieActuationH net 0 h0 x1.ofLp.1 = sisScalarVec 1 ∧
      lieActuationSqH net 0 h0 x1.ofLp.1 0 0 = -1 ∧
      crossLinearTerm net 0 h0 x1 = sisScalarVec (-3) ∧
      boxTrueMaximizer (lieActuationH net 0 h0 x1.ofLp.1)
        (fun _ : Fin 1 ↦ -2) (fun _ : Fin 1 ↦ -1) = uStar ∧
      resilienceBoundary net 0 h0 (fun _ ↦ 0) x1 Ubar uStar = 1 ∧
      u_c ∈ Ubar ∧ IsMaxOn (quadCapabilityObjective net 0 h0 (fun _ ↦ 0) x1 0) Ubar u_c ∧
      (∀ ηStar κStar : ℝ, ηStar + κStar = 1 →
        nodeCapability net 0 h0 (fun _ ↦ 0) (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar <
          nodeCapability net 0 h0 (fun _ ↦ 0) (fun z ↦ 0 * z) (fun z ↦ 0 * z) x2 u_c) ∧
      paperErrorTolerance net 0 h0 (fun _ ↦ 0) x1 0 1 uStar u_c = -11 / 4 ∧
      paperErrorTolerance net 0 h0 (fun _ ↦ 0) x1 0 1 uStar u_c < 0 := by
  intro γ β net h0 xVec x2 x1 Ubar uStar u_c
  have hx0_pos : 0 < x1.ofLp.1 0 := by change 0 < (1 : ℝ); norm_num
  have hv := allEntriesNonzero_lieActuationH_sisNetwork γ β 0 1 hx0_pos
  have hact0 : lieActuationH net 0 h0 x1.ofLp.1 = sisScalarVec 1 := by
    dsimp only [net, h0, x1, x2]
    rw [lieActuationH_sisNetwork, twoHopProj_fst, oneHopProj_fst, sisNetState_apply,
      sisScalarVec_apply]
  have hQ0 : lieActuationSqH net 0 h0 x1.ofLp.1 0 0 = -1 := by
    dsimp only [net, h0, x1, x2]
    rw [lieActuationSqH_sisNetwork_apply, twoHopProj_fst, oneHopProj_fst, sisNetState_apply,
      sisScalarVec_apply]
  have hq0 : crossLinearTerm net 0 h0 x1 = sisScalarVec (-3) := by
    change crossLinearTerm (sisNetwork γ β) 0 (sisBarrier 1)
      (oneHopProj (sisEdges β) (sisNetState xVec) 0) = _
    rw [crossLinearTerm_sisNetwork_proj, Fin.sum_univ_two, sisScalarVec_eq_iff]
    dsimp only [γ, β, xVec]; norm_num
  have hdrift0 : lieDriftH net 0 h0 x1 = 1 / 2 := by
    change lieDriftH (sisNetwork γ β) 0 (sisBarrier 1)
      (oneHopProj (sisEdges β) (sisNetState xVec) 0) = _
    rw [lieDriftH_sisNetwork_proj, Fin.sum_univ_two]
    dsimp only [γ, β, xVec]; norm_num
  have hquad0 : ∀ u : ControlVec (sisDim 2) 0,
      quadFormEval (lieActuationSqH net 0 h0 x1.ofLp.1) u = -(u 0) ^ 2 := fun u ↦ by
    dsimp only [net, h0, x1, x2]
    rw [quadFormEval_lieActuationSqH_sisNetwork, twoHopProj_fst, oneHopProj_fst, sisNetState_apply,
      sisScalarVec_apply]
    dsimp only [xVec]; ring
  have huStar_box : boxTrueMaximizer (lieActuationH net 0 h0 x1.ofLp.1)
      (fun _ : Fin 1 ↦ -2) (fun _ : Fin 1 ↦ -1) = uStar := by
    ext m; fin_cases m; rw [boxTrueMaximizer_apply, hact0, sisScalarVec_apply, sisScalarVec_apply]
    norm_num
  have hquad_eval : ∀ (ν : ℝ) (u : ControlVec (sisDim 2) 0),
      quadCapabilityObjective net 0 h0 (fun _ ↦ 0) x1 ν u = -(u 0) ^ 2 + (-3 + ν) * (u 0) :=
    fun ν u ↦ by
      rw [quadCapabilityObjective_eq_base_add_nu, baseCapabilityObjective_def,
        hquad0 u, hq0, hact0, inner_zero_right, sisInner_eq_mul, sisInner_eq_mul]
      simp only [sisScalarVec_apply]; ring
  have hres_eq_one : resilienceBoundary net 0 h0 (fun _ ↦ 0) x1 Ubar uStar = 1 := by
    have hleast_box := isLeast_resilienceBoundary_of_box net 0 h0 x1
      (fun _ : Fin 1 ↦ -2) (fun _ : Fin 1 ↦ -1) (LocallyLipschitz.const 0) hv
    rw [huStar_box] at hleast_box
    refine hleast_box.unique ⟨⟨zero_le_one, ?_⟩, ?_⟩
    · rw [isMaxOn_iff]; intro u hu
      have hbounds := (mem_boxControlSet_iff.mp hu) 0
      rw [hquad_eval 1 u, hquad_eval 1 uStar, sisScalarVec_apply]
      nlinarith [hbounds.1, hbounds.2]
    · rintro ν ⟨hν0, hmax⟩
      by_contra hlt; push Not at hlt
      let u_test : ControlVec (sisDim 2) 0 := sisScalarVec ((ν - 3) / 2)
      have hu_test : u_test ∈ Ubar := by
        rw [mem_boxControlSet_iff]; intro m; fin_cases m
        rw [sisScalarVec_apply]; constructor <;> linarith
      have hle := isMaxOn_iff.mp hmax u_test hu_test
      rw [hquad_eval ν u_test, hquad_eval ν uStar, sisScalarVec_apply, sisScalarVec_apply] at hle
      nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
  have huc_mem : u_c ∈ Ubar := by
    rw [mem_boxControlSet_iff]; intro m; fin_cases m; rw [sisScalarVec_apply]; norm_num
  have huc_max : IsMaxOn (quadCapabilityObjective net 0 h0 (fun _ ↦ 0) x1 0) Ubar u_c := by
    rw [isMaxOn_iff]; intro u _
    rw [hquad_eval 0 u, hquad_eval 0 u_c, sisScalarVec_apply]
    nlinarith [sq_nonneg (u 0 + 3 / 2)]
  have hcap_lt : ∀ ηStar κStar : ℝ, ηStar + κStar = 1 →
      nodeCapability net 0 h0 (fun _ ↦ 0) (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar <
        nodeCapability net 0 h0 (fun _ ↦ 0) (fun z ↦ 0 * z) (fun z ↦ 0 * z) x2 u_c := by
    intro ηStar κStar hsum
    have hdiff := nodeCapability_linear_sub_eq_capabilityReserve net 0 h0 (fun _ ↦ 0)
      0 0 ηStar κStar x2 uStar u_c
    have hh0_zero : h0 x1.ofLp.1 = 0 := by
      dsimp only [h0, x1, x2, xVec]
      rw [twoHopProj_fst, oneHopProj_fst, sisNetState_apply, sisBarrier_apply, sisScalarVec_apply,
        sub_self]
    have hres_val : capabilityReserve net 0 h0 (fun _ ↦ 0) x1 0 0 ηStar κStar uStar u_c =
        -3 / 4 := by
      rw [capabilityReserve_def, hquad0 uStar, hquad0 u_c, hq0, hact0, hdrift0, hh0_zero, hsum]
      dsimp only [uStar, u_c]
      simp only [sub_self, inner_zero_right, inner_sub_right, sisInner_eq_mul, sisScalarVec_apply]
      norm_num
    change nodeCapability net 0 h0 (fun _ ↦ 0) (fun z ↦ ηStar * z) (fun z ↦ κStar * z) x2 uStar <
      nodeCapability net 0 h0 (fun _ ↦ 0) (fun z ↦ 0 * z) (fun z ↦ 0 * z) x2 u_c
    linarith
  have htol_neg : paperErrorTolerance net 0 h0 (fun _ ↦ 0) x1 0 1 uStar u_c = -11 / 4 := by
    rw [paperErrorTolerance_def, hquad0 (uStar - u_c), hq0, hact0]
    dsimp only [uStar, u_c]
    simp only [sub_self, inner_zero_right, inner_sub_right, sisInner_eq_mul, PiLp.sub_apply,
      sisScalarVec_apply]
    norm_num
  exact ⟨isLocallyLipschitzNetwork_sisNetwork γ β, (contDiff_sisBarrier 1).of_le (by simp),
    LocallyLipschitz.const 0, isCompact_boxControlSet _ _, isClosed_boxControlSet _ _,
    by rw [mem_nodeSafeSet_iff, sisNetState_apply]; dsimp only [h0, xVec]; simp,
    hv, hact0, hQ0, hq0, huStar_box, hres_eq_one, huc_mem, huc_max, hcap_lt, htol_neg,
    by rw [htol_neg]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2410_16280
