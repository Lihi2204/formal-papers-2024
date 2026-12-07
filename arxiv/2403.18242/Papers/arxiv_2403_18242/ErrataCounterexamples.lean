module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18242.BackgroundFieldExpansion
public import Papers.arxiv_2403_18242.ChernSimonsBoundary
public import Papers.arxiv_2403_18242.ChernSimonsDeformations
public import Papers.arxiv_2403_18242.Defs
public import Papers.arxiv_2403_18242.FeynmanDimReg
public import Papers.arxiv_2403_18242.PerturbativeTTn

import Papers.arxiv_2403_18242.ClassicalLorentz
import Papers.arxiv_2403_18242.StressTensorAndSelfDuality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-!
# Counterexamples for Verified Discrepancies in `arXiv:2403.18242v3`

Genuine-carrier counterexamples under all standing assumptions of
*Flows in the Space of Interacting Chiral Boson Theories* (`arXiv:2403.18242v3`), paired with the
repaired statements proved across the main modules and documented under `## Formalization Notes`
in `README.md`. All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_18242.erratum_rootTT_flow_sign_modMax`,
  `Papers.arxiv_2403_18242.erratum_rootTT_flow_sign_general`:
  disproof of the minus sign in $\partial_\gamma V = -\mathcal{R}$ for the closed-form solution
  with $+\sinh(\gamma)\sqrt{S^2 - P^2}$.
- `Papers.arxiv_2403_18242.erratum_cs_eucl_vielbein_norm`:
  disproof of the flat-space reduction of the printed $1/(4 D)$ factor in the Euclidean
  vielbein-coupled Chern-Simons invariants.
- `Papers.arxiv_2403_18242.erratum_background_Q2_and_P_tensor`:
  disproof of the printed $(4, -8, 16)$ formula for $\mathcal{Q}_2$ and negated
  $P_{\mu\nu}^{ij}$ against the exact second variation of the Modified Scalar Lagrangian.
- `Papers.arxiv_2403_18242.erratum_I2_pole_coeff_and_trace`,
  `Papers.arxiv_2403_18242.erratum_gamma_neg_one_constant_term`:
  disproof of the printed $+4$ pole coefficient in $\mathcal{I}_2^{\mu\nu\rho\tau}$ (and its
  non-vanishing $D = 2$ trace) as well as the $-\gamma_{\mathrm{EM}} + 1$ constant term in
  $\Gamma(-1 - \varepsilon)$.
- `Papers.arxiv_2403_18242.erratum_n_vertex_shift_sign`,
  `Papers.arxiv_2403_18242.erratum_Lm2_denom_signs`:
  disproof of the sign error in the $n$-vertex shift vector $f^\mu(x, q, a)$ and the printed
  Feynman denominator algebra for $L_{m, 2}$.
- `Papers.arxiv_2403_18242.erratum_twistOp_transpose_sign`:
  disproof of the unsigned transpose/bar-swap relation in `v3.tex:1371`, backing the minus sign
  in `twistOp_transpose_bar_swap`.
- `Papers.arxiv_2403_18242.erratum_vertex_value_factor_and_index`:
  disproof of the extraneous factor of $2$ (`v3.tex:2274`) and swapped flavor indices
  (`v3.tex:2275`, `2282`) on the symmetric background tensor `bgTensorPCorr`.
- `Papers.arxiv_2403_18242.erratum_general_TTf_trace_dependence`:
  disproof of the omitted $\partial_z f(0, x)$ trace contribution in `v3.tex:2831,2846` when
  $f(z, x)$ depends nontrivially on $z = T^\alpha{}_\alpha$.
-/

public section

open Filter Topology

namespace Papers.arxiv_2403_18242

private lemma sinh_one_pos : 0 < Real.sinh (1 : ℝ) := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h2 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-! ### 1. Sign of the Root-$\TT$ Flow Equation -/

/-- On genuine non-degenerate parameters $(\gamma, \lambda, S, P) = (1, 0, 2, 1)$ with $|P| < S$,
the closed-form ModMax-Born-Infeld solution with $+\sinh(\gamma)\sqrt{S^2 - P^2}$ satisfies
$\partial_\gamma V = +\mathcal{R} > 0$, contradicting $\partial_\gamma V = -\mathcal{R}$. -/
theorem erratum_rootTT_flow_sign_modMax :
    let γ : ℝ := 1
    let lam : ℝ := 0
    let s : ℝ := 2
    let p : ℝ := 1
    0 < opRootTT (chiralStressTensor (modMaxBornInfeldV γ lam) s p) minkowskiMetric2D ∧
    deriv (fun g ↦ modMaxBornInfeldV g lam s p) γ =
      opRootTT (chiralStressTensor (modMaxBornInfeldV γ lam) s p) minkowskiMetric2D ∧
    deriv (fun g ↦ modMaxBornInfeldV g lam s p) γ ≠
      -opRootTT (chiralStressTensor (modMaxBornInfeldV γ lam) s p) minkowskiMetric2D := by
  dsimp only
  have hsp : |(1 : ℝ)| < 2 := by norm_num
  have hD : 0 < 1 + 2 * (0 : ℝ) * (Real.cosh 1 * 2 + Real.sinh 1 * Real.sqrt (2 ^ 2 - 1 ^ 2)) +
      0 ^ 2 * 1 ^ 2 := by norm_num
  have hsh : 0 < Real.sinh (1 : ℝ) := sinh_one_pos
  have hch : 0 < Real.cosh (1 : ℝ) := Real.cosh_pos 1
  have hsq : 0 < Real.sqrt ((2 : ℝ) ^ 2 - 1 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hgpos : 0 ≤ Real.sinh 1 * 2 + Real.cosh 1 * Real.sqrt (2 ^ 2 - 1 ^ 2) := by positivity
  have hder := (modMaxBornInfeldV_hasDerivAt_gamma hsp hD hgpos).deriv
  have hval : deriv (fun g ↦ modMaxBornInfeldV g 0 2 1) 1 =
      Real.sinh 1 * 2 + Real.cosh 1 * Real.sqrt (2 ^ 2 - 1 ^ 2) := by
    have hfun : (fun g ↦ modMaxBornInfeldV g 0 2 1) =
        fun g ↦ Real.cosh g * 2 + Real.sinh g * Real.sqrt (2 ^ 2 - 1 ^ 2) :=
      funext fun g ↦ modMaxBornInfeldV_zero_lam g 2 1
    rw [hfun]
    exact (((Real.hasDerivAt_cosh 1).mul_const (2 : ℝ)).add
      ((Real.hasDerivAt_sinh 1).mul_const (Real.sqrt (2 ^ 2 - 1 ^ 2)))).deriv
  have hpos : 0 < opRootTT (chiralStressTensor (modMaxBornInfeldV 1 0) 2 1) minkowskiMetric2D := by
    rw [← hder, hval]; positivity
  refine ⟨hpos, hder, ?_⟩
  rw [hder]
  linarith

/-- Same sign witness for the general root-$\TT$ flow solution `rootTTFlowV` seeded by the free
chiral boson theory $V_0(S, P) = S$ at $(\gamma, S, P) = (1, 2, 1)$. -/
theorem erratum_rootTT_flow_sign_general :
    let V₀ : ℝ → ℝ → ℝ := fun s _ ↦ s
    deriv (fun g ↦ rootTTFlowV V₀ g 2 1) 1 =
      opRootTT (chiralStressTensor (rootTTFlowV V₀ 1) 2 1) minkowskiMetric2D ∧
    deriv (fun g ↦ rootTTFlowV V₀ g 2 1) 1 ≠
      -opRootTT (chiralStressTensor (rootTTFlowV V₀ 1) 2 1) minkowskiMetric2D := by
  dsimp only
  have heq : ∀ g, rootTTFlowV (fun s _ ↦ s) g 2 1 = modMaxBornInfeldV g 0 2 1 := fun g ↦ by
    rw [rootTTFlowV_def, modMaxBornInfeldV_zero_lam]
  have hfn : rootTTFlowV (fun s _ ↦ s) 1 = modMaxBornInfeldV 1 0 := by
    funext s p
    rw [rootTTFlowV_def, modMaxBornInfeldV_zero_lam]
  have h := erratum_rootTT_flow_sign_modMax
  dsimp only at h
  rw [funext heq, hfn]
  exact ⟨h.2.1, h.2.2⟩

/-! ### 2. Normalization Factor in Euclidean Vielbein-Coupled CS Invariants -/

/-- At flat Euclidean vielbein `flatVielbeinEucl` with $N = \overbar{N} = 1$, $k = \overbar{k} = 1$,
$A_w = A_{\overbar{w}} = 1$, $\overbar{A}_w = \overbar{A}_{\overbar{w}} = 0$, the invariant $S$
computed via $g^{w\overbar{w}} = g^{\overbar{w}w} = 2$ equals $2$, whereas dividing by
$4(E^+_w E^-_{\overbar{w}} + E^-_w E^+_{\overbar{w}} + E^+_w E^-_w +$
$E^+_{\overbar{w}} E^-_{\overbar{w}})$ evaluates to $1/2 \neq 2$. -/
theorem erratum_cs_eucl_vielbein_norm :
    let Aw : ℝ := 1
    let Awb : ℝ := 1
    let S_flat : ℝ :=
      ((wwbarInvMetric 0 1 * Aw * Awb + wwbarInvMetric 1 0 * Awb * Aw) + 0) / 2
    let S_printed : ℝ := (Aw * Awb + 0) / (4 * euclVielbeinDenom flatVielbeinEucl)
    S_flat = 2 ∧ S_printed = 1 / 2 ∧ S_printed ≠ S_flat := by
  dsimp only
  rw [wwbarInvMetric_apply, wwbarInvMetric_apply, euclVielbeinDenom_flat]
  norm_num

/-! ### 3. Quadratic Background Expansion $\mathcal{Q}_2$ and $P_{\mu\nu}^{ij}$ -/

/-- Genuine $N = 2$ non-degenerate background witness ($2 P_C^2 - S_C^2 = 25 > 0$, $\gamma = 1$)
showing that the printed $(4, -8, 16)$ formula for $\mathcal{Q}_2$ (`v3.tex:2213`) and the negated
$P_{\mu\nu}^{ij}$ (`v3.tex:2236-2239`) disagree with the exact second-order Taylor coefficient of
`modifiedScalarLagrangian`. -/
theorem erratum_background_Q2_and_P_tensor :
    ∃ C Q : Fin 2 → EuclideanSpace ℝ (Fin 2),
      0 < 2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2 ∧
      quadFormQ2Corr C Q ≠
        4 * nonChiralS (C 0) (C 1) ^ 2 * minkInner C Q ^ 2 -
          8 * nonChiralS (C 0) (C 1) * minkInner C Q * bgCubicContract C Q +
          16 * bgCubicContract C Q ^ 2 ∧
      deriv (deriv (fun ε : ℝ ↦
        modifiedScalarLagrangian 1 ((C + ε • Q) 0) ((C + ε • Q) 1))) 0 / 2 ≠
        Real.cosh 1 / 2 * nonChiralS (Q 0) (Q 1) -
          Real.sinh 1 *
            (quadFormQ1 C Q / (2 * Real.sqrt (2 * nonChiralP2 (C 0) (C 1) -
              nonChiralS (C 0) (C 1) ^ 2)) -
             (4 * nonChiralS (C 0) (C 1) ^ 2 * minkInner C Q ^ 2 -
                8 * nonChiralS (C 0) (C 1) * minkInner C Q * bgCubicContract C Q +
                16 * bgCubicContract C Q ^ 2) /
               (4 * Real.sqrt (2 * nonChiralP2 (C 0) (C 1) -
                 nonChiralS (C 0) (C 1) ^ 2) ^ 3)) := by
  let C : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0], (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2]]
  have h0 : ‖C 0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [C, Fin.sum_univ_two]
  have h1 : ‖C 1‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [C, Fin.sum_univ_two]; norm_num
  have hi : @inner ℝ _ _ (C 0) (C 1) = 0 := by simp [C, PiLp.inner_apply, Fin.sum_univ_two]
  have hS : nonChiralS (C 0) (C 1) = 3 := by rw [nonChiralS_def, h0, h1]; norm_num
  have hP2 : nonChiralP2 (C 0) (C 1) = 17 := by
    rw [nonChiralP2_def, show ‖C 0‖ ^ 4 = (‖C 0‖ ^ 2) ^ 2 by ring,
      show ‖C 1‖ ^ 4 = (‖C 1‖ ^ 2) ^ 2 by ring, h0, h1, hi]; norm_num
  have hA : 2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2 = 25 := by
    rw [hS, hP2]; norm_num
  have hpos : 0 < 2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2 := by
    rw [hA]; norm_num
  have hsq : Real.sqrt (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2) = 5 := by
    rw [hA]; norm_num
  have hmi : minkInner C C = 3 := by rw [minkInner_self_eq_nonChiralS, hS]
  have hcub : bgCubicContract C C = 17 := by
    rw [bgCubicContract_def, trace_gradMatrix_sq_eq_nonChiralP2, hP2]
  have hQ1 : quadFormQ1 C C = 75 := by
    rw [quadFormQ1_def, minkInner_self_eq_nonChiralS, trace_gradMatrix_sq_eq_nonChiralP2, hS, hP2]
    norm_num
  have hQ2 : quadFormQ2Corr C C = 2500 := by
    rw [quadFormQ2Corr_expand, hmi, hcub, hS]; norm_num
  have hQ2p : 4 * nonChiralS (C 0) (C 1) ^ 2 * minkInner C C ^ 2 -
      8 * nonChiralS (C 0) (C 1) * minkInner C C * bgCubicContract C C +
      16 * bgCubicContract C C ^ 2 = 3724 := by
    rw [hS, hmi, hcub]; norm_num
  refine ⟨C, C, hpos, by rw [hQ2, hQ2p]; norm_num, ?_⟩
  rw [hasDerivAt_modifiedScalarLagrangian_second 1 C C hpos, quantumLagrangian_eq_forms,
    hsq, hA, hQ1, hQ2, hQ2p]
  have hsh : 0 < Real.sinh (1 : ℝ) := sinh_one_pos
  intro heq
  linarith

/-! ### 4. One-Loop $2$-Vertex $1/\varepsilon$ Pole and $\Gamma(-1 - \varepsilon)$ Constant Term -/

/-- Witness on $D = 2$, $g_{\mu\nu} = \delta_{\mu\nu}$, $q = (1, 0)$ showing:
(i) $x^2 - x \neq x(1 - x)$ at $x = 1/2$,
(ii) the exact $1/\varepsilon$ residue tensor at $(\mu, \nu, \rho, \tau) = (0, 0, 0, 0)$ equals
$3$ (times $-i / (24 \cdot 4\pi)$), whereas the printed $(+1, +2, +4)$ tensor gives $19 \neq 3$,
(iii) the printed $(+1, +2, +4)$ tensor has nonzero $\mu = \rho$ trace ($24 \neq 0$) at
$\nu = \tau = 0$, violating the scaleless vanishing identity `I2_dimReg_trace_mu_rho_eq_zero`. -/
theorem erratum_I2_pole_coeff_and_trace :
    let x : ℝ := 1 / 2
    let g : Fin 2 → Fin 2 → ℂ := fun a b ↦ if a = b then 1 else 0
    let q : Fin 2 → ℂ := ![1, 0]
    let qSq : ℂ := ∑ a : Fin 2, q a ^ 2
    let trueTensor := fun μ ν ρ τ : Fin 2 ↦
      qSq * (g μ ν * g ρ τ + g μ ρ * g ν τ + g μ τ * g ν ρ) +
      2 * (q ν * q μ * g τ ρ + g μ τ * q ν * q ρ + g ν μ * q τ * q ρ + g ν ρ * q μ * q τ) -
      4 * (g μ ρ * q ν * q τ + g ν τ * q μ * q ρ)
    let printedTensor := fun μ ν ρ τ : Fin 2 ↦
      qSq * (g μ ν * g ρ τ + g μ ρ * g ν τ + g μ τ * g ν ρ) +
      2 * (q ν * q μ * g τ ρ + g μ τ * q ν * q ρ + g ν μ * q τ * q ρ + g ν ρ * q μ * q τ) +
      4 * (g μ ρ * q ν * q τ + g ν τ * q μ * q ρ)
    x ^ 2 - x ≠ x * (1 - x) ∧
    qSq = 1 ∧
    Tendsto (fun ε : ℂ ↦ ε * I2DimReg (2 + 2 * ε) g q qSq 0 0 0 0) (𝓝[≠] 0)
      (𝓝 ((-Complex.I / (24 * (4 * (Real.pi : ℂ)))) * trueTensor 0 0 0 0)) ∧
    trueTensor 0 0 0 0 = 3 ∧
    printedTensor 0 0 0 0 = 19 ∧
    trueTensor 0 0 0 0 ≠ printedTensor 0 0 0 0 ∧
    (∑ μ : Fin 2, trueTensor μ 0 μ 0) = 0 ∧
    (∑ μ : Fin 2, printedTensor μ 0 μ 0) = 24 := by
  dsimp only
  have hqSq : (∑ a : Fin 2, (![(1 : ℂ), 0] : Fin 2 → ℂ) a ^ 2) = 1 := by
    simp [Fin.sum_univ_two]
  have hqSq_ne : (∑ a : Fin 2, (![(1 : ℂ), 0] : Fin 2 → ℂ) a ^ 2) ≠ 0 := by
    rw [hqSq]; exact one_ne_zero
  have hlim := tendsto_mul_I2_dimReg (fun a b : Fin 2 ↦ if a = b then (1 : ℂ) else 0)
    ![(1 : ℂ), 0] hqSq_ne 0 0 0 0
  refine ⟨by norm_num, hqSq, hlim, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hqSq]; norm_num
  · rw [hqSq]; norm_num
  · rw [hqSq]; norm_num
  · rw [hqSq]; simp [Fin.sum_univ_two]; norm_num
  · rw [hqSq]; simp [Fin.sum_univ_two]; norm_num

/-- Disproof of the printed $-\gamma_{\mathrm{EM}} + 1$ constant term in the Laurent expansion of
$\Gamma(-1 - \varepsilon)$ as $\varepsilon \to 0$: the true limit is
$\gamma_{\mathrm{EM}} - 1 < 0 < -\gamma_{\mathrm{EM}} + 1$. -/
theorem erratum_gamma_neg_one_constant_term :
    Tendsto (fun ε : ℝ ↦ Real.Gamma (-1 - ε) - 1 / ε)
      (𝓝[≠] 0) (𝓝 (Real.eulerMascheroniConstant - 1)) ∧
    Real.eulerMascheroniConstant - 1 ≠ -Real.eulerMascheroniConstant + 1 := by
  refine ⟨tendsto_Gamma_neg_one_sub_sub_inv, ?_⟩
  have hlt : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  linarith

/-! ### 5. Sign Errors in $n$-Vertex Shift Vector and $L_{m, 2}$ Denominator -/

/-- Witness at $n = 2$, $D = 1$, $x = (1/2, 1/2)$, $q = (1, -1)$ (satisfying $\sum x_i = 1$ and
$\sum q_i = 0$), and $a = 0$: the true shifted momentum `shiftVecCorr` equals $1/2$, whereas the
printed formula with $+\sum_i\sum_{j \le i} x_i q_j$ evaluates to $3/2 \neq 1/2$. -/
theorem erratum_n_vertex_shift_sign :
    (∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℂ) i) = 1 ∧
    (∑ i : Fin 2, (![fun _ ↦ 1, fun _ ↦ -1] : Fin 2 → Fin 1 → ℂ) i 0) = 0 ∧
    shiftVecCorr (0 : Fin 1) ![1 / 2, 1 / 2] ![fun _ ↦ 1, fun _ ↦ -1] (0 : Fin (2 * 2)) = 1 / 2 ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      if j ≤ i then (![1 / 2, 1 / 2] : Fin 2 → ℂ) i *
        (![fun _ ↦ 1, fun _ ↦ -1] : Fin 2 → Fin 1 → ℂ) j 0 else 0) +
      (∑ j : Fin 2, if j.val ≤ (0 : Fin (2 * 2)).val / 2 then
        (![fun _ ↦ 1, fun _ ↦ -1] : Fin 2 → Fin 1 → ℂ) j 0 else 0) = 3 / 2 ∧
    shiftVecCorr (0 : Fin 1) ![1 / 2, 1 / 2] ![fun _ ↦ 1, fun _ ↦ -1] (0 : Fin (2 * 2)) ≠
      (∑ i : Fin 2, ∑ j : Fin 2,
        if j ≤ i then (![1 / 2, 1 / 2] : Fin 2 → ℂ) i *
          (![fun _ ↦ 1, fun _ ↦ -1] : Fin 2 → Fin 1 → ℂ) j 0 else 0) +
        (∑ j : Fin 2, if j.val ≤ (0 : Fin (2 * 2)).val / 2 then
          (![fun _ ↦ 1, fun _ ↦ -1] : Fin 2 → Fin 1 → ℂ) j 0 else 0) := by
  rw [shiftVecCorr_def]
  simp [Fin.sum_univ_two]
  norm_num

/-- Witness at $D = 1$, $\ell_m = 1$, $\ell_{m-1} = 1$, $x = 1/2$ showing that the true Feynman
denominator $(1 - x)\|\ell_m\|^2 + x\|\ell_m - \ell_{m-1}\|^2 = 1/2$ disagrees with both printed
intermediate forms $\ell_m^2 + x(2\ell_m\cdot\ell_{m-1} - \ell_{m-1}^2) = 3/2$ and
$(\ell_m + x\ell_{m-1})^2 + x(1 - x)\ell_{m-1}^2 = 5/2$. -/
theorem erratum_Lm2_denom_signs :
    let ℓm : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    let ℓprev : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    let x : ℝ := 1 / 2
    (1 - x) * ‖ℓm‖ ^ 2 + x * ‖ℓm - ℓprev‖ ^ 2 = 1 / 2 ∧
    ‖ℓm‖ ^ 2 + x * (2 * @inner ℝ _ _ ℓm ℓprev - ‖ℓprev‖ ^ 2) = 3 / 2 ∧
    ‖ℓm + x • ℓprev‖ ^ 2 + x * (1 - x) * ‖ℓprev‖ ^ 2 = 5 / 2 ∧
    (1 - x) * ‖ℓm‖ ^ 2 + x * ‖ℓm - ℓprev‖ ^ 2 ≠
      ‖ℓm‖ ^ 2 + x * (2 * @inner ℝ _ _ ℓm ℓprev - ‖ℓprev‖ ^ 2) ∧
    (1 - x) * ‖ℓm‖ ^ 2 + x * ‖ℓm - ℓprev‖ ^ 2 ≠
      ‖ℓm + x • ℓprev‖ ^ 2 + x * (1 - x) * ‖ℓprev‖ ^ 2 := by
  dsimp only
  have h1 : ‖((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
      1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hi : @inner ℝ _ _
      ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))
      ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = 1 := by
    rw [real_inner_self_eq_norm_sq, h1]
  have hsub : ‖((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) -
      ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 0 := by
    simp
  have hadd : ‖((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) +
      (1 / 2 : ℝ) •
      ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 9 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp; norm_num
  rw [h1, hi, hsub, hadd]
  norm_num

/-! ### 6. Overall Minus Sign in Twist-Operator Transpose / Barred-Unbarred Exchange -/

/-- Witness on $N = 1$, $k = 1$, $f_S = 1, f_P = 0$, $A_w = 1, A_{\overbar{w}} = 1$ showing
that $(\overbar{\mathcal{T}}_{\text{swapped}})^\top = -\mathcal{T} \neq +\mathcal{T}$,
backing the minus sign in `twistOp_transpose_bar_swap` against `v3.tex:1371`. -/
theorem erratum_twistOp_transpose_sign :
    let k : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Aw : Fin 1 → ℂ := ![1]
    let Awb : Fin 1 → ℂ := ![1]
    (twistOpBar k 1 (-0) Awb Aw 0).transpose = -twistOp k 1 0 Aw Awb 0 ∧
    (twistOpBar k 1 (-0) Awb Aw 0).transpose ≠ twistOp k 1 0 Aw Awb 0 := by
  dsimp only
  have hswap := (twistOp_transpose_bar_swap (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 0 ![1] ![1] 0
    (by simp) (by norm_num)).1
  refine ⟨hswap, ?_⟩
  intro heq
  have h00 : Complex.I = -Complex.I := by
    simpa [twistOp_def] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hswap.symm.trans heq)
  exact Complex.I_ne_zero (by linear_combination h00 / 2)

/-! ### 7. Factor of $2$ and Index Order in the Trivalent Vertex $g_{ij}(p, q)$ -/

/-- Witness on the paper's symmetric background tensor `bgTensorPCorr C` ($N = 2, D = 2$,
$\gamma = 1$, $C_0 = (1, 0), C_1 = (0, 2)$, $p = (1, 0), q = (0, 1), r = -p - q, i = 0, j = 1$)
showing that the four-term expansion `vertexGRaw` (`v3.tex:2272`) and `vertexG` both equal
$-\frac{4}{5} i \sinh(1) \neq 0$, disagreeing with both the double-counted line (`v3.tex:2274`,
$-\frac{8}{5} i \sinh(1)$) and the index-swapped line (`v3.tex:2275`, `2282`, which gives $0$). -/
theorem erratum_vertex_value_factor_and_index :
    ∃ C : Fin 2 → EuclideanSpace ℝ (Fin 2),
      let P : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun μ ν a b ↦ (bgTensorPCorr C μ ν a b : ℂ)
      let p : Fin 2 → ℂ := ![1, 0]
      let q : Fin 2 → ℂ := ![0, 1]
      let r : Fin 2 → ℂ := fun μ ↦ -p μ - q μ
      0 < 2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2 ∧
      (∀ μ ν a b, P μ ν a b = P ν μ b a) ∧
      vertexGRaw 1 P p q r 0 1 = -(4 / 5 : ℂ) * Complex.I * (Real.sinh 1 : ℂ) ∧
      vertexG 1 P p q 0 1 = -(4 / 5 : ℂ) * Complex.I * (Real.sinh 1 : ℂ) ∧
      vertexG 1 P p q 0 1 ≠
        -2 * Complex.I * (Real.sinh 1 : ℂ) *
          ∑ μ : Fin 2, ∑ ν : Fin 2, (P μ ν 1 0 * p μ * q ν + P μ ν 0 1 * q μ * p ν) ∧
      vertexG 1 P p q 0 1 ≠
        -2 * Complex.I * (Real.sinh 1 : ℂ) *
          ∑ μ : Fin 2, ∑ ν : Fin 2, P μ ν 0 1 * p μ * q ν := by
  let C : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0], (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2]]
  have h0 : ‖C 0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [C, Fin.sum_univ_two]
  have h1 : ‖C 1‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [C, Fin.sum_univ_two]; norm_num
  have hi : @inner ℝ _ _ (C 0) (C 1) = 0 := by simp [C, PiLp.inner_apply, Fin.sum_univ_two]
  have hS : nonChiralS (C 0) (C 1) = 3 := by rw [nonChiralS_def, h0, h1]; norm_num
  have hP2 : nonChiralP2 (C 0) (C 1) = 17 := by
    rw [nonChiralP2_def, show ‖C 0‖ ^ 4 = (‖C 0‖ ^ 2) ^ 2 by ring,
      show ‖C 1‖ ^ 4 = (‖C 1‖ ^ 2) ^ 2 by ring, h0, h1, hi]; norm_num
  have hA : 2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2 = 25 := by
    rw [hS, hP2]; norm_num
  have hP0110 : bgTensorPCorr C 0 1 1 0 = 2 / 5 := by
    rw [bgTensorPCorr_def, hS, hP2]
    norm_num [C, Fin.sum_univ_two, raiseIdx_def, bgCubicVec_def]
  have hP1001 : bgTensorPCorr C 1 0 0 1 = 2 / 5 := by
    rw [← bgTensorPCorr_symm C 0 1 1 0, hP0110]
  have hP0101 : bgTensorPCorr C 0 1 0 1 = 0 := by
    rw [bgTensorPCorr_def, hS, hP2]
    norm_num [C, Fin.sum_univ_two, raiseIdx_def, bgCubicVec_def]
  have hsh_ne : (Real.sinh 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt sinh_one_pos)
  have hval : vertexG 1 (fun μ ν a b ↦ (bgTensorPCorr C μ ν a b : ℂ)) ![1, 0] ![0, 1] 0 1 =
      -(4 / 5 : ℂ) * Complex.I * (Real.sinh 1 : ℂ) := by
    rw [vertexG_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hP0110, hP1001,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  refine ⟨C, by rw [hA]; norm_num,
    fun μ ν a b ↦ congrArg Complex.ofReal (bgTensorPCorr_symm C μ ν a b),
    ?_, hval, ?_, ?_⟩
  · rw [vertexGRaw_of_momentum_conservation 1 _ _ _ _ 0 1 (fun _ ↦ rfl), hval]
  · rw [hval]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hP0110, hP1001,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    intro heq
    have hmul : (4 / 5 : ℂ) * Complex.I * (Real.sinh 1 : ℂ) = 0 := by linear_combination heq
    exact mul_ne_zero (mul_ne_zero (by norm_num : (4 / 5 : ℂ) ≠ 0) Complex.I_ne_zero) hsh_ne hmul
  · rw [hval]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hP0101,
      Complex.ofReal_zero]
    intro heq
    have hmul : (4 / 5 : ℂ) * Complex.I * (Real.sinh 1 : ℂ) = 0 := by linear_combination -heq
    exact mul_ne_zero (mul_ne_zero (by norm_num : (4 / 5 : ℂ) ≠ 0) Complex.I_ne_zero) hsh_ne hmul

/-! ### 8. Trace Dependence in General $f(\tensor{T}{^\alpha_\alpha}, T^{\alpha\beta}
T_{\alpha\beta})$ Flow -/

/-- Smooth $N = 1$ witness ($f(z, x) = z + x$, $\dot{\varphi} = 1, \varphi' = 0$, so $y = -1$,
$x = 1/2 > 0$) showing that for a general function $f(z, x)$ depending nontrivially on
$z = T^\alpha{}_\alpha$, the exact first-order coefficient is $f_1|_{\text{flat}} = -1$, whereas
the $z$-independent formula $4 x y (\partial_x f)^2$ (`v3.tex:2831,2846`) evaluates to $-2 \neq -1$.
-/
theorem erratum_general_TTf_trace_dependence :
    let φt : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    let φx : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![0]
    let f : ℝ → ℝ → ℝ := fun z x ↦ z + x
    let y := nonChiralS φt φx
    let x := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2
    x = 1 / 2 ∧
    y = -1 ∧
    deriv (fun g ↦ opTTf f
      (vielbeinMixedT (generalTTfActionTrunc 1 f g φt φx) flatVielbeinLor) 1) 0 = -1 ∧
    4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2 = -2 ∧
    deriv (fun g ↦ opTTf f
      (vielbeinMixedT (generalTTfActionTrunc 1 f g φt φx) flatVielbeinLor) 1) 0 ≠
      4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2 := by
  intro φt φx f y x
  have hφt : ‖φt‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [φt]
  have hφx : ‖φx‖ ^ 2 = 0 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [φx]
  have hsub : ‖φt - φx‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [φt, φx]
  have hadd : ‖φt + φx‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [φt, φx]
  have hx : x = 1 / 2 := by simp [x, hsub, hadd]
  have hy : y = -1 := by simp [y, nonChiralS_def, hφt, hφx]
  have hf : DifferentiableAt ℝ (Function.uncurry f) (0, x) := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 + p.2) (0, x); fun_prop
  have hdz : deriv (fun z ↦ f z x) 0 = 1 := by simp [f]
  have hdx : deriv (fun u ↦ f 0 u) x = 1 := by simp [f]
  have ⟨_, h1⟩ := generalTTf_order0_order1_flat f φt φx hf
  have h1val : deriv (fun g ↦ opTTf f
      (vielbeinMixedT (generalTTfActionTrunc 1 f g φt φx) flatVielbeinLor) 1) 0 = -1 := by
    rw [h1, hdz, hdx]; simp only [f, hsub, hadd, nonChiralS_def, hφt, hφx]; norm_num
  have hpr : 4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2 = -2 := by
    rw [hdx, hx, hy]; norm_num
  refine ⟨hx, hy, h1val, hpr, ?_⟩
  rw [h1val, hpr]; norm_num

end Papers.arxiv_2403_18242
