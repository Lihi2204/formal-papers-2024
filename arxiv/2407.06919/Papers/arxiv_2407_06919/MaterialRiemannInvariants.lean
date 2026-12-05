module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.RiemannInvariants

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Material Riemann Invariants, Coupling Erratum, and Completeness

Formalizes Part 3 of Proposition 3.3 (,
`\eqref{eq:RiemannInvariants-material}`, `\eqref{eq:RiemannInvariants-material-other}`) in
Section 3.3 of Hantke, Müller, Sikstel, and Thein (`arXiv:2407.06919v1`) under standard Lean
axioms.

## Main declarations and source correspondence

* : `rightMaterialVec_atState`,
  `riemannPsiTransport_rightMaterialVec`, `riemannPsiAlpha_rightMaterialVec`, exact coupling
  derivative `fderiv_riemannPsiAcoustic_rightMaterialVec`, and counterexample witness
  `not_riemannInvariant_psiAcoustic_material_witness`.
*  `(a)`–`(d)`:
  - `(a)`: `materialRiemannInv_vel`, `fderiv_materialRiemannInv_vel_rightMaterialVec`.
  - `(b)`: `materialRiemannInv_massFlux`, `fderiv_materialRiemannInv_massFlux_rightMaterialVec`.
  - `(c)`: `materialRiemannInv_momentumFlux`,
    `fderiv_materialRiemannInv_momentumFlux_rightMaterialVec`.
  - `(d)`: `interfacialPressureEnthalpyClosure`,
    `interfacialPressureBalanced_interfacialPressureEnthalpyClosure`,
    `materialRiemannInv_totalEnthalpy`, `fderiv_materialRiemannInv_totalEnthalpy_rightMaterialVec`.
* Repaired completeness and gradient linear independence: `MaterialRiemannIdx`,
  `card_materialRiemannIdx`, `materialRiemannInv`, `riemannInvariants_material_repaired`,
  `linearIndependent_fderiv_materialRiemannInv`.

## Formalization Notes

* In Section 3.3, Proposition 3.3 Part 3 (,
  `\eqref{eq:RiemannInvariants-material}`, lines 1376 and 1412–1421 of
  `baer-nunziato-barotrop-arXiv-v1.tex`, `arXiv:2407.06919v1`) lists
  $\Psi_{j,\pm} = \mathbf{v}_j \cdot \mathbf{n} \pm \int (\bar{c}_j \rho_j)^{-1}\,dp_j$
  ($j = 1, \ldots, K$) among the Riemann invariants of the material eigenvector $\mathbf{r}_{I,k}$,
  claiming $\mathbf{r}_{I,k} \cdot \nabla_{\mathbf{w}} \Psi_{j,\pm} = 0$. In fact,
  $\nabla_{\mathbf{w}} \Psi_{j,\pm}$ contains the material left-eigenvector contribution
  $-\mathrm{sgn}\frac{\kappa_0}{\alpha_j \sigma_j \bar{c}_j}\sum_{m=1}^{K-1}
  \tilde{a}_{j,m}^{\mathrm{sgn}} \mathbf{l}_{I,m}$ (line 1413), whose pairing with
  $\mathbf{r}_{I,k}$ yields
  $\mathbf{r}_{I,k} \cdot \nabla_{\mathbf{w}} \Psi_{j,\pm} =
  -\mathrm{sgn}\frac{\kappa_0}{\alpha_j \sigma_j \bar{c}_j} \tilde{a}_{j,k}^{\mathrm{sgn}}$
  (`fderiv_riemannPsiAcoustic_rightMaterialVec`), which is nonzero whenever
  $\tilde{a}_{j,k}^{\mathrm{sgn}} \ne 0$ (`not_riemannInvariant_psiAcoustic_material_witness`).
  Replacing the $2K$ functions $\Psi_{j,\pm}$ in the setting of `(d)`
  ($\mathbf{V}_I = \mathbf{v}_K$, $P_{m,l} = \beta_m p_l + p_m(1 - \beta_m)$) by the $2K$
  invariants from `(a)`–`(d)` yields a complete system of $K(d+2) - 2$ material Riemann
  invariants with linearly independent gradients (`riemannInvariants_material_repaired`,
  `linearIndependent_fderiv_materialRiemannInv`).
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Material eigenvector evaluation and acoustic coupling derivative -/

section MaterialWaveCandidates

/-- Right material eigenvector $\mathbf{r}_{I,l}$ evaluated at a primitive state
`w : PrimitiveVec K d` with equation-of-state family `eos`, interfacial velocity `VI`, and
interfacial pressure matrix `P`. -/
def rightMaterialVec_atState {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (n VI : EuclideanSpace ℝ (Fin d)) (P : Fin K → Fin K → ℝ)
    (w : PrimitiveVec K d) (l : Fin (K - 1)) : PrimitiveVec K d :=
  rightMaterialVec_primVec n (primVecVel w) VI (primVecAlpha hK w) (primVecRho w)
    (fun k ↦ (eos k).pressure (primVecRho w k))
    (fun k ↦ (eos k).soundSpeed (primVecRho w k)) P l

theorem rightMaterialVec_atState_def {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (n VI : EuclideanSpace ℝ (Fin d)) (P : Fin K → Fin K → ℝ)
    (w : PrimitiveVec K d) (l : Fin (K - 1)) :
    rightMaterialVec_atState hK eos n VI P w l =
      rightMaterialVec_primVec n (primVecVel w) VI (primVecAlpha hK w) (primVecRho w)
        (fun k ↦ (eos k).pressure (primVecRho w k))
        (fun k ↦ (eos k).soundSpeed (primVecRho w k)) P l := rfl

/-- Every tangential velocity candidate $\Psi_{j,l} = \langle \mathbf{v}_j, \mathbf{t}_l \rangle$
is a Riemann invariant of every material eigenvector $\mathbf{r}_{I,k}$. -/
theorem riemannPsiTransport_rightMaterialVec {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n VI : EuclideanSpace ℝ (Fin d))
    (P : Fin K → Fin K → ℝ) (w : PrimitiveVec K d)
    (j : Fin K) (l : Fin (d - 1)) (k : Fin (K - 1))
    (ht_n : ∀ m, inner ℝ (t m) n = 0) :
    fderiv ℝ (riemannPsiTransport t j l) w
      (rightMaterialVec_atState hK eos n VI P w k) = 0 := by
  rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv, rightMaterialVec_atState_def]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, primVecVelFDeriv_apply,
    rightMaterialVec_primVec_vel, inner_smul_right]
  rw [ht_n l, mul_zero]

/-- Every complementary volume fraction $\Psi_{I,j} = \alpha_j$ ($j \neq k$) is a Riemann invariant
of the $k$-th material eigenvector $\mathbf{r}_{I,k}$. -/
theorem riemannPsiAlpha_rightMaterialVec {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (n VI : EuclideanSpace ℝ (Fin d)) (P : Fin K → Fin K → ℝ)
    (w : PrimitiveVec K d) (j k : Fin (K - 1)) (hjk : j ≠ k) :
    fderiv ℝ (riemannPsiAlpha j) w (rightMaterialVec_atState hK eos n VI P w k) = 0 := by
  rw [(hasFDerivAt_riemannPsiAlpha j w).fderiv, rightMaterialVec_atState_def]
  simp [hjk]

/-- Exact directional derivative of the acoustic Riemann invariant candidate $\Psi_{j,\pm}$ along
the $k$-th material right eigenvector $\mathbf{r}_{I,k}$:
$\mathbf{r}_{I,k} \cdot \nabla_{\mathbf{w}} \Psi_{j,\pm}(\mathbf{w}) =
-\mathrm{sgn}\frac{\kappa_0}{\alpha_j \sigma_j \bar{c}_j} \tilde{a}_{j,k}^{\mathrm{sgn}}$.
In particular, $\Psi_{j,\pm}$ is not a material Riemann invariant unless
$\tilde{a}_{j,k}^{\mathrm{sgn}} = 0$. -/
theorem fderiv_riemannPsiAcoustic_rightMaterialVec {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (n : EuclideanSpace ℝ (Fin d))
    (ρ₀ : Fin K → ℝ) (VI : EuclideanSpace ℝ (Fin d)) (P : Fin K → Fin K → ℝ)
    (w : PrimitiveVec K d) (j : Fin K) (k : Fin (K - 1)) (sgn : ℝ)
    (hn : ‖n‖ = 1) (hα : IsSaturated (extendAlpha hK w.1))
    (hρ₀ : 0 < ρ₀ j) (hρ : ∀ m, 0 < primVecRho w m)
    (hσ : acousticShift (primVecVel w j) VI n ((eos j).soundSpeed (primVecRho w j)) ≠ 0)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let α := primVecAlpha hK w
    let v := primVecVel w
    let ρ := primVecRho w
    let p : Fin K → ℝ := fun m ↦ (eos m).pressure (ρ m)
    let c : Fin K → ℝ := fun m ↦ (eos m).soundSpeed (ρ m)
    let σ : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
    fderiv ℝ (riemannPsiAcoustic eos n ρ₀ j sgn) w
      (rightMaterialVec_atState hK eos n VI P w k) =
      -sgn * (kappaZero α σ / (α j * σ j * c j)) *
        acousticCouplingCoeff n v VI α ρ p c P j k sgn := by
  intro α v ρ p c σ
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  rw [(hasFDerivAt_riemannPsiAcoustic eos n ρ₀ j sgn w hρ₀ (hρ j)).fderiv,
    rightMaterialVec_atState_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    primVecVelFDeriv_apply, primVecRhoFDeriv_apply, rightMaterialVec_primVec_vel,
    rightMaterialVec_primVec_rho, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
    mul_one, smul_eq_mul]
  rw [acousticCouplingCoeff_def]
  have hαj : α j ≠ 0 := isSaturated_ne_zero hα j
  have hρj : ρ j ≠ 0 := (hρ j).ne'
  have hcj : c j ≠ 0 := ((eos j).soundSpeed_pos (hρ j)).ne'
  have hσj : σ j ≠ 0 := hσ
  dsimp only [α, v, ρ, p, c, σ] at hαj hρj hcj hσj ⊢
  field_simp [hαj, hρj, hcj, hσj]
  calc _ = -sgn * (kappaZero (primVecAlpha hK w) (fun m ↦
            acousticShift (primVecVel w m) VI n ((eos m).soundSpeed (primVecRho w m))) *
          ((sgn * primVecAlpha hK w j * (eos j).soundSpeed (primVecRho w j) *
              betaCoeff (primVecAlpha hK w) (primVecRho w)
                (fun m ↦ (eos m).pressure (primVecRho w m)) P j k +
            driftVel (primVecVel w j) VI n *
              gammaCoeff (fun m ↦ (eos m).soundSpeed (primVecRho w m)) j k) *
          (driftVel (primVecVel w j) VI n - sgn * (eos j).soundSpeed (primVecRho w j)))) +
        kappaZero (primVecAlpha hK w) (fun m ↦
            acousticShift (primVecVel w m) VI n ((eos m).soundSpeed (primVecRho w m))) *
          (primVecAlpha hK w j * (eos j).soundSpeed (primVecRho w j) *
            betaCoeff (primVecAlpha hK w) (primVecRho w)
              (fun m ↦ (eos m).pressure (primVecRho w m)) P j k *
            driftVel (primVecVel w j) VI n -
          gammaCoeff (fun m ↦ (eos m).soundSpeed (primVecRho w m)) j k *
            driftVel (primVecVel w j) VI n * (eos j).soundSpeed (primVecRho w j) -
          sgn * primVecAlpha hK w j * (eos j).soundSpeed (primVecRho w j) ^ 2 *
            betaCoeff (primVecAlpha hK w) (primVecRho w)
              (fun m ↦ (eos m).pressure (primVecRho w m)) P j k) * (sgn ^ 2 - 1) := by ring
    _ = _ := by rw [hsgn_sq]; ring

/-- Concrete non-resonant two-phase physical counterexample witness showing that the acoustic
Riemann invariant candidate $\Psi_{0,+}$ has nonzero directional derivative along the material
eigenvector $\mathbf{r}_{I,0}$ ($\mathbf{r}_{I,0} \cdot \nabla_{\mathbf{w}} \Psi_{0,+} \neq 0$). -/
theorem not_riemannInvariant_psiAcoustic_material_witness :
    let n : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let eos : Fin 2 → BarotropicEos := fun i ↦ table3IsothermalEos (Fin.castLE (by decide) i)
    let ρ₀ : Fin 2 → ℝ := fun _ ↦ 1
    let w : PrimitiveVec 2 1 :=
      (![1 / 2],
       ![((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1), 1),
         ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 0), 1)])
    let γbar : Fin 2 → ℝ := ![0, 1]
    let P : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 100000
    let j₀ : Fin 2 := ⟨0, by decide⟩
    let k₀ : Fin 1 := ⟨0, by decide⟩
    let VI := interfacialConvexVel (by decide : 2 ≤ 2) γbar w
    let c : Fin 2 → ℝ := fun m ↦ (eos m).soundSpeed (primVecRho w m)
    (∀ m, acousticShift (primVecVel w m) VI n (c m) ≠ 0) ∧
      fderiv ℝ (riemannPsiAcoustic eos n ρ₀ j₀ 1) w
        (rightMaterialVec_atState (by decide : 2 ≤ 2) eos n VI P w k₀) ≠ 0 := by
  intro n eos ρ₀ w γbar P j₀ k₀ VI c
  have hn : ‖n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [n]
  have hα : IsSaturated (extendAlpha (by decide : 2 ≤ 2) w.1) := by
    rw [isSaturated_extendAlpha_iff]
    refine ⟨fun m ↦ ?_, ?_⟩
    · fin_cases m; simp [w]
    · simp [w]; norm_num
  have hρ₀ : ∀ m, 0 < ρ₀ m := fun _ ↦ zero_lt_one
  have hρ : ∀ m, 0 < primVecRho w m := fun m ↦ by fin_cases m <;> simp [primVecRho_def, w]
  have hα0 : primVecAlpha (by decide : 2 ≤ 2) w 0 = 1 / 2 := by
    rw [primVecAlpha_def]; exact extendAlpha_castSucc (by decide : 2 ≤ 2) w.1 ⟨0, by decide⟩
  have hα1 : primVecAlpha (by decide : 2 ≤ 2) w 1 = 1 / 2 := by
    rw [primVecAlpha_def, show (1 : Fin 2) = ⟨2 - 1, by decide⟩ from rfl, extendAlpha_last,
      alphaLastFromInit_def]
    simp [w]; norm_num
  have hVI : VI = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 0) := by
    rw [show VI = interfacialConvexVel (by decide : 2 ≤ 2) γbar w from rfl,
      interfacialConvexVel_def, Fin.sum_univ_two]
    simp only [interfacialConvexCoeff_def, Fin.sum_univ_two, γbar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_div, zero_smul, zero_add]
    have h1 : (1 * primVecAlpha (by decide : 2 ≤ 2) w 1 * primVecRho w 1) /
        (1 * primVecAlpha (by decide : 2 ≤ 2) w 1 * primVecRho w 1) = 1 :=
      div_self (by rw [hα1]; simp [primVecRho_def, w])
    rw [h1, one_smul]; rfl
  have hc0 : c 0 = 600 := by
    dsimp only [c, eos]; rw [table3IsothermalEos_soundSpeed]; rfl
  have hc1 : c 1 = 1000 := by
    dsimp only [c, eos]; rw [table3IsothermalEos_soundSpeed]; rfl
  have hδ0 : driftVel (primVecVel w 0) VI n = 1 := by
    rw [driftVel_def, phasicNormalVel_def, interfacialNormalVel_def, hVI,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [primVecVel_def, w, n]
  have hδ1 : driftVel (primVecVel w 1) VI n = 0 := by
    rw [driftVel_def, phasicNormalVel_def, interfacialNormalVel_def, hVI,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [primVecVel_def, w, n]
  have hσ_all : ∀ m, acousticShift (primVecVel w m) VI n (c m) ≠ 0 := by
    intro m; fin_cases m
    · simp [acousticShift_def, hδ0, hc0]; norm_num
    · simp [acousticShift_def, hδ1, hc1]
  refine ⟨hσ_all, ?_⟩
  rw [fderiv_riemannPsiAcoustic_rightMaterialVec (by decide : 2 ≤ 2) eos n ρ₀ VI P w j₀ k₀ 1
    hn hα (hρ₀ j₀) hρ (hσ_all j₀) (Or.inl rfl)]
  dsimp only [j₀, k₀]
  rw [acousticCouplingCoeff_def, kappaZero_def, Fin.prod_univ_two, betaCoeff_def, gammaCoeff_def]
  have hp0 : (eos 0).pressure (primVecRho w 0) = 360000 := by
    dsimp only [eos, table3IsothermalEos_def]
    rw [isothermalStiffenedGasEos_pressure, isothermalPressure_def, table3_isothermalSoundSpeed,
      Fin.castLE_zero, show table3SoundSpeed 0 = 600 from rfl,
      show (table3Params 0).pi = 0 from rfl]
    simp [primVecRho_def, w]; norm_num
  dsimp only [c] at hc0 hc1
  simp only [Fin.castLE_zero, Fin.zero_eta, ↓reduceIte, one_mul, acousticShift_def,
    hα0, hα1, hδ0, hδ1, hc0, hc1, hp0]
  simp only [primVecRho_def, w, P]
  norm_num

end MaterialWaveCandidates

/-! ### Additional material Riemann invariants (a)–(d) -/

section MaterialOtherRiemannInvariants

/-- `(a)` Interfacial normal velocity $V_{I,n} = \lambda_{I,k}$ as a function on
`PrimitiveVec K d`. -/
def materialRiemannInv_vel {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d) : ℝ :=
  interfacialNormalVel (interfacialConvexVel hK γbar w) n

theorem materialRiemannInv_vel_def {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d) :
    materialRiemannInv_vel hK γbar n w =
      interfacialNormalVel (interfacialConvexVel hK γbar w) n := rfl

/-- `(a)` $V_{I,n}$ is a Riemann invariant of every material wave $\mathbf{r}_{I,l}$. -/
theorem fderiv_materialRiemannInv_vel_rightMaterialVec {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (n : EuclideanSpace ℝ (Fin d))
    (γbar : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (w : PrimitiveVec K d) (l : Fin (K - 1))
    (hn : ‖n‖ = 1) (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ k, 0 < primVecRho w k)
    (hγ_nonneg : ∀ k, 0 ≤ γbar k) (hγ_sum : ∑ k, γbar k = 1)
    (hσ : ∀ k, acousticShift (primVecVel w k) (interfacialConvexVel hK γbar w) n
      ((eos k).soundSpeed (primVecRho w k)) ≠ 0) :
    fderiv ℝ (materialRiemannInv_vel hK γbar n) w
      (rightMaterialVec_atState hK eos n (interfacialConvexVel hK γbar w) P w l) = 0 :=
  materialField_linearlyDegenerate hK eos n γbar P w l hn hα hρ hγ_nonneg hγ_sum hσ

/-- `(b)` Phasic relative normal mass flux $\alpha_j \rho_j (v_{j,n} - V_{I,n})$ as a function on
`PrimitiveVec K d`. -/
def materialRiemannInv_massFlux {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (j : Fin K) (w : PrimitiveVec K d) : ℝ :=
  primVecAlpha hK w j * primVecRho w j *
    (phasicNormalVel (primVecVel w j) n - interfacialNormalVel (interfacialConvexVel hK γbar w) n)

theorem materialRiemannInv_massFlux_def {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (j : Fin K) (w : PrimitiveVec K d) :
    materialRiemannInv_massFlux hK γbar n j w =
      primVecAlpha hK w j * primVecRho w j *
        (phasicNormalVel (primVecVel w j) n -
          interfacialNormalVel (interfacialConvexVel hK γbar w) n) := rfl

private theorem hasFDerivAt_interfacialConvexNormalVel {K d : ℕ} (hK : 2 ≤ K)
    (γbar : Fin K → ℝ) (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d)
    (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ k, 0 < primVecRho w k)
    (hγ_nonneg : ∀ k, 0 ≤ γbar k) (hγ_sum : ∑ k, γbar k = 1) :
    DifferentiableAt ℝ (fun x : PrimitiveVec K d ↦
      interfacialNormalVel (interfacialConvexVel hK γbar x) n) w := by
  have hfun : (fun x : PrimitiveVec K d ↦
      interfacialNormalVel (interfacialConvexVel hK γbar x) n) =
      fun x ↦
        (∑ k, γbar k * primVecAlpha hK x k * primVecRho x k * phasicNormalVel (primVecVel x k) n) /
          (∑ j, γbar j * primVecAlpha hK x j * primVecRho x j) := by
    ext x; exact interfacialNormalVel_interfacialConvexVel hK γbar x n
  rw [hfun]
  have hden_pos : 0 < ∑ j, γbar j * primVecAlpha hK w j * primVecRho w j := by
    have hex : ∃ k₀ : Fin K, 0 < γbar k₀ := by
      by_contra h; push Not at h
      have hle : ∑ k : Fin K, γbar k ≤ 0 := Finset.sum_nonpos fun k _ ↦ h k
      linarith
    obtain ⟨k₀, hk₀⟩ := hex
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · exact mul_nonneg (mul_nonneg (hγ_nonneg j) (hα.2 j).1.le) (hρ j).le
    · exact mul_pos (mul_pos hk₀ (hα.2 k₀).1) (hρ k₀)
  have hf_num : DifferentiableAt ℝ (fun x : PrimitiveVec K d ↦
      ∑ k, γbar k * primVecAlpha hK x k * primVecRho x k *
        phasicNormalVel (primVecVel x k) n) w := by
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    have ha : DifferentiableAt ℝ (fun x : PrimitiveVec K d ↦ primVecAlpha hK x k) w :=
      (hasFDerivAt_primVecAlpha hK w k).differentiableAt
    have hr : DifferentiableAt ℝ (fun x : PrimitiveVec K d ↦ primVecRho x k) w :=
      (hasFDerivAt_primVecRho w k).differentiableAt
    have hv : DifferentiableAt ℝ (fun x : PrimitiveVec K d ↦
        phasicNormalVel (primVecVel x k) n) w := by
      have hf : (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n) =
          (innerSL ℝ n) ∘ (fun x : PrimitiveVec K d ↦ primVecVel x k) := by
        ext x; simp [phasicNormalVel_def, real_inner_comm]
      rw [hf]
      exact ((innerSL ℝ n).hasFDerivAt.comp w (hasFDerivAt_primVecVel w k)).differentiableAt
    exact (((differentiableAt_const (γbar k)).mul ha).mul hr).mul hv
  have hf_den : DifferentiableAt ℝ (fun x : PrimitiveVec K d ↦
      ∑ j, γbar j * primVecAlpha hK x j * primVecRho x j) w := by
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    have ha : DifferentiableAt ℝ (fun x : PrimitiveVec K d ↦ primVecAlpha hK x k) w :=
      (hasFDerivAt_primVecAlpha hK w k).differentiableAt
    have hr : DifferentiableAt ℝ (fun x : PrimitiveVec K d ↦ primVecRho x k) w :=
      (hasFDerivAt_primVecRho w k).differentiableAt
    exact ((differentiableAt_const (γbar k)).mul ha).mul hr
  exact (hf_num.mul (hf_den.inv hden_pos.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])

private theorem hasFDerivAt_phasicNormalVel_primVec {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (j : Fin K) (w : PrimitiveVec K d) :
    HasFDerivAt (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x j) n)
      ((innerSL ℝ n).comp (primVecVelFDeriv j)) w := by
  have hf : (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x j) n) =
      (innerSL ℝ n) ∘ (fun x : PrimitiveVec K d ↦ primVecVel x j) := by
    ext x; simp [phasicNormalVel_def, real_inner_comm]
  rw [hf]; exact (innerSL ℝ n).hasFDerivAt.comp w (hasFDerivAt_primVecVel w j)

private theorem material_drift_balance_identity {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (n : EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (P : Fin K → Fin K → ℝ) (w : PrimitiveVec K d)
    (j : Fin K) (l : Fin (K - 1)) (hn : ‖n‖ = 1) (hα : IsSaturated (extendAlpha hK w.1))
    (hρ : 0 < primVecRho w j)
    (hσ : acousticShift (primVecVel w j) VI n ((eos j).soundSpeed (primVecRho w j)) ≠ 0) :
    let α := primVecAlpha hK w
    let v := primVecVel w
    let ρ := primVecRho w
    let dw := rightMaterialVec_atState hK eos n VI P w l
    ρ j * driftVel (v j) VI n * primVecAlphaFDeriv j dw +
      α j * driftVel (v j) VI n * primVecRhoFDeriv j dw +
      α j * ρ j * inner ℝ n (primVecVelFDeriv j dw) = 0 := by
  intro α v ρ dw
  let p : Fin K → ℝ := fun m ↦ (eos m).pressure (ρ m)
  let c : Fin K → ℝ := fun m ↦ (eos m).soundSpeed (ρ m)
  set σ_fn : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
  set κ₀ := kappaZero α σ_fn
  set δ := driftVel (v j) VI n
  set β := betaCoeff α ρ p P j l
  set γ := gammaCoeff c j l
  have hdα : primVecAlphaFDeriv j dw = κ₀ * (γ / c j ^ 2) := by
    rw [primVecAlphaFDeriv_apply]
    have hdw1 : dw.1 = κ₀ • (fun m : Fin (K - 1) ↦ if m = l then 1 else 0) := by
      ext m; dsimp only [dw]
      rw [rightMaterialVec_atState_def, rightMaterialVec_primVec_fst]
      simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [κ₀, σ_fn, c, α, v, ρ]
    rw [hdw1, (extendAlphaFDeriv j).map_smul, smul_eq_mul]
    dsimp only [γ]; rw [gammaCoeff_eq_extendAlphaFDeriv c j l]
    have hc_ne : c j ≠ 0 := ((eos j).soundSpeed_pos hρ).ne'
    field_simp [hc_ne]
  have hdρ : primVecRhoFDeriv j dw =
      κ₀ * ((α j * c j ^ 2 * β - δ ^ 2 * γ) * ρ j / (α j * σ_fn j)) / c j ^ 2 := rfl
  have hdv : inner ℝ n (primVecVelFDeriv j dw) =
      κ₀ * ((γ - α j * β) * δ / (α j * σ_fn j)) := by
    rw [primVecVelFDeriv_apply, show dw = rightMaterialVec_atState hK eos n VI P w l from rfl,
      rightMaterialVec_atState_def, rightMaterialVec_primVec_vel, inner_smul_right,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [hdα, hdρ, hdv]
  have hαj : α j ≠ 0 := isSaturated_ne_zero hα j
  have hc_ne : c j ≠ 0 := ((eos j).soundSpeed_pos hρ).ne'
  have hσj : σ_fn j ≠ 0 := hσ
  have hσ_eq : σ_fn j = δ ^ 2 - c j ^ 2 := acousticShift_def (v j) VI n (c j)
  field_simp [hαj, hc_ne, hσj]; rw [hσ_eq]; ring

/-- `(b)` Each phasic relative normal mass flux $\alpha_j \rho_j (v_{j,n} - V_{I,n})$ ($j \in
\{1, \ldots, K\}$) is a Riemann invariant of every material wave $\mathbf{r}_{I,l}$. -/
theorem fderiv_materialRiemannInv_massFlux_rightMaterialVec {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (n : EuclideanSpace ℝ (Fin d))
    (γbar : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (w : PrimitiveVec K d)
    (j : Fin K) (l : Fin (K - 1))
    (hn : ‖n‖ = 1) (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ k, 0 < primVecRho w k)
    (hγ_nonneg : ∀ k, 0 ≤ γbar k) (hγ_sum : ∑ k, γbar k = 1)
    (hσ : ∀ k, acousticShift (primVecVel w k) (interfacialConvexVel hK γbar w) n
      ((eos k).soundSpeed (primVecRho w k)) ≠ 0) :
    fderiv ℝ (materialRiemannInv_massFlux hK γbar n j) w
      (rightMaterialVec_atState hK eos n (interfacialConvexVel hK γbar w) P w l) = 0 := by
  let α := primVecAlpha hK w
  let ρ := primVecRho w
  let VI := interfacialConvexVel hK γbar w
  set dw := rightMaterialVec_atState hK eos n VI P w l
  have hVI_diff := hasFDerivAt_interfacialConvexNormalVel hK γbar n w hα hρ hγ_nonneg hγ_sum
  have hVI_zero : fderiv ℝ (fun x : PrimitiveVec K d ↦
      interfacialNormalVel (interfacialConvexVel hK γbar x) n) w dw = 0 :=
    materialField_linearlyDegenerate hK eos n γbar P w l hn hα hρ hγ_nonneg hγ_sum hσ
  have hm_fderiv : HasFDerivAt (fun x : PrimitiveVec K d ↦ primVecAlpha hK x j * primVecRho x j)
      (ρ j • primVecAlphaFDeriv j + α j • primVecRhoFDeriv j) w :=
    ((hasFDerivAt_primVecAlpha hK w j).mul (hasFDerivAt_primVecRho w j)).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ by simp [α, ρ, add_comm, mul_comm])
  have hrel_fderiv : HasFDerivAt (fun x : PrimitiveVec K d ↦
      phasicNormalVel (primVecVel x j) n - interfacialNormalVel (interfacialConvexVel hK γbar x) n)
      ((innerSL ℝ n).comp (primVecVelFDeriv j) -
        fderiv ℝ (fun x : PrimitiveVec K d ↦
          interfacialNormalVel (interfacialConvexVel hK γbar x) n) w) w :=
    (hasFDerivAt_phasicNormalVel_primVec n j w).sub hVI_diff.hasFDerivAt
  have hmrel : HasFDerivAt (fun x : PrimitiveVec K d ↦
      primVecAlpha hK x j * primVecRho x j *
        (phasicNormalVel (primVecVel x j) n -
          interfacialNormalVel (interfacialConvexVel hK γbar x) n)) _ w :=
    hm_fderiv.mul hrel_fderiv
  have hfn : materialRiemannInv_massFlux hK γbar n j = _ :=
    funext (materialRiemannInv_massFlux_def hK γbar n j)
  rw [hfn, hmrel.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, hVI_zero, sub_zero]
  have hid := material_drift_balance_identity hK eos n VI P w j l hn hα (hρ j) (hσ j)
  dsimp only [α, ρ, VI] at hid ⊢
  calc _ = ρ j * driftVel (primVecVel w j) (interfacialConvexVel hK γbar w) n *
          primVecAlphaFDeriv j dw +
        α j * driftVel (primVecVel w j) (interfacialConvexVel hK γbar w) n *
          primVecRhoFDeriv j dw +
        α j * ρ j * inner ℝ n (primVecVelFDeriv j dw) := by rw [driftVel_def]; ring
    _ = 0 := hid

/-- `(c)` Total normal momentum flux $\sum_{j=1}^K (\alpha_j p_j(\rho_j) + \alpha_j \rho_j
(v_{j,n} - V_{I,n})^2)$ as a function on `PrimitiveVec K d`. -/
def materialRiemannInv_momentumFlux {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (γbar : Fin K → ℝ) (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d) : ℝ :=
  ∑ j : Fin K, (primVecAlpha hK w j * (eos j).pressure (primVecRho w j) +
    primVecAlpha hK w j * primVecRho w j *
      (phasicNormalVel (primVecVel w j) n -
        interfacialNormalVel (interfacialConvexVel hK γbar w) n) ^ 2)

theorem materialRiemannInv_momentumFlux_def {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (γbar : Fin K → ℝ) (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d) :
    materialRiemannInv_momentumFlux hK eos γbar n w =
      ∑ j : Fin K, (primVecAlpha hK w j * (eos j).pressure (primVecRho w j) +
        primVecAlpha hK w j * primVecRho w j *
          (phasicNormalVel (primVecVel w j) n -
            interfacialNormalVel (interfacialConvexVel hK γbar w) n) ^ 2) := rfl

/-- `(c)` Under interfacial pressure balance (`InterfacialPressureBalanced P`), the total normal
momentum flux $\sum_{j=1}^K (\alpha_j p_j + \alpha_j \rho_j (v_{j,n} - V_{I,n})^2)$ is a Riemann
invariant of every material wave $\mathbf{r}_{I,l}$. -/
theorem fderiv_materialRiemannInv_momentumFlux_rightMaterialVec {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (n : EuclideanSpace ℝ (Fin d))
    (γbar : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (w : PrimitiveVec K d) (l : Fin (K - 1))
    (hn : ‖n‖ = 1) (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ k, 0 < primVecRho w k)
    (hγ_nonneg : ∀ k, 0 ≤ γbar k) (hγ_sum : ∑ k, γbar k = 1)
    (hP : InterfacialPressureBalanced P)
    (hσ : ∀ k, acousticShift (primVecVel w k) (interfacialConvexVel hK γbar w) n
      ((eos k).soundSpeed (primVecRho w k)) ≠ 0) :
    fderiv ℝ (materialRiemannInv_momentumFlux hK eos γbar n) w
      (rightMaterialVec_atState hK eos n (interfacialConvexVel hK γbar w) P w l) = 0 := by
  let α := primVecAlpha hK w
  let v := primVecVel w
  let ρ := primVecRho w
  let VI := interfacialConvexVel hK γbar w
  let p : Fin K → ℝ := fun k ↦ (eos k).pressure (ρ k)
  let c : Fin K → ℝ := fun k ↦ (eos k).soundSpeed (ρ k)
  set dw := rightMaterialVec_atState hK eos n VI P w l
  have hVI_diff := hasFDerivAt_interfacialConvexNormalVel hK γbar n w hα hρ hγ_nonneg hγ_sum
  have hVI_zero : fderiv ℝ (fun x : PrimitiveVec K d ↦
      interfacialNormalVel (interfacialConvexVel hK γbar x) n) w dw = 0 :=
    materialField_linearlyDegenerate hK eos n γbar P w l hn hα hρ hγ_nonneg hγ_sum hσ
  have hterm : ∀ j : Fin K,
      HasFDerivAt (fun x : PrimitiveVec K d ↦
          primVecAlpha hK x j * (eos j).pressure (primVecRho x j) +
          primVecAlpha hK x j * primVecRho x j *
            (phasicNormalVel (primVecVel x j) n -
              interfacialNormalVel (interfacialConvexVel hK γbar x) n) ^ 2)
        (((p j + ρ j * driftVel (v j) VI n ^ 2) • primVecAlphaFDeriv j +
          (α j * (eos j).pressureDeriv (ρ j) + α j * driftVel (v j) VI n ^ 2) •
            primVecRhoFDeriv j +
          (2 * α j * ρ j * driftVel (v j) VI n) •
            ((innerSL ℝ n).comp (primVecVelFDeriv j) -
              fderiv ℝ (fun x : PrimitiveVec K d ↦
                interfacialNormalVel (interfacialConvexVel hK γbar x) n) w))) w := by
    intro j
    have hp_fderiv : HasFDerivAt (fun x : PrimitiveVec K d ↦ (eos j).pressure (primVecRho x j))
        ((eos j).pressureDeriv (ρ j) • primVecRhoFDeriv j) w :=
      ((eos j).hasDerivAt_pressure (ρ j) (hρ j)).comp_hasFDerivAt w (hasFDerivAt_primVecRho w j)
    have hap_fderiv := (hasFDerivAt_primVecAlpha hK w j).mul hp_fderiv
    have hm_fderiv := (hasFDerivAt_primVecAlpha hK w j).mul (hasFDerivAt_primVecRho w j)
    have hrel_fderiv : HasFDerivAt (fun x : PrimitiveVec K d ↦
        phasicNormalVel (primVecVel x j) n -
          interfacialNormalVel (interfacialConvexVel hK γbar x) n)
        ((innerSL ℝ n).comp (primVecVelFDeriv j) -
          fderiv ℝ (fun x : PrimitiveVec K d ↦
            interfacialNormalVel (interfacialConvexVel hK γbar x) n) w) w :=
      (hasFDerivAt_phasicNormalVel_primVec n j w).sub hVI_diff.hasFDerivAt
    have hsq_fderiv : HasFDerivAt (fun x : PrimitiveVec K d ↦
        (phasicNormalVel (primVecVel x j) n -
          interfacialNormalVel (interfacialConvexVel hK γbar x) n) ^ 2)
        ((2 * driftVel (v j) VI n) •
          ((innerSL ℝ n).comp (primVecVelFDeriv j) -
            fderiv ℝ (fun x : PrimitiveVec K d ↦
              interfacialNormalVel (interfacialConvexVel hK γbar x) n) w)) w := by
      simpa only [sq, mul_one, Pi.mul_apply, Pi.sub_apply] using
        ((hrel_fderiv.mul hrel_fderiv).mul_const (1 : ℝ)).congr_fderiv
          (ContinuousLinearMap.ext fun dx ↦ by
            simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
              innerSL_apply_apply, smul_eq_mul]
            dsimp only [v, VI]; rw [driftVel_def]; ring)
    refine (hap_fderiv.add (hm_fderiv.mul hsq_fderiv)).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Pi.mul_apply, smul_eq_mul]
    dsimp only [α, v, ρ, VI, p]; rw [driftVel_def]; ring
  have hsum_fderiv : HasFDerivAt (materialRiemannInv_momentumFlux hK eos γbar n)
      (∑ j : Fin K,
        ((p j + ρ j * driftVel (v j) VI n ^ 2) • primVecAlphaFDeriv j +
          (α j * (eos j).pressureDeriv (ρ j) + α j * driftVel (v j) VI n ^ 2) •
            primVecRhoFDeriv j +
          (2 * α j * ρ j * driftVel (v j) VI n) •
            ((innerSL ℝ n).comp (primVecVelFDeriv j) -
              fderiv ℝ (fun x : PrimitiveVec K d ↦
                interfacialNormalVel (interfacialConvexVel hK γbar x) n) w))) w := by
    convert HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j using 1
    ext x; simp [materialRiemannInv_momentumFlux_def, Finset.sum_apply]
  rw [hsum_fderiv.fderiv]
  simp only [sum_apply, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, hVI_zero, sub_zero]
  set σ_fn : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
  set κ₀ := kappaZero α σ_fn
  have h_summand : ∀ j : Fin K,
      ((p j + ρ j * driftVel (v j) VI n ^ 2) * primVecAlphaFDeriv j dw +
        (α j * (eos j).pressureDeriv (ρ j) + α j * driftVel (v j) VI n ^ 2) *
          primVecRhoFDeriv j dw +
        2 * α j * ρ j * driftVel (v j) VI n * inner ℝ n (primVecVelFDeriv j dw)) =
      κ₀ * (p j * extendAlphaFDeriv j (fun m ↦ if m = l then 1 else 0) -
        α j * ρ j * betaCoeff α ρ p P j l) := by
    intro j
    have hid := material_drift_balance_identity hK eos n VI P w j l hn hα (hρ j) (hσ j)
    have h1 : (p j + ρ j * driftVel (v j) VI n ^ 2) * primVecAlphaFDeriv j dw +
        (α j * (eos j).pressureDeriv (ρ j) + α j * driftVel (v j) VI n ^ 2) *
          primVecRhoFDeriv j dw +
        2 * α j * ρ j * driftVel (v j) VI n * inner ℝ n (primVecVelFDeriv j dw) =
        p j * primVecAlphaFDeriv j dw +
          α j * (eos j).pressureDeriv (ρ j) * primVecRhoFDeriv j dw +
          α j * ρ j * driftVel (v j) VI n * inner ℝ n (primVecVelFDeriv j dw) +
          driftVel (v j) VI n *
            (ρ j * driftVel (v j) VI n * primVecAlphaFDeriv j dw +
              α j * driftVel (v j) VI n * primVecRhoFDeriv j dw +
              α j * ρ j * inner ℝ n (primVecVelFDeriv j dw)) := by ring
    rw [h1, hid, mul_zero, add_zero]
    have hdα : primVecAlphaFDeriv j dw =
        κ₀ * extendAlphaFDeriv j (fun m ↦ if m = l then 1 else 0) := by
      rw [primVecAlphaFDeriv_apply]
      have hdw1 : dw.1 = κ₀ • (fun m : Fin (K - 1) ↦ if m = l then 1 else 0) := by
        ext m; dsimp only [dw]
        rw [rightMaterialVec_atState_def, rightMaterialVec_primVec_fst]
        simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [κ₀, σ_fn, c, α, v, ρ]
      rw [hdw1, (extendAlphaFDeriv j).map_smul, smul_eq_mul]
    have hdρ : primVecRhoFDeriv j dw =
        κ₀ * ((α j * c j ^ 2 * betaCoeff α ρ p P j l -
          driftVel (v j) VI n ^ 2 * gammaCoeff c j l) * ρ j / (α j * σ_fn j)) / c j ^ 2 := rfl
    have hdv : inner ℝ n (primVecVelFDeriv j dw) =
        κ₀ * ((gammaCoeff c j l - α j * betaCoeff α ρ p P j l) *
          driftVel (v j) VI n / (α j * σ_fn j)) := by
      rw [primVecVelFDeriv_apply, show dw = rightMaterialVec_atState hK eos n VI P w l from rfl,
        rightMaterialVec_atState_def, rightMaterialVec_primVec_vel, inner_smul_right,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    have hp'_eq : (eos j).pressureDeriv (ρ j) = c j ^ 2 := ((eos j).sq_soundSpeed (hρ j)).symm
    have hαj : α j ≠ 0 := isSaturated_ne_zero hα j
    have hcj : c j ≠ 0 := ((eos j).soundSpeed_pos (hρ j)).ne'
    have hσj : σ_fn j ≠ 0 := hσ j
    have hσ_eq : σ_fn j = driftVel (v j) VI n ^ 2 - c j ^ 2 := acousticShift_def (v j) VI n (c j)
    rw [hdα, hdρ, hdv, hp'_eq]
    field_simp [hαj, hcj, hσj]; rw [hσ_eq]; ring
  simp_rw [h_summand, ← Finset.mul_sum]
  suffices hzero : (∑ j : Fin K,
      (p j * extendAlphaFDeriv j (fun m ↦ if m = l then 1 else 0) -
        α j * ρ j * betaCoeff α ρ p P j l)) = 0 by rw [hzero, mul_zero]
  let lK : Fin K := Fin.castLE (Nat.sub_le K 1) l
  let lastK : Fin K := ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩
  have hne_lk_last : lK ≠ lastK := fun h ↦ by
    have hv : l.val = K - 1 := congr_arg (fun z : Fin K ↦ z.val) h; omega
  have hterm_id : ∀ j : Fin K,
      p j * extendAlphaFDeriv j (fun m ↦ if m = l then 1 else 0) -
        α j * ρ j * betaCoeff α ρ p P j l =
      (if j = lastK then 0 else P j lastK) - (if j = lK then 0 else P j lK) := by
    intro j
    have hαj : α j ≠ 0 := isSaturated_ne_zero hα j
    have hρj : ρ j ≠ 0 := (hρ j).ne'
    have hgam : extendAlphaFDeriv j (fun m ↦ if m = l then 1 else 0) =
        (if j = lK then 1 else 0) - (if j = lastK then 1 else 0) := by
      have h1 := gammaCoeff_eq_extendAlphaFDeriv c j l
      rw [gammaCoeff_def] at h1
      have hcj : c j ^ 2 ≠ 0 := pow_ne_zero 2 ((eos j).soundSpeed_pos (hρ j)).ne'
      exact mul_left_cancel₀ hcj h1.symm
    rw [hgam, betaCoeff_def]
    dsimp only [lK, lastK] at hgam hne_lk_last ⊢
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne_lk_last
    · rw [sub_zero, zero_sub, neg_div, mul_neg, sub_neg_eq_add,
        mul_div_cancel₀ _ (mul_ne_zero hαj hρj)]; ring
    · rw [zero_sub, sub_zero, mul_div_cancel₀ _ (mul_ne_zero hαj hρj)]; ring
    · rw [zero_sub, mul_div_cancel₀ _ (mul_ne_zero hαj hρj)]; ring
  simp_rw [hterm_id, Finset.sum_sub_distrib]
  have hs1 : (∑ j : Fin K, if j = lK then (0 : ℝ) else P j lK) =
      ∑ j ∈ Finset.univ.filter (· ≠ lK), P j lK := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j = lK <;> simp [h]
  have hs2 : (∑ j : Fin K, if j = lastK then (0 : ℝ) else P j lastK) =
      ∑ j : Fin (K - 1), P (Fin.castLE (Nat.sub_le K 1) j) lastK := by
    rcases K with _ | N
    · exact Fin.elim0 l
    · rw [Fin.sum_univ_castSucc]
      have hlast : (Fin.last N : Fin (N + 1)) = lastK := rfl
      simp only [hlast, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : j.castSucc ≠ lastK := fun h ↦ by
        have hv : j.val = N := congr_arg Fin.val h; omega
      simp [hne, show Fin.castLE (Nat.sub_le (N + 1) 1) j = j.castSucc from Fin.ext rfl]
  rw [hs2, hs1, sub_eq_zero]
  exact (hP l).symm

/-- Interfacial pressure closure $P_{m,l} = \beta_m p_l + p_m (1 - \beta_m)$ used in Proposition 3.3
Part 3 `(d)` (`\eqref{eq:RiemannInvariants-material-other}`). -/
def interfacialPressureEnthalpyClosure {K : ℕ} (β p : Fin K → ℝ) (m l : Fin K) : ℝ :=
  β m * p l + p m * (1 - β m)

theorem interfacialPressureEnthalpyClosure_def {K : ℕ} (β p : Fin K → ℝ) (m l : Fin K) :
    interfacialPressureEnthalpyClosure β p m l = β m * p l + p m * (1 - β m) := rfl

/-- The interfacial pressure closure $P_{m,l} = \beta_m p_l + p_m (1 - \beta_m)$ satisfies
`InterfacialPressureBalanced` whenever $\sum_{m=1}^K \beta_m = 1$. -/
theorem interfacialPressureBalanced_interfacialPressureEnthalpyClosure {K : ℕ}
    {β : Fin K → ℝ} (p : Fin K → ℝ) (hβ : ∑ m, β m = 1) :
    InterfacialPressureBalanced (interfacialPressureEnthalpyClosure β p) := by
  intro l
  let lK : Fin K := Fin.castLE (Nat.sub_le K 1) l
  let lastK : Fin K := ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩
  have hcol : ∀ q : Fin K,
      (∑ m ∈ Finset.univ.filter (· ≠ q), interfacialPressureEnthalpyClosure β p m q) =
      ∑ m : Fin K, p m * (1 - β m) := by
    intro q
    rw [Finset.sum_filter]
    have hrewrite : (∑ m : Fin K,
        if m ≠ q then interfacialPressureEnthalpyClosure β p m q else 0) =
        ∑ m : Fin K, ((if m ≠ q then β m else 0) * p q +
          (if m ≠ q then p m * (1 - β m) else 0)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp [interfacialPressureEnthalpyClosure_def]
    rw [hrewrite, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hβ_rem : (∑ m : Fin K, if m ≠ q then β m else 0) = 1 - β q := by
      have hsplit := Finset.add_sum_erase Finset.univ β (Finset.mem_univ q)
      rw [hβ] at hsplit
      have herase : (∑ m ∈ Finset.univ.erase q, β m) = ∑ m : Fin K, if m ≠ q then β m else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext m; simp [Finset.mem_erase]
      linarith
    have hp_rem : (∑ m : Fin K, if m ≠ q then p m * (1 - β m) else 0) =
        (∑ m : Fin K, p m * (1 - β m)) - p q * (1 - β q) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun m ↦ p m * (1 - β m)) (Finset.mem_univ q)
      have herase : (∑ m ∈ Finset.univ.erase q, p m * (1 - β m)) =
          ∑ m : Fin K, if m ≠ q then p m * (1 - β m) else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext m; simp [Finset.mem_erase]
      linarith
    rw [hβ_rem, hp_rem]; ring
  have hs2 : (∑ m : Fin (K - 1),
      interfacialPressureEnthalpyClosure β p (Fin.castLE (Nat.sub_le K 1) m) lastK) =
      ∑ m ∈ Finset.univ.filter (· ≠ lastK), interfacialPressureEnthalpyClosure β p m lastK := by
    rcases K with _ | N
    · exact Fin.elim0 l
    · rw [Finset.sum_filter, Fin.sum_univ_castSucc]
      have hlast : (Fin.last N : Fin (N + 1)) = lastK := rfl
      simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hne : m.castSucc ≠ lastK := fun h ↦ by
        have hv : m.val = N := congr_arg Fin.val h; omega
      simp [hne, show Fin.castLE (Nat.sub_le (N + 1) 1) m = m.castSucc from Fin.ext rfl]
  rw [hcol lK, hs2, hcol lastK]

/-- `(d)` Phasic specific total enthalpy $\bar{h}_j(\rho_j) + \frac{1}{2}(v_{j,n} - V_{I,n})^2$
as a function on `PrimitiveVec K d`. -/
def materialRiemannInv_totalEnthalpy {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (γbar : Fin K → ℝ) (n : EuclideanSpace ℝ (Fin d)) (j : Fin K) (w : PrimitiveVec K d) : ℝ :=
  (eos j).enthalpy (primVecRho w j) +
    (phasicNormalVel (primVecVel w j) n -
      interfacialNormalVel (interfacialConvexVel hK γbar w) n) ^ 2 / 2

theorem materialRiemannInv_totalEnthalpy_def {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (γbar : Fin K → ℝ) (n : EuclideanSpace ℝ (Fin d)) (j : Fin K) (w : PrimitiveVec K d) :
    materialRiemannInv_totalEnthalpy hK eos γbar n j w =
      (eos j).enthalpy (primVecRho w j) +
        (phasicNormalVel (primVecVel w j) n -
          interfacialNormalVel (interfacialConvexVel hK γbar w) n) ^ 2 / 2 := rfl

/-- `(d)` When $\mathbf{V}_I = \mathbf{v}_K$ ($\bar{\gamma} = \mathbf{e}_{K-1}$) and
$P_{m,l} = \beta_m p_l + p_m(1 - \beta_m)$, the phasic total enthalpy
$\bar{h}_j(\rho_j) + \frac{1}{2}(v_{j,n} - V_{I,n})^2$ for $j < K - 1$ is a Riemann invariant of
every material wave $\mathbf{r}_{I,k}$. -/
theorem fderiv_materialRiemannInv_totalEnthalpy_rightMaterialVec {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (n : EuclideanSpace ℝ (Fin d))
    (w : PrimitiveVec K d) (j k : Fin (K - 1))
    (hn : ‖n‖ = 1) (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ m, 0 < primVecRho w m)
    (hσ : ∀ m, acousticShift (primVecVel w m)
      (interfacialConvexVel hK (Pi.single ⟨K - 1, by omega⟩ 1) w) n
      ((eos m).soundSpeed (primVecRho w m)) ≠ 0) :
    let lastK : Fin K := ⟨K - 1, by omega⟩
    let jK : Fin K := Fin.castLE (Nat.sub_le K 1) j
    let γbar : Fin K → ℝ := Pi.single lastK 1
    let p : Fin K → ℝ := fun m ↦ (eos m).pressure (primVecRho w m)
    let P := interfacialPressureEnthalpyClosure (interfacialConvexCoeff hK γbar w) p
    fderiv ℝ (materialRiemannInv_totalEnthalpy hK eos γbar n jK) w
      (rightMaterialVec_atState hK eos n (interfacialConvexVel hK γbar w) P w k) = 0 := by
  intro lastK jK γbar p P
  let α := primVecAlpha hK w
  let v := primVecVel w
  let ρ := primVecRho w
  let VI := interfacialConvexVel hK γbar w
  let c : Fin K → ℝ := fun m ↦ (eos m).soundSpeed (ρ m)
  have hγ_nn : ∀ m, 0 ≤ γbar m := fun m ↦ by
    by_cases hm : m = lastK <;> simp [γbar, hm]
  have hγ_sum : ∑ m, γbar m = 1 := by simp [γbar]
  set dw := rightMaterialVec_atState hK eos n VI P w k
  have hVI_diff := hasFDerivAt_interfacialConvexNormalVel hK γbar n w hα hρ hγ_nn hγ_sum
  have hVI_zero : fderiv ℝ (fun x : PrimitiveVec K d ↦
      interfacialNormalVel (interfacialConvexVel hK γbar x) n) w dw = 0 :=
    materialField_linearlyDegenerate hK eos n γbar P w k hn hα hρ hγ_nn hγ_sum hσ
  have hh_fderiv := ((eos jK).hasDerivAt_enthalpy (hρ jK)).comp_hasFDerivAt w
    (hasFDerivAt_primVecRho w jK)
  have hrel_fderiv : HasFDerivAt (fun x : PrimitiveVec K d ↦
      phasicNormalVel (primVecVel x jK) n -
        interfacialNormalVel (interfacialConvexVel hK γbar x) n)
      ((innerSL ℝ n).comp (primVecVelFDeriv jK) -
        fderiv ℝ (fun x : PrimitiveVec K d ↦
          interfacialNormalVel (interfacialConvexVel hK γbar x) n) w) w :=
    (hasFDerivAt_phasicNormalVel_primVec n jK w).sub hVI_diff.hasFDerivAt
  have hkin_fderiv : HasFDerivAt (fun x : PrimitiveVec K d ↦
      (phasicNormalVel (primVecVel x jK) n -
        interfacialNormalVel (interfacialConvexVel hK γbar x) n) ^ 2 / 2)
      (driftVel (v jK) VI n •
        ((innerSL ℝ n).comp (primVecVelFDeriv jK) -
          fderiv ℝ (fun x : PrimitiveVec K d ↦
            interfacialNormalVel (interfacialConvexVel hK γbar x) n) w)) w := by
    simpa only [sq, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply] using
      ((hrel_fderiv.mul hrel_fderiv).mul_const (2⁻¹ : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun dx ↦ by
          simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            innerSL_apply_apply, smul_eq_mul]
          dsimp only [v, VI]; rw [driftVel_def]; ring)
  have hhtot : HasFDerivAt (fun x : PrimitiveVec K d ↦
      (eos jK).enthalpy (primVecRho x jK) +
        (phasicNormalVel (primVecVel x jK) n -
          interfacialNormalVel (interfacialConvexVel hK γbar x) n) ^ 2 / 2) _ w :=
    hh_fderiv.add hkin_fderiv
  have hfn : materialRiemannInv_totalEnthalpy hK eos γbar n jK = _ :=
    funext (materialRiemannInv_totalEnthalpy_def hK eos γbar n jK)
  rw [hfn, hhtot.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, hVI_zero, sub_zero]
  have hβ_jK : interfacialConvexCoeff hK γbar w jK = 0 := by
    have hj_ne : jK ≠ lastK := fun h ↦ by
      have hv : j.val = K - 1 := congr_arg Fin.val h; omega
    simp [interfacialConvexCoeff_def, γbar, hj_ne]
  have hbeta_zero : betaCoeff α ρ p P jK k = 0 := by
    have hP_diag : ∀ q : Fin K, P jK q = p jK := fun q ↦ by
      simp [P, interfacialPressureEnthalpyClosure_def, hβ_jK]
    rw [betaCoeff_def]; dsimp only
    rw [hP_diag, hP_diag]; split_ifs <;> simp
  set σ_fn : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
  set κ₀ := kappaZero α σ_fn
  have hdρ : primVecRhoFDeriv jK dw =
      κ₀ * ((α jK * c jK ^ 2 * betaCoeff α ρ p P jK k -
        driftVel (v jK) VI n ^ 2 * gammaCoeff c jK k) * ρ jK / (α jK * σ_fn jK)) / c jK ^ 2 := rfl
  have hdv : inner ℝ n (primVecVelFDeriv jK dw) =
      κ₀ * ((gammaCoeff c jK k - α jK * betaCoeff α ρ p P jK k) *
        driftVel (v jK) VI n / (α jK * σ_fn jK)) := by
    rw [primVecVelFDeriv_apply, show dw = rightMaterialVec_atState hK eos n VI P w k from rfl,
      rightMaterialVec_atState_def, rightMaterialVec_primVec_vel, inner_smul_right,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [hdρ, hdv, hbeta_zero]
  have hαj : α jK ≠ 0 := isSaturated_ne_zero hα jK
  have hρj : ρ jK ≠ 0 := (hρ jK).ne'
  have hcj : c jK ≠ 0 := ((eos jK).soundSpeed_pos (hρ jK)).ne'
  have hσj : σ_fn jK ≠ 0 := hσ jK
  dsimp only [α, v, ρ, VI, c, σ_fn] at hαj hρj hcj hσj ⊢
  field_simp [hαj, hρj, hcj, hσj]; ring

end MaterialOtherRiemannInvariants

/-! ### Sharp repaired completeness and linear independence for material waves -/

section MaterialCompleteness

private theorem card_subtype_ne_fin {n : ℕ} (k : Fin n) :
    Fintype.card { j : Fin n // j ≠ k } = n - 1 := by
  let instU : Unique { j : Fin n // j = k } := ⟨⟨⟨k, rfl⟩⟩, fun y ↦ Subtype.ext y.2⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  exact congr_arg (n - ·) (@Fintype.card_unique _ instU inferInstance)

/-- Index type for the complete system of $K(d+2) - 2$ material Riemann invariants in the setting of
Proposition 3.3 Part 3 `(d)`:
$K(d - 1)$ tangential velocities $\Psi_{j,l}$, $K - 2$ volume fractions $\Psi_{I,j}$ ($j \neq k$),
$1$ interfacial velocity $V_{I,n}$, $K - 1$ relative mass fluxes `(b)`, $1$ total momentum flux
`(c)`, and $K - 1$ total enthalpies `(d)`. -/
abbrev MaterialRiemannIdx (K d : ℕ) (k : Fin (K - 1)) :=
  (Fin K × Fin (d - 1)) ⊕ { j : Fin (K - 1) // j ≠ k } ⊕
    Unit ⊕ Fin (K - 1) ⊕ Unit ⊕ Fin (K - 1)

/-- Cardinality of `MaterialRiemannIdx K d k` is $K(d + 2) - 2$ for $K \ge 2$ and $d \ge 1$. -/
theorem card_materialRiemannIdx {K d : ℕ} (hK : 2 ≤ K) (hd : 1 ≤ d) (k : Fin (K - 1)) :
    Fintype.card (MaterialRiemannIdx K d k) = K * (d + 2) - 2 := by
  have h1 : 1 ≤ K - 1 := by omega
  have hKd : K ≤ K * d := Nat.le_mul_of_pos_right K (by omega)
  simp only [Fintype.card_sum, card_subtype_ne_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_add]
  omega

/-- Complete family of $K(d+2) - 2$ material Riemann invariant functions in the setting of
Proposition 3.3 Part 3 `(d)`. -/
def materialRiemannInv {K d : ℕ} (hK : 2 ≤ K) (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))
    (γbar : Fin K → ℝ) (k : Fin (K - 1)) :
    MaterialRiemannIdx K d k → PrimitiveVec K d → ℝ
  | Sum.inl (j, l) => riemannPsiTransport t j l
  | Sum.inr (Sum.inl ⟨j, _⟩) => riemannPsiAlpha j
  | Sum.inr (Sum.inr (Sum.inl ())) => materialRiemannInv_vel hK γbar n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
      materialRiemannInv_massFlux hK γbar n (Fin.castLE (Nat.sub_le K 1) j)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) =>
      materialRiemannInv_momentumFlux hK eos γbar n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) =>
      materialRiemannInv_totalEnthalpy hK eos γbar n (Fin.castLE (Nat.sub_le K 1) j)

/-- Every function in the repaired $K(d+2) - 2$ family `materialRiemannInv` is a Riemann
invariant of the $k$-th material wave $\mathbf{r}_{I,k}$ in the setting of `(d)`. -/
theorem riemannInvariants_material_repaired {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d) (k : Fin (K - 1))
    (hn : ‖n‖ = 1) (ht_n : ∀ m, inner ℝ (t m) n = 0)
    (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ m, 0 < primVecRho w m)
    (hσ : ∀ m, acousticShift (primVecVel w m)
      (interfacialConvexVel hK (Pi.single ⟨K - 1, by omega⟩ 1) w) n
      ((eos m).soundSpeed (primVecRho w m)) ≠ 0)
    (idx : MaterialRiemannIdx K d k) :
    let lastK : Fin K := ⟨K - 1, by omega⟩
    let γbar : Fin K → ℝ := Pi.single lastK 1
    let p : Fin K → ℝ := fun m ↦ (eos m).pressure (primVecRho w m)
    let P := interfacialPressureEnthalpyClosure (interfacialConvexCoeff hK γbar w) p
    fderiv ℝ (materialRiemannInv hK eos t n γbar k idx) w
      (rightMaterialVec_atState hK eos n (interfacialConvexVel hK γbar w) P w k) = 0 := by
  intro lastK γbar p P
  have hγ_nn : ∀ m, 0 ≤ γbar m := fun m ↦ by by_cases hm : m = lastK <;> simp [γbar, hm]
  have hγ_sum : ∑ m, γbar m = 1 := by simp [γbar]
  have hP : InterfacialPressureBalanced P :=
    interfacialPressureBalanced_interfacialPressureEnthalpyClosure p
      (sum_interfacialConvexCoeff_eq_one hK γbar w hα hρ hγ_nn hγ_sum)
  rcases idx with ⟨j, l⟩ | ⟨j, hjk⟩ | u | j | u | j
  · exact riemannPsiTransport_rightMaterialVec hK eos t n _ P w j l k ht_n
  · exact riemannPsiAlpha_rightMaterialVec hK eos n _ P w j k hjk
  · cases u
    exact fderiv_materialRiemannInv_vel_rightMaterialVec hK eos n γbar P w k hn hα hρ hγ_nn
      hγ_sum hσ
  · exact fderiv_materialRiemannInv_massFlux_rightMaterialVec hK eos n γbar P w
      (Fin.castLE (Nat.sub_le K 1) j) k hn hα hρ hγ_nn hγ_sum hσ
  · cases u
    exact fderiv_materialRiemannInv_momentumFlux_rightMaterialVec hK eos n γbar P w k hn hα hρ
      hγ_nn hγ_sum hP hσ
  · exact fderiv_materialRiemannInv_totalEnthalpy_rightMaterialVec hK eos n w j k hn hα hρ hσ

private theorem hasFDerivAt_interfacialNormalVel_last {K d : ℕ} (hK : 2 ≤ K)
    (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d)
    (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ m, 0 < primVecRho w m) :
    let lastK : Fin K := ⟨K - 1, by omega⟩
    let γbar : Fin K → ℝ := Pi.single lastK 1
    HasFDerivAt (fun x : PrimitiveVec K d ↦
      interfacialNormalVel (interfacialConvexVel hK γbar x) n)
      ((innerSL ℝ n).comp (primVecVelFDeriv lastK)) w := by
  intro lastK γbar
  have hcont : Continuous (fun x : PrimitiveVec K d ↦
      primVecAlpha hK x lastK * primVecRho x lastK) :=
    continuous_iff_continuousAt.2 fun x ↦
      (hasFDerivAt_primVecAlpha hK x lastK).continuousAt.mul
        (hasFDerivAt_primVecRho x lastK).continuousAt
  have hopen : IsOpen { x : PrimitiveVec K d | 0 < primVecAlpha hK x lastK * primVecRho x lastK } :=
    isOpen_lt continuous_const hcont
  have hw_mem : w ∈ { x : PrimitiveVec K d | 0 < primVecAlpha hK x lastK * primVecRho x lastK } :=
    mul_pos (hα.2 lastK).1 (hρ lastK)
  have hev : (fun x : PrimitiveVec K d ↦
      interfacialNormalVel (interfacialConvexVel hK γbar x) n) =ᶠ[𝓝 w]
      fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x lastK) n := by
    filter_upwards [hopen.mem_nhds hw_mem] with x hx
    have hVI : interfacialConvexVel hK γbar x = primVecVel x lastK := by
      rw [interfacialConvexVel_def, Finset.sum_eq_single lastK]
      · have hc : interfacialConvexCoeff hK γbar x lastK = 1 := by
          rw [interfacialConvexCoeff_def, Finset.sum_eq_single lastK]
          · simp only [γbar, Pi.single_eq_same, one_mul]; exact div_self hx.ne'
          · intro m _ hm; simp [γbar, hm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hc, one_smul]
      · intro m _ hm; simp [interfacialConvexCoeff_def, γbar, hm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hVI, interfacialNormalVel_def, phasicNormalVel_def]
  exact (hasFDerivAt_phasicNormalVel_primVec n lastK w).congr_of_eventuallyEq hev

/-- Linear independence of the $K(d+2) - 2$ Fréchet derivatives of `materialRiemannInv` in the
setting of Proposition 3.3 Part 3 `(d)` under non-resonance $\sigma_m \neq 0$. -/
theorem linearIndependent_fderiv_materialRiemannInv {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d) (k : Fin (K - 1))
    (hn : ‖n‖ = 1) (ht_n : ∀ m, inner ℝ (t m) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ m, 0 < primVecRho w m)
    (hσ : ∀ m, acousticShift (primVecVel w m)
      (interfacialConvexVel hK (Pi.single ⟨K - 1, by omega⟩ 1) w) n
      ((eos m).soundSpeed (primVecRho w m)) ≠ 0) :
    let lastK : Fin K := ⟨K - 1, by omega⟩
    let γbar : Fin K → ℝ := Pi.single lastK 1
    LinearIndependent ℝ (fun idx : MaterialRiemannIdx K d k ↦
      fderiv ℝ (materialRiemannInv hK eos t n γbar k idx) w) := by
  intro lastK γbar
  rw [Fintype.linearIndependent_iff]
  intro a
  set a_tr := fun p : Fin K × Fin (d - 1) ↦ a (Sum.inl p)
  set a_al := fun p : { j : Fin (K - 1) // j ≠ k } ↦ a (Sum.inr (Sum.inl p))
  set a_vl := a (Sum.inr (Sum.inr (Sum.inl ())))
  set a_mf := fun j : Fin (K - 1) ↦ a (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
  set a_mm := a (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
  set a_en := fun j : Fin (K - 1) ↦ a (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))
  have hVI_fderiv := hasFDerivAt_interfacialNormalVel_last hK n w hα hρ
  have hVI_val : interfacialNormalVel (interfacialConvexVel hK γbar w) n =
      phasicNormalVel (primVecVel w lastK) n := by
    have hVI : interfacialConvexVel hK γbar w = primVecVel w lastK := by
      rw [interfacialConvexVel_def, Finset.sum_eq_single lastK]
      · have hc : interfacialConvexCoeff hK γbar w lastK = 1 := by
          rw [interfacialConvexCoeff_def, Finset.sum_eq_single lastK]
          · simp only [γbar, Pi.single_eq_same, one_mul]
            exact div_self (mul_pos (hα.2 lastK).1 (hρ lastK)).ne'
          · intro m _ hm; simp [γbar, hm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hc, one_smul]
      · intro m _ hm; simp [interfacialConvexCoeff_def, γbar, hm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hVI, interfacialNormalVel_def, phasicNormalVel_def]
  have hf_vel : fderiv ℝ (materialRiemannInv_vel hK γbar n) w =
      (innerSL ℝ n).comp (primVecVelFDeriv lastK) := hVI_fderiv.fderiv
  have hf_mf : ∀ j : Fin (K - 1),
      fderiv ℝ (materialRiemannInv_massFlux hK γbar n (Fin.castLE (Nat.sub_le K 1) j)) w =
        (primVecRho w (Fin.castLE (Nat.sub_le K 1) j) *
            driftVel (primVecVel w (Fin.castLE (Nat.sub_le K 1) j))
              (interfacialConvexVel hK γbar w) n) •
          primVecAlphaFDeriv (Fin.castLE (Nat.sub_le K 1) j) +
        (primVecAlpha hK w (Fin.castLE (Nat.sub_le K 1) j) *
            driftVel (primVecVel w (Fin.castLE (Nat.sub_le K 1) j))
              (interfacialConvexVel hK γbar w) n) •
          primVecRhoFDeriv (Fin.castLE (Nat.sub_le K 1) j) +
        (primVecAlpha hK w (Fin.castLE (Nat.sub_le K 1) j) *
            primVecRho w (Fin.castLE (Nat.sub_le K 1) j)) •
          ((innerSL ℝ n).comp (primVecVelFDeriv (Fin.castLE (Nat.sub_le K 1) j)) -
            (innerSL ℝ n).comp (primVecVelFDeriv lastK)) := by
    intro j
    let jK := Fin.castLE (Nat.sub_le K 1) j
    have hm : HasFDerivAt (fun x : PrimitiveVec K d ↦ primVecAlpha hK x jK * primVecRho x jK)
        (primVecRho w jK • primVecAlphaFDeriv jK + primVecAlpha hK w jK • primVecRhoFDeriv jK) w :=
      ((hasFDerivAt_primVecAlpha hK w jK).mul (hasFDerivAt_primVecRho w jK)).congr_fderiv
        (ContinuousLinearMap.ext fun dx ↦ by simp [add_comm, mul_comm])
    have hr : HasFDerivAt (fun x : PrimitiveVec K d ↦
        phasicNormalVel (primVecVel x jK) n -
          interfacialNormalVel (interfacialConvexVel hK γbar x) n)
        ((innerSL ℝ n).comp (primVecVelFDeriv jK) -
          (innerSL ℝ n).comp (primVecVelFDeriv lastK)) w :=
      (hasFDerivAt_phasicNormalVel_primVec n jK w).sub hVI_fderiv
    refine (hm.mul hr).fderiv.trans (ContinuousLinearMap.ext fun dx ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [driftVel_def]; ring
  have hf_mm : fderiv ℝ (materialRiemannInv_momentumFlux hK eos γbar n) w =
      ∑ m : Fin K,
        (((eos m).pressure (primVecRho w m) +
            primVecRho w m * driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n ^ 2) •
          primVecAlphaFDeriv m +
        (primVecAlpha hK w m * (eos m).pressureDeriv (primVecRho w m) +
            primVecAlpha hK w m *
              driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n ^ 2) •
          primVecRhoFDeriv m +
        (2 * primVecAlpha hK w m * primVecRho w m *
            driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n) •
          ((innerSL ℝ n).comp (primVecVelFDeriv m) -
            (innerSL ℝ n).comp (primVecVelFDeriv lastK))) := by
    have hterm : ∀ m : Fin K,
        HasFDerivAt (fun x : PrimitiveVec K d ↦
            primVecAlpha hK x m * (eos m).pressure (primVecRho x m) +
            primVecAlpha hK x m * primVecRho x m *
              (phasicNormalVel (primVecVel x m) n -
                interfacialNormalVel (interfacialConvexVel hK γbar x) n) ^ 2)
          (((eos m).pressure (primVecRho w m) +
              primVecRho w m * driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n ^ 2) •
            primVecAlphaFDeriv m +
          (primVecAlpha hK w m * (eos m).pressureDeriv (primVecRho w m) +
              primVecAlpha hK w m *
                driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n ^ 2) •
            primVecRhoFDeriv m +
          (2 * primVecAlpha hK w m * primVecRho w m *
              driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n) •
            ((innerSL ℝ n).comp (primVecVelFDeriv m) -
              (innerSL ℝ n).comp (primVecVelFDeriv lastK))) w := by
      intro m
      have hp := (hasFDerivAt_primVecAlpha hK w m).mul
        (((eos m).hasDerivAt_pressure (primVecRho w m) (hρ m)).comp_hasFDerivAt w
          (hasFDerivAt_primVecRho w m))
      have hm := (hasFDerivAt_primVecAlpha hK w m).mul (hasFDerivAt_primVecRho w m)
      have hr := (hasFDerivAt_phasicNormalVel_primVec n m w).sub hVI_fderiv
      have hsq : HasFDerivAt (fun x : PrimitiveVec K d ↦
          (phasicNormalVel (primVecVel x m) n -
            interfacialNormalVel (interfacialConvexVel hK γbar x) n) ^ 2)
          ((2 * driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n) •
            ((innerSL ℝ n).comp (primVecVelFDeriv m) -
              (innerSL ℝ n).comp (primVecVelFDeriv lastK))) w := by
        simpa only [sq, mul_one, Pi.mul_apply, Pi.sub_apply] using
          ((hr.mul hr).mul_const (1 : ℝ)).congr_fderiv
            (ContinuousLinearMap.ext fun dx ↦ by
              simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
                innerSL_apply_apply, Pi.sub_apply, smul_eq_mul]
              rw [driftVel_def]; ring)
      refine (hp.add (hm.mul hsq)).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul]
      rw [driftVel_def]; ring
    have hsum : HasFDerivAt (materialRiemannInv_momentumFlux hK eos γbar n)
        (∑ m : Fin K,
          (((eos m).pressure (primVecRho w m) +
              primVecRho w m * driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n ^ 2) •
            primVecAlphaFDeriv m +
          (primVecAlpha hK w m * (eos m).pressureDeriv (primVecRho w m) +
              primVecAlpha hK w m *
                driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n ^ 2) •
            primVecRhoFDeriv m +
          (2 * primVecAlpha hK w m * primVecRho w m *
              driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n) •
            ((innerSL ℝ n).comp (primVecVelFDeriv m) -
              (innerSL ℝ n).comp (primVecVelFDeriv lastK)))) w := by
      convert HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦ hterm m using 1
      ext x; simp [materialRiemannInv_momentumFlux_def, Finset.sum_apply]
    exact hsum.fderiv
  have hf_en : ∀ j : Fin (K - 1),
      fderiv ℝ (materialRiemannInv_totalEnthalpy hK eos γbar n (Fin.castLE (Nat.sub_le K 1) j)) w =
        ((eos (Fin.castLE (Nat.sub_le K 1) j)).soundSpeed
            (primVecRho w (Fin.castLE (Nat.sub_le K 1) j)) ^ 2 /
          primVecRho w (Fin.castLE (Nat.sub_le K 1) j)) •
          primVecRhoFDeriv (Fin.castLE (Nat.sub_le K 1) j) +
        driftVel (primVecVel w (Fin.castLE (Nat.sub_le K 1) j))
            (interfacialConvexVel hK γbar w) n •
          ((innerSL ℝ n).comp (primVecVelFDeriv (Fin.castLE (Nat.sub_le K 1) j)) -
            (innerSL ℝ n).comp (primVecVelFDeriv lastK)) := by
    intro j
    let jK := Fin.castLE (Nat.sub_le K 1) j
    have hh := ((eos jK).hasDerivAt_enthalpy (hρ jK)).comp_hasFDerivAt w
      (hasFDerivAt_primVecRho w jK)
    have hr := (hasFDerivAt_phasicNormalVel_primVec n jK w).sub hVI_fderiv
    have hkin : HasFDerivAt (fun x : PrimitiveVec K d ↦
        (phasicNormalVel (primVecVel x jK) n -
          interfacialNormalVel (interfacialConvexVel hK γbar x) n) ^ 2 / 2)
        (driftVel (primVecVel w jK) (interfacialConvexVel hK γbar w) n •
          ((innerSL ℝ n).comp (primVecVelFDeriv jK) -
            (innerSL ℝ n).comp (primVecVelFDeriv lastK))) w := by
      simpa only [sq, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply] using
        ((hr.mul hr).mul_const (2⁻¹ : ℝ)).congr_fderiv
          (ContinuousLinearMap.ext fun dx ↦ by
            simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
              innerSL_apply_apply, Pi.sub_apply, smul_eq_mul]
            rw [driftVel_def]; ring)
    exact (hh.add hkin).fderiv
  intro ha
  have h_eval : ∀ dw : PrimitiveVec K d,
      (∑ p : Fin K × Fin (d - 1), a_tr p * inner ℝ (primVecVelFDeriv p.1 dw) (t p.2)) +
      (∑ p : { j : Fin (K - 1) // j ≠ k }, a_al p * dw.1 p.1) +
      a_vl * fderiv ℝ (materialRiemannInv_vel hK γbar n) w dw +
      (∑ j : Fin (K - 1),
        a_mf j * fderiv ℝ (materialRiemannInv_massFlux hK γbar n
          (Fin.castLE (Nat.sub_le K 1) j)) w dw) +
      a_mm * fderiv ℝ (materialRiemannInv_momentumFlux hK eos γbar n) w dw +
      (∑ j : Fin (K - 1),
        a_en j * fderiv ℝ (materialRiemannInv_totalEnthalpy hK eos γbar n
          (Fin.castLE (Nat.sub_le K 1) j)) w dw) = 0 := by
    intro dw
    have h0 := congr_arg (fun L : PrimitiveVec K d →L[ℝ] ℝ ↦ L dw) ha
    rw [sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
    simp only [Fintype.sum_unique, PUnit.default_eq_unit, smul_apply, smul_eq_mul,
      zero_apply, materialRiemannInv] at h0
    have htr : ∀ p : Fin K × Fin (d - 1),
        fderiv ℝ (riemannPsiTransport t p.1 p.2) w dw = inner ℝ (primVecVelFDeriv p.1 dw) (t p.2) :=
      fun p ↦ by rw [(hasFDerivAt_riemannPsiTransport t p.1 p.2 w).fderiv]; simp [real_inner_comm]
    have hal : ∀ p : { j : Fin (K - 1) // j ≠ k },
        fderiv ℝ (riemannPsiAlpha p.1) w dw = dw.1 p.1 :=
      fun p ↦ by rw [(hasFDerivAt_riemannPsiAlpha p.1 w).fderiv]; simp
    simp_rw [htr, hal] at h0
    dsimp only [a_tr, a_al, a_vl, a_mf, a_mm, a_en]
    linarith
  -- Step 1: Eliminate a_tr using tangential perturbations dw = (0, δ_{m,j₀} t_{l₀}, 0)
  have ha_tr : ∀ p : Fin K × Fin (d - 1), a_tr p = 0 := by
    rintro ⟨j₀, l₀⟩
    let dw : PrimitiveVec K d := (0, fun m ↦ (if m = j₀ then t l₀ else 0, 0))
    have h0 := h_eval dw
    have h_inner_n : ∀ m : Fin K, inner ℝ n (primVecVelFDeriv m dw) = 0 := fun m ↦ by
      simp only [primVecVelFDeriv_apply, dw]; split_ifs
      · rw [real_inner_comm]; exact ht_n l₀
      · exact inner_zero_right _
    have h_sum_tr :
        (∑ p : Fin K × Fin (d - 1), a_tr p * inner ℝ (primVecVelFDeriv p.1 dw) (t p.2)) =
        a_tr (j₀, l₀) := by
      rw [Finset.sum_eq_single (j₀, l₀)]
      · simp only [primVecVelFDeriv_apply, dw, ↓reduceIte]
        have h1 : inner ℝ (t l₀) (t l₀) = 1 := by
          simpa using (orthonormal_iff_ite.1 ht_orth) l₀ l₀
        rw [h1, mul_one]
      · rintro ⟨j, l⟩ _ hneq
        simp only [primVecVelFDeriv_apply, dw]; by_cases hj : j = j₀
        · subst hj; have hl : l ≠ l₀ := fun h ↦ hneq (Prod.ext rfl h)
          simp only [↓reduceIte]
          have h1 : inner ℝ (t l₀) (t l) = 0 := by
            simpa [hl.symm] using (orthonormal_iff_ite.1 ht_orth) l₀ l
          rw [h1, mul_zero]
        · simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h_sum_tr, hf_vel, hf_mm] at h0
    simp only [hf_mf, hf_en, add_apply, sub_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, primVecAlphaFDeriv_apply,
      primVecRhoFDeriv_apply, extendAlphaFDeriv_apply, h_inner_n, dw] at h0
    simpa using h0
  -- Step 2: Eliminate a_mm using pure density perturbation on lastK
  have ha_mm : a_mm = 0 := by
    let dw : PrimitiveVec K d := (0, fun m ↦ (0, if m = lastK then 1 else 0))
    have h0 := h_eval dw
    have hδ_last : driftVel (primVecVel w lastK) (interfacialConvexVel hK γbar w) n = 0 := by
      rw [driftVel_def, hVI_val, sub_self]
    have h_vel_zero : ∀ m : Fin K, inner ℝ n (primVecVelFDeriv m dw) = 0 := fun m ↦ by
      simp [dw]
    have h_alpha_zero : ∀ m : Fin K, primVecAlphaFDeriv m dw = 0 := fun m ↦ by
      simp [dw]
    rw [hf_vel, hf_mm] at h0
    simp only [ha_tr, hf_mf, hf_en, add_apply, sub_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, h_vel_zero, h_alpha_zero,
      zero_mul, Finset.sum_const_zero, zero_add, sub_self, smul_eq_mul] at h0
    simp only [mul_zero, add_zero, zero_add] at h0
    have h_mf_zero : (∑ j : Fin (K - 1),
        a_mf j * (primVecAlpha hK w (Fin.castLE (Nat.sub_le K 1) j) *
          driftVel (primVecVel w (Fin.castLE (Nat.sub_le K 1) j))
            (interfacialConvexVel hK γbar w) n *
          primVecRhoFDeriv (Fin.castLE (Nat.sub_le K 1) j) dw)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Fin.castLE (Nat.sub_le K 1) j ≠ lastK := fun h ↦ by
        have hv : j.val = K - 1 := congr_arg Fin.val h; omega
      simp [dw, hne]
    have h_en_zero : (∑ j : Fin (K - 1),
        a_en j * ((eos (Fin.castLE (Nat.sub_le K 1) j)).soundSpeed
            (primVecRho w (Fin.castLE (Nat.sub_le K 1) j)) ^ 2 /
          primVecRho w (Fin.castLE (Nat.sub_le K 1) j) *
          primVecRhoFDeriv (Fin.castLE (Nat.sub_le K 1) j) dw)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Fin.castLE (Nat.sub_le K 1) j ≠ lastK := fun h ↦ by
        have hv : j.val = K - 1 := congr_arg Fin.val h; omega
      simp [dw, hne]
    have h_al_zero : (∑ p : { j : Fin (K - 1) // j ≠ k }, a_al p * dw.1 p.1) = 0 := by
      simp [dw]
    have hsum_mm : (∑ m : Fin K,
        (primVecAlpha hK w m * (eos m).pressureDeriv (primVecRho w m) +
          primVecAlpha hK w m *
            driftVel (primVecVel w m) (interfacialConvexVel hK γbar w) n ^ 2) *
          primVecRhoFDeriv m dw) =
        primVecAlpha hK w lastK * (eos lastK).pressureDeriv (primVecRho w lastK) := by
      rw [Finset.sum_eq_single lastK]
      · simp [dw, hδ_last]
      · intro m _ hm; simp [dw, hm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h_al_zero, h_mf_zero, h_en_zero, hsum_mm] at h0
    simp only [zero_add, add_zero] at h0
    have hpos : primVecAlpha hK w lastK * (eos lastK).pressureDeriv (primVecRho w lastK) ≠ 0 :=
      mul_ne_zero (isSaturated_ne_zero hα lastK) ((eos lastK).pressureDeriv_pos _ (hρ lastK)).ne'
    exact (mul_eq_zero.1 h0).resolve_right hpos
  -- Step 3: Eliminate a_mf j and a_en j for each j : Fin (K - 1) via 2x2 non-resonant system
  have ha_mf_en : ∀ j : Fin (K - 1), a_mf j = 0 ∧ a_en j = 0 := by
    intro j₀
    let jK := Fin.castLE (Nat.sub_le K 1) j₀
    have hj_ne_last : jK ≠ lastK := fun h ↦ by
      have hv : j₀.val = K - 1 := congr_arg Fin.val h; omega
    let dw_v : PrimitiveVec K d := (0, fun m ↦ (if m = jK then n else 0, 0))
    let dw_ρ : PrimitiveVec K d := (0, fun m ↦ (0, if m = jK then 1 else 0))
    have hv0 := h_eval dw_v
    have hρ0 := h_eval dw_ρ
    rw [hf_vel] at hv0 hρ0
    simp only [ha_tr, ha_mm, zero_mul, Finset.sum_const_zero, zero_add, add_zero, hf_mf, hf_en,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      primVecAlphaFDeriv_apply, primVecVelFDeriv_apply, primVecRhoFDeriv_apply,
      extendAlphaFDeriv_apply, dw_v, dw_ρ] at hv0 hρ0
    simp only [Pi.zero_apply, neg_zero, dite_eq_ite, ite_self, mul_zero, Finset.sum_const_zero,
      zero_add, add_zero, inner_zero_right, sub_zero, smul_eq_mul, hj_ne_last.symm,
      ↓reduceIte] at hv0 hρ0
    have hsum_v : (∑ j : Fin (K - 1),
        a_mf j * (primVecAlpha hK w (Fin.castLE (Nat.sub_le K 1) j) *
          primVecRho w (Fin.castLE (Nat.sub_le K 1) j) *
          inner ℝ n (if Fin.castLE (Nat.sub_le K 1) j = jK then n else 0))) +
        (∑ j : Fin (K - 1),
        a_en j * (driftVel (primVecVel w (Fin.castLE (Nat.sub_le K 1) j))
          (interfacialConvexVel hK γbar w) n *
          inner ℝ n (if Fin.castLE (Nat.sub_le K 1) j = jK then n else 0))) =
        a_mf j₀ * (primVecAlpha hK w jK * primVecRho w jK) +
          a_en j₀ * driftVel (primVecVel w jK) (interfacialConvexVel hK γbar w) n := by
      congr 1
      · rw [Finset.sum_eq_single j₀]
        · simp [jK, hn]
        · intro j _ hj
          have hne : Fin.castLE (Nat.sub_le K 1) j ≠ jK := fun h ↦
            hj (Fin.ext (congr_arg (fun z : Fin K ↦ z.val) h))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_single j₀]
        · simp [jK, hn]
        · intro j _ hj
          have hne : Fin.castLE (Nat.sub_le K 1) j ≠ jK := fun h ↦
            hj (Fin.ext (congr_arg (fun z : Fin K ↦ z.val) h))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsum_ρ : (∑ j : Fin (K - 1),
        a_mf j * (primVecAlpha hK w (Fin.castLE (Nat.sub_le K 1) j) *
          driftVel (primVecVel w (Fin.castLE (Nat.sub_le K 1) j))
            (interfacialConvexVel hK γbar w) n *
          if Fin.castLE (Nat.sub_le K 1) j = jK then 1 else 0)) +
        (∑ j : Fin (K - 1),
        a_en j * ((eos (Fin.castLE (Nat.sub_le K 1) j)).soundSpeed
            (primVecRho w (Fin.castLE (Nat.sub_le K 1) j)) ^ 2 /
          primVecRho w (Fin.castLE (Nat.sub_le K 1) j) *
          if Fin.castLE (Nat.sub_le K 1) j = jK then 1 else 0)) =
        a_mf j₀ * (primVecAlpha hK w jK *
            driftVel (primVecVel w jK) (interfacialConvexVel hK γbar w) n) +
          a_en j₀ * ((eos jK).soundSpeed (primVecRho w jK) ^ 2 / primVecRho w jK) := by
      congr 1
      · rw [Finset.sum_eq_single j₀]
        · simp [jK]
        · intro j _ hj
          have hne : Fin.castLE (Nat.sub_le K 1) j ≠ jK := fun h ↦
            hj (Fin.ext (congr_arg (fun z : Fin K ↦ z.val) h))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_single j₀]
        · simp [jK]
        · intro j _ hj
          have hne : Fin.castLE (Nat.sub_le K 1) j ≠ jK := fun h ↦
            hj (Fin.ext (congr_arg (fun z : Fin K ↦ z.val) h))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum_v] at hv0
    rw [hsum_ρ] at hρ0
    set αj := primVecAlpha hK w jK
    set ρj := primVecRho w jK
    set δj := driftVel (primVecVel w jK) (interfacialConvexVel hK γbar w) n
    set cj := (eos jK).soundSpeed ρj
    have hαj : αj ≠ 0 := isSaturated_ne_zero hα jK
    have hρj : ρj ≠ 0 := (hρ jK).ne'
    have hσj : δj ^ 2 - cj ^ 2 ≠ 0 := by
      have h1 := hσ jK; rw [acousticShift_def] at h1; exact h1
    have hdet : αj * (cj ^ 2 - δj ^ 2) ≠ 0 :=
      mul_ne_zero hαj (neg_ne_zero.1 (by convert hσj using 1; ring))
    have hcomb_en : a_en j₀ * (αj * (cj ^ 2 - δj ^ 2)) = 0 := by
      have h1 : αj * ρj * (a_mf j₀ * (αj * δj) + a_en j₀ * (cj ^ 2 / ρj)) -
          αj * δj * (a_mf j₀ * (αj * ρj) + a_en j₀ * δj) = 0 := by rw [hρ0, hv0]; ring
      have h2 : αj * ρj * (a_mf j₀ * (αj * δj) + a_en j₀ * (cj ^ 2 / ρj)) -
          αj * δj * (a_mf j₀ * (αj * ρj) + a_en j₀ * δj) =
          a_en j₀ * (αj * (cj ^ 2 - δj ^ 2)) := by field_simp [hρj]; ring
      rw [← h2]; exact h1
    have ha_en_zero : a_en j₀ = 0 := (mul_eq_zero.1 hcomb_en).resolve_right hdet
    rw [ha_en_zero, zero_mul, add_zero] at hv0
    have ha_mf_zero : a_mf j₀ = 0 := (mul_eq_zero.1 hv0).resolve_right (mul_ne_zero hαj hρj)
    exact ⟨ha_mf_zero, ha_en_zero⟩
  -- Step 4: Eliminate a_vl using normal velocity perturbation on lastK
  have ha_vl : a_vl = 0 := by
    let dw : PrimitiveVec K d := (0, fun m ↦ (if m = lastK then n else 0, 0))
    have h0 := h_eval dw
    rw [hf_vel] at h0
    simp only [ha_tr, ha_mm, fun j ↦ (ha_mf_en j).1, fun j ↦ (ha_mf_en j).2, dw, Pi.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, primVecVelFDeriv_apply, ↓reduceIte, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one] at h0
    exact h0
  -- Step 5: Eliminate a_al p for each p : { j : Fin (K - 1) // j ≠ k }
  have ha_al : ∀ p : { j : Fin (K - 1) // j ≠ k }, a_al p = 0 := by
    intro p₀
    let dw : PrimitiveVec K d := (Pi.single p₀.1 1, fun _ ↦ (0, 0))
    have h0 := h_eval dw
    simp only [ha_tr, ha_mm, ha_vl, fun j ↦ (ha_mf_en j).1, fun j ↦ (ha_mf_en j).2, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero] at h0
    rw [Finset.sum_eq_single p₀] at h0
    · simpa [dw] using h0
    · intro p _ hp
      have hne : p.1 ≠ p₀.1 := fun h ↦ hp (Subtype.ext h)
      simp [dw, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  intro idx
  rcases idx with p | p | u | j | u | j
  · exact ha_tr p
  · exact ha_al p
  · cases u; exact ha_vl
  · exact (ha_mf_en j).1
  · cases u; exact ha_mm
  · exact (ha_mf_en j).2

end MaterialCompleteness

end Papers.arxiv_2407_06919
