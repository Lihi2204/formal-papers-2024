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

public import Papers.arxiv_2407_06919.Eigenstructure

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic Fields of Barotropic Baer–Nunziato Models

Formalizes the classification of characteristic fields into linearly degenerate and genuinely
nonlinear families in Section 3.2
of Hantke, Müller, Sikstel, and Thein (`arXiv:2407.06919v1`) under standard Lean axioms.

## Main declarations and source correspondence

*  (Part 1, transport waves): `rightTransportVec_primVec`,
  `transportField_linearlyDegenerate`.
*  (Part 2, acoustic waves): `rightAcousticVec_primVec`,
  `acousticField_directionalDeriv_eq`, `acousticField_genuinelyNonlinear`.
* ,
  ,  (Part 3, material
  waves): `interfacialConvexCoeff`, `interfacialConvexCoeff_nonneg`,
  `interfacialConvexCoeff_le_one`, `sum_interfacialConvexCoeff_eq_one`, `interfacialConvexVel`,
  `interfacialNormalVel_interfacialConvexVel`, `rightMaterialVec_primVec`,
  `materialField_linearlyDegenerate`.
* Benchmark instantiation: `table3LeftPrim_charfield_witness`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Section 3.2 (Proposition 3.2): Characteristic fields on `PrimitiveVec K d` -/

section CharacteristicFields

/-- Right transport eigenvector $\mathbf{r}_{k,i}$ expressed in the primitive-variable normed
space `PrimitiveVec K d` with components $(\alpha_1, \ldots, \alpha_{K-1},
(\mathbf{v}_1, \rho_1), \ldots, (\mathbf{v}_K, \rho_K))$. -/
def rightTransportVec_primVec {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin K) (i : Fin (d - 1)) : PrimitiveVec K d :=
  (0, fun k' ↦ (if k' = k then t i else 0, 0))

theorem rightTransportVec_primVec_def {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin K) (i : Fin (d - 1)) :
    rightTransportVec_primVec t k i = (0, fun k' ↦ (if k' = k then t i else 0, 0)) := rfl

@[simp, grind =] theorem rightTransportVec_primVec_fst {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k : Fin K) (i : Fin (d - 1)) :
    (rightTransportVec_primVec t k i).1 = 0 := rfl

@[simp, grind =] theorem rightTransportVec_primVec_vel {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k k' : Fin K) (i : Fin (d - 1)) :
    ((rightTransportVec_primVec t k i).2 k').1 = if k' = k then t i else 0 := rfl

@[simp, grind =] theorem rightTransportVec_primVec_rho {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k k' : Fin K) (i : Fin (d - 1)) :
    ((rightTransportVec_primVec t k i).2 k').2 = 0 := rfl

/-- Linear degeneracy of the tangential transport characteristic fields:
$\nabla_{\mathbf{w}} \lambda_{k,i}(\mathbf{w}) \cdot \mathbf{r}_{k,i}(\mathbf{w}) = 0$
whenever $\langle \mathbf{t}_i, \mathbf{n} \rangle = 0$. -/
theorem transportField_linearlyDegenerate {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d)
    (k : Fin K) (i : Fin (d - 1)) (ht_n : inner ℝ (t i) n = 0) :
    (fderiv ℝ (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n) w)
      (rightTransportVec_primVec t k i) = 0 := by
  have hfun : (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n) =
      (innerSL ℝ n) ∘ (fun x : PrimitiveVec K d ↦ primVecVel x k) := by
    ext x; simp [phasicNormalVel_def, real_inner_comm]
  rw [hfun, ((innerSL ℝ n).hasFDerivAt.comp w (hasFDerivAt_primVecVel w k)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, primVecVelFDeriv_apply,
    rightTransportVec_primVec_vel, ↓reduceIte]
  rw [real_inner_comm]; exact ht_n

/-- Right acoustic eigenvector $\mathbf{r}_{k,\pm}$ expressed in the primitive-variable normed
space `PrimitiveVec K d` using density perturbation $\delta \rho_k = 1$ (since
$\delta p_k = \bar{c}_k^2 \delta \rho_k$). -/
def rightAcousticVec_primVec {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k : Fin K) (sgn : ℝ) : PrimitiveVec K d :=
  (0, fun k' ↦ if k' = k then ((sgn * (c k / ρ k)) • n, 1) else (0, 0))

theorem rightAcousticVec_primVec_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k : Fin K) (sgn : ℝ) :
    rightAcousticVec_primVec n ρ c k sgn =
      (0, fun k' ↦ if k' = k then ((sgn * (c k / ρ k)) • n, 1) else (0, 0)) := rfl

@[simp, grind =] theorem rightAcousticVec_primVec_fst {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k : Fin K) (sgn : ℝ) :
    (rightAcousticVec_primVec n ρ c k sgn).1 = 0 := rfl

@[simp, grind =] theorem rightAcousticVec_primVec_vel {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k k' : Fin K) (sgn : ℝ) :
    ((rightAcousticVec_primVec n ρ c k sgn).2 k').1 =
      if k' = k then (sgn * (c k / ρ k)) • n else 0 := by
  rw [rightAcousticVec_primVec_def]; dsimp only; split_ifs <;> rfl

@[simp, grind =] theorem rightAcousticVec_primVec_rho {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k k' : Fin K) (sgn : ℝ) :
    ((rightAcousticVec_primVec n ρ c k sgn).2 k').2 = if k' = k then 1 else 0 := by
  rw [rightAcousticVec_primVec_def]; dsimp only; split_ifs <;> rfl

/-- Exact directional derivative of the acoustic wave speed $\lambda_{k,\pm} = v_{k,n} \pm
\bar{c}_k(\rho_k)$ along the right acoustic eigenvector $\mathbf{r}_{k,\pm}$:
$\nabla_{\mathbf{w}} \lambda_{k,\pm}(\mathbf{w}) \cdot \mathbf{r}_{k,\pm}(\mathbf{w}) =
\pm \frac{\bar{c}_k}{\rho_k} \mathcal{G}_k$. -/
theorem acousticField_directionalDeriv_eq {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d) (k : Fin K) (sgn : ℝ)
    (hn : ‖n‖ = 1) (hρ : 0 < primVecRho w k) :
    let ρ := primVecRho w
    let c : Fin K → ℝ := fun j ↦ (eos j).soundSpeed (ρ j)
    (fderiv ℝ (fun x : PrimitiveVec K d ↦
        phasicNormalVel (primVecVel x k) n + sgn * (eos k).soundSpeed (primVecRho x k)) w)
      (rightAcousticVec_primVec n ρ c k sgn) =
      sgn * (c k / ρ k) *
        fundamentalDeriv (eos k).pressureDeriv (eos k).pressureSecondDeriv (ρ k) := by
  intro ρ c
  have hp'_pos : 0 < (eos k).pressureDeriv (ρ k) := (eos k).pressureDeriv_pos (ρ k) hρ
  have hc_deriv : HasDerivAt (eos k).soundSpeed
      ((eos k).pressureSecondDeriv (ρ k) / (2 * Real.sqrt ((eos k).pressureDeriv (ρ k))))
      (ρ k) := by
    have hfun : (eos k).soundSpeed = fun r ↦ Real.sqrt ((eos k).pressureDeriv r) := by
      ext r; rw [BarotropicEos.soundSpeed_def, ConservationLaw.soundSpeed_def]
    rw [hfun]; exact ((eos k).hasDerivAt_pressureDeriv (ρ k) hρ).sqrt hp'_pos.ne'
  have hvel : HasFDerivAt (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n)
      ((innerSL ℝ n).comp (primVecVelFDeriv k)) w := by
    have hfun : (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n) =
        (innerSL ℝ n) ∘ (fun x : PrimitiveVec K d ↦ primVecVel x k) := by
      ext x; simp [phasicNormalVel_def, real_inner_comm]
    rw [hfun]; exact (innerSL ℝ n).hasFDerivAt.comp w (hasFDerivAt_primVecVel w k)
  have hsound : HasFDerivAt (fun x : PrimitiveVec K d ↦ sgn * (eos k).soundSpeed (primVecRho x k))
      ((sgn * ((eos k).pressureSecondDeriv (ρ k) /
        (2 * Real.sqrt ((eos k).pressureDeriv (ρ k))))) • primVecRhoFDeriv k) w := by
    refine ((hc_deriv.comp_hasFDerivAt w (hasFDerivAt_primVecRho w k)).const_mul sgn).congr_fderiv
      (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp only [smul_apply, primVecRhoFDeriv_apply, smul_eq_mul]; ring
  have hadd : (fun x : PrimitiveVec K d ↦
      phasicNormalVel (primVecVel x k) n + sgn * (eos k).soundSpeed (primVecRho x k)) =
      (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n) +
        (fun x : PrimitiveVec K d ↦ sgn * (eos k).soundSpeed (primVecRho x k)) := rfl
  rw [hadd, (hvel.add hsound).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    primVecVelFDeriv_apply, primVecRhoFDeriv_apply, rightAcousticVec_primVec_vel,
    rightAcousticVec_primVec_rho, ↓reduceIte, smul_eq_mul, mul_one]
  rw [real_inner_comm, inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
    conj_trivial]
  have hc_eq : Real.sqrt ((eos k).pressureDeriv (ρ k)) = c k := rfl
  have hc_pos : 0 < c k := (eos k).soundSpeed_pos hρ
  have hc_sq : c k ^ 2 = (eos k).pressureDeriv (ρ k) := (eos k).sq_soundSpeed hρ
  rw [hc_eq, fundamentalDeriv_def, ← hc_sq]
  field_simp [hρ.ne', hc_pos.ne']
  rw [mul_div_assoc sgn]; refine congr_arg (sgn * ·) ?_
  rw [add_div, mul_div_cancel_left₀ _ hρ.ne', add_comm, mul_div_assoc]

/-- Genuine nonlinearity of the acoustic characteristic fields under the barotropic equation of
state assumptions $p_k'(\rho_k) > 0$ and $\mathcal{G}_k(\rho_k) > 0$. -/
theorem acousticField_genuinelyNonlinear {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d) (k : Fin K) (sgn : ℝ)
    (hn : ‖n‖ = 1) (hρ : 0 < primVecRho w k) (hsgn : sgn = 1 ∨ sgn = -1) :
    let ρ := primVecRho w
    let c : Fin K → ℝ := fun j ↦ (eos j).soundSpeed (ρ j)
    (fderiv ℝ (fun x : PrimitiveVec K d ↦
        phasicNormalVel (primVecVel x k) n + sgn * (eos k).soundSpeed (primVecRho x k)) w)
      (rightAcousticVec_primVec n ρ c k sgn) ≠ 0 := by
  intro ρ c; rw [acousticField_directionalDeriv_eq eos n w k sgn hn hρ]
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hfund :
      0 < fundamentalDeriv (eos k).pressureDeriv (eos k).pressureSecondDeriv (ρ k) :=
    (eos k).fundamentalDeriv_pos (ρ k) hρ
  exact mul_ne_zero (mul_ne_zero hsgn_ne (div_pos ((eos k).soundSpeed_pos hρ) hρ).ne')
    hfund.ne'

/-- Convex combination weight $\beta_k = \frac{\bar{\gamma}_k \alpha_k \rho_k}{\sum_{j=1}^K
\bar{\gamma}_j \alpha_j \rho_j}$ for the interfacial velocity closure. -/
def interfacialConvexCoeff {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (w : PrimitiveVec K d) (k : Fin K) : ℝ :=
  γbar k * primVecAlpha hK w k * primVecRho w k /
    ∑ j, γbar j * primVecAlpha hK w j * primVecRho w j

theorem interfacialConvexCoeff_def {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (w : PrimitiveVec K d) (k : Fin K) :
    interfacialConvexCoeff hK γbar w k =
      γbar k * primVecAlpha hK w k * primVecRho w k /
        ∑ j, γbar j * primVecAlpha hK w j * primVecRho w j := rfl

private theorem interfacialConvexDenom_pos {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (w : PrimitiveVec K d) (hα : IsSaturated (extendAlpha hK w.1))
    (hρ : ∀ k, 0 < primVecRho w k) (hγ_nonneg : ∀ k, 0 ≤ γbar k)
    (hγ_sum : ∑ k, γbar k = 1) :
    0 < ∑ j : Fin K, γbar j * primVecAlpha hK w j * primVecRho w j := by
  have hex : ∃ k₀ : Fin K, 0 < γbar k₀ := by
    by_contra h; push Not at h
    have hle : ∑ k : Fin K, γbar k ≤ 0 := Finset.sum_nonpos fun k _ ↦ h k
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · exact mul_nonneg (mul_nonneg (hγ_nonneg j) (hα.2 j).1.le) (hρ j).le
  · exact mul_pos (mul_pos hk₀ (hα.2 k₀).1) (hρ k₀)

/-- Nonnegativity $\beta_k \ge 0$ of the interfacial convex combination weights. -/
theorem interfacialConvexCoeff_nonneg {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (w : PrimitiveVec K d) (hα : IsSaturated (extendAlpha hK w.1))
    (hρ : ∀ k, 0 < primVecRho w k) (hγ_nonneg : ∀ k, 0 ≤ γbar k)
    (hγ_sum : ∑ k, γbar k = 1) (k : Fin K) :
    0 ≤ interfacialConvexCoeff hK γbar w k :=
  div_nonneg (mul_nonneg (mul_nonneg (hγ_nonneg k) (hα.2 k).1.le) (hρ k).le)
    (interfacialConvexDenom_pos hK γbar w hα hρ hγ_nonneg hγ_sum).le

/-- Upper bound $\beta_k \le 1$ for the interfacial convex combination weights. -/
theorem interfacialConvexCoeff_le_one {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (w : PrimitiveVec K d) (hα : IsSaturated (extendAlpha hK w.1))
    (hρ : ∀ k, 0 < primVecRho w k) (hγ_nonneg : ∀ k, 0 ≤ γbar k)
    (hγ_sum : ∑ k, γbar k = 1) (k : Fin K) :
    interfacialConvexCoeff hK γbar w k ≤ 1 := by
  rw [interfacialConvexCoeff_def]
  refine (div_le_one (interfacialConvexDenom_pos hK γbar w hα hρ hγ_nonneg hγ_sum)).2 ?_
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg (hγ_nonneg j) (hα.2 j).1.le)
    (hρ j).le) (Finset.mem_univ k)

/-- Partition-of-unity identity $\sum_{k=1}^K \beta_k = 1$ for the interfacial convex combination
weights. -/
theorem sum_interfacialConvexCoeff_eq_one {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (w : PrimitiveVec K d) (hα : IsSaturated (extendAlpha hK w.1))
    (hρ : ∀ k, 0 < primVecRho w k) (hγ_nonneg : ∀ k, 0 ≤ γbar k)
    (hγ_sum : ∑ k, γbar k = 1) :
    ∑ k, interfacialConvexCoeff hK γbar w k = 1 := by
  simp_rw [interfacialConvexCoeff_def, ← Finset.sum_div]
  exact div_self (interfacialConvexDenom_pos hK γbar w hα hρ hγ_nonneg hγ_sum).ne'

/-- Interfacial velocity $\mathbf{V}_I(\mathbf{w}) = \sum_{k=1}^K \beta_k(\mathbf{w})
\mathbf{v}_k$ defined as the mass-weighted convex combination of phasic velocities. -/
def interfacialConvexVel {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (w : PrimitiveVec K d) : EuclideanSpace ℝ (Fin d) :=
  ∑ k, interfacialConvexCoeff hK γbar w k • primVecVel w k

theorem interfacialConvexVel_def {K d : ℕ} (hK : 2 ≤ K) (γbar : Fin K → ℝ)
    (w : PrimitiveVec K d) :
    interfacialConvexVel hK γbar w =
      ∑ k, interfacialConvexCoeff hK γbar w k • primVecVel w k := rfl

/-- Normal component $V_{I,n} = \langle \mathbf{V}_I, \mathbf{n} \rangle$ of the convex-combination
interfacial velocity. -/
theorem interfacialNormalVel_interfacialConvexVel {K d : ℕ} (hK : 2 ≤ K)
    (γbar : Fin K → ℝ) (w : PrimitiveVec K d) (n : EuclideanSpace ℝ (Fin d)) :
    interfacialNormalVel (interfacialConvexVel hK γbar w) n =
      (∑ k, γbar k * primVecAlpha hK w k * primVecRho w k * phasicNormalVel (primVecVel w k) n) /
        (∑ j, γbar j * primVecAlpha hK w j * primVecRho w j) := by
  rw [interfacialNormalVel_def, interfacialConvexVel_def, real_inner_comm, inner_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm, inner_smul_left, conj_trivial, interfacialConvexCoeff_def,
    phasicNormalVel_def]
  ring

/-- Right material eigenvector $\mathbf{r}_{I,l}$ expressed in the primitive-variable normed
space `PrimitiveVec K d` using $\delta \rho_k = \delta p_k / \bar{c}_k^2$. -/
def rightMaterialVec_primVec {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l : Fin (K - 1)) : PrimitiveVec K d :=
  let σ : Fin K → ℝ := fun k ↦ acousticShift (v k) VI n (c k)
  let κ₀ := kappaZero α σ
  (fun m ↦ if m = l then κ₀ else 0, fun k ↦
    let δ := driftVel (v k) VI n
    ((κ₀ * ((gammaCoeff c k l - α k * betaCoeff α ρ p P k l) * δ / (α k * σ k))) • n,
     κ₀ * ((α k * c k ^ 2 * betaCoeff α ρ p P k l - δ ^ 2 * gammaCoeff c k l) *
       ρ k / (α k * σ k)) / c k ^ 2))

theorem rightMaterialVec_primVec_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l : Fin (K - 1)) :
    rightMaterialVec_primVec n v VI α ρ p c P l =
      let σ : Fin K → ℝ := fun k ↦ acousticShift (v k) VI n (c k)
      let κ₀ := kappaZero α σ
      (fun m ↦ if m = l then κ₀ else 0, fun k ↦
        let δ := driftVel (v k) VI n
        ((κ₀ * ((gammaCoeff c k l - α k * betaCoeff α ρ p P k l) * δ / (α k * σ k))) • n,
         κ₀ * ((α k * c k ^ 2 * betaCoeff α ρ p P k l - δ ^ 2 * gammaCoeff c k l) *
           ρ k / (α k * σ k)) / c k ^ 2)) := rfl

@[simp, grind =] theorem rightMaterialVec_primVec_fst {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (l m : Fin (K - 1)) :
    (rightMaterialVec_primVec n v VI α ρ p c P l).1 m =
      if m = l then kappaZero α (fun k ↦ acousticShift (v k) VI n (c k)) else 0 := rfl

@[simp, grind =] theorem rightMaterialVec_primVec_vel {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (l : Fin (K - 1)) (k : Fin K) :
    ((rightMaterialVec_primVec n v VI α ρ p c P l).2 k).1 =
      let σ : Fin K → ℝ := fun j ↦ acousticShift (v j) VI n (c j)
      (kappaZero α σ * ((gammaCoeff c k l - α k * betaCoeff α ρ p P k l) *
        driftVel (v k) VI n / (α k * σ k))) • n := rfl

@[simp, grind =] theorem rightMaterialVec_primVec_rho {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (l : Fin (K - 1)) (k : Fin K) :
    ((rightMaterialVec_primVec n v VI α ρ p c P l).2 k).2 =
      let σ : Fin K → ℝ := fun j ↦ acousticShift (v j) VI n (c j)
      kappaZero α σ * ((α k * c k ^ 2 * betaCoeff α ρ p P k l -
        driftVel (v k) VI n ^ 2 * gammaCoeff c k l) * ρ k / (α k * σ k)) / c k ^ 2 := rfl

private theorem fderiv_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) (v : E) :
    fderiv ℝ (fun y ↦ f y / g y) x v = (g x)⁻¹ * (f' v - (f x / g x) * g' v) := by
  have h1 : (fun y ↦ f y / g y) = f * (Inv.inv ∘ g) := by ext y; exact div_eq_mul_inv _ _
  rw [h1, (hf.mul ((hasFDerivAt_inv hg0).comp x hg)).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply]
  field_simp [hg0]; ring

/-- Linear degeneracy of the material characteristic fields under the mass-weighted convex
combination closure for $\mathbf{V}_I$:
$\mathbf{r}_{I,l} \cdot \nabla_{\mathbf{w}} V_{I,n} = 0$. -/
theorem materialField_linearlyDegenerate {K d : ℕ} (hK : 2 ≤ K)
    (eos : Fin K → BarotropicEos) (n : EuclideanSpace ℝ (Fin d))
    (γbar : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (w : PrimitiveVec K d) (l : Fin (K - 1))
    (hn : ‖n‖ = 1) (hα : IsSaturated (extendAlpha hK w.1)) (hρ : ∀ k, 0 < primVecRho w k)
    (hγ_nonneg : ∀ k, 0 ≤ γbar k) (hγ_sum : ∑ k, γbar k = 1)
    (hσ : ∀ k, acousticShift (primVecVel w k) (interfacialConvexVel hK γbar w) n
      ((eos k).soundSpeed (primVecRho w k)) ≠ 0) :
    let α := primVecAlpha hK w
    let v := primVecVel w
    let ρ := primVecRho w
    let VI := interfacialConvexVel hK γbar w
    let p : Fin K → ℝ := fun k ↦ (eos k).pressure (ρ k)
    let c : Fin K → ℝ := fun k ↦ (eos k).soundSpeed (ρ k)
    (fderiv ℝ (fun x : PrimitiveVec K d ↦
        interfacialNormalVel (interfacialConvexVel hK γbar x) n) w)
      (rightMaterialVec_primVec n v VI α ρ p c P l) = 0 := by
  intro α v ρ VI p c
  have hfun : (fun x : PrimitiveVec K d ↦
      interfacialNormalVel (interfacialConvexVel hK γbar x) n) =
      fun x ↦
        (∑ k, γbar k * primVecAlpha hK x k * primVecRho x k * phasicNormalVel (primVecVel x k) n) /
          (∑ j, γbar j * primVecAlpha hK x j * primVecRho x j) := by
    ext x; exact interfacialNormalVel_interfacialConvexVel hK γbar x n
  rw [hfun]
  have hm_deriv : ∀ k : Fin K,
      HasFDerivAt (fun x : PrimitiveVec K d ↦ γbar k * primVecAlpha hK x k * primVecRho x k)
        (γbar k • (ρ k • primVecAlphaFDeriv k + α k • primVecRhoFDeriv k)) w := by
    intro k
    have h1 : (fun x : PrimitiveVec K d ↦ γbar k * primVecAlpha hK x k * primVecRho x k) =
        fun x ↦ γbar k * (primVecAlpha hK x k * primVecRho x k) := by
      ext x; ring
    rw [h1]
    refine (((hasFDerivAt_primVecAlpha hK w k).mul (hasFDerivAt_primVecRho w k)).const_mul
      (γbar k)).congr_fderiv (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp only [smul_apply, add_apply, smul_eq_mul]
    dsimp only [α, ρ]; ring
  have hnum_term : ∀ k : Fin K,
      HasFDerivAt (fun x : PrimitiveVec K d ↦
          γbar k * primVecAlpha hK x k * primVecRho x k * phasicNormalVel (primVecVel x k) n)
        (phasicNormalVel (v k) n •
            (γbar k • (ρ k • primVecAlphaFDeriv k + α k • primVecRhoFDeriv k)) +
          (γbar k * α k * ρ k) • ((innerSL ℝ n).comp (primVecVelFDeriv k))) w := by
    intro k
    have hv : HasFDerivAt (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n)
        ((innerSL ℝ n).comp (primVecVelFDeriv k)) w := by
      have hf : (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n) =
          (innerSL ℝ n) ∘ (fun x : PrimitiveVec K d ↦ primVecVel x k) := by
        ext x; simp [phasicNormalVel_def, real_inner_comm]
      rw [hf]; exact (innerSL ℝ n).hasFDerivAt.comp w (hasFDerivAt_primVecVel w k)
    have hprod : (fun x : PrimitiveVec K d ↦
          γbar k * primVecAlpha hK x k * primVecRho x k * phasicNormalVel (primVecVel x k) n) =
        (fun x ↦ γbar k * primVecAlpha hK x k * primVecRho x k) *
          (fun x ↦ phasicNormalVel (primVecVel x k) n) := rfl
    rw [hprod]
    refine ((hm_deriv k).mul hv).congr_fderiv (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    dsimp only [α, v, ρ]; ring
  have hden_fderiv : HasFDerivAt
      (fun x : PrimitiveVec K d ↦ ∑ j, γbar j * primVecAlpha hK x j * primVecRho x j)
      (∑ i, γbar i • (ρ i • primVecAlphaFDeriv i + α i • primVecRhoFDeriv i)) w := by
    convert HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hm_deriv k using 1
    ext x; simp [Finset.sum_apply]
  have hnum_fderiv : HasFDerivAt
      (fun x : PrimitiveVec K d ↦
        ∑ k, γbar k * primVecAlpha hK x k * primVecRho x k * phasicNormalVel (primVecVel x k) n)
      (∑ i, (phasicNormalVel (v i) n •
          (γbar i • (ρ i • primVecAlphaFDeriv i + α i • primVecRhoFDeriv i)) +
        (γbar i * α i * ρ i) • ((innerSL ℝ n).comp (primVecVelFDeriv i)))) w := by
    convert HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hnum_term k using 1
    ext x; simp [Finset.sum_apply]
  have hden_pos := interfacialConvexDenom_pos hK γbar w hα hρ hγ_nonneg hγ_sum
  set dw := rightMaterialVec_primVec n v VI α ρ p c P l
  rw [fderiv_div_apply hnum_fderiv hden_fderiv hden_pos.ne' dw]
  have hratio : (∑ k, γbar k * primVecAlpha hK w k * primVecRho w k *
        phasicNormalVel (primVecVel w k) n) /
      (∑ j, γbar j * primVecAlpha hK w j * primVecRho w j) = interfacialNormalVel VI n :=
    (interfacialNormalVel_interfacialConvexVel hK γbar w n).symm
  rw [hratio]
  have hterm_zero : ∀ k : Fin K,
      ρ k * driftVel (v k) VI n * primVecAlphaFDeriv k dw +
        α k * driftVel (v k) VI n * primVecRhoFDeriv k dw +
        α k * ρ k * inner ℝ n (primVecVelFDeriv k dw) = 0 := by
    intro k
    set σ_fn : Fin K → ℝ := fun j ↦ acousticShift (v j) VI n (c j)
    set κ₀ := kappaZero α σ_fn
    set δ := driftVel (v k) VI n
    set β := betaCoeff α ρ p P k l
    set γ := gammaCoeff c k l
    have hdα : primVecAlphaFDeriv k dw = κ₀ * (γ / c k ^ 2) := by
      rw [primVecAlphaFDeriv_apply]
      have hdw1 : dw.1 = κ₀ • (fun m : Fin (K - 1) ↦ if m = l then 1 else 0) := by
        ext m; rw [show dw = rightMaterialVec_primVec n v VI α ρ p c P l from rfl,
          rightMaterialVec_primVec_fst]
        simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [κ₀, σ_fn]
      rw [hdw1, (extendAlphaFDeriv k).map_smul, smul_eq_mul]
      dsimp only [γ]; rw [gammaCoeff_eq_extendAlphaFDeriv c k l]
      have hc_ne : c k ≠ 0 := ((eos k).soundSpeed_pos (hρ k)).ne'
      field_simp [hc_ne]
    have hdρ : primVecRhoFDeriv k dw =
        κ₀ * ((α k * c k ^ 2 * β - δ ^ 2 * γ) * ρ k / (α k * σ_fn k)) / c k ^ 2 := rfl
    have hdv : inner ℝ n (primVecVelFDeriv k dw) =
        κ₀ * ((γ - α k * β) * δ / (α k * σ_fn k)) := by
      rw [primVecVelFDeriv_apply, show dw = rightMaterialVec_primVec n v VI α ρ p c P l from rfl,
        rightMaterialVec_primVec_vel, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
        mul_one]
    rw [hdα, hdρ, hdv]
    have hαk : α k ≠ 0 := isSaturated_ne_zero hα k
    have hc_ne : c k ≠ 0 := ((eos k).soundSpeed_pos (hρ k)).ne'
    have hσk : σ_fn k ≠ 0 := hσ k
    have hσ_eq : σ_fn k = δ ^ 2 - c k ^ 2 := acousticShift_def (v k) VI n (c k)
    field_simp [hαk, hc_ne, hσk]; rw [hσ_eq]; ring
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hdiff : ∀ k : Fin K,
      (phasicNormalVel (v k) n *
          (γbar k * (ρ k * primVecAlphaFDeriv k dw + α k * primVecRhoFDeriv k dw)) +
        γbar k * α k * ρ k * inner ℝ n (primVecVelFDeriv k dw)) -
      interfacialNormalVel VI n *
        (γbar k * (ρ k * primVecAlphaFDeriv k dw + α k * primVecRhoFDeriv k dw)) = 0 := by
    intro k
    calc (phasicNormalVel (v k) n *
            (γbar k * (ρ k * primVecAlphaFDeriv k dw + α k * primVecRhoFDeriv k dw)) +
          γbar k * α k * ρ k * inner ℝ n (primVecVelFDeriv k dw)) -
        interfacialNormalVel VI n *
          (γbar k * (ρ k * primVecAlphaFDeriv k dw + α k * primVecRhoFDeriv k dw))
      _ = γbar k * (ρ k * driftVel (v k) VI n * primVecAlphaFDeriv k dw +
            α k * driftVel (v k) VI n * primVecRhoFDeriv k dw +
            α k * ρ k * inner ℝ n (primVecVelFDeriv k dw)) := by rw [driftVel_def]; ring
      _ = 0 := by rw [hterm_zero k, mul_zero]
  simp only [hdiff, Finset.sum_const_zero, mul_zero]

/-- Intended-domain witness instantiating genuine acoustic nonlinearity and linear degeneracy of
the material characteristic field at the four-component Table 3 left state `table3LeftPrim`. -/
theorem table3LeftPrim_charfield_witness :
    let n : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let w := table3LeftPrim.toVec
    let eos := table3IsothermalEos
    let γbar : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let P : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 100000
    let k₀ : Fin 4 := ⟨0, by decide⟩
    let l₀ : Fin 3 := ⟨0, by decide⟩
    let VI := interfacialConvexVel (by decide : 2 ≤ 4) γbar w
    let p : Fin 4 → ℝ := fun k ↦ (eos k).pressure (primVecRho w k)
    let c : Fin 4 → ℝ := fun k ↦ (eos k).soundSpeed (primVecRho w k)
    (fderiv ℝ (fun x : PrimitiveVec 4 1 ↦
        phasicNormalVel (primVecVel x k₀) n + (eos k₀).soundSpeed (primVecRho x k₀)) w)
      (rightAcousticVec_primVec n (primVecRho w) c k₀ 1) ≠ 0 ∧
    (fderiv ℝ (fun x : PrimitiveVec 4 1 ↦
        interfacialNormalVel (interfacialConvexVel (by decide : 2 ≤ 4) γbar x) n) w)
      (rightMaterialVec_primVec n (primVecVel w) VI (primVecAlpha (by decide : 2 ≤ 4) w)
        (primVecRho w) p c P l₀) = 0 := by
  intro n w eos γbar P k₀ l₀ VI p c
  have hn : ‖n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [n]
  have hw1 : w.1 = ![0.2, 0.3, 0.1] := by
    ext j; rw [show w = table3LeftPrim.toVec from rfl, PrimitiveState.toVec_def]
    dsimp only; rw [table3LeftPrim_alpha, extendAlpha_castSucc]
  have hα : IsSaturated (extendAlpha (by decide : 2 ≤ 4) w.1) := by
    rw [isSaturated_extendAlpha_iff, hw1]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
  have hρ : ∀ k, 0 < primVecRho w k := fun k ↦ table3LeftPrim_rho_pos k
  have hγ_nn : ∀ k, 0 ≤ γbar k := fun k ↦ by fin_cases k <;> simp [γbar]
  have hγ_sum : ∑ k, γbar k = 1 := by simp [γbar, Fin.sum_univ_four]; norm_num
  have hσ : ∀ k, acousticShift (primVecVel w k) VI n (c k) ≠ 0 := by
    intro k
    have hv : ∀ m : Fin 4, primVecVel w m = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 60) :=
      fun m ↦ table3LeftPrim_vel m
    have hVI_eq : VI = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 60) := by
      rw [show VI = interfacialConvexVel (by decide : 2 ≤ 4) γbar w from rfl,
        interfacialConvexVel_def]
      simp_rw [hv, ← Finset.sum_smul,
        sum_interfacialConvexCoeff_eq_one (by decide : 2 ≤ 4) γbar w hα hρ hγ_nn hγ_sum,
        one_smul]
    rw [hVI_eq, hv k, acousticShift_def, driftVel_def, phasicNormalVel_def,
      interfacialNormalVel_def, sub_self, sq, zero_mul, zero_sub, neg_ne_zero]
    exact sq_pos_of_pos ((eos k).soundSpeed_pos (hρ k)) |>.ne'
  have hac := acousticField_genuinelyNonlinear eos n w k₀ 1 hn (hρ k₀) (Or.inl rfl)
  dsimp only at hac
  simp only [one_mul] at hac
  exact ⟨hac,
    materialField_linearlyDegenerate (by decide : 2 ≤ 4) eos n γbar P w l₀ hn hα hρ hγ_nn
      hγ_sum hσ⟩

end CharacteristicFields

end Papers.arxiv_2407_06919
