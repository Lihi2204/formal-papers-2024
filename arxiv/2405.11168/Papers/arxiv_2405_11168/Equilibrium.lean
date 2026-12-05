module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.GreenSymbol
public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Elasticity.TensorInvariants
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2405_11168.FourierSubgrid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgrid Mechanical Equilibrium, Green Operators, and Lippmann–Schwinger Equations

Section 2.3 (`\ref{subsec:Equi_in_FS}`), Eq. `\eqref{eq:Elast_energy}`, and Appendix A
(`\ref{sec:appendixA}`) of Finel (`arXiv:2405.11168`): discrete elastic energies, real-space force
`subgridForce`, Appendix A Fourier pairing, tetrahedral Green operators, and Lippmann–Schwinger.
-/

public section
namespace Papers.arxiv_2405_11168
open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

private lemma sum_strainSubgrid {M : Type*} [AddCommMonoid M] (f : StrainSubgrid → M) :
    ∑ K : StrainSubgrid, f K = f .A + f .B := by
  rw [show (Finset.univ : Finset StrainSubgrid) = {.A, .B} from rfl, Finset.sum_pair (by decide)]

/-! ### 1. Discrete Elastic Energies and Constitutive Strain Derivative -/

section DiscreteEnergies
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) (d : ℝ)
  (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)

/-- Discrete elastic energy on an arbitrary subgrid strain field (`eq:Elast_energy_k`). -/
noncomputable def subgridStrainEnergy (eps : StrainSubgrid → Cell N → Matrix (Fin 3) (Fin 3) ℝ) :
    ℝ := d ^ 3 * ∑ K : StrainSubgrid, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
  Elasticity.hookeStoredEnergy (lam r) (eps K r - eps0 r)
theorem subgridStrainEnergy_def : subgridStrainEnergy hN d lam eps0 = fun eps ↦ d ^ 3 * ∑ K,
    ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
      Elasticity.hookeStoredEnergy (lam r) (eps K r - eps0 r) := by rfl
@[simp, grind =] theorem subgridStrainEnergy_apply (eps) : subgridStrainEnergy hN d lam eps0 eps =
    d ^ 3 * ∑ K, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
      Elasticity.hookeStoredEnergy (lam r) (eps K r - eps0 r) := by rfl

/-- Discrete elastic energy $E^{(k)}$ for displacement subgrid `k` (`eq:Elast_energy_k`). -/
noncomputable def subgridEnergy (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) : ℝ :=
  subgridStrainEnergy hN d lam eps0 (fun K r ↦ totalStrain epsBar K k u r)
theorem subgridEnergy_def (k : DispSubgrid) : subgridEnergy hN d epsBar lam eps0 k = fun u ↦
    d ^ 3 * ∑ K, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), Elasticity.hookeStoredEnergy
      (lam r) (totalStrain epsBar K k u r - eps0 r) := by rfl
@[simp, grind =] theorem subgridEnergy_apply (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) :
    subgridEnergy hN d epsBar lam eps0 k u = d ^ 3 * ∑ K, ∑ r ∈ Finset.univ.filter
      (inStrainSubgrid N hN K), Elasticity.hookeStoredEnergy (lam r)
        (totalStrain epsBar K k u r - eps0 r) := by rfl

theorem subgridEnergy_eq_half_sum (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) :
    subgridEnergy hN d epsBar lam eps0 k u = (d ^ 3 / 2) * ∑ K : StrainSubgrid,
      ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), ⟪totalStrain epsBar K k u r - eps0 r,
        Elasticity.applyMatrix (lam r) (totalStrain epsBar K k u r - eps0 r)⟫_ℝ := by
  rw [subgridEnergy_apply, show (d ^ 3 / 2 : ℝ) = d ^ 3 * (1 / 2) by ring, mul_assoc]
  simp_rw [Finset.mul_sum, Elasticity.hookeStoredEnergy_def, real_inner_comm]

theorem subgridEnergy_depends_on_subgrid (k : DispSubgrid) {u₁ u₂ : Cell N → Fin 3 → ℝ}
    (hu : ∀ r, inDispSubgrid N hN k r → u₁ r = u₂ r) :
    subgridEnergy hN d epsBar lam eps0 k u₁ = subgridEnergy hN d epsBar lam eps0 k u₂ := by
  refine congrArg (d ^ 3 * ·) (Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_)
  have hr' := (Finset.mem_filter.mp hr).2
  have hfl : fluctStrain K k u₁ r = fluctStrain K k u₂ r := by
    ext i j; simp only [fluctStrain_apply,
      tetOp_depends_on_subgrid hN K k (fun s hs ↦ congrFun (hu s hs) j) i hr',
      tetOp_depends_on_subgrid hN K k (fun s hs ↦ congrFun (hu s hs) i) j hr']
  simp only [totalStrain_apply, hfl]

/-- Total discrete elastic energy $E = \frac{1}{2}(E^{(1)} + E^{(2)})$ (`eq:Elast_energy`). -/
noncomputable def totalEnergy (u : Cell N → Fin 3 → ℝ) : ℝ := (1 / 2 : ℝ) *
  (subgridEnergy hN d epsBar lam eps0 .one u + subgridEnergy hN d epsBar lam eps0 .two u)
theorem totalEnergy_def : totalEnergy hN d epsBar lam eps0 = fun u ↦ (1 / 2 : ℝ) * (subgridEnergy
    hN d epsBar lam eps0 .one u + subgridEnergy hN d epsBar lam eps0 .two u) := by rfl
@[simp, grind =] theorem totalEnergy_apply (u : Cell N → Fin 3 → ℝ) :
    totalEnergy hN d epsBar lam eps0 u = (1 / 2 : ℝ) * (subgridEnergy hN d epsBar lam eps0 .one u
      + subgridEnergy hN d epsBar lam eps0 .two u) := by rfl

/-- Constitutive strain derivative of `subgridStrainEnergy` at `(K, r)` (`eq:A3`). -/
theorem subgridStrainEnergy_hasDerivAt (eps : StrainSubgrid → Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    {K : StrainSubgrid} {r : Cell N} (hr : inStrainSubgrid N hN K r)
    (hlam : Elasticity.HasMajorSymm (lam r)) (deps : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ subgridStrainEnergy hN d lam eps0 (fun K' r' ↦
      if K' = K ∧ r' = r then eps K r + s • deps else eps K' r'))
      (d ^ 3 * ⟪stressField lam eps0 (eps K) r, deps⟫_ℝ) 0 := by
  have hsum : ⟪stressField lam eps0 (eps K) r, deps⟫_ℝ = ∑ K', ∑ r' ∈ Finset.univ.filter
      (inStrainSubgrid N hN K'), if K' = K ∧ r' = r then ⟪stressField lam eps0 (eps K) r, deps⟫_ℝ
      else 0 := by
    rw [Finset.sum_eq_single K (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp),
      Finset.sum_eq_single r (fun _ _ h ↦ by simp [h]) (fun m ↦ absurd (by simpa using hr) m)]
    simp
  simp_rw [subgridStrainEnergy_apply]; rw [hsum]
  refine (HasDerivAt.fun_sum fun K' _ ↦ HasDerivAt.fun_sum fun r' _ ↦ ?_).const_mul (d ^ 3)
  by_cases hKr : K' = K ∧ r' = r
  · rcases hKr with ⟨rfl, rfl⟩; simpa only [and_self, ↓reduceIte, add_sub_right_comm,
      stressField_apply] using Elasticity.hasDerivAt_hookeStoredEnergy hlam _ deps
  · simpa only [hKr, ↓reduceIte] using hasDerivAt_const 0 _
end DiscreteEnergies

/-! ### 2. Real-Space Force, Appendix A, and Fourier Equilibrium -/

section SubgridForceDef
variable {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i)) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)

/-- Real-space discrete variational force $g^{(k)}(\underline{r})$ (`eq:Equilibrium_k_real`). -/
noncomputable def subgridForce (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (r : Cell N)
    (i : Fin 3) : ℝ := if inDispSubgrid N hN k r then ∑ K : StrainSubgrid, ∑ j : Fin 3,
  (match K, k with | .A, .one | .B, .two => (1 : ℝ) | _, _ => -1) * ((1 / 2 : ℝ) *
    ∑ a : Fin 4, tetSign j a * stressField lam eps0 (totalStrain epsBar K k u) (r -
      (match K, k with | .A, .one | .B, .two => cornerShift N | _, _ => reflCornerShift N) a)
      i j) else 0
theorem subgridForce_def (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) :
    subgridForce hN epsBar lam eps0 k u = fun r i ↦ if inDispSubgrid N hN k r then ∑ K, ∑ j,
      (match K, k with | .A, .one | .B, .two => (1 : ℝ) | _, _ => -1) * ((1 / 2 : ℝ) * ∑ a,
        tetSign j a * stressField lam eps0 (totalStrain epsBar K k u) (r -
        (match K, k with | .A, .one | .B, .two => cornerShift N | _, _ => reflCornerShift N) a)
        i j) else 0 := by rfl
@[simp, grind =] theorem subgridForce_apply (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ)
    (r : Cell N) (i : Fin 3) : subgridForce hN epsBar lam eps0 k u r i =
  if inDispSubgrid N hN k r then ∑ K, ∑ j,
    (match K, k with | .A, .one | .B, .two => (1 : ℝ) | _, _ => -1) * ((1 / 2 : ℝ) * ∑ a,
      tetSign j a * stressField lam eps0 (totalStrain epsBar K k u) (r -
        (match K, k with | .A, .one | .B, .two => cornerShift N | _, _ => reflCornerShift N) a)
        i j) else 0 := by rfl
theorem subgridForce_notMem (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) {r : Cell N}
    (hr : ¬ inDispSubgrid N hN k r) : subgridForce hN epsBar lam eps0 k u r = 0 :=
  funext fun i ↦ by rw [subgridForce_apply, ite_eq_right hr, Pi.zero_apply]
private def subgridSgn : StrainSubgrid → DispSubgrid → ℝ | .A, .one | .B, .two => 1 | _, _ => -1
private def subgridShift (N : Fin 3 → ℕ) : StrainSubgrid → DispSubgrid → Fin 4 → Cell N
  | .A, .one | .B, .two => cornerShift N | _, _ => reflCornerShift N
private lemma subgridForce_mem_eq (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) {r : Cell N}
    (hr : inDispSubgrid N hN k r) (i : Fin 3) : subgridForce hN epsBar lam eps0 k u r i =
    ∑ K : StrainSubgrid, ∑ j : Fin 3, subgridSgn K k * ((1 / 2 : ℝ) * ∑ a : Fin 4, tetSign j a *
      stressField lam eps0 (totalStrain epsBar K k u) (r - subgridShift N K k a) i j) := by
  rw [subgridForce_apply, ite_eq_left hr]; exact Finset.sum_congr rfl fun K _ ↦
    Finset.sum_congr rfl fun j _ ↦ by cases K <;> cases k <;> rfl
private lemma tetOp_eq_subgridSgn (K : StrainSubgrid) (k : DispSubgrid) (f : Cell N → ℝ)
    (j : Fin 3) (s : Cell N) : tetOp K k f j s = subgridSgn K k * ((1 / 2 : ℝ) * ∑ a : Fin 4,
      tetSign j a * f (s + subgridShift N K k a)) := by
  cases K <;> cases k <;> simp [tetOpA1_def, centralSymmTetOp_def, subgridSgn, subgridShift]
private lemma sub_subgridShift_inStrainSubgrid_iff (K : StrainSubgrid) (k : DispSubgrid)
    (r : Cell N) (a : Fin 4) : inStrainSubgrid N hN K (r - subgridShift N K k a) ↔
    inDispSubgrid N hN k r := by
  have hp : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  cases K <;> cases k <;> simp only [subgridShift, inStrainSubgrid_iff, inDispSubgrid_iff,
    strainSubgridParity_A, strainSubgridParity_B, dispSubgridParity_one, dispSubgridParity_two,
    map_sub, cellParity_cornerShift, cellParity_reflCornerShift, sub_zero] <;>
    rcases hp (cellParity N hN r) with h | h <;> simp [h]
end SubgridForceDef

section VariationalAndFourierEquilibrium
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
  (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)

/-- Subgrid Fourier transform $\sigma^{(Kk)}(\underline{q})$ of the discrete stress field. -/
noncomputable def stressSubgridHat (K : StrainSubgrid) (k : DispSubgrid)
    (u : Cell N → Fin 3 → ℝ) (h : Cell N) : Matrix (Fin 3) (Fin 3) ℂ := strainSubgridDFT hN K
  (fun r ↦ (stressField lam eps0 (totalStrain epsBar K k u) r).map Complex.ofReal) h
theorem stressSubgridHat_def (K : StrainSubgrid) (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) :
    stressSubgridHat hN epsBar lam eps0 K k u = strainSubgridDFT hN K (fun r ↦
      (stressField lam eps0 (totalStrain epsBar K k u) r).map Complex.ofReal) := by rfl
@[simp, grind =] theorem stressSubgridHat_apply (K : StrainSubgrid) (k : DispSubgrid)
    (u : Cell N → Fin 3 → ℝ) (h : Cell N) (i j : Fin 3) : stressSubgridHat hN epsBar lam eps0 K
      k u h i j = strainSubgridDFT hN K (fun r ↦ (stressField lam eps0 (totalStrain epsBar K k u)
        r).map Complex.ofReal) h i j := by rfl

private lemma sum_filter_shift (K : StrainSubgrid) (k : DispSubgrid) (a : Fin 4)
    (f g : Cell N → ℝ) :
    ∑ s ∈ Finset.univ.filter (inStrainSubgrid N hN K), f s * g (s + subgridShift N K k a) =
      ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), f (r - subgridShift N K k a) * g r :=
  Finset.sum_bij (fun s _ ↦ s + subgridShift N K k a) (fun _ hs ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (sub_subgridShift_inStrainSubgrid_iff hN K k _ a).mp (by simpa using hs)⟩)
    (fun _ _ _ _ h ↦ add_right_cancel h) (fun r hr ↦ ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (sub_subgridShift_inStrainSubgrid_iff hN K k r a).mpr (Finset.mem_filter.mp hr).2⟩,
      sub_add_cancel r _⟩) (fun _ _ ↦ by rw [add_sub_cancel_right])

private lemma sum_symm_tetOp_eq (K : StrainSubgrid) (k : DispSubgrid)
    (σ : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (hsym : ∀ s, (σ s).IsSymm) (v : Cell N → Fin 3 → ℝ) :
    ∑ s ∈ Finset.univ.filter (inStrainSubgrid N hN K), ⟪σ s, fluctStrain K k v s⟫_ℝ =
      ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), ∑ i : Fin 3, (∑ j : Fin 3, subgridSgn K k *
        ((1 / 2 : ℝ) * ∑ a : Fin 4, tetSign j a * σ (r - subgridShift N K k a) i j)) * v r i := by
  have hinner (s) : ⟪σ s, fluctStrain K k v s⟫_ℝ =
      ∑ i : Fin 3, ∑ j : Fin 3, σ s i j * tetOp K k (v · i) j s := by
    have hswap : ∑ i : Fin 3, ∑ j : Fin 3, (1 / 2 : ℝ) * (σ s i j * tetOp K k (v · j) i s) =
        ∑ i : Fin 3, ∑ j : Fin 3, (1 / 2 : ℝ) * (σ s i j * tetOp K k (v · i) j s) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [(hsym s).apply i j])
    rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [fluctStrain_apply, mul_add,
      mul_left_comm _ (1 / 2 : ℝ), Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hadj (i j : Fin 3) : ∑ s ∈ Finset.univ.filter (inStrainSubgrid N hN K), σ s i j *
      tetOp K k (v · i) j s = ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), (subgridSgn K k *
      ((1 / 2 : ℝ) * ∑ a : Fin 4, tetSign j a * σ (r - subgridShift N K k a) i j)) * v r i := by
    simp_rw [tetOp_eq_subgridSgn, ← mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [mul_assoc, mul_left_comm (σ _ i j), ← Finset.mul_sum,
      sum_filter_shift hN K k _ (fun s ↦ σ s i j) (v · i), Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun s _ ↦ hinner s, Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hadj i j,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Exact directional derivative of $E^{(k)}$ along `v` (`eq:Equilibrium_k_real`). -/
theorem subgridEnergy_hasDerivAt (d : ℝ) (hlam : ∀ r, Elasticity.IsHookeTensor (lam r))
    (k : DispSubgrid) (u v : Cell N → Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ subgridEnergy hN d epsBar lam eps0 k (u + s • v))
      (d ^ 3 * ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), ∑ i : Fin 3,
        subgridForce hN epsBar lam eps0 k u r i * v r i) 0 := by
  have hpair : ∑ K, ∑ s ∈ Finset.univ.filter (inStrainSubgrid N hN K), ⟪stressField lam eps0
      (totalStrain epsBar K k u) s, fluctStrain K k v s⟫_ℝ = ∑ r ∈ Finset.univ.filter
      (inDispSubgrid N hN k), ∑ i : Fin 3, subgridForce hN epsBar lam eps0 k u r i * v r i := by
    simp_rw [sum_symm_tetOp_eq hN _ k _ (isSymm_stressField (fun r ↦
      (Elasticity.isHookeTensor_iff.mp (hlam r)).1) eps0 _) v]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, subgridForce_mem_eq hN epsBar lam eps0 k u (by simpa using hr) i]
  rw [show (fun s : ℝ ↦ subgridEnergy hN d epsBar lam eps0 k (u + s • v)) = fun s : ℝ ↦ d ^ 3 *
    ∑ K, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), Elasticity.hookeStoredEnergy (lam r)
      ((totalStrain epsBar K k u r - eps0 r) + s • fluctStrain K k v r) by
    ext s; simp only [subgridEnergy_apply, totalStrain_apply, fluctStrain_add, fluctStrain_smul,
      add_sub_right_comm, add_assoc], ← hpair]
  exact (HasDerivAt.fun_sum fun K _ ↦ HasDerivAt.fun_sum fun r _ ↦ by
    simpa only [stressField_apply] using Elasticity.hasDerivAt_hookeStoredEnergy
      (Elasticity.isHookeTensor_iff.mp (hlam r)).2 _ (fluctStrain K k v r)).const_mul (d ^ 3)

private lemma dispDFT_sum {ι : Type*} (s : Finset ι) (g : ι → Cell N → ℂ) (h : Cell N) :
    dispDFT (∑ x ∈ s, g x) h = ∑ x ∈ s, dispDFT (g x) h := by
  induction s using Finset.cons_induction with
  | empty => simp [dispDFT_apply]
  | cons _ _ _ ih => rw [Finset.sum_cons, dispDFT_add, Pi.add_apply, ih, Finset.sum_cons]

private lemma dispChar_int (h : Cell N) (v : Fin 3 → ℤ) :
    cellAddChar N h (fun i ↦ (v i : ZMod (N i))) * halfShiftPhase N h = Complex.exp
      (Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) * ((v i : ℂ) + 1 / 2)) := by
  have hhalf : halfShiftPhase N h = Complex.exp (Complex.I * ∑ i, (qVec N h i : ℂ) / 2) := by
    rw [← star_star (halfShiftPhase N h), star_halfShiftPhase, Complex.star_def,
      ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum, map_div₀, Complex.conj_ofReal,
      map_ofNat]
  rw [cellAddChar_eq_exp_int, hhalf, ← Complex.exp_add]; congr 1
  simp_rw [mul_add, Finset.sum_add_distrib, mul_one_div]; ring

private lemma tetSubSymbol_conj_eq (K : StrainSubgrid) (k : DispSubgrid) (h : Cell N)
    (j : Fin 3) : (subgridSgn K k : ℂ) * ((1 / 2 : ℂ) * ∑ a : Fin 4, (tetSign j a : ℂ) *
      star (cellAddChar N h (subgridShift N K k a) * halfShiftPhase N h)) =
      star (tetSubSymbol K k (qVec N h) j) := by
  have hc (a : Fin 4) : cellAddChar N h (cornerShift N a) * halfShiftPhase N h = Complex.exp
      (Complex.I * ∑ m : Fin 3, (qVec N h m : ℂ) * (cornerHalfCoord a m : ℂ)) := by
    change cellAddChar N h (fun i ↦ (cornerOffset a i : ZMod (N i))) * halfShiftPhase N h = _
    rw [dispChar_int]; congr 2; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← show (cornerOffset a m : ℝ) + 1 / 2 = cornerHalfCoord a m from rfl]; push_cast; rfl
  have hr (a : Fin 4) : cellAddChar N h (reflCornerShift N a) * halfShiftPhase N h = star
      (Complex.exp (Complex.I * ∑ m : Fin 3, (qVec N h m : ℂ) * (cornerHalfCoord a m : ℂ))) := by
    change cellAddChar N h (fun i ↦ (reflCornerOffset a i : ZMod (N i))) * halfShiftPhase N h = _
    rw [dispChar_int, Complex.star_def, ← Complex.exp_conj]; congr 1; simp only [map_mul,
      Complex.conj_I, map_sum, Complex.conj_ofReal, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by
      have hq := congrArg Complex.ofReal (reflCornerHalfCoord_eq_neg a m)
      push_cast at hq; rw [hq, mul_neg])
  cases K <;> cases k <;> simp only [subgridSgn, subgridShift, Complex.ofReal_one, one_mul,
    Complex.ofReal_neg, neg_one_mul, tetSubSymbol_A_one, tetSubSymbol_B_one,
    tetSubSymbol_A_two, tetSubSymbol_B_two] <;> first
    | (rw [star_neg, star_star, tetSymbol_def]; simp_rw [hr, star_star])
    | (rw [tetSymbol_def, star_mul', show star (1 / 2 : ℂ) = 1 / 2 by norm_num, star_sum]
       exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by
         rw [hc a, star_mul', Complex.star_def, Complex.conj_ofReal]))

/-- Exact Fourier transform of `subgridForce` (`eq:delta_Energy_k_wt_u_Q`). -/
theorem dispDFT_subgridForce (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    dispDFT (fun r i ↦ (subgridForce hN epsBar lam eps0 k u r i : ℂ)) h = ∑ K : StrainSubgrid,
      stressSubgridHat hN epsBar lam eps0 K k u h *ᵥ star (tetSubSymbol K k (qVec N h)) := by
  ext i; rw [dispDFT_pi_apply, Finset.sum_apply]
  simp_rw [Matrix.mulVec, dotProduct, Pi.star_apply]
  let fC (K : StrainSubgrid) (j : Fin 3) (s : Cell N) : ℂ :=
    (stressField lam eps0 (totalStrain epsBar K k u) s i j : ℂ)
  rw [show (fun r ↦ (subgridForce hN epsBar lam eps0 k u r i : ℂ)) = ∑ K : StrainSubgrid,
      ∑ j : Fin 3, ((subgridSgn K k : ℂ) * (1 / 2 : ℂ)) • ∑ a : Fin 4, (tetSign j a : ℂ) •
        fun r ↦ restrictStrain hN K (fC K j) (r - subgridShift N K k a) by
    ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictStrain_apply,
      sub_subgridShift_inStrainSubgrid_iff]
    by_cases hr : inDispSubgrid N hN k r
    · rw [subgridForce_mem_eq hN epsBar lam eps0 k u hr i]; push_cast
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [ite_eq_left hr, Finset.mul_sum, mul_assoc, fC]
    · rw [congrFun (subgridForce_notMem hN epsBar lam eps0 k u hr) i]; simp only [Pi.zero_apply,
        Complex.ofReal_zero, ite_eq_right hr, mul_zero, Finset.sum_const_zero], dispDFT_sum]
  refine Finset.sum_congr rfl fun K _ ↦ (dispDFT_sum _ _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  have ha (a : Fin 4) : dispDFT ((tetSign j a : ℂ) • fun r ↦ restrictStrain hN K (fC K j)
      (r - subgridShift N K k a)) h = (tetSign j a : ℂ) * star (cellAddChar N h
      (subgridShift N K k a) * halfShiftPhase N h) * scDFT (restrictStrain hN K (fC K j)) h := by
    rw [dispDFT_smul, Pi.smul_apply, smul_eq_mul, dispDFT_apply, smul_eq_mul, show (fun r ↦
      restrictStrain hN K (fC K j) (r - subgridShift N K k a)) = (fun r ↦ restrictStrain hN K
      (fC K j) (r + -subgridShift N K k a)) by simp_rw [sub_eq_add_neg], scDFT_shift, smul_eq_mul,
      ← star_cellAddChar, star_mul']; ring
  rw [dispDFT_smul, Pi.smul_apply, smul_eq_mul, dispDFT_sum]; simp_rw [ha, ← Finset.sum_mul,
    ← mul_assoc, stressSubgridHat_apply, strainSubgridDFT_matrix_apply, strainSubgridDFT_def,
    show (fun r ↦ ((stressField lam eps0 (totalStrain epsBar K k u) r).map Complex.ofReal) i j) =
      fC K j from rfl, mul_comm _ (scDFT (restrictStrain hN K (fC K j)) h), mul_assoc]
  exact congrArg _ (tetSubSymbol_conj_eq K k h j)

theorem dispSubgridDFT_subgridForce (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    dispSubgridDFT hN k (fun r i ↦ (subgridForce hN epsBar lam eps0 k u r i : ℂ)) h =
      dispDFT (fun r i ↦ (subgridForce hN epsBar lam eps0 k u r i : ℂ)) h := by
  rw [dispSubgridDFT_def]; congr 1; ext r i; rw [restrictDisp_apply]; split_ifs with hr
  · rfl
  · rw [congrFun (subgridForce_notMem hN epsBar lam eps0 k u hr) i]; simp

theorem dispDFT_subgridForce_add_piMode (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    dispDFT (fun r i ↦ (subgridForce hN epsBar lam eps0 k u r i : ℂ)) (h + piMode N) =
      coeffC k (omegaPartner N h) •
        dispDFT (fun r i ↦ (subgridForce hN epsBar lam eps0 k u r i : ℂ)) h := by
  rw [← dispSubgridDFT_subgridForce, dispSubgridDFT_add_piMode, dispSubgridDFT_subgridForce]

private lemma parseval_dispDFT (f g : Cell N → ℂ) :
    ∑ h : Cell N, star (dispDFT f h) * dispDFT g h =
      (cellCard N : ℂ)⁻¹ * ∑ r : Cell N, star (f r) * g r := by
  rw [show ∑ h, star (dispDFT f h) * dispDFT g h = ∑ h, ⟪scDFT f h, scDFT g h⟫_ℂ from
    Finset.sum_congr rfl fun h _ ↦ by rw [dispDFT_apply, dispDFT_apply, smul_eq_mul, smul_eq_mul,
      star_mul', star_star, RCLike.inner_apply', ← RCLike.star_def, mul_mul_mul_comm,
      halfShiftPhase_mul_star, one_mul], sum_inner_scDFT_eq]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply', RCLike.star_def])

/-- Complex Parseval pairing for the directional derivative (Appendix A, `eq:A1`–`eq:A3`,
`eq:delta_Energy_k_wt_u_Q`). -/
theorem subgridForce_pairing_eq_fourier (d : ℝ) (k : DispSubgrid) (u v : Cell N → Fin 3 → ℝ) :
    ((d ^ 3 * ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), ∑ i : Fin 3,
        subgridForce hN epsBar lam eps0 k u r i * v r i : ℝ) : ℂ) =
      (cellCard N : ℂ) * (d : ℂ) ^ 3 * ∑ h : Cell N, ∑ i : Fin 3,
        (∑ K : StrainSubgrid, ∑ j : Fin 3, star (stressSubgridHat hN epsBar lam eps0 K k u h i j)
          * tetSubSymbol K k (qVec N h) j) * dispSubgridDFT hN k (fun r m ↦ (v r m : ℂ)) h i := by
  let gC : Cell N → Fin 3 → ℂ := fun r i ↦ (subgridForce hN epsBar lam eps0 k u r i : ℂ)
  let vC : Cell N → Fin 3 → ℂ := restrictDisp hN k (fun r m ↦ (v r m : ℂ))
  have hsum_real : ((∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), ∑ i : Fin 3,
      subgridForce hN epsBar lam eps0 k u r i * v r i : ℝ) : ℂ) =
      ∑ r : Cell N, ∑ i : Fin 3, star (gC r i) * vC r i := by
    rw [Complex.ofReal_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp only [Complex.ofReal_sum, gC, vC, restrictDisp_apply, ite_eq_left hr,
        Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    · exact (Finset.sum_eq_zero fun i _ ↦ by simp only [vC, restrictDisp_apply, ite_eq_right hr,
        Pi.zero_apply, mul_zero]).symm
  have hinner (h : Cell N) (i : Fin 3) : (∑ K, ∑ j, star (stressSubgridHat hN epsBar lam eps0 K k
      u h i j) * tetSubSymbol K k (qVec N h) j) * dispSubgridDFT hN k (fun r m ↦ (v r m : ℂ)) h i
      = star (dispDFT (fun r ↦ gC r i) h) * dispDFT (fun r ↦ vC r i) h := by
    have hdft := congrFun (dispDFT_subgridForce hN epsBar lam eps0 k u h) i
    rw [dispDFT_pi_apply] at hdft; change _ = star (dispDFT (fun r ↦ gC r i) h) * _
    rw [hdft, Finset.sum_apply, star_sum]; congr 1
    · exact Finset.sum_congr rfl fun K _ ↦ by simp only [Matrix.mulVec, dotProduct, star_sum,
        star_mul', Pi.star_apply, star_star]
    · rw [dispSubgridDFT_pi_apply, dispSubgridDFT_def]; congr 1; ext r
      simp only [vC, restrictDisp_apply]; split_ifs <;> rfl
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hsum_real, mul_comm (cellCard N : ℂ), mul_assoc]
  congr 1; symm; simp_rw [hinner]; rw [Finset.sum_comm, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [parseval_dispDFT, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (cellCard_ne_zero N)), one_mul]).trans Finset.sum_comm

/-- Appendix A (`eq:A1`–`eq:A3`, `eq:delta_Energy_k_wt_u_Q`). -/
theorem subgridEnergy_hasDerivAt_eq_fourier (d : ℝ) (k : DispSubgrid) (u v : Cell N → Fin 3 → ℝ) :
    d ^ 3 * ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), ∑ i : Fin 3,
        subgridForce hN epsBar lam eps0 k u r i * v r i =
      (cellCard N : ℝ) * d ^ 3 * (∑ h : Cell N, ∑ i : Fin 3, (∑ K : StrainSubgrid, ∑ j : Fin 3,
        star (stressSubgridHat hN epsBar lam eps0 K k u h i j) * tetSubSymbol K k (qVec N h) j) *
        dispSubgridDFT hN k (fun r m ↦ (v r m : ℂ)) h i).re := by
  simpa only [Complex.ofReal_re, Complex.re_ofReal_mul, show (cellCard N : ℂ) * (d : ℂ) ^ 3 =
    (((cellCard N : ℝ) * d ^ 3 : ℝ) : ℂ) by push_cast; rfl] using
    congrArg Complex.re (subgridForce_pairing_eq_fourier hN epsBar lam eps0 d k u v)

/-- Equivalence between real-space subgrid equilibrium (`eq:Equilibrium_k_real`) and the
Fourier-space discrete divergence equilibrium (`eq:Equilibrium_k_Q_div`). -/
theorem subgridForce_eq_zero_iff_fourier (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) :
    (∀ r : Cell N, inDispSubgrid N hN k r → subgridForce hN epsBar lam eps0 k u r = 0) ↔
      (∀ h : Cell N, h ≠ 0 → ∑ K : StrainSubgrid, stressSubgridHat hN epsBar lam eps0 K k u h *ᵥ
        star (tetSubSymbol K k (qVec N h)) = 0) := by
  let gC : Cell N → Fin 3 → ℂ := fun r i ↦ (subgridForce hN epsBar lam eps0 k u r i : ℂ)
  refine ⟨fun hr h _ ↦ ?_, fun hF r _ ↦ ?_⟩
  · have hg0 : gC = 0 := funext fun r ↦ funext fun i ↦ Complex.ofReal_eq_zero.mpr (if hm :
      inDispSubgrid N hN k r then congrFun (hr r hm) i else
      congrFun (subgridForce_notMem hN epsBar lam eps0 k u hm) i)
    rw [← dispDFT_subgridForce hN epsBar lam eps0 k u h]
    exact (show dispDFT gC h = 0 by simp [hg0, dispDFT_apply])
  · have hF_all : dispDFT gC = 0 := funext fun h ↦ by
      rw [show dispDFT gC h = _ from dispDFT_subgridForce hN epsBar lam eps0 k u h]
      by_cases hh : h = 0
      · subst hh; exact Finset.sum_eq_zero fun K _ ↦ by
          rw [(tetSubSymbol_qVec_eq_zero_iff N hN K k 0).mpr (Or.inl rfl)]; simp
      · exact hF h hh
    have hz : gC r = 0 := by rw [← dispIFT_dispDFT gC, hF_all]; ext; simp [dispIFT_apply]
    exact funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun hz i)
end VariationalAndFourierEquilibrium

/-! ### 3. Polarization and Tetrahedral Green Tensor -/

section PolarizationAndGreen
section PolDefs
variable {N : Fin 3 → ℕ} (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
  (K : StrainSubgrid) (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ)
/-- Real-space polarization tensor $\tau^{(Kk)}(\underline{r})$ (`eq:pol`). -/
noncomputable def polField (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ := stressField lam eps0
  (totalStrain epsBar K k u) r - Elasticity.applyMatrix lam0 (totalStrain epsBar K k u r)
theorem polField_def : polField epsBar lam lam0 eps0 K k u = fun r ↦ stressField lam eps0
    (totalStrain epsBar K k u) r - Elasticity.applyMatrix lam0 (totalStrain epsBar K k u r) := by
  rfl
@[simp, grind =] theorem polField_apply (r : Cell N) (i j : Fin 3) :
    polField epsBar lam lam0 eps0 K k u r i j = (stressField lam eps0 (totalStrain epsBar K k u)
      r - Elasticity.applyMatrix lam0 (totalStrain epsBar K k u r)) i j := by rfl
/-- Subgrid Fourier transform $\tau^{(Kk)}(\underline{q})$ (`eq:pol`). -/
noncomputable def polSubgridHat [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) (h : Cell N) :
    Matrix (Fin 3) (Fin 3) ℂ := strainSubgridDFT hN K
  (fun r ↦ (polField epsBar lam lam0 eps0 K k u r).map Complex.ofReal) h
theorem polSubgridHat_def [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    polSubgridHat epsBar lam lam0 eps0 K k u hN = strainSubgridDFT hN K
      (fun r ↦ (polField epsBar lam lam0 eps0 K k u r).map Complex.ofReal) := by rfl
@[simp, grind =] theorem polSubgridHat_apply [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (h : Cell N) (i j : Fin 3) : polSubgridHat epsBar lam lam0 eps0 K k u hN h i j =
    strainSubgridDFT hN K (fun r ↦ (polField epsBar lam lam0 eps0 K k u r).map Complex.ofReal)
      h i j := by rfl
end PolDefs

private lemma strainSubgridDFT_add {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E] (f g : Cell N → E)
    (h : Cell N) :
    strainSubgridDFT hN K (f + g) h = strainSubgridDFT hN K f h + strainSubgridDFT hN K g h := by
  rw [strainSubgridDFT_def, show restrictStrain hN K (f + g) = restrictStrain hN K f +
    restrictStrain hN K g by ext r; simp only [restrictStrain_apply, Pi.add_apply]; split_ifs <;>
    simp, scDFT_add, Pi.add_apply, ← strainSubgridDFT_def, ← strainSubgridDFT_def]

private lemma strainSubgridDFT_applyMatrixComplex {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (K : StrainSubgrid) (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (A : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N) :
    strainSubgridDFT hN K (fun r ↦ (Elasticity.applyMatrix lam0 (A r)).map Complex.ofReal) h =
      Elasticity.applyMatrixComplex lam0
        (strainSubgridDFT hN K (fun r ↦ (A r).map Complex.ofReal) h) := by
  ext i j; rw [strainSubgridDFT_matrix_apply, Elasticity.applyMatrixComplex_apply,
    strainSubgridDFT_apply_sum, smul_eq_mul]; simp only [Matrix.map_apply,
    Elasticity.applyMatrix_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp_rw [strainSubgridDFT_matrix_apply, strainSubgridDFT_apply_sum, smul_eq_mul, ← mul_assoc,
    Finset.mul_sum, Matrix.map_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Polarization decomposition (`eq:pol`). -/
theorem polSubgridHat_eq {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    (K : StrainSubgrid) (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    polSubgridHat epsBar lam lam0 eps0 K k u hN h =
      stressSubgridHat hN epsBar lam eps0 K k u h - Elasticity.applyMatrixComplex lam0
        (strainSubgridDFT hN K (fun r ↦ (totalStrain epsBar K k u r).map Complex.ofReal) h) := by
  rw [eq_sub_iff_add_eq, polSubgridHat_def, ← strainSubgridDFT_applyMatrixComplex,
    ← strainSubgridDFT_add, stressSubgridHat_def]; congr 1; ext r i j; simp [polField_apply]

section GreenTensors
variable (lam0 : Elasticity.FourthOrderTensor (Fin 3))

/-- Inverse discrete tetrahedral Green tensor (`eq:Green_tensor_k`–`eq:Green_tensor_2`). -/
noncomputable def tetInvGreen (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) •
  (Elasticity.acousticTensor lam0 (fun i ↦ (tetSymbol q i).re) +
    Elasticity.acousticTensor lam0 (fun i ↦ (tetSymbol q i).im))
theorem tetInvGreen_def (q : Fin 3 → ℝ) : tetInvGreen lam0 q = (2 : ℝ) •
    (Elasticity.acousticTensor lam0 (fun i ↦ (tetSymbol q i).re) +
      Elasticity.acousticTensor lam0 (fun i ↦ (tetSymbol q i).im)) := by rfl
@[simp, grind =] theorem tetInvGreen_apply (q : Fin 3 → ℝ) (i m : Fin 3) :
    tetInvGreen lam0 q i m = 2 * (Elasticity.acousticTensor lam0 (fun j ↦ (tetSymbol q j).re) i m
      + Elasticity.acousticTensor lam0 (fun j ↦ (tetSymbol q j).im) i m) := by rfl
@[simp] theorem tetInvGreen_zero : tetInvGreen lam0 0 = 0 := by
  simp [tetInvGreen_def, show (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 from rfl]
theorem tetInvGreen_piMode {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    tetInvGreen lam0 (qVec N (piMode N)) = 0 := by
  simp [tetInvGreen_def, tetSymbol_piMode N hN, show (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 from rfl]

/-- Exact equality between `tetInvGreen` and the subgrid sum
(`eq:Green_tensor_k`–`eq:Green_tensor_2`). -/
theorem tetInvGreen_eq_subgrid_sum (k : DispSubgrid) (q : Fin 3 → ℝ) (i m : Fin 3) :
    ((tetInvGreen lam0 q).map Complex.ofReal) i m = ∑ K : StrainSubgrid, ∑ j : Fin 3, ∑ l : Fin 3,
      star (tetSubSymbol K k q j) * (lam0 i j m l : ℂ) * tetSubSymbol K k q l := by
  have hpair (j l : Fin 3) : ∑ K : StrainSubgrid, star (tetSubSymbol K k q j) *
      tetSubSymbol K k q l = ((2 * ((tetSymbol q j).re * (tetSymbol q l).re +
        (tetSymbol q j).im * (tetSymbol q l).im) : ℝ) : ℂ) := by
    rw [sum_strainSubgrid]; cases k <;> simp only [tetSubSymbol_A_one, tetSubSymbol_B_one,
      tetSubSymbol_A_two, tetSubSymbol_B_two, star_neg, star_star, neg_mul, mul_neg, neg_neg] <;>
      apply Complex.ext <;> simp <;> ring
  symm; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp_rw [mul_assoc, mul_left_comm _ (lam0 i _ m _ : ℂ), ← Finset.mul_sum, hpair,
    Matrix.map_apply, tetInvGreen_apply, Elasticity.acousticTensor_apply]
  push_cast; simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem isSymm_tetInvGreen {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMajorSymm lam0) (q : Fin 3 → ℝ) : (tetInvGreen lam0 q).IsSymm := by
  rw [tetInvGreen_def]; exact ((Elasticity.isSymm_acousticTensor hlam0 _).add
    (Elasticity.isSymm_acousticTensor hlam0 _)).smul 2

theorem posDef_tetInvGreen {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q : Fin 3 → ℝ} (hq : tetSymbol q ≠ 0) : (tetInvGreen lam0 q).PosDef := by
  let x : Fin 3 → ℝ := fun i ↦ (tetSymbol q i).re; let y : Fin 3 → ℝ := fun i ↦ (tetSymbol q i).im
  have hxy : x ≠ 0 ∨ y ≠ 0 := by_contra fun h ↦ hq (by
    push Not at h; exact funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hsym (n) : (Elasticity.acousticTensor lam0 n).IsSymm :=
    if hn : n = 0 then by simp [hn] else Matrix.isHermitian_iff_isSymm.mp (hellip n hn).1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr <| by
    rw [tetInvGreen_def]; exact ((hsym x).add (hsym y)).smul 2) fun v hv ↦ ?_
  have hnn (n) : 0 ≤ star v ⬝ᵥ (Elasticity.acousticTensor lam0 n *ᵥ v) :=
    if hn : n = 0 then by simp [hn] else ((hellip n hn).dotProduct_mulVec_pos hv).le
  rw [tetInvGreen_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul]; rcases hxy with hx | hy <;>
    linarith [(hellip _ ‹_›).dotProduct_mulVec_pos hv, hnn x, hnn y]

theorem posDef_tetInvGreen_qVec {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {h : Cell N} (h0 : h ≠ 0) (hpi : h ≠ piMode N) : (tetInvGreen lam0 (qVec N h)).PosDef :=
  posDef_tetInvGreen hellip fun hz ↦ ((tetSymbol_qVec_eq_zero_iff N hN h).mp hz).elim h0 hpi

theorem det_tetInvGreen_ne_zero {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q : Fin 3 → ℝ} (hq : tetSymbol q ≠ 0) : (tetInvGreen lam0 q).det ≠ 0 :=
  (posDef_tetInvGreen hellip hq).det_pos.ne'

/-- Shift invariance of `tetInvGreen` under $\underline{Q} \in \Omega$
(`eq:Fourier_component_relations_4`). -/
theorem tetInvGreen_add_omega (q : Fin 3 → ℝ) {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) :
    tetInvGreen lam0 (q + Q) = tetInvGreen lam0 q := by
  ext i m; apply Complex.ofReal_injective; simp only [← Matrix.map_apply,
    tetInvGreen_eq_subgrid_sum lam0 .one]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  cases K <;> simp only [tetSubSymbol_A_add_omega .one q hQ, tetSubSymbol_B_add_omega .one q hQ,
    Pi.smul_apply, smul_eq_mul, star_mul', star_star] <;>
    [rw [show ∀ a b c d e : ℂ, a * b * c * (d * e) = (a * d) * (b * c * e) from fun _ _ _ _ _ ↦
      by ring]; rw [show ∀ a b c d e : ℂ, a * b * c * (d * e) = (d * a) * (b * c * e) from
      fun _ _ _ _ _ ↦ by ring]] <;> rw [coeffC_mul_star, one_mul]

/-- Regularized discrete tetrahedral displacement Green tensor (`eq:Green_tensor`). -/
noncomputable def tetGreen (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  @ite _ (tetSymbol q = 0) (Classical.propDecidable _) 0 (tetInvGreen lam0 q)⁻¹
theorem tetGreen_def (q : Fin 3 → ℝ) : tetGreen lam0 q =
    @ite _ (tetSymbol q = 0) (Classical.propDecidable _) 0 (tetInvGreen lam0 q)⁻¹ := by rfl
@[simp, grind =] theorem tetGreen_apply (q : Fin 3 → ℝ) (i m : Fin 3) : tetGreen lam0 q i m =
    @ite _ (tetSymbol q = 0) (Classical.propDecidable _) 0 (tetInvGreen lam0 q)⁻¹ i m := by rfl
@[simp] theorem tetGreen_zero : tetGreen lam0 0 = 0 := by simp [tetGreen_def]
theorem tetGreen_piMode {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    tetGreen lam0 (qVec N (piMode N)) = 0 := by simp [tetGreen_def, tetSymbol_piMode N hN]
theorem tetGreen_eq_inv {q : Fin 3 → ℝ} (hq : tetSymbol q ≠ 0) :
    tetGreen lam0 q = (tetInvGreen lam0 q)⁻¹ := by simp [tetGreen_def, hq]
theorem isSymm_tetGreen {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMajorSymm lam0) (q : Fin 3 → ℝ) : (tetGreen lam0 q).IsSymm := by
  rw [tetGreen_def]; split_ifs <;> [exact Matrix.isSymm_zero;
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_tetInvGreen hlam0 q).eq]]
theorem posDef_tetGreen {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q : Fin 3 → ℝ} (hq : tetSymbol q ≠ 0) : (tetGreen lam0 q).PosDef :=
  (tetGreen_eq_inv lam0 hq).symm ▸ (posDef_tetInvGreen hellip hq).inv
theorem tetGreen_mul_tetInvGreen {q : Fin 3 → ℝ} (hq : tetSymbol q ≠ 0)
    (hdet : (tetInvGreen lam0 q).det ≠ 0) : tetGreen lam0 q * tetInvGreen lam0 q = 1 := by
  rw [tetGreen_eq_inv lam0 hq, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]

/-- Shift invariance of `tetGreen` (`eq:Fourier_component_relations_4`). -/
theorem tetGreen_add_omega (q : Fin 3 → ℝ) {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) :
    tetGreen lam0 (q + Q) = tetGreen lam0 q := by
  have hz : tetSymbol (q + Q) = 0 ↔ tetSymbol q = 0 := by
    rw [tetSymbol_add_omega q hQ]; exact ⟨fun h ↦ funext fun i ↦ (mul_eq_zero.mp
      (congrFun h i)).resolve_left fun hc ↦ by have hm := coeffC_mul_star .one Q; simp [hc] at hm,
      fun h ↦ by rw [h, smul_zero]⟩
  rw [tetGreen_def, tetGreen_def, tetInvGreen_add_omega lam0 q hQ]
  by_cases hq : tetSymbol q = 0 <;> simp [hz, hq]
end GreenTensors
end PolarizationAndGreen

/-! ### 4. Subgrid Lippmann–Schwinger Equations -/

section SubgridLippmannSchwinger
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))

/-- Subgrid DFT of a constant field vanishes away from `0` and `piMode N`. -/
theorem strainSubgridDFT_const_of_ne (K : StrainSubgrid) {E : Type*} [AddCommGroup E]
    [Module ℂ E] (c : E) {h : Cell N} (h0 : h ≠ 0) (hpi : h ≠ piMode N) :
    strainSubgridDFT hN K (fun _ ↦ c) h = 0 := by
  have hsum_at (x : Cell N) (hx : x ≠ 0) : strainSubgridDFT hN .A (fun _ ↦ c) x +
      strainSubgridDFT hN .B (fun _ ↦ c) x = 0 := by
    rw [strainSubgridDFT_def, strainSubgridDFT_def, ← Pi.add_apply, ← scDFT_add, show
      restrictStrain hN .A (fun _ ↦ c) + restrictStrain hN .B (fun _ ↦ c) = fun _ ↦ c by
      ext r; simp only [Pi.add_apply, restrictStrain_apply, ← not_inStrainSubgrid_A_iff]
      split_ifs <;> simp, scDFT_const, ite_eq_right hx]
  have hsum := hsum_at h h0
  have hdiff := hsum_at (h + piMode N) fun heq ↦ hpi (by
    simpa [add_assoc, piMode_add_piMode N hN] using congrArg (· + piMode N) heq)
  rw [strainSubgridDFT_add_piMode, strainSubgridDFT_add_piMode, coeffE_A, coeffE_B, one_smul,
    neg_one_smul, ← sub_eq_add_neg] at hdiff
  have hA0 : strainSubgridDFT hN .A (fun _ ↦ c) h = 0 := by
    rw [← one_smul ℂ (strainSubgridDFT hN .A (fun _ ↦ c) h), ← inv_mul_cancel₀ (two_ne_zero :
      (2 : ℂ) ≠ 0), mul_smul, two_smul, ← add_add_sub_cancel (strainSubgridDFT hN .A (fun _ ↦ c)
      h) _ (strainSubgridDFT hN .B (fun _ ↦ c) h), hsum, hdiff, add_zero, smul_zero]
  cases K <;> first | exact hA0 | rwa [hA0, zero_add] at hsum

/-- A constant background strain drops out of the Fourier divergence contraction for all `h`. -/
theorem strainSubgridDFT_const_mulVec_star_tetSubSymbol (K : StrainSubgrid) (k : DispSubgrid)
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N) : (strainSubgridDFT hN K
      (fun _ ↦ epsBar.map Complex.ofReal) h) *ᵥ star (tetSubSymbol K k (qVec N h)) = 0 := by
  by_cases h0 : h = 0
  · subst h0; rw [(tetSubSymbol_qVec_eq_zero_iff N hN K k 0).mpr (Or.inl rfl)]; simp
  by_cases hpi : h = piMode N
  · subst hpi; rw [(tetSubSymbol_qVec_eq_zero_iff N hN K k (piMode N)).mpr (Or.inr rfl)]; simp
  · rw [strainSubgridDFT_const_of_ne hN K _ h0 hpi, Matrix.zero_mulVec]

private lemma applyMatrixComplex_add (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (A B : Matrix (Fin 3) (Fin 3) ℂ) : Elasticity.applyMatrixComplex lam0 (A + B) =
      Elasticity.applyMatrixComplex lam0 A + Elasticity.applyMatrixComplex lam0 B := by
  ext i j; simp [Elasticity.applyMatrixComplex_apply, mul_add, Finset.sum_add_distrib]

private lemma applyMatrixComplex_symmProd_mulVec_sum {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMinorSymm lam0) (k : DispSubgrid) (q : Fin 3 → ℝ) (uHat : Fin 3 → ℂ) :
    ∑ K : StrainSubgrid, Elasticity.applyMatrixComplex lam0 (symmProd (tetSubSymbol K k q) uHat)
      *ᵥ star (tetSubSymbol K k q) = (tetInvGreen lam0 q).map Complex.ofReal *ᵥ uHat := by
  ext i; rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  have hK (K : StrainSubgrid) : (Elasticity.applyMatrixComplex lam0 (symmProd (tetSubSymbol K k q)
      uHat) *ᵥ star (tetSubSymbol K k q)) i = ∑ m : Fin 3, (∑ j : Fin 3, ∑ l : Fin 3,
      star (tetSubSymbol K k q j) * (lam0 i j m l : ℂ) * tetSubSymbol K k q l) * uHat m := by
    have hmin (j : Fin 3) : ∑ m, ∑ l, (lam0 i j m l : ℂ) * ((1 / 2 : ℂ) * (tetSubSymbol K k q m *
        uHat l)) * star (tetSubSymbol K k q j) = ∑ m, ∑ l, (lam0 i j m l : ℂ) * ((1 / 2 : ℂ) *
        (tetSubSymbol K k q l * uHat m)) * star (tetSubSymbol K k q j) := Finset.sum_comm.trans
      (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [(Elasticity.hasMinorSymm_iff.mp hlam0 i j m l).2])
    rw [Matrix.mulVec, dotProduct]; simp_rw [Pi.star_apply, Elasticity.applyMatrixComplex_apply,
      Finset.sum_mul, symmProd_apply, mul_add, add_mul, Finset.sum_add_distrib, hmin,
      ← Finset.sum_add_distrib]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl fun K _ ↦ hK K, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [tetInvGreen_eq_subgrid_sum lam0 k q i m, Finset.sum_mul]

section LSEquations
variable (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
  (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ)

/-- Inverse subgrid Lippmann–Schwinger equation (`eq:Lippmann_Schwinger_1`). -/
theorem subgrid_lippmannSchwinger_inv (hlam0 : Elasticity.HasMinorSymm lam0)
    (heq : ∀ h : Cell N, h ≠ 0 → ∑ K : StrainSubgrid,
      stressSubgridHat hN epsBar lam eps0 K k u h *ᵥ star (tetSubSymbol K k (qVec N h)) = 0)
    (h : Cell N) : (tetInvGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
        dispSubgridDFT hN k (fun r i ↦ (u r i : ℂ)) h = -∑ K : StrainSubgrid,
      polSubgridHat epsBar lam lam0 eps0 K k u hN h *ᵥ star (tetSubSymbol K k (qVec N h)) := by
  by_cases h0 : h = 0
  · subst h0; simp_rw [fun K ↦ (tetSubSymbol_qVec_eq_zero_iff N hN K k 0).mpr (Or.inl rfl)]
    rw [qVec_zero, tetInvGreen_zero]; simp
  · have hsum := heq h h0
    have hsplit (K) : stressSubgridHat hN epsBar lam eps0 K k u h =
        polSubgridHat epsBar lam lam0 eps0 K k u hN h + Elasticity.applyMatrixComplex lam0
          (strainSubgridDFT hN K (fun _ ↦ epsBar.map Complex.ofReal) h) +
          Elasticity.applyMatrixComplex lam0 (symmProd (tetSubSymbol K k (qVec N h))
            (dispSubgridDFT hN k (fun r i ↦ (u r i : ℂ)) h)) := by
      rw [add_assoc, ← applyMatrixComplex_add, ← strainSubgridDFT_fluctStrain hN K k u h,
        ← strainSubgridDFT_add, show (fun _ ↦ epsBar.map Complex.ofReal) + (fun r ↦ (fluctStrain K
          k u r).map Complex.ofReal) = fun r ↦ (totalStrain epsBar K k u r).map Complex.ofReal by
          ext r a b; simp [totalStrain_apply], polSubgridHat_eq, sub_add_cancel]
    simp_rw [hsplit, Matrix.add_mulVec, Finset.sum_add_distrib, show ∑ K,
      Elasticity.applyMatrixComplex lam0 (strainSubgridDFT hN K (fun _ ↦ epsBar.map
        Complex.ofReal) h) *ᵥ star (tetSubSymbol K k (qVec N h)) = 0 from Finset.sum_eq_zero
      fun K _ ↦ by rw [← strainSubgridDFT_applyMatrixComplex]; exact
        strainSubgridDFT_const_mulVec_star_tetSubSymbol hN K k _ h, add_zero,
      applyMatrixComplex_symmProd_mulVec_sum hlam0] at hsum
    exact eq_neg_of_add_eq_zero_right hsum

/-- Direct subgrid Lippmann–Schwinger equation (`eq:Lippmann_Schwinger_2`) for all `h`. -/
theorem subgrid_lippmannSchwinger_direct (hlam0 : Elasticity.HasMinorSymm lam0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (heq : ∀ h : Cell N, h ≠ 0 → ∑ K : StrainSubgrid,
      stressSubgridHat hN epsBar lam eps0 K k u h *ᵥ star (tetSubSymbol K k (qVec N h)) = 0)
    (hu0 : dispSubgridDFT hN k (fun r i ↦ (u r i : ℂ)) 0 = 0)
    (hupi : dispSubgridDFT hN k (fun r i ↦ (u r i : ℂ)) (piMode N) = 0) (h : Cell N) :
    dispSubgridDFT hN k (fun r i ↦ (u r i : ℂ)) h =
      -(tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ ∑ K : StrainSubgrid,
        polSubgridHat epsBar lam lam0 eps0 K k u hN h *ᵥ star (tetSubSymbol K k (qVec N h)) := by
  by_cases h0 : h = 0; · subst h0; simp [hu0]
  by_cases hpi : h = piMode N; · subst hpi; simp [hupi, tetGreen_piMode lam0 hN]
  have hq : tetSymbol (qVec N h) ≠ 0 :=
    fun hz ↦ ((tetSymbol_qVec_eq_zero_iff N hN h).mp hz).elim h0 hpi
  have hmulC : (tetGreen lam0 (qVec N h)).map Complex.ofReal *
      (tetInvGreen lam0 (qVec N h)).map Complex.ofReal = 1 := by
    ext i j; simpa only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Matrix.one_apply, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
      using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M i j : ℂ))
        (tetGreen_mul_tetInvGreen lam0 hq (det_tetInvGreen_ne_zero hellip hq))
  rw [← Matrix.one_mulVec (dispSubgridDFT hN k (fun r i ↦ (u r i : ℂ)) h), ← hmulC,
    ← Matrix.mulVec_mulVec, subgrid_lippmannSchwinger_inv hN epsBar lam eps0 k u hlam0 heq h,
    Matrix.mulVec_neg, Matrix.neg_mulVec]

/-- Shift compatibility of the subgrid Lippmann–Schwinger RHS (`eq:LS_equivalence`). -/
theorem subgrid_lippmannSchwinger_shift_compat (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (h : Cell N) : -(tetGreen lam0 (qVec N (h + piMode N))).map Complex.ofReal *ᵥ
      ∑ K : StrainSubgrid, polSubgridHat epsBar lam lam0 eps0 K k u hN (h + piMode N) *ᵥ
        star (tetSubSymbol K k (qVec N (h + piMode N))) = coeffC k (omegaPartner N h) •
      (-(tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ ∑ K : StrainSubgrid,
        polSubgridHat epsBar lam lam0 eps0 K k u hN h *ᵥ star (tetSubSymbol K k (qVec N h))) := by
  have hQ := omegaPartner_mem_omegaSet N h; rw [qVec_add_piMode_eq_add_omegaPartner N hN h,
    tetGreen_add_omega lam0 (qVec N h) hQ, ← Matrix.mulVec_smul]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [polSubgridHat_def, strainSubgridDFT_add_piMode]
  cases K
  · rw [tetSubSymbol_A_add_omega k _ hQ, star_smul, star_star, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_smul, coeffE_A, one_mul]
  · rw [tetSubSymbol_B_add_omega k _ hQ, star_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, ← coeffE_mul_coeffC_eq k hQ, coeffE_A, one_mul]
end LSEquations
end SubgridLippmannSchwinger
end Papers.arxiv_2405_11168
