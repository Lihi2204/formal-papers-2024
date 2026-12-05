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

public import PaperLib.Analysis.ConservationLaw.BarotropicWave
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core State Carriers, Equations of State, and Source Structures for Barotropic Baer–Nunziato Models

Defines the primitive and conservative state carriers, normed-space coordinate embeddings and
Fréchet derivatives, mixture quantities, interfacial pressure balance predicates, barotropic
equation-of-state structure, stiffened-gas parameter record, and relaxation source record for
Section 2 of Hantke, Müller, Sikstel, and Thein
(`arXiv:2407.06919v1`) under standard Lean axioms.

## Main declarations

* `PrimitiveState`, `ConservativeState`, `IsSaturated`, `alphaLastFromInit`, `extendAlpha`,
  `primToCons`, `consToPrim`, `consToPrim_primToCons`, `primToCons_consToPrim`.
* `PrimitiveVec`, `ConservativeVec`, `primVecAlpha`, `primVecVel`, `primVecRho`,
  `consVecAlpha`, `consVecMass`, `consVecMomentum`, and `HasFDerivAt` coordinate projections.
* `mixtureDensity`, `mixtureMomentum`, `mixtureVelocity`, `mixtureInternalEnergy`,
  `mixtureEntropy`, `mixturePressure`, and conservation identities.
* `InterfacialPressureBalanced`, `interfacialPressure_sum_eq`,
  `interfacialPressure_sum_eq_zero_iff`.
* `fundamentalDeriv`, `fundamentalDeriv_eq_soundSpeed_deriv`, `BarotropicEos`,
  `BarotropicEos.soundSpeed`, `BarotropicEos.totalEnergy`, `BarotropicEos.enthalpy`,
  `BarotropicEos.hasDerivAt_enthalpy`.
* `StiffenedGasParams`, `RelaxationSources`, `IsConservativeSource`.

## Source correspondence

* , : `PrimitiveState`, `ConservativeState`,
  `IsSaturated`, `extendAlpha`, `primToCons`, `consToPrim`.
* : `mixtureDensity`, `mixtureMomentum`, `mixtureVelocity`,
  `mixtureInternalEnergy`, `mixtureEntropy`, `mixturePressure`.
* ,
  : `InterfacialPressureBalanced`,
  `interfacialPressure_sum_eq_zero_iff`.
* , , :
  `fundamentalDeriv`, `BarotropicEos`.
* : `StiffenedGasParams`.
* : `RelaxationSources`, `IsConservativeSource`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Section 2.1: Saturation, state carriers, and primitive/conservative transformations -/

section StateCarriers

/-- Primitive state of a $K$-component barotropic Baer–Nunziato mixture in $d$ spatial
dimensions, collecting volume fractions, phasic densities, and phasic velocities. -/
@[ext]
structure PrimitiveState (K d : ℕ) where
  /-- Volume fraction $\alpha_k$ of each component $k = 1, \ldots, K$. -/
  alpha : Fin K → ℝ
  /-- Phasic mass density $\rho_k$ of each component $k = 1, \ldots, K$. -/
  rho : Fin K → ℝ
  /-- Phasic velocity $\mathbf{v}_k \in \mathbb{R}^d$ of each component $k = 1, \ldots, K$. -/
  vel : Fin K → EuclideanSpace ℝ (Fin d)

/-- Saturation constraint $\sum_{k=1}^K \alpha_k = 1$ with strictly positive phase fractions
$0 < \alpha_k < 1$ for every component $k$. -/
def IsSaturated {K : ℕ} (α : Fin K → ℝ) : Prop := (∑ k, α k = 1) ∧ ∀ k, 0 < α k ∧ α k < 1

theorem isSaturated_def {K : ℕ} (α : Fin K → ℝ) :
    IsSaturated α ↔ (∑ k, α k = 1) ∧ ∀ k, 0 < α k ∧ α k < 1 := Iff.rfl

@[simp, grind =]
theorem isSaturated_iff {K : ℕ} (α : Fin K → ℝ) :
    IsSaturated α ↔ (∑ k, α k = 1) ∧ ∀ k, 0 < α k ∧ α k < 1 := Iff.rfl

theorem isSaturated_ne_zero {K : ℕ} {α : Fin K → ℝ} (h : IsSaturated α) (k : Fin K) :
    α k ≠ 0 := (h.2 k).1.ne'

/-- Dependent final volume fraction $\alpha_K = 1 - \sum_{l=1}^{K-1} \alpha_l$ determined by
the $K - 1$ independent volume fractions. -/
def alphaLastFromInit {K : ℕ} (α₀ : Fin (K - 1) → ℝ) : ℝ := 1 - ∑ k, α₀ k

theorem alphaLastFromInit_def {K : ℕ} (α₀ : Fin (K - 1) → ℝ) :
    alphaLastFromInit α₀ = 1 - ∑ k, α₀ k := rfl

/-- Extension of the $K - 1$ independent volume fractions to a $K$-tuple summing to $1$ by
appending $\alpha_K = 1 - \sum_{l=1}^{K-1} \alpha_l$. -/
def extendAlpha {K : ℕ} (hK : 2 ≤ K) (α₀ : Fin (K - 1) → ℝ) : Fin K → ℝ :=
  fun k ↦ Fin.snoc (α := fun _ ↦ ℝ) α₀ (alphaLastFromInit α₀)
    (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm k)

theorem extendAlpha_def {K : ℕ} (hK : 2 ≤ K) (α₀ : Fin (K - 1) → ℝ) :
    extendAlpha hK α₀ = fun k ↦ Fin.snoc (α := fun _ ↦ ℝ) α₀ (alphaLastFromInit α₀)
      (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm k) := rfl

@[simp, grind =]
theorem extendAlpha_castSucc {K : ℕ} (hK : 2 ≤ K) (α₀ : Fin (K - 1) → ℝ) (l : Fin (K - 1)) :
    extendAlpha hK α₀ ⟨l.val, by omega⟩ = α₀ l := by
  rw [extendAlpha_def]; dsimp only
  have hc : Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm
      ⟨l.val, by omega⟩ = l.castSucc := Fin.ext rfl
  rw [hc, Fin.snoc_castSucc]

@[simp, grind =]
theorem extendAlpha_last {K : ℕ} (hK : 2 ≤ K) (α₀ : Fin (K - 1) → ℝ) :
    extendAlpha hK α₀ ⟨K - 1, by omega⟩ = alphaLastFromInit α₀ := by
  rw [extendAlpha_def]; dsimp only
  have hc : Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm
      ⟨K - 1, by omega⟩ = Fin.last (K - 1) := Fin.ext rfl
  rw [hc, Fin.snoc_last]

@[simp, grind =]
theorem sum_extendAlpha_eq_one {K : ℕ} (hK : 2 ≤ K) (α₀ : Fin (K - 1) → ℝ) :
    ∑ k : Fin K, extendAlpha hK α₀ k = 1 := by
  have heq : (∑ k : Fin K, extendAlpha hK α₀ k) =
      ∑ j : Fin ((K - 1) + 1), Fin.snoc (α := fun _ ↦ ℝ) α₀ (alphaLastFromInit α₀) j :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm) _ _ (fun _ ↦ rfl)
  rw [heq, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, alphaLastFromInit_def]; ring

theorem isSaturated_extendAlpha_iff {K : ℕ} (hK : 2 ≤ K) (α₀ : Fin (K - 1) → ℝ) :
    IsSaturated (extendAlpha hK α₀) ↔
      (∀ k : Fin (K - 1), 0 < α₀ k) ∧ ∑ k : Fin (K - 1), α₀ k < 1 := by
  rw [isSaturated_iff, sum_extendAlpha_eq_one]; simp only [true_and]; constructor
  · intro h; refine ⟨fun l ↦ by simpa using (h ⟨l.val, by omega⟩).1, ?_⟩
    have hlast := (h ⟨K - 1, by omega⟩).1
    rw [extendAlpha_last, alphaLastFromInit_def] at hlast; linarith
  · rintro ⟨hpos, hsum⟩ k; by_cases hk : k.val < K - 1
    · have h1 : extendAlpha hK α₀ k = α₀ ⟨k.val, hk⟩ := by
        convert extendAlpha_castSucc hK α₀ ⟨k.val, hk⟩
      rw [h1]
      have hle := Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ ⟨k.val, hk⟩)
      exact ⟨hpos ⟨k.val, hk⟩, by linarith⟩
    · have hk_val : k.val = K - 1 := by have := k.isLt; omega
      have h1 : extendAlpha hK α₀ k = alphaLastFromInit α₀ := by convert extendAlpha_last hK α₀
      rw [h1, alphaLastFromInit_def]
      obtain ⟨j₀⟩ : Nonempty (Fin (K - 1)) := ⟨⟨0, by omega⟩⟩
      have hle := Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ j₀)
      exact ⟨by linarith, by linarith [hpos j₀]⟩

/-- Conservative state of a $K$-component barotropic Baer–Nunziato mixture in $d$ spatial
dimensions, storing the $K - 1$ independent volume fractions, phasic partial masses
$\alpha_k \rho_k$, and phasic partial momenta $\alpha_k \rho_k \mathbf{v}_k$. -/
@[ext]
structure ConservativeState (K d : ℕ) where
  /-- Independent volume fractions $(\alpha_1, \ldots, \alpha_{K-1})$. -/
  alphaRed : Fin (K - 1) → ℝ
  /-- Partial mass densities $\alpha_k \rho_k$ for $k = 1, \ldots, K$. -/
  mass : Fin K → ℝ
  /-- Partial momenta $\alpha_k \rho_k \mathbf{v}_k \in \mathbb{R}^d$ for $k = 1, \ldots, K$. -/
  momentum : Fin K → EuclideanSpace ℝ (Fin d)

/-- Transformation from primitive variables to conservative variables. -/
def primToCons {K d : ℕ} (w : PrimitiveState K d) : ConservativeState K d where
  alphaRed k := w.alpha ⟨k.val, by omega⟩
  mass k := w.alpha k * w.rho k
  momentum k := (w.alpha k * w.rho k) • w.vel k

theorem primToCons_def {K d : ℕ} (w : PrimitiveState K d) :
    primToCons w =
      { alphaRed := fun k ↦ w.alpha ⟨k.val, by omega⟩
        mass := fun k ↦ w.alpha k * w.rho k
        momentum := fun k ↦ (w.alpha k * w.rho k) • w.vel k } := rfl

@[simp, grind =] theorem primToCons_alphaRed {K d : ℕ} (w : PrimitiveState K d)
    (k : Fin (K - 1)) : (primToCons w).alphaRed k = w.alpha ⟨k.val, by omega⟩ := rfl

@[simp, grind =] theorem primToCons_mass {K d : ℕ} (w : PrimitiveState K d) (k : Fin K) :
    (primToCons w).mass k = w.alpha k * w.rho k := rfl

@[simp, grind =] theorem primToCons_momentum {K d : ℕ} (w : PrimitiveState K d) (k : Fin K) :
    (primToCons w).momentum k = (w.alpha k * w.rho k) • w.vel k := rfl

/-- Transformation from conservative variables to primitive variables for $K \ge 2$ components. -/
def consToPrim {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeState K d) : PrimitiveState K d where
  alpha := extendAlpha hK u.alphaRed
  rho k := u.mass k / extendAlpha hK u.alphaRed k
  vel k := (u.mass k)⁻¹ • u.momentum k

theorem consToPrim_def {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeState K d) :
    consToPrim hK u =
      { alpha := extendAlpha hK u.alphaRed
        rho := fun k ↦ u.mass k / extendAlpha hK u.alphaRed k
        vel := fun k ↦ (u.mass k)⁻¹ • u.momentum k } := rfl

@[simp, grind =] theorem consToPrim_alpha {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeState K d) :
    (consToPrim hK u).alpha = extendAlpha hK u.alphaRed := rfl

@[simp, grind =] theorem consToPrim_rho {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeState K d)
    (k : Fin K) : (consToPrim hK u).rho k = u.mass k / extendAlpha hK u.alphaRed k := rfl

@[simp, grind =] theorem consToPrim_vel {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeState K d)
    (k : Fin K) : (consToPrim hK u).vel k = (u.mass k)⁻¹ • u.momentum k := rfl

private theorem extendAlpha_primToCons_alphaRed {K d : ℕ} (hK : 2 ≤ K)
    (w : PrimitiveState K d) (hsum : ∑ k, w.alpha k = 1) :
    extendAlpha hK (primToCons w).alphaRed = w.alpha := by
  ext k; by_cases hk : k.val < K - 1
  · have h1 : extendAlpha hK (primToCons w).alphaRed k = (primToCons w).alphaRed ⟨k.val, hk⟩ := by
      convert extendAlpha_castSucc hK (primToCons w).alphaRed ⟨k.val, hk⟩
    rw [h1, primToCons_alphaRed]
  · have hk_val : k.val = K - 1 := by have := k.isLt; omega
    have h1 : extendAlpha hK (primToCons w).alphaRed k =
        alphaLastFromInit (primToCons w).alphaRed := by
      convert extendAlpha_last hK (primToCons w).alphaRed
    have h2 : w.alpha k = w.alpha ⟨K - 1, by omega⟩ := congr_arg w.alpha (Fin.ext hk_val)
    rw [h1, h2, alphaLastFromInit_def]
    have heq : (∑ j : Fin K, w.alpha j) =
        ∑ j : Fin ((K - 1) + 1), w.alpha (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) j) :=
      Fintype.sum_equiv (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm) _ _ (fun _ ↦ rfl)
    rw [heq, Fin.sum_univ_castSucc] at hsum
    have hcongr : (∑ i : Fin (K - 1),
        w.alpha (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K)) i.castSucc)) =
        ∑ i : Fin (K - 1), (primToCons w).alphaRed i := Finset.sum_congr rfl fun i _ ↦ rfl
    have hlast_eq : w.alpha (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ K))
        (Fin.last (K - 1))) = w.alpha ⟨K - 1, by omega⟩ := rfl
    rw [hcongr, hlast_eq] at hsum; linarith

/-- Left-inverse property `consToPrim ∘ primToCons = id` on saturated states with positive
phasic densities. -/
theorem consToPrim_primToCons {K d : ℕ} (hK : 2 ≤ K) (w : PrimitiveState K d)
    (hα : IsSaturated w.alpha) (hρ : ∀ k, 0 < w.rho k) :
    consToPrim hK (primToCons w) = w := by
  have hExt := extendAlpha_primToCons_alphaRed hK w hα.1
  ext : 1
  · exact hExt
  · funext k; simp only [consToPrim_rho, hExt, primToCons_mass]
    exact mul_div_cancel_left₀ (w.rho k) (isSaturated_ne_zero hα k)
  · funext k; simp only [consToPrim_vel, primToCons_mass, primToCons_momentum]
    exact inv_smul_smul₀ (mul_pos (hα.2 k).1 (hρ k)).ne' (w.vel k)

/-- Right-inverse property `primToCons ∘ consToPrim = id` on saturated states with positive
partial masses. -/
theorem primToCons_consToPrim {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeState K d)
    (hα : IsSaturated (extendAlpha hK u.alphaRed)) (hm : ∀ k, 0 < u.mass k) :
    primToCons (consToPrim hK u) = u := by
  ext : 1
  · funext k; simp
  · funext k; simp only [primToCons_mass, consToPrim_alpha, consToPrim_rho]
    exact mul_div_cancel₀ (u.mass k) (isSaturated_ne_zero hα k)
  · funext k; simp only [primToCons_momentum, consToPrim_alpha, consToPrim_rho, consToPrim_vel]
    rw [mul_div_cancel₀ (u.mass k) (isSaturated_ne_zero hα k)]
    exact smul_inv_smul₀ (hm k).ne' (u.momentum k)

end StateCarriers

/-! ### Normed vector space state representations and Fréchet derivatives -/

section NormedStateSpaces

/-- Normed-space representation of primitive state vectors
$(\alpha_1, \ldots, \alpha_{K-1}, (\mathbf{v}_1, \rho_1), \ldots, (\mathbf{v}_K, \rho_K))$
for Fréchet differentiation. -/
abbrev PrimitiveVec (K d : ℕ) := (Fin (K - 1) → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d) × ℝ)

/-- Normed-space representation of conservative state vectors
$(\alpha_1, \ldots, \alpha_{K-1}, (\alpha_1 \rho_1, \alpha_1 \rho_1 \mathbf{v}_1), \ldots,
(\alpha_K \rho_K, \alpha_K \rho_K \mathbf{v}_K))$ for Fréchet differentiation. -/
abbrev ConservativeVec (K d : ℕ) := (Fin (K - 1) → ℝ) × (Fin K → ℝ × EuclideanSpace ℝ (Fin d))

/-- Projection onto the $K - 1$ independent volume fractions of a `PrimitiveVec`. -/
def primVecAlphaInit {K d : ℕ} (w : PrimitiveVec K d) : Fin (K - 1) → ℝ := w.1

theorem primVecAlphaInit_def {K d : ℕ} (w : PrimitiveVec K d) : primVecAlphaInit w = w.1 := rfl

/-- Volume fraction of component $k$ recovered from a `PrimitiveVec` via saturation. -/
def primVecAlpha {K d : ℕ} (hK : 2 ≤ K) (w : PrimitiveVec K d) (k : Fin K) : ℝ :=
  extendAlpha hK w.1 k

theorem primVecAlpha_def {K d : ℕ} (hK : 2 ≤ K) (w : PrimitiveVec K d) (k : Fin K) :
    primVecAlpha hK w k = extendAlpha hK w.1 k := rfl

/-- Velocity vector $\mathbf{v}_k$ of component $k$ in a `PrimitiveVec`. -/
def primVecVel {K d : ℕ} (w : PrimitiveVec K d) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  (w.2 k).1

theorem primVecVel_def {K d : ℕ} (w : PrimitiveVec K d) (k : Fin K) :
    primVecVel w k = (w.2 k).1 := rfl

/-- Phasic density $\rho_k$ of component $k$ in a `PrimitiveVec`. -/
def primVecRho {K d : ℕ} (w : PrimitiveVec K d) (k : Fin K) : ℝ := (w.2 k).2

theorem primVecRho_def {K d : ℕ} (w : PrimitiveVec K d) (k : Fin K) :
    primVecRho w k = (w.2 k).2 := rfl

/-- Projection onto the $K - 1$ independent volume fractions of a `ConservativeVec`. -/
def consVecAlphaInit {K d : ℕ} (u : ConservativeVec K d) : Fin (K - 1) → ℝ := u.1

theorem consVecAlphaInit_def {K d : ℕ} (u : ConservativeVec K d) : consVecAlphaInit u = u.1 := rfl

/-- Volume fraction of component $k$ recovered from a `ConservativeVec` via saturation. -/
def consVecAlpha {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) : ℝ :=
  extendAlpha hK u.1 k

theorem consVecAlpha_def {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) :
    consVecAlpha hK u k = extendAlpha hK u.1 k := rfl

/-- Partial mass density $\alpha_k \rho_k$ of component $k$ in a `ConservativeVec`. -/
def consVecMass {K d : ℕ} (u : ConservativeVec K d) (k : Fin K) : ℝ := (u.2 k).1

theorem consVecMass_def {K d : ℕ} (u : ConservativeVec K d) (k : Fin K) :
    consVecMass u k = (u.2 k).1 := rfl

/-- Partial momentum $\alpha_k \rho_k \mathbf{v}_k$ of component $k$ in a `ConservativeVec`. -/
def consVecMomentum {K d : ℕ} (u : ConservativeVec K d) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) := (u.2 k).2

theorem consVecMomentum_def {K d : ℕ} (u : ConservativeVec K d) (k : Fin K) :
    consVecMomentum u k = (u.2 k).2 := rfl

/-- Conversion from `PrimitiveState` to the normed-space carrier `PrimitiveVec`. -/
def PrimitiveState.toVec {K d : ℕ} (w : PrimitiveState K d) : PrimitiveVec K d :=
  (fun l ↦ w.alpha ⟨l.val, by omega⟩, fun k ↦ (w.vel k, w.rho k))

theorem PrimitiveState.toVec_def {K d : ℕ} (w : PrimitiveState K d) :
    w.toVec = (fun l ↦ w.alpha ⟨l.val, by omega⟩, fun k ↦ (w.vel k, w.rho k)) := rfl

/-- Conversion from the normed-space carrier `PrimitiveVec` to `PrimitiveState`. -/
def PrimitiveState.ofVec {K d : ℕ} (hK : 2 ≤ K) (w : PrimitiveVec K d) : PrimitiveState K d :=
  ⟨extendAlpha hK w.1, primVecRho w, primVecVel w⟩

theorem PrimitiveState.ofVec_def {K d : ℕ} (hK : 2 ≤ K) (w : PrimitiveVec K d) :
    PrimitiveState.ofVec hK w = ⟨extendAlpha hK w.1, primVecRho w, primVecVel w⟩ := rfl

/-- Conversion from `ConservativeState` to the normed-space carrier `ConservativeVec`. -/
def ConservativeState.toVec {K d : ℕ} (u : ConservativeState K d) : ConservativeVec K d :=
  (u.alphaRed, fun k ↦ (u.mass k, u.momentum k))

theorem ConservativeState.toVec_def {K d : ℕ} (u : ConservativeState K d) :
    u.toVec = (u.alphaRed, fun k ↦ (u.mass k, u.momentum k)) := rfl

/-- Conversion from the normed-space carrier `ConservativeVec` to `ConservativeState`. -/
def ConservativeState.ofVec {K d : ℕ} (u : ConservativeVec K d) : ConservativeState K d :=
  ⟨u.1, consVecMass u, consVecMomentum u⟩

theorem ConservativeState.ofVec_def {K d : ℕ} (u : ConservativeVec K d) :
    ConservativeState.ofVec u = ⟨u.1, consVecMass u, consVecMomentum u⟩ := rfl

/-- Fréchet derivative of the $k$-th component of `extendAlpha` with respect to the $K - 1$
independent volume fractions. -/
def extendAlphaFDeriv {K : ℕ} (k : Fin K) : (Fin (K - 1) → ℝ) →L[ℝ] ℝ :=
  if hk : k.val < K - 1 then ContinuousLinearMap.proj ⟨k.val, hk⟩
  else - ∑ l : Fin (K - 1), ContinuousLinearMap.proj l

theorem extendAlphaFDeriv_def {K : ℕ} (k : Fin K) : extendAlphaFDeriv k =
    if hk : k.val < K - 1 then ContinuousLinearMap.proj ⟨k.val, hk⟩
    else - ∑ l : Fin (K - 1), ContinuousLinearMap.proj l := rfl

@[simp, grind =] theorem extendAlphaFDeriv_apply {K : ℕ} (k : Fin K) (dα₀ : Fin (K - 1) → ℝ) :
    extendAlphaFDeriv k dα₀ =
      if hk : k.val < K - 1 then dα₀ ⟨k.val, hk⟩ else - ∑ l : Fin (K - 1), dα₀ l := by
  rw [extendAlphaFDeriv_def]; split_ifs <;> simp

theorem hasFDerivAt_alphaLastFromInit {K : ℕ} (α₀ : Fin (K - 1) → ℝ) :
    HasFDerivAt alphaLastFromInit
      (- ∑ l : Fin (K - 1), (ContinuousLinearMap.proj l : (Fin (K - 1) → ℝ) →L[ℝ] ℝ)) α₀ := by
  let L : (Fin (K - 1) → ℝ) →L[ℝ] ℝ := - ∑ l : Fin (K - 1), ContinuousLinearMap.proj l
  have hL : alphaLastFromInit = fun x ↦ 1 + L x := by
    ext x; simp [L, alphaLastFromInit_def, sub_eq_add_neg]
  rw [hL]; exact L.hasFDerivAt.const_add 1

theorem hasFDerivAt_extendAlpha {K : ℕ} (hK : 2 ≤ K) (α₀ : Fin (K - 1) → ℝ) (k : Fin K) :
    HasFDerivAt (fun x ↦ extendAlpha hK x k) (extendAlphaFDeriv k) α₀ := by
  rw [extendAlphaFDeriv_def]; by_cases hk : k.val < K - 1
  · simp only [hk, ↓reduceDIte]; let l : Fin (K - 1) := ⟨k.val, hk⟩
    have hfun : (fun x : Fin (K - 1) → ℝ ↦ extendAlpha hK x k) = fun x ↦ x l := by
      ext x; exact extendAlpha_castSucc hK x l
    rw [hfun]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) l).hasFDerivAt
  · simp only [hk, ↓reduceDIte]
    have hfun : (fun x : Fin (K - 1) → ℝ ↦ extendAlpha hK x k) = alphaLastFromInit := by
      ext x; have hk_val : k.val = K - 1 := by have := k.isLt; omega
      convert extendAlpha_last hK x
    rw [hfun]; exact hasFDerivAt_alphaLastFromInit α₀

theorem hasFDerivAt_primVecAlphaInit {K d : ℕ} (w : PrimitiveVec K d) :
    HasFDerivAt (primVecAlphaInit (K := K) (d := d)) (ContinuousLinearMap.fst ℝ _ _) w :=
  hasFDerivAt_fst

/-- Fréchet derivative of `primVecAlpha hK · k` on `PrimitiveVec K d`. -/
def primVecAlphaFDeriv {K d : ℕ} (k : Fin K) : PrimitiveVec K d →L[ℝ] ℝ :=
  (extendAlphaFDeriv k).comp (ContinuousLinearMap.fst ℝ _ _)

theorem primVecAlphaFDeriv_def {K d : ℕ} (k : Fin K) :
    primVecAlphaFDeriv (d := d) k = (extendAlphaFDeriv k).comp (ContinuousLinearMap.fst ℝ _ _) :=
  rfl

@[simp, grind =] theorem primVecAlphaFDeriv_apply {K d : ℕ} (k : Fin K) (dw : PrimitiveVec K d) :
    primVecAlphaFDeriv k dw = extendAlphaFDeriv k dw.1 := rfl

theorem hasFDerivAt_primVecAlpha {K d : ℕ} (hK : 2 ≤ K) (w : PrimitiveVec K d) (k : Fin K) :
    HasFDerivAt (fun x ↦ primVecAlpha hK x k) (primVecAlphaFDeriv k) w :=
  (hasFDerivAt_extendAlpha hK w.1 k).comp w hasFDerivAt_fst

/-- Fréchet derivative of `primVecVel · k` on `PrimitiveVec K d`. -/
def primVecVelFDeriv {K d : ℕ} (k : Fin K) : PrimitiveVec K d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ _ ℝ).comp
    ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _))

theorem primVecVelFDeriv_def {K d : ℕ} (k : Fin K) : primVecVelFDeriv (K := K) (d := d) k =
    (ContinuousLinearMap.fst ℝ _ ℝ).comp
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)) := rfl

@[simp, grind =] theorem primVecVelFDeriv_apply {K d : ℕ} (k : Fin K) (dw : PrimitiveVec K d) :
    primVecVelFDeriv k dw = (dw.2 k).1 := rfl

theorem hasFDerivAt_primVecVel {K d : ℕ} (w : PrimitiveVec K d) (k : Fin K) :
    HasFDerivAt (fun x ↦ primVecVel x k) (primVecVelFDeriv k) w :=
  (primVecVelFDeriv (K := K) (d := d) k).hasFDerivAt

/-- Fréchet derivative of `primVecRho · k` on `PrimitiveVec K d`. -/
def primVecRhoFDeriv {K d : ℕ} (k : Fin K) : PrimitiveVec K d →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ ℝ).comp
    ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _))

theorem primVecRhoFDeriv_def {K d : ℕ} (k : Fin K) : primVecRhoFDeriv (K := K) (d := d) k =
    (ContinuousLinearMap.snd ℝ _ ℝ).comp
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)) := rfl

@[simp, grind =] theorem primVecRhoFDeriv_apply {K d : ℕ} (k : Fin K) (dw : PrimitiveVec K d) :
    primVecRhoFDeriv k dw = (dw.2 k).2 := rfl

theorem hasFDerivAt_primVecRho {K d : ℕ} (w : PrimitiveVec K d) (k : Fin K) :
    HasFDerivAt (fun x ↦ primVecRho x k) (primVecRhoFDeriv k) w :=
  (primVecRhoFDeriv (K := K) (d := d) k).hasFDerivAt

theorem hasFDerivAt_consVecAlphaInit {K d : ℕ} (u : ConservativeVec K d) :
    HasFDerivAt (consVecAlphaInit (K := K) (d := d)) (ContinuousLinearMap.fst ℝ _ _) u :=
  hasFDerivAt_fst

/-- Fréchet derivative of `consVecAlpha hK · k` on `ConservativeVec K d`. -/
def consVecAlphaFDeriv {K d : ℕ} (k : Fin K) : ConservativeVec K d →L[ℝ] ℝ :=
  (extendAlphaFDeriv k).comp (ContinuousLinearMap.fst ℝ _ _)

theorem consVecAlphaFDeriv_def {K d : ℕ} (k : Fin K) :
    consVecAlphaFDeriv (d := d) k = (extendAlphaFDeriv k).comp (ContinuousLinearMap.fst ℝ _ _) :=
  rfl

@[simp, grind =] theorem consVecAlphaFDeriv_apply {K d : ℕ} (k : Fin K) (du : ConservativeVec K d) :
    consVecAlphaFDeriv k du = extendAlphaFDeriv k du.1 := rfl

theorem hasFDerivAt_consVecAlpha {K d : ℕ} (hK : 2 ≤ K) (u : ConservativeVec K d) (k : Fin K) :
    HasFDerivAt (fun x ↦ consVecAlpha hK x k) (consVecAlphaFDeriv k) u :=
  (hasFDerivAt_extendAlpha hK u.1 k).comp u hasFDerivAt_fst

/-- Fréchet derivative of `consVecMass · k` on `ConservativeVec K d`. -/
def consVecMassFDeriv {K d : ℕ} (k : Fin K) : ConservativeVec K d →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _))

theorem consVecMassFDeriv_def {K d : ℕ} (k : Fin K) : consVecMassFDeriv (K := K) (d := d) k =
    (ContinuousLinearMap.fst ℝ ℝ _).comp
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)) := rfl

@[simp, grind =] theorem consVecMassFDeriv_apply {K d : ℕ} (k : Fin K) (du : ConservativeVec K d) :
    consVecMassFDeriv k du = (du.2 k).1 := rfl

theorem hasFDerivAt_consVecMass {K d : ℕ} (u : ConservativeVec K d) (k : Fin K) :
    HasFDerivAt (fun x ↦ consVecMass x k) (consVecMassFDeriv k) u :=
  (consVecMassFDeriv (K := K) (d := d) k).hasFDerivAt

/-- Fréchet derivative of `consVecMomentum · k` on `ConservativeVec K d`. -/
def consVecMomentumFDeriv {K d : ℕ} (k : Fin K) :
    ConservativeVec K d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _))

theorem consVecMomentumFDeriv_def {K d : ℕ} (k : Fin K) :
    consVecMomentumFDeriv (K := K) (d := d) k = (ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _)) := rfl

@[simp, grind =] theorem consVecMomentumFDeriv_apply {K d : ℕ} (k : Fin K)
    (du : ConservativeVec K d) : consVecMomentumFDeriv k du = (du.2 k).2 := rfl

theorem hasFDerivAt_consVecMomentum {K d : ℕ} (u : ConservativeVec K d) (k : Fin K) :
    HasFDerivAt (fun x ↦ consVecMomentum x k) (consVecMomentumFDeriv k) u :=
  (consVecMomentumFDeriv (K := K) (d := d) k).hasFDerivAt

end NormedStateSpaces

/-! ### Mixture quantities and conservation properties -/

section MixtureQuantities

/-- Mixture density $\rho = \sum_{k=1}^K \alpha_k \rho_k$. -/
def mixtureDensity {K d : ℕ} (w : PrimitiveState K d) : ℝ := ∑ k, w.alpha k * w.rho k

theorem mixtureDensity_def {K d : ℕ} (w : PrimitiveState K d) :
    mixtureDensity w = ∑ k, w.alpha k * w.rho k := rfl

/-- Mixture momentum $\rho \mathbf{v} = \sum_{k=1}^K \alpha_k \rho_k \mathbf{v}_k$. -/
def mixtureMomentum {K d : ℕ} (w : PrimitiveState K d) : EuclideanSpace ℝ (Fin d) :=
  ∑ k, (w.alpha k * w.rho k) • w.vel k

theorem mixtureMomentum_def {K d : ℕ} (w : PrimitiveState K d) :
    mixtureMomentum w = ∑ k, (w.alpha k * w.rho k) • w.vel k := rfl

/-- Mixture velocity $\mathbf{v} = \rho^{-1} \sum_{k=1}^K \alpha_k \rho_k \mathbf{v}_k$. -/
def mixtureVelocity {K d : ℕ} (w : PrimitiveState K d) : EuclideanSpace ℝ (Fin d) :=
  (mixtureDensity w)⁻¹ • mixtureMomentum w

theorem mixtureVelocity_def {K d : ℕ} (w : PrimitiveState K d) :
    mixtureVelocity w = (mixtureDensity w)⁻¹ • mixtureMomentum w := rfl

/-- Mixture specific internal energy $e = \rho^{-1} \sum_{k=1}^K \alpha_k \rho_k e_k$. -/
def mixtureInternalEnergy {K d : ℕ} (w : PrimitiveState K d) (e : Fin K → ℝ) : ℝ :=
  (mixtureDensity w)⁻¹ * ∑ k, w.alpha k * w.rho k * e k

theorem mixtureInternalEnergy_def {K d : ℕ} (w : PrimitiveState K d) (e : Fin K → ℝ) :
    mixtureInternalEnergy w e = (mixtureDensity w)⁻¹ * ∑ k, w.alpha k * w.rho k * e k := rfl

/-- Mixture specific entropy $s = \rho^{-1} \sum_{k=1}^K \alpha_k \rho_k s_k$. -/
def mixtureEntropy {K d : ℕ} (w : PrimitiveState K d) (s : Fin K → ℝ) : ℝ :=
  (mixtureDensity w)⁻¹ * ∑ k, w.alpha k * w.rho k * s k

theorem mixtureEntropy_def {K d : ℕ} (w : PrimitiveState K d) (s : Fin K → ℝ) :
    mixtureEntropy w s = (mixtureDensity w)⁻¹ * ∑ k, w.alpha k * w.rho k * s k := rfl

/-- Mixture pressure $p = \sum_{k=1}^K \alpha_k p_k$. -/
def mixturePressure {K : ℕ} (α p : Fin K → ℝ) : ℝ := ∑ k, α k * p k

theorem mixturePressure_def {K : ℕ} (α p : Fin K → ℝ) : mixturePressure α p = ∑ k, α k * p k := rfl

theorem mixtureDensity_pos {K d : ℕ} (hK : 1 ≤ K) (w : PrimitiveState K d)
    (hα : IsSaturated w.alpha) (hρ : ∀ k, 0 < w.rho k) : 0 < mixtureDensity w :=
  Finset.sum_pos (fun k _ ↦ mul_pos (hα.2 k).1 (hρ k)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩

theorem mixtureDensity_eq_sum_cons_mass {K d : ℕ} (w : PrimitiveState K d) :
    mixtureDensity w = ∑ k, (primToCons w).mass k := rfl

theorem mixtureMomentum_eq_sum_cons_momentum {K d : ℕ} (w : PrimitiveState K d) :
    mixtureMomentum w = ∑ k, (primToCons w).momentum k := rfl

theorem mixtureDensity_smul_mixtureVelocity {K d : ℕ} (w : PrimitiveState K d)
    (hρ : mixtureDensity w ≠ 0) : mixtureDensity w • mixtureVelocity w = mixtureMomentum w := by
  rw [mixtureVelocity_def, smul_inv_smul₀ hρ]

theorem mixtureDensity_mul_mixtureInternalEnergy {K d : ℕ} (w : PrimitiveState K d)
    (e : Fin K → ℝ) (hρ : mixtureDensity w ≠ 0) :
    mixtureDensity w * mixtureInternalEnergy w e = ∑ k, w.alpha k * w.rho k * e k := by
  rw [mixtureInternalEnergy_def, mul_inv_cancel_left₀ hρ]

theorem mixtureDensity_mul_mixtureEntropy {K d : ℕ} (w : PrimitiveState K d)
    (s : Fin K → ℝ) (hρ : mixtureDensity w ≠ 0) :
    mixtureDensity w * mixtureEntropy w s = ∑ k, w.alpha k * w.rho k * s k := by
  rw [mixtureEntropy_def, mul_inv_cancel_left₀ hρ]

theorem mixturePressure_eq_const {K : ℕ} {α p : Fin K → ℝ} {p₀ : ℝ}
    (hα : ∑ k, α k = 1) (hp : ∀ k, p k = p₀) : mixturePressure α p = p₀ := by
  rw [mixturePressure_def]; simp_rw [hp, ← Finset.sum_mul, hα, one_mul]

theorem mixtureVelocity_eq_const {K d : ℕ} {w : PrimitiveState K d}
    {v₀ : EuclideanSpace ℝ (Fin d)} (hρ : mixtureDensity w ≠ 0) (hv : ∀ k, w.vel k = v₀) :
    mixtureVelocity w = v₀ := by
  rw [mixtureVelocity_def, mixtureMomentum_def]
  simp_rw [hv, ← Finset.sum_smul, ← mixtureDensity_def, inv_smul_smul₀ hρ]

end MixtureQuantities

/-! ### Interfacial pressure conservation equivalence -/

section InterfacialPressure

/-- Conservation constraint on the interfacial pressure matrix $(P_{k,l})$: every column sum
$\sum_{k \ne l} P_{k,l}$ for $l < K - 1$ equals the last column sum $\sum_{k < K - 1} P_{k, K-1}$.
-/
def InterfacialPressureBalanced {K : ℕ} (P : Fin K → Fin K → ℝ) : Prop :=
  ∀ l : Fin (K - 1),
    (∑ k ∈ Finset.univ.filter (· ≠ Fin.castLE (Nat.sub_le K 1) l),
      P k (Fin.castLE (Nat.sub_le K 1) l)) =
    ∑ k : Fin (K - 1), P (Fin.castLE (Nat.sub_le K 1) k)
      ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩

theorem interfacialPressureBalanced_def {K : ℕ} (P : Fin K → Fin K → ℝ) :
    InterfacialPressureBalanced P ↔ ∀ l : Fin (K - 1),
      (∑ k ∈ Finset.univ.filter (· ≠ Fin.castLE (Nat.sub_le K 1) l),
        P k (Fin.castLE (Nat.sub_le K 1) l)) =
      ∑ k : Fin (K - 1), P (Fin.castLE (Nat.sub_le K 1) k)
        ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩ := Iff.rfl

@[simp, grind =] theorem interfacialPressureBalanced_iff {K : ℕ} (P : Fin K → Fin K → ℝ) :
    InterfacialPressureBalanced P ↔ ∀ l : Fin (K - 1),
      (∑ k ∈ Finset.univ.filter (· ≠ Fin.castLE (Nat.sub_le K 1) l),
        P k (Fin.castLE (Nat.sub_le K 1) l)) =
      ∑ k : Fin (K - 1), P (Fin.castLE (Nat.sub_le K 1) k)
        ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩ := Iff.rfl

theorem interfacialPressureBalanced_succ_iff {N : ℕ} (P : Fin (N + 1) → Fin (N + 1) → ℝ) :
    InterfacialPressureBalanced P ↔
      ∀ l : Fin N, (∑ k ∈ Finset.univ.filter (· ≠ l.castSucc), P k l.castSucc) =
        ∑ k : Fin N, P k.castSucc (Fin.last N) := Iff.rfl

private theorem sum_filter_ne_last {N : ℕ} (f : Fin (N + 1) → ℝ) :
    (∑ k ∈ Finset.univ.filter (· ≠ Fin.last N), f k) = ∑ k : Fin N, f k.castSucc := by
  rw [Finset.sum_filter (· ≠ Fin.last N) f, Fin.sum_univ_castSucc]; simp

/-- Reduction of the summed non-conservative pressure gradient term using $\sum_l g_l = 0$. -/
theorem interfacialPressure_sum_eq {K : ℕ} (P : Fin K → Fin K → ℝ)
    {g : Fin K → ℝ} (hg : ∑ l, g l = 0) :
    (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * g l) =
      ∑ l : Fin (K - 1),
        ((∑ k ∈ Finset.univ.filter (· ≠ Fin.castLE (Nat.sub_le K 1) l),
            P k (Fin.castLE (Nat.sub_le K 1) l)) -
          ∑ k : Fin (K - 1), P (Fin.castLE (Nat.sub_le K 1) k)
            ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩) *
          g (Fin.castLE (Nat.sub_le K 1) l) := by
  rcases K with _ | N
  · simp
  · have hswap : (∑ k : Fin (N + 1), ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * g l) =
        ∑ l : Fin (N + 1), (∑ k ∈ Finset.univ.filter (· ≠ l), P k l) * g l := by
      have h1 : (∑ k : Fin (N + 1), ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * g l) =
          ∑ k : Fin (N + 1), ∑ l : Fin (N + 1), if l ≠ k then P k l * g l else 0 :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_filter (· ≠ k) (fun l ↦ P k l * g l)
      have h2 : (∑ l : Fin (N + 1), (∑ k ∈ Finset.univ.filter (· ≠ l), P k l) * g l) =
          ∑ l : Fin (N + 1), ∑ k : Fin (N + 1), if k ≠ l then P k l * g l else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_filter (· ≠ l) (fun k ↦ P k l), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
      rw [h1, h2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        by_cases hkl : k = l <;> simp [hkl, Ne.symm]
    rw [hswap, Fin.sum_univ_castSucc]
    have hglast : g (Fin.last N) = - ∑ l : Fin N, g l.castSucc := by
      rw [Fin.sum_univ_castSucc] at hg; linarith
    rw [sum_filter_ne_last (fun k ↦ P k (Fin.last N)), hglast]
    have hcast : ∀ l : Fin N, Fin.castLE (Nat.sub_le (N + 1) 1) l = l.castSucc := fun _ ↦ rfl
    have hlast : ∀ h : N + 1 - 1 < N + 1, (⟨N + 1 - 1, h⟩ : Fin (N + 1)) = Fin.last N :=
      fun _ ↦ rfl
    simp_rw [hcast, hlast, Finset.sum_filter, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_neg, sub_eq_add_neg]; congr 1

/-- Vector-valued version of `interfacialPressure_sum_eq` for spatial gradients
$\nabla \alpha_l \in \mathbb{R}^d$ summing to zero. -/
theorem interfacialPressure_smul_sum_eq {K d : ℕ} (P : Fin K → Fin K → ℝ)
    {g : Fin K → EuclideanSpace ℝ (Fin d)} (hg : ∑ l, g l = 0) :
    (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (· ≠ k), P k l • g l) =
      ∑ l : Fin (K - 1),
        ((∑ k ∈ Finset.univ.filter (· ≠ Fin.castLE (Nat.sub_le K 1) l),
            P k (Fin.castLE (Nat.sub_le K 1) l)) -
          ∑ k : Fin (K - 1), P (Fin.castLE (Nat.sub_le K 1) k)
            ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩) •
          g (Fin.castLE (Nat.sub_le K 1) l) := by
  ext i
  have hg_i : ∑ l : Fin K, g l i = 0 := by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hg
    simpa [WithLp.ofLp_sum, Finset.sum_apply] using h0
  simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    interfacialPressure_sum_eq P hg_i

/-- Equivalence between vanishing total interfacial pressure momentum contribution for all
zero-sum gradients and the column-balance predicate `InterfacialPressureBalanced`. -/
theorem interfacialPressure_sum_eq_zero_iff {K : ℕ} (P : Fin K → Fin K → ℝ) :
    (∀ g : Fin K → ℝ, ∑ l, g l = 0 →
      (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * g l) = 0) ↔
    InterfacialPressureBalanced P := by
  constructor
  · intro h l₀; rcases K with _ | N
    · exact Fin.elim0 l₀
    · let g : Fin (N + 1) → ℝ := Fin.snoc (fun l : Fin N ↦ if l = l₀ then (1 : ℝ) else 0) (-1)
      have hg : ∑ l : Fin (N + 1), g l = 0 := by rw [Fin.sum_univ_castSucc]; simp [g]
      have hzero := h g hg
      rw [interfacialPressure_sum_eq P hg] at hzero
      have hcast : ∀ l : Fin N, Fin.castLE (Nat.sub_le (N + 1) 1) l = l.castSucc := fun _ ↦ rfl
      have hlast : ∀ h : N + 1 - 1 < N + 1, (⟨N + 1 - 1, h⟩ : Fin (N + 1)) = Fin.last N :=
        fun _ ↦ rfl
      simp_rw [hcast, hlast] at hzero
      have hzero' : (∑ l : Fin N, if l = l₀ then
          (∑ k ∈ Finset.univ.filter (· ≠ l.castSucc), P k l.castSucc) -
            ∑ k : Fin N, P k.castSucc (Fin.last N) else 0) =
          ∑ l : Fin N, ((∑ k ∈ Finset.univ.filter (· ≠ l.castSucc), P k l.castSucc) -
            ∑ k : Fin N, P k.castSucc (Fin.last N)) * g l.castSucc := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [g, Fin.snoc_castSucc]; split_ifs with hl
        · rw [mul_one]
        · rw [mul_zero]
      rw [Finset.sum_ite_eq'] at hzero'
      simp only [Finset.mem_univ, ite_true] at hzero'
      exact sub_eq_zero.1 (hzero'.trans (by convert hzero))
  · intro hBal g hg
    rw [interfacialPressure_sum_eq P hg]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [sub_eq_zero.2 (hBal l), zero_mul]

end InterfacialPressure

/-! ### Section 2.2: Barotropic equation of state, sound speed, and Remark 2.1 -/

section BarotropicEosSection

/-- Fundamental derivative of gas dynamics
$\mathcal{G}(\rho) = 1 + \frac{\rho p''(\rho)}{2 p'(\rho)}$ associated to a barotropic pressure
law with first and second derivatives `p'` and `p''`. -/
def fundamentalDeriv (p' p'' : ℝ → ℝ) (ρ : ℝ) : ℝ := 1 + ρ / (2 * p' ρ) * p'' ρ

theorem fundamentalDeriv_def (p' p'' : ℝ → ℝ) (ρ : ℝ) :
    fundamentalDeriv p' p'' ρ = 1 + ρ / (2 * p' ρ) * p'' ρ := rfl

theorem hasDerivAt_mul_soundSpeed {p' p'' : ℝ → ℝ} {ρ : ℝ}
    (hp' : HasDerivAt p' (p'' ρ) ρ) (hp'_pos : 0 < p' ρ) :
    HasDerivAt (fun r ↦ r * ConservationLaw.soundSpeed p' r)
      (ConservationLaw.soundSpeed p' ρ * fundamentalDeriv p' p'' ρ) ρ := by
  have hc := hp'.sqrt hp'_pos.ne'
  refine ((hasDerivAt_id ρ).mul hc).congr_deriv ?_
  have hc_pos := ConservationLaw.soundSpeed_pos hp'_pos
  have hc_sq := ConservationLaw.sq_soundSpeed hp'_pos.le
  rw [fundamentalDeriv_def]; simp only [id_eq, one_mul]
  change ConservationLaw.soundSpeed p' ρ +
      ρ * (p'' ρ / (2 * ConservationLaw.soundSpeed p' ρ)) =
    ConservationLaw.soundSpeed p' ρ * (1 + ρ / (2 * p' ρ) * p'' ρ)
  field_simp [hc_pos.ne']; rw [hc_sq]; ring

/-- Relation $\mathcal{G}(\rho) = \frac{1}{c(\rho)} \frac{d}{d\rho}(\rho c(\rho))$ for a
barotropic fluid. -/
theorem fundamentalDeriv_eq_soundSpeed_deriv {p' p'' : ℝ → ℝ} {ρ : ℝ}
    (hp' : HasDerivAt p' (p'' ρ) ρ) (hp'_pos : 0 < p' ρ) :
    fundamentalDeriv p' p'' ρ = deriv (fun r ↦ r * ConservationLaw.soundSpeed p' r) ρ /
      ConservationLaw.soundSpeed p' ρ := by
  rw [(hasDerivAt_mul_soundSpeed hp' hp'_pos).deriv]
  field_simp [(ConservationLaw.soundSpeed_pos hp'_pos).ne']

theorem fundamentalDeriv_pos_iff {p' p'' : ℝ → ℝ} {ρ : ℝ} (hp'_pos : 0 < p' ρ) :
    0 < fundamentalDeriv p' p'' ρ ↔ 0 < ρ * p'' ρ + 2 * p' ρ := by
  rw [fundamentalDeriv_def, show 1 + ρ / (2 * p' ρ) * p'' ρ =
    (ρ * p'' ρ + 2 * p' ρ) / (2 * p' ρ) by field_simp [hp'_pos.ne']; ring]
  exact div_pos_iff_of_pos_right (by positivity)

/-- Barotropic equation of state $p = p(\rho)$ on $(0, \infty)$ together with its first and
second density derivatives, compatible barotropic internal energy $\bar{e}'(\rho) = p(\rho)/\rho^2$,
positive squared sound speed $p'(\rho) > 0$, and positive fundamental derivative
$\mathcal{G}(\rho) > 0$. -/
@[ext]
structure BarotropicEos where
  /-- Pressure law $p(\rho)$ as a function of mass density $\rho > 0$. -/
  pressure : ℝ → ℝ
  /-- First derivative $p'(\rho) = \bar{c}(\rho)^2$ on $(0, \infty)$. -/
  pressureDeriv : ℝ → ℝ
  /-- Second derivative $p''(\rho)$ on $(0, \infty)$. -/
  pressureSecondDeriv : ℝ → ℝ
  /-- Barotropic internal energy $\bar{e}(\rho)$ satisfying $\bar{e}'(\rho) = p(\rho) / \rho^2$. -/
  internalEnergy : ℝ → ℝ
  hasDerivAt_pressure : ∀ ρ > 0, HasDerivAt pressure (pressureDeriv ρ) ρ
  hasDerivAt_pressureDeriv : ∀ ρ > 0, HasDerivAt pressureDeriv (pressureSecondDeriv ρ) ρ
  hasDerivAt_internalEnergy : ∀ ρ > 0, HasDerivAt internalEnergy (pressure ρ / ρ ^ 2) ρ
  pressureDeriv_pos : ∀ ρ > 0, 0 < pressureDeriv ρ
  fundamentalDeriv_pos : ∀ ρ > 0, 0 < fundamentalDeriv pressureDeriv pressureSecondDeriv ρ

/-- Barotropic sound speed $\bar{c}(\rho) = \sqrt{p'(\rho)}$. -/
def BarotropicEos.soundSpeed (eos : BarotropicEos) (ρ : ℝ) : ℝ :=
  ConservationLaw.soundSpeed eos.pressureDeriv ρ

theorem BarotropicEos.soundSpeed_def (eos : BarotropicEos) (ρ : ℝ) :
    eos.soundSpeed ρ = ConservationLaw.soundSpeed eos.pressureDeriv ρ := rfl

theorem BarotropicEos.soundSpeed_pos (eos : BarotropicEos) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < eos.soundSpeed ρ := ConservationLaw.soundSpeed_pos (eos.pressureDeriv_pos ρ hρ)

theorem BarotropicEos.sq_soundSpeed (eos : BarotropicEos) {ρ : ℝ} (hρ : 0 < ρ) :
    eos.soundSpeed ρ ^ 2 = eos.pressureDeriv ρ :=
  ConservationLaw.sq_soundSpeed (eos.pressureDeriv_pos ρ hρ).le

/-- Pressure is strictly increasing with density on $(0, \infty)$. -/
theorem BarotropicEos.strictMonoOn_pressure (eos : BarotropicEos) :
    StrictMonoOn eos.pressure (Ioi 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun ρ hρ ↦ (eos.hasDerivAt_pressure ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ ↦ by rw [interior_Ioi] at hρ; exact (eos.hasDerivAt_pressure ρ hρ).hasDerivWithinAt)
    (fun ρ hρ ↦ by rw [interior_Ioi] at hρ; exact eos.pressureDeriv_pos ρ hρ)

/-- Pressure is strictly convex as a function of specific volume $\tau = \rho^{-1} > 0$. -/
theorem BarotropicEos.strictConvexOn_pressure_comp_inv (eos : BarotropicEos) :
    StrictConvexOn ℝ (Ioi 0) (fun τ ↦ eos.pressure τ⁻¹) :=
  ConservationLaw.strictConvexOn_comp_inv eos.hasDerivAt_pressure eos.hasDerivAt_pressureDeriv
    (fun ρ hρ ↦ (fundamentalDeriv_pos_iff (eos.pressureDeriv_pos ρ hρ)).1
      (eos.fundamentalDeriv_pos ρ hρ))

/-- Specific total energy $\bar{E}(\rho, \mathbf{v}) = \bar{e}(\rho) + \frac{1}{2}\|\mathbf{v}\|^2$.
-/
def BarotropicEos.totalEnergy (eos : BarotropicEos) {d : ℕ} (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ := eos.internalEnergy ρ + ‖v‖ ^ 2 / 2

theorem BarotropicEos.totalEnergy_def (eos : BarotropicEos) {d : ℕ} (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    eos.totalEnergy ρ v = eos.internalEnergy ρ + ‖v‖ ^ 2 / 2 := rfl

/-- Barotropic specific enthalpy $\bar{h}(\rho) = \bar{e}(\rho) + p(\rho) / \rho$. -/
def BarotropicEos.enthalpy (eos : BarotropicEos) (ρ : ℝ) : ℝ :=
  eos.internalEnergy ρ + eos.pressure ρ / ρ

theorem BarotropicEos.enthalpy_def (eos : BarotropicEos) (ρ : ℝ) :
    eos.enthalpy ρ = eos.internalEnergy ρ + eos.pressure ρ / ρ := rfl

/-- Derivative of barotropic specific enthalpy: $\bar{h}'(\rho) = \bar{c}(\rho)^2 / \rho$. -/
theorem BarotropicEos.hasDerivAt_enthalpy (eos : BarotropicEos) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt eos.enthalpy (eos.soundSpeed ρ ^ 2 / ρ) ρ := by
  have hp_div : HasDerivAt (fun r ↦ eos.pressure r / r)
      ((eos.pressureDeriv ρ * ρ - eos.pressure ρ * 1) / ρ ^ 2) ρ :=
    (eos.hasDerivAt_pressure ρ hρ).div (hasDerivAt_id ρ) hρ.ne'
  refine ((eos.hasDerivAt_internalEnergy ρ hρ).add hp_div).congr_deriv ?_
  rw [eos.sq_soundSpeed hρ]; field_simp [hρ.ne']; ring

end BarotropicEosSection

/-! ### Stiffened-gas parameters and relaxation source carrier -/

section MaterialAndSourceCarriers

/-- Constant material parameters for a stiffened gas equation of state together with its
reference saturation state $(T_{\mathrm{ref}}, p_{\mathrm{ref}}, \rho_{\mathrm{ref}})$. -/
@[ext]
structure StiffenedGasParams where
  /-- Specific heat capacity at constant volume $c_v > 0$. -/
  cv : ℝ
  /-- Ratio of specific heats $\gamma > 1$. -/
  gamma : ℝ
  /-- Stiffening (reference pressure shift) parameter $\pi \ge 0$. -/
  pi : ℝ
  /-- Reference internal energy offset $q$. -/
  q : ℝ
  /-- Reference temperature $T_{\mathrm{ref}} > 0$. -/
  Tref : ℝ
  /-- Reference saturation pressure $p_{\mathrm{ref}} > 0$. -/
  pref : ℝ
  /-- Reference saturation density $\rho_{\mathrm{ref}} > 0$. -/
  rhoref : ℝ
  cv_pos : 0 < cv
  one_lt_gamma : 1 < gamma
  pi_nonneg : 0 ≤ pi
  Tref_pos : 0 < Tref
  pref_pos : 0 < pref
  rhoref_pos : 0 < rhoref

theorem StiffenedGasParams.gamma_pos (sg : StiffenedGasParams) : 0 < sg.gamma :=
  zero_lt_one.trans sg.one_lt_gamma

theorem StiffenedGasParams.gamma_sub_one_pos (sg : StiffenedGasParams) : 0 < sg.gamma - 1 :=
  sub_pos.2 sg.one_lt_gamma

/-- Relaxation source terms
$(S_{\alpha, k}, S_{\alpha\rho, k}, \mathbf{S}_{\alpha\rho\mathbf{v}, k}, S_{\alpha\rho E, k})$
for a $K$-component mixture in $d$ spatial dimensions. -/
@[ext]
structure RelaxationSources (K d : ℕ) where
  /-- Volume-fraction relaxation source $S_{\alpha, k}$. -/
  sourceAlpha : Fin K → ℝ
  /-- Mass-transfer relaxation source $S_{\alpha\rho, k}$. -/
  sourceMass : Fin K → ℝ
  /-- Momentum relaxation source $\mathbf{S}_{\alpha\rho\mathbf{v}, k} \in \mathbb{R}^d$. -/
  sourceMomentum : Fin K → EuclideanSpace ℝ (Fin d)
  /-- Energy relaxation source $S_{\alpha\rho E, k}$. -/
  sourceEnergy : Fin K → ℝ

/-- Componentwise addition of relaxation source vectors. -/
instance instAddRelaxationSources {K d : ℕ} : Add (RelaxationSources K d) where
  add S₁ S₂ :=
    { sourceAlpha := fun k ↦ S₁.sourceAlpha k + S₂.sourceAlpha k
      sourceMass := fun k ↦ S₁.sourceMass k + S₂.sourceMass k
      sourceMomentum := fun k ↦ S₁.sourceMomentum k + S₂.sourceMomentum k
      sourceEnergy := fun k ↦ S₁.sourceEnergy k + S₂.sourceEnergy k }

/-- Conservation constraints on relaxation sources: volume-fraction, mass, momentum, and energy
sources each sum to zero across all $K$ components. -/
def IsConservativeSource {K d : ℕ} (S : RelaxationSources K d) : Prop :=
  (∑ k, S.sourceAlpha k = 0) ∧ (∑ k, S.sourceMass k = 0) ∧
  (∑ k, S.sourceMomentum k = 0) ∧ (∑ k, S.sourceEnergy k = 0)

theorem isConservativeSource_def {K d : ℕ} (S : RelaxationSources K d) :
    IsConservativeSource S ↔ (∑ k, S.sourceAlpha k = 0) ∧ (∑ k, S.sourceMass k = 0) ∧
      (∑ k, S.sourceMomentum k = 0) ∧ (∑ k, S.sourceEnergy k = 0) := Iff.rfl

@[simp, grind =] theorem isConservativeSource_iff {K d : ℕ} (S : RelaxationSources K d) :
    IsConservativeSource S ↔ (∑ k, S.sourceAlpha k = 0) ∧ (∑ k, S.sourceMass k = 0) ∧
      (∑ k, S.sourceMomentum k = 0) ∧ (∑ k, S.sourceEnergy k = 0) := Iff.rfl

/-- Sums of conservative relaxation sources remain conservative. -/
theorem isConservativeSource_add {K d : ℕ} {S₁ S₂ : RelaxationSources K d}
    (h₁ : IsConservativeSource S₁) (h₂ : IsConservativeSource S₂) :
    IsConservativeSource (S₁ + S₂) := by
  have ha : (∑ k, (S₁ + S₂).sourceAlpha k) = ∑ k, (S₁.sourceAlpha k + S₂.sourceAlpha k) := rfl
  have hm : (∑ k, (S₁ + S₂).sourceMass k) = ∑ k, (S₁.sourceMass k + S₂.sourceMass k) := rfl
  have hq : (∑ k, (S₁ + S₂).sourceMomentum k) =
      ∑ k, (S₁.sourceMomentum k + S₂.sourceMomentum k) := rfl
  have he : (∑ k, (S₁ + S₂).sourceEnergy k) = ∑ k, (S₁.sourceEnergy k + S₂.sourceEnergy k) := rfl
  rw [isConservativeSource_iff]
  exact ⟨by rw [ha, Finset.sum_add_distrib, h₁.1, h₂.1, add_zero],
    by rw [hm, Finset.sum_add_distrib, h₁.2.1, h₂.2.1, add_zero],
    by rw [hq, Finset.sum_add_distrib, h₁.2.2.1, h₂.2.2.1, add_zero],
    by rw [he, Finset.sum_add_distrib, h₁.2.2.2, h₂.2.2.2, add_zero]⟩

end MaterialAndSourceCarriers

end Papers.arxiv_2407_06919
