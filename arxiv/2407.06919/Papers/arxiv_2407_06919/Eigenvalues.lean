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

public import Papers.arxiv_2407_06919.Model
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Block Transport Matrix and Eigenvalues of Barotropic Baer–Nunziato Models

Formalizes the normal-projected primitive-variable transport matrix and characteristic-polynomial
eigenvalue characterization of Section 3.1 of Hantke, Müller,
Sikstel, and Thein (`arXiv:2407.06919v1`) under standard Lean axioms.

## Main declarations

* `TransportIdx`, `PhaseWaveIdx`, `WaveIdx`, `card_transportIdx`, `card_waveIdx`,
  `phaseWaveEquiv`, `waveIdxEquiv`, `sum_transportIdx`: primitive-variable and wave index types.
* `phasicNormalVel`, `interfacialNormalVel`, `driftVel`, `acousticShift`,
  `acousticShift_ne_zero_iff`, `kappaZero`, `kappaPhase`, `betaCoeff`, `gammaCoeff`: normal
  velocities, drift velocities, acoustic shifts, and coupling coefficients.
* `phasicBlockB`, `couplingBlockA`, `transportMatrix`: block transport matrix $\mathbf{B}_n$ in
  primitive variables.
* `orthogonalTangentFrame`, `orthogonalTangentFrame_inner_normal`,
  `orthonormal_orthogonalTangentFrame`: orthonormal tangent frames orthogonal to a unit normal.
* `det_phasicBlockB_sub_scalar`, `det_transportMatrix_sub_scalar`,
  `det_transportMatrix_sub_scalar_eq_zero_iff'`, `det_transportMatrix_sub_scalar_eq_zero_iff`:
  characteristic polynomial and complete eigenvalue characterization (Theorem 3.1).

## Source correspondence

* , : `transportMatrix`, `phasicBlockB`,
  `couplingBlockA`.
* , , : `betaCoeff`, `gammaCoeff`,
  `driftVel`, `acousticShift`, `kappaZero`, `kappaPhase`.
* : `det_phasicBlockB_sub_scalar`, `det_transportMatrix_sub_scalar`,
  `det_transportMatrix_sub_scalar_eq_zero_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter Matrix Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Block transport matrix and auxiliary quantities -/

section BlockTransportMatrix

/-- Index type for primitive-variable components: $K - 1$ independent volume fractions followed by
$K$ phasic velocity-and-pressure blocks of size $d + 1$. -/
abbrev TransportIdx (K d : ℕ) := Fin (K - 1) ⊕ (Fin K × (Fin d ⊕ Unit))

/-- Index type for the $d + 1$ characteristic waves of a single phase: backward acoustic wave,
$d - 1$ tangential transport waves, and forward acoustic wave. -/
abbrev PhaseWaveIdx (d : ℕ) := Unit ⊕ Fin (d - 1) ⊕ Unit

/-- Index type for all characteristic waves of a $K$-component system in $d$ dimensions: $K - 1$
material waves and $K$ phasic wave families. -/
abbrev WaveIdx (K d : ℕ) := Fin (K - 1) ⊕ (Fin K × PhaseWaveIdx d)

/-- Cardinality of `TransportIdx K d` is $K(d + 2) - 1$ for $K \ge 1$. -/
theorem card_transportIdx {K d : ℕ} (hK : 1 ≤ K) :
    Fintype.card (TransportIdx K d) = K * (d + 2) - 1 := by
  have h1 : 1 ≤ K * (d + 2) := Nat.mul_pos hK (by omega)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  zify [hK, h1]; ring

/-- Cardinality of `WaveIdx K d` is $K(d + 2) - 1$ for $K \ge 1$ and $d \ge 1$. -/
theorem card_waveIdx {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d) :
    Fintype.card (WaveIdx K d) = K * (d + 2) - 1 := by
  have h1 : 1 ≤ K * (d + 2) := Nat.mul_pos hK (by omega)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  zify [hK, hd, h1]; ring

/-- Explicit equivalence between the $d + 1$ phasic wave indices and `Fin d ⊕ Unit` for
$d \ge 1$. -/
def phaseWaveEquiv {d : ℕ} (hd : 1 ≤ d) : PhaseWaveIdx d ≃ Fin d ⊕ Unit where
  toFun
    | Sum.inl () => Sum.inl ⟨0, hd⟩
    | Sum.inr (Sum.inl i) => Sum.inl ⟨i.val + 1, by omega⟩
    | Sum.inr (Sum.inr ()) => Sum.inr ()
  invFun
    | Sum.inl j =>
        if hj : j.val = 0 then Sum.inl () else Sum.inr (Sum.inl ⟨j.val - 1, by omega⟩)
    | Sum.inr () => Sum.inr (Sum.inr ())
  left_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl _) => by simp
    | Sum.inr (Sum.inr ()) => rfl
  right_inv
    | Sum.inl j => by
        by_cases hj : j.val = 0
        · simp [hj, Fin.ext_iff]
        · simp [hj, Fin.ext_iff]; omega
    | Sum.inr () => rfl

/-- Explicit equivalence between wave indices `WaveIdx K d` and primitive-variable indices
`TransportIdx K d` for $d \ge 1$. -/
def waveIdxEquiv {K d : ℕ} (hd : 1 ≤ d) : WaveIdx K d ≃ TransportIdx K d :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (phaseWaveEquiv hd))

/-- Decomposition of a finite sum over `TransportIdx K d` into volume-fraction, phasic velocity,
and phasic pressure contributions. -/
theorem sum_transportIdx {K d : ℕ} (f : TransportIdx K d → ℝ) :
    (∑ x : TransportIdx K d, f x) =
      (∑ l : Fin (K - 1), f (Sum.inl l)) +
        ∑ k : Fin K, ((∑ j : Fin d, f (Sum.inr (k, Sum.inl j))) +
          f (Sum.inr (k, Sum.inr ()))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]

/-- Normal component $v_n = \langle \mathbf{v}, \mathbf{n} \rangle$ of a phasic velocity vector. -/
def phasicNormalVel {d : ℕ} (v n : EuclideanSpace ℝ (Fin d)) : ℝ := inner ℝ v n

theorem phasicNormalVel_def {d : ℕ} (v n : EuclideanSpace ℝ (Fin d)) :
    phasicNormalVel v n = inner ℝ v n := by rfl

/-- Normal component $V_{I,n} = \langle \mathbf{V}_I, \mathbf{n} \rangle$ of the interfacial
velocity vector. -/
def interfacialNormalVel {d : ℕ} (VI n : EuclideanSpace ℝ (Fin d)) : ℝ := inner ℝ VI n

theorem interfacialNormalVel_def {d : ℕ} (VI n : EuclideanSpace ℝ (Fin d)) :
    interfacialNormalVel VI n = inner ℝ VI n := by rfl

/-- Relative drift velocity $\delta_k^n = v_{k,n} - V_{I,n}$ of a phase with respect to the
interface along $\mathbf{n}$. -/
def driftVel {d : ℕ} (v VI n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  phasicNormalVel v n - interfacialNormalVel VI n

theorem driftVel_def {d : ℕ} (v VI n : EuclideanSpace ℝ (Fin d)) :
    driftVel v VI n = phasicNormalVel v n - interfacialNormalVel VI n := by rfl

/-- Acoustic non-resonance quantity $\sigma_k = (\delta_k^n)^2 - c_k^2$. -/
def acousticShift {d : ℕ} (v VI n : EuclideanSpace ℝ (Fin d)) (c : ℝ) : ℝ :=
  driftVel v VI n ^ 2 - c ^ 2

theorem acousticShift_def {d : ℕ} (v VI n : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    acousticShift v VI n c = driftVel v VI n ^ 2 - c ^ 2 := by rfl

/-- Non-vanishing of `acousticShift` is equivalent to the non-resonance conditions
$V_{I,n} \neq v_{k,n} \pm c_k$. -/
theorem acousticShift_ne_zero_iff {d : ℕ} (v VI n : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    acousticShift v VI n c ≠ 0 ↔
      interfacialNormalVel VI n ≠ phasicNormalVel v n + c ∧
        interfacialNormalVel VI n ≠ phasicNormalVel v n - c := by
  rw [acousticShift_def, driftVel_def]
  have hfac : (phasicNormalVel v n - interfacialNormalVel VI n) ^ 2 - c ^ 2 =
      ((phasicNormalVel v n + c) - interfacialNormalVel VI n) *
        ((phasicNormalVel v n - c) - interfacialNormalVel VI n) := by ring
  rw [hfac, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero, ne_comm,
    ne_comm (a := phasicNormalVel v n - c)]

/-- Product scaling factor $\kappa_0 = \prod_{l=1}^K \alpha_l \sigma_l$ for the material-wave
eigenvectors. -/
def kappaZero {K : ℕ} (α σ : Fin K → ℝ) : ℝ := ∏ l, α l * σ l

theorem kappaZero_def {K : ℕ} (α σ : Fin K → ℝ) : kappaZero α σ = ∏ l, α l * σ l := by rfl

/-- `kappaZero` is nonzero whenever all volume fractions and acoustic shifts are nonzero. -/
theorem kappaZero_ne_zero {K : ℕ} {α σ : Fin K → ℝ}
    (hα : ∀ k, α k ≠ 0) (hσ : ∀ k, σ k ≠ 0) : kappaZero α σ ≠ 0 :=
  kappaZero_def α σ ▸ Finset.prod_ne_zero_iff.2 fun k _ ↦ mul_ne_zero (hα k) (hσ k)

/-- Partial product $\kappa_k = \prod_{l \neq k} \alpha_l \sigma_l$ omitting phase $k$. -/
def kappaPhase {K : ℕ} (α σ : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∏ l ∈ Finset.univ.filter (· ≠ k), α l * σ l

theorem kappaPhase_def {K : ℕ} (α σ : Fin K → ℝ) (k : Fin K) :
    kappaPhase α σ k = ∏ l ∈ Finset.univ.filter (· ≠ k), α l * σ l := by rfl

/-- Factorization identity $\alpha_k \sigma_k \kappa_k = \kappa_0$. -/
theorem mul_kappaPhase_eq_kappaZero {K : ℕ} (α σ : Fin K → ℝ) (k : Fin K) :
    α k * σ k * kappaPhase α σ k = kappaZero α σ := by
  rw [kappaZero_def, kappaPhase_def,
    ← Finset.mul_prod_erase Finset.univ (fun l ↦ α l * σ l) (Finset.mem_univ k)]
  congr 1; exact Finset.prod_congr (by ext l; simp [eq_comm]) fun _ _ ↦ rfl

/-- Quotient identity $\kappa_0 / (\alpha_k \sigma_k) = \kappa_k$ when $\alpha_k \neq 0$ and
$\sigma_k \neq 0$. -/
theorem kappaZero_div_eq_kappaPhase {K : ℕ} {α σ : Fin K → ℝ} (k : Fin K)
    (hα : α k ≠ 0) (hσ : σ k ≠ 0) : kappaZero α σ / (α k * σ k) = kappaPhase α σ k := by
  rw [← mul_kappaPhase_eq_kappaZero α σ k]
  exact mul_div_cancel_left₀ (kappaPhase α σ k) (mul_ne_zero hα hσ)

/-- Momentum-coupling coefficient
$\beta_{k,l} = \frac{1}{\alpha_k \rho_k}((P_{k,l} - p_k)(1 - \delta_{k,l}) -
(P_{k,K} - p_k)(1 - \delta_{k,K}))$ for phase $k$ and independent volume-fraction index $l$. -/
def betaCoeff {K : ℕ} (α ρ p : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k : Fin K) (l : Fin (K - 1)) : ℝ :=
  let lK : Fin K := Fin.castLE (Nat.sub_le K 1) l
  let lastK : Fin K := ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩
  ((if k = lK then 0 else P k lK - p k) -
    (if k = lastK then 0 else P k lastK - p k)) / (α k * ρ k)

theorem betaCoeff_def {K : ℕ} (α ρ p : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k : Fin K) (l : Fin (K - 1)) :
    betaCoeff α ρ p P k l =
      let lK : Fin K := Fin.castLE (Nat.sub_le K 1) l
      let lastK : Fin K := ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩
      ((if k = lK then 0 else P k lK - p k) -
        (if k = lastK then 0 else P k lastK - p k)) / (α k * ρ k) := by rfl

/-- Kronecker-delta expansion of `betaCoeff`. -/
theorem betaCoeff_eq_kronecker {K : ℕ} (α ρ p : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k : Fin K) (l : Fin (K - 1)) :
    let lK : Fin K := Fin.castLE (Nat.sub_le K 1) l
    let lastK : Fin K := ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩
    betaCoeff α ρ p P k l = (1 / (α k * ρ k)) *
      ((P k lK - p k) * (1 - if k = lK then 1 else 0) -
        (P k lastK - p k) * (1 - if k = lastK then 1 else 0)) := by
  rw [betaCoeff_def]; dsimp only; split_ifs <;> ring

/-- Pressure-coupling coefficient $\gamma_{k,l} = c_k^2 (\delta_{k,l} - \delta_{k,K})$ for phase $k$
and independent volume-fraction index $l$. -/
def gammaCoeff {K : ℕ} (c : Fin K → ℝ) (k : Fin K) (l : Fin (K - 1)) : ℝ :=
  let lK : Fin K := Fin.castLE (Nat.sub_le K 1) l
  let lastK : Fin K := ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩
  c k ^ 2 * ((if k = lK then 1 else 0) - (if k = lastK then 1 else 0))

theorem gammaCoeff_def {K : ℕ} (c : Fin K → ℝ) (k : Fin K) (l : Fin (K - 1)) :
    gammaCoeff c k l =
      let lK : Fin K := Fin.castLE (Nat.sub_le K 1) l
      let lastK : Fin K := ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_pred l.isLt).pos zero_lt_one⟩
      c k ^ 2 * ((if k = lK then 1 else 0) - (if k = lastK then 1 else 0)) := by rfl

/-- Relation between `gammaCoeff` and the Fréchet derivative `extendAlphaFDeriv` applied to the
$l$-th standard basis vector. -/
theorem gammaCoeff_eq_extendAlphaFDeriv {K : ℕ} (c : Fin K → ℝ) (k : Fin K) (l : Fin (K - 1)) :
    gammaCoeff c k l = c k ^ 2 * extendAlphaFDeriv k (fun m ↦ if m = l then 1 else 0) := by
  rw [gammaCoeff_def, extendAlphaFDeriv_apply]
  have hK : 1 ≤ K := (Nat.lt_of_lt_pred l.isLt).pos
  by_cases hk : k.val < K - 1
  · simp only [hk, ↓reduceDIte]
    have h1 : (if k = Fin.castLE (Nat.sub_le K 1) l then (1 : ℝ) else 0) =
        if (⟨k.val, hk⟩ : Fin (K - 1)) = l then 1 else 0 := by
      congr 1; exact propext ⟨fun h ↦ Fin.ext (by simp [h]), fun h ↦ Fin.ext (by simp [← h])⟩
    have h2 : k ≠ ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := fun h ↦ by
      have : k.val = K - 1 := congr_arg Fin.val h; omega
    simp [h1, h2]
  · have hk_val : k.val = K - 1 := by have := k.isLt; omega
    simp only [hk, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ]
    have h1 : k ≠ Fin.castLE (Nat.sub_le K 1) l := fun h ↦ by
      have : k.val = l.val := congr_arg Fin.val h; omega
    have h2 : k = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := Fin.ext hk_val
    simp only [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_left_iff.2 fun h ↦ absurd h2 h,
      ↓reduceIte]
    ring

/-- Single-phase normal-projected transport block $\mathbf{B}_{k,n} \in
\mathbb{R}^{(d+1)\times(d+1)}$ acting on $(\mathbf{v}_k, p_k)$. -/
def phasicBlockB {d : ℕ} (v n : EuclideanSpace ℝ (Fin d)) (ρ c : ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks (phasicNormalVel v n • 1) (Matrix.of fun i _ ↦ (1 / ρ) * n i)
    (Matrix.of fun _ j ↦ ρ * c ^ 2 * n j) (Matrix.of fun _ _ ↦ phasicNormalVel v n)

theorem phasicBlockB_def {d : ℕ} (v n : EuclideanSpace ℝ (Fin d)) (ρ c : ℝ) :
    phasicBlockB v n ρ c =
      Matrix.fromBlocks (phasicNormalVel v n • 1) (Matrix.of fun i _ ↦ (1 / ρ) * n i)
        (Matrix.of fun _ j ↦ ρ * c ^ 2 * n j) (Matrix.of fun _ _ ↦ phasicNormalVel v n) := by rfl

@[simp, grind =] theorem phasicBlockB_inl_inl {d : ℕ} (v n : EuclideanSpace ℝ (Fin d))
    (ρ c : ℝ) (i j : Fin d) :
    phasicBlockB v n ρ c (Sum.inl i) (Sum.inl j) =
      if i = j then phasicNormalVel v n else 0 := by
  rw [phasicBlockB_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =] theorem phasicBlockB_inl_inr {d : ℕ} (v n : EuclideanSpace ℝ (Fin d))
    (ρ c : ℝ) (i : Fin d) :
    phasicBlockB v n ρ c (Sum.inl i) (Sum.inr ()) = (1 / ρ) * n i := by rfl

@[simp, grind =] theorem phasicBlockB_inr_inl {d : ℕ} (v n : EuclideanSpace ℝ (Fin d))
    (ρ c : ℝ) (j : Fin d) :
    phasicBlockB v n ρ c (Sum.inr ()) (Sum.inl j) = ρ * c ^ 2 * n j := by rfl

@[simp, grind =] theorem phasicBlockB_inr_inr {d : ℕ} (v n : EuclideanSpace ℝ (Fin d))
    (ρ c : ℝ) : phasicBlockB v n ρ c (Sum.inr ()) (Sum.inr ()) = phasicNormalVel v n := by rfl

/-- Volume-fraction coupling block $\mathbf{A}_{k,n} \in \mathbb{R}^{(d+1)\times(K-1)}$ for
phase $k$ in the normal-projected primitive transport matrix. -/
def couplingBlockA {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) :
    Matrix (Fin d ⊕ Unit) (Fin (K - 1)) ℝ :=
  Matrix.of fun
    | Sum.inl i, l => n i * betaCoeff α ρ p P k l
    | Sum.inr (), l => (ρ k / α k) * driftVel (v k) VI n * gammaCoeff c k l

theorem couplingBlockA_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) :
    couplingBlockA n v VI α ρ p c P k = Matrix.of fun
      | Sum.inl i, l => n i * betaCoeff α ρ p P k l
      | Sum.inr (), l => (ρ k / α k) * driftVel (v k) VI n * gammaCoeff c k l := by rfl

@[simp, grind =] theorem couplingBlockA_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) (i : Fin d) (l : Fin (K - 1)) :
    couplingBlockA n v VI α ρ p c P k (Sum.inl i) l = n i * betaCoeff α ρ p P k l := by rfl

@[simp, grind =] theorem couplingBlockA_inr {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) (l : Fin (K - 1)) :
    couplingBlockA n v VI α ρ p c P k (Sum.inr ()) l =
      (ρ k / α k) * driftVel (v k) VI n * gammaCoeff c k l := by rfl

/-- Full normal-projected primitive transport matrix $\mathbf{B}_n$ of the $K$-component
homogeneous Baer–Nunziato system in $d$ spatial dimensions. -/
def transportMatrix {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) :
    Matrix (TransportIdx K d) (TransportIdx K d) ℝ :=
  Matrix.fromBlocks (interfacialNormalVel VI n • 1) 0
    (Matrix.of fun ⟨k, x⟩ l ↦ couplingBlockA n v VI α ρ p c P k x l)
    (Matrix.of fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ↦
      if k₁ = k₂ then phasicBlockB (v k₁) n (ρ k₁) (c k₁) x₁ x₂ else 0)

theorem transportMatrix_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) :
    transportMatrix n v VI α ρ p c P =
      Matrix.fromBlocks (interfacialNormalVel VI n • 1) 0
        (Matrix.of fun ⟨k, x⟩ l ↦ couplingBlockA n v VI α ρ p c P k x l)
        (Matrix.of fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ↦
          if k₁ = k₂ then phasicBlockB (v k₁) n (ρ k₁) (c k₁) x₁ x₂ else 0) := by rfl

@[simp, grind =] theorem transportMatrix_inl_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l₁ l₂ : Fin (K - 1)) :
    transportMatrix n v VI α ρ p c P (Sum.inl l₁) (Sum.inl l₂) =
      if l₁ = l₂ then interfacialNormalVel VI n else 0 := by
  rw [transportMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =] theorem transportMatrix_inl_inr {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (l : Fin (K - 1)) (kx : Fin K × (Fin d ⊕ Unit)) :
    transportMatrix n v VI α ρ p c P (Sum.inl l) (Sum.inr kx) = 0 := by rfl

@[simp, grind =] theorem transportMatrix_inr_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k : Fin K) (x : Fin d ⊕ Unit) (l : Fin (K - 1)) :
    transportMatrix n v VI α ρ p c P (Sum.inr ⟨k, x⟩) (Sum.inl l) =
      couplingBlockA n v VI α ρ p c P k x l := by rfl

@[simp, grind =] theorem transportMatrix_inr_inr {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k₁ k₂ : Fin K) (x₁ x₂ : Fin d ⊕ Unit) :
    transportMatrix n v VI α ρ p c P (Sum.inr ⟨k₁, x₁⟩) (Sum.inr ⟨k₂, x₂⟩) =
      if k₁ = k₂ then phasicBlockB (v k₁) n (ρ k₁) (c k₁) x₁ x₂ else 0 := by rfl

end BlockTransportMatrix

/-! ### Orthonormal tangent frames and characteristic polynomial -/

section EigenvaluesSection

/-- Existence of a unit normal vector in $\mathbb{R}^d$ implies $d \ge 1$. -/
theorem pos_of_unit_normal {d : ℕ} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    1 ≤ d := by
  by_contra h
  have hd0 : d = 0 := by omega
  subst hd0
  have hn0 : n = 0 := Subsingleton.elim _ _
  simp [hn0] at hn

/-- Orthonormal basis $\{\mathbf{t}_1, \ldots, \mathbf{t}_{d-1}\}$ of the orthogonal complement of
a unit normal vector $\mathbf{n} \in \mathbb{R}^d$. -/
def orthogonalTangentFrame {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    Fin (d - 1) → EuclideanSpace ℝ (Fin d) :=
  have hn_ne : n ≠ 0 := by intro h; simp [h] at hn
  have hd : 1 ≤ d := pos_of_unit_normal hn
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  fun i ↦ (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d - 1) hn_ne i).1

theorem orthogonalTangentFrame_def {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    orthogonalTangentFrame n hn =
      have hn_ne : n ≠ 0 := by intro h; simp [h] at hn
      have hd : 1 ≤ d := pos_of_unit_normal hn
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
        ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
      fun i ↦
        (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d - 1) hn_ne i).1 := by rfl

/-- Every vector in `orthogonalTangentFrame n hn` is orthogonal to `n`. -/
theorem orthogonalTangentFrame_inner_normal {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (hn : ‖n‖ = 1) (i : Fin (d - 1)) :
    inner ℝ (orthogonalTangentFrame n hn i) n = 0 := by
  have hn_ne : n ≠ 0 := by intro h; simp [h] at hn
  have hd : 1 ≤ d := pos_of_unit_normal hn
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  rw [orthogonalTangentFrame_def]
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self n)
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d - 1) hn_ne i).2

/-- The vectors in `orthogonalTangentFrame n hn` form an orthonormal family in $\mathbb{R}^d$. -/
theorem orthonormal_orthogonalTangentFrame {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (hn : ‖n‖ = 1) : Orthonormal ℝ (orthogonalTangentFrame n hn) := by
  have hn_ne : n ≠ 0 := by intro h; simp [h] at hn
  have hd : 1 ≤ d := pos_of_unit_normal hn
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  rw [orthogonalTangentFrame_def]
  exact orthonormal_iff_ite.2 fun i j ↦
    orthonormal_iff_ite.1
      (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d - 1) hn_ne).orthonormal i j

/-- Coordinate expansion of the real inner product on `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_eq_sum_euclidean {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = ∑ j : Fin d, x j * y j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Weighted sum of squared coordinates of a unit vector `n` equals the scalar weight `c`. -/
theorem sum_normal_sq {d : ℕ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (c : ℝ) : (∑ j : Fin d, c * n j * n j) = c := by
  have h1 : (∑ j : Fin d, c * n j * n j) = c * ∑ j : Fin d, n j * n j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, ← inner_eq_sum_euclidean, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

/-- Dot product of two scalar multiples of a unit vector `n` equals the product of the scalars. -/
theorem sum_normal_pair {d : ℕ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (a b : ℝ) : (∑ j : Fin d, (a * n j) * (b * n j)) = a * b := by
  have h1 : (∑ j : Fin d, (a * n j) * (b * n j)) = ∑ j : Fin d, (a * b) * n j * n j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_normal_sq hn]

/-- Coordinate sum of a tangent vector `t` orthogonal to `n` against a scalar multiple of `n`
vanishes. -/
theorem sum_tangent_normal {d : ℕ} {t n : EuclideanSpace ℝ (Fin d)}
    (ht : inner ℝ t n = 0) (c : ℝ) : (∑ j : Fin d, t j * (c * n j)) = 0 := by
  have h1 : (∑ j : Fin d, t j * (c * n j)) = c * ∑ j : Fin d, t j * n j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, ← inner_eq_sum_euclidean, ht, mul_zero]

/-- Phase-localized dot product of a single-phase normal vector with a phasic family of normal
vectors. -/
theorem sum_ite_phase_normal {K d : ℕ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (k : Fin K) (a : ℝ) (b : Fin K → ℝ) :
    (∑ m : Fin K, ∑ j : Fin d, (if m = k then a * n j else 0) * (b m * n j)) = a * b k := by
  have hterm : ∀ m : Fin K,
      (∑ j : Fin d, (if m = k then a * n j else 0) * (b m * n j)) =
      if m = k then a * b k else 0 := fun m ↦ by
    by_cases hm : m = k
    · subst hm; simp only [↓reduceIte]; exact sum_normal_pair hn a (b m)
    · simp [hm]
  simp_rw [hterm]; simp

/-- Phase-localized dot product of a tangent vector orthogonal to `n` with a phasic family of
normal vectors vanishes. -/
theorem sum_ite_phase_tangent {K d : ℕ} {t n : EuclideanSpace ℝ (Fin d)}
    (ht : inner ℝ t n = 0) (k : Fin K) (b : Fin K → ℝ) :
    (∑ m : Fin K, ∑ j : Fin d, (if m = k then t j else 0) * (b m * n j)) = 0 := by
  have hterm : ∀ m : Fin K, (∑ j : Fin d, (if m = k then t j else 0) * (b m * n j)) = 0 :=
    fun m ↦ by by_cases hm : m = k <;> simp [hm, sum_tangent_normal ht]
  simp_rw [hterm]; simp

private theorem det_two_by_two_unit (a b c d : ℝ) :
    (Matrix.of fun (x y : Unit ⊕ Unit) ↦ match x, y with
      | Sum.inl (), Sum.inl () => a | Sum.inl (), Sum.inr () => b
      | Sum.inr (), Sum.inl () => c | Sum.inr (), Sum.inr () => d).det = a * d - b * c := by
  let e : Unit ⊕ Unit ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i.val = 0 then Sum.inl () else Sum.inr ()
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]; simp [e]

/-- Characteristic polynomial of a single-phase transport block $\mathbf{B}_{k,n}$ for a unit
normal $\mathbf{n}$ and nonzero density $\rho$. -/
theorem det_phasicBlockB_sub_scalar {d : ℕ} (v n : EuclideanSpace ℝ (Fin d))
    (ρ c lam : ℝ) (hn : ‖n‖ = 1) (hρ : ρ ≠ 0) :
    (phasicBlockB v n ρ c - lam • (1 : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ)).det =
      (phasicNormalVel v n - lam) ^ (d - 1) * ((phasicNormalVel v n - lam) ^ 2 - c ^ 2) := by
  have hd : 1 ≤ d := pos_of_unit_normal hn
  let t := orthogonalTangentFrame n hn
  have ht_n := orthogonalTangentFrame_inner_normal n hn
  have ht_orth := orthonormal_orthogonalTangentFrame n hn
  let frame : Unit ⊕ Fin (d - 1) → EuclideanSpace ℝ (Fin d) := Sum.elim (fun _ ↦ n) t
  have hframe : Orthonormal ℝ frame := by
    rw [orthonormal_iff_ite]; rintro (_ | i) (_ | j)
    · simp [frame, hn]
    · simp only [frame, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]; exact ht_n j
    · simp only [frame, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]; exact ht_n i
    · simp only [frame, Sum.elim_inr, Sum.inr.injEq]; exact (orthonormal_iff_ite.1 ht_orth) i j
  let Q : Matrix (Fin d) (Unit ⊕ Fin (d - 1)) ℝ := Matrix.of fun j u ↦ frame u j
  have hQtQ : Qᵀ * Q = 1 := by
    ext u₁ u₂; rw [Matrix.mul_apply]
    simp only [Q, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← inner_eq_sum_euclidean]; exact (orthonormal_iff_ite.1 hframe) u₁ u₂
  let P : Matrix (Fin d ⊕ Unit) ((Unit ⊕ Fin (d - 1)) ⊕ Unit) ℝ := Matrix.fromBlocks Q 0 0 1
  have hcard : Fintype.card (Fin d) = Fintype.card (Unit ⊕ Fin (d - 1)) := by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_unit]; omega
  let e : (Fin d ⊕ Unit) ≃ ((Unit ⊕ Fin (d - 1)) ⊕ Unit) :=
    Equiv.sumCongr (Fintype.equivOfCardEq hcard) (Equiv.refl Unit)
  let P_sq : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ := P.submatrix id e
  have hP_sq : P_sqᵀ * P_sq = 1 := by
    ext x y
    have h1 : (Pᵀ * P) (e x) (e y) =
        (1 : Matrix ((Unit ⊕ Fin (d - 1)) ⊕ Unit) _ ℝ) (e x) (e y) := by
      simp [P, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hQtQ]
    simpa [P_sq, Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using h1
  set M := phasicBlockB v n ρ c - lam • (1 : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ)
  have hdet_M : M.det = (Pᵀ * M * P).det := by
    have hdet_P : P_sqᵀ.det * P_sq.det = 1 := by rw [← Matrix.det_mul, hP_sq, Matrix.det_one]
    have h1 : (P_sqᵀ * M * P_sq).det = M.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      calc P_sqᵀ.det * M.det * P_sq.det = M.det * (P_sqᵀ.det * P_sq.det) := by ring
        _ = M.det := by rw [hdet_P, mul_one]
    have h2 : (Pᵀ * M * P).submatrix e e = P_sqᵀ * M * P_sq := by
      ext x y
      simp only [P_sq, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
    rw [← h1, ← h2, Matrix.det_submatrix_equiv_self]
  set a := phasicNormalVel v n - lam
  let M₂ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := Matrix.of fun x y ↦ match x, y with
    | Sum.inl (), Sum.inl () => a | Sum.inl (), Sum.inr () => 1 / ρ
    | Sum.inr (), Sum.inl () => ρ * c ^ 2 | Sum.inr (), Sum.inr () => a
  let e₂ : ((Unit ⊕ Fin (d - 1)) ⊕ Unit) ≃ (Unit ⊕ Unit) ⊕ Fin (d - 1) :=
    { toFun := fun
        | Sum.inl (Sum.inl ()) => Sum.inl (Sum.inl ())
        | Sum.inl (Sum.inr i) => Sum.inr i
        | Sum.inr () => Sum.inl (Sum.inr ())
      invFun := fun
        | Sum.inl (Sum.inl ()) => Sum.inl (Sum.inl ())
        | Sum.inl (Sum.inr ()) => Sum.inr ()
        | Sum.inr i => Sum.inl (Sum.inr i)
      left_inv := by rintro ((_ | _) | _) <;> rfl
      right_inv := by rintro ((_ | _) | _) <;> rfl }
  have hPMP : Pᵀ * M * P = Matrix.fromBlocks (a • 1)
      (Matrix.of fun u _ ↦ match u with | Sum.inl () => 1 / ρ | Sum.inr _ => 0)
      (Matrix.of fun _ u ↦ match u with | Sum.inl () => ρ * c ^ 2 | Sum.inr _ => 0)
      (Matrix.of fun _ _ ↦ a) := by
    have hM_blocks : M = Matrix.fromBlocks (a • 1) (Matrix.of fun i _ ↦ (1 / ρ) * n i)
        (Matrix.of fun _ j ↦ ρ * c ^ 2 * n j) (Matrix.of fun _ _ ↦ a) := by
      ext x y; rcases x with i | u <;> rcases y with j | w
      · by_cases hij : i = j <;> simp [M, a, hij]
      · cases w; simp [M]
      · cases u; simp [M]
      · cases u; cases w; simp [M, a]
    rw [hM_blocks]
    simp only [P, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add]
    congr 1
    · simp [Matrix.mul_smul, Matrix.smul_mul, hQtQ]
    · ext u _
      simp only [Matrix.mul_apply, Q, Matrix.transpose_apply, Matrix.of_apply]
      rcases u with _ | i
      · have h1 : (∑ j : Fin d, frame (Sum.inl ()) j * ((1 / ρ) * n j)) =
            ∑ j : Fin d, (1 / ρ) * n j * n j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [frame]; ring
        rw [h1, sum_normal_sq hn]
      · simp only [frame, Sum.elim_inr]; exact sum_tangent_normal (ht_n i) (1 / ρ)
    · ext _ u
      simp only [Matrix.mul_apply, Q, Matrix.of_apply]
      rcases u with _ | j
      · simp only [frame, Sum.elim_inl]; exact sum_normal_sq hn (ρ * c ^ 2)
      · have h1 : (∑ i : Fin d, ρ * c ^ 2 * n i * frame (Sum.inr j) i) =
            ∑ i : Fin d, t j i * (ρ * c ^ 2 * n i) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [frame]; ring
        rw [h1, sum_tangent_normal (ht_n j)]
  have hconj : (Pᵀ * M * P).submatrix e₂.symm e₂.symm =
      Matrix.fromBlocks M₂ 0 0 (a • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)) := by
    ext x y; rcases x with (_ | _) | i <;> rcases y with (_ | _) | j
    · simp [e₂, hPMP, M₂]
    · simp [e₂, hPMP, M₂]
    · simp [e₂, hPMP]
    · simp [e₂, hPMP, M₂]
    · simp [e₂, hPMP, M₂]
    · simp [e₂, hPMP]
    · simp [e₂, hPMP]
    · simp [e₂, hPMP]
    · by_cases hij : i = j <;> simp [e₂, hPMP, hij]
  rw [hdet_M, ← Matrix.det_submatrix_equiv_self e₂.symm, hconj, Matrix.det_fromBlocks_zero₁₂,
    det_two_by_two_unit, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hmul : a * a - (1 / ρ) * (ρ * c ^ 2) = a ^ 2 - c ^ 2 := by field_simp [hρ]
  rw [hmul, mul_comm]

/-- Characteristic polynomial of the full block transport matrix $\mathbf{B}_n$ for a unit normal
$\mathbf{n}$ and nonzero phasic densities $\rho_k$. -/
theorem det_transportMatrix_sub_scalar {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (lam : ℝ)
    (hn : ‖n‖ = 1) (hρ : ∀ k, ρ k ≠ 0) :
    (transportMatrix n v VI α ρ p c P -
        lam • (1 : Matrix (TransportIdx K d) (TransportIdx K d) ℝ)).det =
      (interfacialNormalVel VI n - lam) ^ (K - 1) *
        ∏ k : Fin K, (phasicNormalVel (v k) n - lam) ^ (d - 1) *
          ((phasicNormalVel (v k) n - lam) ^ 2 - c k ^ 2) := by
  let B_sub : Fin K → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
    fun k ↦ phasicBlockB (v k) n (ρ k) (c k) - lam • 1
  let e_prod : Fin K × (Fin d ⊕ Unit) ≃ (Fin d ⊕ Unit) × Fin K := Equiv.prodComm _ _
  have hblocks : transportMatrix n v VI α ρ p c P -
      lam • (1 : Matrix (TransportIdx K d) (TransportIdx K d) ℝ) =
      Matrix.fromBlocks ((interfacialNormalVel VI n - lam) • 1) 0
        (Matrix.of fun ⟨k, x⟩ l ↦ couplingBlockA n v VI α ρ p c P k x l)
        ((Matrix.blockDiagonal B_sub).submatrix e_prod e_prod) := by
    ext x y; rcases x with l₁ | ⟨k₁, x₁⟩ <;> rcases y with l₂ | ⟨k₂, x₂⟩
    · by_cases hl : l₁ = l₂ <;> simp [hl]
    · simp
    · simp
    · by_cases hk : k₁ = k₂
      · subst hk; rcases x₁ with i₁ | u₁ <;> rcases x₂ with i₂ | u₂
        · by_cases hi : i₁ = i₂ <;> simp [B_sub, e_prod, hi]
        · cases u₂; simp [B_sub, e_prod]
        · cases u₁; simp [B_sub, e_prod]
        · cases u₁; cases u₂; simp [B_sub, e_prod]
      · simp [e_prod, Matrix.blockDiagonal_apply, hk]
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦
    det_phasicBlockB_sub_scalar (v k) n (ρ k) (c k) lam hn (hρ k)

/-- Characterization of the real eigenvalues of `transportMatrix` for arbitrary $K$ and unit normal
$\mathbf{n}$ with nonzero phasic densities. -/
theorem det_transportMatrix_sub_scalar_eq_zero_iff' {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (lam : ℝ)
    (hn : ‖n‖ = 1) (hρ : ∀ k, ρ k ≠ 0) :
    (transportMatrix n v VI α ρ p c P -
        lam • (1 : Matrix (TransportIdx K d) (TransportIdx K d) ℝ)).det = 0 ↔
      (2 ≤ K ∧ lam = interfacialNormalVel VI n) ∨
        ∃ k : Fin K, (2 ≤ d ∧ lam = phasicNormalVel (v k) n) ∨
          lam = phasicNormalVel (v k) n + c k ∨ lam = phasicNormalVel (v k) n - c k := by
  rw [det_transportMatrix_sub_scalar n v VI α ρ p c P lam hn hρ, mul_eq_zero,
    Finset.prod_eq_zero_iff]
  have hI : (interfacialNormalVel VI n - lam) ^ (K - 1) = 0 ↔
      2 ≤ K ∧ lam = interfacialNormalVel VI n := by
    by_cases hK : 2 ≤ K
    · have hne : K - 1 ≠ 0 := by omega
      rw [pow_eq_zero_iff hne, sub_eq_zero]; simp [hK, eq_comm]
    · have heq : K - 1 = 0 := by omega
      simp [hK, heq]
  have hph : ∀ k : Fin K,
      ((phasicNormalVel (v k) n - lam) ^ (d - 1) *
        ((phasicNormalVel (v k) n - lam) ^ 2 - c k ^ 2) = 0) ↔
      (2 ≤ d ∧ lam = phasicNormalVel (v k) n) ∨
        lam = phasicNormalVel (v k) n + c k ∨ lam = phasicNormalVel (v k) n - c k := by
    intro k; rw [mul_eq_zero]
    have ht : (phasicNormalVel (v k) n - lam) ^ (d - 1) = 0 ↔
        2 ≤ d ∧ lam = phasicNormalVel (v k) n := by
      by_cases hd2 : 2 ≤ d
      · have hne : d - 1 ≠ 0 := by omega
        rw [pow_eq_zero_iff hne, sub_eq_zero]; simp [hd2, eq_comm]
      · have heq : d - 1 = 0 := by omega
        simp [hd2, heq]
    have ha : (phasicNormalVel (v k) n - lam) ^ 2 - c k ^ 2 = 0 ↔
        lam = phasicNormalVel (v k) n + c k ∨ lam = phasicNormalVel (v k) n - c k := by
      have hfac : (phasicNormalVel (v k) n - lam) ^ 2 - c k ^ 2 =
          ((phasicNormalVel (v k) n - c k) - lam) *
            ((phasicNormalVel (v k) n + c k) - lam) := by
        ring
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm,
        eq_comm (a := phasicNormalVel (v k) n + c k), or_comm]
    rw [ht, ha]
  simp only [Finset.mem_univ, true_and, hI, hph]

/-- Complete eigenvalue characterization of `transportMatrix` for $K \ge 2$ components, unit normal
$\mathbf{n}$, and nonzero phasic densities: the real eigenvalues are $V_{I,n}$ (multiplicity
$K - 1$), $v_{k,n}$ (multiplicity $d - 1$ for $d \ge 2$), and $v_{k,n} \pm c_k$. -/
theorem det_transportMatrix_sub_scalar_eq_zero_iff {K d : ℕ} (hK : 2 ≤ K)
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (lam : ℝ)
    (hn : ‖n‖ = 1) (hρ : ∀ k, ρ k ≠ 0) :
    (transportMatrix n v VI α ρ p c P -
        lam • (1 : Matrix (TransportIdx K d) (TransportIdx K d) ℝ)).det = 0 ↔
      lam = interfacialNormalVel VI n ∨
        ∃ k : Fin K, (2 ≤ d ∧ lam = phasicNormalVel (v k) n) ∨
          lam = phasicNormalVel (v k) n + c k ∨ lam = phasicNormalVel (v k) n - c k := by
  rw [det_transportMatrix_sub_scalar_eq_zero_iff' n v VI α ρ p c P lam hn hρ]; simp [hK]

end EigenvaluesSection

end Papers.arxiv_2407_06919
