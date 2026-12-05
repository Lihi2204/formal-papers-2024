module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihao Xu, Wenjie Shang, Seongmin Kim,
   Alexandria Bobbitt, Eungkyu Lee, Tengfei Luo, "Quantum-Inspired Genetic Algorithm for
   Designing Planar Multilayer Photonic Structure", arXiv:2405.05982,
   https://arxiv.org/abs/2405.05982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Multilayer Photonic Encoding, Transfer Matrix Method, and Figure-of-Merit

Formalizes the photonic structure encoding, optical figure-of-merit (Eq. (S1)), and
transfer-matrix formalism of Xu–Shang–Kim–Bobbitt–Lee–Luo, *Quantum-Inspired Genetic Algorithm
for Designing Planar Multilayer Photonic Structure* (`arXiv:2405.05982`):

- **PML binary encoding & search space** (`paper.md:157–158, 168–169, 189`): bijection between
  `N`-layer stacks over the four candidate dielectrics (`SiO₂`, `Si₃N₄`, `TiO₂`, `Al₂O₃`) and
  `2N`-bit binary vectors (`00`, `01`, `10`, `11`), exact cardinality `4^N = 2^(2N)`, the
  `N = 6` exhaustive count `4^6 = 4,096`, and exact decoding of the reported optimal `N = 6`
  structure `[10 10 00 10 01 11]`.
- **Figure-of-Merit (FOM) and fitness** (Eq. (S1), `paper.md:35, 369–378`): ideal TRC
  transmission spectrum (`1` on `[400, 750]` nm, `0` outside), Lebesgue interval-integral FOM,
  non-negativity, vanishing at the ideal TRC (and characterization of `FOM = 0` a.e.), the
  physical upper bound `0 ≤ FOM ≤ 10` for `T ∈ [0, 1]`, and equivalence between minimizing FOM
  and maximizing fitness `f = -100 * FOM`.
- **Transfer Matrix Method (TMM)** (Supplementary Note 1, `paper.md:379`): system matrix as the
  ordered product of `2 × 2` layer matrices, determinant multiplicativity, Abeles characteristic
  matrix for lossless homogeneous dielectric layers, Poynting-flux conservation
  `Mᴴ * X * M = X` (using `PaperLib`'s `Matrix.pauliXFin ℂ`), and exact optical energy
  conservation `R + T = 1` implying `0 < T ≤ 1` and hence `0 ≤ FOM ≤ 10`.

## Main definitions

- `Material`, `PMLStructure`, `materialEquivBits`, `pmlEquivBinary`: candidate materials and
  `2N`-bit encoding of `N`-layer planar multilayer structures.
- `idealTransmission`, `transmittedIrradiance`, `figureOfMerit`, `fitnessFromFOM`: Eq. (S1)
  objective function and QGA fitness mapping.
- `tmmSystemMatrix`, `abelesLayerMatrix`, `IsFluxPreserving`, `tmmReflectance`,
  `tmmTransmittance`: `2 × 2` transfer-matrix formalism for stratified dielectric media.

## Main results

- `card_pmlStructure`, `card_pmlStructure_six`, `pmlEquivBinary_optimalPML6`: exact `4^N`
  combinatorial search space and `N = 6` optimal encoding.
- `figureOfMerit_nonneg`, `figureOfMerit_ideal`, `figureOfMerit_eq_zero_iff_ae`,
  `figureOfMerit_le_ten`, `fitnessFromFOM_le_iff`: analytic properties of Eq. (S1).
- `abelesLayerMatrix_isFluxPreserving`, `tmmSystemMatrix_isFluxPreserving`,
  `tmmReflectance_add_tmmTransmittance`, `tmmTransmittance_pos`, `tmmTransmittance_le_one`:
  lossless TMM energy conservation `R + T = 1` and physical transmittance bounds.
-/

public section

namespace Papers.arxiv_2405_05982

open Matrix MeasureTheory Set

/-! ### Candidate dielectric materials and `2N`-bit PML encoding -/

/-- The four candidate dielectric materials for each layer of the planar multilayer (PML)
transparent radiative cooler (`paper.md:157`). -/
inductive Material where
  /-- Silicon dioxide (`SiO₂`), binary label `00`. -/
  | sio2
  /-- Silicon nitride (`Si₃N₄`), binary label `01`. -/
  | si3n4
  /-- Titanium dioxide (`TiO₂`), binary label `10`. -/
  | tio2
  /-- Aluminum oxide (`Al₂O₃`), binary label `11`. -/
  | al2o3
  deriving DecidableEq, Repr

/-- Bijection encoding each candidate material as its 2-bit binary label
(`00 = SiO₂`, `01 = Si₃N₄`, `10 = TiO₂`, `11 = Al₂O₃`; `paper.md:157`). -/
def materialEquivBits : Material ≃ Bool × Bool where
  toFun
    | .sio2 => (false, false)
    | .si3n4 => (false, true)
    | .tio2 => (true, false)
    | .al2o3 => (true, true)
  invFun
    | (false, false) => .sio2
    | (false, true) => .si3n4
    | (true, false) => .tio2
    | (true, true) => .al2o3
  left_inv m := by cases m <;> rfl
  right_inv p := by rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl

/-- Canonical `Fintype` instance on `Material` induced by `materialEquivBits`. -/
instance instFintypeMaterial : Fintype Material :=
  Fintype.ofEquiv (Bool × Bool) materialEquivBits.symm

/-- There are exactly 4 candidate materials per layer. -/
theorem card_material : Fintype.card Material = 4 := by
  rw [Fintype.card_congr materialEquivBits]
  decide

/-- An `N`-layer planar multilayer (PML) photonic structure (`paper.md:157`). -/
abbrev PMLStructure (N : ℕ) := Fin N → Material

/-- Bijection between `N`-layer PML structures and `2N`-bit binary vectors via ordered
concatenation of the 2-bit material labels (`paper.md:157–158`). -/
def pmlEquivBinary (N : ℕ) : PMLStructure N ≃ (Fin (2 * N) → Bool) where
  toFun s i :=
    let layer : Fin N := ⟨i.val / 2, by omega⟩
    let bits := materialEquivBits (s layer)
    if i.val % 2 = 0 then bits.1 else bits.2
  invFun v k :=
    materialEquivBits.symm (v ⟨2 * k.val, by omega⟩, v ⟨2 * k.val + 1, by omega⟩)
  left_inv s := by
    funext k
    have h1 : (2 * k.val) / 2 = k.val := by omega
    have h2 : (2 * k.val + 1) / 2 = k.val := by omega
    have hm1 : (2 * k.val) % 2 = 0 := by omega
    have hm2 : (2 * k.val + 1) % 2 = 1 := by omega
    simp only [h1, h2, hm1, hm2, ↓reduceIte, one_ne_zero]
    exact materialEquivBits.left_inv (s k)
  right_inv v := by
    funext i
    simp only [Equiv.apply_symm_apply]
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte]
      congr 1
      apply Fin.ext
      change 2 * (i.val / 2) = i.val
      omega
    · simp only [h, ↓reduceIte]
      congr 1
      apply Fin.ext
      change 2 * (i.val / 2) + 1 = i.val
      omega

/-- Exhaustive search over an `N`-layer PML structure requires `4^N` evaluations
(`paper.md:189`). -/
theorem card_pmlStructure (N : ℕ) : Fintype.card (PMLStructure N) = 4 ^ N := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_material]

/-- The `4^N` PML search space has the same cardinality as the `2^(2N)` binary vectors. -/
theorem card_pmlStructure_eq_two_pow (N : ℕ) :
    Fintype.card (PMLStructure N) = 2 ^ (2 * N) := by
  rw [card_pmlStructure, pow_mul]
  norm_num

/-- For the `N = 6` benchmark, exhaustive search covers `4^6 = 4,096` structures
(`paper.md:168`). -/
theorem card_pmlStructure_six : Fintype.card (PMLStructure 6) = 4096 := by
  rw [card_pmlStructure]
  norm_num

/-- The optimal 6-layer TRC structure reported by exhaustive search (`paper.md:169`):
`[TiO₂, TiO₂, SiO₂, TiO₂, Si₃N₄, Al₂O₃]`. -/
def optimalPML6 : PMLStructure 6 :=
  ![.tio2, .tio2, .sio2, .tio2, .si3n4, .al2o3]

/-- Exact 12-bit binary encoding `[10 10 00 10 01 11]` of `optimalPML6` (`paper.md:169`). -/
theorem pmlEquivBinary_optimalPML6 :
    pmlEquivBinary 6 optimalPML6 =
      ![true, false, true, false, false, false, true, false, false, true, true, true] := by
  funext i
  fin_cases i <;> rfl

/-! ### Ideal TRC spectrum, Figure-of-Merit (Eq. S1), and QGA fitness -/

/-- Transmission efficiency of the ideal transparent radiative cooler: `1` in the visible range
`[400, 750]` nm and `0` in the UV (`< 400` nm) and IR (`> 750` nm) ranges
(Supplementary Note 1, `paper.md:377`). -/
noncomputable def idealTransmission (lam : ℝ) : ℝ :=
  if 400 ≤ lam ∧ lam ≤ 750 then 1 else 0

/-- Ideal TRC transmission equals `1` in the visible band `[400, 750]` nm. -/
theorem idealTransmission_visible {lam : ℝ} (hlo : 400 ≤ lam) (hhi : lam ≤ 750) :
    idealTransmission lam = 1 := by
  simp [idealTransmission, hlo, hhi]

/-- Ideal TRC transmission equals `0` in the UV band (`lam < 400` nm). -/
theorem idealTransmission_uv {lam : ℝ} (h : lam < 400) :
    idealTransmission lam = 0 := by
  have hnot : ¬(400 ≤ lam ∧ lam ≤ 750) := fun h' ↦ by linarith [h'.1]
  simp [idealTransmission, hnot]

/-- Ideal TRC transmission equals `0` in the IR band (`lam > 750` nm). -/
theorem idealTransmission_ir {lam : ℝ} (h : 750 < lam) :
    idealTransmission lam = 0 := by
  have hnot : ¬(400 ≤ lam ∧ lam ≤ 750) := fun h' ↦ by linarith [h'.2]
  simp [idealTransmission, hnot]

/-- Ideal TRC transmission satisfies `0 ≤ T_ideal(λ) ≤ 1` for all wavelengths `λ`. -/
theorem idealTransmission_mem_Icc (lam : ℝ) :
    0 ≤ idealTransmission lam ∧ idealTransmission lam ≤ 1 := by
  unfold idealTransmission
  split_ifs <;> norm_num

/-- Transmitted irradiance `Tl(λ) = S(λ) * T(λ)` (Supplementary Note 1, `paper.md:377`). -/
def transmittedIrradiance (S T : ℝ → ℝ) (lam : ℝ) : ℝ :=
  S lam * T lam

/-- Figure-of-Merit (FOM) of a TRC with transmission spectrum `T` under solar irradiance `S`
over wavelength interval `[λ₁, λ₂]` (Eq. (S1), `paper.md:374`):
`FOM = 10 * (∫ λ in λ₁..λ₂, (Tl(λ) - Tl_ideal(λ))²) / (∫ λ in λ₁..λ₂, S(λ)²)`. -/
noncomputable def figureOfMerit (S T : ℝ → ℝ) (lam₁ lam₂ : ℝ) : ℝ :=
  (10 * ∫ lam in lam₁..lam₂,
      (transmittedIrradiance S T lam - transmittedIrradiance S idealTransmission lam) ^ 2) /
    (∫ lam in lam₁..lam₂, S lam ^ 2)

/-- QGA fitness mapping `f = -100 * FOM` (`paper.md:35`). -/
def fitnessFromFOM (fom : ℝ) : ℝ :=
  -100 * fom

/-- Explicit linear formula for `fitnessFromFOM`. -/
theorem fitnessFromFOM_eq (fom : ℝ) : fitnessFromFOM fom = -100 * fom := by
  rfl

/-- Eq. (S1) is always non-negative on any non-degenerate wavelength interval `λ₁ ≤ λ₂`. -/
theorem figureOfMerit_nonneg (S T : ℝ → ℝ) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    0 ≤ figureOfMerit S T lam₁ lam₂ := by
  unfold figureOfMerit
  have hnum : 0 ≤ ∫ lam in lam₁..lam₂,
      (transmittedIrradiance S T lam - transmittedIrradiance S idealTransmission lam) ^ 2 :=
    intervalIntegral.integral_nonneg hlam fun _ _ ↦ sq_nonneg _
  have hden : 0 ≤ ∫ lam in lam₁..lam₂, S lam ^ 2 :=
    intervalIntegral.integral_nonneg hlam fun _ _ ↦ sq_nonneg _
  positivity

/-- The ideal TRC achieves `FOM = 0` (Supplementary Note 1, `paper.md:377`). -/
theorem figureOfMerit_ideal (S : ℝ → ℝ) (lam₁ lam₂ : ℝ) :
    figureOfMerit S idealTransmission lam₁ lam₂ = 0 := by
  simp [figureOfMerit]

/-- Under a non-trivial solar spectrum (`∫ S(λ)² dλ > 0`) and integrability, `FOM = 0` iff the
transmitted irradiance matches the ideal transmitted irradiance a.e. on `(λ₁, λ₂]`. -/
theorem figureOfMerit_eq_zero_iff_ae {S T : ℝ → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hden : 0 < ∫ lam in lam₁..lam₂, S lam ^ 2)
    (hint : IntervalIntegrable
      (fun lam ↦ (transmittedIrradiance S T lam -
        transmittedIrradiance S idealTransmission lam) ^ 2) volume lam₁ lam₂) :
    figureOfMerit S T lam₁ lam₂ = 0 ↔
      transmittedIrradiance S T =ᵐ[volume.restrict (Ioc lam₁ lam₂)]
        transmittedIrradiance S idealTransmission := by
  unfold figureOfMerit
  rw [div_eq_zero_iff]
  have hden_ne : (∫ lam in lam₁..lam₂, S lam ^ 2) ≠ 0 := ne_of_gt hden
  rw [or_iff_left hden_ne, mul_eq_zero, or_iff_right (by norm_num : (10 : ℝ) ≠ 0)]
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hlam
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  constructor
  · intro h
    filter_upwards [h] with lam hlam_eq
    have hsq : (transmittedIrradiance S T lam -
        transmittedIrradiance S idealTransmission lam) ^ 2 = 0 := hlam_eq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    filter_upwards [h] with lam hlam_eq
    change (transmittedIrradiance S T lam -
      transmittedIrradiance S idealTransmission lam) ^ 2 = 0
    rw [hlam_eq, sub_self, sq_eq_zero_iff]

/-- Physical upper bound: any passive transmittance spectrum `T(λ) ∈ [0, 1]` on `[λ₁, λ₂]`
satisfies `figureOfMerit S T λ₁ λ₂ ≤ 10`. -/
theorem figureOfMerit_le_ten {S T : ℝ → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hden : 0 < ∫ lam in lam₁..lam₂, S lam ^ 2)
    (hS : IntervalIntegrable (fun lam ↦ S lam ^ 2) volume lam₁ lam₂)
    (hdiff : IntervalIntegrable
      (fun lam ↦ (transmittedIrradiance S T lam -
        transmittedIrradiance S idealTransmission lam) ^ 2) volume lam₁ lam₂)
    (hT : ∀ lam ∈ Icc lam₁ lam₂, 0 ≤ T lam ∧ T lam ≤ 1) :
    figureOfMerit S T lam₁ lam₂ ≤ 10 := by
  unfold figureOfMerit
  rw [div_le_iff₀ hden]
  have hpt : ∀ lam ∈ Icc lam₁ lam₂,
      (transmittedIrradiance S T lam - transmittedIrradiance S idealTransmission lam) ^ 2 ≤
        S lam ^ 2 := by
    intro lam hmem
    have hTlam := hT lam hmem
    have hI := idealTransmission_mem_Icc lam
    have hsq : (T lam - idealTransmission lam) ^ 2 ≤ 1 := by
      have hlo : -1 ≤ T lam - idealTransmission lam := by linarith
      have hhi : T lam - idealTransmission lam ≤ 1 := by linarith
      nlinarith
    have hfac : (transmittedIrradiance S T lam -
        transmittedIrradiance S idealTransmission lam) ^ 2 =
        S lam ^ 2 * (T lam - idealTransmission lam) ^ 2 := by
      unfold transmittedIrradiance
      ring
    rw [hfac]
    nlinarith [sq_nonneg (S lam)]
  have hint_le :
      (∫ lam in lam₁..lam₂,
        (transmittedIrradiance S T lam - transmittedIrradiance S idealTransmission lam) ^ 2) ≤
      ∫ lam in lam₁..lam₂, S lam ^ 2 :=
    intervalIntegral.integral_mono_on hlam hdiff hS hpt
  linarith

/-- Maximizing QGA fitness `f = -100 * FOM` is strictly equivalent to minimizing `FOM`. -/
theorem fitnessFromFOM_le_iff (fom₁ fom₂ : ℝ) :
    fitnessFromFOM fom₁ ≤ fitnessFromFOM fom₂ ↔ fom₂ ≤ fom₁ := by
  unfold fitnessFromFOM
  constructor <;> intro h <;> linarith

/-- Strictly smaller FOM gives strictly higher QGA fitness. -/
theorem fitnessFromFOM_lt_iff (fom₁ fom₂ : ℝ) :
    fitnessFromFOM fom₁ < fitnessFromFOM fom₂ ↔ fom₂ < fom₁ := by
  unfold fitnessFromFOM
  constructor <;> intro h <;> linarith

/-- For any passive structure (`0 ≤ FOM ≤ 10`), the QGA fitness lies in `[-1000, 0]`. -/
theorem fitnessFromFOM_mem_Icc {fom : ℝ} (hlo : 0 ≤ fom) (hhi : fom ≤ 10) :
    -1000 ≤ fitnessFromFOM fom ∧ fitnessFromFOM fom ≤ 0 := by
  unfold fitnessFromFOM
  constructor <;> linarith

/-- Non-degenerate joint-hypothesis witness for `figureOfMerit` and `figureOfMerit_le_ten`:
for constant spectrum `S ≡ 1` and constant transmittance `T ≡ 1/2` over `[300, 1000]` nm,
`FOM = 5/2 ∈ (0, 10)` and `fitness = -250 < 0`. -/
theorem figureOfMerit_half_transmittance_witness :
    figureOfMerit (fun _ ↦ 1) (fun _ ↦ 1 / 2) 300 1000 = 5 / 2 ∧
    fitnessFromFOM (figureOfMerit (fun _ ↦ 1) (fun _ ↦ 1 / 2) 300 1000) = -250 := by
  have hsq_const : ∀ lam : ℝ,
      (transmittedIrradiance (fun _ ↦ 1) (fun _ ↦ 1 / 2) lam -
        transmittedIrradiance (fun _ ↦ 1) idealTransmission lam) ^ 2 = (1 / 4 : ℝ) := by
    intro lam
    unfold transmittedIrradiance idealTransmission
    split_ifs <;> norm_num
  have hnum : (∫ lam in (300 : ℝ)..1000,
      (transmittedIrradiance (fun _ ↦ 1) (fun _ ↦ 1 / 2) lam -
        transmittedIrradiance (fun _ ↦ 1) idealTransmission lam) ^ 2) = 700 * (1 / 4) := by
    simp_rw [hsq_const]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hden : (∫ lam in (300 : ℝ)..1000, (1 : ℝ) ^ 2) = 700 := by
    simp only [one_pow, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hfom : figureOfMerit (fun _ ↦ 1) (fun _ ↦ 1 / 2) 300 1000 = 5 / 2 := by
    unfold figureOfMerit
    rw [hnum, hden]
    norm_num
  refine ⟨hfom, ?_⟩
  rw [hfom]
  unfold fitnessFromFOM
  norm_num

/-! ### Transfer Matrix Method (TMM) and optical energy conservation (Supp. Note 1) -/

/-- The `2 × 2` system transfer matrix of a planar multilayer stack, defined as the ordered
matrix product of individual layer transfer matrices (Supplementary Note 1, `paper.md:379`). -/
def tmmSystemMatrix (layers : List (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  layers.prod

/-- The system matrix of an empty stack is the identity matrix. -/
@[simp]
theorem tmmSystemMatrix_nil : tmmSystemMatrix [] = 1 := by
  rfl

/-- Concatenating two multilayer substacks multiplies their system transfer matrices. -/
theorem tmmSystemMatrix_append (L₁ L₂ : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    tmmSystemMatrix (L₁ ++ L₂) = tmmSystemMatrix L₁ * tmmSystemMatrix L₂ := by
  exact List.prod_append

/-- Determinant of a multilayer system matrix equals the product of individual layer
determinants. -/
theorem det_tmmSystemMatrix (L : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    (tmmSystemMatrix L).det = (L.map Matrix.det).prod := by
  induction L with
  | nil => simp [tmmSystemMatrix]
  | cons M rest ih =>
    simp only [tmmSystemMatrix, List.prod_cons, Matrix.det_mul, List.map_cons]
    exact congrArg (M.det * ·) ih

/-- A stack of unimodular layers (`det M = 1`) has a unimodular system matrix. -/
theorem det_tmmSystemMatrix_eq_one {L : List (Matrix (Fin 2) (Fin 2) ℂ)}
    (hL : ∀ M ∈ L, M.det = 1) : (tmmSystemMatrix L).det = 1 := by
  rw [det_tmmSystemMatrix]
  exact List.prod_eq_one (by intro d hd; rcases List.mem_map.mp hd with ⟨M, hM, rfl⟩; exact hL M hM)

/-- Abeles characteristic matrix for a lossless homogeneous isotropic dielectric layer of real
refractive index `n` and optical phase thickness `δ` at normal incidence:
`[[cos δ, -(i/n) sin δ], [-i n sin δ, cos δ]]`. -/
noncomputable def abelesLayerMatrix (n δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (Real.cos δ : ℂ)
    | 0, 1 => -Complex.I * ((n : ℂ)⁻¹) * (Real.sin δ : ℂ)
    | 1, 0 => -Complex.I * (n : ℂ) * (Real.sin δ : ℂ)
    | 1, 1 => (Real.cos δ : ℂ)

/-- Every lossless dielectric layer with nonzero refractive index `n ≠ 0` has unimodular Abeles
characteristic matrix (`det = 1`). -/
theorem det_abelesLayerMatrix {n : ℝ} (hn : n ≠ 0) (δ : ℝ) :
    (abelesLayerMatrix n δ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [abelesLayerMatrix, Matrix.of_apply]
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hcs : ((Real.cos δ : ℂ) ^ 2 + (Real.sin δ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq δ
  have hmul : (n : ℂ)⁻¹ * (n : ℂ) = 1 := inv_mul_cancel₀ hnC
  calc
    (Real.cos δ : ℂ) * (Real.cos δ : ℂ) -
        (-Complex.I * (n : ℂ)⁻¹ * (Real.sin δ : ℂ)) * (-Complex.I * (n : ℂ) * (Real.sin δ : ℂ))
      = (Real.cos δ : ℂ) ^ 2 - (Complex.I ^ 2) * ((n : ℂ)⁻¹ * (n : ℂ)) * (Real.sin δ : ℂ) ^ 2 := by
        ring
    _ = (Real.cos δ : ℂ) ^ 2 + (Real.sin δ : ℂ) ^ 2 := by
        rw [Complex.I_sq, hmul]; ring
    _ = 1 := hcs

/-- Lossless Poynting-flux conservation symmetry for a `2 × 2` optical transfer matrix:
`Mᴴ * X * M = X`, where `X = Matrix.pauliXFin ℂ` (`PaperLib.LinearAlgebra.Matrix.Pauli`). -/
def IsFluxPreserving (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Mᴴ * Matrix.pauliXFin ℂ * M = Matrix.pauliXFin ℂ

/-- The identity matrix preserves optical energy flux. -/
theorem isFluxPreserving_one : IsFluxPreserving 1 := by
  simp [IsFluxPreserving]

/-- Products of flux-preserving transfer matrices are flux-preserving. -/
theorem isFluxPreserving_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : IsFluxPreserving M₁) (h₂ : IsFluxPreserving M₂) :
    IsFluxPreserving (M₁ * M₂) := by
  unfold IsFluxPreserving at *
  calc
    (M₁ * M₂)ᴴ * Matrix.pauliXFin ℂ * (M₁ * M₂)
      = M₂ᴴ * (M₁ᴴ * Matrix.pauliXFin ℂ * M₁) * M₂ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = M₂ᴴ * Matrix.pauliXFin ℂ * M₂ := by rw [h₁]
    _ = Matrix.pauliXFin ℂ := h₂

/-- Every lossless dielectric layer with `n ≠ 0` preserves optical energy flux. -/
theorem abelesLayerMatrix_isFluxPreserving {n : ℝ} (hn : n ≠ 0) (δ : ℝ) :
    IsFluxPreserving (abelesLayerMatrix n δ) := by
  unfold IsFluxPreserving
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hcs : ((Real.cos δ : ℂ) ^ 2 + (Real.sin δ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq δ
  have hmul : (n : ℂ)⁻¹ * (n : ℂ) = 1 := inv_mul_cancel₀ hnC
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.pauliXFin_apply, abelesLayerMatrix, Matrix.of_apply, Complex.star_def,
      map_mul, map_neg, map_inv₀, Complex.conj_I, Complex.conj_ofReal, mul_zero,
      add_zero, zero_add, mul_one, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq]
  · ring
  · linear_combination hcs - (Real.sin δ : ℂ) ^ 2 *
      ((n : ℂ)⁻¹ * (n : ℂ) * Complex.I_sq - hmul)
  · linear_combination hcs - (Real.sin δ : ℂ) ^ 2 *
      ((n : ℂ)⁻¹ * (n : ℂ) * Complex.I_sq - hmul)
  · ring

/-- The system transfer matrix of any lossless multilayer stack is flux-preserving. -/
theorem tmmSystemMatrix_isFluxPreserving {L : List (Matrix (Fin 2) (Fin 2) ℂ)}
    (hL : ∀ M ∈ L, IsFluxPreserving M) :
    IsFluxPreserving (tmmSystemMatrix L) := by
  induction L with
  | nil => exact isFluxPreserving_one
  | cons M rest ih =>
    simp only [tmmSystemMatrix, List.prod_cons]
    exact isFluxPreserving_mul (hL M List.mem_cons_self)
      (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

/-- Denominator `D = n₀ (m₀₀ + n_s m₀₁) + (m₁₀ + n_s m₁₁)` of the normal-incidence TMM
reflection and transmission coefficients between ambient index `n₀` and substrate index `n_s`. -/
def tmmDenom (n₀ n_s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (n₀ : ℂ) * (M 0 0 + (n_s : ℂ) * M 0 1) + (M 1 0 + (n_s : ℂ) * M 1 1)

/-- Numerator `N_r = n₀ (m₀₀ + n_s m₀₁) - (m₁₀ + n_s m₁₁)` of the normal-incidence TMM
reflection amplitude. -/
def tmmReflNum (n₀ n_s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (n₀ : ℂ) * (M 0 0 + (n_s : ℂ) * M 0 1) - (M 1 0 + (n_s : ℂ) * M 1 1)

/-- Normal-incidence optical reflectance `R = |N_r / D|²` of a multilayer transfer matrix `M`. -/
noncomputable def tmmReflectance (n₀ n_s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖tmmReflNum n₀ n_s M / tmmDenom n₀ n_s M‖ ^ 2

/-- Normal-incidence optical transmittance `T = (n_s / n₀) * |2 n₀ / D|² = 4 n₀ n_s / |D|²` of a
multilayer transfer matrix `M` (Supplementary Note 1). -/
noncomputable def tmmTransmittance (n₀ n_s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  4 * n₀ * n_s / ‖tmmDenom n₀ n_s M‖ ^ 2

private theorem flux_identity_norm_sq {n₀ n_s : ℝ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsFluxPreserving M) :
    ‖tmmDenom n₀ n_s M‖ ^ 2 - ‖tmmReflNum n₀ n_s M‖ ^ 2 = 4 * n₀ * n_s := by
  let a : ℂ := M 0 0 + (n_s : ℂ) * M 0 1
  let b : ℂ := M 1 0 + (n_s : ℂ) * M 1 1
  have hv : star a * b + star b * a = (2 * n_s : ℂ) := by
    have h00 := congrFun (congrFun hM 0) 0
    have h01 := congrFun (congrFun hM 0) 1
    have h10 := congrFun (congrFun hM 1) 0
    have h11 := congrFun (congrFun hM 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.pauliXFin_apply, mul_zero, add_zero, zero_add, mul_one,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, Complex.star_def] at h00 h01 h10 h11
    dsimp only [a, b]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    linear_combination h00 + (n_s : ℂ) * h01 + (n_s : ℂ) * h10 + (n_s : ℂ) ^ 2 * h11
  have hnorm_diff :
      ((‖tmmDenom n₀ n_s M‖ ^ 2 - ‖tmmReflNum n₀ n_s M‖ ^ 2 : ℝ) : ℂ) =
        (4 * n₀ * n_s : ℂ) := by
    have hsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = star z * z := by
      rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rw [hsq, hsq]
    have hD : tmmDenom n₀ n_s M = (n₀ : ℂ) * a + b := rfl
    have hN : tmmReflNum n₀ n_s M = (n₀ : ℂ) * a - b := rfl
    rw [hD, hN]
    simp only [star_add, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Complex.star_def] at hv
    linear_combination 2 * (n₀ : ℂ) * hv
  exact_mod_cast hnorm_diff

/-- For any lossless flux-preserving transfer matrix between positive-index media `n₀, n_s > 0`,
the TMM denominator is strictly nonzero. -/
theorem tmmDenom_ne_zero {n₀ n_s : ℝ} (hn₀ : 0 < n₀) (hn_s : 0 < n_s)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsFluxPreserving M) :
    tmmDenom n₀ n_s M ≠ 0 := by
  intro h0
  have h := flux_identity_norm_sq (n₀ := n₀) (n_s := n_s) hM
  rw [h0, norm_zero, zero_pow two_ne_zero] at h
  nlinarith [sq_nonneg ‖tmmReflNum n₀ n_s M‖]

/-- Optical energy conservation: for any lossless flux-preserving multilayer transfer matrix
between positive-index media `n₀, n_s > 0`, `R + T = 1`. -/
theorem tmmReflectance_add_tmmTransmittance {n₀ n_s : ℝ} (hn₀ : 0 < n₀) (hn_s : 0 < n_s)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsFluxPreserving M) :
    tmmReflectance n₀ n_s M + tmmTransmittance n₀ n_s M = 1 := by
  have hD : ‖tmmDenom n₀ n_s M‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (tmmDenom_ne_zero hn₀ hn_s hM))
  have hid := flux_identity_norm_sq (n₀ := n₀) (n_s := n_s) hM
  unfold tmmReflectance tmmTransmittance
  rw [norm_div, div_pow, ← add_div]
  rw [div_eq_one_iff_eq hD]
  linarith

/-- Any lossless multilayer stack between positive-index media has strictly positive
transmittance `0 < T`. -/
theorem tmmTransmittance_pos {n₀ n_s : ℝ} (hn₀ : 0 < n₀) (hn_s : 0 < n_s)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsFluxPreserving M) :
    0 < tmmTransmittance n₀ n_s M := by
  unfold tmmTransmittance
  have hD : 0 < ‖tmmDenom n₀ n_s M‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (tmmDenom_ne_zero hn₀ hn_s hM))
  positivity

/-- Any lossless multilayer stack between positive-index media has transmittance `T ≤ 1`. -/
theorem tmmTransmittance_le_one {n₀ n_s : ℝ} (hn₀ : 0 < n₀) (hn_s : 0 < n_s)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsFluxPreserving M) :
    tmmTransmittance n₀ n_s M ≤ 1 := by
  have hsum := tmmReflectance_add_tmmTransmittance hn₀ hn_s hM
  have hR : 0 ≤ tmmReflectance n₀ n_s M := sq_nonneg _
  linarith

/-- End-to-end TMM-to-FOM bound: if the transmittance spectrum `T(λ)` arises from a lossless
flux-preserving multilayer system matrix at every wavelength `λ ∈ [λ₁, λ₂]`, then Eq. (S1)
automatically satisfies `0 ≤ FOM ≤ 10`. -/
theorem figureOfMerit_tmm_bounds {S : ℝ → ℝ} {n₀ n_s : ℝ} (hn₀ : 0 < n₀) (hn_s : 0 < n_s)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ lam, IsFluxPreserving (M lam))
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hden : 0 < ∫ lam in lam₁..lam₂, S lam ^ 2)
    (hS : IntervalIntegrable (fun lam ↦ S lam ^ 2) volume lam₁ lam₂)
    (hdiff : IntervalIntegrable
      (fun lam ↦ (transmittedIrradiance S (fun x ↦ tmmTransmittance n₀ n_s (M x)) lam -
        transmittedIrradiance S idealTransmission lam) ^ 2) volume lam₁ lam₂) :
    0 ≤ figureOfMerit S (fun x ↦ tmmTransmittance n₀ n_s (M x)) lam₁ lam₂ ∧
    figureOfMerit S (fun x ↦ tmmTransmittance n₀ n_s (M x)) lam₁ lam₂ ≤ 10 :=
  ⟨figureOfMerit_nonneg S _ hlam,
    figureOfMerit_le_ten hlam hden hS hdiff fun lam _ ↦
      ⟨le_of_lt (tmmTransmittance_pos hn₀ hn_s (hM lam)),
        tmmTransmittance_le_one hn₀ hn_s (hM lam)⟩⟩

end Papers.arxiv_2405_05982
