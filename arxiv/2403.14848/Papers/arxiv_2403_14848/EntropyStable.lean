module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, "Learning WENO
   for Entropy Stable Schemes to Solve Conservation Laws", arXiv:2403.14848,
   https://arxiv.org/abs/2403.14848, DOI: https://doi.org/10.1137/24m1697566. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Papers.arxiv_2403_14848.EulerKepec
public import Papers.arxiv_2403_14848.SpWeno

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Discrete TeCNO Entropy Stability and Scalar / 1D Euler Instantiations

Formalizes under standard Lean axioms the uniform 1D mesh, 2nd- and 4th-order entropy-conservative
fluxes, semi-discrete entropy conservation and decay, TeCNO entropy stability from the sign
property, and scalar (linear advection, Burgers) plus 1D compressible Euler KEPEC instantiations.

## Main declarations

- `Papers.«arxiv-2403.14848».meshSpacing`, `Papers.«arxiv-2403.14848».meshInterface`,
  `Papers.«arxiv-2403.14848».meshCellCenter`, `Papers.«arxiv-2403.14848».meshCellCenter_mem_Ioo`:
  uniform 1D cell spacing, interface coordinates, and cell centers.
- `Papers.«arxiv-2403.14848».twoPointEntropyFlux`, `Papers.«arxiv-2403.14848».ecFlux4`,
  `Papers.«arxiv-2403.14848».ecEntropyFlux4`,
  `Papers.«arxiv-2403.14848».ecFlux4_local_entropy_balance`,
  `Papers.«arxiv-2403.14848».semiDiscrete_ec2_entropy_eq`,
  `Papers.«arxiv-2403.14848».semiDiscrete_ec4_entropy_eq`,
  `Papers.«arxiv-2403.14848».semiDiscrete_periodic_total_entropy_deriv_eq_zero`: 2nd- and
  4th-order entropy-conservative fluxes and local/global semi-discrete conservation.
- `Papers.«arxiv-2403.14848».esFlux1`, `Papers.«arxiv-2403.14848».esEntropyFlux1`,
  `Papers.«arxiv-2403.14848».esFlux1_semiDiscrete_entropy_stable`,
  `Papers.«arxiv-2403.14848».tecnoFlux`, `Papers.«arxiv-2403.14848».tecnoEntropyFlux`,
  `Papers.«arxiv-2403.14848».tecno_semiDiscrete_entropy_stable`,
  `Papers.«arxiv-2403.14848».tecno4_semiDiscrete_entropy_stable`,
  `Papers.«arxiv-2403.14848».tecno_periodic_total_entropy_deriv_nonpos`: first-order matrix
  dissipation and high-order TeCNO entropy stability from the sign property.
- `Papers.«arxiv-2403.14848».linAdvFlux`, `Papers.«arxiv-2403.14848».linAdvECFlux`,
  `Papers.«arxiv-2403.14848».linAdv_ecFlux4_exact_deg4`,
  `Papers.«arxiv-2403.14848».scalarTecno4Flux`,
  `Papers.«arxiv-2403.14848».scalarTecno4_linAdv_entropy_stable`,
  `Papers.«arxiv-2403.14848».scalarTecno4_burgers_entropy_stable`,
  `Papers.«arxiv-2403.14848».euler1D_kepec_tecno4_roe_entropy_stable`,
  `Papers.«arxiv-2403.14848».euler1D_kepec_tecno4_rusanov_entropy_stable`,
  `Papers.«arxiv-2403.14848».modSod_ecFlux4_entropy_balance_witness`: scalar and 1D Euler KEPEC
  TeCNO4 instantiations.

## Source correspondence

Formalizes `arXiv:2403.14848`: `manuscript.tex` Section 2 (`\label{sec:fin_dif_schemes}`,
lines 59–61, `\eqref{semi_discrete}`, `\eqref{disc_ent_eq}`, `\eqref{ent_cons_condition}`,
`\eqref{4th_order_flux}`, `\eqref{ent_stable_flux}`, `\eqref{eqn:disc_ent_stab}`,
`\eqref{ent_stable_flux_scaled}`, `\label{lem:es_condition}`, `\eqref{sign_prop}`,
`\eqref{high_order_ent_stable_flux}`), Section 5.2 (`\eqref{eqn:scalar_tecno}`,
`\label{sec:linadv}`, `\label{sec:burgers}`), and Section 5.3 (`\label{sec:euler}`).
-/

@[expose] public section
open scoped Matrix
noncomputable section
namespace Papers.arxiv_2403_14848
open CompressibleEuler NumericalAnalysis.SummationByParts

/-! ### 1. Uniform 1D Mesh -/

/-- Uniform cell spacing $h = (b - a) / N$ on $[a, b]$. -/
def meshSpacing (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)
theorem meshSpacing_def : meshSpacing = fun a b (N : ℕ) ↦ (b - a) / (N : ℝ) := rfl
@[simp, grind =] theorem meshSpacing_apply (a b : ℝ) (N : ℕ) :
    meshSpacing a b N = (b - a) / (N : ℝ) := rfl
/-- Cell interface coordinate $x_{i+1/2} = a + i h$. -/
def meshInterface (a b : ℝ) (N : ℕ) (i : ℤ) : ℝ := a + (i : ℝ) * meshSpacing a b N
theorem meshInterface_def :
    meshInterface = fun a b (N : ℕ) (i : ℤ) ↦ a + (i : ℝ) * meshSpacing a b N := rfl
@[simp, grind =] theorem meshInterface_apply (a b : ℝ) (N : ℕ) (i : ℤ) :
    meshInterface a b N i = a + (i : ℝ) * meshSpacing a b N := rfl
/-- Cell center coordinate $x_i = (x_{i-1/2} + x_{i+1/2}) / 2$. -/
def meshCellCenter (a b : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  (meshInterface a b N (i - 1) + meshInterface a b N i) / 2
theorem meshCellCenter_def :
    meshCellCenter = fun a b N i ↦ (meshInterface a b N (i - 1) + meshInterface a b N i) / 2 := rfl
@[simp, grind =] theorem meshCellCenter_apply (a b : ℝ) (N : ℕ) (i : ℤ) :
    meshCellCenter a b N i = (meshInterface a b N (i - 1) + meshInterface a b N i) / 2 := rfl
theorem meshSpacing_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) : 0 < meshSpacing a b N := by
  rw [meshSpacing_apply]; exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
theorem meshInterface_zero (a b : ℝ) (N : ℕ) : meshInterface a b N 0 = a := by
  simp [meshInterface_apply]
theorem meshInterface_nat_end (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    meshInterface a b N (N : ℤ) = b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [meshInterface_apply, meshSpacing_apply, Int.cast_natCast, mul_div_cancel₀ _ hN0]; ring
theorem meshInterface_sub_prev (a b : ℝ) (N : ℕ) (i : ℤ) :
    meshInterface a b N i - meshInterface a b N (i - 1) = meshSpacing a b N := by
  simp only [meshInterface_apply, Int.cast_sub, Int.cast_one]; ring
theorem meshCellCenter_eq (a b : ℝ) (N : ℕ) (i : ℤ) :
    meshCellCenter a b N i = a + ((i : ℝ) - 1 / 2) * meshSpacing a b N := by
  simp only [meshCellCenter_apply, meshInterface_apply, Int.cast_sub, Int.cast_one]; ring
theorem meshCellCenter_succ_sub (a b : ℝ) (N : ℕ) (i : ℤ) :
    meshCellCenter a b N (i + 1) - meshCellCenter a b N i = meshSpacing a b N := by
  simp only [meshCellCenter_eq, Int.cast_add, Int.cast_one]; ring
theorem meshCellCenter_mem_Ioo {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (i : ℤ) :
    meshCellCenter a b N i ∈ Set.Ioo (meshInterface a b N (i - 1)) (meshInterface a b N i) := by
  have hh := meshSpacing_pos hab hN
  rw [Set.mem_Ioo, meshCellCenter_eq, meshInterface_apply, meshInterface_apply, Int.cast_sub,
    Int.cast_one]
  constructor <;> nlinarith

/-! ### 2. 2nd-Order and 4th-Order Entropy Conservative Fluxes and Semi-Discrete Balance -/

/-- Tadmor's consistent numerical entropy flux associated with a two-point flux `fEC`:
$\tilde{q}(u_L, u_R) = \frac{1}{2}(v(u_L) + v(u_R)) \cdot f^{\mathrm{EC}}(u_L, u_R) -
\frac{1}{2}(\Psi(u_L) + \Psi(u_R))$. -/
def twoPointEntropyFlux {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (q : (Fin d → ℝ) → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (uL uR : Fin d → ℝ) : ℝ :=
  ((2⁻¹ : ℝ) • (v uL + v uR)) ⬝ᵥ fEC uL uR - (fluxPotential f q v uL + fluxPotential f q v uR) / 2
theorem twoPointEntropyFlux_def {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (q : (Fin d → ℝ) → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) :
    twoPointEntropyFlux f q v fEC = fun uL uR ↦ ((2⁻¹ : ℝ) • (v uL + v uR)) ⬝ᵥ fEC uL uR -
      (fluxPotential f q v uL + fluxPotential f q v uR) / 2 := rfl
@[simp, grind =] theorem twoPointEntropyFlux_apply {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (q : (Fin d → ℝ) → ℝ) (v : (Fin d → ℝ) → (Fin d → ℝ))
    (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (uL uR : Fin d → ℝ) :
    twoPointEntropyFlux f q v fEC uL uR = ((2⁻¹ : ℝ) • (v uL + v uR)) ⬝ᵥ fEC uL uR -
      (fluxPotential f q v uL + fluxPotential f q v uR) / 2 := rfl
/-- Symmetry of `twoPointEntropyFlux` when `fEC` is symmetric on `Ω`. -/
theorem twoPointEntropyFlux_symm {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)} (hsym : IsSymmetricFlux Ω fEC)
    {uL uR : Fin d → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    twoPointEntropyFlux f q v fEC uL uR = twoPointEntropyFlux f q v fEC uR uL := by
  rw [twoPointEntropyFlux_apply, twoPointEntropyFlux_apply, hsym.apply huL huR, add_comm (v uL),
    add_comm (fluxPotential f q v uL)]
/-- Consistency $\tilde{q}(u, u) = q(u)$ when `fEC` is consistent with `f` on `Ω`. -/
theorem twoPointEntropyFlux_self {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)} (hcons : IsConsistentFlux Ω f fEC)
    {u : Fin d → ℝ} (hu : u ∈ Ω) : twoPointEntropyFlux f q v fEC u u = q u := by
  rw [twoPointEntropyFlux_apply, hcons.apply hu, ← two_smul ℝ (v u), smul_smul]
  norm_num [one_smul, add_self_div_two, fluxPotential_apply]
/-- Local 2nd-order EC balance across cell $i$. -/
theorem twoPointEntropyFlux_sub_eq_dotProduct {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f q v fEC) {uL uM uR : Fin d → ℝ}
    (huL : uL ∈ Ω) (huM : uM ∈ Ω) (huR : uR ∈ Ω) :
    v uM ⬝ᵥ (fEC uM uR - fEC uL uM) =
      twoPointEntropyFlux f q v fEC uM uR - twoPointEntropyFlux f q v fEC uL uM := by
  have h1 := hEC.tadmor_eq_right_sub_left huM huR
  have h2 := hEC.tadmor_eq_right_sub_left huL huM
  rw [sub_dotProduct] at h1 h2
  rw [dotProduct_sub, twoPointEntropyFlux_apply, twoPointEntropyFlux_apply, smul_dotProduct,
    smul_dotProduct, add_dotProduct, add_dotProduct, smul_eq_mul, smul_eq_mul]; linarith
/-- Fourth-order entropy-conservative numerical flux
$\tilde{f}^4_{i+1/2} = \frac{4}{3}\tilde{f}(u_i, u_{i+1}) -
\frac{1}{6}(\tilde{f}(u_{i-1}, u_{i+1}) + \tilde{f}(u_i, u_{i+2}))$. -/
def ecFlux4 {d : ℕ} (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (u : ℤ → Fin d → ℝ) (i : ℤ) : Fin d → ℝ :=
  (4 / 3 : ℝ) • fEC (u i) (u (i + 1)) -
    (1 / 6 : ℝ) • (fEC (u (i - 1)) (u (i + 1)) + fEC (u i) (u (i + 2)))
theorem ecFlux4_def {d : ℕ} (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) :
    ecFlux4 fEC = fun u i ↦ (4 / 3 : ℝ) • fEC (u i) (u (i + 1)) -
      (1 / 6 : ℝ) • (fEC (u (i - 1)) (u (i + 1)) + fEC (u i) (u (i + 2))) := rfl
@[simp, grind =] theorem ecFlux4_apply {d : ℕ} (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (u : ℤ → Fin d → ℝ) (i : ℤ) : ecFlux4 fEC u i = (4 / 3 : ℝ) • fEC (u i) (u (i + 1)) -
      (1 / 6 : ℝ) • (fEC (u (i - 1)) (u (i + 1)) + fEC (u i) (u (i + 2))) := rfl
/-- Matching 4th-order consistent numerical entropy flux $\tilde{q}^4_{i+1/2}$. -/
def ecEntropyFlux4 {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (q : (Fin d → ℝ) → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (u : ℤ → Fin d → ℝ) (i : ℤ) : ℝ :=
  (4 / 3 : ℝ) * twoPointEntropyFlux f q v fEC (u i) (u (i + 1)) -
    (1 / 6 : ℝ) * (twoPointEntropyFlux f q v fEC (u (i - 1)) (u (i + 1)) +
      twoPointEntropyFlux f q v fEC (u i) (u (i + 2)))
theorem ecEntropyFlux4_def {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (q : (Fin d → ℝ) → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) :
    ecEntropyFlux4 f q v fEC = fun u i ↦ (4 / 3 : ℝ) * twoPointEntropyFlux f q v fEC (u i)
      (u (i + 1)) - (1 / 6 : ℝ) * (twoPointEntropyFlux f q v fEC (u (i - 1)) (u (i + 1)) +
        twoPointEntropyFlux f q v fEC (u i) (u (i + 2))) := rfl
@[simp, grind =] theorem ecEntropyFlux4_apply {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (q : (Fin d → ℝ) → ℝ) (v : (Fin d → ℝ) → (Fin d → ℝ))
    (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (u : ℤ → Fin d → ℝ) (i : ℤ) :
    ecEntropyFlux4 f q v fEC u i = (4 / 3 : ℝ) * twoPointEntropyFlux f q v fEC (u i) (u (i + 1)) -
      (1 / 6 : ℝ) * (twoPointEntropyFlux f q v fEC (u (i - 1)) (u (i + 1)) +
        twoPointEntropyFlux f q v fEC (u i) (u (i + 2))) := rfl
/-- Consistency of `ecFlux4` on a constant grid state `u0 ∈ Ω`. -/
theorem ecFlux4_const {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hcons : IsConsistentFlux Ω f fEC) {u0 : Fin d → ℝ} (hu0 : u0 ∈ Ω) (i : ℤ) :
    ecFlux4 fEC (fun _ ↦ u0) i = f u0 := by
  rw [ecFlux4_apply, hcons.apply hu0]; ext k; simp [smul_eq_mul]; ring
/-- Consistency of `ecEntropyFlux4` on a constant grid state `u0 ∈ Ω`. -/
theorem ecEntropyFlux4_const {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hcons : IsConsistentFlux Ω f fEC) {u0 : Fin d → ℝ} (hu0 : u0 ∈ Ω) (i : ℤ) :
    ecEntropyFlux4 f q v fEC (fun _ ↦ u0) i = q u0 := by
  rw [ecEntropyFlux4_apply, twoPointEntropyFlux_self hcons hu0]; ring
/-- Cancellation of cross-cell terms $f^{\mathrm{EC}}(u_{i-1}, u_{i+1})$ in flux differences. -/
theorem ecFlux4_sub_pred_eq {d : ℕ} (fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (u : ℤ → Fin d → ℝ) (i : ℤ) :
    ecFlux4 fEC u i - ecFlux4 fEC u (i - 1) =
      (4 / 3 : ℝ) • (fEC (u i) (u (i + 1)) - fEC (u (i - 1)) (u i)) -
        (1 / 6 : ℝ) • (fEC (u i) (u (i + 2)) - fEC (u (i - 2)) (u i)) := by
  have hi1 : i - 1 + 1 = i := by ring
  have hi2 : i - 1 + 2 = i + 1 := by ring
  have hi3 : i - 1 - 1 = i - 2 := by ring
  ext k; simp only [ecFlux4_apply, hi1, hi2, hi3, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring
/-- Local 4th-order EC balance across cell $i$. -/
theorem ecFlux4_local_entropy_balance {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f q v fEC) {u : ℤ → Fin d → ℝ} {i : ℤ}
    (hm2 : u (i - 2) ∈ Ω) (hm1 : u (i - 1) ∈ Ω) (h0 : u i ∈ Ω)
    (hp1 : u (i + 1) ∈ Ω) (hp2 : u (i + 2) ∈ Ω) :
    v (u i) ⬝ᵥ (ecFlux4 fEC u i - ecFlux4 fEC u (i - 1)) =
      ecEntropyFlux4 f q v fEC u i - ecEntropyFlux4 f q v fEC u (i - 1) := by
  have hi1 : i - 1 + 1 = i := by ring
  have hi2 : i - 1 + 2 = i + 1 := by ring
  have hi3 : i - 1 - 1 = i - 2 := by ring
  have hb1 := twoPointEntropyFlux_sub_eq_dotProduct hEC hm1 h0 hp1
  have hb2 := twoPointEntropyFlux_sub_eq_dotProduct hEC hm2 h0 hp2
  rw [ecFlux4_sub_pred_eq, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, hb1, hb2, ecEntropyFlux4_apply, ecEntropyFlux4_apply, hi1, hi2, hi3]; ring
/-- Generic semi-discrete entropy balance $\frac{d}{dt}\eta(u_i) + h^{-1}(q_{i+1/2}-q_{i-1/2})=0$
from the chain rule and local algebraic flux balance. -/
theorem semiDiscrete_entropy_eq_of_balance {d : ℕ} {u : ℤ → ℝ → Fin d → ℝ} {i : ℤ} {t h : ℝ}
    {dη : ℝ} {η : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fNum : ℤ → Fin d → ℝ} {qNum : ℤ → ℝ}
    (hu : HasDerivAt (u i) (-(h⁻¹ • (fNum i - fNum (i - 1)))) t)
    (hη : DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hbal : v (u i t) ⬝ᵥ (fNum i - fNum (i - 1)) = qNum i - qNum (i - 1))
    (hdη : dη = -(h⁻¹ * (qNum i - qNum (i - 1)))) :
    HasDerivAt (fun τ ↦ η (u i τ)) dη t ∧ dη + h⁻¹ * (qNum i - qNum (i - 1)) = 0 := by
  have hd := hasDerivAt_comp_of_gradient hu hη hgrad
  rw [dotProduct_neg, dotProduct_smul, smul_eq_mul, hbal, ← hdη] at hd; exact ⟨hd, by linarith⟩
/-- Semi-discrete 2nd-order local entropy conservation for any two-point EC flux `fEC`. -/
theorem semiDiscrete_ec2_entropy_eq {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ}
    {η : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f q v fEC) {u : ℤ → ℝ → Fin d → ℝ} {i : ℤ} {t h : ℝ}
    (hode : HasDerivAt (u i) (-(h⁻¹ • (fEC (u i t) (u (i + 1) t) -
      fEC (u (i - 1) t) (u i t)))) t) (hη : DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hm1 : u (i - 1) t ∈ Ω) (h0 : u i t ∈ Ω) (hp1 : u (i + 1) t ∈ Ω) :
    let q2 : ℤ → ℝ := fun j ↦ twoPointEntropyFlux f q v fEC (u j t) (u (j + 1) t)
    HasDerivAt (fun τ ↦ η (u i τ)) (-(h⁻¹ * (q2 i - q2 (i - 1)))) t ∧
      -(h⁻¹ * (q2 i - q2 (i - 1))) + h⁻¹ * (q2 i - q2 (i - 1)) = 0 := by
  intro q2; have hi1 : i - 1 + 1 = i := by ring
  let f2 : ℤ → Fin d → ℝ := fun j ↦ fEC (u j t) (u (j + 1) t)
  have hode' : HasDerivAt (u i) (-(h⁻¹ • (f2 i - f2 (i - 1)))) t := by
    simpa only [f2, hi1] using hode
  exact semiDiscrete_entropy_eq_of_balance hode' hη hgrad
    (by simpa only [f2, q2, hi1] using twoPointEntropyFlux_sub_eq_dotProduct hEC hm1 h0 hp1) rfl
/-- Semi-discrete 4th-order local entropy conservation for `ecFlux4 fEC`. -/
theorem semiDiscrete_ec4_entropy_eq {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ}
    {η : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f q v fEC) {u : ℤ → ℝ → Fin d → ℝ} {i : ℤ} {t h : ℝ}
    (hode : HasDerivAt (u i)
      (-(h⁻¹ • (ecFlux4 fEC (fun j ↦ u j t) i - ecFlux4 fEC (fun j ↦ u j t) (i - 1)))) t)
    (hη : DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hm2 : u (i - 2) t ∈ Ω) (hm1 : u (i - 1) t ∈ Ω) (h0 : u i t ∈ Ω)
    (hp1 : u (i + 1) t ∈ Ω) (hp2 : u (i + 2) t ∈ Ω) :
    let q4 : ℤ → ℝ := fun j ↦ ecEntropyFlux4 f q v fEC (fun k ↦ u k t) j
    HasDerivAt (fun τ ↦ η (u i τ)) (-(h⁻¹ * (q4 i - q4 (i - 1)))) t ∧
      -(h⁻¹ * (q4 i - q4 (i - 1))) + h⁻¹ * (q4 i - q4 (i - 1)) = 0 := by
  intro q4; let u0 : ℤ → Fin d → ℝ := fun j ↦ u j t
  exact semiDiscrete_entropy_eq_of_balance hode hη hgrad
    (ecFlux4_local_entropy_balance (u := u0) hEC hm2 hm1 h0 hp1 hp2) rfl
/-- Global periodic semi-discrete entropy conservation: $\frac{d}{dt}\sum_{i=1}^N \eta(u_i) = 0$. -/
theorem semiDiscrete_periodic_total_entropy_deriv_eq_zero {d : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {u : ℤ → ℝ → Fin d → ℝ} {η : (Fin d → ℝ) → ℝ} {t h : ℝ} {qNum : ℤ → ℝ}
    (hloc : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      HasDerivAt (fun τ ↦ η (u i τ)) (-(h⁻¹ * (qNum i - qNum (i - 1)))) t)
    (hper : qNum (N : ℤ) = qNum 0) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), η (u i τ)) 0 t := by
  have hsum := HasDerivAt.fun_sum hloc
  have htel : (∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), -(h⁻¹ * (qNum i - qNum (i - 1)))) = 0 := by
    simp_rw [← neg_mul, ← Finset.mul_sum]
    rw [spWeno_sum_Icc_sub_pred qNum (by omega), show (1 : ℤ) - 1 = 0 by ring, hper, sub_self,
      mul_zero]
  rwa [htel] at hsum

/-! ### 3. First-Order Matrix-Dissipation Flux and High-Order TeCNO Entropy Stability -/

/-- First-order entropy-stable flux with matrix dissipation
$\tilde{f}^p_{i+1/2} - \frac{1}{2} D_{i+1/2} \Delta v_{i+1/2}$. -/
def esFlux1 {d : ℕ} (fECp : ℤ → Fin d → ℝ) (D : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (vGrid : ℤ → Fin d → ℝ) (i : ℤ) : Fin d → ℝ :=
  fECp i - (2⁻¹ : ℝ) • (D i *ᵥ ifaceJump vGrid i)
theorem esFlux1_def {d : ℕ} (fECp : ℤ → Fin d → ℝ) (D : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (vGrid : ℤ → Fin d → ℝ) :
    esFlux1 fECp D vGrid = fun i ↦ fECp i - (2⁻¹ : ℝ) • (D i *ᵥ ifaceJump vGrid i) := rfl
@[simp, grind =] theorem esFlux1_apply {d : ℕ} (fECp : ℤ → Fin d → ℝ)
    (D : ℤ → Matrix (Fin d) (Fin d) ℝ) (vGrid : ℤ → Fin d → ℝ) (i : ℤ) :
    esFlux1 fECp D vGrid i = fECp i - (2⁻¹ : ℝ) • (D i *ᵥ ifaceJump vGrid i) := rfl
/-- Consistent numerical entropy flux associated with `esFlux1`,
$\tilde{q}^p_{i+1/2} - \frac{1}{2} \overline{v}_{i+1/2} \cdot (D_{i+1/2} \Delta v_{i+1/2})$. -/
def esEntropyFlux1 {d : ℕ} (qECp : ℤ → ℝ) (D : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (vGrid : ℤ → Fin d → ℝ) (i : ℤ) : ℝ :=
  qECp i - (2⁻¹ : ℝ) * (ifaceAvg vGrid i ⬝ᵥ (D i *ᵥ ifaceJump vGrid i))
theorem esEntropyFlux1_def {d : ℕ} (qECp : ℤ → ℝ) (D : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (vGrid : ℤ → Fin d → ℝ) : esEntropyFlux1 qECp D vGrid =
      fun i ↦ qECp i - (2⁻¹ : ℝ) * (ifaceAvg vGrid i ⬝ᵥ (D i *ᵥ ifaceJump vGrid i)) := rfl
@[simp, grind =] theorem esEntropyFlux1_apply {d : ℕ} (qECp : ℤ → ℝ)
    (D : ℤ → Matrix (Fin d) (Fin d) ℝ) (vGrid : ℤ → Fin d → ℝ) (i : ℤ) :
    esEntropyFlux1 qECp D vGrid i =
      qECp i - (2⁻¹ : ℝ) * (ifaceAvg vGrid i ⬝ᵥ (D i *ᵥ ifaceJump vGrid i)) := rfl
private lemma grid_sub_ifaceAvg_self {d : ℕ} (vGrid : ℤ → Fin d → ℝ) (i : ℤ) :
    vGrid i - ifaceAvg vGrid i = -(2⁻¹ : ℝ) • ifaceJump vGrid i := by
  ext k; simp only [ifaceAvg_apply, ifaceJump_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring
private lemma grid_sub_ifaceAvg_pred {d : ℕ} (vGrid : ℤ → Fin d → ℝ) (i : ℤ) :
    vGrid i - ifaceAvg vGrid (i - 1) = (2⁻¹ : ℝ) • ifaceJump vGrid (i - 1) := by
  have hi1 : i - 1 + 1 = i := by ring
  ext k; simp only [ifaceAvg_apply, ifaceJump_apply, hi1, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring
/-- Exact local entropy dissipation identity for `esFlux1`. -/
theorem esFlux1_entropy_balance_eq {d : ℕ} (fECp : ℤ → Fin d → ℝ) (qECp : ℤ → ℝ)
    (D : ℤ → Matrix (Fin d) (Fin d) ℝ) (vGrid : ℤ → Fin d → ℝ) (i : ℤ)
    (hbal : vGrid i ⬝ᵥ (fECp i - fECp (i - 1)) = qECp i - qECp (i - 1)) :
    vGrid i ⬝ᵥ (esFlux1 fECp D vGrid i - esFlux1 fECp D vGrid (i - 1)) -
        (esEntropyFlux1 qECp D vGrid i - esEntropyFlux1 qECp D vGrid (i - 1)) =
      (1 / 4 : ℝ) * (ifaceJump vGrid i ⬝ᵥ (D i *ᵥ ifaceJump vGrid i) +
        ifaceJump vGrid (i - 1) ⬝ᵥ (D (i - 1) *ᵥ ifaceJump vGrid (i - 1))) := by
  calc
    vGrid i ⬝ᵥ (esFlux1 fECp D vGrid i - esFlux1 fECp D vGrid (i - 1)) -
        (esEntropyFlux1 qECp D vGrid i - esEntropyFlux1 qECp D vGrid (i - 1))
      = (vGrid i ⬝ᵥ (fECp i - fECp (i - 1)) - (qECp i - qECp (i - 1))) -
          (2⁻¹ : ℝ) * ((vGrid i - ifaceAvg vGrid i) ⬝ᵥ (D i *ᵥ ifaceJump vGrid i) -
            (vGrid i - ifaceAvg vGrid (i - 1)) ⬝ᵥ (D (i - 1) *ᵥ ifaceJump vGrid (i - 1))) := by
        simp only [esFlux1_apply, esEntropyFlux1_apply, dotProduct_sub, dotProduct_smul,
          sub_dotProduct, smul_eq_mul]; ring
    _ = (1 / 4 : ℝ) * (ifaceJump vGrid i ⬝ᵥ (D i *ᵥ ifaceJump vGrid i) +
          ifaceJump vGrid (i - 1) ⬝ᵥ (D (i - 1) *ᵥ ifaceJump vGrid (i - 1))) := by
        rw [hbal, sub_self, zero_sub, grid_sub_ifaceAvg_self, grid_sub_ifaceAvg_pred, neg_smul,
          neg_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
/-- Semi-discrete local entropy inequality for `esFlux1` when `D i` and `D (i - 1)` are positive
semidefinite. -/
theorem esFlux1_semiDiscrete_entropy_stable {d : ℕ} {u : ℤ → ℝ → Fin d → ℝ} {i : ℤ} {t h : ℝ}
    (hh : 0 < h) {η : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fECp : ℤ → Fin d → ℝ} {qECp : ℤ → ℝ} {D : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hode : HasDerivAt (u i) (-(h⁻¹ • (esFlux1 fECp D (fun j ↦ v (u j t)) i -
      esFlux1 fECp D (fun j ↦ v (u j t)) (i - 1)))) t) (hη : DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hbal : v (u i t) ⬝ᵥ (fECp i - fECp (i - 1)) = qECp i - qECp (i - 1))
    (hDi : (D i).PosSemidef) (hDim1 : (D (i - 1)).PosSemidef) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ η (u i τ)) dη t ∧ dη + h⁻¹ *
      (esEntropyFlux1 qECp D (fun j ↦ v (u j t)) i -
        esEntropyFlux1 qECp D (fun j ↦ v (u j t)) (i - 1)) ≤ 0 := by
  let vGrid : ℤ → Fin d → ℝ := fun j ↦ v (u j t)
  have hd := hasDerivAt_comp_of_gradient hode hη hgrad
  have hdiss := esFlux1_entropy_balance_eq fECp qECp D vGrid i hbal
  have hq1 : 0 ≤ ifaceJump vGrid i ⬝ᵥ (D i *ᵥ ifaceJump vGrid i) := by
    simpa only [star_trivial] using hDi.dotProduct_mulVec_nonneg (ifaceJump vGrid i)
  have hq2 : 0 ≤ ifaceJump vGrid (i - 1) ⬝ᵥ (D (i - 1) *ᵥ ifaceJump vGrid (i - 1)) := by
    simpa only [star_trivial] using hDim1.dotProduct_mulVec_nonneg (ifaceJump vGrid (i - 1))
  have hrhs : 0 ≤ vGrid i ⬝ᵥ (esFlux1 fECp D vGrid i - esFlux1 fECp D vGrid (i - 1)) -
      (esEntropyFlux1 qECp D vGrid i - esEntropyFlux1 qECp D vGrid (i - 1)) := by
    rw [hdiss]; positivity
  refine ⟨_, hd, ?_⟩; rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]
  change -(h⁻¹ * (vGrid i ⬝ᵥ (esFlux1 fECp D vGrid i - esFlux1 fECp D vGrid (i - 1)))) +
    h⁻¹ * (esEntropyFlux1 qECp D vGrid i - esEntropyFlux1 qECp D vGrid (i - 1)) ≤ 0
  have hinv : 0 < h⁻¹ := inv_pos.mpr hh; nlinarith
/-- High-order TeCNO numerical flux
$\tilde{f}^p_{i+1/2} - \frac{1}{2} R_{i+1/2} \Lambda_{i+1/2} \llbracket z \rrbracket_{i+1/2}$. -/
def tecnoFlux {d : ℕ} (fECp : ℤ → Fin d → ℝ) (R : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (lam : ℤ → Fin d → ℝ) (jumpZ : ℤ → Fin d → ℝ) (i : ℤ) : Fin d → ℝ :=
  fECp i - (2⁻¹ : ℝ) • (R i *ᵥ (Matrix.diagonal (lam i) *ᵥ jumpZ i))
theorem tecnoFlux_def {d : ℕ} (fECp : ℤ → Fin d → ℝ) (R : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (lam : ℤ → Fin d → ℝ) (jumpZ : ℤ → Fin d → ℝ) : tecnoFlux fECp R lam jumpZ =
      fun i ↦ fECp i - (2⁻¹ : ℝ) • (R i *ᵥ (Matrix.diagonal (lam i) *ᵥ jumpZ i)) := rfl
@[simp, grind =] theorem tecnoFlux_apply {d : ℕ} (fECp : ℤ → Fin d → ℝ)
    (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (lam : ℤ → Fin d → ℝ) (jumpZ : ℤ → Fin d → ℝ) (i : ℤ) :
    tecnoFlux fECp R lam jumpZ i =
      fECp i - (2⁻¹ : ℝ) • (R i *ᵥ (Matrix.diagonal (lam i) *ᵥ jumpZ i)) := rfl
/-- High-order TeCNO consistent numerical entropy flux. -/
def tecnoEntropyFlux {d : ℕ} (qECp : ℤ → ℝ) (vGrid : ℤ → Fin d → ℝ)
    (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (lam : ℤ → Fin d → ℝ) (jumpZ : ℤ → Fin d → ℝ)
    (i : ℤ) : ℝ :=
  qECp i - (2⁻¹ : ℝ) * (ifaceAvg vGrid i ⬝ᵥ (R i *ᵥ (Matrix.diagonal (lam i) *ᵥ jumpZ i)))
theorem tecnoEntropyFlux_def {d : ℕ} (qECp : ℤ → ℝ) (vGrid : ℤ → Fin d → ℝ)
    (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (lam : ℤ → Fin d → ℝ) (jumpZ : ℤ → Fin d → ℝ) :
    tecnoEntropyFlux qECp vGrid R lam jumpZ = fun i ↦ qECp i -
      (2⁻¹ : ℝ) * (ifaceAvg vGrid i ⬝ᵥ (R i *ᵥ (Matrix.diagonal (lam i) *ᵥ jumpZ i))) := rfl
@[simp, grind =] theorem tecnoEntropyFlux_apply {d : ℕ} (qECp : ℤ → ℝ) (vGrid : ℤ → Fin d → ℝ)
    (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (lam : ℤ → Fin d → ℝ) (jumpZ : ℤ → Fin d → ℝ)
    (i : ℤ) : tecnoEntropyFlux qECp vGrid R lam jumpZ i = qECp i -
      (2⁻¹ : ℝ) * (ifaceAvg vGrid i ⬝ᵥ (R i *ᵥ (Matrix.diagonal (lam i) *ᵥ jumpZ i))) := rfl
/-- Without reconstruction, `tecnoFlux` agrees with `esFlux1` for
$D_{i+1/2} = R_{i+1/2} \Lambda_{i+1/2} R_{i+1/2}^\top$. -/
theorem tecnoFlux_eq_esFlux1_of_unreconstructed {d : ℕ} (fECp : ℤ → Fin d → ℝ)
    (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (lam : ℤ → Fin d → ℝ) (vGrid : ℤ → Fin d → ℝ) (i : ℤ) :
    tecnoFlux fECp R lam (fun j ↦ (R j)ᵀ *ᵥ ifaceJump vGrid j) i =
      esFlux1 fECp (fun j ↦ R j * Matrix.diagonal (lam j) * (R j)ᵀ) vGrid i := by
  simp only [tecnoFlux_apply, esFlux1_apply, Matrix.mul_assoc, Matrix.mulVec_mulVec]
/-- Consistency of `tecnoFlux` on a constant grid state when `HasVecSignProperty` holds. -/
theorem tecnoFlux_const {d : ℕ} {fECp : ℤ → Fin d → ℝ} {f0 : Fin d → ℝ}
    (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (lam : ℤ → Fin d → ℝ) (v0 : Fin d → ℝ)
    {jumpZ : ℤ → Fin d → ℝ} (i : ℤ) (hf : fECp i = f0)
    (hsp : HasVecSignProperty ((R i)ᵀ *ᵥ ifaceJump (fun _ ↦ v0) i) (jumpZ i)) :
    tecnoFlux fECp R lam jumpZ i = f0 := by
  have hdz : (R i)ᵀ *ᵥ ifaceJump (fun _ ↦ v0) i = 0 := by rw [ifaceJump_const, Matrix.mulVec_zero]
  have hjz : jumpZ i = 0 := by
    ext m
    exact ((hasSignProperty_iff _ _).mp ((hasVecSignProperty_iff _ _).mp hsp m)).2 (congr_fun hdz m)
  simp [tecnoFlux_apply, hf, hjz]
/-- Consistency of `tecnoEntropyFlux` on a constant grid state under `HasVecSignProperty`. -/
theorem tecnoEntropyFlux_const {d : ℕ} {qECp : ℤ → ℝ} {q0 : ℝ}
    (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (lam : ℤ → Fin d → ℝ) (v0 : Fin d → ℝ)
    {jumpZ : ℤ → Fin d → ℝ} (i : ℤ) (hq : qECp i = q0)
    (hsp : HasVecSignProperty ((R i)ᵀ *ᵥ ifaceJump (fun _ ↦ v0) i) (jumpZ i)) :
    tecnoEntropyFlux qECp (fun _ ↦ v0) R lam jumpZ i = q0 := by
  have hdz : (R i)ᵀ *ᵥ ifaceJump (fun _ ↦ v0) i = 0 := by rw [ifaceJump_const, Matrix.mulVec_zero]
  have hjz : jumpZ i = 0 := by
    ext m
    exact ((hasSignProperty_iff _ _).mp ((hasVecSignProperty_iff _ _).mp hsp m)).2 (congr_fun hdz m)
  simp [tecnoEntropyFlux_apply, hq, hjz]
/-- Exact TeCNO cell entropy balance identity in terms of scaled entropy variable jumps. -/
theorem tecno_entropy_balance_eq {d : ℕ} (fECp : ℤ → Fin d → ℝ) (qECp : ℤ → ℝ)
    (vGrid : ℤ → Fin d → ℝ) (R : ℤ → Matrix (Fin d) (Fin d) ℝ) (lam : ℤ → Fin d → ℝ)
    (jumpZ : ℤ → Fin d → ℝ) (i : ℤ)
    (hbal : vGrid i ⬝ᵥ (fECp i - fECp (i - 1)) = qECp i - qECp (i - 1)) :
    vGrid i ⬝ᵥ (tecnoFlux fECp R lam jumpZ i - tecnoFlux fECp R lam jumpZ (i - 1)) -
        (tecnoEntropyFlux qECp vGrid R lam jumpZ i -
          tecnoEntropyFlux qECp vGrid R lam jumpZ (i - 1)) =
      (1 / 4 : ℝ) * (∑ m : Fin d, lam i m * (((R i)ᵀ *ᵥ ifaceJump vGrid i) m * jumpZ i m) +
        ∑ m : Fin d,
          lam (i - 1) m * (((R (i - 1))ᵀ *ᵥ ifaceJump vGrid (i - 1)) m * jumpZ (i - 1) m)) := by
  have hmode : ∀ j : ℤ, ifaceJump vGrid j ⬝ᵥ (R j *ᵥ (Matrix.diagonal (lam j) *ᵥ jumpZ j)) =
      ∑ m : Fin d, lam j m * (((R j)ᵀ *ᵥ ifaceJump vGrid j) m * jumpZ j m) := fun j ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.mulVec_diagonal]; ring
  calc
    vGrid i ⬝ᵥ (tecnoFlux fECp R lam jumpZ i - tecnoFlux fECp R lam jumpZ (i - 1)) -
        (tecnoEntropyFlux qECp vGrid R lam jumpZ i -
          tecnoEntropyFlux qECp vGrid R lam jumpZ (i - 1))
      = (vGrid i ⬝ᵥ (fECp i - fECp (i - 1)) - (qECp i - qECp (i - 1))) -
          (2⁻¹ : ℝ) * ((vGrid i - ifaceAvg vGrid i) ⬝ᵥ
              (R i *ᵥ (Matrix.diagonal (lam i) *ᵥ jumpZ i)) -
            (vGrid i - ifaceAvg vGrid (i - 1)) ⬝ᵥ
              (R (i - 1) *ᵥ (Matrix.diagonal (lam (i - 1)) *ᵥ jumpZ (i - 1)))) := by
        simp only [tecnoFlux_apply, tecnoEntropyFlux_apply, dotProduct_sub, dotProduct_smul,
          sub_dotProduct, smul_eq_mul]; ring
    _ = (1 / 4 : ℝ) * (ifaceJump vGrid i ⬝ᵥ (R i *ᵥ (Matrix.diagonal (lam i) *ᵥ jumpZ i)) +
          ifaceJump vGrid (i - 1) ⬝ᵥ
            (R (i - 1) *ᵥ (Matrix.diagonal (lam (i - 1)) *ᵥ jumpZ (i - 1)))) := by
        rw [hbal, sub_self, zero_sub, grid_sub_ifaceAvg_self, grid_sub_ifaceAvg_pred, neg_smul,
          neg_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    _ = _ := by rw [hmode i, hmode (i - 1)]
/-- Nonnegativity of the TeCNO characteristic dissipation sum from `0 ≤ lam` and sign property. -/
theorem tecno_entropy_balance_nonneg {d : ℕ} {vGrid : ℤ → Fin d → ℝ}
    {R : ℤ → Matrix (Fin d) (Fin d) ℝ} {lam : ℤ → Fin d → ℝ} {jumpZ : ℤ → Fin d → ℝ} {i : ℤ}
    (hlam_i : ∀ m : Fin d, 0 ≤ lam i m) (hlam_im1 : ∀ m : Fin d, 0 ≤ lam (i - 1) m)
    (hsp_i : HasVecSignProperty ((R i)ᵀ *ᵥ ifaceJump vGrid i) (jumpZ i))
    (hsp_im1 : HasVecSignProperty ((R (i - 1))ᵀ *ᵥ ifaceJump vGrid (i - 1)) (jumpZ (i - 1))) :
    0 ≤ (1 / 4 : ℝ) * (∑ m : Fin d, lam i m * (((R i)ᵀ *ᵥ ifaceJump vGrid i) m * jumpZ i m) +
      ∑ m : Fin d,
        lam (i - 1) m * (((R (i - 1))ᵀ *ᵥ ifaceJump vGrid (i - 1)) m * jumpZ (i - 1) m)) := by
  refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hlam_i m)
        ((hasSignProperty_iff _ _).mp ((hasVecSignProperty_iff _ _).mp hsp_i m)).1
  · exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hlam_im1 m)
        ((hasSignProperty_iff _ _).mp ((hasVecSignProperty_iff _ _).mp hsp_im1 m)).1
/-- TeCNO semi-discrete entropy stability: if the baseline flux satisfies local entropy balance and
the reconstructed scaled entropy jumps satisfy `HasVecSignProperty` with nonnegative weights `lam`,
then the semi-discrete TeCNO scheme satisfies the local discrete entropy inequality. -/
theorem tecno_semiDiscrete_entropy_stable {d : ℕ} {u : ℤ → ℝ → Fin d → ℝ} {i : ℤ} {t h : ℝ}
    (hh : 0 < h) {η : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fECp : ℤ → Fin d → ℝ} {qECp : ℤ → ℝ}
    {R : ℤ → Matrix (Fin d) (Fin d) ℝ} {lam : ℤ → Fin d → ℝ} {jumpZ : ℤ → Fin d → ℝ}
    (hode : HasDerivAt (u i) (-(h⁻¹ •
      (tecnoFlux fECp R lam jumpZ i - tecnoFlux fECp R lam jumpZ (i - 1)))) t)
    (hη : DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hbal : v (u i t) ⬝ᵥ (fECp i - fECp (i - 1)) = qECp i - qECp (i - 1))
    (hlam_i : ∀ m : Fin d, 0 ≤ lam i m) (hlam_im1 : ∀ m : Fin d, 0 ≤ lam (i - 1) m)
    (hsp_i : HasVecSignProperty ((R i)ᵀ *ᵥ ifaceJump (fun j ↦ v (u j t)) i) (jumpZ i))
    (hsp_im1 : HasVecSignProperty
      ((R (i - 1))ᵀ *ᵥ ifaceJump (fun j ↦ v (u j t)) (i - 1)) (jumpZ (i - 1))) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ η (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux qECp (fun j ↦ v (u j t)) R lam jumpZ i -
        tecnoEntropyFlux qECp (fun j ↦ v (u j t)) R lam jumpZ (i - 1)) ≤ 0 := by
  let vGrid : ℤ → Fin d → ℝ := fun j ↦ v (u j t)
  have hd := hasDerivAt_comp_of_gradient hode hη hgrad
  have hdiff := tecno_entropy_balance_eq fECp qECp vGrid R lam jumpZ i hbal
  have hnonneg := tecno_entropy_balance_nonneg hlam_i hlam_im1 hsp_i hsp_im1
  have hrhs : 0 ≤ vGrid i ⬝ᵥ (tecnoFlux fECp R lam jumpZ i - tecnoFlux fECp R lam jumpZ (i - 1)) -
      (tecnoEntropyFlux qECp vGrid R lam jumpZ i -
        tecnoEntropyFlux qECp vGrid R lam jumpZ (i - 1)) := by rw [hdiff]; exact hnonneg
  refine ⟨_, hd, ?_⟩; rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]
  change -(h⁻¹ * (vGrid i ⬝ᵥ (tecnoFlux fECp R lam jumpZ i -
    tecnoFlux fECp R lam jumpZ (i - 1)))) + h⁻¹ * (tecnoEntropyFlux qECp vGrid R lam jumpZ i -
      tecnoEntropyFlux qECp vGrid R lam jumpZ (i - 1)) ≤ 0
  have hinv : 0 < h⁻¹ := inv_pos.mpr hh; nlinarith
/-- Specialization of TeCNO entropy stability to the 4th-order entropy-conservative baseline
`ecFlux4 fEC`. -/
theorem tecno4_semiDiscrete_entropy_stable {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {q : (Fin d → ℝ) → ℝ}
    {η : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {fEC : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f q v fEC) {u : ℤ → ℝ → Fin d → ℝ} {i : ℤ} {t h : ℝ}
    (hh : 0 < h) {R : ℤ → Matrix (Fin d) (Fin d) ℝ} {lam jumpZ : ℤ → Fin d → ℝ}
    (hm2 : u (i - 2) t ∈ Ω) (hm1 : u (i - 1) t ∈ Ω) (h0 : u i t ∈ Ω)
    (hp1 : u (i + 1) t ∈ Ω) (hp2 : u (i + 2) t ∈ Ω)
    (hode : HasDerivAt (u i) (-(h⁻¹ • (tecnoFlux (ecFlux4 fEC (fun j ↦ u j t)) R lam jumpZ i -
      tecnoFlux (ecFlux4 fEC (fun j ↦ u j t)) R lam jumpZ (i - 1)))) t)
    (hη : DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hlam_i : ∀ m : Fin d, 0 ≤ lam i m) (hlam_im1 : ∀ m : Fin d, 0 ≤ lam (i - 1) m)
    (hsp_i : HasVecSignProperty ((R i)ᵀ *ᵥ ifaceJump (fun j ↦ v (u j t)) i) (jumpZ i))
    (hsp_im1 : HasVecSignProperty
      ((R (i - 1))ᵀ *ᵥ ifaceJump (fun j ↦ v (u j t)) (i - 1)) (jumpZ (i - 1))) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ η (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 f q v fEC (fun j ↦ u j t)) (fun j ↦ v (u j t))
          R lam jumpZ i -
        tecnoEntropyFlux (ecEntropyFlux4 f q v fEC (fun j ↦ u j t)) (fun j ↦ v (u j t))
          R lam jumpZ (i - 1)) ≤ 0 := by
  let u0 : ℤ → Fin d → ℝ := fun j ↦ u j t
  exact tecno_semiDiscrete_entropy_stable hh hode hη hgrad
    (ecFlux4_local_entropy_balance (u := u0) hEC hm2 hm1 h0 hp1 hp2) hlam_i hlam_im1 hsp_i hsp_im1
/-- Global periodic semi-discrete total entropy decay for TeCNO schemes. -/
theorem tecno_periodic_total_entropy_deriv_nonpos {d : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {u : ℤ → ℝ → Fin d → ℝ} {η : (Fin d → ℝ) → ℝ} {t h : ℝ} (hh : 0 < h)
    {v : (Fin d → ℝ) → (Fin d → ℝ)} {fECp : ℤ → Fin d → ℝ} {qECp : ℤ → ℝ}
    {R : ℤ → Matrix (Fin d) (Fin d) ℝ} {lam jumpZ : ℤ → Fin d → ℝ}
    (hode : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), HasDerivAt (u i)
      (-(h⁻¹ • (tecnoFlux fECp R lam jumpZ i - tecnoFlux fECp R lam jumpZ (i - 1)))) t)
    (hη : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), DifferentiableAt ℝ η (u i t))
    (hgrad : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∀ w : Fin d → ℝ, fderiv ℝ η (u i t) w = v (u i t) ⬝ᵥ w)
    (hbal : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      v (u i t) ⬝ᵥ (fECp i - fECp (i - 1)) = qECp i - qECp (i - 1))
    (hlam : ∀ i ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ m : Fin d, 0 ≤ lam i m)
    (hsp : ∀ i ∈ Finset.Icc (0 : ℤ) (N : ℤ),
      HasVecSignProperty ((R i)ᵀ *ᵥ ifaceJump (fun j ↦ v (u j t)) i) (jumpZ i))
    (hper : tecnoEntropyFlux qECp (fun j ↦ v (u j t)) R lam jumpZ (N : ℤ) =
      tecnoEntropyFlux qECp (fun j ↦ v (u j t)) R lam jumpZ 0) :
    ∃ dTot : ℝ, HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), η (u i τ)) dTot t ∧
      dTot ≤ 0 := by
  let qNum : ℤ → ℝ := tecnoEntropyFlux qECp (fun j ↦ v (u j t)) R lam jumpZ
  have hloc : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), HasDerivAt (fun τ ↦ η (u i τ))
      (v (u i t) ⬝ᵥ (-(h⁻¹ • (tecnoFlux fECp R lam jumpZ i -
        tecnoFlux fECp R lam jumpZ (i - 1))))) t :=
    fun i hi ↦ hasDerivAt_comp_of_gradient (hode i hi) (hη i hi) (hgrad i hi)
  refine ⟨_, HasDerivAt.fun_sum hloc, ?_⟩
  have hle : ∀ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), v (u i t) ⬝ᵥ (-(h⁻¹ •
      (tecnoFlux fECp R lam jumpZ i - tecnoFlux fECp R lam jumpZ (i - 1)))) ≤
      -(h⁻¹ * (qNum i - qNum (i - 1))) := by
    intro i hi; have hi_bounds := Finset.mem_Icc.mp hi
    have him1_mem : i - 1 ∈ Finset.Icc (0 : ℤ) (N : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi_mem : i ∈ Finset.Icc (0 : ℤ) (N : ℤ) := Finset.mem_Icc.mpr ⟨by omega, hi_bounds.2⟩
    have hdiff := tecno_entropy_balance_eq fECp qECp (fun j ↦ v (u j t)) R lam jumpZ i (hbal i hi)
    have hnonneg := tecno_entropy_balance_nonneg (hlam i hi_mem) (hlam (i - 1) him1_mem)
      (hsp i hi_mem) (hsp (i - 1) him1_mem)
    rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]; have hinv : 0 < h⁻¹ := inv_pos.mpr hh
    change -(h⁻¹ * (v (u i t) ⬝ᵥ (tecnoFlux fECp R lam jumpZ i -
      tecnoFlux fECp R lam jumpZ (i - 1)))) ≤ -(h⁻¹ * (qNum i - qNum (i - 1))); nlinarith
  have hsum_le := Finset.sum_le_sum hle
  have htel : (∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), -(h⁻¹ * (qNum i - qNum (i - 1)))) = 0 := by
    simp_rw [← neg_mul, ← Finset.mul_sum]
    rw [spWeno_sum_Icc_sub_pred qNum (by omega), show (1 : ℤ) - 1 = 0 by ring]
    change -h⁻¹ * (tecnoEntropyFlux qECp (fun j ↦ v (u j t)) R lam jumpZ (N : ℤ) -
      tecnoEntropyFlux qECp (fun j ↦ v (u j t)) R lam jumpZ 0) = 0
    rw [hper, sub_self, mul_zero]
  linarith

/-! ### 4. Scalar Conservation Laws and 1D Compressible Euler KEPEC Instantiations -/

/-- Physical flux $f(u) = c u$ of the 1D linear advection equation on `Fin 1 → ℝ`. -/
def linAdvFlux (c : ℝ) (u : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ c * u 0
theorem linAdvFlux_def (c : ℝ) : linAdvFlux c = fun u _ ↦ c * u 0 := rfl
@[simp, grind =] theorem linAdvFlux_apply (c : ℝ) (u : Fin 1 → ℝ) (k : Fin 1) :
    linAdvFlux c u k = c * u 0 := rfl
/-- Squared-entropy flux $q(u) = c u^2 / 2$ paired with `burgersEntropy` for linear advection. -/
def linAdvEntropyFlux (c : ℝ) (u : Fin 1 → ℝ) : ℝ := c * (u 0) ^ 2 / 2
theorem linAdvEntropyFlux_def (c : ℝ) : linAdvEntropyFlux c = fun u ↦ c * (u 0) ^ 2 / 2 := rfl
@[simp, grind =] theorem linAdvEntropyFlux_apply (c : ℝ) (u : Fin 1 → ℝ) :
    linAdvEntropyFlux c u = c * (u 0) ^ 2 / 2 := rfl
/-- Second-order entropy-conservative flux $\tilde{f}(u_L, u_R) = c(u_L + u_R)/2$ for linear
advection. -/
def linAdvECFlux (c : ℝ) (uL uR : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ c * (uL 0 + uR 0) / 2
theorem linAdvECFlux_def (c : ℝ) :
    linAdvECFlux c = fun uL uR _ ↦ c * (uL 0 + uR 0) / 2 := rfl
@[simp, grind =] theorem linAdvECFlux_apply (c : ℝ) (uL uR : Fin 1 → ℝ) (k : Fin 1) :
    linAdvECFlux c uL uR k = c * (uL 0 + uR 0) / 2 := rfl
/-- `linAdvECFlux c` is an entropy-conservative flux for `linAdvFlux c` with square entropy
`burgersEntropy` and entropy variable `id`. -/
theorem isEntropyConservativeFlux_linAdvECFlux (c : ℝ) :
    IsEntropyConservativeFlux Set.univ (linAdvFlux c) (linAdvEntropyFlux c) id
      (linAdvECFlux c) := by
  refine ⟨fun u _ ↦ ?_, fun u _ v _ ↦ ?_, fun u _ v _ ↦ ?_⟩
  · ext k; simp [linAdvECFlux_apply, linAdvFlux_apply]; ring
  · ext k; simp [linAdvECFlux_apply, add_comm]
  · simp only [fluxPotential_apply, id_eq, dotProduct, Fin.sum_univ_one, linAdvFlux_apply,
      linAdvEntropyFlux_apply, linAdvECFlux_apply, Pi.sub_apply]; ring
/-- Explicit 4th-order central-difference stencil formula for `ecFlux4 (linAdvECFlux c)`. -/
theorem linAdv_ecFlux4_diff_eq (c : ℝ) (u : ℤ → Fin 1 → ℝ) (i : ℤ) :
    (ecFlux4 (linAdvECFlux c) u i - ecFlux4 (linAdvECFlux c) u (i - 1)) 0 =
      c * (-u (i + 2) 0 + 8 * u (i + 1) 0 - 8 * u (i - 1) 0 + u (i - 2) 0) / 12 := by
  have hi1 : i - 1 + 1 = i := by ring
  have hi2 : i - 1 + 2 = i + 1 := by ring
  have hi3 : i - 1 - 1 = i - 2 := by ring
  simp only [Pi.sub_apply, ecFlux4_apply, hi1, hi2, hi3, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    linAdvECFlux_apply]; ring
/-- Exact 4th-order derivative reproduction of `ecFlux4 (linAdvECFlux c)` on all polynomials of
degree at most $4$. -/
theorem linAdv_ecFlux4_exact_deg4 (c a₄ a₃ a₂ a₁ a₀ x₀ h : ℝ) (hh : h ≠ 0) :
    let p : ℝ → ℝ := fun x ↦
      a₄ * (x - x₀) ^ 4 + a₃ * (x - x₀) ^ 3 + a₂ * (x - x₀) ^ 2 + a₁ * (x - x₀) + a₀
    let u : ℤ → Fin 1 → ℝ := fun j _ ↦ p (x₀ + (j : ℝ) * h)
    (ecFlux4 (linAdvECFlux c) u 0 - ecFlux4 (linAdvECFlux c) u (-1)) 0 / h = c * a₁ := by
  intro p u; have hdiff := linAdv_ecFlux4_diff_eq c u 0
  rw [show (0 : ℤ) - 1 = -1 by ring] at hdiff; rw [hdiff]
  simp only [u, p, zero_add, Int.cast_ofNat, zero_sub, Int.cast_neg, Int.cast_one]
  field_simp [hh]; ring
/-- Scalar TeCNO4 numerical flux
$\tilde{f}^4_{i+1/2} - \frac{1}{2}(|f'(u_i)| + |f'(u_{i+1})|) \llbracket v \rrbracket_{i+1/2}$. -/
def scalarTecno4Flux (fEC : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (fDeriv : ℝ → ℝ)
    (u : ℤ → Fin 1 → ℝ) (jumpV : ℤ → ℝ) (i : ℤ) : Fin 1 → ℝ :=
  ecFlux4 fEC u i - fun _ ↦ ((|fDeriv (u i 0)| + |fDeriv (u (i + 1) 0)|) / 2) * jumpV i
theorem scalarTecno4Flux_def (fEC : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (fDeriv : ℝ → ℝ) : scalarTecno4Flux fEC fDeriv = fun u jumpV i ↦
      ecFlux4 fEC u i - fun _ ↦ ((|fDeriv (u i 0)| + |fDeriv (u (i + 1) 0)|) / 2) * jumpV i := rfl
@[simp, grind =] theorem scalarTecno4Flux_apply
    (fEC : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (fDeriv : ℝ → ℝ)
    (u : ℤ → Fin 1 → ℝ) (jumpV : ℤ → ℝ) (i : ℤ) : scalarTecno4Flux fEC fDeriv u jumpV i =
      ecFlux4 fEC u i - fun _ ↦ ((|fDeriv (u i 0)| + |fDeriv (u (i + 1) 0)|) / 2) * jumpV i := rfl
/-- Exact identification of `scalarTecno4Flux` with `tecnoFlux` (`R = 1`). -/
theorem scalarTecno4Flux_eq_tecnoFlux (fEC : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (fDeriv : ℝ → ℝ) (u : ℤ → Fin 1 → ℝ) (jumpV : ℤ → ℝ) (i : ℤ) :
    scalarTecno4Flux fEC fDeriv u jumpV i = tecnoFlux (ecFlux4 fEC u) (fun _ ↦ 1)
      (fun j _ ↦ |fDeriv (u j 0)| + |fDeriv (u (j + 1) 0)|) (fun j _ ↦ jumpV j) i := by
  ext k; simp only [scalarTecno4Flux_apply, tecnoFlux_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.one_mulVec, Matrix.mulVec_diagonal]; ring
private lemma scalar_hasVecSignProperty {vGrid : ℤ → Fin 1 → ℝ} {jumpV : ℤ → ℝ} {i : ℤ}
    (hsp : HasSignProperty (ifaceJump (fun j ↦ vGrid j 0) i) (jumpV i)) :
    HasVecSignProperty ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ ifaceJump vGrid i)
      (fun _ ↦ jumpV i) := by
  rw [hasVecSignProperty_iff]; intro m; have hm : m = 0 := Fin.eq_zero m; subst hm
  simpa only [Matrix.transpose_one, Matrix.one_mulVec, ifaceJump_apply, Pi.sub_apply] using hsp
/-- Semi-discrete TeCNO4 entropy stability for 1D linear advection with square entropy. -/
theorem scalarTecno4_linAdv_entropy_stable (c : ℝ) {u : ℤ → ℝ → Fin 1 → ℝ} {i : ℤ} {t h : ℝ}
    (hh : 0 < h) {jumpV : ℤ → ℝ}
    (hode : HasDerivAt (u i) (-(h⁻¹ • (scalarTecno4Flux (linAdvECFlux c) (fun _ ↦ c)
      (fun j ↦ u j t) jumpV i -
        scalarTecno4Flux (linAdvECFlux c) (fun _ ↦ c) (fun j ↦ u j t) jumpV (i - 1)))) t)
    (hsp_i : HasSignProperty (ifaceJump (fun j ↦ u j t 0) i) (jumpV i))
    (hsp_im1 : HasSignProperty (ifaceJump (fun j ↦ u j t 0) (i - 1)) (jumpV (i - 1))) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ burgersEntropy (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 (linAdvFlux c) (linAdvEntropyFlux c) id (linAdvECFlux c)
          (fun j ↦ u j t)) (fun j ↦ u j t) (fun _ ↦ 1) (fun _ _ ↦ |c| + |c|)
          (fun j _ ↦ jumpV j) i -
        tecnoEntropyFlux (ecEntropyFlux4 (linAdvFlux c) (linAdvEntropyFlux c) id (linAdvECFlux c)
          (fun j ↦ u j t)) (fun j ↦ u j t) (fun _ ↦ 1) (fun _ _ ↦ |c| + |c|)
          (fun j _ ↦ jumpV j) (i - 1)) ≤ 0 := by
  have hode' : HasDerivAt (u i) (-(h⁻¹ •
      (tecnoFlux (ecFlux4 (linAdvECFlux c) (fun j ↦ u j t)) (fun _ ↦ 1)
          (fun _ _ ↦ |c| + |c|) (fun j _ ↦ jumpV j) i -
        tecnoFlux (ecFlux4 (linAdvECFlux c) (fun j ↦ u j t)) (fun _ ↦ 1)
          (fun _ _ ↦ |c| + |c|) (fun j _ ↦ jumpV j) (i - 1)))) t := by
    rw [← scalarTecno4Flux_eq_tecnoFlux (linAdvECFlux c) (fun _ ↦ c) (fun j ↦ u j t) jumpV i,
      ← scalarTecno4Flux_eq_tecnoFlux (linAdvECFlux c) (fun _ ↦ c) (fun j ↦ u j t) jumpV (i - 1)]
    exact hode
  exact tecno4_semiDiscrete_entropy_stable (isEntropyConservativeFlux_linAdvECFlux c) hh
    trivial trivial trivial trivial trivial hode'
    (hasFDerivAt_burgersEntropy (u i t)).differentiableAt (fun w ↦ fderiv_burgersEntropy (u i t) w)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (scalar_hasVecSignProperty hsp_i) (scalar_hasVecSignProperty hsp_im1)
/-- Semi-discrete TeCNO4 entropy stability for 1D inviscid Burgers' equation with square entropy. -/
theorem scalarTecno4_burgers_entropy_stable {u : ℤ → ℝ → Fin 1 → ℝ} {i : ℤ} {t h : ℝ}
    (hh : 0 < h) {jumpV : ℤ → ℝ}
    (hode : HasDerivAt (u i) (-(h⁻¹ • (scalarTecno4Flux burgersECFlux (fun x ↦ x)
      (fun j ↦ u j t) jumpV i -
        scalarTecno4Flux burgersECFlux (fun x ↦ x) (fun j ↦ u j t) jumpV (i - 1)))) t)
    (hsp_i : HasSignProperty (ifaceJump (fun j ↦ u j t 0) i) (jumpV i))
    (hsp_im1 : HasSignProperty (ifaceJump (fun j ↦ u j t 0) (i - 1)) (jumpV (i - 1))) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ burgersEntropy (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 burgersFlux burgersEntropyFlux id burgersECFlux
          (fun j ↦ u j t)) (fun j ↦ u j t) (fun _ ↦ 1)
          (fun j _ ↦ |u j t 0| + |u (j + 1) t 0|) (fun j _ ↦ jumpV j) i -
        tecnoEntropyFlux (ecEntropyFlux4 burgersFlux burgersEntropyFlux id burgersECFlux
          (fun j ↦ u j t)) (fun j ↦ u j t) (fun _ ↦ 1)
          (fun j _ ↦ |u j t 0| + |u (j + 1) t 0|) (fun j _ ↦ jumpV j) (i - 1)) ≤ 0 := by
  have hode' : HasDerivAt (u i) (-(h⁻¹ •
      (tecnoFlux (ecFlux4 burgersECFlux (fun j ↦ u j t)) (fun _ ↦ 1)
          (fun j _ ↦ |u j t 0| + |u (j + 1) t 0|) (fun j _ ↦ jumpV j) i -
        tecnoFlux (ecFlux4 burgersECFlux (fun j ↦ u j t)) (fun _ ↦ 1)
          (fun j _ ↦ |u j t 0| + |u (j + 1) t 0|) (fun j _ ↦ jumpV j) (i - 1)))) t := by
    rw [← scalarTecno4Flux_eq_tecnoFlux burgersECFlux (fun x ↦ x) (fun j ↦ u j t) jumpV i,
      ← scalarTecno4Flux_eq_tecnoFlux burgersECFlux (fun x ↦ x) (fun j ↦ u j t) jumpV (i - 1)]
    exact hode
  exact tecno4_semiDiscrete_entropy_stable isEntropyConservativeFlux_burgersECFlux hh
    trivial trivial trivial trivial trivial hode'
    (hasFDerivAt_burgersEntropy (u i t)).differentiableAt (fun w ↦ fderiv_burgersEntropy (u i t) w)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (scalar_hasVecSignProperty hsp_i) (scalar_hasVecSignProperty hsp_im1)
private lemma euler1DEntropy_hasFDerivAt {γ : ℝ} (hγ : 1 < γ) {w : Fin 3 → ℝ}
    (hw : w ∈ euler1DAdmissibleSet) : DifferentiableAt ℝ (euler1DEntropy γ) w ∧
      ∀ dU : Fin 3 → ℝ, fderiv ℝ (euler1DEntropy γ) w dU = euler1DEntropyVar γ w ⬝ᵥ dU := by
  have hw' := mem_euler1DAdmissibleSet_iff_finToCons.mp hw
  let L : (Fin 3 → ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (finToCons (d := 1)).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun x ↦ tadmorEntropy γ 1 1 (L x))
      ((consInnerCLM (tadmorEntropyVar γ 1 1 (L w))).comp L) w :=
    (hasFDerivAt_tadmorEntropy hγ zero_lt_one zero_lt_one hw').comp w L.hasFDerivAt
  have hfun : (fun x : Fin 3 → ℝ ↦ tadmorEntropy γ 1 1 (L x)) = euler1DEntropy γ := rfl
  rw [hfun] at hcomp; refine ⟨hcomp.differentiableAt, fun dU ↦ ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, consInnerCLM_apply, ← consToFin_dotProduct,
    euler1DEntropyVar_apply]
  change consToFin (tadmorEntropyVar γ 1 1 (finToCons w)) ⬝ᵥ consToFin (finToCons dU) =
    consToFin (tadmorEntropyVar γ 1 1 (finToCons w)) ⬝ᵥ dU
  rw [consToFin_finToCons]
/-- Semi-discrete 4th-order TeCNO entropy stability for 1D Euler KEPEC with Roe dissipation. -/
theorem euler1D_kepec_tecno4_roe_entropy_stable {γ : ℝ} (hγ : 1 < γ)
    {u : ℤ → ℝ → Fin 3 → ℝ} {i : ℤ} {t h : ℝ} (hh : 0 < h)
    {R : ℤ → Matrix (Fin 3) (Fin 3) ℝ} {rhoBar velBar pBar : ℤ → ℝ} {jumpZ : ℤ → Fin 3 → ℝ}
    (hm2 : u (i - 2) t ∈ euler1DAdmissibleSet) (hm1 : u (i - 1) t ∈ euler1DAdmissibleSet)
    (h0 : u i t ∈ euler1DAdmissibleSet) (hp1 : u (i + 1) t ∈ euler1DAdmissibleSet)
    (hp2 : u (i + 2) t ∈ euler1DAdmissibleSet)
    (hode : HasDerivAt (u i) (-(h⁻¹ •
      (tecnoFlux (ecFlux4 (kepecFlux1D γ) (fun j ↦ u j t)) R
          (fun j ↦ euler1DRoeWaveSpeeds γ (rhoBar j) (velBar j) (pBar j)) jumpZ i -
        tecnoFlux (ecFlux4 (kepecFlux1D γ) (fun j ↦ u j t)) R
          (fun j ↦ euler1DRoeWaveSpeeds γ (rhoBar j) (velBar j) (pBar j)) jumpZ (i - 1)))) t)
    (hsp_i : HasVecSignProperty
      ((R i)ᵀ *ᵥ ifaceJump (fun j ↦ euler1DEntropyVar γ (u j t)) i) (jumpZ i))
    (hsp_im1 : HasVecSignProperty ((R (i - 1))ᵀ *ᵥ
      ifaceJump (fun j ↦ euler1DEntropyVar γ (u j t)) (i - 1)) (jumpZ (i - 1))) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ euler1DEntropy γ (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux γ) (euler1DEntropyFlux γ)
          (euler1DEntropyVar γ) (kepecFlux1D γ) (fun j ↦ u j t))
          (fun j ↦ euler1DEntropyVar γ (u j t)) R
          (fun j ↦ euler1DRoeWaveSpeeds γ (rhoBar j) (velBar j) (pBar j)) jumpZ i -
        tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux γ) (euler1DEntropyFlux γ)
          (euler1DEntropyVar γ) (kepecFlux1D γ) (fun j ↦ u j t))
          (fun j ↦ euler1DEntropyVar γ (u j t)) R
          (fun j ↦ euler1DRoeWaveSpeeds γ (rhoBar j) (velBar j) (pBar j)) jumpZ (i - 1)) ≤ 0 := by
  obtain ⟨hdiff, hgrad⟩ := euler1DEntropy_hasFDerivAt hγ h0
  exact tecno4_semiDiscrete_entropy_stable (isEntropyConservativeFlux_kepecFlux1D hγ) hh
    hm2 hm1 h0 hp1 hp2 hode hdiff hgrad
    (euler1DRoeWaveSpeeds_nonneg γ (rhoBar i) (velBar i) (pBar i))
    (euler1DRoeWaveSpeeds_nonneg γ (rhoBar (i - 1)) (velBar (i - 1)) (pBar (i - 1))) hsp_i hsp_im1
/-- Semi-discrete 4th-order TeCNO entropy stability for 1D Euler KEPEC with Rusanov dissipation. -/
theorem euler1D_kepec_tecno4_rusanov_entropy_stable {γ : ℝ} (hγ : 1 < γ)
    {u : ℤ → ℝ → Fin 3 → ℝ} {i : ℤ} {t h : ℝ} (hh : 0 < h)
    {R : ℤ → Matrix (Fin 3) (Fin 3) ℝ} {rhoBar velBar pBar : ℤ → ℝ} {jumpZ : ℤ → Fin 3 → ℝ}
    (hm2 : u (i - 2) t ∈ euler1DAdmissibleSet) (hm1 : u (i - 1) t ∈ euler1DAdmissibleSet)
    (h0 : u i t ∈ euler1DAdmissibleSet) (hp1 : u (i + 1) t ∈ euler1DAdmissibleSet)
    (hp2 : u (i + 2) t ∈ euler1DAdmissibleSet)
    (hode : HasDerivAt (u i) (-(h⁻¹ •
      (tecnoFlux (ecFlux4 (kepecFlux1D γ) (fun j ↦ u j t)) R
          (fun j ↦ euler1DRusanovWaveSpeeds γ (rhoBar j) (velBar j) (pBar j)) jumpZ i -
        tecnoFlux (ecFlux4 (kepecFlux1D γ) (fun j ↦ u j t)) R
          (fun j ↦ euler1DRusanovWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
          jumpZ (i - 1)))) t)
    (hsp_i : HasVecSignProperty
      ((R i)ᵀ *ᵥ ifaceJump (fun j ↦ euler1DEntropyVar γ (u j t)) i) (jumpZ i))
    (hsp_im1 : HasVecSignProperty ((R (i - 1))ᵀ *ᵥ
      ifaceJump (fun j ↦ euler1DEntropyVar γ (u j t)) (i - 1)) (jumpZ (i - 1))) :
    ∃ dη : ℝ, HasDerivAt (fun τ ↦ euler1DEntropy γ (u i τ)) dη t ∧ dη + h⁻¹ *
      (tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux γ) (euler1DEntropyFlux γ)
          (euler1DEntropyVar γ) (kepecFlux1D γ) (fun j ↦ u j t))
          (fun j ↦ euler1DEntropyVar γ (u j t)) R
          (fun j ↦ euler1DRusanovWaveSpeeds γ (rhoBar j) (velBar j) (pBar j)) jumpZ i -
        tecnoEntropyFlux (ecEntropyFlux4 (euler1DFlux γ) (euler1DEntropyFlux γ)
          (euler1DEntropyVar γ) (kepecFlux1D γ) (fun j ↦ u j t))
          (fun j ↦ euler1DEntropyVar γ (u j t)) R
          (fun j ↦ euler1DRusanovWaveSpeeds γ (rhoBar j) (velBar j) (pBar j))
          jumpZ (i - 1)) ≤ 0 := by
  obtain ⟨hdiff, hgrad⟩ := euler1DEntropy_hasFDerivAt hγ h0
  exact tecno4_semiDiscrete_entropy_stable (isEntropyConservativeFlux_kepecFlux1D hγ) hh
    hm2 hm1 h0 hp1 hp2 hode hdiff hgrad
    (euler1DRusanovWaveSpeeds_nonneg γ (rhoBar i) (velBar i) (pBar i))
    (euler1DRusanovWaveSpeeds_nonneg γ (rhoBar (i - 1)) (velBar (i - 1)) (pBar (i - 1)))
    hsp_i hsp_im1
/-- Non-vacuity witness on a Modified Sod step profile (`modSodLeftCons` for `j ≤ 0`,
`modSodRightCons` for `0 < j`): admissible everywhere with exact `ecFlux4` local balance. -/
theorem modSod_ecFlux4_entropy_balance_witness :
    let u : ℤ → Fin 3 → ℝ := fun j ↦ if j ≤ 0 then modSodLeftCons else modSodRightCons
    (∀ j : ℤ, u j ∈ euler1DAdmissibleSet) ∧ modSodLeftCons ≠ modSodRightCons ∧
      euler1DEntropyVar airGamma (u 0) ⬝ᵥ
          (ecFlux4 (kepecFlux1D airGamma) u 0 - ecFlux4 (kepecFlux1D airGamma) u (-1)) =
        ecEntropyFlux4 (euler1DFlux airGamma) (euler1DEntropyFlux airGamma)
            (euler1DEntropyVar airGamma) (kepecFlux1D airGamma) u 0 -
          ecEntropyFlux4 (euler1DFlux airGamma) (euler1DEntropyFlux airGamma)
            (euler1DEntropyVar airGamma) (kepecFlux1D airGamma) u (-1) := by
  intro u
  have hadm : ∀ j : ℤ, u j ∈ euler1DAdmissibleSet := fun j ↦ by
    dsimp only [u]; split_ifs
    · exact modSod_tadmor_jump_witness.1
    · exact modSod_tadmor_jump_witness.2.1
  have hbal := ecFlux4_local_entropy_balance (isEntropyConservativeFlux_kepecFlux1D airGamma_gt_one)
    (hadm (0 - 2)) (hadm (0 - 1)) (hadm 0) (hadm (0 + 1)) (hadm (0 + 2))
  rw [show (0 : ℤ) - 1 = -1 by ring] at hbal
  exact ⟨hadm, modSod_tadmor_jump_witness.2.2.1, hbal⟩

end Papers.arxiv_2403_14848
