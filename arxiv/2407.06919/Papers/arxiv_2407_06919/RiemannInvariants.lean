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

public import Papers.arxiv_2407_06919.CharacteristicFields

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Primary Riemann Invariants for Transport and Acoustic Waves

Formalizes the primary Riemann invariant candidate functions (`\eqref{eq:RiemannInvariants}`),
their Fréchet derivatives, and Parts 1–2 of Proposition 3.3 (,
`\eqref{eq:RiemannInvariants-transport}`, `\eqref{eq:RiemannInvariants-transport-other}`,
`\eqref{eq:RiemannInvariants-acoustic}`, `\eqref{eq:RiemannInvariants-acoustic-other}`) in
Section 3.3 of Hantke, Müller, Sikstel, and Thein (`arXiv:2407.06919v1`) under standard Lean
axioms. Part 3 (material waves, coupling erratum, additional invariants `(a)`–`(d)`, and
completeness) is formalized in `Papers/arxiv_2407_06919/MaterialRiemannInvariants.lean`.

## Main declarations and source correspondence

* : `riemannPsiTransport`, `riemannPsiAlpha`,
  `riemannPsiAcoustic` (using `ConservationLaw.rarefactionIntegral`),
  `hasFDerivAt_riemannPsiTransport`, `hasFDerivAt_riemannPsiAlpha`,
  `hasFDerivAt_riemannPsiAcoustic`.
*  (Part 1, transport waves): `TransportRiemannIdx`,
  `card_transportRiemannIdx`, `transportRiemannInv`, `riemannInvariants_transport`,
  `linearIndependent_fderiv_transportRiemannInv`, `riemannInv_transport_normalVel`,
  `riemannInv_transport_otherVel`, `riemannInv_transport_pressure`.
*  (Part 2, acoustic waves): `AcousticRiemannIdx`,
  `card_acousticRiemannIdx`, `acousticRiemannInv`, `riemannInvariants_acoustic`,
  `linearIndependent_fderiv_acousticRiemannInv`, `riemannInv_acoustic_otherVel`,
  `riemannInv_acoustic_otherPressure`.

## Formalization Notes

None (see `Papers/arxiv_2407_06919/MaterialRiemannInvariants.lean` for Proposition 3.3 Part 3).
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Primary Riemann invariant candidate functions and Fréchet derivatives -/

section PrimaryRiemannFunctions

/-- Tangential velocity component $\Psi_{j,l}(\mathbf{w}) = \langle \mathbf{v}_j, \mathbf{t}_l
\rangle$ for phase $j \in \{1,\ldots,K\}$ and tangent direction $l \in \{1,\ldots,d-1\}$. -/
def riemannPsiTransport {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (j : Fin K) (l : Fin (d - 1)) (w : PrimitiveVec K d) : ℝ :=
  inner ℝ (primVecVel w j) (t l)

theorem riemannPsiTransport_def {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (j : Fin K) (l : Fin (d - 1)) (w : PrimitiveVec K d) :
    riemannPsiTransport t j l w = inner ℝ (primVecVel w j) (t l) := rfl

/-- Volume fraction function $\Psi_{I,j}(\mathbf{w}) = \alpha_j$ for $j \in \{1,\ldots,K-1\}$. -/
def riemannPsiAlpha {K d : ℕ} (j : Fin (K - 1)) (w : PrimitiveVec K d) : ℝ :=
  primVecAlphaInit w j

theorem riemannPsiAlpha_def {K d : ℕ} (j : Fin (K - 1)) (w : PrimitiveVec K d) :
    riemannPsiAlpha j w = primVecAlphaInit w j := rfl

/-- Barotropic acoustic Riemann invariant candidate
$\Psi_{j,\pm}(\mathbf{w}) = v_{j,n} \pm \int_{\rho_{0,j}}^{\rho_j} \frac{\bar{c}_j(s)}{s}\,ds$
for phase $j \in \{1,\ldots,K\}$ and sign $\mathrm{sgn} \in \{+1, -1\}$. -/
def riemannPsiAcoustic {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (ρ₀ : Fin K → ℝ) (j : Fin K) (sgn : ℝ)
    (w : PrimitiveVec K d) : ℝ :=
  phasicNormalVel (primVecVel w j) n +
    sgn * ConservationLaw.rarefactionIntegral (eos j).pressureDeriv (ρ₀ j) (primVecRho w j)

theorem riemannPsiAcoustic_def {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (ρ₀ : Fin K → ℝ) (j : Fin K) (sgn : ℝ)
    (w : PrimitiveVec K d) :
    riemannPsiAcoustic eos n ρ₀ j sgn w =
      phasicNormalVel (primVecVel w j) n +
        sgn * ConservationLaw.rarefactionIntegral (eos j).pressureDeriv (ρ₀ j) (primVecRho w j) :=
  rfl

/-- Fréchet derivative of `riemannPsiTransport t j l` on `PrimitiveVec K d`. -/
theorem hasFDerivAt_riemannPsiTransport {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (j : Fin K) (l : Fin (d - 1))
    (w : PrimitiveVec K d) :
    HasFDerivAt (riemannPsiTransport t j l) ((innerSL ℝ (t l)).comp (primVecVelFDeriv j)) w := by
  have hfun : riemannPsiTransport t j l = (innerSL ℝ (t l)) ∘ (fun x ↦ primVecVel x j) := by
    ext x; simp [riemannPsiTransport_def, real_inner_comm]
  rw [hfun]; exact (innerSL ℝ (t l)).hasFDerivAt.comp w (hasFDerivAt_primVecVel w j)

/-- Fréchet derivative of `riemannPsiAlpha j` on `PrimitiveVec K d`. -/
theorem hasFDerivAt_riemannPsiAlpha {K d : ℕ} (j : Fin (K - 1)) (w : PrimitiveVec K d) :
    HasFDerivAt (riemannPsiAlpha (K := K) (d := d) j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (K - 1) ↦ ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (Fin (K - 1) → ℝ) (Fin K → EuclideanSpace ℝ (Fin d) × ℝ)))
      w := by
  have hfun : riemannPsiAlpha (K := K) (d := d) j =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (K - 1) ↦ ℝ) j) ∘
        (primVecAlphaInit (K := K) (d := d)) := rfl
  rw [hfun]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (K - 1) ↦ ℝ) j).hasFDerivAt.comp w
    (hasFDerivAt_primVecAlphaInit w)

private theorem hasDerivAt_rarefactionIntegral_eos {eos : BarotropicEos} {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (fun s ↦ ConservationLaw.rarefactionIntegral eos.pressureDeriv r₀ s)
      (eos.soundSpeed r / r) r := by
  have hp'_cont : ContinuousOn eos.pressureDeriv (Ioi 0) :=
    fun s hs ↦ (eos.hasDerivAt_pressureDeriv s hs).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun s ↦ Real.sqrt (eos.pressureDeriv s) / s) (Ioi 0) :=
    hp'_cont.sqrt.div continuousOn_id fun _ hs ↦ (Set.mem_Ioi.1 hs).ne'
  have hint : IntervalIntegrable (fun s ↦ Real.sqrt (eos.pressureDeriv s) / s)
      MeasureTheory.volume r₀ r := by
    refine (hg_cont.mono ?_).intervalIntegrable
    intro s hs
    rcases le_total r₀ r with h | h
    · rw [uIcc_of_le h] at hs; exact hr₀.trans_le hs.1
    · rw [uIcc_of_ge h] at hs; exact hr.trans_le hs.1
  have hcont_at : ContinuousAt (fun s ↦ Real.sqrt (eos.pressureDeriv s) / s) r :=
    hg_cont.continuousAt (Ioi_mem_nhds hr)
  have hmeas := hg_cont.stronglyMeasurableAtFilter isOpen_Ioi (μ := MeasureTheory.volume) r hr
  have hftc := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  have hfun : (fun s ↦ ConservationLaw.rarefactionIntegral eos.pressureDeriv r₀ s) =
      fun s ↦ ∫ u in r₀..s, Real.sqrt (eos.pressureDeriv u) / u := by
    ext s; exact ConservationLaw.rarefactionIntegral_def eos.pressureDeriv r₀ s
  rw [hfun, BarotropicEos.soundSpeed_def, ConservationLaw.soundSpeed_def]
  exact hftc

/-- Fréchet derivative of `riemannPsiAcoustic eos n ρ₀ j sgn` at any state `w` with positive
density `primVecRho w j > 0` and positive reference density `ρ₀ j > 0`. -/
theorem hasFDerivAt_riemannPsiAcoustic {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (ρ₀ : Fin K → ℝ) (j : Fin K) (sgn : ℝ)
    (w : PrimitiveVec K d) (hρ₀ : 0 < ρ₀ j) (hρ : 0 < primVecRho w j) :
    HasFDerivAt (riemannPsiAcoustic eos n ρ₀ j sgn)
      ((innerSL ℝ n).comp (primVecVelFDeriv j) +
        (sgn * ((eos j).soundSpeed (primVecRho w j) / primVecRho w j)) • primVecRhoFDeriv j) w := by
  have hvel : HasFDerivAt (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x j) n)
      ((innerSL ℝ n).comp (primVecVelFDeriv j)) w := by
    have hf : (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x j) n) =
        (innerSL ℝ n) ∘ (fun x : PrimitiveVec K d ↦ primVecVel x j) := by
      ext x; simp [phasicNormalVel_def, real_inner_comm]
    rw [hf]; exact (innerSL ℝ n).hasFDerivAt.comp w (hasFDerivAt_primVecVel w j)
  have hrare : HasFDerivAt
      (fun x : PrimitiveVec K d ↦
        sgn * ConservationLaw.rarefactionIntegral (eos j).pressureDeriv (ρ₀ j) (primVecRho x j))
      ((sgn * ((eos j).soundSpeed (primVecRho w j) / primVecRho w j)) • primVecRhoFDeriv j) w := by
    refine (((hasDerivAt_rarefactionIntegral_eos hρ₀ hρ).comp_hasFDerivAt w
      (hasFDerivAt_primVecRho w j)).const_mul sgn).congr_fderiv
      (ContinuousLinearMap.ext fun dw ↦ ?_)
    simp only [smul_apply, primVecRhoFDeriv_apply, smul_eq_mul]; ring
  exact hvel.add hrare

end PrimaryRiemannFunctions

/-! ### Shared perturbation evaluation helpers for gradient linear independence -/

section PerturbationHelpers

private theorem card_subtype_ne_elem {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    Fintype.card { x : α // x ≠ x₀ } = Fintype.card α - 1 := by
  let instU : Unique { x : α // x = x₀ } := ⟨⟨⟨x₀, rfl⟩⟩, fun y ↦ Subtype.ext y.2⟩
  rw [Fintype.card_subtype_compl]
  exact congr_arg (Fintype.card α - ·) (@Fintype.card_unique _ instU inferInstance)

private theorem fderiv_psiTransport_tangent {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d)
    (j j₀ : Fin K) (l l₀ : Fin (d - 1)) (ht_orth : Orthonormal ℝ t) :
    fderiv ℝ (riemannPsiTransport t j l) w (0, fun m ↦ (if m = j₀ then t l₀ else 0, 0)) =
      if j = j₀ ∧ l = l₀ then 1 else 0 := by
  rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, primVecVelFDeriv_apply]
  by_cases hj : j = j₀
  · subst hj; simp only [↓reduceIte, true_and]
    exact (orthonormal_iff_ite.1 ht_orth) l l₀
  · simp [hj]

private theorem fderiv_psiAlpha_tangent {K d : ℕ} (j : Fin (K - 1)) (w : PrimitiveVec K d)
    (v : Fin K → EuclideanSpace ℝ (Fin d) × ℝ) :
    fderiv ℝ (riemannPsiAlpha (K := K) (d := d) j) w (0, v) = 0 := by
  rw [(hasFDerivAt_riemannPsiAlpha j w).fderiv]; simp

private theorem fderiv_psiAcoustic_tangent {K d : ℕ} (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))
    (ρ₀ : Fin K → ℝ) (w : PrimitiveVec K d) (j j₀ : Fin K) (l₀ : Fin (d - 1)) (sgn : ℝ)
    (ht_n : ∀ m, inner ℝ (t m) n = 0) (hρ₀ : 0 < ρ₀ j) (hρ : 0 < primVecRho w j) :
    fderiv ℝ (riemannPsiAcoustic eos n ρ₀ j sgn) w
      (0, fun m ↦ (if m = j₀ then t l₀ else 0, 0)) = 0 := by
  rw [(hasFDerivAt_riemannPsiAcoustic eos n ρ₀ j sgn w hρ₀ hρ).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    primVecVelFDeriv_apply, primVecRhoFDeriv_apply, smul_eq_mul, mul_zero, add_zero]
  by_cases hj : j = j₀
  · subst hj; simp only [↓reduceIte]; rw [real_inner_comm]; exact ht_n l₀
  · simp [hj]

private theorem fderiv_psiAcoustic_alpha {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (ρ₀ : Fin K → ℝ) (j : Fin K) (sgn : ℝ)
    (w : PrimitiveVec K d) (dα : Fin (K - 1) → ℝ)
    (hρ₀ : 0 < ρ₀ j) (hρ : 0 < primVecRho w j) :
    fderiv ℝ (riemannPsiAcoustic eos n ρ₀ j sgn) w (dα, fun _ ↦ (0, 0)) = 0 := by
  rw [(hasFDerivAt_riemannPsiAcoustic eos n ρ₀ j sgn w hρ₀ hρ).fderiv]; simp

private theorem fderiv_psiAcoustic_normal {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (ρ₀ : Fin K → ℝ) (j j₀ : Fin K) (sgn : ℝ)
    (w : PrimitiveVec K d) (hn : ‖n‖ = 1) (hρ₀ : 0 < ρ₀ j) (hρ : 0 < primVecRho w j) :
    fderiv ℝ (riemannPsiAcoustic eos n ρ₀ j sgn) w
      (0, fun m ↦ (if m = j₀ then n else 0, 0)) = if j = j₀ then 1 else 0 := by
  rw [(hasFDerivAt_riemannPsiAcoustic eos n ρ₀ j sgn w hρ₀ hρ).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    primVecVelFDeriv_apply, primVecRhoFDeriv_apply, smul_eq_mul, mul_zero, add_zero]
  by_cases hj : j = j₀
  · subst hj; simp [hn]
  · simp [hj]

private theorem fderiv_psiAcoustic_density {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (ρ₀ : Fin K → ℝ) (j j₀ : Fin K) (sgn : ℝ)
    (w : PrimitiveVec K d) (hρ₀ : 0 < ρ₀ j) (hρ : 0 < primVecRho w j) :
    fderiv ℝ (riemannPsiAcoustic eos n ρ₀ j sgn) w
      (0, fun m ↦ (0, if m = j₀ then 1 else 0)) =
      if j = j₀ then sgn * ((eos j).soundSpeed (primVecRho w j) / primVecRho w j) else 0 := by
  rw [(hasFDerivAt_riemannPsiAcoustic eos n ρ₀ j sgn w hρ₀ hρ).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    primVecVelFDeriv_apply, primVecRhoFDeriv_apply, inner_zero_right, smul_eq_mul, zero_add]
  by_cases hj : j = j₀
  · subst hj; simp
  · simp [hj]

end PerturbationHelpers

/-! ### Part 1: Riemann invariants for tangential transport waves -/

section TransportRiemannInvariants

/-- Index type for the $K(d+2) - 2$ primary Riemann invariants of the $(k, i)$-th transport
characteristic field: all $\Psi_{j,l}$ with $(j, l) \neq (k, i)$, all $\Psi_{I,j}$, and all
$\Psi_{j,\pm}$. -/
abbrev TransportRiemannIdx (K d : ℕ) (k : Fin K) (i : Fin (d - 1)) :=
  { p : Fin K × Fin (d - 1) // p ≠ (k, i) } ⊕ Fin (K - 1) ⊕ (Fin K × Bool)

/-- Cardinality of `TransportRiemannIdx K d k i` is $K(d + 2) - 2$ for $K \ge 1$ and $d \ge 2$. -/
theorem card_transportRiemannIdx {K d : ℕ} (hK : 1 ≤ K) (k : Fin K) (i : Fin (d - 1)) :
    Fintype.card (TransportRiemannIdx K d k i) = K * (d + 2) - 2 := by
  have hd : 2 ≤ d := by have := i.isLt; omega
  have hd1 : 1 ≤ d := by omega
  have h1 : 1 ≤ K * (d - 1) := Nat.mul_pos hK (by omega)
  have h2 : 2 ≤ K * (d + 2) := by nlinarith
  simp only [Fintype.card_sum, card_subtype_ne_elem, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  zify [hK, hd1, h1, h2]; ring

/-- Family of $K(d+2) - 2$ Riemann invariant functions for the $(k, i)$-th transport wave. -/
def transportRiemannInv {K d : ℕ} (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))
    (ρ₀ : Fin K → ℝ) (k : Fin K) (i : Fin (d - 1)) :
    TransportRiemannIdx K d k i → PrimitiveVec K d → ℝ
  | Sum.inl ⟨(j, l), _⟩ => riemannPsiTransport t j l
  | Sum.inr (Sum.inl j) => riemannPsiAlpha j
  | Sum.inr (Sum.inr (j, b)) => riemannPsiAcoustic eos n ρ₀ j (if b then 1 else -1)

/-- Every function in `transportRiemannInv` has zero directional derivative along
`rightTransportVec_primVec t k i` when $\mathbf{t}$ is an orthonormal tangent frame orthogonal to
$\mathbf{n}$. -/
theorem riemannInvariants_transport {K d : ℕ} (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))
    (ρ₀ : Fin K → ℝ) (w : PrimitiveVec K d) (k : Fin K) (i : Fin (d - 1))
    (ht_n : ∀ m, inner ℝ (t m) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ₀ : ∀ m, 0 < ρ₀ m) (hρ : ∀ m, 0 < primVecRho w m)
    (idx : TransportRiemannIdx K d k i) :
    fderiv ℝ (transportRiemannInv eos t n ρ₀ k i idx) w (rightTransportVec_primVec t k i) = 0 := by
  rcases idx with ⟨⟨j, l⟩, hne⟩ | j | ⟨j, b⟩
  · dsimp only [transportRiemannInv]
    rw [rightTransportVec_primVec_def, fderiv_psiTransport_tangent t w j k l i ht_orth,
      ite_eq_right]
    rintro ⟨rfl, rfl⟩; exact hne rfl
  · dsimp only [transportRiemannInv]
    rw [rightTransportVec_primVec_def, fderiv_psiAlpha_tangent]
  · dsimp only [transportRiemannInv]
    rw [rightTransportVec_primVec_def]
    exact fderiv_psiAcoustic_tangent eos t n ρ₀ w j k i _ ht_n (hρ₀ j) (hρ j)

/-- Linear independence of the $K(d+2) - 2$ Fréchet derivatives of `transportRiemannInv` over
$\mathbb{R}$. -/
theorem linearIndependent_fderiv_transportRiemannInv {K d : ℕ} (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))
    (ρ₀ : Fin K → ℝ) (w : PrimitiveVec K d) (k : Fin K) (i : Fin (d - 1))
    (hn : ‖n‖ = 1) (ht_n : ∀ m, inner ℝ (t m) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ₀ : ∀ m, 0 < ρ₀ m) (hρ : ∀ m, 0 < primVecRho w m) :
    LinearIndependent ℝ (fun idx : TransportRiemannIdx K d k i ↦
      fderiv ℝ (transportRiemannInv eos t n ρ₀ k i idx) w) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha idx
  have h_eval : ∀ dw : PrimitiveVec K d,
      ∑ idx', a idx' * fderiv ℝ (transportRiemannInv eos t n ρ₀ k i idx') w dw = 0 := by
    intro dw
    have h0 := congr_arg (fun L : PrimitiveVec K d →L[ℝ] ℝ ↦ L dw) ha
    simpa [sum_apply, smul_apply, smul_eq_mul] using h0
  rcases idx with ⟨⟨j₀, l₀⟩, hne⟩ | j₀ | ⟨j₀, b₀⟩
  · let dw : PrimitiveVec K d := (0, fun m ↦ (if m = j₀ then t l₀ else 0, 0))
    have h0 := h_eval dw
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
    have s1 : (∑ p : { p : Fin K × Fin (d - 1) // p ≠ (k, i) },
        a (Sum.inl p) * fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inl p)) w dw) =
        a (Sum.inl ⟨(j₀, l₀), hne⟩) := by
      rw [Finset.sum_eq_single ⟨(j₀, l₀), hne⟩]
      · dsimp only [transportRiemannInv]
        rw [fderiv_psiTransport_tangent t w j₀ j₀ l₀ l₀ ht_orth]; simp
      · rintro ⟨⟨j, l⟩, hne'⟩ _ hneq
        dsimp only [transportRiemannInv]
        rw [fderiv_psiTransport_tangent t w j j₀ l l₀ ht_orth]
        have hpair : ¬(j = j₀ ∧ l = l₀) := fun ⟨hj, hl⟩ ↦ hneq (Subtype.ext (Prod.ext hj hl))
        simp [hpair]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have s2 : (∑ j : Fin (K - 1),
        a (Sum.inr (Sum.inl j)) *
          fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inr (Sum.inl j))) w dw) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [transportRiemannInv]; rw [fderiv_psiAlpha_tangent, mul_zero]
    have s3 : (∑ jb : Fin K × Bool,
        a (Sum.inr (Sum.inr jb)) *
          fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inr (Sum.inr jb))) w dw) = 0 := by
      refine Finset.sum_eq_zero fun ⟨j, b⟩ _ ↦ ?_
      dsimp only [transportRiemannInv]
      rw [fderiv_psiAcoustic_tangent eos t n ρ₀ w j j₀ l₀ _ ht_n (hρ₀ j) (hρ j), mul_zero]
    rw [s1, s2, s3, add_zero, add_zero] at h0; exact h0
  · let dw : PrimitiveVec K d := (Pi.single j₀ 1, fun _ ↦ (0, 0))
    have h0 := h_eval dw
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
    have s1 : (∑ p : { p : Fin K × Fin (d - 1) // p ≠ (k, i) },
        a (Sum.inl p) * fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inl p)) w dw) = 0 := by
      refine Finset.sum_eq_zero fun ⟨⟨j, l⟩, _⟩ _ ↦ ?_
      dsimp only [transportRiemannInv]
      rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv]; simp [dw]
    have s2 : (∑ j : Fin (K - 1),
        a (Sum.inr (Sum.inl j)) *
          fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inr (Sum.inl j))) w dw) =
        a (Sum.inr (Sum.inl j₀)) := by
      rw [Finset.sum_eq_single j₀]
      · dsimp only [transportRiemannInv]; rw [(hasFDerivAt_riemannPsiAlpha j₀ w).fderiv]; simp [dw]
      · intro j _ hj; dsimp only [transportRiemannInv]
        rw [(hasFDerivAt_riemannPsiAlpha j w).fderiv]; simp [dw, hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have s3 : (∑ jb : Fin K × Bool,
        a (Sum.inr (Sum.inr jb)) *
          fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inr (Sum.inr jb))) w dw) = 0 := by
      refine Finset.sum_eq_zero fun ⟨j, b⟩ _ ↦ ?_
      dsimp only [transportRiemannInv]
      rw [fderiv_psiAcoustic_alpha eos n ρ₀ j _ w _ (hρ₀ j) (hρ j), mul_zero]
    rw [s1, s2, s3, zero_add, add_zero] at h0; exact h0
  · let dw_v : PrimitiveVec K d := (0, fun m ↦ (if m = j₀ then n else 0, 0))
    let dw_ρ : PrimitiveVec K d := (0, fun m ↦ (0, if m = j₀ then 1 else 0))
    have hv0 := h_eval dw_v
    have hρ0 := h_eval dw_ρ
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hv0 hρ0
    have sv1 : (∑ p : { p : Fin K × Fin (d - 1) // p ≠ (k, i) },
        a (Sum.inl p) * fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inl p)) w dw_v) = 0 := by
      refine Finset.sum_eq_zero fun ⟨⟨j, l⟩, _⟩ _ ↦ ?_
      dsimp only [transportRiemannInv]
      rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv]
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, primVecVelFDeriv_apply, dw_v]
      by_cases hj : j = j₀
      · subst hj; simp only [↓reduceIte]; rw [ht_n l, mul_zero]
      · simp [hj]
    have sv2 : (∑ j : Fin (K - 1),
        a (Sum.inr (Sum.inl j)) *
          fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inr (Sum.inl j))) w dw_v) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [transportRiemannInv]; rw [fderiv_psiAlpha_tangent, mul_zero]
    have sv3 : (∑ jb : Fin K × Bool,
        a (Sum.inr (Sum.inr jb)) *
          fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inr (Sum.inr jb))) w dw_v) =
        a (Sum.inr (Sum.inr (j₀, true))) + a (Sum.inr (Sum.inr (j₀, false))) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j₀]
      · simp only [Fintype.sum_bool, transportRiemannInv]
        rw [fderiv_psiAcoustic_normal eos n ρ₀ j₀ j₀ _ w hn (hρ₀ j₀) (hρ j₀),
          fderiv_psiAcoustic_normal eos n ρ₀ j₀ j₀ _ w hn (hρ₀ j₀) (hρ j₀)]
        simp
      · intro j _ hj
        simp only [Fintype.sum_bool, transportRiemannInv]
        rw [fderiv_psiAcoustic_normal eos n ρ₀ j j₀ _ w hn (hρ₀ j) (hρ j),
          fderiv_psiAcoustic_normal eos n ρ₀ j j₀ _ w hn (hρ₀ j) (hρ j)]
        simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have sρ1 : (∑ p : { p : Fin K × Fin (d - 1) // p ≠ (k, i) },
        a (Sum.inl p) * fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inl p)) w dw_ρ) = 0 := by
      refine Finset.sum_eq_zero fun ⟨⟨j, l⟩, _⟩ _ ↦ ?_
      dsimp only [transportRiemannInv]
      rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv]; simp [dw_ρ]
    have sρ2 : (∑ j : Fin (K - 1),
        a (Sum.inr (Sum.inl j)) *
          fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inr (Sum.inl j))) w dw_ρ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [transportRiemannInv]; rw [fderiv_psiAlpha_tangent, mul_zero]
    have sρ3 : (∑ jb : Fin K × Bool,
        a (Sum.inr (Sum.inr jb)) *
          fderiv ℝ (transportRiemannInv eos t n ρ₀ k i (Sum.inr (Sum.inr jb))) w dw_ρ) =
        ((eos j₀).soundSpeed (primVecRho w j₀) / primVecRho w j₀) *
          (a (Sum.inr (Sum.inr (j₀, true))) - a (Sum.inr (Sum.inr (j₀, false)))) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j₀]
      · simp only [Fintype.sum_bool, transportRiemannInv]
        rw [fderiv_psiAcoustic_density eos n ρ₀ j₀ j₀ _ w (hρ₀ j₀) (hρ j₀),
          fderiv_psiAcoustic_density eos n ρ₀ j₀ j₀ _ w (hρ₀ j₀) (hρ j₀)]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      · intro j _ hj
        simp only [Fintype.sum_bool, transportRiemannInv]
        rw [fderiv_psiAcoustic_density eos n ρ₀ j j₀ _ w (hρ₀ j) (hρ j),
          fderiv_psiAcoustic_density eos n ρ₀ j j₀ _ w (hρ₀ j) (hρ j)]
        simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [sv1, sv2, sv3, zero_add, zero_add] at hv0
    rw [sρ1, sρ2, sρ3, zero_add, zero_add] at hρ0
    have hc_div : (eos j₀).soundSpeed (primVecRho w j₀) / primVecRho w j₀ ≠ 0 :=
      (div_pos ((eos j₀).soundSpeed_pos (hρ j₀)) (hρ j₀)).ne'
    have hdiff : a (Sum.inr (Sum.inr (j₀, true))) - a (Sum.inr (Sum.inr (j₀, false))) = 0 :=
      (mul_eq_zero.1 hρ0).resolve_left hc_div
    cases b₀ <;> simp <;> linarith

/-- Additional Riemann invariant $\Psi = v_{k,n} = \lambda_{k,i}$ for the $(k, i)$-th transport
wave (`\eqref{eq:RiemannInvariants-transport-other}`). -/
theorem riemannInv_transport_normalVel {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d)
    (k : Fin K) (i : Fin (d - 1)) (ht_n : inner ℝ (t i) n = 0) :
    (fderiv ℝ (fun x : PrimitiveVec K d ↦ phasicNormalVel (primVecVel x k) n) w)
      (rightTransportVec_primVec t k i) = 0 :=
  transportField_linearlyDegenerate n t w k i ht_n

/-- Additional Riemann invariants $\Psi = v_{l,j}$ ($l \neq k$, $j \in \{1,\ldots,d\}$) for the
$(k, i)$-th transport wave (`\eqref{eq:RiemannInvariants-transport-other}`). -/
theorem riemannInv_transport_otherVel {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (w : PrimitiveVec K d) (k l : Fin K) (i : Fin (d - 1)) (j : Fin d) (hlk : l ≠ k) :
    (fderiv ℝ (fun x : PrimitiveVec K d ↦ primVecVel x l j) w)
      (rightTransportVec_primVec t k i) = 0 := by
  let projJ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hf : (fun x : PrimitiveVec K d ↦ primVecVel x l j) = projJ ∘ (fun x ↦ primVecVel x l) := rfl
  rw [hf, (projJ.hasFDerivAt.comp w (hasFDerivAt_primVecVel w l)).fderiv]
  simp [hlk]

/-- Additional Riemann invariants $\Psi = p_l(\rho_l)$ ($l \in \{1,\ldots,K\}$) for the
$(k, i)$-th transport wave (`\eqref{eq:RiemannInvariants-transport-other}`). -/
theorem riemannInv_transport_pressure {K d : ℕ} (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : PrimitiveVec K d)
    (k l : Fin K) (i : Fin (d - 1)) (hρ : 0 < primVecRho w l) :
    (fderiv ℝ (fun x : PrimitiveVec K d ↦ (eos l).pressure (primVecRho x l)) w)
      (rightTransportVec_primVec t k i) = 0 := by
  change fderiv ℝ ((eos l).pressure ∘ fun x : PrimitiveVec K d ↦ primVecRho x l) w
    (rightTransportVec_primVec t k i) = 0
  rw [(((eos l).hasDerivAt_pressure (primVecRho w l) hρ).comp_hasFDerivAt w
    (hasFDerivAt_primVecRho w l)).fderiv]
  simp

end TransportRiemannInvariants

/-! ### Part 2: Riemann invariants for acoustic waves -/

section AcousticRiemannInvariants

/-- Index type for the $K(d+2) - 2$ primary Riemann invariants of the $(k, \star)$-th acoustic
characteristic field: all $\Psi_{j,l}$, all $\Psi_{I,j}$, and $\Psi_{j,\pm}$ with
$(j, \pm) \neq (k, \star)$. -/
abbrev AcousticRiemannIdx (K d : ℕ) (k : Fin K) (sgnStar : ℝ) :=
  (Fin K × Fin (d - 1)) ⊕ Fin (K - 1) ⊕
    { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) }

/-- Cardinality of `AcousticRiemannIdx K d k sgnStar` is $K(d + 2) - 2$ for $K \ge 1$, $d \ge 1$,
and $\mathrm{sgn}_\star \in \{1, -1\}$. -/
theorem card_acousticRiemannIdx {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d)
    (k : Fin K) (sgnStar : ℝ) (hsgn : sgnStar = 1 ∨ sgnStar = -1) :
    Fintype.card (AcousticRiemannIdx K d k sgnStar) = K * (d + 2) - 2 := by
  let bStar : Bool := decide (sgnStar = 1)
  have heq : ∀ p : Fin K × Bool,
      ((p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar)) ↔ p ≠ (k, bStar) := by
    rintro ⟨j, b⟩
    simp only [ne_eq, Prod.mk.injEq, bStar]
    rcases hsgn with rfl | rfl <;> cases b <;> simp <;> norm_num
  have hcard_sub : Fintype.card
      { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) } =
      K * 2 - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight heq), card_subtype_ne_elem]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h1 : 1 ≤ K * 2 := by nlinarith
  have h2 : 2 ≤ K * (d + 2) := by nlinarith
  simp only [Fintype.card_sum, hcard_sub, Fintype.card_prod, Fintype.card_fin]
  zify [hK, hd, h1, h2]; ring

/-- Family of $K(d+2) - 2$ Riemann invariant functions for the $(k, \mathrm{sgn}_\star)$-th
acoustic wave. -/
def acousticRiemannInv {K d : ℕ} (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))
    (ρ₀ : Fin K → ℝ) (k : Fin K) (sgnStar : ℝ) :
    AcousticRiemannIdx K d k sgnStar → PrimitiveVec K d → ℝ
  | Sum.inl (j, l) => riemannPsiTransport t j l
  | Sum.inr (Sum.inl j) => riemannPsiAlpha j
  | Sum.inr (Sum.inr ⟨(j, b), _⟩) => riemannPsiAcoustic eos n ρ₀ j (if b then 1 else -1)

/-- Every function in `acousticRiemannInv` has zero directional derivative along
`rightAcousticVec_primVec n ρ c k sgnStar` when $\mathrm{sgn}_\star \in \{1, -1\}$. -/
theorem riemannInvariants_acoustic {K d : ℕ} (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))
    (ρ₀ : Fin K → ℝ) (w : PrimitiveVec K d) (k : Fin K) (sgnStar : ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ m, inner ℝ (t m) n = 0)
    (hρ₀ : ∀ m, 0 < ρ₀ m) (hρ : ∀ m, 0 < primVecRho w m)
    (hsgn : sgnStar = 1 ∨ sgnStar = -1) (idx : AcousticRiemannIdx K d k sgnStar) :
    let ρ := primVecRho w
    let c : Fin K → ℝ := fun j ↦ (eos j).soundSpeed (ρ j)
    fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar idx) w
      (rightAcousticVec_primVec n ρ c k sgnStar) = 0 := by
  intro ρ c
  rcases idx with ⟨j, l⟩ | j | ⟨⟨j, b⟩, hne⟩
  · dsimp only [acousticRiemannInv]
    rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, primVecVelFDeriv_apply,
      rightAcousticVec_primVec_vel]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, inner_smul_right]; rw [ht_n l, mul_zero]
    · simp [hjk]
  · dsimp only [acousticRiemannInv]
    rw [rightAcousticVec_primVec_def, fderiv_psiAlpha_tangent]
  · dsimp only [acousticRiemannInv]
    rw [(hasFDerivAt_riemannPsiAcoustic eos n ρ₀ j (if b then 1 else -1) w (hρ₀ j) (hρ j)).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      primVecVelFDeriv_apply, primVecRhoFDeriv_apply, rightAcousticVec_primVec_vel,
      rightAcousticVec_primVec_rho, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_one, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow]
      have hsgn_opp : (if b then (1 : ℝ) else -1) = -sgnStar := by
        simp only [ne_eq, Prod.mk.injEq, true_and] at hne
        rcases hsgn with rfl | rfl <;> cases b <;> simp at hne ⊢
      rw [hsgn_opp]; dsimp only [ρ, c]; ring
    · simp [hjk]

/-- Linear independence of the $K(d+2) - 2$ Fréchet derivatives of `acousticRiemannInv` over
$\mathbb{R}$. -/
theorem linearIndependent_fderiv_acousticRiemannInv {K d : ℕ} (eos : Fin K → BarotropicEos)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d))
    (ρ₀ : Fin K → ℝ) (w : PrimitiveVec K d) (k : Fin K) (sgnStar : ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ m, inner ℝ (t m) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ₀ : ∀ m, 0 < ρ₀ m) (hρ : ∀ m, 0 < primVecRho w m)
    (hsgn : sgnStar = 1 ∨ sgnStar = -1) :
    LinearIndependent ℝ (fun idx : AcousticRiemannIdx K d k sgnStar ↦
      fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar idx) w) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha idx
  have h_eval : ∀ dw : PrimitiveVec K d,
      ∑ idx', a idx' * fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar idx') w dw = 0 := by
    intro dw
    have h0 := congr_arg (fun L : PrimitiveVec K d →L[ℝ] ℝ ↦ L dw) ha
    simpa [sum_apply, smul_apply, smul_eq_mul] using h0
  rcases idx with ⟨j₀, l₀⟩ | j₀ | ⟨⟨j₀, b₀⟩, hne₀⟩
  · let dw : PrimitiveVec K d := (0, fun m ↦ (if m = j₀ then t l₀ else 0, 0))
    have h0 := h_eval dw
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
    have s1 : (∑ p : Fin K × Fin (d - 1),
        a (Sum.inl p) * fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inl p)) w dw) =
        a (Sum.inl (j₀, l₀)) := by
      rw [Finset.sum_eq_single (j₀, l₀)]
      · dsimp only [acousticRiemannInv]
        rw [fderiv_psiTransport_tangent t w j₀ j₀ l₀ l₀ ht_orth]; simp
      · rintro ⟨j, l⟩ _ hneq
        dsimp only [acousticRiemannInv]
        rw [fderiv_psiTransport_tangent t w j j₀ l l₀ ht_orth]
        have hpair : ¬(j = j₀ ∧ l = l₀) := fun ⟨hj, hl⟩ ↦ hneq (Prod.ext hj hl)
        simp [hpair]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have s2 : (∑ j : Fin (K - 1),
        a (Sum.inr (Sum.inl j)) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inl j))) w dw) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [acousticRiemannInv]; rw [fderiv_psiAlpha_tangent, mul_zero]
    have s3 : (∑ p : { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) },
        a (Sum.inr (Sum.inr p)) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inr p))) w dw) = 0 := by
      refine Finset.sum_eq_zero fun ⟨⟨j, b⟩, _⟩ _ ↦ ?_
      dsimp only [acousticRiemannInv]
      rw [fderiv_psiAcoustic_tangent eos t n ρ₀ w j j₀ l₀ _ ht_n (hρ₀ j) (hρ j), mul_zero]
    rw [s1, s2, s3, add_zero, add_zero] at h0; exact h0
  · let dw : PrimitiveVec K d := (Pi.single j₀ 1, fun _ ↦ (0, 0))
    have h0 := h_eval dw
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
    have s1 : (∑ p : Fin K × Fin (d - 1),
        a (Sum.inl p) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inl p)) w dw) = 0 := by
      refine Finset.sum_eq_zero fun ⟨j, l⟩ _ ↦ ?_
      dsimp only [acousticRiemannInv]
      rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv]; simp [dw]
    have s2 : (∑ j : Fin (K - 1),
        a (Sum.inr (Sum.inl j)) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inl j))) w dw) =
        a (Sum.inr (Sum.inl j₀)) := by
      rw [Finset.sum_eq_single j₀]
      · dsimp only [acousticRiemannInv]; rw [(hasFDerivAt_riemannPsiAlpha j₀ w).fderiv]; simp [dw]
      · intro j _ hj; dsimp only [acousticRiemannInv]
        rw [(hasFDerivAt_riemannPsiAlpha j w).fderiv]; simp [dw, hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have s3 : (∑ p : { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) },
        a (Sum.inr (Sum.inr p)) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inr p))) w dw) = 0 := by
      refine Finset.sum_eq_zero fun ⟨⟨j, b⟩, _⟩ _ ↦ ?_
      dsimp only [acousticRiemannInv]
      rw [fderiv_psiAcoustic_alpha eos n ρ₀ j _ w _ (hρ₀ j) (hρ j), mul_zero]
    rw [s1, s2, s3, zero_add, add_zero] at h0; exact h0
  · let dw_v : PrimitiveVec K d := (0, fun m ↦ (if m = j₀ then n else 0, 0))
    let dw_ρ : PrimitiveVec K d := (0, fun m ↦ (0, if m = j₀ then 1 else 0))
    have hv0 := h_eval dw_v
    have hρ0 := h_eval dw_ρ
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hv0 hρ0
    have sv1 : (∑ p : Fin K × Fin (d - 1),
        a (Sum.inl p) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inl p)) w dw_v) = 0 := by
      refine Finset.sum_eq_zero fun ⟨j, l⟩ _ ↦ ?_
      dsimp only [acousticRiemannInv]
      rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv]
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, primVecVelFDeriv_apply, dw_v]
      by_cases hj : j = j₀
      · subst hj; simp only [↓reduceIte]; rw [ht_n l, mul_zero]
      · simp [hj]
    have sv2 : (∑ j : Fin (K - 1),
        a (Sum.inr (Sum.inl j)) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inl j))) w dw_v) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [acousticRiemannInv]; rw [fderiv_psiAlpha_tangent, mul_zero]
    have sρ1 : (∑ p : Fin K × Fin (d - 1),
        a (Sum.inl p) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inl p)) w dw_ρ) = 0 := by
      refine Finset.sum_eq_zero fun ⟨j, l⟩ _ ↦ ?_
      dsimp only [acousticRiemannInv]
      rw [(hasFDerivAt_riemannPsiTransport t j l w).fderiv]; simp [dw_ρ]
    have sρ2 : (∑ j : Fin (K - 1),
        a (Sum.inr (Sum.inl j)) *
          fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inl j))) w dw_ρ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [acousticRiemannInv]; rw [fderiv_psiAlpha_tangent, mul_zero]
    rw [sv1, sv2, zero_add, zero_add] at hv0
    by_cases hjk : j₀ = k
    · subst hjk
      have sv3 : (∑ p : { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (j₀, sgnStar) },
          a (Sum.inr (Sum.inr p)) *
            fderiv ℝ (acousticRiemannInv eos t n ρ₀ j₀ sgnStar (Sum.inr (Sum.inr p))) w dw_v) =
          a (Sum.inr (Sum.inr ⟨(j₀, b₀), hne₀⟩)) := by
        rw [Finset.sum_eq_single ⟨(j₀, b₀), hne₀⟩]
        · dsimp only [acousticRiemannInv]
          rw [fderiv_psiAcoustic_normal eos n ρ₀ j₀ j₀ _ w hn (hρ₀ j₀) (hρ j₀)]; simp
        · rintro ⟨⟨j, b⟩, hne⟩ _ hneq
          dsimp only [acousticRiemannInv]
          rw [fderiv_psiAcoustic_normal eos n ρ₀ j j₀ _ w hn (hρ₀ j) (hρ j)]
          by_cases hj : j = j₀
          · subst hj
            exfalso; apply hneq; apply Subtype.ext; ext
            · rfl
            · simp only [ne_eq, Prod.mk.injEq, true_and] at hne hne₀
              rcases hsgn with rfl | rfl <;> cases b <;> cases b₀ <;> simp at hne hne₀ ⊢
          · simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [sv3] at hv0; exact hv0
    · have hne_t : ((j₀, true).1, if true then (1 : ℝ) else -1) ≠ (k, sgnStar) := by simp [hjk]
      have hne_f : ((j₀, false).1, if false then (1 : ℝ) else -1) ≠ (k, sgnStar) := by simp [hjk]
      let pt : { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) } :=
        ⟨(j₀, true), hne_t⟩
      let pf : { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) } :=
        ⟨(j₀, false), hne_f⟩
      have sv3 : (∑ p : { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) },
          a (Sum.inr (Sum.inr p)) *
            fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inr p))) w dw_v) =
          a (Sum.inr (Sum.inr pt)) + a (Sum.inr (Sum.inr pf)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pt),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨by simp [pt, pf], Finset.mem_univ pf⟩)]
        have hrem : (∑ p ∈ (Finset.univ.erase pt).erase pf,
            a (Sum.inr (Sum.inr p)) *
              fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inr p))) w dw_v) =
            0 := by
          refine Finset.sum_eq_zero fun ⟨⟨j, b⟩, hne⟩ hp ↦ ?_
          simp only [Finset.mem_erase, ne_eq] at hp
          have hj : j ≠ j₀ := by
            intro h; subst h; cases b
            · exact hp.1 (Subtype.ext (Prod.ext rfl rfl))
            · exact hp.2.1 (Subtype.ext (Prod.ext rfl rfl))
          dsimp only [acousticRiemannInv]
          rw [fderiv_psiAcoustic_normal eos n ρ₀ j j₀ _ w hn (hρ₀ j) (hρ j)]
          simp [hj]
        rw [hrem, add_zero]
        dsimp only [pt, pf, acousticRiemannInv]
        rw [fderiv_psiAcoustic_normal eos n ρ₀ j₀ j₀ _ w hn (hρ₀ j₀) (hρ j₀),
          fderiv_psiAcoustic_normal eos n ρ₀ j₀ j₀ _ w hn (hρ₀ j₀) (hρ j₀)]
        simp
      have sρ3 : (∑ p : { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) },
          a (Sum.inr (Sum.inr p)) *
            fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inr p))) w dw_ρ) =
          ((eos j₀).soundSpeed (primVecRho w j₀) / primVecRho w j₀) *
            (a (Sum.inr (Sum.inr pt)) - a (Sum.inr (Sum.inr pf))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pt),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨by simp [pt, pf], Finset.mem_univ pf⟩)]
        have hrem : (∑ p ∈ (Finset.univ.erase pt).erase pf,
            a (Sum.inr (Sum.inr p)) *
              fderiv ℝ (acousticRiemannInv eos t n ρ₀ k sgnStar (Sum.inr (Sum.inr p))) w dw_ρ) =
            0 := by
          refine Finset.sum_eq_zero fun ⟨⟨j, b⟩, hne⟩ hp ↦ ?_
          simp only [Finset.mem_erase, ne_eq] at hp
          have hj : j ≠ j₀ := by
            intro h; subst h; cases b
            · exact hp.1 (Subtype.ext (Prod.ext rfl rfl))
            · exact hp.2.1 (Subtype.ext (Prod.ext rfl rfl))
          dsimp only [acousticRiemannInv]
          rw [fderiv_psiAcoustic_density eos n ρ₀ j j₀ _ w (hρ₀ j) (hρ j)]
          simp [hj]
        rw [hrem, add_zero]
        dsimp only [pt, pf, acousticRiemannInv]
        rw [fderiv_psiAcoustic_density eos n ρ₀ j₀ j₀ _ w (hρ₀ j₀) (hρ j₀),
          fderiv_psiAcoustic_density eos n ρ₀ j₀ j₀ _ w (hρ₀ j₀) (hρ j₀)]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      rw [sρ1, sρ2, sρ3, zero_add, zero_add] at hρ0
      rw [sv3] at hv0
      have hc_div : (eos j₀).soundSpeed (primVecRho w j₀) / primVecRho w j₀ ≠ 0 :=
        (div_pos ((eos j₀).soundSpeed_pos (hρ j₀)) (hρ j₀)).ne'
      have hdiff : a (Sum.inr (Sum.inr pt)) - a (Sum.inr (Sum.inr pf)) = 0 :=
        (mul_eq_zero.1 hρ0).resolve_left hc_div
      have hsub_eq : (⟨(j₀, b₀), hne₀⟩ :
          { p : Fin K × Bool // (p.1, if p.2 then (1 : ℝ) else -1) ≠ (k, sgnStar) }) =
          if b₀ then pt else pf := by cases b₀ <;> rfl
      rw [hsub_eq]; cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- Additional Riemann invariants $\Psi = v_{l,j}$ ($l \neq k$, $j \in \{1,\ldots,d\}$) for the
$(k, \mathrm{sgn}_\star)$-th acoustic wave (`\eqref{eq:RiemannInvariants-acoustic-other}`). -/
theorem riemannInv_acoustic_otherVel {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (w : PrimitiveVec K d) (k l : Fin K) (sgn : ℝ) (j : Fin d) (hlk : l ≠ k) :
    (fderiv ℝ (fun x : PrimitiveVec K d ↦ primVecVel x l j) w)
      (rightAcousticVec_primVec n ρ c k sgn) = 0 := by
  let projJ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hf : (fun x : PrimitiveVec K d ↦ primVecVel x l j) = projJ ∘ (fun x ↦ primVecVel x l) := rfl
  rw [hf, (projJ.hasFDerivAt.comp w (hasFDerivAt_primVecVel w l)).fderiv]
  simp [hlk]

/-- Additional Riemann invariants $\Psi = p_l(\rho_l)$ ($l \neq k$) for the
$(k, \mathrm{sgn}_\star)$-th acoustic wave (`\eqref{eq:RiemannInvariants-acoustic-other}`). -/
theorem riemannInv_acoustic_otherPressure {K d : ℕ} (eos : Fin K → BarotropicEos)
    (n : EuclideanSpace ℝ (Fin d)) (ρ c : Fin K → ℝ) (w : PrimitiveVec K d)
    (k l : Fin K) (sgn : ℝ) (hlk : l ≠ k) (hρ : 0 < primVecRho w l) :
    (fderiv ℝ (fun x : PrimitiveVec K d ↦ (eos l).pressure (primVecRho x l)) w)
      (rightAcousticVec_primVec n ρ c k sgn) = 0 := by
  change fderiv ℝ ((eos l).pressure ∘ fun x : PrimitiveVec K d ↦ primVecRho x l) w
    (rightAcousticVec_primVec n ρ c k sgn) = 0
  rw [(((eos l).hasDerivAt_pressure (primVecRho w l) hρ).comp_hasFDerivAt w
    (hasFDerivAt_primVecRho w l)).fderiv]
  simp [hlk]

end AcousticRiemannInvariants

end Papers.arxiv_2407_06919
