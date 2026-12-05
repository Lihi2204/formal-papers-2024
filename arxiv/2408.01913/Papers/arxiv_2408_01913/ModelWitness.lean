module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_01913.OperatorBridge

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Concrete Intended-Domain Model Witnesses (`d = 1`)

This module constructs concrete, non-degenerate intended-domain objects in dimension `d = 1` with
explicit parameters `α₀ = 3 / 2`, `τ = 2`, `γ = 1 / 4`, `α₁ = 5000`, and `τ₁ = 7 / 4`, verifying
every standing hypothesis of the multi-scale Green's function, arithmetic localization, dynamical
localization, integrated density of states, and Aubry-dual absence-of-eigenvalues theorems in
`arXiv:2408.01913v1`:

1. **Diophantine frequency (`amoOmega`)**: `ω = (√2 - 1) ∈ [0, 1]^1` satisfies
   `IsDiophantine 2 (1 / 4) amoOmega` via the quadratic Liouville lower bound
   `|(m + n)^2 - 2 n^2| ≥ 1`.
2. **Analytic cosine potential (`amoPotential`)**: `v(z) = cos(2πz)` satisfies
   `IsCosineTypePotentialOn (1 / 32) 2 32 amoPotential`, is real-valued on `ℝ`, and takes
   `(1 : ℂ) = amoPotential 0 ∈ amoPotential '' complexStrip ((1 / 32) / 2)`.
3. **Power-law long-range hopping (`amoHopping`)**: `φ_p(n) = (1 + ‖n‖)^{-p}` for `n ≠ 0` and
   `φ_p(0) = 0` is real, symmetric, non-degenerate (`hoppingOp (amoHopping p) ≠ 0` for `p > 1`),
   satisfies `sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005)) < ⊤`, and yields a
   self-adjoint Hamiltonian `qpHamiltonian amoPotential amoOmega (amoHopping 5005) ε θ` for all
   real `ε, θ : ℝ`.
4. **Arithmetic & dynamical localization phase witnesses (`τ₁ = 7 / 4 ∈ (1, 2)`)**: establishes
   full Lebesgue measure on `[0, 1]` (hence nonemptiness) of the finitely-many resonance phase set
   `{θ | {n | ‖2θ + n · ω‖_𝕋 ≤ 1 / ‖n‖^{7/4}}.Finite}`, existence of `A ∈ (0, 1)` and `θ ∈ [0, 1]`
   in the dynamical localization phase set `Θ^*_{7/4, A}`, and simultaneous inhabitation of both
   phase conditions.

## Source correspondence

Instantiates the model assumptions of Section 1 (`\eqref{model}`, `\eqref{wphi}`, `\eqref{vdefn}`,
`\eqref{dc}`, Theorems `\ref{ge}`, `\ref{apl}`, `\ref{adl}`, `\ref{tids}`, `\ref{aps}`) of
Yunfeng Shi and Li Wen, *Green's function estimates for quasi-periodic operators on $\mathbb{Z}^d$
with power-law long-range hopping* (`arXiv:2408.01913v1`).

## Formalization notes

In `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), line 276 defines
`Θ_{τ₁} = {θ ∈ 𝕋 : ‖2θ + n · ω‖_𝕋 ≤ 1 / ‖n‖^{τ₁} holds for finitely many n ∈ ℤ^d}` and line 279
states Theorem `\ref{apl}` for `θ ∈ 𝕋 \ Θ_{τ₁}`, whereas line 2684 in the proof of Theorem
`\ref{apl}` uses the existence of `s̃ ∈ ℕ` such that `‖2θ + n · ω‖_𝕋 > 1 / ‖n‖^{τ₁}` for all
`‖n‖ ≥ N_{s̃}` — which is the finitely-many resonance condition (`θ ∈ Θ_{τ₁}` as written on line
276, not `θ ∈ 𝕋 \ Θ_{τ₁}`). Moreover, for `τ₁ > d`, Borel–Cantelli shows that `Θ_{τ₁}` (as written
on line 276) has full Lebesgue measure on `[0, 1]` while its complement has Lebesgue measure `0`
(`ae_finite_doublePhase_resonance`, `volume_infinite_doublePhase_amoOmega_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate

/-! ### 1. Diophantine Frequency `amoOmega` (`d = 1`, `τ = 2`, `γ = 1 / 4`) -/

/-- The concrete `1`-dimensional Diophantine frequency `ω = (√2 - 1)`. -/
def amoOmega : Fin 1 → ℝ := fun _ ↦ Real.sqrt 2 - 1

theorem amoOmega_def : amoOmega = fun _ : Fin 1 ↦ Real.sqrt 2 - 1 := by rfl

@[simp, grind =] theorem amoOmega_apply (i : Fin 1) : amoOmega i = Real.sqrt 2 - 1 := by rfl

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_seven_fourths : Real.sqrt 2 < 7 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Each coordinate of `amoOmega` lies in `[0, 1]`. -/
theorem amoOmega_mem_Icc (i : Fin 1) : amoOmega i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [amoOmega_apply, Set.mem_Icc]
  exact ⟨by linarith [one_lt_sqrt_two], by linarith [sqrt_two_lt_seven_fourths]⟩

/-- `amoOmega` belongs to the unit box `Set.Icc (0 : Fin 1 → ℝ) 1`. -/
theorem amoOmega_mem_box : amoOmega ∈ Set.Icc (0 : Fin 1 → ℝ) 1 :=
  ⟨fun i ↦ (amoOmega_mem_Icc i).1, fun i ↦ (amoOmega_mem_Icc i).2⟩

private lemma nat_sq_ne_two_mul_sq : ∀ a : ℕ, a ≠ 0 → ∀ b : ℕ, b ^ 2 ≠ 2 * a ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha b hsq
    rcases Nat.even_or_odd b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have ha_sq : a ^ 2 = 2 * c ^ 2 := by ring_nf at hsq ⊢; omega
      have hc0 : c ≠ 0 := fun hc ↦ ha (by subst hc; simpa using ha_sq)
      have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
      have hca : c < a := by nlinarith
      exact ih c hca hc0 a ha_sq
    · have hodd : (2 * c + 1) ^ 2 % 2 = 1 := by ring_nf; omega
      omega

private lemma int_sq_sub_two_sq_ne_zero {p q : ℤ} (hq : q ≠ 0) : p ^ 2 - 2 * q ^ 2 ≠ 0 := by
  intro h
  have hnat : p.natAbs ^ 2 = 2 * q.natAbs ^ 2 := by
    have hcast : ((p.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs, sq_abs]; linarith
    exact Int.ofNat.inj hcast
  exact nat_sq_ne_two_mul_sq q.natAbs (Int.natAbs_ne_zero.mpr hq) p.natAbs hnat

private lemma norm_fin1_int (n : Fin 1 → ℤ) : ‖n‖ = |(n 0 : ℝ)| := by
  rw [Pi.norm_def]
  simp [Finset.univ_unique, Fin.default_eq_zero, Int.norm_eq_abs]

private lemma dotOmega_fin1 (n : Fin 1 → ℤ) (ω : Fin 1 → ℝ) :
    dotOmega n ω = (n 0 : ℝ) * ω 0 := by
  simp [dotOmega_def, Finset.univ_unique, Fin.default_eq_zero]

/-- `amoOmega = (√2 - 1)` satisfies the quadratic Diophantine condition `DC_{2, 1/4}`. -/
theorem isDiophantine_amoOmega : IsDiophantine 2 (1 / 4) amoOmega := by
  rw [isDiophantine_def]
  refine ⟨amoOmega_mem_Icc, fun k hk ↦ ?_⟩
  set n : ℤ := k 0
  have hn : n ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by fin_cases i; exact h0)
  have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  rw [norm_fin1_int, dotOmega_fin1, amoOmega_apply]
  set x : ℝ := (n : ℝ) * (Real.sqrt 2 - 1)
  set m : ℤ := round x
  have htorus : torusRealNorm x = |(n : ℝ) * Real.sqrt 2 - ((m + n : ℤ) : ℝ)| := by
    rw [torusRealNorm_eq_abs_sub_round]
    congr 1; dsimp only [x, m]; push_cast; ring
  have hle_half : |(n : ℝ) * Real.sqrt 2 - ((m + n : ℤ) : ℝ)| ≤ 1 / 2 := by
    rw [← htorus]; exact torusRealNorm_le_half x
  have hnz : (m + n) ^ 2 - 2 * n ^ 2 ≠ 0 := int_sq_sub_two_sq_ne_zero hn
  have hone_le : (1 : ℝ) ≤ |((m + n : ℤ) : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2| := by
    have hint : (1 : ℤ) ≤ |(m + n) ^ 2 - 2 * n ^ 2| := Int.one_le_abs hnz
    have hcast : ((|(m + n) ^ 2 - 2 * n ^ 2| : ℤ) : ℝ) =
        |((m + n : ℤ) : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2| := by push_cast; rfl
    rw [← hcast]; exact_mod_cast hint
  have hfac : |((m + n : ℤ) : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2| =
      |(n : ℝ) * Real.sqrt 2 - ((m + n : ℤ) : ℝ)| *
        |((m + n : ℤ) : ℝ) + (n : ℝ) * Real.sqrt 2| := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hid : ((m + n : ℤ) : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 =
        -(((n : ℝ) * Real.sqrt 2 - ((m + n : ℤ) : ℝ)) *
          (((m + n : ℤ) : ℝ) + (n : ℝ) * Real.sqrt 2)) := by
      calc ((m + n : ℤ) : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2
          = ((m + n : ℤ) : ℝ) ^ 2 - Real.sqrt 2 ^ 2 * (n : ℝ) ^ 2 := by rw [hsq2]
        _ = -(((n : ℝ) * Real.sqrt 2 - ((m + n : ℤ) : ℝ)) *
              (((m + n : ℤ) : ℝ) + (n : ℝ) * Real.sqrt 2)) := by ring
    rw [hid, abs_neg, abs_mul]
  have hsum_ub : |((m + n : ℤ) : ℝ) + (n : ℝ) * Real.sqrt 2| ≤ 4 * |(n : ℝ)| := by
    have hsplit : ((m + n : ℤ) : ℝ) + (n : ℝ) * Real.sqrt 2 =
        (((m + n : ℤ) : ℝ) - (n : ℝ) * Real.sqrt 2) + 2 * ((n : ℝ) * Real.sqrt 2) := by ring
    have htri := abs_add_le (((m + n : ℤ) : ℝ) - (n : ℝ) * Real.sqrt 2)
      (2 * ((n : ℝ) * Real.sqrt 2))
    rw [← hsplit, abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_pos (zero_lt_one.trans one_lt_sqrt_two)] at htri
    nlinarith [sqrt_two_lt_seven_fourths]
  have hprod : (1 : ℝ) ≤ torusRealNorm x * (4 * |(n : ℝ)|) := by
    rw [htorus]
    exact hone_le.trans <| hfac.le.trans <|
      mul_le_mul_of_nonneg_left hsum_ub (abs_nonneg _)
  have hlin : (1 / 4 : ℝ) / |(n : ℝ)| ≤ torusRealNorm x := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpow : |(n : ℝ)| ^ (2 : ℝ) = |(n : ℝ)| ^ (2 : ℕ) := Real.rpow_natCast _ 2
  rw [hpow]
  refine le_trans ?_ hlin
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)

/-! ### 2. Analytic Cosine Potential `amoPotential` -/

/-- The standard cosine potential `v(z) = cos(2πz)` of the almost Mathieu / long-range cosine
model. -/
def amoPotential : ℂ → ℂ := fun z ↦ Complex.cos (2 * Real.pi * z)

theorem amoPotential_def : amoPotential = fun z : ℂ ↦ Complex.cos (2 * Real.pi * z) := by rfl

@[simp, grind =] theorem amoPotential_apply (z : ℂ) :
    amoPotential z = Complex.cos (2 * Real.pi * z) := by rfl

/-- `amoPotential` belongs to the cosine-type potential class on `complexStrip (1 / 32)` with
`κ₁ = 2` and `κ₂ = 32`. -/
theorem isCosineTypePotentialOn_amoPotential :
    IsCosineTypePotentialOn (1 / 32) 2 32 amoPotential :=
  cos_two_pi_isCosineTypePotentialOn (by norm_num) le_rfl

/-- Existential cosine-type potential witness for `amoPotential`. -/
theorem exists_isCosineTypePotentialOn_amoPotential :
    ∃ R₀ > 0, ∃ κ₁ > 0, ∃ κ₂ > 0, IsCosineTypePotentialOn R₀ κ₁ κ₂ amoPotential :=
  ⟨1 / 32, by norm_num, 2, by norm_num, 32, by norm_num, isCosineTypePotentialOn_amoPotential⟩

/-- On the real axis, `amoPotential θ` coincides with the real cosine `Real.cos (2πθ)`. -/
theorem amoPotential_ofReal (θ : ℝ) :
    amoPotential (θ : ℂ) = (Real.cos (2 * Real.pi * θ) : ℂ) := by
  rw [amoPotential_apply,
    show 2 * (Real.pi : ℂ) * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_cos]

/-- `amoPotential` has vanishing imaginary part on `ℝ`. -/
theorem amoPotential_ofReal_im (θ : ℝ) : (amoPotential (θ : ℂ)).im = 0 := by
  rw [amoPotential_ofReal, Complex.ofReal_im]

/-- Real-symmetry `v(θ) = conj(v(θ))` of `amoPotential` for real phases `θ : ℝ`. -/
theorem amoPotential_ofReal_conj (θ : ℝ) :
    amoPotential (θ : ℂ) = star (amoPotential (θ : ℂ)) := by
  rw [amoPotential_ofReal, Complex.star_def, Complex.conj_ofReal]

theorem amoPotential_zero : amoPotential 0 = 1 := by
  simp [amoPotential_apply]

/-- Energy `E = 1 = amoPotential 0` belongs to `amoPotential '' complexStrip (R₀ / 2)` for every
`R₀ ≥ 0`. -/
theorem amoPotential_one_mem_image_complexStrip {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    (1 : ℂ) ∈ amoPotential '' complexStrip (R₀ / 2) :=
  ⟨0, ofReal_mem_complexStrip (by positivity) 0, amoPotential_zero⟩

/-! ### 3. Power-Law Long-Range Hopping `amoHopping` and Self-Adjointness -/

/-- Concrete power-law hopping kernel `φ_p(n) = (1 + ‖n‖)^{-p}` (`n ≠ 0`), `φ_p(0) = 0` on
`ℤ^1`. -/
def amoHopping (p : ℝ) : (Fin 1 → ℤ) → ℂ :=
  fun n ↦ if n = 0 then 0 else (((1 + ‖n‖) ^ (-p) : ℝ) : ℂ)

theorem amoHopping_def (p : ℝ) :
    amoHopping p = fun n : Fin 1 → ℤ ↦ if n = 0 then 0 else (((1 + ‖n‖) ^ (-p) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem amoHopping_zero (p : ℝ) : amoHopping p 0 = 0 := by
  simp [amoHopping_def]

theorem amoHopping_of_ne_zero (p : ℝ) {n : Fin 1 → ℤ} (hn : n ≠ 0) :
    amoHopping p n = (((1 + ‖n‖) ^ (-p) : ℝ) : ℂ) := by
  simp [amoHopping_def, hn]

/-- Pointwise power-law decay bound `‖amoHopping p n‖ ≤ (1 + ‖n‖) ^ (-p)` (`\eqref{wphi}`). -/
theorem norm_amoHopping_le (p : ℝ) (n : Fin 1 → ℤ) :
    ‖amoHopping p n‖ ≤ (1 + ‖n‖) ^ (-p) := by
  have hpos : 0 < 1 + ‖n‖ := by linarith [norm_nonneg n]
  by_cases hn : n = 0
  · subst hn; simp [amoHopping_zero]
  · rw [amoHopping_of_ne_zero p hn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]

/-- Evenness `amoHopping p (-n) = amoHopping p n`. -/
@[simp] theorem amoHopping_neg (p : ℝ) (n : Fin 1 → ℤ) :
    amoHopping p (-n) = amoHopping p n := by
  simp [amoHopping_def, neg_eq_zero, norm_neg]

/-- `amoHopping p` is purely real-valued (`im = 0`). -/
@[simp] theorem amoHopping_im (p : ℝ) (n : Fin 1 → ℤ) : (amoHopping p n).im = 0 := by
  by_cases hn : n = 0 <;> simp [amoHopping_def, hn]

/-- `amoHopping p` is invariant under complex conjugation. -/
@[simp] theorem amoHopping_conj (p : ℝ) (n : Fin 1 → ℤ) :
    star (amoHopping p n) = amoHopping p n := by
  by_cases hn : n = 0 <;> simp [amoHopping_def, hn]

/-- Hermitian symmetry `amoHopping p (-n) = star (amoHopping p n)`. -/
theorem amoHopping_neg_eq_star (p : ℝ) (n : Fin 1 → ℤ) :
    amoHopping p (-n) = star (amoHopping p n) := by
  rw [amoHopping_neg, amoHopping_conj]

/-- `amoHopping p` lies in `ℓ¹(ℤ^1)` whenever `1 < p`. -/
theorem amoHopping_l1_lt_top {p : ℝ} (hp : 1 < p) :
    (∑' n : Fin 1 → ℤ, (‖amoHopping p n‖₊ : ℝ≥0∞)) < ⊤ := by
  have hrc := rowsConst_lt_top 1 (α₀ := p) (by simpa using hp)
  rw [rowsConst_def] at hrc
  refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_) hrc
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (norm_amoHopping_le p n)

/-- Real-norm summability `Summable (fun n ↦ ‖amoHopping p n‖)` whenever `1 < p`. -/
theorem summable_norm_amoHopping {p : ℝ} (hp : 1 < p) :
    Summable fun n : Fin 1 → ℤ ↦ ‖amoHopping p n‖ := by
  have hlt := amoHopping_l1_lt_top hp
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hlt.ne)

/-- Finiteness of `sobolevNorm α (hoppingOp (amoHopping p))` whenever `1 < p - α`. -/
theorem sobolevNorm_hoppingOp_amoHopping_lt_top {α : ℝ} (hα : 0 ≤ α) {p : ℝ}
    (hp : 1 < p - α) :
    sobolevNorm α (hoppingOp (amoHopping p)) < ⊤ := by
  have hp1 : 1 < p := by linarith
  have hrc := rowsConst_lt_top 1 (α₀ := p - α) (by simpa using hp)
  rw [rowsConst_def] at hrc
  rw [sobolevNorm_hoppingOp α (amoHopping_l1_lt_top hp1)]
  refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_) hrc
  have hpos : 0 < 1 + ‖n‖ := by linarith [norm_nonneg n]
  calc (‖amoHopping p n‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖n‖) ^ α)
      ≤ ENNReal.ofReal ((1 + ‖n‖) ^ (-p)) * ENNReal.ofReal ((1 + ‖n‖) ^ α) := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (norm_amoHopping_le p n)
    _ = ENNReal.ofReal ((1 + ‖n‖) ^ (-(p - α))) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos]
        congr 2; ring

/-- Concrete Sobolev norm finiteness `‖W_{amoHopping 5005}‖_{5000 + 3/2} < ⊤` for `α₁ = 5000` and
`α₀ = 3 / 2`. -/
theorem sobolevNorm_hoppingOp_amoHopping_5005_lt_top :
    sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005)) < ⊤ :=
  sobolevNorm_hoppingOp_amoHopping_lt_top (by norm_num) (by norm_num)

/-- Non-degeneracy of the long-range hopping operator: `hoppingOp (amoHopping p) ≠ 0` for `1 < p`
(witnessed at nearest-neighbor shift `n = 1`, where `opEntry = 2^{-p} ≠ 0`). -/
theorem hoppingOp_amoHopping_ne_zero {p : ℝ} (hp : 1 < p) :
    hoppingOp (amoHopping p) ≠ 0 := by
  intro hzero
  let e₁ : Fin 1 → ℤ := fun _ ↦ 1
  have he₁ : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hentry := opEntry_hoppingOp (amoHopping_l1_lt_top hp) e₁ 0
  rw [hzero, opEntry_zero, sub_zero, amoHopping_of_ne_zero p he₁] at hentry
  have hpos : (0 : ℝ) < (1 + ‖e₁‖) ^ (-p) :=
    Real.rpow_pos_of_pos (by linarith [norm_nonneg e₁]) _
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hentry.symm)

/-- Self-adjointness of `qpHamiltonian amoPotential amoOmega (amoHopping p) ε θ` whenever
`1 < p` (so `amoHopping p ∈ ℓ¹(ℤ^1)`) for all real couplings `ε : ℝ` and real phases `θ : ℝ`. -/
theorem isSelfAdjoint_amoHamiltonian (p : ℝ) (hp : 1 < p) (ε θ : ℝ) :
    IsSelfAdjoint (qpHamiltonian amoPotential amoOmega (amoHopping p) (ε : ℂ) (θ : ℂ)) := by
  have hv : BddAbove (Set.range fun n : Fin 1 → ℤ ↦
      ‖amoPotential ((θ : ℂ) + (dotOmega n amoOmega : ℂ))‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← Complex.ofReal_add, amoPotential_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hε : star (ε : ℂ) = (ε : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [isSelfAdjoint_iff_opEntry]
  intro m n
  rw [opEntry_qpHamiltonian (ε : ℂ) (θ : ℂ) (amoHopping_l1_lt_top hp) hv n m,
    opEntry_qpHamiltonian (ε : ℂ) (θ : ℂ) (amoHopping_l1_lt_top hp) hv m n,
    star_add, star_mul', hε, show n - m = -(m - n) by abel, amoHopping_neg_eq_star p]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, ← Complex.ofReal_add]
    rw [← amoPotential_ofReal_conj]
  · simp [hmn, Ne.symm hmn]

/-- Specialization of `isSelfAdjoint_amoHamiltonian` at `p = 5005`. -/
theorem isSelfAdjoint_amoHamiltonian_5005 (ε θ : ℝ) :
    IsSelfAdjoint (qpHamiltonian amoPotential amoOmega (amoHopping 5005) (ε : ℂ) (θ : ℂ)) :=
  isSelfAdjoint_amoHamiltonian 5005 (by norm_num : (1 : ℝ) < 5005) ε θ

/-! ### 4. Localization Phase Witnesses (`τ₁ = 7 / 4 ∈ (1, 2)`) and Line 276 Note

**Source note on `\Theta_{\tau_1}` (`ShiWen-manuscript.tex` lines 276, 279, and 2684)**:
Line 276 defines
`Θ_{τ₁} = {θ ∈ 𝕋 : ‖2θ + n · ω‖_𝕋 ≤ 1 / ‖n‖^{τ₁} holds for finitely many n ∈ ℤ^d}`
and line 279 states power-law localization for `θ ∈ 𝕋 \ Θ_{τ₁}`. However, in Section 5 (line 2684),
the proof of Theorem `\ref{apl}` begins by using the existence of `s̃ ∈ ℕ` such that
`‖2θ + n · ω‖_𝕋 > 1 / ‖n‖^{τ₁}` for all `‖n‖ ≥ N_{s̃}`, which is the finitely-many resonance
property defining `Θ_{τ₁}` on line 276 rather than its complement `𝕋 \ Θ_{τ₁}`. Below we prove:
1. By Borel–Cantelli, for any `τ₁ > 1` the finitely-many resonance set has full Lebesgue measure on
   `[0, 1]` (`ae_finite_doublePhase_resonance`), while the infinitely-many resonance set in `[0, 1]`
   has Lebesgue measure `0` (`volume_infinite_doublePhase_amoOmega_eq_zero`).
2. Both `{θ : ℝ | {n : Fin 1 → ℤ | ‖2θ + n · ω‖_𝕋 ≤ 1 / ‖n‖^{7/4}}.Finite}` and the dynamical
   localization phase set `Θ^*_{7/4, A}` (for suitable `A ∈ (0, 1)`) are nonempty, and in fact admit
   a simultaneous witness `θ ∈ [0, 1]` (`exists_joint_localization_phase_amoOmega`). -/

private lemma volume_Icc_torusRealNorm_add_le (a r : ℝ) :
    volume {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + a) ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let B : Set (AddCircle (1 : ℝ)) := Metric.closedBall (-(a : AddCircle (1 : ℝ))) r
  have hsub : {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + a) ≤ r} ⊆
      ({0} : Set ℝ) ∪ (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' B ∩ Set.Ioc (0 : ℝ) (0 + 1)) := by
    intro θ ⟨hθ_mem, hθ_norm⟩
    rcases eq_or_lt_of_le hθ_mem.1 with rfl | hpos
    · exact Or.inl (Set.mem_singleton 0)
    · refine Or.inr ⟨?_, hpos, by linarith [hθ_mem.2]⟩
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add,
        ← QuotientAddGroup.mk_add, AddCircle.norm_eq]
      rw [torusRealNorm_eq_abs_sub_round] at hθ_norm
      simpa using hθ_norm
  calc volume {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + a) ≤ r}
      ≤ volume (({0} : Set ℝ) ∪
          (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' B ∩ Set.Ioc (0 : ℝ) (0 + 1))) :=
        measure_mono hsub
    _ ≤ volume ({0} : Set ℝ) +
          volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' B ∩ Set.Ioc (0 : ℝ) (0 + 1)) :=
        measure_union_le _ _
    _ = volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' B ∩ Set.Ioc (0 : ℝ) (0 + 1)) := by simp
    _ = volume B := (AddCircle.add_projection_respects_measure 1 0 measurableSet_closedBall).symm
    _ = ENNReal.ofReal (min 1 (2 * r)) := AddCircle.volume_closedBall 1 r
    _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal (min_le_right _ _)

private lemma volume_Icc_doublePhase_le (c r : ℝ) (hr : 0 ≤ r) :
    volume {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (2 * θ + c) ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  have hsub : {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (2 * θ + c) ≤ r} ⊆
      {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + c / 2) ≤ r / 2} ∪
        {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + (c / 2 - 1 / 2)) ≤ r / 2} := by
    intro θ ⟨hθ, hle⟩
    have hhalf := torusRealNorm_half_mul (2 * θ + c)
    rw [show (2 * θ + c) / 2 = θ + c / 2 by ring,
      show θ + c / 2 - 1 / 2 = θ + (c / 2 - 1 / 2) by ring] at hhalf
    have hmin : min (torusRealNorm (θ + c / 2)) (torusRealNorm (θ + (c / 2 - 1 / 2))) ≤ r / 2 := by
      rw [hhalf]; linarith
    rcases min_le_iff.mp hmin with h1 | h2
    · exact Or.inl ⟨hθ, h1⟩
    · exact Or.inr ⟨hθ, h2⟩
  calc volume {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (2 * θ + c) ≤ r}
      ≤ volume ({θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + c / 2) ≤ r / 2} ∪
          {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + (c / 2 - 1 / 2)) ≤ r / 2}) :=
        measure_mono hsub
    _ ≤ volume {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + c / 2) ≤ r / 2} +
          volume {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (θ + (c / 2 - 1 / 2)) ≤ r / 2} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * (r / 2)) + ENNReal.ofReal (2 * (r / 2)) :=
        add_le_add (volume_Icc_torusRealNorm_add_le _ _)
          (volume_Icc_torusRealNorm_add_le _ _)
    _ = ENNReal.ofReal (2 * r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma summable_inv_norm_rpow_fin1 {τ₁ : ℝ} (hτ₁ : 1 < τ₁) :
    Summable fun n : Fin 1 → ℤ ↦ if n = 0 then (0 : ℝ) else 1 / ‖n‖ ^ τ₁ := by
  have heq : (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else 1 / |(m : ℝ)| ^ τ₁) ∘
      (Equiv.funUnique (Fin 1) ℤ) =
      fun n : Fin 1 → ℤ ↦ if n = 0 then (0 : ℝ) else 1 / ‖n‖ ^ τ₁ := by
    ext n
    simp only [Function.comp_apply, Equiv.funUnique_apply, Fin.default_eq_zero, norm_fin1_int]
    have hz : (n 0 = 0) ↔ (n = 0) :=
      ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ congrFun h 0⟩
    simp [hz]
  rw [← heq, Equiv.summable_iff]
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun k : ℕ ↦
      if (k : ℤ) = 0 then (0 : ℝ) else 1 / |((k : ℤ) : ℝ)| ^ τ₁ := by
    have hp := Real.summable_one_div_nat_rpow.mpr hτ₁
    refine hp.congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [Real.zero_rpow (by linarith : τ₁ ≠ 0)]
    · simp [hk, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨hnat, ?_⟩
  refine hnat.congr fun k ↦ ?_
  by_cases hk : (k : ℤ) = 0 <;> simp [hk]

/-- **Borel–Cantelli on double-phase resonances**: for every `τ₁ > 1` and `ω : Fin 1 → ℝ`, almost
every `θ ∈ [0, 1]` satisfies `‖2θ + n · ω‖_𝕋 ≤ 1 / ‖n‖^{τ₁}` for only finitely many
`n : Fin 1 → ℤ`. -/
theorem ae_finite_doublePhase_resonance {τ₁ : ℝ} (hτ₁ : 1 < τ₁) (ω : Fin 1 → ℝ) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      {n : Fin 1 → ℤ | torusRealNorm (2 * θ + dotOmega n ω) ≤ 1 / ‖n‖ ^ τ₁}.Finite := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let s : (Fin 1 → ℤ) → Set ℝ := fun n ↦
    if n = 0 then ∅ else {θ : ℝ | torusRealNorm (2 * θ + dotOmega n ω) ≤ 1 / ‖n‖ ^ τ₁}
  have hsum_real : Summable fun n : Fin 1 → ℤ ↦
      2 * (if n = 0 then (0 : ℝ) else 1 / ‖n‖ ^ τ₁) :=
    (summable_inv_norm_rpow_fin1 hτ₁).mul_left 2
  have hbound (n : Fin 1 → ℤ) :
      μ (s n) ≤ ENNReal.ofReal (2 * (if n = 0 then (0 : ℝ) else 1 / ‖n‖ ^ τ₁)) := by
    by_cases hn : n = 0
    · simp [s, hn]
    · simp only [s, hn, ↓reduceIte, μ, Measure.restrict_apply' measurableSet_Icc]
      have hr : 0 ≤ 1 / ‖n‖ ^ τ₁ :=
        div_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg n) _)
      have hset : {θ : ℝ | torusRealNorm (2 * θ + dotOmega n ω) ≤ 1 / ‖n‖ ^ τ₁} ∩
          Set.Icc (0 : ℝ) 1 =
          {θ ∈ Set.Icc (0 : ℝ) 1 | torusRealNorm (2 * θ + dotOmega n ω) ≤ 1 / ‖n‖ ^ τ₁} := by
        ext θ; exact and_comm
      rw [hset]
      exact volume_Icc_doublePhase_le (dotOmega n ω) (1 / ‖n‖ ^ τ₁) hr
  have htsum_ne_top : (∑' n : Fin 1 → ℤ, μ (s n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ by by_cases hn : n = 0 <;> simp [hn, Real.rpow_nonneg (norm_nonneg n)])
      hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_finite_setOfPred_mem (μ := μ) htsum_ne_top] with θ hfin
  refine (hfin.insert 0).subset fun n hn ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; exact Set.mem_insert 0 _
  · refine Set.mem_insert_of_mem 0 ?_
    change θ ∈ s n
    simp only [s, hn0, ↓reduceIte]
    exact hn

/-- The set of `θ ∈ [0, 1]` violating the finitely-many resonance condition at `τ₁ = 7 / 4` has
Lebesgue measure `0`. -/
theorem volume_infinite_doublePhase_amoOmega_eq_zero :
    volume {θ ∈ Set.Icc (0 : ℝ) 1 |
      ¬ {n : Fin 1 → ℤ |
          torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite} = 0 := by
  have hae := ae_finite_doublePhase_resonance (by norm_num : (1 : ℝ) < 7 / 4) amoOmega
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hae
  have hset : {a : ℝ | ¬ {n : Fin 1 → ℤ |
      torusRealNorm (2 * a + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite} ∩
      Set.Icc (0 : ℝ) 1 =
      {θ ∈ Set.Icc (0 : ℝ) 1 | ¬ {n : Fin 1 → ℤ |
        torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite} := by
    ext θ; exact and_comm
  rwa [← hset]

/-- Simultaneous phase witness for arithmetic and dynamical localization (`τ₁ = 7 / 4 ∈ (1, 2)`):
there exist `A ∈ (0, 1)` and `θ ∈ [0, 1]` satisfying both
`∀ n ≠ 0, A / ‖n‖^{7/4} < ‖2θ + n · amoOmega‖_𝕋` (`θ ∈ Θ^*_{7/4, A}`) and finiteness of
`{n | ‖2θ + n · amoOmega‖_𝕋 ≤ 1 / ‖n‖^{7/4}}`. -/
theorem exists_joint_localization_phase_amoOmega :
    ∃ A ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ n : Fin 1 → ℤ, n ≠ 0 →
        A / ‖n‖ ^ (7 / 4 : ℝ) < torusRealNorm (2 * θ + dotOmega n amoOmega)) ∧
      {n : Fin 1 → ℤ |
        torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite := by
  let f : (Fin 1 → ℤ) → ℝ := fun n ↦ if n = 0 then 0 else 1 / ‖n‖ ^ (7 / 4 : ℝ)
  have hf_sum : Summable f := summable_inv_norm_rpow_fin1 (by norm_num)
  have hf_nn (n : Fin 1 → ℤ) : 0 ≤ f n := by
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg n) _)
  let S : ℝ := ∑' n : Fin 1 → ℤ, f n
  have hS_nn : 0 ≤ S := tsum_nonneg hf_nn
  let A : ℝ := min (1 / 2) (1 / (4 * S + 2))
  have hA_pos : 0 < A := lt_min (by norm_num) (by positivity)
  have hA_lt_one : A < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h2AS_le : 2 * A * S ≤ 1 / 2 := by
    have hA_le : A ≤ 1 / (4 * S + 2) := min_le_right _ _
    have hden : 0 < 4 * S + 2 := by positivity
    calc 2 * A * S ≤ 2 * (1 / (4 * S + 2)) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le zero_le_two) hS_nn
      _ = 2 * S / (4 * S + 2) := by ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hden (by norm_num)]; linarith
  let Bad₁ : Set ℝ := ⋃ n : Fin 1 → ℤ,
    if n = 0 then ∅
    else {θ ∈ Set.Icc (0 : ℝ) 1 |
      torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ A / ‖n‖ ^ (7 / 4 : ℝ)}
  let Bad₂ : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 |
    ¬ {n : Fin 1 → ℤ |
        torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite}
  have hvol_Bad₁ : volume Bad₁ ≤ ENNReal.ofReal (1 / 2) := by
    calc volume Bad₁
        ≤ ∑' n : Fin 1 → ℤ, volume (if n = 0 then (∅ : Set ℝ) else
            {θ ∈ Set.Icc (0 : ℝ) 1 |
              torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ A / ‖n‖ ^ (7 / 4 : ℝ)}) :=
          measure_iUnion_le _
      _ ≤ ∑' n : Fin 1 → ℤ, ENNReal.ofReal (2 * A * f n) := by
          refine tsum_le_tsum fun n ↦ ?_
          by_cases hn : n = 0
          · simp [f, hn]
          · simp only [f, hn, ↓reduceIte]
            have hr : 0 ≤ A / ‖n‖ ^ (7 / 4 : ℝ) :=
              div_nonneg hA_pos.le (Real.rpow_nonneg (norm_nonneg n) _)
            rw [show 2 * A * (1 / ‖n‖ ^ (7 / 4 : ℝ)) = 2 * (A / ‖n‖ ^ (7 / 4 : ℝ)) by ring]
            exact volume_Icc_doublePhase_le (dotOmega n amoOmega) (A / ‖n‖ ^ (7 / 4 : ℝ)) hr
      _ = ENNReal.ofReal (2 * A * S) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hf_sum.mul_left (2 * A)),
            tsum_mul_left]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h2AS_le
  have hvol_union : volume (Bad₁ ∪ Bad₂) < volume (Set.Icc (0 : ℝ) 1) := by
    have hIcc : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    calc volume (Bad₁ ∪ Bad₂)
        ≤ volume Bad₁ + volume Bad₂ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 2) + 0 :=
          add_le_add hvol_Bad₁ volume_infinite_doublePhase_amoOmega_eq_zero.le
      _ < 1 := by
          rw [add_zero, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      _ = volume (Set.Icc (0 : ℝ) 1) := hIcc.symm
  have hne : (Set.Icc (0 : ℝ) 1 \ (Bad₁ ∪ Bad₂)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hvol_union.not_ge (measure_mono hempty)
  obtain ⟨θ, hθIcc, hθnot⟩ := hne
  refine ⟨A, ⟨hA_pos, hA_lt_one⟩, θ, hθIcc, fun n hn ↦ ?_, ?_⟩
  · by_contra hle
    push Not at hle
    refine hθnot (Or.inl (Set.mem_iUnion.mpr ⟨n, ?_⟩))
    simp only [hn, ↓reduceIte]
    exact ⟨hθIcc, hle⟩
  · by_contra hinf
    exact hθnot (Or.inr ⟨hθIcc, hinf⟩)

/-- Nonemptiness of the finitely-many resonance phase set at `τ₁ = 7 / 4` for `amoOmega`. -/
theorem nonempty_finite_doublePhase_amoOmega :
    {θ : ℝ | {n : Fin 1 → ℤ |
      torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite}.Nonempty := by
  obtain ⟨_, _, θ, _, _, hfin⟩ := exists_joint_localization_phase_amoOmega
  exact ⟨θ, hfin⟩

/-- Existence of `A ∈ (0, 1)` and `θ : ℝ` inhabiting the dynamical localization phase set
`Θ^*_{7/4, A}` (`\eqref{TA}`, Theorem `\ref{adl}`) for `amoOmega`. -/
theorem exists_diophantine_doublePhase_amoOmega :
    ∃ A ∈ Set.Ioo (0 : ℝ) 1, ∃ θ : ℝ,
      ∀ n : Fin 1 → ℤ, n ≠ 0 →
        A / ‖n‖ ^ (7 / 4 : ℝ) < torusRealNorm (2 * θ + dotOmega n amoOmega) := by
  obtain ⟨A, hA, θ, _, hθ, _⟩ := exists_joint_localization_phase_amoOmega
  exact ⟨A, hA, θ, hθ⟩

/-! ### 5. Joint Intended-Domain Summary -/

/-- Joint intended-domain inhabitation of all standing model assumptions of `arXiv:2408.01913v1` in
dimension `d = 1` (`α₀ = 3 / 2`, `τ = 2`, `γ = 1 / 4`, `α₁ = 5000`, `τ₁ = 7 / 4`). -/
theorem amo_intended_domain_summary :
    ((1 : ℕ) : ℝ) < 3 / 2 ∧
    (3 / 2 : ℝ) < 2 ∧
    (2200 : ℝ) * 2 < 5000 ∧
    ((1 : ℕ) : ℝ) < 7 / 4 ∧ (7 / 4 : ℝ) < 2 ∧
    IsDiophantine 2 (1 / 4) amoOmega ∧
    IsCosineTypePotentialOn (1 / 32) 2 32 amoPotential ∧
    (1 : ℂ) ∈ amoPotential '' complexStrip ((1 / 32 : ℝ) / 2) ∧
    (∑' n : Fin 1 → ℤ, (‖amoHopping 5005 n‖₊ : ℝ≥0∞)) < ⊤ ∧
    sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005)) < ⊤ ∧
    hoppingOp (amoHopping 5005) ≠ 0 ∧
    (∀ ε θ : ℝ,
      IsSelfAdjoint (qpHamiltonian amoPotential amoOmega (amoHopping 5005) (ε : ℂ) (θ : ℂ))) ∧
    (∃ A ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ n : Fin 1 → ℤ, n ≠ 0 →
        A / ‖n‖ ^ (7 / 4 : ℝ) < torusRealNorm (2 * θ + dotOmega n amoOmega)) ∧
      {n : Fin 1 → ℤ |
        torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isDiophantine_amoOmega,
    isCosineTypePotentialOn_amoPotential,
    amoPotential_one_mem_image_complexStrip (by norm_num),
    amoHopping_l1_lt_top (by norm_num),
    sobolevNorm_hoppingOp_amoHopping_5005_lt_top,
    hoppingOp_amoHopping_ne_zero (by norm_num),
    isSelfAdjoint_amoHamiltonian_5005,
    exists_joint_localization_phase_amoOmega⟩

end Papers.arxiv_2408_01913
