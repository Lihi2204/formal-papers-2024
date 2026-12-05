module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import Papers.arxiv_2402_18648.EntropyInequalities
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of qubit `f`-routing (Section 4)

This module formalizes Section 4 of `arXiv:2402.18648` ("Linear gate bounds against natural
functions for position-verification" by Vahid Asadi, Richard Cleve, Eric Culf, and Alex May),
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_18648.froutingError0` / `froutingError1`: purified distance to `|Ψ⁺⟩⟨Ψ⁺|`
  after applying a recovery channel on `M` or `M'`.
* `Papers.arxiv_2402_18648.FRoutingCorrectOn`: Definition `def:qubitfrouting` (L837-851).
* `Papers.arxiv_2402_18648.froutingSet0` / `froutingSet1`: the 0-set `S̃^ε_0` and 1-set `S̃^ε_1`
  of Definition `def:01setrouting` (L875-881).

## Main results

* `Papers.arxiv_2402_18648.frouting_purifiedDistance_lower_bound`: for any density matrices
  `ρ₀ ∈ S̃^{ε₀}_0` and `ρ₁ ∈ S̃^{ε₁}_1`, `P(ρ₀, ρ₁) ≥ √3 / 2 - ε₀ - ε₁`.
* `Papers.arxiv_2402_18648.frouting_purifiedDistance_ge_sqrt_three_div_two` (`lemma:Plowerbound`,
  L1002-1028): `ρ₀ ∈ S̃^0_0` and `ρ₁ ∈ S̃^0_1` implies `P(ρ₀, ρ₁) ≥ √3 / 2`.
* `Papers.arxiv_2402_18648.frouting_disjoint_sets` (`lemma:fRemptyintersection`, L1031-1041):
  for every `ε < √3 / 4`, `S̃^ε_0 ∩ S̃^ε_1 = ∅`.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

variable {M M' : Type*} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M']

/-- Recovery error `P((id_R ⊗ 𝒟_{M → Q})(tr_{M'}(ρ)), |Ψ⁺⟩⟨Ψ⁺|)` for routing to Alice (`f = 0`). -/
@[expose] noncomputable def froutingError0 (ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ)
    (𝒟 : QuantumChannel M Bool) : ℝ :=
  purifiedDistance ((QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird ρ)) (pureState bell)

/-- Recovery error `P((id_R ⊗ 𝒟_{M' → Q})(tr_M(ρ)), |Ψ⁺⟩⟨Ψ⁺|)` for routing to Bob (`f = 1`). -/
@[expose] noncomputable def froutingError1 (ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ)
    (𝒟 : QuantumChannel M' Bool) : ℝ :=
  purifiedDistance ((QuantumChannel.idTensor Bool 𝒟).apply (traceOutSecond ρ)) (pureState bell)

omit [DecidableEq M'] in
/-- Explicit formula for the Alice-side `f`-routing recovery error `froutingError0`. -/
public theorem froutingError0_eq (ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ)
    (𝒟 : QuantumChannel M Bool) :
    froutingError0 ρ 𝒟 =
      purifiedDistance ((QuantumChannel.idTensor Bool 𝒟).apply (traceOutThird ρ))
        (pureState bell) :=
  rfl

omit [DecidableEq M] in
/-- Explicit formula for the Bob-side `f`-routing recovery error `froutingError1`. -/
public theorem froutingError1_eq (ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ)
    (𝒟 : QuantumChannel M' Bool) :
    froutingError1 ρ 𝒟 =
      purifiedDistance ((QuantumChannel.idTensor Bool 𝒟).apply (traceOutSecond ρ))
        (pureState bell) :=
  rfl

/-- **Definition (`def:qubitfrouting`, L837-851)**: the post-first-round state `ρ_{RMM'}` completes
the qubit `f`-routing task `ε`-correctly for target bit `b = f(x, y)`. -/
@[expose] def FRoutingCorrectOn (ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) (b : Bool)
    (ε : ℝ) : Prop :=
  match b with
  | false => ∃ 𝒟 : QuantumChannel M Bool, froutingError0 ρ 𝒟 ≤ ε
  | true => ∃ 𝒟 : QuantumChannel M' Bool, froutingError1 ρ 𝒟 ≤ ε

/-- **Definition (`def:01setrouting`, L875-881)**: the 0-set `S̃^ε_0` of density matrices `ρ_{RMM'}`
from which Alice can recover `|Ψ⁺⟩_{RQ}` within purified distance `ε`. -/
@[expose] def froutingSet0 (ε : ℝ) : Set (Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) :=
  { ρ | IsDensityMatrix ρ ∧ ∃ 𝒟 : QuantumChannel M Bool, froutingError0 ρ 𝒟 ≤ ε }

/-- **Definition (`def:01setrouting`, L875-881)**: the 1-set `S̃^ε_1` of density matrices `ρ_{RMM'}`
from which Bob can recover `|Ψ⁺⟩_{RQ}` within purified distance `ε`. -/
@[expose] def froutingSet1 (ε : ℝ) : Set (Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) :=
  { ρ | IsDensityMatrix ρ ∧ ∃ 𝒟 : QuantumChannel M' Bool, froutingError1 ρ 𝒟 ≤ ε }

/-- Standard inner-product expansion `⟨x, y⟩ = ∑ a, star (x a) * y a` in `EuclideanSpace ℂ α`. -/
private theorem inner_eq_sum_star {α : Type*} [Fintype α] (x y : EuclideanSpace ℂ α) :
    inner ℂ x y = ∑ a : α, star (x.ofLp a) * y.ofLp a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct]
  rfl

/-- Equal root-fidelities between density matrices yield equal purified distances. -/
private theorem purifiedDistance_eq_of_rootFidelity_eq {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ρ₁ σ₁ : Matrix ι₁ ι₁ ℂ} {ρ₂ σ₂ : Matrix ι₂ ι₂ ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hσ₁ : IsDensityMatrix σ₁)
    (hρ₂ : IsDensityMatrix ρ₂) (hσ₂ : IsDensityMatrix σ₂)
    (hF : rootFidelity ρ₁ σ₁ = rootFidelity ρ₂ σ₂) :
    purifiedDistance ρ₁ σ₁ = purifiedDistance ρ₂ σ₂ := by
  have hsq : purifiedDistance ρ₁ σ₁ ^ 2 = purifiedDistance ρ₂ σ₂ ^ 2 := by
    rw [purifiedDistance_sq hρ₁ hσ₁, purifiedDistance_sq hρ₂ hσ₂, hF]
  nlinarith [purifiedDistance_nonneg ρ₁ σ₁, purifiedDistance_nonneg ρ₂ σ₂]

/-- Applying an isometry `Kᴴ K = 1` on one tensor factor preserves inner-product sums. -/
private theorem isometry_sum_inner {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] {K : Matrix C B ℂ} (hK : Kᴴ * K = 1) (f g : A × B → ℂ) :
    ∑ a : A, ∑ c : C,
      star (∑ b : B, K c b * f (a, b)) * (∑ b : B, K c b * g (a, b)) =
    ∑ a : A, ∑ b : B, star (f (a, b)) * g (a, b) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∑ c : C,
      star (∑ b₁ : B, K c b₁ * f (a, b₁)) * (∑ b₂ : B, K c b₂ * g (a, b₂)) =
      ∑ b₁ : B, ∑ b₂ : B, (Kᴴ * K) b₁ b₂ * (star (f (a, b₁)) * g (a, b₂)) := by
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by simp only [conjTranspose_apply]; ring
  rw [h1, hK]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_eq_single b₁]
  · simp
  · intro b₂ _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ b₁) h

/-- Exact pure-state projection onto `|bell⟩ ⊗ ·`: for any unit vector `α` on
`(Bool × Bool) × B`, there exists a unit vector `φ` on `B` such that
`P(|α⟩⟨α|, |bell ⊗ φ⟩⟨bell ⊗ φ|) = P(tr_B(|α⟩⟨α|), |bell⟩⟨bell|)`. -/
private theorem exists_bell_product_purifiedDistance_eq {B : Type*} [Fintype B] [DecidableEq B]
    [Nonempty B] {α : EuclideanSpace ℂ ((Bool × Bool) × B)} (hα : ‖α‖ = 1) :
    ∃ φ : EuclideanSpace ℂ B, ‖φ‖ = 1 ∧
      purifiedDistance (pureState α)
          (pureState (WithLp.toLp 2 fun p : (Bool × Bool) × B => bell.ofLp p.1 * φ.ofLp p.2)) =
        purifiedDistance (partialTraceRight (pureState α)) (pureState bell) := by
  let raw : EuclideanSpace ℂ B :=
    WithLp.toLp 2 fun b => ∑ a : Bool × Bool, star (bell.ofLp a) * α.ofLp (a, b)
  have hraw_norm_sq : ‖raw‖ ^ 2 =
      (star bell.ofLp ⬝ᵥ (partialTraceRight (pureState α) *ᵥ bell.ofLp)).re := by
    have h1 : inner ℂ raw raw =
        star bell.ofLp ⬝ᵥ (partialTraceRight (pureState α) *ᵥ bell.ofLp) := by
      rw [inner_eq_sum_star]
      simp only [dotProduct, mulVec, Pi.star_apply, raw, partialTraceRight_apply, pureState_apply,
        star_sum, star_mul', star_star]
      calc
        ∑ b : B, (∑ a : Bool × Bool, bell.ofLp a * star (α.ofLp (a, b))) *
            (∑ a' : Bool × Bool, star (bell.ofLp a') * α.ofLp (a', b))
            = ∑ b : B, ∑ a : Bool × Bool, ∑ a' : Bool × Bool,
                star (bell.ofLp a') * (α.ofLp (a', b) * star (α.ofLp (a, b)) * bell.ofLp a) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ => by ring
        _ = ∑ a' : Bool × Bool, star (bell.ofLp a') *
              ∑ a : Bool × Bool,
                (∑ b : B, α.ofLp (a', b) * star (α.ofLp (a, b))) * bell.ofLp a := by
              rw [Finset.sum_comm]
              have hswap : ∑ a : Bool × Bool, ∑ b : B, ∑ a' : Bool × Bool,
                    star (bell.ofLp a') * (α.ofLp (a', b) * star (α.ofLp (a, b)) * bell.ofLp a) =
                  ∑ a' : Bool × Bool, ∑ b : B, ∑ a : Bool × Bool,
                    star (bell.ofLp a') *
                      (α.ofLp (a', b) * star (α.ofLp (a, b)) * bell.ofLp a) := by
                trans ∑ a : Bool × Bool, ∑ a' : Bool × Bool, ∑ b : B,
                    star (bell.ofLp a') * (α.ofLp (a', b) * star (α.ofLp (a, b)) * bell.ofLp a)
                · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              rw [hswap]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
    have h2 := congrArg Complex.re h1
    rw [show (inner ℂ raw raw).re = ‖raw‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) raw).symm] at h2
    exact h2
  have hF_eq : rootFidelity (partialTraceRight (pureState α)) (pureState bell) = ‖raw‖ := by
    rw [rootFidelity_pureState_right (posSemidef_partialTraceRight (posSemidef_pureState α))
      norm_bell, ← hraw_norm_sq, Real.sqrt_sq (norm_nonneg raw)]
  have hmarg_dm : IsDensityMatrix (partialTraceRight (pureState α)) :=
    ⟨posSemidef_partialTraceRight (posSemidef_pureState α),
      by rw [trace_partialTraceRight, (isDensityMatrix_pureState hα).trace_eq_one]⟩
  by_cases hraw0 : ‖raw‖ = 0
  · obtain ⟨b₀⟩ := ‹Nonempty B›
    let φ : EuclideanSpace ℂ B := WithLp.toLp 2 fun b => if b = b₀ then 1 else 0
    have hφ_norm : ‖φ‖ = 1 := by
      have hsq : ‖φ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single b₀]
        · simp [φ]
        · intro b _ hne; simp [φ, hne]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      nlinarith [norm_nonneg φ]
    let prodVec : EuclideanSpace ℂ ((Bool × Bool) × B) :=
      WithLp.toLp 2 fun p => bell.ofLp p.1 * φ.ofLp p.2
    have hprod_norm : ‖prodVec‖ = 1 := by
      have hsq : ‖prodVec‖ ^ 2 = ‖bell‖ ^ 2 * ‖φ‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, prodVec, Fintype.sum_prod_type, norm_mul, mul_pow,
          ← Finset.mul_sum, ← Finset.sum_mul]
      rw [norm_bell, hφ_norm] at hsq
      nlinarith [norm_nonneg prodVec]
    have hraw_zero : raw = 0 := norm_eq_zero.mp hraw0
    have hinner0 : inner ℂ prodVec α = 0 := by
      rw [inner_eq_sum_star, Fintype.sum_prod_type (f := fun p : (Bool × Bool) × B =>
        star (prodVec.ofLp p) * α.ofLp p)]
      simp only [prodVec, star_mul']
      rw [Finset.sum_comm]
      calc
        ∑ b : B, ∑ a : Bool × Bool, star (bell.ofLp a) * star (φ.ofLp b) * α.ofLp (a, b)
            = ∑ b : B, star (φ.ofLp b) * raw.ofLp b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [raw, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by simp [hraw_zero]
    refine ⟨φ, hφ_norm, purifiedDistance_eq_of_rootFidelity_eq
      (isDensityMatrix_pureState hα) (isDensityMatrix_pureState hprod_norm)
      hmarg_dm (isDensityMatrix_pureState norm_bell) ?_⟩
    rw [rootFidelity_pureState α hprod_norm, hF_eq, hraw0, ← inner_conj_symm, hinner0,
      map_zero, norm_zero]
  · have hraw_pos : 0 < ‖raw‖ := lt_of_le_of_ne (norm_nonneg raw) (Ne.symm hraw0)
    let φ : EuclideanSpace ℂ B := ((‖raw‖⁻¹ : ℝ) : ℂ) • raw
    have hφ_norm : ‖φ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hraw_pos.le),
        inv_mul_cancel₀ hraw_pos.ne']
    let prodVec : EuclideanSpace ℂ ((Bool × Bool) × B) :=
      WithLp.toLp 2 fun p => bell.ofLp p.1 * φ.ofLp p.2
    have hprod_norm : ‖prodVec‖ = 1 := by
      have hsq : ‖prodVec‖ ^ 2 = ‖bell‖ ^ 2 * ‖φ‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, prodVec, Fintype.sum_prod_type, norm_mul, mul_pow,
          ← Finset.mul_sum, ← Finset.sum_mul]
      rw [norm_bell, hφ_norm] at hsq
      nlinarith [norm_nonneg prodVec]
    have hinner : inner ℂ prodVec α = (‖raw‖ : ℂ) := by
      rw [inner_eq_sum_star, Fintype.sum_prod_type (f := fun p : (Bool × Bool) × B =>
        star (prodVec.ofLp p) * α.ofLp p)]
      simp only [prodVec, star_mul']
      rw [Finset.sum_comm]
      have h1 : ∑ b : B, ∑ a : Bool × Bool, star (bell.ofLp a) * star (φ.ofLp b) * α.ofLp (a, b) =
          ∑ b : B, star (φ.ofLp b) * raw.ofLp b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [raw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1]
      have h2 : ∑ b : B, star (φ.ofLp b) * raw.ofLp b =
          ((‖raw‖⁻¹ : ℝ) : ℂ) * inner ℂ raw raw := by
        rw [inner_eq_sum_star]
        simp only [φ, PiLp.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [h2, inner_self_eq_norm_sq_to_K, sq]
      have hne : (‖raw‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hraw_pos.ne'
      simp only [Complex.ofReal_inv]
      change ((‖raw‖ : ℂ)⁻¹ * ((‖raw‖ : ℂ) * (‖raw‖ : ℂ))) = (‖raw‖ : ℂ)
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    refine ⟨φ, hφ_norm, purifiedDistance_eq_of_rootFidelity_eq
      (isDensityMatrix_pureState hα) (isDensityMatrix_pureState hprod_norm)
      hmarg_dm (isDensityMatrix_pureState norm_bell) ?_⟩
    rw [rootFidelity_pureState α hprod_norm, hF_eq, ← inner_conj_symm, hinner,
      Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg hraw_pos.le]

omit [DecidableEq M'] in
/-- Stinespring marginal for `id_R ⊗ 𝒟₀` acting on `M` of a purification `ψ` of `ρ₀`. -/
private theorem stinespring_left_marginal {X : Type*} [Fintype X]
    {ρ₀ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    {ψ : EuclideanSpace ℂ ((Bool × (M × M')) × X)} (hψ_marg : partialTraceRight (pureState ψ) = ρ₀)
    (𝒟₀ : QuantumChannel M Bool) :
    partialTraceRight (pureState (WithLp.toLp 2 (fun p : (Bool × Bool) ×
        (Fin 𝒟₀.numKraus × M' × X) =>
        ∑ m : M, 𝒟₀.stinespringIsometry (p.1.2, p.2.1) m *
          ψ.ofLp ((p.1.1, (m, p.2.2.1)), p.2.2.2)) :
      EuclideanSpace ℂ ((Bool × Bool) × (Fin 𝒟₀.numKraus × M' × X)))) =
      (QuantumChannel.idTensor Bool 𝒟₀).apply (traceOutThird ρ₀) := by
  ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
  rw [partialTraceRight_apply,
    Fintype.sum_prod_type (f := fun q : Fin 𝒟₀.numKraus × (M' × X) => _),
    QuantumChannel.apply_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  have hlhs :
      ∑ p : M' × X,
        (∑ m₁ : M, 𝒟₀.stinespringIsometry (q₁, e₀) m₁ * ψ.ofLp ((r₁, (m₁, p.1)), p.2)) *
          star (∑ m₂ : M, 𝒟₀.stinespringIsometry (q₂, e₀) m₂ * ψ.ofLp ((r₂, (m₂, p.1)), p.2)) =
      ∑ m₁ : M, ∑ m₂ : M,
        𝒟₀.kraus e₀ q₁ m₁ * traceOutThird ρ₀ (r₁, m₁) (r₂, m₂) * star (𝒟₀.kraus e₀ q₂ m₂) := by
    have hexp (p : M' × X) :
        (∑ m₁ : M, 𝒟₀.stinespringIsometry (q₁, e₀) m₁ * ψ.ofLp ((r₁, (m₁, p.1)), p.2)) *
          star (∑ m₂ : M, 𝒟₀.stinespringIsometry (q₂, e₀) m₂ * ψ.ofLp ((r₂, (m₂, p.1)), p.2)) =
        ∑ m₁ : M, ∑ m₂ : M,
          𝒟₀.kraus e₀ q₁ m₁ *
            (ψ.ofLp ((r₁, (m₁, p.1)), p.2) * star (ψ.ofLp ((r₂, (m₂, p.1)), p.2))) *
            star (𝒟₀.kraus e₀ q₂ m₂) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      simp only [QuantumChannel.stinespringIsometry_apply, star_mul']
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [traceOutThird_apply, ← hψ_marg]
    simp only [partialTraceRight_apply, pureState_apply, Fintype.sum_prod_type]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hrhs :
      ((QuantumChannel.idTensor Bool 𝒟₀).kraus e₀ * traceOutThird ρ₀ *
          ((QuantumChannel.idTensor Bool 𝒟₀).kraus e₀)ᴴ) (r₁, q₁) (r₂, q₂) =
      ∑ m₁ : M, ∑ m₂ : M,
        𝒟₀.kraus e₀ q₁ m₁ * traceOutThird ρ₀ (r₁, m₁) (r₂, m₂) * star (𝒟₀.kraus e₀ q₂ m₂) := by
    simp only [QuantumChannel.idTensor_kraus, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, star_mul']
    rw [Finset.sum_eq_single r₂]
    · simp only [ite_true, star_one, one_mul]
      rw [Finset.sum_comm]
      have h1 (m₂ : M) :
          (∑ b : Bool, ∑ m₁ : M,
              (if r₁ = b then (1 : ℂ) else 0) * 𝒟₀.kraus e₀ q₁ m₁ *
                traceOutThird ρ₀ (b, m₁) (r₂, m₂)) * star (𝒟₀.kraus e₀ q₂ m₂) =
          ∑ m₁ : M, 𝒟₀.kraus e₀ q₁ m₁ * traceOutThird ρ₀ (r₁, m₁) (r₂, m₂) *
            star (𝒟₀.kraus e₀ q₂ m₂) := by
        rw [Finset.sum_eq_single r₁]
        · simp only [ite_true, one_mul, Finset.sum_mul]
        · intro b _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ r₁) h
      simp_rw [h1]
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ r₂) h
  simpa only [pureState_apply] using hlhs.trans hrhs.symm

omit [DecidableEq M] in
/-- Stinespring marginal for `id_R ⊗ 𝒟₁` acting on `M'` of a purification `ψ` of `ρ₁`. -/
private theorem stinespring_right_marginal {X : Type*} [Fintype X]
    {ρ₁ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    {ψ : EuclideanSpace ℂ ((Bool × (M × M')) × X)} (hψ_marg : partialTraceRight (pureState ψ) = ρ₁)
    (𝒟₁ : QuantumChannel M' Bool) :
    partialTraceRight (pureState (WithLp.toLp 2 (fun p : (Bool × Bool) ×
        (Fin 𝒟₁.numKraus × M × X) =>
        ∑ m' : M', 𝒟₁.stinespringIsometry (p.1.2, p.2.1) m' *
          ψ.ofLp ((p.1.1, (p.2.2.1, m')), p.2.2.2)) :
      EuclideanSpace ℂ ((Bool × Bool) × (Fin 𝒟₁.numKraus × M × X)))) =
      (QuantumChannel.idTensor Bool 𝒟₁).apply (traceOutSecond ρ₁) := by
  ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
  rw [partialTraceRight_apply,
    Fintype.sum_prod_type (f := fun q : Fin 𝒟₁.numKraus × (M × X) => _),
    QuantumChannel.apply_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  have hlhs :
      ∑ p : M × X,
        (∑ m'₁ : M', 𝒟₁.stinespringIsometry (q₁, e₁) m'₁ * ψ.ofLp ((r₁, (p.1, m'₁)), p.2)) *
          star (∑ m'₂ : M', 𝒟₁.stinespringIsometry (q₂, e₁) m'₂ * ψ.ofLp ((r₂, (p.1, m'₂)), p.2)) =
      ∑ m'₁ : M', ∑ m'₂ : M',
        𝒟₁.kraus e₁ q₁ m'₁ * traceOutSecond ρ₁ (r₁, m'₁) (r₂, m'₂) * star (𝒟₁.kraus e₁ q₂ m'₂) := by
    have hexp (p : M × X) :
        (∑ m'₁ : M', 𝒟₁.stinespringIsometry (q₁, e₁) m'₁ * ψ.ofLp ((r₁, (p.1, m'₁)), p.2)) *
          star (∑ m'₂ : M', 𝒟₁.stinespringIsometry (q₂, e₁) m'₂ * ψ.ofLp ((r₂, (p.1, m'₂)), p.2)) =
        ∑ m'₁ : M', ∑ m'₂ : M',
          𝒟₁.kraus e₁ q₁ m'₁ *
            (ψ.ofLp ((r₁, (p.1, m'₁)), p.2) * star (ψ.ofLp ((r₂, (p.1, m'₂)), p.2))) *
            star (𝒟₁.kraus e₁ q₂ m'₂) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m'₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m'₂ _ => ?_
      simp only [QuantumChannel.stinespringIsometry_apply, star_mul']
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m'₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m'₂ _ => ?_
    rw [traceOutSecond_apply, ← hψ_marg]
    simp only [partialTraceRight_apply, pureState_apply, Fintype.sum_prod_type]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hrhs :
      ((QuantumChannel.idTensor Bool 𝒟₁).kraus e₁ * traceOutSecond ρ₁ *
          ((QuantumChannel.idTensor Bool 𝒟₁).kraus e₁)ᴴ) (r₁, q₁) (r₂, q₂) =
      ∑ m'₁ : M', ∑ m'₂ : M',
        𝒟₁.kraus e₁ q₁ m'₁ * traceOutSecond ρ₁ (r₁, m'₁) (r₂, m'₂) * star (𝒟₁.kraus e₁ q₂ m'₂) := by
    simp only [QuantumChannel.idTensor_kraus, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, star_mul']
    rw [Finset.sum_eq_single r₂]
    · simp only [ite_true, star_one, one_mul]
      rw [Finset.sum_comm]
      have h1 (m'₂ : M') :
          (∑ b : Bool, ∑ m'₁ : M',
              (if r₁ = b then (1 : ℂ) else 0) * 𝒟₁.kraus e₁ q₁ m'₁ *
                traceOutSecond ρ₁ (b, m'₁) (r₂, m'₂)) * star (𝒟₁.kraus e₁ q₂ m'₂) =
          ∑ m'₁ : M', 𝒟₁.kraus e₁ q₁ m'₁ * traceOutSecond ρ₁ (r₁, m'₁) (r₂, m'₂) *
            star (𝒟₁.kraus e₁ q₂ m'₂) := by
        rw [Finset.sum_eq_single r₁]
        · simp only [ite_true, one_mul, Finset.sum_mul]
        · intro b _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ r₁) h
      simp_rw [h1]
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ r₂) h
  simpa only [pureState_apply] using hlhs.trans hrhs.symm

/-- Figure 4 tensor overlap bound: if `|η₀⟩ = |Ψ⁺⟩_{R Q₀} ⊗ |u⟩_{Q₁ E₁ E₀ X}` and
`|η₁⟩ = |Ψ⁺⟩_{R Q₁} ⊗ |v⟩_{Q₀ E₀ E₁ X}` with unit vectors `u, v`, then
`‖⟨η₀ | η₁⟩‖ ≤ 1 / 2` and `P(|η₀⟩⟨η₀|, |η₁⟩⟨η₁|) ≥ √3 / 2`. -/
private theorem bell_prod_purifiedDistance_ge {E₀ E₁ X : Type*}
    [Fintype E₀] [DecidableEq E₀] [Fintype E₁] [DecidableEq E₁] [Fintype X] [DecidableEq X]
    {u : EuclideanSpace ℂ ((Bool × E₁) × E₀ × X)} (hu : ‖u‖ = 1)
    {v : EuclideanSpace ℂ ((Bool × E₀) × E₁ × X)} (hv : ‖v‖ = 1) :
    let η₀ : EuclideanSpace ℂ (Bool × (Bool × E₀) × (Bool × E₁) × X) := WithLp.toLp 2 fun p =>
      bell.ofLp (p.1, p.2.1.1) * u.ofLp (p.2.2.1, p.2.1.2, p.2.2.2)
    let η₁ : EuclideanSpace ℂ (Bool × (Bool × E₀) × (Bool × E₁) × X) := WithLp.toLp 2 fun p =>
      bell.ofLp (p.1, p.2.2.1.1) * v.ofLp (p.2.1, p.2.2.1.2, p.2.2.2)
    ‖η₀‖ = 1 ∧ ‖η₁‖ = 1 ∧ Real.sqrt 3 / 2 ≤ purifiedDistance (pureState η₀) (pureState η₁) := by
  intro η₀ η₁
  have hη₀_norm : ‖η₀‖ = 1 := by
    let e0 : (Bool × (Bool × E₀) × (Bool × E₁) × X) ≃ (Bool × Bool) × ((Bool × E₁) × E₀ × X) :=
      { toFun := fun p => ((p.1, p.2.1.1), (p.2.2.1, p.2.1.2, p.2.2.2))
        invFun := fun q => (q.1.1, (q.1.2, q.2.2.1), q.2.1, q.2.2.2)
        left_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ => rfl }
    have hsq : ‖η₀‖ ^ 2 = ‖bell‖ ^ 2 * ‖u‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      have hcomp : ∑ p : Bool × (Bool × E₀) × (Bool × E₁) × X, ‖η₀.ofLp p‖ ^ 2 =
          ∑ q : (Bool × Bool) × ((Bool × E₁) × E₀ × X), ‖bell.ofLp q.1 * u.ofLp q.2‖ ^ 2 :=
        e0.sum_comp fun q => ‖bell.ofLp q.1 * u.ofLp q.2‖ ^ 2
      rw [hcomp, Fintype.sum_prod_type]
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [norm_bell, hu] at hsq
    nlinarith [norm_nonneg η₀]
  have hη₁_norm : ‖η₁‖ = 1 := by
    let e1 : (Bool × (Bool × E₀) × (Bool × E₁) × X) ≃ (Bool × Bool) × ((Bool × E₀) × E₁ × X) :=
      { toFun := fun p => ((p.1, p.2.2.1.1), (p.2.1, p.2.2.1.2, p.2.2.2))
        invFun := fun q => (q.1.1, q.2.1, (q.1.2, q.2.2.1), q.2.2.2)
        left_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ => rfl }
    have hsq : ‖η₁‖ ^ 2 = ‖bell‖ ^ 2 * ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      have hcomp : ∑ p : Bool × (Bool × E₀) × (Bool × E₁) × X, ‖η₁.ofLp p‖ ^ 2 =
          ∑ q : (Bool × Bool) × ((Bool × E₀) × E₁ × X), ‖bell.ofLp q.1 * v.ofLp q.2‖ ^ 2 :=
        e1.sum_comp fun q => ‖bell.ofLp q.1 * v.ofLp q.2‖ ^ 2
      rw [hcomp, Fintype.sum_prod_type]
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [norm_bell, hv] at hsq
    nlinarith [norm_nonneg η₁]
  refine ⟨hη₀_norm, hη₁_norm, ?_⟩
  let uMid : EuclideanSpace ℂ (Bool × E₀ × E₁ × X) :=
    WithLp.toLp 2 fun p => u.ofLp ((p.1, p.2.2.1), p.2.1, p.2.2.2)
  let vMid : EuclideanSpace ℂ (Bool × E₀ × E₁ × X) :=
    WithLp.toLp 2 fun p => v.ofLp ((p.1, p.2.1), p.2.2.1, p.2.2.2)
  have huMid_norm : ‖uMid‖ = 1 := by
    let eu : (Bool × E₀ × E₁ × X) ≃ (Bool × E₁) × E₀ × X :=
      { toFun := fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)
        invFun := fun q => (q.1.1, q.2.1, q.1.2, q.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
    have hsq : ‖uMid‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, uMid]
      exact eu.sum_comp fun q => ‖u.ofLp q‖ ^ 2
    rw [hu] at hsq
    nlinarith [norm_nonneg uMid]
  have hvMid_norm : ‖vMid‖ = 1 := by
    let ev : (Bool × E₀ × E₁ × X) ≃ (Bool × E₀) × E₁ × X :=
      { toFun := fun p => ((p.1, p.2.1), p.2.2.1, p.2.2.2)
        invFun := fun q => (q.1.1, q.1.2, q.2.1, q.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
    have hsq : ‖vMid‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, vMid]
      exact ev.sum_comp fun q => ‖v.ofLp q‖ ^ 2
    rw [hv] at hsq
    nlinarith [norm_nonneg vMid]
  have hinner_eq : inner ℂ η₀ η₁ = ((2⁻¹ : ℝ) : ℂ) * inner ℂ uMid vMid := by
    simp_rw [inner_eq_sum_star]
    simp only [η₀, η₁, uMid, vMid, Fintype.sum_prod_type, star_mul', bell_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp only [ite_true]
      refine Finset.sum_congr rfl fun e₀ _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [ite_true]
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun x _ => ?_
        have hs2 : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
            ((2⁻¹ : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
            Real.sq_sqrt (by norm_num)]
        calc
          star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (u.ofLp ((r, e₁), e₀, x)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v.ofLp ((r, e₀), e₁, x))
              = (star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                  (star (u.ofLp ((r, e₁), e₀, x)) * v.ofLp ((r, e₀), e₁, x)) := by ring
          _ = ((2⁻¹ : ℝ) : ℂ) * (star (u.ofLp ((r, e₁), e₀, x)) * v.ofLp ((r, e₀), e₁, x)) := by
                rw [hs2]
      · intro q₁ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro q₀ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hinner_le : ‖inner ℂ η₀ η₁‖ ≤ 1 / 2 := by
    rw [hinner_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have hcs : ‖inner ℂ uMid vMid‖ ≤ ‖uMid‖ * ‖vMid‖ := norm_inner_le_norm (𝕜 := ℂ) uMid vMid
    rw [huMid_norm, hvMid_norm, mul_one] at hcs
    linarith
  have hsq_eq : purifiedDistance (pureState η₀) (pureState η₁) ^ 2 =
      1 - ‖inner ℂ η₀ η₁‖ ^ 2 := by
    rw [purifiedDistance_sq (isDensityMatrix_pureState hη₀_norm)
      (isDensityMatrix_pureState hη₁_norm), rootFidelity_pureState η₀ hη₁_norm]
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ purifiedDistance (pureState η₀) (pureState η₁) ^ 2 := by
    rw [hsq_eq, div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg (inner ℂ η₀ η₁)]
  nlinarith [purifiedDistance_nonneg (pureState η₀) (pureState η₁), Real.sqrt_nonneg 3]

/-- Applying a tensor product of two isometries `V ⊗ W` preserves inner products. -/
private theorem tensor_isometry_inner {X E₀ E₁ : Type*}
    [Fintype X] [Fintype E₀] [Fintype E₁]
    {V : Matrix (Bool × E₀) M ℂ} (hV : Vᴴ * V = 1)
    {W : Matrix (Bool × E₁) M' ℂ} (hW : Wᴴ * W = 1)
    (f g : EuclideanSpace ℂ ((Bool × (M × M')) × X)) :
    inner ℂ
      (WithLp.toLp 2 (fun p : Bool × (Bool × E₀) × (Bool × E₁) × X =>
        ∑ m : M, ∑ m' : M', V p.2.1 m * W p.2.2.1 m' * f.ofLp ((p.1, (m, m')), p.2.2.2)) :
        EuclideanSpace ℂ (Bool × (Bool × E₀) × (Bool × E₁) × X))
      (WithLp.toLp 2 (fun p : Bool × (Bool × E₀) × (Bool × E₁) × X =>
        ∑ m : M, ∑ m' : M', V p.2.1 m * W p.2.2.1 m' * g.ofLp ((p.1, (m, m')), p.2.2.2)) :
        EuclideanSpace ℂ (Bool × (Bool × E₀) × (Bool × E₁) × X)) = inner ℂ f g := by
  simp_rw [inner_eq_sum_star]
  have hstep1 :
      ∑ r : Bool, ∑ q₀ : Bool × E₀, ∑ q₁ : Bool × E₁, ∑ x : X,
        star (∑ m : M, ∑ m' : M', V q₀ m * W q₁ m' * f.ofLp ((r, (m, m')), x)) *
          (∑ m : M, ∑ m' : M', V q₀ m * W q₁ m' * g.ofLp ((r, (m, m')), x)) =
      ∑ r : Bool, ∑ q₀ : Bool × E₀, ∑ m' : M', ∑ x : X,
        star (∑ m : M, V q₀ m * f.ofLp ((r, (m, m')), x)) *
          (∑ m : M, V q₀ m * g.ofLp ((r, (m, m')), x)) := by
    have hrew (r : Bool) (q₀ : Bool × E₀) (q₁ : Bool × E₁) (x : X)
        (hvec : EuclideanSpace ℂ ((Bool × (M × M')) × X)) :
        ∑ m : M, ∑ m' : M', V q₀ m * W q₁ m' * hvec.ofLp ((r, (m, m')), x) =
          ∑ m' : M', W q₁ m' * (∑ m : M, V q₀ m * hvec.ofLp ((r, (m, m')), x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hrew]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q₀ _ => ?_
    rw [Finset.sum_comm]
    have hw := isometry_sum_inner hW (A := X)
      (fun p => ∑ m : M, V q₀ m * f.ofLp ((r, (m, p.2)), p.1))
      (fun p => ∑ m : M, V q₀ m * g.ofLp ((r, (m, p.2)), p.1))
    rw [hw]
    exact Finset.sum_comm
  have hstep2 :
      ∑ r : Bool, ∑ q₀ : Bool × E₀, ∑ m' : M', ∑ x : X,
        star (∑ m : M, V q₀ m * f.ofLp ((r, (m, m')), x)) *
          (∑ m : M, V q₀ m * g.ofLp ((r, (m, m')), x)) =
      ∑ r : Bool, ∑ m : M, ∑ m' : M', ∑ x : X,
        star (f.ofLp ((r, (m, m')), x)) * g.ofLp ((r, (m, m')), x) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcomm1 : ∑ q₀ : Bool × E₀, ∑ m' : M', ∑ x : X,
        star (∑ m : M, V q₀ m * f.ofLp ((r, (m, m')), x)) *
          (∑ m : M, V q₀ m * g.ofLp ((r, (m, m')), x)) =
        ∑ m' : M', ∑ x : X, ∑ q₀ : Bool × E₀,
          star (∑ m : M, V q₀ m * f.ofLp ((r, (m, m')), x)) *
            (∑ m : M, V q₀ m * g.ofLp ((r, (m, m')), x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_comm
    rw [hcomm1]
    have hv := isometry_sum_inner hV (A := M' × X)
      (fun p => f.ofLp ((r, (p.2, p.1.1)), p.1.2))
      (fun p => g.ofLp ((r, (p.2, p.1.1)), p.1.2))
    have hv' : ∑ m' : M', ∑ x : X, ∑ q₀ : Bool × E₀,
        star (∑ m : M, V q₀ m * f.ofLp ((r, (m, m')), x)) *
          (∑ m : M, V q₀ m * g.ofLp ((r, (m, m')), x)) =
        ∑ m' : M', ∑ x : X, ∑ m : M,
          star (f.ofLp ((r, (m, m')), x)) * g.ofLp ((r, (m, m')), x) := by
      simpa only [Fintype.sum_prod_type] using hv
    rw [hv']
    trans ∑ m' : M', ∑ m : M, ∑ x : X,
        star (f.ofLp ((r, (m, m')), x)) * g.ofLp ((r, (m, m')), x)
    · refine Finset.sum_congr rfl fun m' _ => Finset.sum_comm
    · exact Finset.sum_comm
  calc
    _ = ∑ r : Bool, ∑ q₀ : Bool × E₀, ∑ q₁ : Bool × E₁, ∑ x : X,
          star (∑ m : M, ∑ m' : M', V q₀ m * W q₁ m' * f.ofLp ((r, (m, m')), x)) *
            (∑ m : M, ∑ m' : M', V q₀ m * W q₁ m' * g.ofLp ((r, (m, m')), x)) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ r : Bool, ∑ m : M, ∑ m' : M', ∑ x : X,
          star (f.ofLp ((r, (m, m')), x)) * g.ofLp ((r, (m, m')), x) := hstep1.trans hstep2
    _ = _ := by
          simp only [Fintype.sum_prod_type]

omit [DecidableEq M] in
/-- Inner-product preservation on the left channel (`W` cancels between `ξ₀` and `η₀`). -/
private theorem frouting_left_overlap {X E₀ E₁ : Type*}
    [Fintype X] [Fintype E₀] [Fintype E₁]
    (V : Matrix (Bool × E₀) M ℂ) {W : Matrix (Bool × E₁) M' ℂ} (hW : Wᴴ * W = 1)
    (ψ₀U : EuclideanSpace ℂ ((Bool × (M × M')) × X))
    (φ₀ : EuclideanSpace ℂ (E₀ × M' × X)) :
    inner ℂ
      (WithLp.toLp 2 (fun p : Bool × (Bool × E₀) × (Bool × E₁) × X =>
        ∑ m : M, ∑ m' : M', V p.2.1 m * W p.2.2.1 m' * ψ₀U.ofLp ((p.1, (m, m')), p.2.2.2)) :
        EuclideanSpace ℂ (Bool × (Bool × E₀) × (Bool × E₁) × X))
      (WithLp.toLp 2 (fun p : Bool × (Bool × E₀) × (Bool × E₁) × X =>
        bell.ofLp (p.1, p.2.1.1) *
          (∑ m' : M', W p.2.2.1 m' * φ₀.ofLp (p.2.1.2, m', p.2.2.2))) :
        EuclideanSpace ℂ (Bool × (Bool × E₀) × (Bool × E₁) × X)) =
    inner ℂ
      (WithLp.toLp 2 (fun p : (Bool × Bool) × (E₀ × M' × X) =>
        ∑ m : M, V (p.1.2, p.2.1) m * ψ₀U.ofLp ((p.1.1, (m, p.2.2.1)), p.2.2.2)) :
        EuclideanSpace ℂ ((Bool × Bool) × (E₀ × M' × X)))
      (WithLp.toLp 2 (fun p : (Bool × Bool) × (E₀ × M' × X) =>
        bell.ofLp p.1 * φ₀.ofLp p.2) :
        EuclideanSpace ℂ ((Bool × Bool) × (E₀ × M' × X))) := by
  simp_rw [inner_eq_sum_star]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q₀ _ =>
    Finset.sum_congr rfl fun e₀ _ => ?_
  have hrew_ξ (q₁ : Bool × E₁) (x : X) :
      ∑ m : M, ∑ m' : M', V (q₀, e₀) m * W q₁ m' * ψ₀U.ofLp ((r, (m, m')), x) =
        ∑ m' : M', W q₁ m' * (∑ m : M, V (q₀, e₀) m * ψ₀U.ofLp ((r, (m, m')), x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hrew_η (q₁ : Bool × E₁) (x : X) :
      bell.ofLp (r, q₀) * (∑ m' : M', W q₁ m' * φ₀.ofLp (e₀, m', x)) =
        ∑ m' : M', W q₁ m' * (bell.ofLp (r, q₀) * φ₀.ofLp (e₀, m', x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => by ring
  have hlhs :
      ∑ q₁ : Bool × E₁, ∑ x : X,
        star (∑ m : M, ∑ m' : M', V (q₀, e₀) m * W q₁ m' * ψ₀U.ofLp ((r, (m, m')), x)) *
          (bell.ofLp (r, q₀) * (∑ m' : M', W q₁ m' * φ₀.ofLp (e₀, m', x))) =
      ∑ m' : M', ∑ x : X,
        star (∑ m : M, V (q₀, e₀) m * ψ₀U.ofLp ((r, (m, m')), x)) *
          (bell.ofLp (r, q₀) * φ₀.ofLp (e₀, m', x)) := by
    simp_rw [hrew_ξ, hrew_η]
    rw [Finset.sum_comm]
    have hw := isometry_sum_inner hW (A := X)
      (fun p => ∑ m : M, V (q₀, e₀) m * ψ₀U.ofLp ((r, (m, p.2)), p.1))
      (fun p => bell.ofLp (r, q₀) * φ₀.ofLp (e₀, p.2, p.1))
    rw [hw]
    exact Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using hlhs

omit [DecidableEq M'] in
/-- Inner-product preservation on the right channel (`V` cancels between `ξ₁` and `η₁`). -/
private theorem frouting_right_overlap {X E₀ E₁ : Type*}
    [Fintype X] [Fintype E₀] [Fintype E₁]
    {V : Matrix (Bool × E₀) M ℂ} (hV : Vᴴ * V = 1) (W : Matrix (Bool × E₁) M' ℂ)
    (ψ₁ : EuclideanSpace ℂ ((Bool × (M × M')) × X))
    (φ₁ : EuclideanSpace ℂ (E₁ × M × X)) :
    inner ℂ
      (WithLp.toLp 2 (fun p : Bool × (Bool × E₀) × (Bool × E₁) × X =>
        ∑ m : M, ∑ m' : M', V p.2.1 m * W p.2.2.1 m' * ψ₁.ofLp ((p.1, (m, m')), p.2.2.2)) :
        EuclideanSpace ℂ (Bool × (Bool × E₀) × (Bool × E₁) × X))
      (WithLp.toLp 2 (fun p : Bool × (Bool × E₀) × (Bool × E₁) × X =>
        bell.ofLp (p.1, p.2.2.1.1) *
          (∑ m : M, V p.2.1 m * φ₁.ofLp (p.2.2.1.2, m, p.2.2.2))) :
        EuclideanSpace ℂ (Bool × (Bool × E₀) × (Bool × E₁) × X)) =
    inner ℂ
      (WithLp.toLp 2 (fun p : (Bool × Bool) × (E₁ × M × X) =>
        ∑ m' : M', W (p.1.2, p.2.1) m' * ψ₁.ofLp ((p.1.1, (p.2.2.1, m')), p.2.2.2)) :
        EuclideanSpace ℂ ((Bool × Bool) × (E₁ × M × X)))
      (WithLp.toLp 2 (fun p : (Bool × Bool) × (E₁ × M × X) =>
        bell.ofLp p.1 * φ₁.ofLp p.2) :
        EuclideanSpace ℂ ((Bool × Bool) × (E₁ × M × X))) := by
  simp_rw [inner_eq_sum_star]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hswap :
      ∑ q₀ : Bool × E₀, ∑ q₁ : Bool × E₁, ∑ x : X,
        star (∑ m : M, ∑ m' : M', V q₀ m * W q₁ m' * ψ₁.ofLp ((r, (m, m')), x)) *
          (bell.ofLp (r, q₁.1) * (∑ m : M, V q₀ m * φ₁.ofLp (q₁.2, m, x))) =
      ∑ q₁ : Bool × E₁, ∑ q₀ : Bool × E₀, ∑ x : X,
        star (∑ m : M, V q₀ m * (∑ m' : M', W q₁ m' * ψ₁.ofLp ((r, (m, m')), x))) *
          (∑ m : M, V q₀ m * (bell.ofLp (r, q₁.1) * φ₁.ofLp (q₁.2, m, x))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₀ _ =>
      Finset.sum_congr rfl fun x _ => ?_
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
  have hstep := hswap
  simp only [Fintype.sum_prod_type] at hstep
  rw [hstep]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
  have hcomm : ∑ q₀ : Bool × E₀, ∑ x : X,
      star (∑ m : M, V q₀ m * (∑ m' : M', W (q₁, e₁) m' * ψ₁.ofLp ((r, (m, m')), x))) *
        (∑ m : M, V q₀ m * (bell.ofLp (r, q₁) * φ₁.ofLp (e₁, m, x))) =
      ∑ x : X, ∑ q₀ : Bool × E₀,
        star (∑ m : M, V q₀ m * (∑ m' : M', W (q₁, e₁) m' * ψ₁.ofLp ((r, (m, m')), x))) *
          (∑ m : M, V q₀ m * (bell.ofLp (r, q₁) * φ₁.ofLp (e₁, m, x))) := Finset.sum_comm
  have hv := isometry_sum_inner hV (A := X)
    (fun p => ∑ m' : M', W (q₁, e₁) m' * ψ₁.ofLp ((r, (p.2, m')), p.1))
    (fun p => bell.ofLp (r, q₁) * φ₁.ofLp (e₁, p.2, p.1))
  calc
    _ = ∑ q₀ : Bool × E₀, ∑ x : X,
          star (∑ m : M, V q₀ m * (∑ m' : M', W (q₁, e₁) m' * ψ₁.ofLp ((r, (m, m')), x))) *
            (∑ m : M, V q₀ m * (bell.ofLp (r, q₁) * φ₁.ofLp (e₁, m, x))) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ x : X, ∑ m : M,
          star (∑ m' : M', W (q₁, e₁) m' * ψ₁.ofLp ((r, (m, m')), x)) *
            (bell.ofLp (r, q₁) * φ₁.ofLp (e₁, m, x)) := hcomm.trans hv
    _ = _ := Finset.sum_comm

/-- Local unitary on the purifying register preserves norm and left marginal. -/
private theorem localUnitary_purification {X : Type*} [Fintype X] [DecidableEq X]
    {ψ : EuclideanSpace ℂ (X × X)} (hψ_norm : ‖ψ‖ = 1)
    {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) :
    let ψU : EuclideanSpace ℂ (X × X) := WithLp.toLp 2 (((1 : Matrix X X ℂ) ⊗ₖ U) *ᵥ ψ.ofLp)
    ‖ψU‖ = 1 ∧ partialTraceRight (pureState ψU) = partialTraceRight (pureState ψ) := by
  intro ψU
  have hUstar : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hnorm : ‖ψU‖ = 1 := by
    have hmul : ((1 : Matrix X X ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ U) = 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
        hUstar, one_kronecker_one]
    have hsq : ‖ψU‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hi1 : inner ℂ ψU ψU = star ψU.ofLp ⬝ᵥ ψU.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have hi2 : inner ℂ ψ ψ = star ψ.ofLp ⬝ᵥ ψ.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have hre1 := congrArg Complex.re hi1
      have hre2 := congrArg Complex.re hi2
      rw [show (inner ℂ ψU ψU).re = ‖ψU‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) ψU).symm] at hre1
      rw [show (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) ψ).symm] at hre2
      rw [hre1, hre2]
      congr 1
      change star (((1 : Matrix X X ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) ⬝ᵥ (((1 : Matrix X X ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) =
        star ψ.ofLp ⬝ᵥ ψ.ofLp
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hmul, vecMul_one]
    rw [hψ_norm] at hsq
    nlinarith [norm_nonneg ψU]
  refine ⟨hnorm, ?_⟩
  ext x₁ x₂
  simp only [partialTraceRight_apply, pureState_apply, ψU, mulVec, dotProduct,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  have hterm (x z : X) :
      ∑ a : X, ∑ b : X, (if x = a then (1 : ℂ) else 0) * U z b * ψ.ofLp (a, b) =
        ∑ b : X, U z b * ψ.ofLp (x, b) := by
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, one_mul]
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hterm]
  have hswap : ∑ z : X, (∑ b₁ : X, U z b₁ * ψ.ofLp (x₁, b₁)) *
      star (∑ b₂ : X, U z b₂ * ψ.ofLp (x₂, b₂)) =
      ∑ b₁ : X, ∑ b₂ : X, (Uᴴ * U) b₂ b₁ * (ψ.ofLp (x₁, b₁) * star (ψ.ofLp (x₂, b₂))) := by
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by simp only [conjTranspose_apply]; ring
  rw [hswap, hUstar]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_eq_single b₁]
  · simp
  · intro b₂ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ b₁) h

/-- Applying an isometry `Kᴴ K = 1` on the middle factor of a triple `(E × B × X)` preserves unit
norm. -/
private theorem isometry_middle_norm_eq_one {E B C X : Type*}
    [Fintype E] [Fintype B] [DecidableEq B] [Fintype C] [Fintype X]
    {K : Matrix C B ℂ} (hK : Kᴴ * K = 1)
    {φ : EuclideanSpace ℂ (E × B × X)} (hφ : ‖φ‖ = 1) :
    ‖(WithLp.toLp 2 (fun p : C × E × X => ∑ b : B, K p.1 b * φ.ofLp (p.2.1, b, p.2.2)) :
      EuclideanSpace ℂ (C × E × X))‖ = 1 := by
  let w : EuclideanSpace ℂ (C × E × X) :=
    WithLp.toLp 2 fun p => ∑ b : B, K p.1 b * φ.ofLp (p.2.1, b, p.2.2)
  have h1 : inner ℂ w w = inner ℂ φ φ := by
    simp_rw [inner_eq_sum_star]
    rw [Fintype.sum_prod_type (f := fun p : C × (E × X) => _), Finset.sum_comm]
    have h := isometry_sum_inner hK (A := E × X)
      (fun p => φ.ofLp (p.1.1, p.2, p.1.2)) (fun p => φ.ofLp (p.1.1, p.2, p.1.2))
    rw [h]
    rw [Fintype.sum_prod_type (f := fun p : E × X => _),
      Fintype.sum_prod_type (f := fun p : E × (B × X) => _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type (f := fun p : B × X => _)]
    exact Finset.sum_comm
  have hre := congrArg Complex.re h1
  rw [show (inner ℂ w w).re = ‖w‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm,
    show (inner ℂ φ φ).re = ‖φ‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) φ).symm, hφ] at hre
  nlinarith [norm_nonneg w]

/-- Product of `|bell⟩` with a unit vector has unit norm. -/
private theorem bell_prod_norm_eq_one {B : Type*} [Fintype B]
    {φ : EuclideanSpace ℂ B} (hφ : ‖φ‖ = 1) :
    ‖(WithLp.toLp 2 (fun p : (Bool × Bool) × B => bell.ofLp p.1 * φ.ofLp p.2) :
      EuclideanSpace ℂ ((Bool × Bool) × B))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (fun p : (Bool × Bool) × B => bell.ofLp p.1 * φ.ofLp p.2) :
      EuclideanSpace ℂ ((Bool × Bool) × B))‖ ^ 2 = ‖bell‖ ^ 2 * ‖φ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
  rw [norm_bell, hφ] at hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : (Bool × Bool) × B => bell.ofLp p.1 * φ.ofLp p.2) :
    EuclideanSpace ℂ ((Bool × Bool) × B))]

/-- **Quantitative purified-distance separation for `f`-routing** (Section 4.2, proof of
`lemma:Plowerbound` and `lemma:fRemptyintersection`, L1002-1041):
if `ρ₀ ∈ S̃^{ε₀}_0` and `ρ₁ ∈ S̃^{ε₁}_1`, then `P(ρ₀, ρ₁) ≥ √3 / 2 - ε₀ - ε₁`. -/
theorem frouting_purifiedDistance_lower_bound {ρ₀ ρ₁ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    {ε₀ ε₁ : ℝ} (h0 : ρ₀ ∈ froutingSet0 ε₀) (h1 : ρ₁ ∈ froutingSet1 ε₁) :
    Real.sqrt 3 / 2 - ε₀ - ε₁ ≤ purifiedDistance ρ₀ ρ₁ := by
  classical
  obtain ⟨hρ₀, 𝒟₀, h𝒟₀⟩ := h0
  obtain ⟨hρ₁, 𝒟₁, h𝒟₁⟩ := h1
  obtain ⟨ψ₀, hψ₀_norm, hψ₀_eq⟩ := exists_purification hρ₀
  obtain ⟨ψ₁, hψ₁_norm, hψ₁_eq⟩ := exists_purification hρ₁
  obtain ⟨U, hU, hF⟩ := exists_localUnitary_inner_eq_rootFidelity ψ₀ ψ₁
  set ψ₀U : EuclideanSpace ℂ ((Bool × (M × M')) × (Bool × (M × M'))) :=
    WithLp.toLp 2 (((1 : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) ⊗ₖ U) *ᵥ ψ₀.ofLp)
  obtain ⟨hψ₀U_norm, hψ₀U_marg0⟩ := localUnitary_purification hψ₀_norm hU
  have hψ₀U_marg : partialTraceRight (pureState ψ₀U) = ρ₀ := hψ₀U_marg0.trans hψ₀_eq
  set V : Matrix (Bool × Fin 𝒟₀.numKraus) M ℂ := 𝒟₀.stinespringIsometry
  set W : Matrix (Bool × Fin 𝒟₁.numKraus) M' ℂ := 𝒟₁.stinespringIsometry
  have hV : Vᴴ * V = 1 := 𝒟₀.stinespringIsometry_isometry
  have hW : Wᴴ * W = 1 := 𝒟₁.stinespringIsometry_isometry
  have hX_ne : Nonempty (Bool × (M × M')) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have ht : ρ₀.trace = 0 := by simp [Matrix.trace]
    rw [hρ₀.trace_eq_one] at ht
    exact one_ne_zero ht
  have hM_ne : Nonempty M := ⟨hX_ne.some.2.1⟩
  have hM'_ne : Nonempty M' := ⟨hX_ne.some.2.2⟩
  have hE₀_ne : Nonempty (Fin 𝒟₀.numKraus) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := congrFun (congrFun hV hM_ne.some) hM_ne.some
    simp [Matrix.mul_apply] at h1
  have hE₁_ne : Nonempty (Fin 𝒟₁.numKraus) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := congrFun (congrFun hW hM'_ne.some) hM'_ne.some
    simp [Matrix.mul_apply] at h1
  let α : EuclideanSpace ℂ ((Bool × Bool) × (Fin 𝒟₀.numKraus × M' × (Bool × (M × M')))) :=
    WithLp.toLp 2 fun p => ∑ m : M, V (p.1.2, p.2.1) m * ψ₀U.ofLp ((p.1.1, (m, p.2.2.1)), p.2.2.2)
  let β : EuclideanSpace ℂ ((Bool × Bool) × (Fin 𝒟₁.numKraus × M × (Bool × (M × M')))) :=
    WithLp.toLp 2 fun p =>
      ∑ m' : M', W (p.1.2, p.2.1) m' * ψ₁.ofLp ((p.1.1, (p.2.2.1, m')), p.2.2.2)
  have hα_marg : partialTraceRight (pureState α) =
      (QuantumChannel.idTensor Bool 𝒟₀).apply (traceOutThird ρ₀) :=
    stinespring_left_marginal hψ₀U_marg 𝒟₀
  have hβ_marg : partialTraceRight (pureState β) =
      (QuantumChannel.idTensor Bool 𝒟₁).apply (traceOutSecond ρ₁) :=
    stinespring_right_marginal hψ₁_eq 𝒟₁
  have hα_norm : ‖α‖ = 1 := by
    have htr := trace_partialTraceRight (pureState α)
    rw [hα_marg, (QuantumChannel.idTensor Bool 𝒟₀).trace_apply,
      (isDensityMatrix_traceOutThird hρ₀).trace_eq_one, trace_pureState] at htr
    have hsq : ‖α‖ ^ 2 = 1 := by exact_mod_cast htr.symm
    nlinarith [norm_nonneg α]
  have hβ_norm : ‖β‖ = 1 := by
    have htr := trace_partialTraceRight (pureState β)
    rw [hβ_marg, (QuantumChannel.idTensor Bool 𝒟₁).trace_apply,
      (isDensityMatrix_traceOutSecond hρ₁).trace_eq_one, trace_pureState] at htr
    have hsq : ‖β‖ ^ 2 = 1 := by exact_mod_cast htr.symm
    nlinarith [norm_nonneg β]
  obtain ⟨φ₀, hφ₀_norm, hα_dist⟩ := exists_bell_product_purifiedDistance_eq hα_norm
  obtain ⟨φ₁, hφ₁_norm, hβ_dist⟩ := exists_bell_product_purifiedDistance_eq hβ_norm
  rw [hα_marg] at hα_dist
  rw [hβ_marg] at hβ_dist
  let ξ₀ : EuclideanSpace ℂ
      (Bool × (Bool × Fin 𝒟₀.numKraus) × (Bool × Fin 𝒟₁.numKraus) × (Bool × (M × M'))) :=
    WithLp.toLp 2 fun p =>
      ∑ m : M, ∑ m' : M', V p.2.1 m * W p.2.2.1 m' * ψ₀U.ofLp ((p.1, (m, m')), p.2.2.2)
  let ξ₁ : EuclideanSpace ℂ
      (Bool × (Bool × Fin 𝒟₀.numKraus) × (Bool × Fin 𝒟₁.numKraus) × (Bool × (M × M'))) :=
    WithLp.toLp 2 fun p =>
      ∑ m : M, ∑ m' : M', V p.2.1 m * W p.2.2.1 m' * ψ₁.ofLp ((p.1, (m, m')), p.2.2.2)
  let u : EuclideanSpace ℂ ((Bool × Fin 𝒟₁.numKraus) × Fin 𝒟₀.numKraus × (Bool × (M × M'))) :=
    WithLp.toLp 2 fun p => ∑ m' : M', W p.1 m' * φ₀.ofLp (p.2.1, m', p.2.2)
  let v : EuclideanSpace ℂ ((Bool × Fin 𝒟₀.numKraus) × Fin 𝒟₁.numKraus × (Bool × (M × M'))) :=
    WithLp.toLp 2 fun p => ∑ m : M, V p.1 m * φ₁.ofLp (p.2.1, m, p.2.2)
  let η₀ : EuclideanSpace ℂ
      (Bool × (Bool × Fin 𝒟₀.numKraus) × (Bool × Fin 𝒟₁.numKraus) × (Bool × (M × M'))) :=
    WithLp.toLp 2 fun p => bell.ofLp (p.1, p.2.1.1) * u.ofLp (p.2.2.1, p.2.1.2, p.2.2.2)
  let η₁ : EuclideanSpace ℂ
      (Bool × (Bool × Fin 𝒟₀.numKraus) × (Bool × Fin 𝒟₁.numKraus) × (Bool × (M × M'))) :=
    WithLp.toLp 2 fun p => bell.ofLp (p.1, p.2.2.1.1) * v.ofLp (p.2.1, p.2.2.1.2, p.2.2.2)
  have hu_norm : ‖u‖ = 1 := isometry_middle_norm_eq_one hW hφ₀_norm
  have hv_norm : ‖v‖ = 1 := isometry_middle_norm_eq_one hV hφ₁_norm
  obtain ⟨hη₀_norm, hη₁_norm, hdist_η⟩ := bell_prod_purifiedDistance_ge hu_norm hv_norm
  have hξ₀_norm : ‖ξ₀‖ = 1 := by
    have h := congrArg Complex.re (tensor_isometry_inner hV hW ψ₀U ψ₀U)
    rw [show (inner ℂ ξ₀ ξ₀).re = ‖ξ₀‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) ξ₀).symm,
      show (inner ℂ ψ₀U ψ₀U).re = ‖ψ₀U‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) ψ₀U).symm,
      hψ₀U_norm] at h
    nlinarith [norm_nonneg ξ₀]
  have hξ₁_norm : ‖ξ₁‖ = 1 := by
    have h := congrArg Complex.re (tensor_isometry_inner hV hW ψ₁ ψ₁)
    rw [show (inner ℂ ξ₁ ξ₁).re = ‖ξ₁‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) ξ₁).symm,
      show (inner ℂ ψ₁ ψ₁).re = ‖ψ₁‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) ψ₁).symm,
      hψ₁_norm] at h
    nlinarith [norm_nonneg ξ₁]
  -- (1) `P(|ξ₀⟩⟨ξ₀|, |ξ₁⟩⟨ξ₁|) = P(ρ₀, ρ₁)`.
  have hdist_ξ : purifiedDistance (pureState ξ₀) (pureState ξ₁) = purifiedDistance ρ₀ ρ₁ :=
    purifiedDistance_eq_of_rootFidelity_eq (isDensityMatrix_pureState hξ₀_norm)
      (isDensityMatrix_pureState hξ₁_norm) hρ₀ hρ₁ (by
        rw [rootFidelity_pureState ξ₀ hξ₁_norm, tensor_isometry_inner hV hW ψ₀U ψ₁, hF,
          hψ₀_eq, hψ₁_eq, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg ρ₀ ρ₁)])
  -- (2) `P(|ξ₀⟩⟨ξ₀|, |η₀⟩⟨η₀|) ≤ ε₀`.
  have hdist_0 : purifiedDistance (pureState ξ₀) (pureState η₀) ≤ ε₀ := by
    let p0 : EuclideanSpace ℂ ((Bool × Bool) × (Fin 𝒟₀.numKraus × M' × (Bool × (M × M')))) :=
      WithLp.toLp 2 fun p => bell.ofLp p.1 * φ₀.ofLp p.2
    have hp0_norm : ‖p0‖ = 1 := bell_prod_norm_eq_one hφ₀_norm
    have heq : purifiedDistance (pureState ξ₀) (pureState η₀) =
        purifiedDistance (pureState α) (pureState p0) :=
      purifiedDistance_eq_of_rootFidelity_eq (isDensityMatrix_pureState hξ₀_norm)
        (isDensityMatrix_pureState hη₀_norm) (isDensityMatrix_pureState hα_norm)
        (isDensityMatrix_pureState hp0_norm) (by
          rw [rootFidelity_pureState ξ₀ hη₀_norm, rootFidelity_pureState α hp0_norm,
            frouting_left_overlap V hW ψ₀U φ₀])
    rw [heq, hα_dist]
    exact h𝒟₀
  -- (3) `P(|ξ₁⟩⟨ξ₁|, |η₁⟩⟨η₁|) ≤ ε₁`.
  have hdist_1 : purifiedDistance (pureState ξ₁) (pureState η₁) ≤ ε₁ := by
    let p1 : EuclideanSpace ℂ ((Bool × Bool) × (Fin 𝒟₁.numKraus × M × (Bool × (M × M')))) :=
      WithLp.toLp 2 fun p => bell.ofLp p.1 * φ₁.ofLp p.2
    have hp1_norm : ‖p1‖ = 1 := bell_prod_norm_eq_one hφ₁_norm
    have heq : purifiedDistance (pureState ξ₁) (pureState η₁) =
        purifiedDistance (pureState β) (pureState p1) :=
      purifiedDistance_eq_of_rootFidelity_eq (isDensityMatrix_pureState hξ₁_norm)
        (isDensityMatrix_pureState hη₁_norm) (isDensityMatrix_pureState hβ_norm)
        (isDensityMatrix_pureState hp1_norm) (by
          rw [rootFidelity_pureState ξ₁ hη₁_norm, rootFidelity_pureState β hp1_norm,
            frouting_right_overlap hV W ψ₁ φ₁])
    rw [heq, hβ_dist]
    exact h𝒟₁
  -- (4) Combine via purified-distance triangle inequality on `pureState`.
  have htri1 := purifiedDistance_triangle (isDensityMatrix_pureState hη₀_norm)
    (isDensityMatrix_pureState hξ₀_norm) (isDensityMatrix_pureState hη₁_norm)
  have htri2 := purifiedDistance_triangle (isDensityMatrix_pureState hξ₀_norm)
    (isDensityMatrix_pureState hξ₁_norm) (isDensityMatrix_pureState hη₁_norm)
  rw [purifiedDistance_comm (pureState η₀) (pureState ξ₀)] at htri1
  rw [hdist_ξ] at htri2
  have hdist_η' : Real.sqrt 3 / 2 ≤ purifiedDistance (pureState η₀) (pureState η₁) := by
    convert hdist_η
  linarith

/-- **Lemma (`lemma:Plowerbound`, Section 4.2, L1002-1028)**:
if `ρ₀ ∈ S̃^0_0` and `ρ₁ ∈ S̃^0_1`, then `P(ρ₀, ρ₁) ≥ √3 / 2`. -/
theorem frouting_purifiedDistance_ge_sqrt_three_div_two
    {ρ₀ ρ₁ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    (h0 : ρ₀ ∈ froutingSet0 0) (h1 : ρ₁ ∈ froutingSet1 0) :
    Real.sqrt 3 / 2 ≤ purifiedDistance ρ₀ ρ₁ := by
  simpa using frouting_purifiedDistance_lower_bound h0 h1

/-- **Lemma (`lemma:fRemptyintersection`, Section 4.2, L1031-1041)**:
if `ε < √3 / 4`, then `S̃^ε_0 ∩ S̃^ε_1 = ∅`. -/
theorem frouting_disjoint_sets {ε : ℝ} (hε : ε < Real.sqrt 3 / 4) :
    (froutingSet0 (M := M) (M' := M') ε) ∩ froutingSet1 ε = ∅ := by
  ext ρ
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h0 h1
  have hlb := frouting_purifiedDistance_lower_bound h0 h1
  rw [purifiedDistance_self h0.1] at hlb
  linarith

end Papers.arxiv_2402_18648
