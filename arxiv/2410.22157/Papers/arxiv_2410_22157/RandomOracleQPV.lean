module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Escolà-Farràs, Léo Colisson Palais,
   Florian Speelman, "A quantum cloning game with applications to quantum position
   verification", arXiv:2410.22157, https://arxiv.org/abs/2410.22157, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2025.2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22157.RoutingNoPE
public import Papers.arxiv_2410_22157.UnruhReprog
public import Cslib.Crypto.Negligible
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application to Quantum Position Verification in the Quantum Random Oracle Model

Formalizes Theorem 8 (`\label{thm:securityQPVinRO}`, `main.tex:375-388, 594-636`) of
arXiv:2410.22157 using Unruh's reprogrammable quantum random oracle lemma (`UnruhReprog`,
Lemma 13) and Theorem 4 (`ParallelCloning`):

- **Theorem 8 (`\label{thm:securityQPVinRO}`, `main.tex:380-386, 594-636`)**:
  `qrom_eprRouting_sound` (plus bundled Definition-5 form `isAlphaSound_qrom_eprRouting`), showing
  that for any (arbitrarily entangled) quantum random oracle adversary making at most `q` queries
  to `H : BitString ℓ → BitString n`, the EPR-purified `(H, n)`-routing QPV protocol (Game 2) is
  `(2 * q * 2 ^ (-ℓ / 2) + (1 / 2 + 1 / (2 * √2)) ^ n)`-sound.
- **Negligibility corollary (`main.tex:385`)**: `qrom_soundness_negligible`, proving via
  `Cslib.Crypto.Negligible` and `Cslib.PolynomiallyBounded` that the soundness bound is negligible
  when `q` is polynomially bounded and `ℓ` grows polynomially in `n`.
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib Cslib.Quantum Cslib.Crypto
open scoped BigOperators NNReal Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### Entangled QROM adversaries and Theorem 8 -/

/-- A general (arbitrarily entangled) adversary against the `(H, n)`-routing QPV protocol in the
quantum random oracle model (`main.tex:375-386`, Figure 2 at `main.tex:341-358`, Games 2–4 at
`main.tex:605-636`):
- Before `t = 0`, Alice and Bob share an arbitrary entangled unit state `initState` on
  `E_A0 × E_B0`.
- Phase 1 (`t = 0 → t = 1`): Alice intercepts `Q` (`n` qubits) and `r₀ : BitString ℓ`, runs a
  local `q_A`-query quantum oracle algorithm `A₀^H(r₀)` using the coherent XOR oracle
  `valueOracle addStep H`, and splits into kept register `M_AA` and message `M_AB` sent to Bob.
  Simultaneously, Bob receives `r₁ : BitString ℓ`, runs a disjoint local `q_B`-query quantum oracle
  algorithm `B₀^H(r₁)` on `E_B0`, and splits into message `M_BA` sent to Alice and kept register
  `M_BB`. Classical inputs `(r₀, r₁)` are exchanged during the simultaneous communication round.
- Phase 2 (`t = 1 → t = 2`): Alice applies a local isometry `alicePost G r₀ r₁` (which may access
  the entire oracle `G` arbitrarily many times and discard ancilla `E_A1`), and Bob applies a local
  isometry `bobPost G r₀ r₁` (discarding ancilla `E_B1`), sending their `n`-qubit outputs to `V_0`
  and `V_1`. -/
structure QROMRoutingAttack (n ℓ q_A q_B : ℕ)
    (E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1 : Type*)
    [Fintype E_A0] [Fintype E_B0] [Fintype W_A] [Fintype W_B]
    [Fintype M_AA] [Fintype M_AB] [Fintype M_BA] [Fintype M_BB]
    [Fintype E_A1] [Fintype E_B1] where
  /-- Arbitrary pre-shared entangled pure state on `E_A0 × E_B0` prepared before `t = 0`. -/
  initState : EuclideanSpace ℂ (E_A0 × E_B0)
  /-- Normalization of the pre-shared entangled state. -/
  norm_initState : ‖initState‖ = 1
  /-- Alice's Phase-1 embedding of `(Q × E_A0)` into her oracle-query registers on input `r₀`. -/
  aliceInit : BitString ℓ →
    EuclideanSpace ℂ (BitString n × E_A0) →ₗᵢ[ℂ] ValueState (BitString ℓ) (BitString n) W_A
  /-- Alice's Phase-1 local step isometries between her `q_A` coherent queries to `H`. -/
  aliceStep : BitString ℓ → ℕ →
    ValueState (BitString ℓ) (BitString n) W_A →ₗᵢ[ℂ] ValueState (BitString ℓ) (BitString n) W_A
  /-- Alice's Phase-1 splitting isometry into kept `M_AA` and message `M_AB` sent to Bob. -/
  aliceSplit : BitString ℓ →
    ValueState (BitString ℓ) (BitString n) W_A →ₗᵢ[ℂ] EuclideanSpace ℂ (M_AA × M_AB)
  /-- Bob's Phase-1 embedding of `E_B0` into his oracle-query registers on input `r₁`. -/
  bobInit : BitString ℓ →
    EuclideanSpace ℂ E_B0 →ₗᵢ[ℂ] ValueState (BitString ℓ) (BitString n) W_B
  /-- Bob's Phase-1 local step isometries between his `q_B` coherent queries to `H`. -/
  bobStep : BitString ℓ → ℕ →
    ValueState (BitString ℓ) (BitString n) W_B →ₗᵢ[ℂ] ValueState (BitString ℓ) (BitString n) W_B
  /-- Bob's Phase-1 splitting isometry into message `M_BA` sent to Alice and kept `M_BB`. -/
  bobSplit : BitString ℓ →
    ValueState (BitString ℓ) (BitString n) W_B →ₗᵢ[ℂ] EuclideanSpace ℂ (M_BA × M_BB)
  /-- Alice's Phase-2 local isometry on `(M_AA × M_BA)` with full access to `G` and `(r₀, r₁)`. -/
  alicePost : (BitString ℓ → BitString n) → BitString ℓ → BitString ℓ →
    EuclideanSpace ℂ (M_AA × M_BA) →ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n × E_A1)
  /-- Bob's Phase-2 local isometry on `(M_AB × M_BB)` with full access to `G` and `(r₀, r₁)`. -/
  bobPost : (BitString ℓ → BitString n) → BitString ℓ → BitString ℓ →
    EuclideanSpace ℂ (M_AB × M_BB) →ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n × E_B1)

section QROMExecution

variable {n ℓ q_A q_B : ℕ}
variable {E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1 : Type*}
variable [Fintype E_A0] [Fintype E_B0] [Fintype W_A] [Fintype W_B]
variable [Fintype M_AA] [Fintype M_AB] [Fintype M_BA] [Fintype M_BB]
variable [Fintype E_A1] [Fintype E_B1]

/-- Initial tripartite unit state `|Φ⁺⟩^{⊗ n}_{R Q} ⊗ |initState⟩_{E_A0 E_B0}` on
`R × (Q × E_A0) × E_B0`. -/
noncomputable def qromInitState
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) :
    EuclideanSpace ℂ (BitString n × (BitString n × E_A0) × E_B0) :=
  WithLp.toLp 2 fun p =>
    (parallelBellState n).ofLp (p.1, p.2.1.1) * atk.initState.ofLp (p.2.1.2, p.2.2)

theorem norm_qromInitState
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) :
    ‖qromInitState atk‖ = 1 := by
  let e : (BitString n × (BitString n × E_A0) × E_B0) ≃
      ((BitString n × BitString n) × (E_A0 × E_B0)) :=
    { toFun := fun p => ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
      invFun := fun q => (q.1.1, (q.1.2, q.2.1), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsq : ‖qromInitState atk‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_equiv e _ (fun q =>
      ‖(parallelBellState n).ofLp q.1‖ ^ 2 * ‖atk.initState.ofLp q.2‖ ^ 2)
      (fun p => by simp [qromInitState, e, mul_pow])]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∑ rq : BitString n × BitString n, ‖(parallelBellState n).ofLp rq‖ ^ 2 = 1 := by
      have h := norm_parallelBellState n
      have h2 : ‖parallelBellState n‖ ^ 2 = 1 := by rw [h, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h2
    have h2 : ∑ ab : E_A0 × E_B0, ‖atk.initState.ofLp ab‖ ^ 2 = 1 := by
      have h := atk.norm_initState
      have h3 : ‖atk.initState‖ ^ 2 = 1 := by rw [h, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h3
    rw [h1, h2, mul_one]
  nlinarith [norm_nonneg (qromInitState atk)]

/-- Alice's Phase-1 local isometry `A₀^H(r₀) : (Q × E_A0) →ₗᵢ (M_AA × M_AB)`. -/
noncomputable def alicePhase1
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H : BitString ℓ → BitString n) (r₀ : BitString ℓ) :
    EuclideanSpace ℂ (BitString n × E_A0) →ₗᵢ[ℂ] EuclideanSpace ℂ (M_AA × M_AB) :=
  (atk.aliceSplit r₀).comp
    ((runValueIso addStep (atk.aliceStep r₀) H q_A).comp (atk.aliceInit r₀))

/-- Bob's Phase-1 local isometry `B₀^H(r₁) : E_B0 →ₗᵢ (M_BA × M_BB)`. -/
noncomputable def bobPhase1
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H : BitString ℓ → BitString n) (r₁ : BitString ℓ) :
    EuclideanSpace ℂ E_B0 →ₗᵢ[ℂ] EuclideanSpace ℂ (M_BA × M_BB) :=
  (atk.bobSplit r₁).comp
    ((runValueIso addStep (atk.bobStep r₁) H q_B).comp (atk.bobInit r₁))

/-- Simultaneous 1-round communication swap `M_AB ↔ M_BA` at `t = 1`. -/
def commSwapEquiv (n : ℕ) (M_AA M_AB M_BA M_BB : Type*) :
    (BitString n × (M_AA × M_AB) × (M_BA × M_BB)) ≃
      (BitString n × (M_AA × M_BA) × (M_AB × M_BB)) where
  toFun p := (p.1, (p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2))
  invFun q := (q.1, (q.2.1.1, q.2.2.1), (q.2.1.2, q.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Joint state at `t = 1` (immediately after Phase 1 and simultaneous communication) when Alice's
Phase-1 oracle is `H_A` and Bob's Phase-1 oracle is `H_B`. -/
noncomputable def qromMidState
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H_A H_B : BitString ℓ → BitString n) (r₀ r₁ : BitString ℓ) :
    EuclideanSpace ℂ (BitString n × (M_AA × M_BA) × (M_AB × M_BB)) :=
  reindexIsometry (commSwapEquiv n M_AA M_AB M_BA M_BB)
    (tensorRightIsometry (BitString n)
      ((tensorRightIsometry (M_AA × M_AB) (bobPhase1 atk H_B r₁)).comp
        (tensorLeftIsometry E_B0 (alicePhase1 atk H_A r₀)))
      (qromInitState atk))

theorem norm_qromMidState
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H_A H_B : BitString ℓ → BitString n) (r₀ r₁ : BitString ℓ) :
    ‖qromMidState atk H_A H_B r₀ r₁‖ = 1 := by
  simp only [qromMidState, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map,
    norm_qromInitState]

/-- Phase-2 joint isometry `I_R ⊗ alicePost G r₀ r₁ ⊗ bobPost G r₀ r₁`. -/
noncomputable def qromPhase2Iso
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (G : BitString ℓ → BitString n) (r₀ r₁ : BitString ℓ) :
    EuclideanSpace ℂ (BitString n × (M_AA × M_BA) × (M_AB × M_BB)) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (BitString n × (BitString n × E_A1) × (BitString n × E_B1)) :=
  tensorRightIsometry (BitString n)
    ((tensorRightIsometry (BitString n × E_A1) (atk.bobPost G r₀ r₁)).comp
      (tensorLeftIsometry (M_AB × M_BB) (atk.alicePost G r₀ r₁)))

/-- Final tripartite unit state at `t = 2` on `R × (A × E_A1) × (B × E_B1)`. -/
noncomputable def qromFinalState
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H_A H_B G : BitString ℓ → BitString n) (r₀ r₁ : BitString ℓ) :
    EuclideanSpace ℂ (BitString n × (BitString n × E_A1) × (BitString n × E_B1)) :=
  qromPhase2Iso atk G r₀ r₁ (qromMidState atk H_A H_B r₀ r₁)

theorem norm_qromFinalState
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H_A H_B G : BitString ℓ → BitString n) (r₀ r₁ : BitString ℓ) :
    ‖qromFinalState atk H_A H_B G r₀ r₁‖ = 1 := by
  rw [qromFinalState, LinearIsometry.norm_map, norm_qromMidState]

/-- EPR-purified Bell verification projector lifted to `R × (A × E_A1) × (B × E_B1)`. -/
noncomputable def qromVerifyProj [DecidableEq E_A1] [DecidableEq E_B1] (x : BitString n) :
    Matrix (BitString n × (BitString n × E_A1) × (BitString n × E_B1))
      (BitString n × (BitString n × E_A1) × (BitString n × E_B1)) ℂ :=
  Matrix.reindex (liftAuxEquiv n E_A1 E_B1).symm (liftAuxEquiv n E_A1 E_B1).symm
    (parallelBellProj n x ⊗ₖ (1 : Matrix (E_A1 × E_B1) (E_A1 × E_B1) ℂ))

private theorem isOrthProj_parallelBellProj (n : ℕ) (x : BitString n) :
    IsOrthProj (parallelBellProj n x) := by
  refine ⟨?_, ?_⟩
  · change (parallelBellProj n x)ᴴ = parallelBellProj n x
    ext p q
    simp only [conjTranspose_apply, parallelBellProj_apply, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hh := congrFun (congrFun (isOrthProj_coordBellProj (x i)).isHermitian.eq
      (p.1 i, p.2.1 i, p.2.2 i)) (q.1 i, q.2.1 i, q.2.2 i)
    simpa [conjTranspose_apply] using hh
  · let e : ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃
        (Fin n → Bool × Bool × Bool) :=
      { toFun := fun p i => (p.1 i, p.2.1 i, p.2.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun _ => rfl }
    ext p q
    simp only [Matrix.mul_apply, parallelBellProj_apply]
    rw [Fintype.sum_equiv e
      (fun m =>
        (∏ i : Fin n, coordBellProj (x i) (p.1 i, p.2.1 i, p.2.2 i) (m.1 i, m.2.1 i, m.2.2 i)) *
        (∏ i : Fin n, coordBellProj (x i) (m.1 i, m.2.1 i, m.2.2 i) (q.1 i, q.2.1 i, q.2.2 i)))
      (fun f =>
        (∏ i : Fin n, coordBellProj (x i) (p.1 i, p.2.1 i, p.2.2 i) (f i)) *
        (∏ i : Fin n, coordBellProj (x i) (f i) (q.1 i, q.2.1 i, q.2.2 i)))
      (fun _ => rfl)]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (m : Bool × Bool × Bool) =>
      coordBellProj (x i) (p.1 i, p.2.1 i, p.2.2 i) m *
        coordBellProj (x i) m (q.1 i, q.2.1 i, q.2.2 i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hm := congrFun (congrFun (isOrthProj_coordBellProj (x i)).mul_self
      (p.1 i, p.2.1 i, p.2.2 i)) (q.1 i, q.2.1 i, q.2.2 i)
    simpa [Matrix.mul_apply] using hm

theorem isOrthProj_qromVerifyProj [DecidableEq E_A1] [DecidableEq E_B1] (x : BitString n) :
    IsOrthProj (qromVerifyProj (E_A1 := E_A1) (E_B1 := E_B1) x) :=
  ((isOrthProj_parallelBellProj n x).kronecker IsOrthProj.one).reindex _

/-- Conditional acceptance probability for fixed `(H_A, H_B, G, r₀, r₁, x)`. -/
noncomputable def qromAcceptAt [DecidableEq E_A1] [DecidableEq E_B1]
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H_A H_B G : BitString ℓ → BitString n) (r₀ r₁ : BitString ℓ) (x : BitString n) : ℝ :=
  (qromVerifyProj (E_A1 := E_A1) (E_B1 := E_B1) x *
    pureState (qromFinalState atk H_A H_B G r₀ r₁)).trace.re

/-- **Game 2 acceptance probability (`main.tex:605-609`)**: real EPR-purified `(H, n)`-routing
protocol where `H` is sampled uniformly and never reprogrammed, and `x = H (r₀ + r₁)`. -/
noncomputable def qromGame2AcceptProb [DecidableEq E_A1] [DecidableEq E_B1]
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) : ℝ :=
  𝔼 H : BitString ℓ → BitString n, 𝔼 r₀ : BitString ℓ, 𝔼 r₁ : BitString ℓ,
    qromAcceptAt atk H H H r₀ r₁ (H (r₀ + r₁))

/-- **Hybrid Game 2.5 acceptance probability**: `A₀` queries `H` while `B₀, A₁, B₁` query the
reprogrammed oracle `H' = H[r₀ + r₁ ↦ x]`. -/
private noncomputable def qromGame25AcceptProb [DecidableEq E_A1] [DecidableEq E_B1]
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) : ℝ :=
  𝔼 H : BitString ℓ → BitString n, 𝔼 x : BitString n, 𝔼 r₀ : BitString ℓ, 𝔼 r₁ : BitString ℓ,
    qromAcceptAt atk H (Function.update H (r₀ + r₁) x) (Function.update H (r₀ + r₁) x) r₀ r₁ x

/-- **Game 3 acceptance probability (`main.tex:610-617`)**: both `A₀` and `B₀` query `H` before
`t = 1`, then `x` is sampled freshly and `H` is reprogrammed to `H' = H[r₀ + r₁ ↦ x]` for
`A₁, B₁` and verification. -/
noncomputable def qromGame3AcceptProb [DecidableEq E_A1] [DecidableEq E_B1]
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) : ℝ :=
  𝔼 H : BitString ℓ → BitString n, 𝔼 x : BitString n, 𝔼 r₀ : BitString ℓ, 𝔼 r₁ : BitString ℓ,
    qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x

/-! ### Step 1: `|Game 2 - Game 2.5| ≤ 2 * q_A * 2 ^ (-ℓ / 2)` via Lemma 13 -/

private def aliceValueEquiv (n ℓ : ℕ) (W_A E_B0 : Type*) :
    (BitString n × (BitString ℓ × BitString n × W_A) × E_B0) ≃
      (BitString ℓ × BitString n × (BitString n × W_A × E_B0)) where
  toFun p := (p.2.1.1, p.2.1.2.1, (p.1, p.2.1.2.2, p.2.2))
  invFun q := (q.2.2.1, (q.1, q.2.1, q.2.2.2.1), q.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem alice_runValue_commute
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H : BitString ℓ → BitString n) (r₀ : BitString ℓ) (t : ℕ) :
    let eA := reindexIsometry (aliceValueEquiv n ℓ W_A E_B0)
    let liftStep : ℕ → ValueState (BitString ℓ) (BitString n) (BitString n × W_A × E_B0) →ₗᵢ[ℂ]
        ValueState (BitString ℓ) (BitString n) (BitString n × W_A × E_B0) :=
      fun s => eA.toLinearIsometry.comp
        ((tensorRightIsometry (BitString n) (tensorLeftIsometry E_B0 (atk.aliceStep r₀ s))).comp
          eA.symm.toLinearIsometry)
    let ψ₀ := eA (tensorRightIsometry (BitString n)
      (tensorLeftIsometry E_B0 (atk.aliceInit r₀)) (qromInitState atk))
    runValue addStep liftStep ψ₀ H t =
      eA (tensorRightIsometry (BitString n)
        (tensorLeftIsometry E_B0
          ((runValueIso addStep (atk.aliceStep r₀) H t).comp (atk.aliceInit r₀)))
        (qromInitState atk)) := by
  intro eA liftStep ψ₀
  induction t with
  | zero =>
    rw [runValue, runValueIso_zero]
    change eA (tensorRightIsometry _ (tensorLeftIsometry _ (atk.aliceStep r₀ 0))
      (eA.symm (eA _))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, ← tensorRightIsometry_comp,
      tensorLeftIsometry_comp_eq]
  | succ t ih =>
    rw [runValue, ih]
    -- Show `valueOracle addStep H (eA φ) = eA ((I_R ⊗ valueOracle addStep H ⊗ I_{E_B0}) φ)`.
    have horacle : ∀ φ : EuclideanSpace ℂ (BitString n ×
        (BitString ℓ × BitString n × W_A) × E_B0),
        valueOracle addStep H (eA φ) =
          eA (tensorRightIsometry (BitString n)
            (tensorLeftIsometry E_B0 (valueOracle addStep H).toLinearIsometry) φ) := by
      intro φ
      ext ⟨i, v, r, wA, eB⟩
      rw [valueOracle_apply, reindexIsometry_apply, tensorRightIsometry_apply,
        tensorLeftIsometry_apply]
      change (addStep (H i) _).ofLp v = (valueOracle addStep H _).ofLp (i, v, wA)
      rw [valueOracle_apply]
      apply congrArg (fun u : EuclideanSpace ℂ (BitString n) => u.ofLp v)
      congr 1
      ext v'
      exact reindexIsometry_apply (aliceValueEquiv n ℓ W_A E_B0) φ _
    rw [horacle, runValueIso_succ]
    change eA (tensorRightIsometry _ (tensorLeftIsometry _ (atk.aliceStep r₀ (t + 1)))
      (eA.symm (eA _))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, ← tensorRightIsometry_comp,
      tensorLeftIsometry_comp_eq, ← tensorRightIsometry_comp, tensorLeftIsometry_comp_eq]
    apply congrArg (fun h => eA (tensorRightIsometry _ (tensorLeftIsometry _ h) _))
    exact LinearIsometry.ext fun _ => rfl

private theorem abs_qromGame2_sub_game25_le [DecidableEq E_A1] [DecidableEq E_B1]
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) :
    |qromGame2AcceptProb atk - qromGame25AcceptProb atk| ≤
      2 * (q_A : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
  classical
  -- Fix `r₀`, reindex `r₁ = r₀ + r`, and apply `unruh_reprogrammable_oracle_bitstring`!
  have hfixed : ∀ r₀ : BitString ℓ,
      |(𝔼 H : BitString ℓ → BitString n, 𝔼 r₁ : BitString ℓ,
          qromAcceptAt atk H H H r₀ r₁ (H (r₀ + r₁))) -
       (𝔼 H : BitString ℓ → BitString n, 𝔼 x : BitString n, 𝔼 r₁ : BitString ℓ,
          qromAcceptAt atk H (Function.update H (r₀ + r₁) x) (Function.update H (r₀ + r₁) x)
            r₀ r₁ x)| ≤
        2 * (q_A : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
    intro r₀
    let eA := reindexIsometry (aliceValueEquiv n ℓ W_A E_B0)
    let ψ₀_fixed : ValueState (BitString ℓ) (BitString n) (BitString n × W_A × E_B0) :=
      eA (tensorRightIsometry (BitString n)
        (tensorLeftIsometry E_B0 (atk.aliceInit r₀)) (qromInitState atk))
    have hψ₀_norm : ‖ψ₀_fixed‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, norm_qromInitState]
    let liftStep : ℕ → ValueState (BitString ℓ) (BitString n) (BitString n × W_A × E_B0) →ₗᵢ[ℂ]
        ValueState (BitString ℓ) (BitString n) (BitString n × W_A × E_B0) :=
      fun s => eA.toLinearIsometry.comp
        ((tensorRightIsometry (BitString n) (tensorLeftIsometry E_B0 (atk.aliceStep r₀ s))).comp
          eA.symm.toLinearIsometry)
    let post (G : BitString ℓ → BitString n) (r : BitString ℓ) (_ : BitString n) :
        ValueState (BitString ℓ) (BitString n) (BitString n × W_A × E_B0) →ₗᵢ[ℂ]
          EuclideanSpace ℂ (BitString n × (BitString n × E_A1) × (BitString n × E_B1)) :=
      (qromPhase2Iso atk G r₀ (r₀ + r)).comp
        ((reindexIsometry (commSwapEquiv n M_AA M_AB M_BA M_BB)).toLinearIsometry.comp
          ((tensorRightIsometry (BitString n)
            ((tensorRightIsometry (M_AA × M_AB) (bobPhase1 atk G (r₀ + r))).comp
              (tensorLeftIsometry E_B0 (atk.aliceSplit r₀)))).comp eA.symm.toLinearIsometry))
    let acc (_ : BitString ℓ → BitString n) (_ : BitString ℓ) (y : BitString n) :=
      qromVerifyProj (E_A1 := E_A1) (E_B1 := E_B1) y
    have hpost_eq : ∀ (H G : BitString ℓ → BitString n) (r : BitString ℓ) (y : BitString n),
        post G r y (runValue addStep liftStep ψ₀_fixed H q_A) =
          qromFinalState atk H G G r₀ (r₀ + r) := by
      intro H G r y
      rw [alice_runValue_commute atk H r₀ q_A]
      dsimp only [post, qromFinalState, qromMidState, alicePhase1]
      change qromPhase2Iso atk G r₀ (r₀ + r)
        (reindexIsometry (commSwapEquiv n M_AA M_AB M_BA M_BB)
          (tensorRightIsometry (BitString n)
            ((tensorRightIsometry (M_AA × M_AB) (bobPhase1 atk G (r₀ + r))).comp
              (tensorLeftIsometry E_B0 (atk.aliceSplit r₀)))
            (eA.symm (eA _)))) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
      congr 2
      rw [tensorRightIsometry_comp, tensorRightIsometry_comp]
      congr 1
      rw [← tensorRightIsometry_comp, tensorLeftIsometry_comp_eq]
    let eR : BitString ℓ ≃ BitString ℓ :=
      { toFun := fun r => r₀ + r
        invFun := fun r₁ => r₀ + r₁
        left_inv := fun r => BitString.add_cancel_left r₀ r
        right_inv := fun r₁ => BitString.add_cancel_left r₀ r₁ }
    have hP1 :
        (𝔼 H : BitString ℓ → BitString n, 𝔼 r₁ : BitString ℓ,
          qromAcceptAt atk H H H r₀ r₁ (H (r₀ + r₁))) =
        reprogProbReal addStep q_A (fun _ => ψ₀_fixed) (fun _ => liftStep) post acc := by
      rw [reprogProbReal_eq]
      refine Finset.expect_congr rfl fun H _ => ?_
      exact (Fintype.expect_equiv eR _ _ fun r => by
        simp only [qromAcceptAt, acc, eR, Equiv.coe_fn_mk, BitString.add_cancel_left,
          hpost_eq H H r (H r)]).symm
    have hP2 :
        (𝔼 H : BitString ℓ → BitString n, 𝔼 x : BitString n, 𝔼 r₁ : BitString ℓ,
          qromAcceptAt atk H (Function.update H (r₀ + r₁) x) (Function.update H (r₀ + r₁) x)
            r₀ r₁ x) =
        reprogProbReprog addStep q_A (fun _ => ψ₀_fixed) (fun _ => liftStep) post acc := by
      rw [reprogProbReprog_eq]
      refine Finset.expect_congr rfl fun H _ => Finset.expect_congr rfl fun x _ => ?_
      exact (Fintype.expect_equiv eR _ _ fun r => by
        simp only [qromAcceptAt, acc, eR, Equiv.coe_fn_mk, BitString.add_cancel_left,
          hpost_eq H (Function.update H r x) r x]).symm
    rw [hP1, hP2]
    have hlem := unruh_reprogrammable_oracle_bitstring (le_refl q_A)
      (fun _ => ψ₀_fixed) (fun _ => hψ₀_norm) (fun _ => liftStep) post acc
      (fun _ _ y => isOrthProj_qromVerifyProj y)
    have hPC_le :
        reprogExtractorProb addStep q_A q_A (fun _ => ψ₀_fixed) (fun _ => liftStep) ≤
          (2 : ℝ) ^ (-(ℓ : ℝ)) := by
      rw [reprogExtractorProb_eq]
      by_cases hq0 : q_A = 0
      · subst hq0
        simp only [Finset.univ_eq_empty, Finset.expect_empty, Fintype.expect_const]
        exact Real.rpow_nonneg (by norm_num) _
      · have hinner : ∀ (H : BitString ℓ → BitString n) (j : Fin q_A),
            (𝔼 r : BitString ℓ,
              if j.1 < q_A then ‖querySlice r (runValue addStep liftStep ψ₀_fixed H j.1)‖ ^ 2
              else 0) = (2 : ℝ) ^ (-(ℓ : ℝ)) := by
          intro H j
          simp only [j.2, ↓reduceIte, Fintype.expect_eq_sum_div_card, sum_sq_norm_querySlice,
            norm_runValue, hψ₀_norm, one_pow, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
            one_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        have hswap : ∀ H : BitString ℓ → BitString n,
            (𝔼 r : BitString ℓ, 𝔼 j : Fin q_A,
              if j.1 < q_A then ‖querySlice r (runValue addStep liftStep ψ₀_fixed H j.1)‖ ^ 2
              else 0) =
            𝔼 j : Fin q_A, 𝔼 r : BitString ℓ,
              if j.1 < q_A then ‖querySlice r (runValue addStep liftStep ψ₀_fixed H j.1)‖ ^ 2
              else 0 := fun H => by
          simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, mul_comm]
          rw [Finset.sum_comm]
        simp_rw [hswap, hinner]
        have : Nonempty (Fin q_A) := ⟨⟨0, Nat.pos_of_ne_zero hq0⟩⟩
        simp
    have hsqrt_le :
        Real.sqrt (reprogExtractorProb addStep q_A q_A (fun _ => ψ₀_fixed) (fun _ => liftStep)) ≤
          (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
      calc
        Real.sqrt _ ≤ Real.sqrt ((2 : ℝ) ^ (-(ℓ : ℝ))) := Real.sqrt_le_sqrt hPC_le
        _ = (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
    exact hlem.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  -- Average over `r₀ : BitString ℓ`!
  have hG2_swap :
      qromGame2AcceptProb atk =
        𝔼 r₀ : BitString ℓ, 𝔼 H : BitString ℓ → BitString n, 𝔼 r₁ : BitString ℓ,
          qromAcceptAt atk H H H r₀ r₁ (H (r₀ + r₁)) := by
    unfold qromGame2AcceptProb
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div]
    rw [Finset.sum_comm]
    congr 1; ring
  have hG25_swap :
      qromGame25AcceptProb atk =
        𝔼 r₀ : BitString ℓ, 𝔼 H : BitString ℓ → BitString n, 𝔼 x : BitString n,
          𝔼 r₁ : BitString ℓ,
            qromAcceptAt atk H (Function.update H (r₀ + r₁) x)
              (Function.update H (r₀ + r₁) x) r₀ r₁ x := by
    unfold qromGame25AcceptProb
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div]
    have h1 : ∀ H : BitString ℓ → BitString n,
        (∑ x : BitString n, ∑ r₀ : BitString ℓ, ∑ r₁ : BitString ℓ,
          qromAcceptAt atk H (Function.update H (r₀ + r₁) x)
            (Function.update H (r₀ + r₁) x) r₀ r₁ x) =
        ∑ r₀ : BitString ℓ, ∑ x : BitString n, ∑ r₁ : BitString ℓ,
          qromAcceptAt atk H (Function.update H (r₀ + r₁) x)
            (Function.update H (r₀ + r₁) x) r₀ r₁ x := fun _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    congr 1; ring
  rw [hG2_swap, hG25_swap]
  have hsub :
      (𝔼 r₀ : BitString ℓ, 𝔼 H : BitString ℓ → BitString n, 𝔼 r₁ : BitString ℓ,
        qromAcceptAt atk H H H r₀ r₁ (H (r₀ + r₁))) -
      (𝔼 r₀ : BitString ℓ, 𝔼 H : BitString ℓ → BitString n, 𝔼 x : BitString n,
        𝔼 r₁ : BitString ℓ,
          qromAcceptAt atk H (Function.update H (r₀ + r₁) x)
            (Function.update H (r₀ + r₁) x) r₀ r₁ x) =
      𝔼 r₀ : BitString ℓ,
        ((𝔼 H : BitString ℓ → BitString n, 𝔼 r₁ : BitString ℓ,
            qromAcceptAt atk H H H r₀ r₁ (H (r₀ + r₁))) -
         (𝔼 H : BitString ℓ → BitString n, 𝔼 x : BitString n, 𝔼 r₁ : BitString ℓ,
            qromAcceptAt atk H (Function.update H (r₀ + r₁) x)
              (Function.update H (r₀ + r₁) x) r₀ r₁ x)) := by
    simp only [Fintype.expect_eq_sum_div_card, ← sub_div, ← Finset.sum_sub_distrib]
  rw [hsub]
  calc
    |𝔼 r₀ : BitString ℓ, _|
        ≤ 𝔼 r₀ : BitString ℓ, |_| := by
          simp only [Fintype.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
          exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ 𝔼 _r₀ : BitString ℓ, (2 * (q_A : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2)) :=
          Finset.expect_le_expect fun r₀ _ => hfixed r₀
    _ = 2 * (q_A : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by simp

/-! ### Step 2: `|Game 2.5 - Game 3| ≤ 2 * q_B * 2 ^ (-ℓ / 2)` via Bob's `q_B` queries -/

private def bobValueEquiv (n ℓ : ℕ) (E_A0 W_B : Type*) :
    (BitString n × (BitString n × E_A0) × (BitString ℓ × BitString n × W_B)) ≃
      (BitString ℓ × BitString n × (BitString n × (BitString n × E_A0) × W_B)) where
  toFun p := (p.2.2.1, p.2.2.2.1, (p.1, p.2.1, p.2.2.2.2))
  invFun q := (q.2.2.1, q.2.2.2.1, (q.1, q.2.1, q.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bob_runValue_commute
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1)
    (H : BitString ℓ → BitString n) (r₁ : BitString ℓ) (t : ℕ) :
    let eB := reindexIsometry (bobValueEquiv n ℓ E_A0 W_B)
    let liftStep : ℕ →
        ValueState (BitString ℓ) (BitString n) (BitString n × (BitString n × E_A0) × W_B) →ₗᵢ[ℂ]
        ValueState (BitString ℓ) (BitString n) (BitString n × (BitString n × E_A0) × W_B) :=
      fun s => eB.toLinearIsometry.comp
        ((tensorRightIsometry (BitString n)
          (tensorRightIsometry (BitString n × E_A0) (atk.bobStep r₁ s))).comp
          eB.symm.toLinearIsometry)
    let ψ₀ := eB (tensorRightIsometry (BitString n)
      (tensorRightIsometry (BitString n × E_A0) (atk.bobInit r₁)) (qromInitState atk))
    runValue addStep liftStep ψ₀ H t =
      eB (tensorRightIsometry (BitString n)
        (tensorRightIsometry (BitString n × E_A0)
          ((runValueIso addStep (atk.bobStep r₁) H t).comp (atk.bobInit r₁)))
        (qromInitState atk)) := by
  intro eB liftStep ψ₀
  induction t with
  | zero =>
    rw [runValue, runValueIso_zero]
    change eB (tensorRightIsometry _ (tensorRightIsometry _ (atk.bobStep r₁ 0))
      (eB.symm (eB _))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, ← tensorRightIsometry_comp,
      tensorRightIsometry_comp_eq]
  | succ t ih =>
    rw [runValue, ih]
    have horacle : ∀ φ : EuclideanSpace ℂ (BitString n × (BitString n × E_A0) ×
        (BitString ℓ × BitString n × W_B)),
        valueOracle addStep H (eB φ) =
          eB (tensorRightIsometry (BitString n)
            (tensorRightIsometry (BitString n × E_A0) (valueOracle addStep H).toLinearIsometry)
            φ) := by
      intro φ
      ext ⟨i, v, r, qeA, wB⟩
      rw [valueOracle_apply, reindexIsometry_apply, tensorRightIsometry_apply,
        tensorRightIsometry_apply]
      change (addStep (H i) _).ofLp v = (valueOracle addStep H _).ofLp (i, v, wB)
      rw [valueOracle_apply]
      apply congrArg (fun u : EuclideanSpace ℂ (BitString n) => u.ofLp v)
      congr 1
      ext v'
      exact reindexIsometry_apply (bobValueEquiv n ℓ E_A0 W_B) φ _
    rw [horacle, runValueIso_succ]
    change eB (tensorRightIsometry _ (tensorRightIsometry _ (atk.bobStep r₁ (t + 1)))
      (eB.symm (eB _))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, ← tensorRightIsometry_comp,
      tensorRightIsometry_comp_eq, ← tensorRightIsometry_comp, tensorRightIsometry_comp_eq]
    apply congrArg (fun h => eB (tensorRightIsometry _ (tensorRightIsometry _ h) _))
    exact LinearIsometry.ext fun _ => rfl

private theorem abs_qromGame25_sub_game3_le [DecidableEq E_A1] [DecidableEq E_B1]
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) :
    |qromGame25AcceptProb atk - qromGame3AcceptProb atk| ≤
      2 * (q_B : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
  classical
  let eB := reindexIsometry (bobValueEquiv n ℓ E_A0 W_B)
  let liftStep (r₁ : BitString ℓ) : ℕ →
      ValueState (BitString ℓ) (BitString n) (BitString n × (BitString n × E_A0) × W_B) →ₗᵢ[ℂ]
      ValueState (BitString ℓ) (BitString n) (BitString n × (BitString n × E_A0) × W_B) :=
    fun s => eB.toLinearIsometry.comp
      ((tensorRightIsometry (BitString n)
        (tensorRightIsometry (BitString n × E_A0) (atk.bobStep r₁ s))).comp
        eB.symm.toLinearIsometry)
  let ψB₀ (r₁ : BitString ℓ) :
      ValueState (BitString ℓ) (BitString n) (BitString n × (BitString n × E_A0) × W_B) :=
    eB (tensorRightIsometry (BitString n)
      (tensorRightIsometry (BitString n × E_A0) (atk.bobInit r₁)) (qromInitState atk))
  have hψB₀_norm : ∀ r₁ : BitString ℓ, ‖ψB₀ r₁‖ = 1 := fun r₁ => by
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, norm_qromInitState]
  -- Pointwise bound: Alice's Phase 1 commutes past Bob's Phase 1 and cancels by norm preservation!
  have hpointwise : ∀ (H : BitString ℓ → BitString n) (x : BitString n) (r₀ r₁ : BitString ℓ),
      |qromAcceptAt atk H (Function.update H (r₀ + r₁) x) (Function.update H (r₀ + r₁) x) r₀ r₁ x -
       qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x| ≤
      2 * ∑ t ∈ Finset.range q_B,
        ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖ := by
    intro H x r₀ r₁
    let H' := Function.update H (r₀ + r₁) x
    have h1 := abs_re_trace_orthProj_pureState_sub_le
      (isOrthProj_qromVerifyProj (E_A1 := E_A1) (E_B1 := E_B1) x)
      (norm_qromFinalState atk H H' H' r₀ r₁)
      (norm_qromFinalState atk H H H' r₀ r₁)
    have hnorm_eq :
        ‖qromFinalState atk H H' H' r₀ r₁ - qromFinalState atk H H H' r₀ r₁‖ =
        ‖runValue addStep (liftStep r₁) (ψB₀ r₁) H' q_B -
          runValue addStep (liftStep r₁) (ψB₀ r₁) H q_B‖ := by
      simp only [qromFinalState, ← map_sub, LinearIsometry.norm_map, qromMidState,
        LinearIsometryEquiv.norm_map]
      -- Commute `alicePhase1 H r₀` past `bobPhase1` using `tensor_isometry_comm`!
      have hcomm : ∀ G : BitString ℓ → BitString n,
          tensorRightIsometry (BitString n)
            ((tensorRightIsometry (M_AA × M_AB) (bobPhase1 atk G r₁)).comp
              (tensorLeftIsometry E_B0 (alicePhase1 atk H r₀))) (qromInitState atk) =
          tensorRightIsometry (BitString n)
            (tensorLeftIsometry (M_BA × M_BB) (alicePhase1 atk H r₀))
            (tensorRightIsometry (BitString n)
              (tensorRightIsometry (BitString n × E_A0) (bobPhase1 atk G r₁))
              (qromInitState atk)) := by
        intro G
        ext ⟨r, ⟨mA, mB⟩⟩
        rw [tensorRightIsometry_apply, tensorRightIsometry_apply]
        change (tensorRightIsometry (M_AA × M_AB) (bobPhase1 atk G r₁)
          (tensorLeftIsometry E_B0 (alicePhase1 atk H r₀) _)).ofLp (mA, mB) = _
        rw [tensor_isometry_comm (alicePhase1 atk H r₀) (bobPhase1 atk G r₁)]
        apply congrArg (fun u : EuclideanSpace ℂ ((BitString n × E_A0) × (M_BA × M_BB)) =>
          (tensorLeftIsometry (M_BA × M_BB) (alicePhase1 atk H r₀) u).ofLp (mA, mB))
        ext ⟨qeA, mB'⟩
        exact (tensorRightIsometry_apply _ _ _ _ _).symm
      rw [hcomm H', hcomm H, ← map_sub, LinearIsometry.norm_map]
      -- Now peel off `atk.bobSplit r₁` and `eB`!
      have hsplit : ∀ G : BitString ℓ → BitString n,
          tensorRightIsometry (BitString n)
            (tensorRightIsometry (BitString n × E_A0) (bobPhase1 atk G r₁))
            (qromInitState atk) =
          (tensorRightIsometry (BitString n)
            (tensorRightIsometry (BitString n × E_A0) (atk.bobSplit r₁))).comp
              eB.symm.toLinearIsometry (runValue addStep (liftStep r₁) (ψB₀ r₁) G q_B) := by
        intro G
        rw [bob_runValue_commute atk G r₁ q_B]
        change _ = tensorRightIsometry (BitString n)
          (tensorRightIsometry (BitString n × E_A0) (atk.bobSplit r₁)) (eB.symm (eB _))
        rw [LinearIsometryEquiv.symm_apply_apply, ← tensorRightIsometry_comp,
          tensorRightIsometry_comp_eq]
        rfl
      rw [hsplit H', hsplit H, ← map_sub, LinearIsometry.norm_map]
    exact h1.trans (by
      rw [hnorm_eq]
      exact norm_runValue_update_sub_le addStep H (liftStep r₁) (ψB₀ r₁) (r₀ + r₁) x q_B)
  -- Average over `(H, x, r₀, r₁)` and use independence of `ψB₀ r₁` from `r₀`!
  have hsub :
      qromGame25AcceptProb atk - qromGame3AcceptProb atk =
        𝔼 H : BitString ℓ → BitString n, 𝔼 x : BitString n, 𝔼 r₀ : BitString ℓ, 𝔼 r₁ : BitString ℓ,
          (qromAcceptAt atk H (Function.update H (r₀ + r₁) x) (Function.update H (r₀ + r₁) x)
              r₀ r₁ x -
           qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x) := by
    unfold qromGame25AcceptProb qromGame3AcceptProb
    simp only [Fintype.expect_eq_sum_div_card, ← sub_div, ← Finset.sum_sub_distrib]
  have hterm_r0 : ∀ (H : BitString ℓ → BitString n) (r₁ : BitString ℓ) (t : ℕ),
      (𝔼 r₀ : BitString ℓ,
        ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖) ≤
      (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
    intro H r₁ t
    let eR : BitString ℓ ≃ BitString ℓ :=
      { toFun := fun r₀ => r₀ + r₁
        invFun := fun r => r + r₁
        left_inv := fun r₀ => BitString.add_cancel_right r₀ r₁
        right_inv := fun r => BitString.add_cancel_right r r₁ }
    rw [Fintype.expect_equiv eR
      (fun r₀ => ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖)
      (fun r => ‖querySlice r (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖)
      (fun _ => rfl)]
    have hsq_le :
        (𝔼 r : BitString ℓ,
          ‖querySlice r (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖) ^ 2 ≤
        (2 : ℝ) ^ (-(ℓ : ℝ)) := by
      refine (sq_expect_le_expect_sq _).trans ?_
      simp only [Fintype.expect_eq_sum_div_card, sum_sq_norm_querySlice, norm_runValue,
        hψB₀_norm r₁, one_pow, BitString.card, Nat.cast_pow, Nat.cast_ofNat, one_div,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, le_refl]
    calc
      𝔼 r : BitString ℓ, ‖querySlice r (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖
          ≤ Real.sqrt ((2 : ℝ) ^ (-(ℓ : ℝ))) := Real.le_sqrt_of_sq_le hsq_le
      _ = (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
  rw [hsub]
  calc
    |𝔼 H, 𝔼 x, 𝔼 r₀, 𝔼 r₁, _|
        ≤ 𝔼 H, 𝔼 x, 𝔼 r₀, 𝔼 r₁, |_| :=
          (abs_expect_le_expect_abs _).trans (Finset.expect_le_expect fun _ _ =>
            (abs_expect_le_expect_abs _).trans (Finset.expect_le_expect fun _ _ =>
              (abs_expect_le_expect_abs _).trans (Finset.expect_le_expect fun _ _ =>
                abs_expect_le_expect_abs _)))
    _ ≤ 𝔼 H, 𝔼 _x : BitString n, 𝔼 r₀, 𝔼 r₁,
          2 * ∑ t ∈ Finset.range q_B,
            ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖ :=
          Finset.expect_le_expect fun H _ => Finset.expect_le_expect fun x _ =>
            Finset.expect_le_expect fun r₀ _ => Finset.expect_le_expect fun r₁ _ =>
              hpointwise H x r₀ r₁
    _ ≤ 𝔼 _H : BitString ℓ → BitString n, 𝔼 _x : BitString n,
          (2 * (q_B : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2)) := by
          refine Finset.expect_le_expect fun H _ => Finset.expect_le_expect fun _ _ => ?_
          have hswap :
              (𝔼 r₀ : BitString ℓ, 𝔼 r₁ : BitString ℓ,
                2 * ∑ t ∈ Finset.range q_B,
                  ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖) =
              𝔼 r₁ : BitString ℓ, 2 * ∑ t ∈ Finset.range q_B,
                𝔼 r₀ : BitString ℓ,
                  ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖ := by
            simp only [Fintype.expect_eq_sum_div_card]
            have hL :
                (∑ r₀ : BitString ℓ,
                  (∑ r₁ : BitString ℓ,
                    2 * ∑ t ∈ Finset.range q_B,
                      ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖) /
                    (Fintype.card (BitString ℓ) : ℝ)) / (Fintype.card (BitString ℓ) : ℝ) =
                (2 * ∑ r₁ : BitString ℓ, ∑ t ∈ Finset.range q_B, ∑ r₀ : BitString ℓ,
                  ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖) /
                  ((Fintype.card (BitString ℓ) : ℝ) * (Fintype.card (BitString ℓ) : ℝ)) := by
              rw [← Finset.sum_div, div_div]
              congr 1
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [← Finset.mul_sum, Finset.sum_comm]
            have hR :
                (∑ r₁ : BitString ℓ,
                  2 * ∑ t ∈ Finset.range q_B,
                    (∑ r₀ : BitString ℓ,
                      ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖) /
                      (Fintype.card (BitString ℓ) : ℝ)) / (Fintype.card (BitString ℓ) : ℝ) =
                (2 * ∑ r₁ : BitString ℓ, ∑ t ∈ Finset.range q_B, ∑ r₀ : BitString ℓ,
                  ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖) /
                  ((Fintype.card (BitString ℓ) : ℝ) * (Fintype.card (BitString ℓ) : ℝ)) := by
              simp_rw [← Finset.sum_div, ← mul_div_assoc]
              rw [← Finset.sum_div, div_div, Finset.mul_sum]
            exact hL.trans hR.symm
          rw [hswap]
          calc
            𝔼 r₁ : BitString ℓ, 2 * ∑ t ∈ Finset.range q_B,
                  𝔼 r₀ : BitString ℓ,
                    ‖querySlice (r₀ + r₁) (runValue addStep (liftStep r₁) (ψB₀ r₁) H t)‖
                ≤ 𝔼 _r₁ : BitString ℓ, 2 * ∑ _t ∈ Finset.range q_B, (2 : ℝ) ^ (-(ℓ : ℝ) / 2) :=
                  Finset.expect_le_expect fun r₁ _ =>
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun t _ => hterm_r0 H r₁ t) (by norm_num)
            _ = 2 * (q_B : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by
                  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    _ = 2 * (q_B : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by simp

/-! ### Step 3: `Game 3 ≤ (1 / 2 + 1 / (2 * √2)) ^ n` via `QCG_2^{\times n}` (Theorem 4) -/

/-- Build a Kraus channel `((Fin n → Bool) × M) → (Fin n → Bool)` ignoring the dummy `Fin n → Bool`
register, applying a local isometry `f : M →ₗᵢ ((Fin n → Bool) × E)`, and tracing out `E`. -/
private noncomputable def isometryToChannel {n : ℕ} {M E : Type*}
    [Fintype M] [Fintype E] [DecidableEq M]
    (f : EuclideanSpace ℂ M →ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n × E)) :
    KrausChannel (BitString n × M) (BitString n) (E × BitString n) where
  kraus j := Matrix.of fun a' am =>
    if am.1 = j.2 then (f (ket am.2)).ofLp (a', j.1) else 0
  sum_conjTranspose_mul := by
    ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [true_and]
      have hcoll : ∀ e : E,
          (∑ a₀ : BitString n, ∑ a' : BitString n,
            star (if a₁ = a₀ then (f (ket m₁)).ofLp (a', e) else 0) *
              (if a₁ = a₀ then (f (ket m₂)).ofLp (a', e) else 0)) =
          ∑ a' : BitString n, star ((f (ket m₁)).ofLp (a', e)) * (f (ket m₂)).ofLp (a', e) := by
        intro e
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a₀ _ ha₀; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha₀]
        · simp
      simp_rw [hcoll]
      have hinner :
          (∑ e : E, ∑ a' : BitString n,
            star ((f (ket m₁)).ofLp (a', e)) * (f (ket m₂)).ofLp (a', e)) =
          inner ℂ (f (ket m₁)) (f (ket m₂)) := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a' _ => ?_
        simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]
      rw [hinner, f.inner_map_map]
      have hket : inner ℂ (ket m₁) (ket m₂) = if m₁ = m₂ then (1 : ℂ) else 0 := by
        rw [PiLp.inner_apply]
        by_cases hm : m₁ = m₂
        · subst hm
          rw [Finset.sum_eq_single m₁]
          · simp [ket_apply]
          · intro m _ hm; simp [ket_apply, hm]
          · simp
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases h1 : m = m₁
          · subst h1; simp [ket_apply, hm]
          · simp [ket_apply, h1]
      exact hket
    · simp only [ha, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun a₀ _ =>
        Finset.sum_eq_zero fun a' _ => ?_
      by_cases h1 : a₁ = a₀
      · subst h1; simp [Ne.symm ha]
      · simp [h1]

/-- **Game 3 = Game 4 upper bound (`main.tex:624-629`)**:
for every fixed `(H, r₀, r₁)`, the conditional Game 3 acceptance probability averaged over uniform
`x : BitString n` equals the winning probability of an induced `ParallelQCG2Strategy`, and is
therefore at most `(1 / 2 + 1 / (2 * √2)) ^ n` by Theorem 4 (`parallelQCG2_winProb_le`). -/
private theorem qromGame3_le [DecidableEq E_A1] [DecidableEq E_B1]
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) :
    qromGame3AcceptProb atk ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  classical
  have hfixed : ∀ (H : BitString ℓ → BitString n) (r₀ r₁ : BitString ℓ),
      (𝔼 x : BitString n, qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x) ≤
        (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
    intro H r₀ r₁
    let ψ := qromMidState atk H H r₀ r₁
    have hψ : ‖ψ‖ = 1 := norm_qromMidState atk H H r₀ r₁
    let z0 : BitString n := fun _ => false
    let ψEmb : EuclideanSpace ℂ
        (BitString n × (BitString n × (M_AA × M_BA)) × (BitString n × (M_AB × M_BB))) :=
      WithLp.toLp 2 fun p =>
        if p.2.1.1 = z0 ∧ p.2.2.1 = z0 then ψ.ofLp (p.1, p.2.1.2, p.2.2.2) else 0
    have hψEmb : ‖ψEmb‖ = 1 := by
      have hsq : ‖ψEmb‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hinner : ∀ r : BitString n,
            (∑ ab : (BitString n × (M_AA × M_BA)) × (BitString n × (M_AB × M_BB)),
              ‖ψEmb.ofLp (r, ab)‖ ^ 2) =
            ∑ mA : M_AA × M_BA, ∑ mB : M_AB × M_BB, ‖ψ.ofLp (r, mA, mB)‖ ^ 2 := by
          intro r
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single z0]
          · refine Finset.sum_congr rfl fun mA _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
            · simp [ψEmb]
            · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [ψEmb, hb]
            · simp
          · intro a _ ha
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ψEmb, ha]
          · simp
        simp_rw [hinner]
        have h2 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
        simpa [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using h2
      nlinarith [norm_nonneg ψEmb]
    let strat : ParallelQCG2Strategy n (M_AA × M_BA) (M_AB × M_BB)
        (E_A1 × BitString n) (E_B1 × BitString n) :=
      { rho := pureState ψEmb
        isDensityMatrix_rho := isDensityMatrix_pureState hψEmb
        aliceChannel := fun x =>
          isometryToChannel (atk.alicePost (Function.update H (r₀ + r₁) x) r₀ r₁)
        bobChannel := fun x =>
          isometryToChannel (atk.bobPost (Function.update H (r₀ + r₁) x) r₀ r₁) }
    have hprob_eq :
        (𝔼 x : BitString n, qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x) =
        parallelQCG2WinProb strat := by
      rw [Fintype.expect_eq_sum_div_card, parallelQCG2WinProb_eq, BitString.card, Nat.cast_pow,
        Nat.cast_ofNat, div_eq_inv_mul, ← one_div]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [qromAcceptAt]
      apply congrArg Complex.re
      let G := Function.update H (r₀ + r₁) x
      let fA := atk.alicePost G r₀ r₁
      let fB := atk.bobPost G r₀ r₁
      -- Expand `qromFinalState` in terms of `fA (ket mA)` and `fB (ket mB)`.
      have hfinal_entry : ∀ (r a b : BitString n) (eA : E_A1) (eB : E_B1),
          (qromFinalState atk H H G r₀ r₁).ofLp (r, (a, eA), (b, eB)) =
          ∑ mA : M_AA × M_BA, ∑ mB : M_AB × M_BB,
            ψ.ofLp (r, mA, mB) * (fA (ket mA)).ofLp (a, eA) * (fB (ket mB)).ofLp (b, eB) := by
        intro r a b eA eB
        change (qromPhase2Iso atk G r₀ r₁ ψ).ofLp (r, (a, eA), (b, eB)) = _
        rw [qromPhase2Iso, tensorRightIsometry_apply]
        change (tensorRightIsometry (BitString n × E_A1) fB
          (tensorLeftIsometry (M_AB × M_BB) fA _)).ofLp ((a, eA), (b, eB)) = _
        rw [tensorRightIsometry_apply, linearIsometry_ofLp_eq_sum_ket fB]
        refine (Finset.sum_congr rfl fun mB _ => ?_).trans Finset.sum_comm
        rw [tensorLeftIsometry_apply, linearIsometry_ofLp_eq_sum_ket fA, Finset.sum_mul]
      -- Compute the reduced output density matrix of `strat` on `R × A × B`!
      have hred_entry : ∀ (r₁' a₁ b₁ r₂' a₂ b₂ : BitString n),
          ((applyParallelChannels (strat.aliceChannel x) (strat.bobChannel x)).apply strat.rho)
            (r₁', a₁, b₁) (r₂', a₂, b₂) =
          ∑ eA : E_A1, ∑ eB : E_B1,
            (qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA), (b₁, eB)) *
            star ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA), (b₂, eB))) := by
        intro r₁' a₁ b₁ r₂' a₂ b₂
        rw [KrausChannel.apply_eq, Matrix.sum_apply, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton, Fintype.sum_prod_type]
        have hdef : (default : Unit) = () := rfl
        simp only [hdef, applyParallelChannels_kraus, strat, isometryToChannel, Matrix.mul_apply,
          conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
          pureState_apply]
        have houter : ∀ (jA : E_A1 × BitString n) (jB : E_B1 × BitString n),
            (∑ p₂, (∑ p₁, (if r₁' = p₁.1 then (1 : ℂ) else 0) *
                ((if p₁.2.1.1 = jA.2 then (fA (ket p₁.2.1.2)).ofLp (a₁, jA.1) else 0) *
                 (if p₁.2.2.1 = jB.2 then (fB (ket p₁.2.2.2)).ofLp (b₁, jB.1) else 0)) *
                (ψEmb.ofLp p₁ * star (ψEmb.ofLp p₂))) *
              star ((if r₂' = p₂.1 then (1 : ℂ) else 0) *
                ((if p₂.2.1.1 = jA.2 then (fA (ket p₂.2.1.2)).ofLp (a₂, jA.1) else 0) *
                 (if p₂.2.2.1 = jB.2 then (fB (ket p₂.2.2.2)).ofLp (b₂, jB.1) else 0)))) =
            if jA.2 = z0 ∧ jB.2 = z0 then
              (qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, jA.1), (b₁, jB.1)) *
              star ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, jA.1), (b₂, jB.1)))
            else 0 := by
          intro ⟨eA, a₀⟩ ⟨eB, b₀⟩
          by_cases h0 : a₀ = z0 ∧ b₀ = z0
          · rcases h0 with ⟨ha0, hb0⟩
            subst ha0; subst hb0
            simp only [and_self, ↓reduceIte]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂']
            · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single z0]
              · have hcollB : ∀ mA₂ : M_AA × M_BA,
                    (∑ ab₂ : BitString n × (M_AB × M_BB),
                      (∑ p₁, (if r₁' = p₁.1 then (1 : ℂ) else 0) *
                          ((if p₁.2.1.1 = z0 then (fA (ket p₁.2.1.2)).ofLp (a₁, eA) else 0) *
                           (if p₁.2.2.1 = z0 then (fB (ket p₁.2.2.2)).ofLp (b₁, eB) else 0)) *
                          (ψEmb.ofLp p₁ * star (ψEmb.ofLp (r₂', (z0, mA₂), ab₂)))) *
                        star ((1 : ℂ) * ((fA (ket mA₂)).ofLp (a₂, eA) *
                          (if ab₂.1 = z0 then (fB (ket ab₂.2)).ofLp (b₂, eB) else 0)))) =
                    ∑ mB₂ : M_AB × M_BB,
                      (qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA), (b₁, eB)) *
                      star (ψ.ofLp (r₂', mA₂, mB₂) * (fA (ket mA₂)).ofLp (a₂, eA) *
                        (fB (ket mB₂)).ofLp (b₂, eB)) := by
                  intro mA₂
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
                  · refine Finset.sum_congr rfl fun mB₂ _ => ?_
                    have hp1_sum :
                        (∑ p₁, (if r₁' = p₁.1 then (1 : ℂ) else 0) *
                            ((if p₁.2.1.1 = z0 then (fA (ket p₁.2.1.2)).ofLp (a₁, eA) else 0) *
                             (if p₁.2.2.1 = z0 then (fB (ket p₁.2.2.2)).ofLp (b₁, eB) else 0)) *
                            (ψEmb.ofLp p₁ * star (ψEmb.ofLp (r₂', (z0, mA₂), (z0, mB₂))))) =
                        (qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA), (b₁, eB)) *
                          star (ψ.ofLp (r₂', mA₂, mB₂)) := by
                      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁']
                      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single z0]
                        · rw [hfinal_entry, Finset.sum_mul]
                          refine Finset.sum_congr rfl fun mA₁ _ => ?_
                          rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
                          · rw [Finset.sum_mul]
                            refine Finset.sum_congr rfl fun mB₁ _ => by
                              simp only [↓reduceIte, one_mul, ψEmb, and_self]; ring
                          · intro b₁' _ hb₁'
                            exact Finset.sum_eq_zero fun _ _ => by simp [hb₁']
                          · simp
                        · intro a₁' _ ha₁'
                          exact Finset.sum_eq_zero fun _ _ =>
                            Finset.sum_eq_zero fun _ _ => by simp [ha₁']
                        · simp
                      · intro r'' _ hr''
                        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr'']
                      · simp
                    rw [hp1_sum]
                    simp only [↓reduceIte, one_mul, star_mul']
                    ring
                  · intro b₂' _ hb₂'
                    exact Finset.sum_eq_zero fun _ _ => by simp [hb₂']
                  · simp
                simp only [↓reduceIte]
                simp_rw [hcollB, ← Finset.mul_sum, ← star_sum, ← hfinal_entry]
              · intro a₂' _ ha₂'
                exact Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [ha₂']
              · simp
            · intro r'' _ hr''
              exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr'']
            · simp
          · simp only [h0, ↓reduceIte]
            refine Finset.sum_eq_zero fun p₂ _ => ?_
            by_cases h2 : p₂.2.1.1 = z0 ∧ p₂.2.2.1 = z0
            · have hne : ¬(p₂.2.1.1 = a₀ ∧ p₂.2.2.1 = b₀) := fun ⟨hA, hB⟩ =>
                h0 ⟨hA.symm.trans h2.1, hB.symm.trans h2.2⟩
              by_cases hA : p₂.2.1.1 = a₀
              · have hB : p₂.2.2.1 ≠ b₀ := fun hB => hne ⟨hA, hB⟩
                simp [hB]
              · simp [hA]
            · simp [ψEmb, h2]
        trans (∑ jA : E_A1 × BitString n, ∑ jB : E_B1 × BitString n,
            if jA.2 = z0 ∧ jB.2 = z0 then
              (qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, jA.1), (b₁, jB.1)) *
              star ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, jA.1), (b₂, jB.1)))
            else 0)
        · exact Finset.sum_congr rfl fun jA _ => Finset.sum_congr rfl fun jB _ => houter jA jB
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun eA _ => ?_
        rw [Finset.sum_eq_single z0]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun eB _ => ?_
          rw [Finset.sum_eq_single z0]
          · simp
          · intro b₀ _ hb₀; simp [hb₀]
          · simp
        · intro a₀ _ ha₀; exact Finset.sum_eq_zero fun _ _ => by simp [ha₀]
        · simp
      -- Now match the two traces: `Tr[qromVerifyProj x * pureState (qromFinalState ...)]` vs
      -- `Tr[parallelBellProj n x * reduced_state]`!
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qromVerifyProj,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, liftAuxEquiv_apply,
        kroneckerMap_apply, Matrix.one_apply, pureState_apply, Fintype.sum_prod_type]
      have hLHS_collapse :
          (∑ r₁', ∑ a₁, ∑ eA₁, ∑ b₁, ∑ eB₁, ∑ r₂', ∑ a₂, ∑ eA₂, ∑ b₂, ∑ eB₂,
            parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) *
              (if (eA₁, eB₁) = (eA₂, eB₂) then (1 : ℂ) else 0) *
              ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA₂), (b₂, eB₂)) *
                star ((qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA₁), (b₁, eB₁))))) =
          ∑ r₁', ∑ a₁, ∑ b₁, ∑ r₂', ∑ a₂, ∑ b₂,
            parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) *
              ∑ eA : E_A1, ∑ eB : E_B1,
                (qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA), (b₂, eB)) *
                star ((qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA), (b₁, eB))) := by
        have hstep1 : ∀ r₁' a₁ eA₁ b₁ eB₁ r₂' a₂,
            (∑ eA₂, ∑ b₂, ∑ eB₂,
              parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) *
                (if (eA₁, eB₁) = (eA₂, eB₂) then (1 : ℂ) else 0) *
                ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA₂), (b₂, eB₂)) *
                  star ((qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA₁), (b₁, eB₁))))) =
            ∑ b₂, parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) *
              ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA₁), (b₂, eB₁)) *
                star ((qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA₁), (b₁, eB₁)))) := by
          intro r₁' a₁ eA₁ b₁ eB₁ r₂' a₂
          rw [Finset.sum_eq_single eA₁]
          · refine Finset.sum_congr rfl fun b₂ _ => ?_
            rw [Finset.sum_eq_single eB₁]
            · simp
            · intro eB₂ _ hne; simp [Ne.symm hne]
            · simp
          · intro eA₂ _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · simp
        trans (∑ r₁', ∑ a₁, ∑ eA₁, ∑ b₁, ∑ eB₁, ∑ r₂', ∑ a₂, ∑ b₂,
            parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) *
              ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA₁), (b₂, eB₁)) *
                star ((qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA₁), (b₁, eB₁)))))
        · exact Finset.sum_congr rfl fun r₁' _ => Finset.sum_congr rfl fun a₁ _ =>
            Finset.sum_congr rfl fun eA₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun eB₁ _ => Finset.sum_congr rfl fun r₂' _ =>
            Finset.sum_congr rfl fun a₂ _ => hstep1 r₁' a₁ eA₁ b₁ eB₁ r₂' a₂
        -- Reorder `(r₁', a₁, eA₁, b₁, eB₁, r₂', a₂, b₂)` to `(r₁', a₁, b₁, r₂', a₂, b₂, eA₁, eB₁)`
        refine Finset.sum_congr rfl fun r₁' _ => Finset.sum_congr rfl fun a₁ _ => ?_
        have heB : ∀ eA₁ b₁,
            (∑ eB₁, ∑ r₂', ∑ a₂, ∑ b₂,
              parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) *
                ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA₁), (b₂, eB₁)) *
                  star ((qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA₁), (b₁, eB₁))))) =
            ∑ r₂', ∑ a₂, ∑ b₂, ∑ eB₁,
              parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) *
                ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA₁), (b₂, eB₁)) *
                  star ((qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA₁), (b₁, eB₁)))) :=
          fun eA₁ b₁ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂' _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
        trans (∑ eA₁, ∑ b₁, ∑ r₂', ∑ a₂, ∑ b₂, ∑ eB₁,
            parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) *
              ((qromFinalState atk H H G r₀ r₁).ofLp (r₂', (a₂, eA₁), (b₂, eB₁)) *
                star ((qromFinalState atk H H G r₀ r₁).ofLp (r₁', (a₁, eA₁), (b₁, eB₁)))))
        · exact Finset.sum_congr rfl fun eA₁ _ => Finset.sum_congr rfl fun b₁ _ => heB eA₁ b₁
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          exact (Finset.sum_congr rfl fun eA₁ _ => (Finset.mul_sum _ _ _).symm).trans
            (Finset.mul_sum _ _ _).symm
      exact hLHS_collapse.trans (Finset.sum_congr rfl fun r₁' _ =>
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun r₂' _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun b₂ _ =>
          congrArg (parallelBellProj n x (r₁', a₁, b₁) (r₂', a₂, b₂) * ·)
            (hred_entry r₂' a₂ b₂ r₁' a₁ b₁).symm)
    rw [hprob_eq]
    exact parallelQCG2_winProb_le strat
  -- Average over `(H, r₀, r₁)`!
  have hswap :
      qromGame3AcceptProb atk =
        𝔼 H : BitString ℓ → BitString n, 𝔼 r₀ : BitString ℓ, 𝔼 r₁ : BitString ℓ,
          𝔼 x : BitString n, qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x := by
    unfold qromGame3AcceptProb
    refine Finset.expect_congr rfl fun H _ => ?_
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div]
    rw [Finset.sum_comm]
    have h1 : ∀ r₀ : BitString ℓ,
        (∑ x : BitString n, ∑ r₁ : BitString ℓ,
          qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x) =
        ∑ r₁ : BitString ℓ, ∑ x : BitString n,
          qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x := fun _ => Finset.sum_comm
    simp_rw [h1]
    congr 1; ring
  rw [hswap]
  calc
    𝔼 H, 𝔼 r₀, 𝔼 r₁, 𝔼 x, qromAcceptAt atk H H (Function.update H (r₀ + r₁) x) r₀ r₁ x
        ≤ 𝔼 _H : BitString ℓ → BitString n, 𝔼 _r₀ : BitString ℓ, 𝔼 _r₁ : BitString ℓ,
            (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n :=
          Finset.expect_le_expect fun H _ => Finset.expect_le_expect fun r₀ _ =>
            Finset.expect_le_expect fun r₁ _ => hfixed H r₀ r₁
    _ = (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by simp

/-- **Theorem 8 (`\label{thm:securityQPVinRO}`, `main.tex:380-386`)**:
if the (arbitrarily entangled) attackers Alice and Bob make `q_A + q_B ≤ q` queries to the quantum
random oracle `H : BitString ℓ → BitString n`, the EPR-purified `(H, n)`-routing QPV protocol
(Game 2) is `ε`-sound with `ε = 2 * q * 2 ^ (-ℓ / 2) + (1 / 2 + 1 / (2 * √2)) ^ n`. -/
theorem qrom_eprRouting_sound [DecidableEq E_A1] [DecidableEq E_B1]
    {q : ℕ} (hq : q_A + q_B ≤ q)
    (atk : QROMRoutingAttack n ℓ q_A q_B E_A0 E_B0 W_A W_B M_AA M_AB M_BA M_BB E_A1 E_B1) :
    qromGame2AcceptProb atk ≤
      2 * (q : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) + (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  have h1 := abs_qromGame2_sub_game25_le atk
  have h2 := abs_qromGame25_sub_game3_le atk
  have h3 := qromGame3_le atk
  have h1_le : qromGame2AcceptProb atk - qromGame25AcceptProb atk ≤
      2 * (q_A : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := (le_abs_self _).trans h1
  have h2_le : qromGame25AcceptProb atk - qromGame3AcceptProb atk ≤
      2 * (q_B : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := (le_abs_self _).trans h2
  have hq_cast : (q_A : ℝ) + (q_B : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℝ) / 2) := by positivity
  nlinarith

end QROMExecution

/-- Bundled QROM adversary model for `(H, n)`-routing with total query budget `q` over arbitrary
finite-dimensional registers (`Fin d`), instantiating Definition 5 (`IsAlphaSound`). -/
structure QROMRoutingModel (n ℓ q : ℕ) where
  /-- Number of Phase-1 coherent random-oracle queries made by Alice. -/
  q_A : ℕ
  /-- Number of Phase-1 coherent random-oracle queries made by Bob. -/
  q_B : ℕ
  /-- Total Phase-1 query budget constraint `q_A + q_B ≤ q`. -/
  hq : q_A + q_B ≤ q
  /-- Dimension of Alice's pre-shared entangled register `E_A0`. -/
  dEA0 : ℕ
  /-- Dimension of Bob's pre-shared entangled register `E_B0`. -/
  dEB0 : ℕ
  /-- Dimension of Alice's Phase-1 oracle workspace register `W_A`. -/
  dWA : ℕ
  /-- Dimension of Bob's Phase-1 oracle workspace register `W_B`. -/
  dWB : ℕ
  /-- Dimension of Alice's kept Phase-1 register `M_AA`. -/
  dMAA : ℕ
  /-- Dimension of Alice-to-Bob Phase-1 message register `M_AB`. -/
  dMAB : ℕ
  /-- Dimension of Bob-to-Alice Phase-1 message register `M_BA`. -/
  dMBA : ℕ
  /-- Dimension of Bob's kept Phase-1 register `M_BB`. -/
  dMBB : ℕ
  /-- Dimension of Alice's discarded Phase-2 ancilla register `E_A1`. -/
  dEA1 : ℕ
  /-- Dimension of Bob's discarded Phase-2 ancilla register `E_B1`. -/
  dEB1 : ℕ
  /-- Concrete entangled QROM routing attack on these finite-dimensional registers. -/
  attack : QROMRoutingAttack n ℓ q_A q_B
    (Fin dEA0) (Fin dEB0) (Fin dWA) (Fin dWB)
    (Fin dMAA) (Fin dMAB) (Fin dMBA) (Fin dMBB) (Fin dEA1) (Fin dEB1)

/-- Bundled Definition-5 form of **Theorem 8**:
the EPR-purified `(H, n)`-routing QPV protocol is
`(2 * q * 2 ^ (-ℓ / 2) + (1 / 2 + 1 / (2 * √2)) ^ n)`-sound in the `q`-query QROM. -/
theorem isAlphaSound_qrom_eprRouting (n ℓ q : ℕ) :
    IsAlphaSound (fun m : QROMRoutingModel n ℓ q => qromGame2AcceptProb m.attack)
      (2 * (q : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) + (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n) :=
  isAlphaSound_iff.mpr fun m => qrom_eprRouting_sound m.hq m.attack

/-! ### Negligibility corollary (`main.tex:385`) using `Cslib.Crypto.Negligible` -/

/-- The Theorem 8 soundness bound `ε(n) = 2 * q(n) * 2 ^ (-ℓ(n) / 2) + (1 / 2 + 1 / (2 * √2)) ^ n`
packaged as a `ℕ → ℝ≥0` function for `Cslib.Crypto.Negligible`. -/
noncomputable def qromSoundnessBound (q ℓ : ℕ → ℕ) (n : ℕ) : ℝ≥0 :=
  NNReal.mk
    (2 * (q n : ℝ) * (2 : ℝ) ^ (-(ℓ n : ℝ) / 2) + (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n)
    (by positivity)

/-- **Negligibility corollary of Theorem 8 (`main.tex:385`)**:
if `q : ℕ → ℕ` is polynomially bounded (`Cslib.PolynomiallyBounded q`) and `ℓ : ℕ → ℕ` grows at
least as a positive power of `n` (`∃ c > 0, ∃ r > 0, ∀ᶠ n, c * n ^ r ≤ ℓ n`), then
`qromSoundnessBound q ℓ` is `Cslib.Crypto.Negligible`. -/
theorem qrom_soundness_negligible {q ℓ : ℕ → ℕ}
    (hq : PolynomiallyBounded q)
    (hℓ : ∃ (c r : ℝ), 0 < c ∧ 0 < r ∧ ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ r ≤ (ℓ n : ℝ)) :
    Negligible (qromSoundnessBound q ℓ) := by
  rcases hℓ with ⟨c, r, hc, hr, hℓ_ev⟩
  -- Part 1: `(1 / 2 + 1 / (2 * √2)) ^ n` is negligible because `0 < β < 1`.
  let β : ℝ := 1 / 2 + 1 / (2 * Real.sqrt 2)
  have hβ_pos : 0 < β := by positivity
  have hβ_lt1 : β < 1 := by
    have hs : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hinv : 1 / (2 * Real.sqrt 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [β]; linarith
  have hneg_beta : Negligible (fun n : ℕ => NNReal.mk (β ^ n) (by positivity)) := by
    rw [negligible_iff]
    intro k δ hδ
    let a : ℝ := -Real.log β
    have ha : 0 < a := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt1)
    have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k * β ^ n) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => (a * x) ^ k * Real.exp (-(a * x)))
          Filter.atTop (nhds 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
          (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)
      have h2 : Filter.Tendsto (fun x : ℝ => x ^ k * Real.exp (-(a * x)))
          Filter.atTop (nhds 0) := by
        have hdiv := h1.const_mul (a ^ k)⁻¹
        rw [mul_zero] at hdiv
        refine hdiv.congr fun x => ?_
        have ha0 : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
        rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ ha0]
      have h3 := h2.comp tendsto_natCast_atTop_atTop
      refine h3.congr fun n => ?_
      dsimp only [Function.comp_apply, a]
      rw [neg_mul, neg_neg, mul_comm (Real.log β), Real.exp_nat_mul, Real.exp_log hβ_pos]
    have hev := (tendsto_order.mp htend).2 (δ : ℝ) (NNReal.coe_pos.mpr hδ)
    rcases Filter.eventually_atTop.mp hev with ⟨m, hm⟩
    refine ⟨m, fun n hn => ?_⟩
    exact_mod_cast hm n hn
  -- Part 2: `2 ^ (-ℓ n / 2)` is negligible because `ℓ n ≥ c * n ^ r`.
  have hneg_oracle : Negligible (fun n : ℕ =>
      NNReal.mk ((2 : ℝ) ^ (-(ℓ n : ℝ) / 2)) (by positivity)) := by
    rw [negligible_iff]
    intro k δ hδ
    let a : ℝ := c * Real.log 2 / 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha : 0 < a := by positivity
    let N : ℕ := Nat.ceil ((k : ℝ) / r)
    have hN : (k : ℝ) ≤ (N : ℝ) * r := by
      have hle := Nat.le_ceil ((k : ℝ) / r)
      exact (div_le_iff₀ hr).mp hle
    have htend_x : Filter.Tendsto (fun x : ℝ => x ^ N * Real.exp (-(a * x)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => (a * x) ^ N * Real.exp (-(a * x)))
          Filter.atTop (nhds 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
          (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)
      have hdiv := h1.const_mul (a ^ N)⁻¹
      rw [mul_zero] at hdiv
      refine hdiv.congr fun x => ?_
      have ha0 : a ^ N ≠ 0 := pow_ne_zero N ha.ne'
      rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ ha0]
    have htend_nr : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ r) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
    have htend := htend_x.comp htend_nr
    have hev1 := (tendsto_order.mp htend).2 (δ : ℝ) (NNReal.coe_pos.mpr hδ)
    rcases Filter.eventually_atTop.mp (hev1.and (hℓ_ev.and (Filter.eventually_ge_atTop 1))) with
      ⟨m, hm⟩
    refine ⟨m, fun n hn => ?_⟩
    rcases hm n hn with ⟨hsmall, hℓn, hn1⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hpow_le : (n : ℝ) ^ k ≤ ((n : ℝ) ^ r) ^ N := by
      rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_natCast ((n : ℝ) ^ r) N,
        ← Real.rpow_mul hn_pos.le, mul_comm r (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hN
    have hexp_le : (2 : ℝ) ^ (-(ℓ n : ℝ) / 2) ≤ Real.exp (-(a * (n : ℝ) ^ r)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      dsimp only [a]
      have hmul : Real.log 2 * (-(ℓ n : ℝ) / 2) ≤ Real.log 2 * (-(c * (n : ℝ) ^ r) / 2) := by
        apply mul_le_mul_of_nonneg_left _ hlog2.le
        linarith
      linarith
    have hprod_le : (n : ℝ) ^ k * (2 : ℝ) ^ (-(ℓ n : ℝ) / 2) ≤
        ((n : ℝ) ^ r) ^ N * Real.exp (-(a * (n : ℝ) ^ r)) :=
      mul_le_mul hpow_le hexp_le (by positivity) (by positivity)
    exact_mod_cast hprod_le.trans_lt hsmall
  -- Part 3: Combine via `PolynomiallyBounded` and `Negligible.add`.
  have hq2 : PolynomiallyBounded (fun n => 2 * q n) := by
    rw [polynomiallyBounded_iff_le] at hq ⊢
    rcases hq with ⟨C, d, hCd⟩
    exact ⟨2 * C, d, fun n => by
      calc 2 * q n ≤ 2 * (C * (n + 1) ^ d) := Nat.mul_le_mul_left 2 (hCd n)
        _ = (2 * C) * (n + 1) ^ d := by ring⟩
  have hterm1 : Negligible (fun n : ℕ =>
      ((2 * q n : ℕ) : ℝ≥0) * NNReal.mk ((2 : ℝ) ^ (-(ℓ n : ℝ) / 2)) (by positivity)) :=
    hneg_oracle.polynomiallyBounded_mul hq2
  have hsum := hterm1.add hneg_beta
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
  ext
  simp [qromSoundnessBound, β, mul_assoc]

end Papers.arxiv_2410_22157
