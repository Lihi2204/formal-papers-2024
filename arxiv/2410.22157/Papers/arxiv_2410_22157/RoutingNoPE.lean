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

public import Papers.arxiv_2410_22157.ParallelCloning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application to Quantum Position Verification in the No-PE Model

Formalizes the routing Quantum Position Verification (QPV) protocol in the No Pre-shared
Entanglement (No-PE) model (`main.tex:317-373`), including:

- Definition 5 (`main.tex:337-339`): `α`-soundness (`IsAlphaSound`).
- Both the **literal BB84 prepare-and-measure routing protocol** (`main.tex:318-322`) and the
  **EPR-purified (Bell-measurement) routing protocol** (`main.tex:366`, Game 2 at `main.tex:605`).
- Proposition 6 (`\label{thm:routing_3/4}`, `main.tex:364-368`) for EPR-purified routing:
  `3/4`-soundness (`eprRouting_single_sound`) and exact optimality achieved by the explicit
  teleportation attack from `main.tex:368` (`eprRoutingAcceptProb_teleportationAttack`).
- Proposition 7 (`\label{thm:routing_n_parallel}`, `main.tex:370-373`) for `n`-parallel
  EPR-purified routing: `(1 / 2 + 1 / (2 * √2)) ^ n`-soundness (`eprRouting_parallel_sound`).

The BB84 vs. EPR-purified discrepancy (`5 / 6 > 3 / 4` on `teleportationRoutingAttack`) and sharp
`1 / 2 + 1 / (2 * √2)` No-PE soundness of literal 1-round BB84 routing are proved in
`BB84RoutingSharp`.
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-! ### BB84 states, parallel Bell states, and auxiliary channel constructors -/

/-- Single-qubit BB84 states (`main.tex:319`):
`θ = false` selects the computational basis `{|0⟩, |1⟩}` and `θ = true` selects the Hadamard basis
`{|+⟩, |-⟩}`. -/
noncomputable def bb84State (θ b : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun q =>
    match θ, b, q with
    | false, false, false => 1
    | false, false, true  => 0
    | false, true,  false => 0
    | false, true,  true  => 1
    | true,  false, false => ((Real.sqrt 2)⁻¹ : ℝ)
    | true,  false, true  => ((Real.sqrt 2)⁻¹ : ℝ)
    | true,  true,  false => ((Real.sqrt 2)⁻¹ : ℝ)
    | true,  true,  true  => -((Real.sqrt 2)⁻¹ : ℝ)

theorem bb84State_apply (θ b q : Bool) :
    (bb84State θ b).ofLp q =
      match θ, b, q with
      | false, false, false => 1
      | false, false, true  => 0
      | false, true,  false => 0
      | false, true,  true  => 1
      | true,  false, false => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | true,  false, true  => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | true,  true,  false => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | true,  true,  true  => -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

theorem norm_bb84State (θ b : Bool) : ‖bb84State θ b‖ = 1 := by
  have hsq : ‖bb84State θ b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    cases θ <;> cases b <;>
      simp [bb84State, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  nlinarith [norm_nonneg (bb84State θ b)]

/-- `n`-qubit tensor product of BB84 states `⨂_{i : Fin n} |φ_{θ_i, b_i}⟩`. -/
noncomputable def bb84TensorState (n : ℕ) (θ b : Fin n → Bool) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun q => ∏ i : Fin n, (bb84State (θ i) (b i)).ofLp (q i)

theorem bb84TensorState_apply (n : ℕ) (θ b q : Fin n → Bool) :
    (bb84TensorState n θ b).ofLp q = ∏ i : Fin n, (bb84State (θ i) (b i)).ofLp (q i) := by
  rfl

theorem norm_bb84TensorState (n : ℕ) (θ b : Fin n → Bool) :
    ‖bb84TensorState n θ b‖ = 1 := by
  have hsq : ‖bb84TensorState n θ b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ q : Fin n → Bool,
        ‖(bb84TensorState n θ b).ofLp q‖ ^ 2 =
          ∏ i : Fin n, ‖(bb84State (θ i) (b i)).ofLp (q i)‖ ^ 2 := fun q => by
      simp only [bb84TensorState, norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun i (c : Bool) => ‖(bb84State (θ i) (b i)).ofLp c‖ ^ 2)]
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 := norm_bb84State (θ i) (b i)
    have h2 : ‖bb84State (θ i) (b i)‖ ^ 2 = 1 := by rw [h1, one_pow]
    rwa [EuclideanSpace.norm_sq_eq] at h2
  nlinarith [norm_nonneg (bb84TensorState n θ b)]

/-- `n` parallel Bell pairs `|Φ⁺⟩^{⊗ n}` on `R × Q = (Fin n → Bool) × (Fin n → Bool)`. -/
noncomputable def parallelBellState (n : ℕ) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2 fun rq => ∏ i : Fin n, Cslib.Quantum.bell.ofLp (rq.1 i, rq.2 i)

theorem parallelBellState_apply (n : ℕ) (rq : (Fin n → Bool) × (Fin n → Bool)) :
    (parallelBellState n).ofLp rq = ∏ i : Fin n, Cslib.Quantum.bell.ofLp (rq.1 i, rq.2 i) := by
  rfl

theorem norm_parallelBellState (n : ℕ) : ‖parallelBellState n‖ = 1 := by
  have hsq : ‖parallelBellState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
      { toFun := fun rq i => (rq.1 i, rq.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun f => ∏ i : Fin n, ‖Cslib.Quantum.bell.ofLp (f i)‖ ^ 2)]
    · rw [← Fintype.prod_sum (fun (_ : Fin n) (ab : Bool × Bool) =>
        ‖Cslib.Quantum.bell.ofLp ab‖ ^ 2)]
      refine Finset.prod_eq_one fun _ _ => ?_
      have hb : ‖Cslib.Quantum.bell‖ ^ 2 = 1 := by rw [norm_bell, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at hb
    · intro rq
      simp only [parallelBellState, norm_prod, Finset.prod_pow, e, Equiv.coe_fn_mk]
  nlinarith [norm_nonneg (parallelBellState n)]

/-- CPTP channel appending a fixed unit pure state `|ψ⟩⟨ψ|` on an auxiliary register `T`. -/
def appendPureStateChannel {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
    (ψ : EuclideanSpace ℂ T) (hψ : ‖ψ‖ = 1) : KrausChannel S (S × T) Unit where
  kraus _ := Matrix.of fun st s => if st.1 = s then ψ.ofLp st.2 else 0
  sum_conjTranspose_mul := by
    ext s₁ s₂
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single s₁]
      · simp only [↓reduceIte]
        have h1 : (∑ t : T, star (ψ.ofLp t) * ψ.ofLp t) =
            ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, hψ]; simp
      · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ => by simp [hs']
      · simp
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : s' = s₁
      · subst h1; simp [hs]
      · simp [h1]

/-- CPTP channel implementing a Hilbert-space register permutation `e : S ≃ T`. -/
def reindexChannel {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (e : S ≃ T) : KrausChannel S T Unit where
  kraus _ := Matrix.of fun t s => if t = e s then 1 else 0
  sum_conjTranspose_mul := by
    ext s₁ s₂
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e s₁)]
    · by_cases hs : s₁ = s₂
      · subst hs; simp
      · have hne : e s₁ ≠ e s₂ := fun h => hs (e.injective h)
        simp [hs, hne]
    · intro t _ ht; simp [ht]
    · simp

/-- CPTP channel selecting coordinate `x : ι` from a product register `ι → M` and tracing out all
coordinates `y ≠ x`. -/
def selectCoordChannel {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq ι] [DecidableEq M]
    (x : ι) : KrausChannel (ι → M) M ({ y : ι // y ≠ x } → M) where
  kraus j := Matrix.of fun m f =>
    if f x = m ∧ ∀ y : { y : ι // y ≠ x }, f y.1 = j y then 1 else 0
  sum_conjTranspose_mul := by
    ext f₁ f₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (fun y : { y : ι // y ≠ x } => f₁ y.1)]
    · rw [Finset.sum_eq_single (f₁ x)]
      · simp only [true_and, implies_true, ↓reduceIte, star_one, one_mul]
        have hiff : (f₂ x = f₁ x ∧ ∀ y : { y : ι // y ≠ x }, f₂ y.1 = f₁ y.1) ↔ f₁ = f₂ := by
          constructor
          · intro h; funext i
            by_cases hi : i = x
            · subst hi; exact h.1.symm
            · exact (h.2 ⟨i, hi⟩).symm
          · intro h; subst h; exact ⟨rfl, fun _ => rfl⟩
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · rfl
      · intro m _ hm
        simp [Ne.symm hm]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun m _ => ?_
      have hnot : ¬(∀ y : { y : ι // y ≠ x }, f₁ y.1 = j y) := fun hall =>
        hj (funext fun y => (hall y).symm)
      by_cases h : f₁ x = m ∧ ∀ y : { y : ι // y ≠ x }, f₁ y.1 = j y
      · exact absurd h.2 hnot
      · simp only [h, ↓reduceIte, star_zero, zero_mul]
    · simp

/-! ### Definition 5 and general No-PE routing attacks (`main.tex:317-373`) -/

/-- **Definition 5 (`main.tex:337-339`)**: a protocol with acceptance probability `acc : M → ℝ`
over an attack model `M` is `α`-sound if every attack in `M` is accepted with probability at most
`α`. -/
def IsAlphaSound {M : Type*} (acc : M → ℝ) (α : ℝ) : Prop :=
  ∀ atk : M, acc atk ≤ α

theorem isAlphaSound_iff {M : Type*} {acc : M → ℝ} {α : ℝ} :
    IsAlphaSound acc α ↔ ∀ atk : M, acc atk ≤ α :=
  Iff.rfl

/-- The most general No Pre-shared Entanglement (No-PE) attack on the `n`-parallel routing QPV
protocol (`main.tex:332-335, 366, 370`):
- Before `t = 1`, Alice intercepts the `n`-qubit register `Q` from `V_0` and applies an arbitrary
  CPTP channel `aliceSplit : Q → (A × E_A) × (B × E_B)`, keeping `A × E_A` and sending `B × E_B`
  to Bob.
- Simultaneously, Bob intercepts `x : Fin n → Bool` from `V_1`, broadcasts `x` to Alice, and may
  locally prepare an arbitrary `x`-dependent (purified) quantum state `bobState x` on `M_BA × E_B0`
  sending `M_BA` to Alice and keeping `E_B0` (no entanglement with Alice before `t = 0`).
- After `t = 1`, Alice applies `alicePost x : ((A × E_A) × M_BA) → A` and Bob applies
  `bobPost x : ((B × E_B) × E_B0) → B`, forwarding their `n`-qubit outputs to `V_0` and `V_1`. -/
structure RoutingNoPEAttack (n : ℕ) (E_A E_B M_BA E_B0 J_0 J_A J_B : Type*)
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0] where
  /-- Alice's pre-`t = 1` CPTP channel splitting the intercepted `n` qubits between Alice
  and Bob. -/
  aliceSplit : KrausChannel (Fin n → Bool) (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) J_0
  /-- Bob's local `x`-dependent state prepared at `t = 0` (message `M_BA` to Alice and local
  register `E_B0`). -/
  bobState : (Fin n → Bool) → EuclideanSpace ℂ (M_BA × E_B0)
  /-- Bob's local state is normalized for every `x`. -/
  norm_bobState : ∀ x : Fin n → Bool, ‖bobState x‖ = 1
  /-- Alice's post-`t = 1` local CPTP channel outputting `n` qubits to `V_0`. -/
  alicePost : (Fin n → Bool) → KrausChannel (((Fin n → Bool) × E_A) × M_BA) (Fin n → Bool) J_A
  /-- Bob's post-`t = 1` local CPTP channel outputting `n` qubits to `V_1`. -/
  bobPost : (Fin n → Bool) → KrausChannel (((Fin n → Bool) × E_B) × E_B0) (Fin n → Bool) J_B

private def routingWireEquiv (n : ℕ) (E_A E_B M_BA E_B0 : Type*) :
    ((((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) × (M_BA × E_B0)) ≃
      ((((Fin n → Bool) × E_A) × M_BA) × (((Fin n → Bool) × E_B) × E_B0)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The overall CPTP channel `Q → A × B` induced by a No-PE attack `atk` on classical input `x`. -/
def routingChannel {n : ℕ} {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) (x : Fin n → Bool) :
    KrausChannel (Fin n → Bool) ((Fin n → Bool) × (Fin n → Bool))
      ((J_A × J_B) × Unit × Unit × J_0) :=
  ((atk.alicePost x).tensor (atk.bobPost x)).comp
    ((reindexChannel (routingWireEquiv n E_A E_B M_BA E_B0)).comp
      ((appendPureStateChannel (atk.bobState x) (atk.norm_bobState x)).comp atk.aliceSplit))

/-- Verifiers' projective measurement operator on `A × B` in the literal `n`-parallel BB84 routing
protocol (`main.tex:318-322`) for basis `θ`, bit string `b`, and routing string `x`. -/
noncomputable def bb84RoutingProj (n : ℕ) (θ b x : Fin n → Bool) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q =>
    ∏ i : Fin n,
      if x i = false then
        pureState (bb84State (θ i) (b i)) (p.1 i) (q.1 i) * (if p.2 i = q.2 i then 1 else 0)
      else
        (if p.1 i = q.1 i then 1 else 0) * pureState (bb84State (θ i) (b i)) (p.2 i) (q.2 i)

theorem bb84RoutingProj_apply (n : ℕ) (θ b x : Fin n → Bool)
    (p q : (Fin n → Bool) × (Fin n → Bool)) :
    bb84RoutingProj n θ b x p q =
      ∏ i : Fin n,
        if x i = false then
          pureState (bb84State (θ i) (b i)) (p.1 i) (q.1 i) * (if p.2 i = q.2 i then 1 else 0)
        else
          (if p.1 i = q.1 i then 1 else 0) * pureState (bb84State (θ i) (b i)) (p.2 i) (q.2 i) := by
  rfl

/-- Acceptance probability of a No-PE attack `atk` in the **literal BB84 prepare-and-measure**
`n`-parallel routing QPV protocol (`main.tex:318-322`). -/
noncomputable def bb84RoutingAcceptProb {n : ℕ} {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) : ℝ :=
  (1 / (8 : ℝ) ^ n) * ∑ x : Fin n → Bool, ∑ θ : Fin n → Bool, ∑ b : Fin n → Bool,
    (bb84RoutingProj n θ b x *
      (routingChannel atk x).apply (pureState (bb84TensorState n θ b))).trace.re

theorem bb84RoutingAcceptProb_eq {n : ℕ} {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) :
    bb84RoutingAcceptProb atk =
      (1 / (8 : ℝ) ^ n) * ∑ x : Fin n → Bool, ∑ θ : Fin n → Bool, ∑ b : Fin n → Bool,
        (bb84RoutingProj n θ b x *
          (routingChannel atk x).apply (pureState (bb84TensorState n θ b))).trace.re := by
  rfl

/-- Acceptance probability of a No-PE attack `atk` in the **EPR-purified (Bell-measurement)**
`n`-parallel routing QPV protocol (`main.tex:366`, Game 2 at `main.tex:605`). -/
noncomputable def eprRoutingAcceptProb {n : ℕ} {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
    (parallelBellProj n x *
      ((KrausChannel.id (Fin n → Bool)).tensor (routingChannel atk x)).apply
        (pureState (parallelBellState n))).trace.re

theorem eprRoutingAcceptProb_eq {n : ℕ} {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) :
    eprRoutingAcceptProb atk =
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
        (parallelBellProj n x *
          ((KrausChannel.id (Fin n → Bool)).tensor (routingChannel atk x)).apply
            (pureState (parallelBellState n))).trace.re := by
  rfl

/-- Bundled No-PE attack model over arbitrary finite-dimensional auxiliary spaces (`Fin d`),
for direct instantiation of Definition 5 (`IsAlphaSound`). -/
structure RoutingNoPEModel (n : ℕ) where
  /-- Dimension of Alice's local ancilla register `E_A`. -/
  dEA : ℕ
  /-- Dimension of Bob's local ancilla register `E_B`. -/
  dEB : ℕ
  /-- Dimension of Bob-to-Alice message register `M_BA`. -/
  dMBA : ℕ
  /-- Dimension of Bob's local pre-communication purification register `E_B0`. -/
  dEB0 : ℕ
  /-- Kraus index dimension of Alice's initial splitting channel. -/
  dJ0 : ℕ
  /-- Kraus index dimension of Alice's post-communication channel. -/
  dJA : ℕ
  /-- Kraus index dimension of Bob's post-communication channel. -/
  dJB : ℕ
  /-- Concrete `n`-parallel No-PE routing attack on these finite-dimensional registers. -/
  attack : RoutingNoPEAttack n (Fin dEA) (Fin dEB) (Fin dMBA) (Fin dEB0)
    (Fin dJ0) (Fin dJA) (Fin dJB)

/-! ### Reduction from EPR-purified No-PE routing to `QCG_2^{\times n}` (Propositions 6 & 7) -/

private noncomputable def allBobStates {n : ℕ} {M_BA E_B0 : Type*}
    (bobState : (Fin n → Bool) → EuclideanSpace ℂ (M_BA × E_B0)) :
    EuclideanSpace ℂ ((Fin n → Bool) → M_BA × E_B0) :=
  WithLp.toLp 2 fun f => ∏ y : Fin n → Bool, (bobState y).ofLp (f y)

private theorem norm_allBobStates {n : ℕ} {M_BA E_B0 : Type*}
    [Fintype M_BA] [Fintype E_B0]
    (bobState : (Fin n → Bool) → EuclideanSpace ℂ (M_BA × E_B0))
    (hnorm : ∀ y, ‖bobState y‖ = 1) :
    ‖allBobStates bobState‖ = 1 := by
  have hsq : ‖allBobStates bobState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ f : (Fin n → Bool) → M_BA × E_B0,
        ‖(allBobStates bobState).ofLp f‖ ^ 2 =
          ∏ y : Fin n → Bool, ‖(bobState y).ofLp (f y)‖ ^ 2 := fun f => by
      simp only [allBobStates, norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun y (ab : M_BA × E_B0) => ‖(bobState y).ofLp ab‖ ^ 2)]
    refine Finset.prod_eq_one fun y _ => ?_
    have hy : ‖bobState y‖ ^ 2 = 1 := by rw [hnorm y, one_pow]
    rwa [EuclideanSpace.norm_sq_eq] at hy
  nlinarith [norm_nonneg (allBobStates bobState)]

/-- Bundled auxiliary register `E × ((Fin n → Bool) → M)` for the No-PE to `QCG_2^{\times n}`
reduction (keeping product nesting shallow for `DecidableEq` synthesis). -/
@[ext]
structure NoPEAncilla (n : ℕ) (E M : Type*) where
  /-- Local pre-communication auxiliary register. -/
  localAux : E
  /-- Pre-prepared family of `x`-indexed states. -/
  preStates : (Fin n → Bool) → M

/-- Equivalence decomposing `NoPEAncilla n E M` into its local and pre-prepared registers. -/
def noPEAncillaEquiv (n : ℕ) (E M : Type*) :
    NoPEAncilla n E M ≃ (E × ((Fin n → Bool) → M)) where
  toFun x := (x.localAux, x.preStates)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeNoPEAncilla (n : ℕ) (E M : Type*) [Fintype E] [Fintype M] :
    Fintype (NoPEAncilla n E M) :=
  Fintype.ofEquiv (E × ((Fin n → Bool) → M)) (noPEAncillaEquiv n E M).symm

instance instDecidableEqNoPEAncilla (n : ℕ) (E M : Type*) [DecidableEq E] [DecidableEq M] :
    DecidableEq (NoPEAncilla n E M) :=
  fun a b => decidable_of_iff (a.localAux = b.localAux ∧ a.preStates = b.preStates)
    ⟨fun ⟨h1, h2⟩ => NoPEAncilla.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

private def qcgStateEquiv (n : ℕ) (E_A E_B M_BA E_B0 : Type*) :
    (((Fin n → Bool) × (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))) ×
      ((Fin n → Bool) → M_BA × E_B0)) ≃
    ((Fin n → Bool) ×
      ((Fin n → Bool) × NoPEAncilla n E_A M_BA) ×
      ((Fin n → Bool) × NoPEAncilla n E_B E_B0)) where
  toFun p :=
    (p.1.1,
      (p.1.2.1.1, ⟨p.1.2.1.2, fun y => (p.2 y).1⟩),
      (p.1.2.2.1, ⟨p.1.2.2.2, fun y => (p.2 y).2⟩))
  invFun q :=
    ((q.1, ((q.2.1.1, q.2.1.2.localAux), (q.2.2.1, q.2.2.2.localAux))),
      fun y => (q.2.1.2.preStates y, q.2.2.2.preStates y))
  left_inv p := by
    rcases p with ⟨⟨r, ⟨⟨a, eA⟩, ⟨b, eB⟩⟩⟩, f⟩
    rfl
  right_inv q := by
    rcases q with ⟨r, ⟨a, ⟨eA, fA⟩⟩, ⟨b, ⟨eB, fB⟩⟩⟩
    rfl

private def aliceSelectEquiv (n : ℕ) (E_A M_BA : Type*) :
    ((Fin n → Bool) × NoPEAncilla n E_A M_BA) ≃
      (((Fin n → Bool) × E_A) × ((Fin n → Bool) → M_BA)) where
  toFun p := ((p.1, p.2.localAux), p.2.preStates)
  invFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private def selectXSubEquiv (n : ℕ) (x : Fin n → Bool) :
    { y : Fin n → Bool // y ≠ x } ≃ { y : Fin n → Bool // y ≠ (fun _ => false) } :=
  Equiv.subtypeEquiv (xorShiftPerm n x) fun y => by
    simp only [ne_eq]
    constructor <;> intro h heq
    · apply h; funext i; have hi := congrFun heq i
      rw [xorShiftPerm_apply] at hi; cases hy : y i <;> cases hx : x i <;> simp_all
    · apply h; funext i; rw [heq, xorShiftPerm_apply]; cases x i <;> rfl

private def selectXChannel {n : ℕ} {E M J : Type*} [Fintype E] [Fintype M] [Fintype J]
    [DecidableEq E] [DecidableEq M] (x : Fin n → Bool)
    (post : KrausChannel (((Fin n → Bool) × E) × M) (Fin n → Bool) J) :
    KrausChannel ((Fin n → Bool) × NoPEAncilla n E M) (Fin n → Bool)
      (J × (Unit × ({ y : Fin n → Bool // y ≠ (fun _ => false) } → M)) × Unit) :=
  let eSub := selectXSubEquiv n x
  let sel : KrausChannel ((Fin n → Bool) → M) M
      ({ y : Fin n → Bool // y ≠ (fun _ => false) } → M) :=
    { kraus j := (selectCoordChannel x).kraus (fun y => j (eSub y))
      sum_conjTranspose_mul := by
        have h := (selectCoordChannel (M := M) x).sum_conjTranspose_mul
        let eFun : ({ y : Fin n → Bool // y ≠ (fun _ => false) } → M) ≃
            ({ y : Fin n → Bool // y ≠ x } → M) :=
          Equiv.arrowCongr eSub.symm (Equiv.refl M)
        rw [Fintype.sum_equiv eFun _
          (fun k => ((selectCoordChannel x).kraus k)ᴴ * (selectCoordChannel x).kraus k)]
        · exact h
        · intro j
          have hfun : (fun y : { y : Fin n → Bool // y ≠ x } => j (eSub y)) = eFun j := by
            funext y
            simp [eFun, Equiv.arrowCongr]
          rw [hfun] }
  post.comp (((KrausChannel.id ((Fin n → Bool) × E)).tensor sel).comp
    (reindexChannel (aliceSelectEquiv n E M)))

private theorem selectXChannel_kraus {n : ℕ} {E M J : Type*} [Fintype E] [Fintype M] [Fintype J]
    [DecidableEq E] [DecidableEq M] (x : Fin n → Bool)
    (post : KrausChannel (((Fin n → Bool) × E) × M) (Fin n → Bool) J)
    (j : J) (j₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → M)
    (out : Fin n → Bool) (u : (Fin n → Bool) × NoPEAncilla n E M) :
    (selectXChannel x post).kraus (j, ((), j₁), ()) out u =
      if ∀ y : { y : Fin n → Bool // y ≠ x }, u.2.preStates y.1 = j₁ (selectXSubEquiv n x y) then
        post.kraus j out ((u.1, u.2.localAux), u.2.preStates x)
      else 0 := by
  rcases u with ⟨q, ⟨e, f⟩⟩
  simp only [selectXChannel, KrausChannel.comp_kraus, KrausChannel.tensor_kraus,
    KrausChannel.id_kraus, selectCoordChannel, reindexChannel, aliceSelectEquiv,
    Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single ((q, e), f x)]
  · rw [Finset.sum_eq_single ((q, e), f)]
    · simp only [↓reduceIte, one_mul, mul_one, true_and]
      split_ifs <;> simp
    · intro z _ hz; simp [hz]
    · simp
  · intro w _ hw
    refine mul_eq_zero_of_right _ ?_
    rw [Finset.sum_eq_single ((q, e), f)]
    · have hne : ¬(w.1 = (q, e) ∧ f x = w.2) := fun ⟨h1, h2⟩ =>
        hw (Prod.ext h1 h2.symm)
      by_cases h1 : w.1 = (q, e)
      · have h2 : f x ≠ w.2 := fun h2 => hne ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Embed any No-PE attack on `n`-parallel EPR-purified routing into an `x`-independent
`ParallelQCG2Strategy` by pre-preparing `⨂_y |bobState y⟩` in the auxiliary registers and
selecting coordinate `x` upon learning `x`. -/
noncomputable def toParallelQCG2Strategy {n : ℕ} {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) :
    ParallelQCG2Strategy n (NoPEAncilla n E_A M_BA) (NoPEAncilla n E_B E_B0)
      (J_A × (Unit × ({ y : Fin n → Bool // y ≠ (fun _ => false) } → M_BA)) × Unit)
      (J_B × (Unit × ({ y : Fin n → Bool // y ≠ (fun _ => false) } → E_B0)) × Unit) where
  rho :=
    let _ : DecidableEq (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) := instDecidableEqProd
    let _ : DecidableEq ((Fin n → Bool) × (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))) :=
      instDecidableEqProd
    let _ : DecidableEq
        (((Fin n → Bool) × (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))) ×
          ((Fin n → Bool) → M_BA × E_B0)) := instDecidableEqProd
    let _ : DecidableEq
        ((Fin n → Bool) ×
          ((Fin n → Bool) × NoPEAncilla n E_A M_BA) ×
          ((Fin n → Bool) × NoPEAncilla n E_B E_B0)) := instDecidableEqProd
    let ρ₀ := ((KrausChannel.id (Fin n → Bool)).tensor atk.aliceSplit).apply
      (pureState (parallelBellState n))
    (reindexChannel (qcgStateEquiv n E_A E_B M_BA E_B0)).apply
      ((appendPureStateChannel (allBobStates atk.bobState)
        (norm_allBobStates atk.bobState atk.norm_bobState)).apply ρ₀)
  isDensityMatrix_rho := by
    apply KrausChannel.apply_isDensityMatrix
    apply KrausChannel.apply_isDensityMatrix
    apply KrausChannel.apply_isDensityMatrix
    exact isDensityMatrix_pureState (norm_parallelBellState n)
  aliceChannel := fun x => selectXChannel x (atk.alicePost x)
  bobChannel := fun x => selectXChannel x (atk.bobPost x)

/-- Explicit entry formula for the Kraus operators of `routingChannel`. -/
theorem routingChannel_kraus {n : ℕ} {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) (x : Fin n → Bool)
    (jA : J_A) (jB : J_B) (j0 : J_0) (a b q : Fin n → Bool) :
    (routingChannel atk x).kraus ((jA, jB), (), (), j0) (a, b) q =
      ∑ ae : (Fin n → Bool) × E_A, ∑ m : M_BA, ∑ be : (Fin n → Bool) × E_B, ∑ e : E_B0,
        (atk.alicePost x).kraus jA a (ae, m) * (atk.bobPost x).kraus jB b (be, e) *
          (atk.bobState x).ofLp (m, e) * atk.aliceSplit.kraus j0 (ae, be) q := by
  let eW := routingWireEquiv n E_A E_B M_BA E_B0
  simp only [routingChannel, KrausChannel.comp_kraus, KrausChannel.tensor_kraus, reindexChannel,
    appendPureStateChannel, Matrix.mul_apply, kroneckerMap_apply]
  simp only [Matrix.of_apply]
  have hstep1 : ∀ w : (((Fin n → Bool) × E_A) × M_BA) × (((Fin n → Bool) × E_B) × E_B0),
      (∑ z : ((((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) × (M_BA × E_B0)),
        (if w = eW z then (1 : ℂ) else 0) *
          ∑ u : ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B),
            (if z.1 = u then (atk.bobState x).ofLp z.2 else 0) *
              atk.aliceSplit.kraus j0 u q) =
      (atk.bobState x).ofLp (w.1.2, w.2.2) * atk.aliceSplit.kraus j0 (w.1.1, w.2.1) q := by
    intro ⟨⟨ae, m⟩, ⟨be, e⟩⟩
    rw [Finset.sum_eq_single ((ae, be), (m, e))]
    · rw [Finset.sum_eq_single (ae, be)]
      · simp [eW, routingWireEquiv]
      · intro u _ hu; simp [Ne.symm hu]
      · simp
    · intro z _ hz
      have hne : ((ae, m), (be, e)) ≠ eW z := fun h => hz (eW.injective h.symm)
      simp [hne]
    · simp
  refine (Finset.sum_congr rfl fun w _ => congrArg _ (hstep1 w)).trans ?_
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ae _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun be _ => Finset.sum_congr rfl fun e _ => by ring

private def mkSelectFn {n : ℕ} {M : Type*} (x : Fin n → Bool) (m₀ : M)
    (j : { y : Fin n → Bool // y ≠ (fun _ => false) } → M) : (Fin n → Bool) → M :=
  fun y => if h : y = x then m₀ else j (selectXSubEquiv n x ⟨y, h⟩)

private theorem sum_select_ancilla {n : ℕ} {E M : Type*} [Fintype E] [Fintype M]
    [DecidableEq M] (x : Fin n → Bool)
    (j : { y : Fin n → Bool // y ≠ (fun _ => false) } → M)
    (g : ((Fin n → Bool) × NoPEAncilla n E M) → ℂ) :
    (∑ u : (Fin n → Bool) × NoPEAncilla n E M,
      if ∀ y : { y : Fin n → Bool // y ≠ x }, u.2.preStates y.1 = j (selectXSubEquiv n x y)
      then g u else 0) =
    ∑ ae : (Fin n → Bool) × E, ∑ m : M, g (ae.1, ⟨ae.2, mkSelectFn x m j⟩) := by
  let eU : ((Fin n → Bool) × NoPEAncilla n E M) ≃
      (((Fin n → Bool) × E) × M × ({ y : Fin n → Bool // y ≠ x } → M)) :=
    { toFun := fun p => ((p.1, p.2.localAux), (p.2.preStates x, fun y => p.2.preStates y.1))
      invFun := fun q => (q.1.1, ⟨q.1.2, fun y => if h : y = x then q.2.1 else q.2.2 ⟨y, h⟩⟩)
      left_inv := fun ⟨q, ⟨e, f⟩⟩ => Prod.ext rfl (NoPEAncilla.ext rfl (funext fun y => by
        by_cases h : y = x
        · subst h; simp
        · simp [h]))
      right_inv := fun ⟨⟨q, e⟩, ⟨m, g⟩⟩ => Prod.ext rfl (Prod.ext (by simp)
        (funext fun y => by simp [y.2])) }
  rw [Fintype.sum_equiv eU _ (fun w =>
    if w.2.2 = fun y => j (selectXSubEquiv n x y) then
      g (w.1.1, ⟨w.1.2, fun y => if h : y = x then w.2.1 else w.2.2 ⟨y, h⟩⟩)
    else 0)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ae _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single (fun y => j (selectXSubEquiv n x y))]
    · simp only [↓reduceIte]; rfl
    · intro h' _ hh'; simp [hh']
    · simp
  · intro ⟨q, ⟨e, f⟩⟩
    have hiff : (∀ y : { y : Fin n → Bool // y ≠ x }, f y.1 = j (selectXSubEquiv n x y)) ↔
        (fun y : { y : Fin n → Bool // y ≠ x } => f y.1) = fun y => j (selectXSubEquiv n x y) :=
      ⟨fun h => funext h, fun h y => congrFun h y⟩
    have hback : (fun y => if h : y = x then f x else f y) = f :=
      funext fun y => by by_cases h : y = x <;> simp [h]
    simp only [eU, Equiv.coe_fn_mk, hback]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl

private noncomputable def routingSplitState {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) :
    Matrix ((Fin n → Bool) × (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)))
      ((Fin n → Bool) × (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))) ℂ :=
  ((KrausChannel.id (Fin n → Bool)).tensor atk.aliceSplit).apply
    (pureState (parallelBellState n))

private noncomputable def routingEntrySum {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) (x : Fin n → Bool)
    (r₁ a₁ b₁ r₂ a₂ b₂ : Fin n → Bool) : ℂ :=
  ∑ jA : J_A, ∑ jB : J_B,
    ∑ ae₁ : (Fin n → Bool) × E_A, ∑ m₁ : M_BA,
    ∑ be₁ : (Fin n → Bool) × E_B, ∑ e₁ : E_B0,
    ∑ ae₂ : (Fin n → Bool) × E_A, ∑ m₂ : M_BA,
    ∑ be₂ : (Fin n → Bool) × E_B, ∑ e₂ : E_B0,
      ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
        (routingSplitState atk (r₁, ae₁, be₁) (r₂, ae₂, be₂) * (atk.bobState x).ofLp (m₁, e₁) *
          star ((atk.bobState x).ofLp (m₂, e₂))) *
        star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) * (atk.bobPost x).kraus jB b₂ (be₂, e₂))

private theorem eprRouting_lhs_entry {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) (x : Fin n → Bool)
    (r₁ a₁ b₁ r₂ a₂ b₂ : Fin n → Bool) :
    (((KrausChannel.id (Fin n → Bool)).tensor (routingChannel atk x)).apply
        (pureState (parallelBellState n))) (r₁, a₁, b₁) (r₂, a₂, b₂) =
      routingEntrySum atk x r₁ a₁ b₁ r₂ a₂ b₂ := by
  have hrout_kraus := routingChannel_kraus atk x
  have hrho0_entry : ∀ (r₁ r₂ : Fin n → Bool) (ae₁ ae₂ : (Fin n → Bool) × E_A)
      (be₁ be₂ : (Fin n → Bool) × E_B),
      routingSplitState atk (r₁, ae₁, be₁) (r₂, ae₂, be₂) =
        ∑ j0 : J_0, ∑ q₁ : Fin n → Bool, ∑ q₂ : Fin n → Bool,
          atk.aliceSplit.kraus j0 (ae₁, be₁) q₁ *
            pureState (parallelBellState n) (r₁, q₁) (r₂, q₂) *
            star (atk.aliceSplit.kraus j0 (ae₂, be₂) q₂) := by
    intro r₁ r₂ ae₁ ae₂ be₁ be₂
    dsimp only [routingSplitState]
    rw [KrausChannel.apply_eq]
    simp only [KrausChannel.tensor_kraus, KrausChannel.id_kraus, Matrix.sum_apply,
      Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun j0 _ => ?_
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => by simp only [↓reduceIte, one_mul]
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · simp
    · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
    · simp
  rw [KrausChannel.apply_eq]
  simp only [KrausChannel.tensor_kraus, KrausChannel.id_kraus, Matrix.sum_apply,
    Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  have hinner : ∀ (jA : J_A) (jB : J_B) (j0 : J_0),
      (∑ r₂' : Fin n → Bool, ∑ q₂ : Fin n → Bool,
        (∑ r₁' : Fin n → Bool, ∑ q₁ : Fin n → Bool,
          ((if r₁ = r₁' then (1 : ℂ) else 0) *
            (routingChannel atk x).kraus ((jA, jB), (), (), j0) (a₁, b₁) q₁) *
            pureState (parallelBellState n) (r₁', q₁) (r₂', q₂)) *
          star ((if r₂ = r₂' then (1 : ℂ) else 0) *
            (routingChannel atk x).kraus ((jA, jB), (), (), j0) (a₂, b₂) q₂)) =
      ∑ q₁ : Fin n → Bool, ∑ q₂ : Fin n → Bool,
        (routingChannel atk x).kraus ((jA, jB), (), (), j0) (a₁, b₁) q₁ *
          pureState (parallelBellState n) (r₁, q₁) (r₂, q₂) *
          star ((routingChannel atk x).kraus ((jA, jB), (), (), j0) (a₂, b₂) q₂) := by
    intro jA jB j0
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => by simp only [↓reduceIte, one_mul]
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · simp
    · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
    · simp
  simp_rw [hinner, hrout_kraus, star_sum]
  dsimp only [routingEntrySum]
  refine Finset.sum_congr rfl fun jA _ => Finset.sum_congr rfl fun jB _ => ?_
  have hL1 : ∀ (j0 : J_0) (q₁ q₂ : Fin n → Bool),
      (∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
        (atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁) *
          (atk.bobState x).ofLp (m₁, e₁) * atk.aliceSplit.kraus j0 (ae₁, be₁) q₁) *
        pureState (parallelBellState n) (r₁, q₁) (r₂, q₂) *
      (∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
        star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) * (atk.bobPost x).kraus jB b₂ (be₂, e₂) *
          (atk.bobState x).ofLp (m₂, e₂) * atk.aliceSplit.kraus j0 (ae₂, be₂) q₂)) =
      ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
        ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁) *
          (atk.bobState x).ofLp (m₁, e₁) * atk.aliceSplit.kraus j0 (ae₁, be₁) q₁) *
          pureState (parallelBellState n) (r₁, q₁) (r₂, q₂) *
          star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) * (atk.bobPost x).kraus jB b₂ (be₂, e₂) *
            (atk.bobState x).ofLp (m₂, e₂) * atk.aliceSplit.kraus j0 (ae₂, be₂) q₂) := by
    intro j0 q₁ q₂
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hR1 : ∀ ae₁ m₁ be₁ e₁ ae₂ m₂ be₂ e₂,
      ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
        (routingSplitState atk (r₁, ae₁, be₁) (r₂, ae₂, be₂) * (atk.bobState x).ofLp (m₁, e₁) *
          star ((atk.bobState x).ofLp (m₂, e₂))) *
        star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) * (atk.bobPost x).kraus jB b₂ (be₂, e₂)) =
      ∑ j0, ∑ q₁, ∑ q₂,
        ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
          ((atk.aliceSplit.kraus j0 (ae₁, be₁) q₁ *
            pureState (parallelBellState n) (r₁, q₁) (r₂, q₂) *
            star (atk.aliceSplit.kraus j0 (ae₂, be₂) q₂)) * (atk.bobState x).ofLp (m₁, e₁) *
            star ((atk.bobState x).ofLp (m₂, e₂))) *
          star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) *
            (atk.bobPost x).kraus jB b₂ (be₂, e₂)) := by
    intro ae₁ m₁ be₁ e₁ ae₂ m₂ be₂ e₂
    rw [hrho0_entry]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
  have hL_exp :
      (∑ j0, ∑ q₁, ∑ q₂,
        (∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
          (atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁) *
            (atk.bobState x).ofLp (m₁, e₁) * atk.aliceSplit.kraus j0 (ae₁, be₁) q₁) *
          pureState (parallelBellState n) (r₁, q₁) (r₂, q₂) *
        (∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
          star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) * (atk.bobPost x).kraus jB b₂ (be₂, e₂) *
            (atk.bobState x).ofLp (m₂, e₂) * atk.aliceSplit.kraus j0 (ae₂, be₂) q₂))) =
      ∑ j0, ∑ q₁, ∑ q₂, ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
        ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁) *
          (atk.bobState x).ofLp (m₁, e₁) * atk.aliceSplit.kraus j0 (ae₁, be₁) q₁) *
          pureState (parallelBellState n) (r₁, q₁) (r₂, q₂) *
          star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) * (atk.bobPost x).kraus jB b₂ (be₂, e₂) *
            (atk.bobState x).ofLp (m₂, e₂) * atk.aliceSplit.kraus j0 (ae₂, be₂) q₂) :=
    Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun q₁ _ =>
      Finset.sum_congr rfl fun q₂ _ => hL1 j0 q₁ q₂
  have hR_exp :
      (∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
        ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
          (routingSplitState atk (r₁, ae₁, be₁) (r₂, ae₂, be₂) * (atk.bobState x).ofLp (m₁, e₁) *
            star ((atk.bobState x).ofLp (m₂, e₂))) *
          star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) *
            (atk.bobPost x).kraus jB b₂ (be₂, e₂))) =
      ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂, ∑ j0, ∑ q₁, ∑ q₂,
        ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
          ((atk.aliceSplit.kraus j0 (ae₁, be₁) q₁ *
            pureState (parallelBellState n) (r₁, q₁) (r₂, q₂) *
            star (atk.aliceSplit.kraus j0 (ae₂, be₂) q₂)) * (atk.bobState x).ofLp (m₁, e₁) *
            star ((atk.bobState x).ofLp (m₂, e₂))) *
          star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) *
            (atk.bobPost x).kraus jB b₂ (be₂, e₂)) :=
    Finset.sum_congr rfl fun ae₁ _ => Finset.sum_congr rfl fun m₁ _ =>
      Finset.sum_congr rfl fun be₁ _ => Finset.sum_congr rfl fun e₁ _ =>
      Finset.sum_congr rfl fun ae₂ _ => Finset.sum_congr rfl fun m₂ _ =>
      Finset.sum_congr rfl fun be₂ _ => Finset.sum_congr rfl fun e₂ _ =>
      hR1 ae₁ m₁ be₁ e₁ ae₂ m₂ be₂ e₂
  rw [hL_exp, hR_exp]
  let A := J_0 × (Fin n → Bool) × (Fin n → Bool)
  let B := ((Fin n → Bool) × E_A) × M_BA × ((Fin n → Bool) × E_B) × E_B0 ×
    ((Fin n → Bool) × E_A) × M_BA × ((Fin n → Bool) × E_B) × E_B0
  have hpackA : ∀ (g : J_0 → (Fin n → Bool) → (Fin n → Bool) → ℂ),
      (∑ u : A, g u.1 u.2.1 u.2.2) = ∑ j0, ∑ q₁, ∑ q₂, g j0 q₁ q₂ := fun g => by
    dsimp only [A]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j0 _ => Fintype.sum_prod_type _
  have hpackB : ∀ (g : ((Fin n → Bool) × E_A) → M_BA → ((Fin n → Bool) × E_B) → E_B0 →
      ((Fin n → Bool) × E_A) → M_BA → ((Fin n → Bool) × E_B) → E_B0 → ℂ),
      (∑ v : B, g v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2.1
        v.2.2.2.2.2.2.2) =
      ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
        g ae₁ m₁ be₁ e₁ ae₂ m₂ be₂ e₂ := fun g => by
    dsimp only [B]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ae₁ _ => ?_; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m₁ _ => ?_; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun be₁ _ => ?_; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e₁ _ => ?_; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ae₂ _ => ?_; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m₂ _ => ?_; rw [Fintype.sum_prod_type]
  have hswapAB : ∀ f : A → B → ℂ,
      (∑ j0, ∑ q₁, ∑ q₂, ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
        f (j0, q₁, q₂) (ae₁, m₁, be₁, e₁, ae₂, m₂, be₂, e₂)) =
      ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂, ∑ j0, ∑ q₁, ∑ q₂,
        f (j0, q₁, q₂) (ae₁, m₁, be₁, e₁, ae₂, m₂, be₂, e₂) := fun f => by
    rw [← hpackA (fun j0 q₁ q₂ => ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
      f (j0, q₁, q₂) (ae₁, m₁, be₁, e₁, ae₂, m₂, be₂, e₂))]
    trans ∑ u : A, ∑ v : B, f u v
    · exact Finset.sum_congr rfl fun u _ => (hpackB _).symm
    · rw [Finset.sum_comm]
      refine (hpackB (fun ae₁ m₁ be₁ e₁ ae₂ m₂ be₂ e₂ =>
        ∑ u : A, f u (ae₁, m₁, be₁, e₁, ae₂, m₂, be₂, e₂))).trans ?_
      exact Finset.sum_congr rfl fun ae₁ _ => Finset.sum_congr rfl fun m₁ _ =>
        Finset.sum_congr rfl fun be₁ _ => Finset.sum_congr rfl fun e₁ _ =>
        Finset.sum_congr rfl fun ae₂ _ => Finset.sum_congr rfl fun m₂ _ =>
        Finset.sum_congr rfl fun be₂ _ => Finset.sum_congr rfl fun e₂ _ =>
        hpackA (fun j0 q₁ q₂ => f (j0, q₁, q₂) (ae₁, m₁, be₁, e₁, ae₂, m₂, be₂, e₂))
  refine (hswapAB (fun u v =>
    ((atk.alicePost x).kraus jA a₁ (v.1, v.2.1) *
      (atk.bobPost x).kraus jB b₁ (v.2.2.1, v.2.2.2.1) *
      (atk.bobState x).ofLp (v.2.1, v.2.2.2.1) *
      atk.aliceSplit.kraus u.1 (v.1, v.2.2.1) u.2.1) *
      pureState (parallelBellState n) (r₁, u.2.1) (r₂, u.2.2) *
      star ((atk.alicePost x).kraus jA a₂ (v.2.2.2.2.1, v.2.2.2.2.2.1) *
        (atk.bobPost x).kraus jB b₂ (v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2) *
        (atk.bobState x).ofLp (v.2.2.2.2.2.1, v.2.2.2.2.2.2.2) *
        atk.aliceSplit.kraus u.1 (v.2.2.2.2.1, v.2.2.2.2.2.2.1) u.2.2))).trans ?_
  refine Finset.sum_congr rfl fun ae₁ _ => Finset.sum_congr rfl fun m₁ _ =>
    Finset.sum_congr rfl fun be₁ _ => Finset.sum_congr rfl fun e₁ _ =>
    Finset.sum_congr rfl fun ae₂ _ => Finset.sum_congr rfl fun m₂ _ =>
    Finset.sum_congr rfl fun be₂ _ => Finset.sum_congr rfl fun e₂ _ =>
    Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun q₁ _ =>
    Finset.sum_congr rfl fun q₂ _ => ?_
  simp only [star_mul']
  ring

private theorem toParallelQCG2Strategy_rho_apply {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B)
    (r₁' r₂' : Fin n → Bool)
    (a₁' a₂' : (Fin n → Bool) × NoPEAncilla n E_A M_BA)
    (b₁' b₂' : (Fin n → Bool) × NoPEAncilla n E_B E_B0) :
    (toParallelQCG2Strategy atk).rho (r₁', a₁', b₁') (r₂', a₂', b₂') =
    routingSplitState atk (r₁', (a₁'.1, a₁'.2.localAux), (b₁'.1, b₁'.2.localAux))
        (r₂', (a₂'.1, a₂'.2.localAux), (b₂'.1, b₂'.2.localAux)) *
      (∏ y : Fin n → Bool, (atk.bobState y).ofLp (a₁'.2.preStates y, b₁'.2.preStates y)) *
      star (∏ y : Fin n → Bool, (atk.bobState y).ofLp (a₂'.2.preStates y, b₂'.2.preStates y)) := by
  rcases a₁' with ⟨qA₁, ⟨eA₁, fA₁⟩⟩
  rcases a₂' with ⟨qA₂, ⟨eA₂, fA₂⟩⟩
  rcases b₁' with ⟨qB₁, ⟨eB₁, fB₁⟩⟩
  rcases b₂' with ⟨qB₂, ⟨eB₂, fB₂⟩⟩
  let _ : DecidableEq (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) := instDecidableEqProd
  let _ : DecidableEq ((Fin n → Bool) × (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))) :=
    instDecidableEqProd
  let _ : DecidableEq
      (((Fin n → Bool) × (((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))) ×
        ((Fin n → Bool) → M_BA × E_B0)) := instDecidableEqProd
  let _ : DecidableEq
      ((Fin n → Bool) ×
        ((Fin n → Bool) × NoPEAncilla n E_A M_BA) ×
        ((Fin n → Bool) × NoPEAncilla n E_B E_B0)) := instDecidableEqProd
  change ((reindexChannel (qcgStateEquiv n E_A E_B M_BA E_B0)).apply
    ((appendPureStateChannel (allBobStates atk.bobState)
      (norm_allBobStates atk.bobState atk.norm_bobState)).apply (routingSplitState atk))) _ _ = _
  rw [KrausChannel.apply_eq, KrausChannel.apply_eq]
  simp only [reindexChannel, appendPureStateChannel, allBobStates,
    Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.univ_unique, Finset.sum_singleton]
  simp only [Matrix.of_apply]
  let p₁ := ((r₁', ((qA₁, eA₁), (qB₁, eB₁))), fun y => (fA₁ y, fB₁ y))
  let p₂ := ((r₂', ((qA₂, eA₂), (qB₂, eB₂))), fun y => (fA₂ y, fB₂ y))
  have hp₁ : qcgStateEquiv n E_A E_B M_BA E_B0 p₁ =
      (r₁', (qA₁, ⟨eA₁, fA₁⟩), (qB₁, ⟨eB₁, fB₁⟩)) := rfl
  have hp₂ : qcgStateEquiv n E_A E_B M_BA E_B0 p₂ =
      (r₂', (qA₂, ⟨eA₂, fA₂⟩), (qB₂, ⟨eB₂, fB₂⟩)) := rfl
  rw [Finset.sum_eq_single p₂]
  · rw [Finset.sum_eq_single p₁]
    · rw [Finset.sum_eq_single p₂.1]
      · rw [Finset.sum_eq_single p₁.1]
        · rw [hp₁, hp₂]
          simp only [↓reduceIte, one_mul, mul_one, star_one]
          dsimp only [p₁, p₂]
          ring
        · intro z _ hz; simp only [Ne.symm hz, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz; simp only [Ne.symm hz, ↓reduceIte, star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      have hne : (r₁', (qA₁, ⟨eA₁, fA₁⟩), (qB₁, ⟨eB₁, fB₁⟩)) ≠
          qcgStateEquiv n E_A E_B M_BA E_B0 z :=
        fun h => hz ((qcgStateEquiv n E_A E_B M_BA E_B0).injective (h.symm.trans hp₁.symm))
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have hne : (r₂', (qA₂, ⟨eA₂, fA₂⟩), (qB₂, ⟨eB₂, fB₂⟩)) ≠
        qcgStateEquiv n E_A E_B M_BA E_B0 z :=
      fun h => hz ((qcgStateEquiv n E_A E_B M_BA E_B0).injective (h.symm.trans hp₂.symm))
    simp only [hne, ↓reduceIte, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem eprRouting_rhs_inner {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) (x : Fin n → Bool)
    (r₁ a₁ b₁ r₂ a₂ b₂ : Fin n → Bool)
    (jA : J_A) (jA₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → M_BA)
    (jB : J_B) (jB₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → E_B0) :
    (∑ r₂' : Fin n → Bool, ∑ u₂ : (Fin n → Bool) × NoPEAncilla n E_A M_BA,
      ∑ v₂ : (Fin n → Bool) × NoPEAncilla n E_B E_B0,
      (∑ r₁' : Fin n → Bool, ∑ u₁ : (Fin n → Bool) × NoPEAncilla n E_A M_BA,
        ∑ v₁ : (Fin n → Bool) × NoPEAncilla n E_B E_B0,
          (if r₁ = r₁' then (1 : ℂ) else 0) *
            ((if ∀ y : { y : Fin n → Bool // y ≠ x },
                u₁.2.preStates y.1 = jA₁ (selectXSubEquiv n x y) then
                (atk.alicePost x).kraus jA a₁ ((u₁.1, u₁.2.localAux), u₁.2.preStates x)
              else 0) *
             (if ∀ y : { y : Fin n → Bool // y ≠ x },
                v₁.2.preStates y.1 = jB₁ (selectXSubEquiv n x y) then
                (atk.bobPost x).kraus jB b₁ ((v₁.1, v₁.2.localAux), v₁.2.preStates x)
              else 0)) *
            (toParallelQCG2Strategy atk).rho (r₁', u₁, v₁) (r₂', u₂, v₂)) *
      star ((if r₂ = r₂' then (1 : ℂ) else 0) *
        ((if ∀ y : { y : Fin n → Bool // y ≠ x },
            u₂.2.preStates y.1 = jA₁ (selectXSubEquiv n x y) then
            (atk.alicePost x).kraus jA a₂ ((u₂.1, u₂.2.localAux), u₂.2.preStates x)
          else 0) *
         (if ∀ y : { y : Fin n → Bool // y ≠ x },
            v₂.2.preStates y.1 = jB₁ (selectXSubEquiv n x y) then
            (atk.bobPost x).kraus jB b₂ ((v₂.1, v₂.2.localAux), v₂.2.preStates x)
          else 0)))) =
    (∑ ae₁ : (Fin n → Bool) × E_A, ∑ m₁ : M_BA,
      ∑ be₁ : (Fin n → Bool) × E_B, ∑ e₁ : E_B0,
      ∑ ae₂ : (Fin n → Bool) × E_A, ∑ m₂ : M_BA,
      ∑ be₂ : (Fin n → Bool) × E_B, ∑ e₂ : E_B0,
        ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
          (routingSplitState atk (r₁, ae₁, be₁) (r₂, ae₂, be₂) * (atk.bobState x).ofLp (m₁, e₁) *
            star ((atk.bobState x).ofLp (m₂, e₂))) *
          star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) *
            (atk.bobPost x).kraus jB b₂ (be₂, e₂))) *
      ∏ y : { y : Fin n → Bool // y ≠ x },
        ((atk.bobState y.1).ofLp (jA₁ (selectXSubEquiv n x y), jB₁ (selectXSubEquiv n x y)) *
          star ((atk.bobState y.1).ofLp
            (jA₁ (selectXSubEquiv n x y), jB₁ (selectXSubEquiv n x y)))) := by
  let eSub := selectXSubEquiv n x
  have hprod_split : ∀ (m₀ : M_BA) (e₀ : E_B0),
      (∏ y : Fin n → Bool,
        (atk.bobState y).ofLp (mkSelectFn x m₀ jA₁ y, mkSelectFn x e₀ jB₁ y)) =
      (atk.bobState x).ofLp (m₀, e₀) *
        ∏ y : { y : Fin n → Bool // y ≠ x },
          (atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y)) := by
    intro m₀ e₀
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    have hx0 : (atk.bobState x).ofLp (mkSelectFn x m₀ jA₁ x, mkSelectFn x e₀ jB₁ x) =
        (atk.bobState x).ofLp (m₀, e₀) := by simp [mkSelectFn]
    rw [hx0]
    congr 1
    refine (Finset.prod_nbij Subtype.val ?_ ?_ ?_ ?_).symm
    · intro y _; exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro y hy; exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩
    · intro y _; simp [mkSelectFn, eSub, y.2]
  rw [Finset.sum_eq_single r₂]
  · simp only [↓reduceIte, one_mul]
    have hstep_u2 : ∀ u₂ v₂,
        (∑ r₁' : Fin n → Bool, ∑ u₁ : (Fin n → Bool) × NoPEAncilla n E_A M_BA,
          ∑ v₁ : (Fin n → Bool) × NoPEAncilla n E_B E_B0,
            (if r₁ = r₁' then (1 : ℂ) else 0) *
              ((if ∀ y : { y : Fin n → Bool // y ≠ x }, u₁.2.preStates y.1 = jA₁ (eSub y) then
                  (atk.alicePost x).kraus jA a₁ ((u₁.1, u₁.2.localAux), u₁.2.preStates x)
                else 0) *
               (if ∀ y : { y : Fin n → Bool // y ≠ x }, v₁.2.preStates y.1 = jB₁ (eSub y) then
                  (atk.bobPost x).kraus jB b₁ ((v₁.1, v₁.2.localAux), v₁.2.preStates x)
                else 0)) *
              (toParallelQCG2Strategy atk).rho (r₁', u₁, v₁) (r₂, u₂, v₂)) =
        ∑ ae₁ : (Fin n → Bool) × E_A, ∑ m₁ : M_BA,
          ∑ be₁ : (Fin n → Bool) × E_B, ∑ e₁ : E_B0,
            ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
              (toParallelQCG2Strategy atk).rho
                (r₁, (ae₁.1, ⟨ae₁.2, mkSelectFn x m₁ jA₁⟩),
                  (be₁.1, ⟨be₁.2, mkSelectFn x e₁ jB₁⟩))
                (r₂, u₂, v₂) := by
      intro u₂ v₂
      rw [Finset.sum_eq_single r₁]
      · simp only [↓reduceIte, one_mul]
        have h1 : ∀ u₁,
            (∑ v₁ : (Fin n → Bool) × NoPEAncilla n E_B E_B0,
              ((if ∀ y : { y : Fin n → Bool // y ≠ x }, u₁.2.preStates y.1 = jA₁ (eSub y) then
                  (atk.alicePost x).kraus jA a₁ ((u₁.1, u₁.2.localAux), u₁.2.preStates x)
                else 0) *
               (if ∀ y : { y : Fin n → Bool // y ≠ x }, v₁.2.preStates y.1 = jB₁ (eSub y) then
                  (atk.bobPost x).kraus jB b₁ ((v₁.1, v₁.2.localAux), v₁.2.preStates x)
                else 0)) *
              (toParallelQCG2Strategy atk).rho (r₁, u₁, v₁) (r₂, u₂, v₂)) =
            if ∀ y : { y : Fin n → Bool // y ≠ x }, u₁.2.preStates y.1 = jA₁ (eSub y) then
              ∑ be₁ : (Fin n → Bool) × E_B, ∑ e₁ : E_B0,
                ((atk.alicePost x).kraus jA a₁ ((u₁.1, u₁.2.localAux), u₁.2.preStates x) *
                  (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
                  (toParallelQCG2Strategy atk).rho
                    (r₁, u₁, (be₁.1, ⟨be₁.2, mkSelectFn x e₁ jB₁⟩)) (r₂, u₂, v₂)
            else 0 := by
          intro u₁
          split_ifs with hu
          · have hpush : ∀ v₁ : (Fin n → Bool) × NoPEAncilla n E_B E_B0,
                (((atk.alicePost x).kraus jA a₁ ((u₁.1, u₁.2.localAux), u₁.2.preStates x) *
                  (if ∀ y : { y : Fin n → Bool // y ≠ x }, v₁.2.preStates y.1 = jB₁ (eSub y)
                    then (atk.bobPost x).kraus jB b₁ ((v₁.1, v₁.2.localAux), v₁.2.preStates x)
                    else 0)) *
                  (toParallelQCG2Strategy atk).rho (r₁, u₁, v₁) (r₂, u₂, v₂)) =
                if ∀ y : { y : Fin n → Bool // y ≠ x }, v₁.2.preStates y.1 = jB₁ (eSub y) then
                  ((atk.alicePost x).kraus jA a₁ ((u₁.1, u₁.2.localAux), u₁.2.preStates x) *
                    (atk.bobPost x).kraus jB b₁ ((v₁.1, v₁.2.localAux), v₁.2.preStates x)) *
                    (toParallelQCG2Strategy atk).rho (r₁, u₁, v₁) (r₂, u₂, v₂)
                else 0 := fun v₁ => by split_ifs <;> simp
            simp_rw [hpush]
            rw [sum_select_ancilla x jB₁]
            refine Finset.sum_congr rfl fun be₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
            simp [mkSelectFn]
          · simp
        simp_rw [h1]
        rw [sum_select_ancilla x jA₁]
        refine Finset.sum_congr rfl fun ae₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
        simp [mkSelectFn]
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp only [Ne.symm hr', ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∀ u₂,
        (∑ v₂ : (Fin n → Bool) × NoPEAncilla n E_B E_B0,
          (∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
            ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
              (toParallelQCG2Strategy atk).rho
                (r₁, (ae₁.1, ⟨ae₁.2, mkSelectFn x m₁ jA₁⟩),
                  (be₁.1, ⟨be₁.2, mkSelectFn x e₁ jB₁⟩))
                (r₂, u₂, v₂)) *
          star ((if ∀ y : { y : Fin n → Bool // y ≠ x }, u₂.2.preStates y.1 = jA₁ (eSub y) then
              (atk.alicePost x).kraus jA a₂ ((u₂.1, u₂.2.localAux), u₂.2.preStates x)
            else 0) *
           (if ∀ y : { y : Fin n → Bool // y ≠ x }, v₂.2.preStates y.1 = jB₁ (eSub y) then
              (atk.bobPost x).kraus jB b₂ ((v₂.1, v₂.2.localAux), v₂.2.preStates x)
            else 0))) =
        if ∀ y : { y : Fin n → Bool // y ≠ x }, u₂.2.preStates y.1 = jA₁ (eSub y) then
          ∑ be₂ : (Fin n → Bool) × E_B, ∑ e₂ : E_B0,
            (∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
              ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) *
                (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
                (toParallelQCG2Strategy atk).rho
                  (r₁, (ae₁.1, ⟨ae₁.2, mkSelectFn x m₁ jA₁⟩),
                    (be₁.1, ⟨be₁.2, mkSelectFn x e₁ jB₁⟩))
                  (r₂, u₂, (be₂.1, ⟨be₂.2, mkSelectFn x e₂ jB₁⟩))) *
            star ((atk.alicePost x).kraus jA a₂ ((u₂.1, u₂.2.localAux), u₂.2.preStates x) *
              (atk.bobPost x).kraus jB b₂ (be₂, e₂))
        else 0 := by
      intro u₂
      split_ifs with hu
      · have hpush : ∀ v₂ : (Fin n → Bool) × NoPEAncilla n E_B E_B0,
            ((∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
              ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) *
                (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
                (toParallelQCG2Strategy atk).rho
                  (r₁, (ae₁.1, ⟨ae₁.2, mkSelectFn x m₁ jA₁⟩),
                    (be₁.1, ⟨be₁.2, mkSelectFn x e₁ jB₁⟩))
                  (r₂, u₂, v₂)) *
            star ((atk.alicePost x).kraus jA a₂ ((u₂.1, u₂.2.localAux), u₂.2.preStates x) *
              (if ∀ y : { y : Fin n → Bool // y ≠ x }, v₂.2.preStates y.1 = jB₁ (eSub y) then
                (atk.bobPost x).kraus jB b₂ ((v₂.1, v₂.2.localAux), v₂.2.preStates x)
              else 0))) =
            if ∀ y : { y : Fin n → Bool // y ≠ x }, v₂.2.preStates y.1 = jB₁ (eSub y) then
              (∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
                ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) *
                  (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
                  (toParallelQCG2Strategy atk).rho
                    (r₁, (ae₁.1, ⟨ae₁.2, mkSelectFn x m₁ jA₁⟩),
                      (be₁.1, ⟨be₁.2, mkSelectFn x e₁ jB₁⟩))
                    (r₂, u₂, v₂)) *
              star ((atk.alicePost x).kraus jA a₂ ((u₂.1, u₂.2.localAux), u₂.2.preStates x) *
                (atk.bobPost x).kraus jB b₂ ((v₂.1, v₂.2.localAux), v₂.2.preStates x))
            else 0 := fun v₂ => by split_ifs <;> simp
        simp_rw [hpush]
        rw [sum_select_ancilla x jB₁]
        refine Finset.sum_congr rfl fun be₂ _ => Finset.sum_congr rfl fun e₂ _ => ?_
        simp [mkSelectFn]
      · simp
    refine (Finset.sum_congr rfl fun u₂ _ =>
      (Finset.sum_congr rfl fun v₂ _ => congrArg (· * _) (hstep_u2 u₂ v₂)).trans (h2 u₂)).trans ?_
    rw [sum_select_ancilla x jA₁]
    have hmkF_A : ∀ m₀ : M_BA, mkSelectFn x m₀ jA₁ x = m₀ := fun _ => by simp [mkSelectFn]
    simp only [hmkF_A, toParallelQCG2Strategy_rho_apply]
    let P : ℂ := ∏ y : { y : Fin n → Bool // y ≠ x },
      ((atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y)) *
        star ((atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y))))
    let term (ae₁ : (Fin n → Bool) × E_A) (m₁ : M_BA) (be₁ : (Fin n → Bool) × E_B) (e₁ : E_B0)
        (ae₂ : (Fin n → Bool) × E_A) (m₂ : M_BA) (be₂ : (Fin n → Bool) × E_B) (e₂ : E_B0) : ℂ :=
      ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
        (routingSplitState atk (r₁, ae₁, be₁) (r₂, ae₂, be₂) * (atk.bobState x).ofLp (m₁, e₁) *
          star ((atk.bobState x).ofLp (m₂, e₂))) *
        star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) *
          (atk.bobPost x).kraus jB b₂ (be₂, e₂))
    have hpush_rhs : ∀ ae₂ m₂ be₂ e₂,
        (∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
          ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
            (routingSplitState atk (r₁, ae₁, be₁) (r₂, ae₂, be₂) *
              (∏ y, (atk.bobState y).ofLp (mkSelectFn x m₁ jA₁ y, mkSelectFn x e₁ jB₁ y)) *
              star (∏ y, (atk.bobState y).ofLp
                (mkSelectFn x m₂ jA₁ y, mkSelectFn x e₂ jB₁ y)))) *
          star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) *
            (atk.bobPost x).kraus jB b₂ (be₂, e₂)) =
        (∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, term ae₁ m₁ be₁ e₁ ae₂ m₂ be₂ e₂) * P := by
      intro ae₂ m₂ be₂ e₂
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ae₁ _ => Finset.sum_congr rfl fun m₁ _ =>
        Finset.sum_congr rfl fun be₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
      dsimp only [term, P]
      rw [hprod_split m₁ e₁, hprod_split m₂ e₂, star_mul, star_prod, Finset.prod_mul_distrib]
      ring
    refine (Finset.sum_congr rfl fun ae₂ _ => Finset.sum_congr rfl fun m₂ _ =>
      Finset.sum_congr rfl fun be₂ _ => Finset.sum_congr rfl fun e₂ _ =>
      hpush_rhs ae₂ m₂ be₂ e₂).trans ?_
    have hfact : ∀ (g : ((Fin n → Bool) × E_A) → M_BA → ((Fin n → Bool) × E_B) → E_B0 → ℂ),
        (∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂, g ae₂ m₂ be₂ e₂ * P) =
        (∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂, g ae₂ m₂ be₂ e₂) * P := fun g => by
      simp_rw [← Finset.sum_mul]
    rw [hfact (fun ae₂ m₂ be₂ e₂ => ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, term ae₁ m₁ be₁ e₁ ae₂ m₂ be₂ e₂)]
    let C := ((Fin n → Bool) × E_A) × M_BA × ((Fin n → Bool) × E_B) × E_B0
    have hpackC : ∀ (g : ((Fin n → Bool) × E_A) → M_BA → ((Fin n → Bool) × E_B) → E_B0 → ℂ),
        (∑ c : C, g c.1 c.2.1 c.2.2.1 c.2.2.2) =
        ∑ ae, ∑ m, ∑ be, ∑ e, g ae m be e := fun g => by
      dsimp only [C]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ae _ => ?_; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_; rw [Fintype.sum_prod_type]
    have hswapCC : ∀ f : C → C → ℂ,
        (∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂, ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
          f (ae₂, m₂, be₂, e₂) (ae₁, m₁, be₁, e₁)) =
        ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁, ∑ ae₂, ∑ m₂, ∑ be₂, ∑ e₂,
          f (ae₂, m₂, be₂, e₂) (ae₁, m₁, be₁, e₁) := fun f => by
      rw [← hpackC (fun ae₂ m₂ be₂ e₂ => ∑ ae₁, ∑ m₁, ∑ be₁, ∑ e₁,
        f (ae₂, m₂, be₂, e₂) (ae₁, m₁, be₁, e₁))]
      trans ∑ c₂ : C, ∑ c₁ : C, f c₂ c₁
      · exact Finset.sum_congr rfl fun c₂ _ => (hpackC _).symm
      · rw [Finset.sum_comm]
        refine (hpackC (fun ae₁ m₁ be₁ e₁ =>
          ∑ c₂ : C, f c₂ (ae₁, m₁, be₁, e₁))).trans ?_
        exact Finset.sum_congr rfl fun ae₁ _ => Finset.sum_congr rfl fun m₁ _ =>
          Finset.sum_congr rfl fun be₁ _ => Finset.sum_congr rfl fun e₁ _ =>
            hpackC (fun ae₂ m₂ be₂ e₂ => f (ae₂, m₂, be₂, e₂) (ae₁, m₁, be₁, e₁))
    exact congrArg (· * P) (hswapCC (fun c₂ c₁ => term c₁.1 c₁.2.1 c₁.2.2.1 c₁.2.2.2
      c₂.1 c₂.2.1 c₂.2.2.1 c₂.2.2.2))
  · intro r' _ hr'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp only [Ne.symm hr', ↓reduceIte, zero_mul, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem eprRouting_rhs_entry {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) (x : Fin n → Bool)
    (r₁ a₁ b₁ r₂ a₂ b₂ : Fin n → Bool) :
    ((applyParallelChannels ((toParallelQCG2Strategy atk).aliceChannel x)
      ((toParallelQCG2Strategy atk).bobChannel x)).apply (toParallelQCG2Strategy atk).rho)
      (r₁, a₁, b₁) (r₂, a₂, b₂) = routingEntrySum atk x r₁ a₁ b₁ r₂ a₂ b₂ := by
  let eSub := selectXSubEquiv n x
  have hchA_eq : (toParallelQCG2Strategy atk).aliceChannel x =
      selectXChannel x (atk.alicePost x) := rfl
  have hchB_eq : (toParallelQCG2Strategy atk).bobChannel x =
      selectXChannel x (atk.bobPost x) := rfl
  have hsplitA : ∀ f : (J_A × (Unit × ({ y : Fin n → Bool // y ≠ (fun _ => false) } → M_BA)) ×
      Unit) → ℂ, (∑ k, f k) = ∑ jA, ∑ jA₁, f (jA, ((), jA₁), ()) := fun f => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun jA _ => ?_
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun p _ => by
      rw [Finset.univ_unique, Finset.sum_singleton]).trans ?_
    rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  have hsplitB : ∀ f : (J_B × (Unit × ({ y : Fin n → Bool // y ≠ (fun _ => false) } → E_B0)) ×
      Unit) → ℂ, (∑ k, f k) = ∑ jB, ∑ jB₁, f (jB, ((), jB₁), ()) := fun f => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun jB _ => ?_
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun p _ => by
      rw [Finset.univ_unique, Finset.sum_singleton]).trans ?_
    rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  rw [KrausChannel.apply_eq]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type,
    hsplitA]
  have hdef : (default : Unit) = () := rfl
  trans ∑ jA : J_A, ∑ jA₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → M_BA,
      ∑ jB : J_B, ∑ jB₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → E_B0,
        (∑ ae₁ : (Fin n → Bool) × E_A, ∑ m₁ : M_BA,
          ∑ be₁ : (Fin n → Bool) × E_B, ∑ e₁ : E_B0,
          ∑ ae₂ : (Fin n → Bool) × E_A, ∑ m₂ : M_BA,
          ∑ be₂ : (Fin n → Bool) × E_B, ∑ e₂ : E_B0,
            ((atk.alicePost x).kraus jA a₁ (ae₁, m₁) * (atk.bobPost x).kraus jB b₁ (be₁, e₁)) *
              (routingSplitState atk (r₁, ae₁, be₁) (r₂, ae₂, be₂) *
                (atk.bobState x).ofLp (m₁, e₁) *
                star ((atk.bobState x).ofLp (m₂, e₂))) *
              star ((atk.alicePost x).kraus jA a₂ (ae₂, m₂) *
                (atk.bobPost x).kraus jB b₂ (be₂, e₂))) *
          ∏ y : { y : Fin n → Bool // y ≠ x },
            ((atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y)) *
              star ((atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y))))
  · refine Finset.sum_congr rfl fun jA _ => Finset.sum_congr rfl fun jA₁ _ => ?_
    rw [hsplitB]
    refine Finset.sum_congr rfl fun jB _ => Finset.sum_congr rfl fun jB₁ _ => ?_
    simp only [hdef, applyParallelChannels_kraus, kroneckerMap_apply, Matrix.one_apply, hchA_eq,
      hchB_eq, selectXChannel_kraus]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun r₂' _ => ?_).trans
      (eprRouting_rhs_inner atk x r₁ a₁ b₁ r₂ a₂ b₂ jA jA₁ jB jB₁)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    congr 1
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r₁' _ => Fintype.sum_prod_type _
  have hsum1 :
      (∑ jA₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → M_BA,
        ∑ jB₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → E_B0,
          ∏ y : { y : Fin n → Bool // y ≠ x },
            ((atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y)) *
              star ((atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y))))) = 1 := by
    let eA : ({ y : Fin n → Bool // y ≠ (fun _ => false) } → M_BA) ≃
        ({ y : Fin n → Bool // y ≠ x } → M_BA) := Equiv.arrowCongr eSub.symm (Equiv.refl M_BA)
    let eB : ({ y : Fin n → Bool // y ≠ (fun _ => false) } → E_B0) ≃
        ({ y : Fin n → Bool // y ≠ x } → E_B0) := Equiv.arrowCongr eSub.symm (Equiv.refl E_B0)
    rw [Fintype.sum_equiv eA _ (fun fA =>
      ∑ fB : { y : Fin n → Bool // y ≠ x } → E_B0,
        ∏ y : { y : Fin n → Bool // y ≠ x },
          ((atk.bobState y.1).ofLp (fA y, fB y) *
            star ((atk.bobState y.1).ofLp (fA y, fB y))))]
    · have hinnerB : ∀ fA : { y : Fin n → Bool // y ≠ x } → M_BA,
          (∑ fB : { y : Fin n → Bool // y ≠ x } → E_B0,
            ∏ y : { y : Fin n → Bool // y ≠ x },
              ((atk.bobState y.1).ofLp (fA y, fB y) *
                star ((atk.bobState y.1).ofLp (fA y, fB y)))) =
          ∏ y : { y : Fin n → Bool // y ≠ x },
            ∑ b : E_B0,
              ((atk.bobState y.1).ofLp (fA y, b) *
                star ((atk.bobState y.1).ofLp (fA y, b))) := fun fA =>
        (Fintype.prod_sum (fun (y : { y : Fin n → Bool // y ≠ x }) (b : E_B0) =>
          (atk.bobState y.1).ofLp (fA y, b) *
            star ((atk.bobState y.1).ofLp (fA y, b)))).symm
      refine (Finset.sum_congr rfl fun fA _ => hinnerB fA).trans ?_
      rw [← Fintype.prod_sum (fun (y : { y : Fin n → Bool // y ≠ x }) (a : M_BA) =>
        ∑ b : E_B0,
          ((atk.bobState y.1).ofLp (a, b) * star ((atk.bobState y.1).ofLp (a, b))))]
      refine Finset.prod_eq_one fun y _ => ?_
      have h1 : (∑ a : M_BA, ∑ b : E_B0,
          (atk.bobState y.1).ofLp (a, b) * star ((atk.bobState y.1).ofLp (a, b))) =
          ((‖atk.bobState y.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Fintype.sum_prod_type (fun ab : M_BA × E_B0 =>
          (atk.bobState y.1).ofLp ab * star ((atk.bobState y.1).ofLp ab)),
          EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, atk.norm_bobState y.1]; simp
    · intro jA₁
      exact Fintype.sum_equiv eB _ _ fun jB₁ => rfl
  have hmul2 : ∀ c : ℂ,
      (∑ jA₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → M_BA,
        ∑ jB₁ : { y : Fin n → Bool // y ≠ (fun _ => false) } → E_B0,
          c * ∏ y : { y : Fin n → Bool // y ≠ x },
            ((atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y)) *
              star ((atk.bobState y.1).ofLp (jA₁ (eSub y), jB₁ (eSub y))))) = c := fun c => by
    simp_rw [← Finset.mul_sum]
    rw [hsum1, mul_one]
  dsimp only [routingEntrySum]
  refine Finset.sum_congr rfl fun jA _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun jB _ => hmul2 _

/-- The final tripartite state in `eprRoutingAcceptProb` equals the final tripartite state of
`toParallelQCG2Strategy`. -/
theorem eprRouting_state_eq_toParallelQCG2 {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) (x : Fin n → Bool) :
    ((KrausChannel.id (Fin n → Bool)).tensor (routingChannel atk x)).apply
        (pureState (parallelBellState n)) =
      (applyParallelChannels ((toParallelQCG2Strategy atk).aliceChannel x)
        ((toParallelQCG2Strategy atk).bobChannel x)).apply (toParallelQCG2Strategy atk).rho := by
  ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
  rw [eprRouting_lhs_entry, eprRouting_rhs_entry]

/-- Equality of acceptance probabilities between EPR-purified routing and the induced
`ParallelQCG2Strategy`. -/
theorem eprRoutingAcceptProb_eq_parallelQCG2WinProb {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) :
    eprRoutingAcceptProb atk = parallelQCG2WinProb (toParallelQCG2Strategy atk) := by
  rw [eprRoutingAcceptProb, parallelQCG2WinProb_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eprRouting_state_eq_toParallelQCG2]

/-- **Proposition 7 (`\label{thm:routing_n_parallel}`, `main.tex:370-373`)**:
in the No-PE model, the `n`-parallel EPR-purified routing QPV protocol is
`(1 / 2 + 1 / (2 * √2)) ^ n`-sound. -/
theorem eprRouting_parallel_sound {n : ℕ}
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack n E_A E_B M_BA E_B0 J_0 J_A J_B) :
    eprRoutingAcceptProb atk ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  rw [eprRoutingAcceptProb_eq_parallelQCG2WinProb]
  exact parallelQCG2_winProb_le (toParallelQCG2Strategy atk)

/-- Bundled Definition-5 form of Proposition 7. -/
theorem isAlphaSound_eprRouting_parallel (n : ℕ) :
    IsAlphaSound (fun m : RoutingNoPEModel n => eprRoutingAcceptProb m.attack)
      ((1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n) :=
  fun m => eprRouting_parallel_sound m.attack

end Papers.arxiv_2410_22157
