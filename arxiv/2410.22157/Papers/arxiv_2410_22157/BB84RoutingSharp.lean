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

public import Papers.arxiv_2410_22157.SingleRoundRouting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Routing Attacks, BB84 vs. EPR Discrepancy, and Sharp BB84 No-PE Soundness

Formalizes:

1. **Proposition 6 optimality (`\label{thm:routing_3/4}`, `main.tex:368`)**: the authors' explicit
   teleportation attack (`teleportationRoutingAttack`) attains acceptance probability exactly `3/4`
   on the 1-round EPR-purified routing protocol (`eprRoutingAcceptProb_teleportationAttack`).
2. **BB84 vs. EPR-purified discrepancy (`main.tex:318-322, 366, 605`)**:
   - `bb84RoutingAcceptProb_teleportationAttack`: the same teleportation attack achieves `5/6 > 3/4`
     on the literal 1-round BB84 prepare-and-measure routing protocol.
   - `bb84_ne_epr_routing`: refutes `Pr[Game 1 = Accept] = Pr[Game 2 = Accept]`.
   - `bb84Routing_not_three_fourths_sound`: refutes `3/4`-soundness of literal BB84 routing.
3. **Sharp No-PE soundness of literal 1-round BB84 routing**:
   - `bb84Routing_single_sound` (`isAlphaSound_bb84Routing_single`): every No-PE attack on 1-round
     literal BB84 routing has acceptance probability at most `1 / 2 + 1 / (2 * √2)`.
   - `bb84RoutingAcceptProb_phaseCovariantAttack`: exact optimality achieved by the 2-Kraus
     phase-covariant cloner (`phaseCovariantRoutingAttack`).
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-- Kraus operator simplification for a 1-round splitting-only attack given by `K` over arbitrary
subsingleton ancilla spaces (`Unit`, `Fin 1`, etc.). -/
theorem routingChannel_kraus_of_splitting {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    [Subsingleton E_A] [Subsingleton E_B] [Subsingleton M_BA] [Subsingleton E_B0]
    (eA : E_A) (eB : E_B) (mBA : M_BA) (eB0 : E_B0)
    (K : J_0 → Matrix (Bool × Bool) Bool ℂ)
    (atk : RoutingNoPEAttack 1 E_A E_B M_BA E_B0 J_0 J_A J_B)
    (hsplit : ∀ j ab q, atk.aliceSplit.kraus j ab q = K j (ab.1.1 0, ab.2.1 0) (q 0))
    (hbob : ∀ x, atk.bobState x = ket (mBA, eB0))
    (hA : ∀ x j a a', (atk.alicePost x).kraus j a a' = if a = a'.1.1 then 1 else 0)
    (hB : ∀ x j b b', (atk.bobPost x).kraus j b b' = if b = b'.1.1 then 1 else 0)
    (x : Fin 1 → Bool) (jA : J_A) (jB : J_B) (j : J_0) (a b q : Fin 1 → Bool) :
    (routingChannel atk x).kraus ((jA, jB), (), (), j) (a, b) q =
      K j (a 0, b 0) (q 0) := by
  rw [routingChannel_kraus]
  simp only [hA, hB, hbob, hsplit, ket_apply]
  rw [Finset.sum_eq_single (a, eA)]
  · rw [Finset.sum_eq_single mBA]
    · rw [Finset.sum_eq_single (b, eB)]
      · rw [Finset.sum_eq_single eB0]
        · simp
        · intro e _ he; exact absurd (Subsingleton.elim e eB0) he
        · simp
      · intro be _ hbe
        have hne : b ≠ be.1 := fun h => hbe (Prod.ext h.symm (Subsingleton.elim _ _))
        exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · simp
    · intro m _ hm; exact absurd (Subsingleton.elim m mBA) hm
    · simp
  · intro ae _ hae
    have hne : a ≠ ae.1 := fun h => hae (Prod.ext h.symm (Subsingleton.elim _ _))
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hne]
  · simp

/-- Choi state entry formula for a 1-round splitting-only attack given by `K`. -/
theorem eprState_of_splitting {J_0 : Type*} [Fintype J_0]
    (K : J_0 → Matrix (Bool × Bool) Bool ℂ)
    (atk : RoutingNoPEAttack 1 Unit Unit Unit Unit J_0 Unit Unit)
    (hsplit : ∀ j ab q, atk.aliceSplit.kraus j ab q = K j (ab.1.1 0, ab.2.1 0) (q 0))
    (hbob : ∀ x, atk.bobState x = ket ((), ()))
    (hA : ∀ x j a a', (atk.alicePost x).kraus j a a' = if a = a'.1.1 then 1 else 0)
    (hB : ∀ x j b b', (atk.bobPost x).kraus j b b' = if b = b'.1.1 then 1 else 0)
    (x r₁ a₁ b₁ r₂ a₂ b₂ : Fin 1 → Bool) :
    (((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk x)).apply
      (pureState (parallelBellState 1))) (r₁, a₁, b₁) (r₂, a₂, b₂) =
    ((1 / 2 : ℝ) : ℂ) * ∑ j : J_0,
      K j (a₁ 0, b₁ 0) (r₁ 0) * star (K j (a₂ 0, b₂ 0) (r₂ 0)) := by
  have hkraus := routingChannel_kraus_of_splitting () () () () K atk hsplit hbob hA hB
  rw [KrausChannel.apply_eq]
  simp only [KrausChannel.tensor_kraus, KrausChannel.id_kraus, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, pureState_apply,
    parallelBellState_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.prod_singleton]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single r₂]
  · rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₁]
        · simp only [↓reduceIte, one_mul, hkraus, bell_apply]
          have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
              ((1 / 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
            norm_cast
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          have hmul :
              K j (a₁ 0, b₁ 0) (r₁ 0) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                star (K j (a₂ 0, b₂ 0) (r₂ 0)) =
              ((1 / 2 : ℝ) : ℂ) *
                (K j (a₁ 0, b₁ 0) (r₁ 0) * star (K j (a₂ 0, b₂ 0) (r₂ 0))) := by
            rw [hsq2]; ring
          exact hmul
        · intro q _ hq
          have hne : r₁ 0 ≠ q 0 := fun h => hq (funext fun i => by fin_cases i; exact h.symm)
          simp [bell_apply, hne]
        · simp
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · simp
    · intro q _ hq
      have hne : r₂ 0 ≠ q 0 := fun h => hq (funext fun i => by fin_cases i; exact h.symm)
      simp [bell_apply, hne]
    · simp
  · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
  · simp

/-! ### Explicit teleportation attack (`main.tex:368`) and Proposition 6 optimality (`3/4`) -/

/-- Single-qubit Pauli operator `X^m Z^p` (`m, p : Bool`), used in the teleportation corrections
of `main.tex:368`. -/
def pauliXZ (m p : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    if a = xor b m then (if p && b then (-1 : ℂ) else 1) else 0

/-- The 4 Kraus operators `K_{m,p} : Bool → Bool × Bool` obtained by taking the 3-qubit state
`|φ₂⟩_{A₀ A B} = (1/√3)(|Φ⁺⟩_{A₀ A}|0⟩_B + |Φ⁺⟩_{A₀ B}|0⟩_A)` (`main.tex:368`), performing a Bell
measurement `(m, p) ∈ Bool × Bool` on `(Q, A₀)`, and applying `X^m Z^p ⊗ X^m Z^p` to `(A, B)`. -/
noncomputable def teleportationKraus (mp : Bool × Bool) : Matrix (Bool × Bool) Bool ℂ :=
  Matrix.of fun ab q =>
    ∑ a₀ : Bool, ∑ a_pre : Bool, ∑ b_pre : Bool,
      ((if a₀ = xor q mp.1 then
          ((if mp.2 && q then (-1 : ℂ) else 1) / (Real.sqrt 2 : ℝ))
        else 0) *
        (optimalCloningState 2).ofLp (a₀, fun i => if i = 0 then a_pre else b_pre) *
        pauliXZ mp.1 mp.2 ab.1 a_pre * pauliXZ mp.1 mp.2 ab.2 b_pre)

theorem teleportationKraus_explicit (mp : Bool × Bool) (a b q : Bool) :
    teleportationKraus mp (a, b) q =
      match mp.1, mp.2, a, b, q with
      | false, false, false, false, false => (2 / Real.sqrt 12 : ℝ)
      | false, false, false, true,  true  => (1 / Real.sqrt 12 : ℝ)
      | false, false, true,  false, true  => (1 / Real.sqrt 12 : ℝ)
      | false, true,  false, false, false => (2 / Real.sqrt 12 : ℝ)
      | false, true,  false, true,  true  => (1 / Real.sqrt 12 : ℝ)
      | false, true,  true,  false, true  => (1 / Real.sqrt 12 : ℝ)
      | true,  false, true,  false, false => (1 / Real.sqrt 12 : ℝ)
      | true,  false, false, true,  false => (1 / Real.sqrt 12 : ℝ)
      | true,  false, true,  true,  true  => (2 / Real.sqrt 12 : ℝ)
      | true,  true,  true,  false, false => -(1 / Real.sqrt 12 : ℝ)
      | true,  true,  false, true,  false => -(1 / Real.sqrt 12 : ℝ)
      | true,  true,  true,  true,  true  => -(2 / Real.sqrt 12 : ℝ)
      | _, _, _, _, _ => 0 := by
  have hsqrt12 : Real.sqrt 2 * Real.sqrt (2 * (2 + 1)) = Real.sqrt 12 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hinv1R : (1 : ℝ) / Real.sqrt 2 * (1 / Real.sqrt (2 * (2 + 1))) = 1 / Real.sqrt 12 := by
    rw [← mul_div_mul_comm, mul_one, hsqrt12]
  have hinv2R : (1 : ℝ) / Real.sqrt 2 * (2 / Real.sqrt (2 * (2 + 1))) = 2 / Real.sqrt 12 := by
    rw [← mul_div_mul_comm, one_mul, hsqrt12]
  have hinv1 : ((1 : ℂ) / (Real.sqrt 2 : ℝ)) * ((1 / Real.sqrt (2 * (2 + 1)) : ℝ) : ℂ) =
      ((1 / Real.sqrt 12 : ℝ) : ℂ) := by
    exact_mod_cast hinv1R
  have hinv2 : ((1 : ℂ) / (Real.sqrt 2 : ℝ)) * ((2 / Real.sqrt (2 * (2 + 1)) : ℝ) : ℂ) =
      ((2 / Real.sqrt 12 : ℝ) : ℂ) := by
    exact_mod_cast hinv2R
  have hinv1_neg : ((-1 : ℂ) / (Real.sqrt 2 : ℝ)) * ((1 / Real.sqrt (2 * (2 + 1)) : ℝ) : ℂ) =
      -((1 / Real.sqrt 12 : ℝ) : ℂ) := by
    rw [neg_div, neg_mul, hinv1]
  have hinv2_neg : ((-1 : ℂ) / (Real.sqrt 2 : ℝ)) * ((2 / Real.sqrt (2 * (2 + 1)) : ℝ) : ℂ) =
      -((2 / Real.sqrt 12 : ℝ) : ℂ) := by
    rw [neg_div, neg_mul, hinv2]
  have hex0 : ∃ x : Fin 2, (fun i : Fin 2 => if i = 0 then true else false) =
      Function.update (fun _ => false) x true := ⟨0, by funext i; fin_cases i <;> simp⟩
  have hex1 : ∃ x : Fin 2, (fun i : Fin 2 => if i = 0 then false else true) =
      Function.update (fun _ => false) x true := ⟨1, by funext i; fin_cases i <;> simp⟩
  have hnex00 : ¬∃ x : Fin 2, (fun _ : Fin 2 => false) =
      Function.update (fun _ => false) x true := by
    rintro ⟨x, hx⟩
    have := congrFun hx x; simp at this
  have hnex11 : ¬∃ x : Fin 2, (fun _ : Fin 2 => true) =
      Function.update (fun _ => false) x true := by
    rintro ⟨x, hx⟩
    fin_cases x
    · have := congrFun hx 1; simp at this
    · have := congrFun hx 0; simp at this
  have hff_eq : (fun i : Fin 2 => if i = 0 then false else false) = fun _ => false := by
    funext i; fin_cases i <;> rfl
  have htt_eq : (fun i : Fin 2 => if i = 0 then true else true) = fun _ => true := by
    funext i; fin_cases i <;> rfl
  have hft_ne : (fun i : Fin 2 => if i = 0 then false else true) ≠ fun _ => false := fun h =>
    Bool.noConfusion (congrFun h 1)
  have htf_ne : (fun i : Fin 2 => if i = 0 then true else false) ≠ fun _ => false := fun h =>
    Bool.noConfusion (congrFun h 0)
  have htt_ne : (fun _ : Fin 2 => true) ≠ fun _ => false := fun h =>
    Bool.noConfusion (congrFun h 0)
  rcases mp with ⟨m, p⟩
  simp only [teleportationKraus, Matrix.of_apply, Fintype.sum_bool, pauliXZ,
    optimalCloningState_apply]
  cases m <;> cases p <;> cases a <;> cases b <;> cases q <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, hff_eq, htt_eq, hex0, hex1, hnex00, hnex11, hft_ne, htf_ne, htt_ne,
      zero_mul, mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_neg, neg_zero, Nat.cast_ofNat,
      hinv1, hinv2, hinv1_neg, hinv2_neg]

/-- Kraus completeness of `teleportationKraus`. -/
theorem sum_teleportationKraus :
    ∑ j : Bool × Bool, (teleportationKraus j)ᴴ * teleportationKraus j = 1 := by
  ext q₁ q₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [teleportationKraus_explicit]
  have hsq12 : (Real.sqrt 12 : ℂ) ^ 2 = 12 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)
  have hne12 : (Real.sqrt 12 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 12)).ne'
  cases q₁ <;> cases q₂ <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero, zero_mul,
      mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal, star_neg]
  · push_cast; field_simp [hne12]; rw [hsq12]; norm_num
  · push_cast; field_simp [hne12]; rw [hsq12]; norm_num

/-- The explicit 1-round No-PE teleportation attack from `main.tex:368`. -/
noncomputable def teleportationRoutingAttack :
    RoutingNoPEAttack 1 Unit Unit Unit Unit (Bool × Bool) Unit Unit where
  aliceSplit :=
    { kraus := fun mp => Matrix.of fun ab q => teleportationKraus mp (ab.1.1 0, ab.2.1 0) (q 0)
      sum_conjTranspose_mul := by
        ext q₁ q₂
        have h := congrFun (congrFun sum_teleportationKraus (q₁ 0)) (q₂ 0)
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton] at h ⊢
        let e1 : (Fin 1 → Bool) ≃ Bool :=
          { toFun := fun f => f 0, invFun := fun b _ => b,
            left_inv := fun f => funext fun i => by fin_cases i; rfl,
            right_inv := fun _ => rfl }
        have hsum : ∀ m p : Bool,
            (∑ a : Fin 1 → Bool, ∑ b : Fin 1 → Bool,
              star (teleportationKraus (m, p) (a 0, b 0) (q₁ 0)) *
                teleportationKraus (m, p) (a 0, b 0) (q₂ 0)) =
            ∑ a : Bool, ∑ b : Bool,
              star (teleportationKraus (m, p) (a, b) (q₁ 0)) *
                teleportationKraus (m, p) (a, b) (q₂ 0) := fun m p =>
          Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ => rfl
        simp_rw [hsum]
        rw [h]
        have hiff : (q₁ = q₂) ↔ (q₁ 0 = q₂ 0) := by
          constructor
          · intro h; rw [h]
          · intro h; funext i; fin_cases i; exact h
        simp [hiff] }
  bobState _ := ket ((), ())
  norm_bobState _ := norm_ket _
  alicePost _ :=
    { kraus _ := Matrix.of fun a a' => if a = a'.1.1 then 1 else 0
      sum_conjTranspose_mul := by
        ext ⟨⟨a₁, _⟩, _⟩ ⟨⟨a₂, _⟩, _⟩
        simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
          Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a _ ha; simp [ha]
        · simp }
  bobPost _ :=
    { kraus _ := Matrix.of fun b b' => if b = b'.1.1 then 1 else 0
      sum_conjTranspose_mul := by
        ext ⟨⟨b₁, _⟩, _⟩ ⟨⟨b₂, _⟩, _⟩
        simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
          Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hb; simp [hb]
        · simp }

/-- Direct formula for `eprRoutingAcceptProb` of a 1-round splitting-only attack given by Kraus
operators `K j : Matrix (Bool × Bool) Bool ℂ`. -/
private theorem eprRoutingAcceptProb_of_kraus {J_0 : Type*} [Fintype J_0]
    (K : J_0 → Matrix (Bool × Bool) Bool ℂ)
    (atk : RoutingNoPEAttack 1 Unit Unit Unit Unit J_0 Unit Unit)
    (hsplit : ∀ j ab q, atk.aliceSplit.kraus j ab q = K j (ab.1.1 0, ab.2.1 0) (q 0))
    (hbob : ∀ x, atk.bobState x = ket ((), ()))
    (hA : ∀ x j a a', (atk.alicePost x).kraus j a a' = if a = a'.1.1 then 1 else 0)
    (hB : ∀ x j b b', (atk.bobPost x).kraus j b b' = if b = b'.1.1 then 1 else 0) :
    eprRoutingAcceptProb atk =
      (1 / 8 : ℝ) * ∑ j : J_0,
        ((∑ b : Bool, ‖K j (false, b) false + K j (true, b) true‖ ^ 2) +
         (∑ a : Bool, ‖K j (a, false) false + K j (a, true) true‖ ^ 2)) := by
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => funext fun i => by fin_cases i; rfl,
      right_inv := fun _ => rfl }
  have hchoi := eprState_of_splitting K atk hsplit hbob hA hB
  have htr_false :
      (parallelBellProj 1 (fun _ => false) *
        ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => false))).apply
          (pureState (parallelBellState 1))).trace.re =
      (1 / 4 : ℝ) * ∑ j : J_0, ∑ b : Bool, ‖K j (false, b) false + K j (true, b) true‖ ^ 2 := by
    have hc :
        (parallelBellProj 1 (fun _ => false) *
          ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => false))).apply
            (pureState (parallelBellState 1))).trace =
        ((1 / 4 : ℝ) : ℂ) * ∑ j : J_0, ∑ b : Bool,
          ((‖K j (false, b) false + K j (true, b) true‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        hchoi, parallelBellProj_apply, coordBellProj_apply, Fin.prod_univ_one, ↓reduceIte]
      have hre :
          (∑ r₁ : Fin 1 → Bool, ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
            ∑ r₂ : Fin 1 → Bool, ∑ a₂ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
              (if b₁ 0 = b₂ 0 then pureState Cslib.Quantum.bell (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) else 0) *
                (((1 / 2 : ℝ) : ℂ) * ∑ j : J_0,
                  K j (a₂ 0, b₂ 0) (r₂ 0) * star (K j (a₁ 0, b₁ 0) (r₁ 0)))) =
          ∑ r₁ : Bool, ∑ a₁ : Bool, ∑ b₁ : Bool, ∑ r₂ : Bool, ∑ a₂ : Bool, ∑ b₂ : Bool,
            (if b₁ = b₂ then pureState Cslib.Quantum.bell (r₁, a₁) (r₂, a₂) else 0) *
              (((1 / 2 : ℝ) : ℂ) * ∑ j : J_0, K j (a₂, b₂) r₂ * star (K j (a₁, b₁) r₁)) :=
        Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ =>
          Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ =>
            Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ => rfl
      rw [hre]
      have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
          ((1 / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      simp only [Fintype.sum_bool, pureState_apply, bell_apply, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, zero_mul, mul_zero, add_zero, zero_add, star_zero, hsq2]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [hsq, star_add]
      push_cast
      ring
    have hre := congrArg Complex.re hc
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum] at hre
    exact hre
  have htr_true :
      (parallelBellProj 1 (fun _ => true) *
        ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => true))).apply
          (pureState (parallelBellState 1))).trace.re =
      (1 / 4 : ℝ) * ∑ j : J_0, ∑ a : Bool, ‖K j (a, false) false + K j (a, true) true‖ ^ 2 := by
    have hc :
        (parallelBellProj 1 (fun _ => true) *
          ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => true))).apply
            (pureState (parallelBellState 1))).trace =
        ((1 / 4 : ℝ) : ℂ) * ∑ j : J_0, ∑ a : Bool,
          ((‖K j (a, false) false + K j (a, true) true‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        hchoi, parallelBellProj_apply, coordBellProj_apply, Fin.prod_univ_one,
        Bool.true_eq_false, ↓reduceIte]
      have hre :
          (∑ r₁ : Fin 1 → Bool, ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
            ∑ r₂ : Fin 1 → Bool, ∑ a₂ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
              (if a₁ 0 = a₂ 0 then pureState Cslib.Quantum.bell (r₁ 0, b₁ 0) (r₂ 0, b₂ 0) else 0) *
                (((1 / 2 : ℝ) : ℂ) * ∑ j : J_0,
                  K j (a₂ 0, b₂ 0) (r₂ 0) * star (K j (a₁ 0, b₁ 0) (r₁ 0)))) =
          ∑ r₁ : Bool, ∑ a₁ : Bool, ∑ b₁ : Bool, ∑ r₂ : Bool, ∑ a₂ : Bool, ∑ b₂ : Bool,
            (if a₁ = a₂ then pureState Cslib.Quantum.bell (r₁, b₁) (r₂, b₂) else 0) *
              (((1 / 2 : ℝ) : ℂ) * ∑ j : J_0, K j (a₂, b₂) r₂ * star (K j (a₁, b₁) r₁)) :=
        Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ =>
          Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ =>
            Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ => rfl
      rw [hre]
      have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
          ((1 / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      simp only [Fintype.sum_bool, pureState_apply, bell_apply, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, zero_mul, mul_zero, add_zero, zero_add, star_zero, hsq2]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [hsq, star_add]
      push_cast
      ring
    have hre := congrArg Complex.re hc
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum] at hre
    exact hre
  rw [eprRoutingAcceptProb_eq]
  have hsumX :
      (∑ x : Fin 1 → Bool,
        (parallelBellProj 1 x *
          ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk x)).apply
            (pureState (parallelBellState 1))).trace.re) =
      (parallelBellProj 1 (fun _ => false) *
        ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => false))).apply
          (pureState (parallelBellState 1))).trace.re +
      (parallelBellProj 1 (fun _ => true) *
        ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => true))).apply
          (pureState (parallelBellState 1))).trace.re := by
    rw [Fintype.sum_equiv e1 _ (fun b : Bool =>
      (parallelBellProj 1 (fun _ => b) *
        ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => b))).apply
          (pureState (parallelBellState 1))).trace.re) (fun x => by
        have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by fin_cases i; rfl
        simp only [e1, Equiv.coe_fn_mk, hx]),
      Fintype.sum_bool, add_comm]
  rw [hsumX, htr_false, htr_true, ← mul_add, ← Finset.sum_add_distrib]
  ring

/-- **Proposition 6 optimality (`\label{thm:routing_3/4}`, `main.tex:368`)**:
the authors' explicit teleportation attack achieves acceptance probability exactly `3/4` in the
1-round EPR-purified routing protocol. -/
theorem eprRoutingAcceptProb_teleportationAttack :
    eprRoutingAcceptProb teleportationRoutingAttack = 3 / 4 := by
  rw [eprRoutingAcceptProb_of_kraus teleportationKraus teleportationRoutingAttack
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [teleportationKraus_explicit, add_zero, zero_add, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), ← Complex.ofReal_add, ← Complex.ofReal_neg,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [hsq12]

/-! ### Disproof of `Game 1 = Game 2` and sharp No-PE soundness of literal BB84 routing -/

/-- The 4×4 Choi–Jamiołkowski BB84 verification operator
`M_BB84 = (1/2) ∑_{θ, b} |ϕ_{θ,b}⟩⟨ϕ_{θ,b}|_R ⊗ |ϕ_{θ,b}⟩⟨ϕ_{θ,b}|_C`. -/
noncomputable def bb84ChoiOp : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ∑ θ : Bool, ∑ b : Bool,
    pureState (bb84State θ b) ⊗ₖ pureState (bb84State θ b)

theorem bb84ChoiOp_apply (r₁ c₁ r₂ c₂ : Bool) :
    bb84ChoiOp (r₁, c₁) (r₂, c₂) =
      match r₁, c₁, r₂, c₂ with
      | false, false, false, false => (3 / 4 : ℝ)
      | false, false, true,  true  => (1 / 4 : ℝ)
      | false, true,  false, true  => (1 / 4 : ℝ)
      | false, true,  true,  false => (1 / 4 : ℝ)
      | true,  false, false, true  => (1 / 4 : ℝ)
      | true,  false, true,  false => (1 / 4 : ℝ)
      | true,  true,  false, false => (1 / 4 : ℝ)
      | true,  true,  true,  true  => (3 / 4 : ℝ)
      | _, _, _, _ => 0 := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← sq]
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [h2]
    norm_num
  simp only [bb84ChoiOp, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply,
    pureState_apply, smul_eq_mul]
  cases r₁ <;> cases c₁ <;> cases r₂ <;> cases c₂ <;>
    (simp only [Fintype.sum_bool, bb84State_apply, Complex.ofReal_inv]; norm_num [hsq2])

/-- **Exact Choi–Jamiołkowski operator for 1-round literal BB84 routing**:
`H_BB84 = (1/2) (M_BB84^{RA} ⊗ I_B + M_BB84^{RB} ⊗ I_A)`. -/
noncomputable def bb84RoutingChoiSumOp :
    Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℂ :=
  Matrix.of fun p q =>
    ((1 / 2 : ℝ) : ℂ) *
      (bb84ChoiOp (p.1, p.2.1) (q.1, q.2.1) * (if p.2.2 = q.2.2 then 1 else 0) +
       (if p.2.1 = q.2.1 then 1 else 0) * bb84ChoiOp (p.1, p.2.2) (q.1, q.2.2))

/-- Exact Choi formula for 1-round literal BB84 acceptance probability on a fixed channel `ch`. -/
private theorem bb84_choi_identity {J : Type*} [Fintype J]
    (ch : KrausChannel (Fin 1 → Bool) ((Fin 1 → Bool) × (Fin 1 → Bool)) J)
    (b_route : Bool) :
    (1 / 4 : ℝ) * ∑ θ : Bool, ∑ b : Bool,
      (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) (fun _ => b_route) *
        ch.apply (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re =
    (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
        if b_route = false then
          bb84ChoiOp (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)
        else
          (if p.2.1 0 = q.2.1 0 then 1 else 0) * bb84ChoiOp (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
      ((KrausChannel.id (Fin 1 → Bool)).tensor ch).apply
        (pureState (parallelBellState 1))).trace.re := by
  have hc :
      ((1 / 4 : ℝ) : ℂ) * ∑ θ : Bool, ∑ b : Bool,
        (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) (fun _ => b_route) *
          ch.apply (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace =
      (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          if b_route = false then
            bb84ChoiOp (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)
          else
            (if p.2.1 0 = q.2.1 0 then 1 else 0) * bb84ChoiOp (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
        ((KrausChannel.id (Fin 1 → Bool)).tensor ch).apply
          (pureState (parallelBellState 1))).trace := by
    have hbb_real : ∀ (θ b q : Bool), star ((bb84State θ b).ofLp q) = (bb84State θ b).ofLp q := by
      intro θ b q; cases θ <;> cases b <;> cases q <;>
        simp [bb84State_apply, Complex.conj_ofReal]
    have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hchoi_entry : ∀ (r₁ a₁ b₁ r₂ a₂ b₂ : Fin 1 → Bool),
        (((KrausChannel.id (Fin 1 → Bool)).tensor ch).apply
          (pureState (parallelBellState 1))) (r₁, a₁, b₁) (r₂, a₂, b₂) =
        ((1 / 2 : ℝ) : ℂ) * ∑ j : J,
          ch.kraus j (a₁, b₁) r₁ * star (ch.kraus j (a₂, b₂) r₂) := by
      intro r₁ a₁ b₁ r₂ a₂ b₂
      rw [KrausChannel.apply_eq]
      simp only [KrausChannel.tensor_kraus, KrausChannel.id_kraus, Matrix.sum_apply,
        Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
        pureState_apply, parallelBellState_apply, Fintype.sum_prod_type, Finset.univ_unique,
        Finset.sum_singleton, Finset.prod_singleton]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single r₂]
      · rw [Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single r₁]
            · simp only [↓reduceIte, one_mul, bell_apply]
              have hmul :
                  ch.kraus j (a₁, b₁) r₁ *
                    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                    star (ch.kraus j (a₂, b₂) r₂) =
                  ((1 / 2 : ℝ) : ℂ) *
                    (ch.kraus j (a₁, b₁) r₁ * star (ch.kraus j (a₂, b₂) r₂)) := by
                rw [hsq2]; ring
              exact hmul
            · intro q _ hq
              have hne : r₁ 0 ≠ q 0 := fun h => hq (funext fun i => by fin_cases i; exact h.symm)
              simp [bell_apply, hne]
            · simp
          · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
          · simp
        · intro q _ hq
          have hne : r₂ 0 ≠ q 0 := fun h => hq (funext fun i => by fin_cases i; exact h.symm)
          simp [bell_apply, hne]
        · simp
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · simp
    have hch : ∀ θ b : Bool,
        ch.apply (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b))) =
          ∑ j : J, ch.kraus j * pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)) *
            (ch.kraus j)ᴴ := fun _ _ => KrausChannel.apply_eq _ _
    simp_rw [hch]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
      conjTranspose_apply, bb84RoutingProj_apply, bb84TensorState_apply, pureState_apply,
      Fin.prod_univ_one]
    simp only [Matrix.of_apply, Fintype.sum_prod_type]
    have hRHS_expand :
        (∑ r₁ : Fin 1 → Bool, ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
         ∑ r₂ : Fin 1 → Bool, ∑ a₂ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
          (if b_route = false then
            bb84ChoiOp (r₁ 0, a₁ 0) (r₂ 0, a₂ 0) * (if b₁ 0 = b₂ 0 then 1 else 0)
          else
            (if a₁ 0 = a₂ 0 then 1 else 0) * bb84ChoiOp (r₁ 0, b₁ 0) (r₂ 0, b₂ 0)) *
          (((KrausChannel.id (Fin 1 → Bool)).tensor ch).apply
            (pureState (parallelBellState 1))) (r₂, a₂, b₂) (r₁, a₁, b₁)) =
        ∑ r₁ : Fin 1 → Bool, ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
        ∑ r₂ : Fin 1 → Bool, ∑ a₂ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
        ∑ θ : Bool, ∑ b : Bool, ∑ j : J,
          ((1 / 4 : ℝ) : ℂ) *
            ((bb84State θ b).ofLp (r₁ 0) * star ((bb84State θ b).ofLp (r₂ 0))) *
            (if b_route = false then
              (bb84State θ b).ofLp (a₁ 0) * star ((bb84State θ b).ofLp (a₂ 0)) *
                (if b₁ 0 = b₂ 0 then 1 else 0)
            else
              (if a₁ 0 = a₂ 0 then 1 else 0) *
                ((bb84State θ b).ofLp (b₁ 0) * star ((bb84State θ b).ofLp (b₂ 0)))) *
            (ch.kraus j (a₂, b₂) r₂ * star (ch.kraus j (a₁, b₁) r₁)) := by
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun a₁ _ =>
        Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun r₂ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [hchoi_entry]
      have hchoi_def : ∀ p q : Bool × Bool,
          bb84ChoiOp p q = ((1 / 2 : ℝ) : ℂ) * ∑ θ : Bool, ∑ b : Bool,
            ((bb84State θ b).ofLp p.1 * star ((bb84State θ b).ofLp q.1)) *
              ((bb84State θ b).ofLp p.2 * star ((bb84State θ b).ofLp q.2)) := fun p q => by
        simp only [bb84ChoiOp, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply,
          pureState_apply, smul_eq_mul]
      cases b_route
      · simp only [↓reduceIte, hchoi_def, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
      · simp only [Bool.true_eq_false, ↓reduceIte, hchoi_def, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hRHS_expand]
    let F (θ b : Bool) (r₁ a₁ b₁ r₂ a₂ b₂ : Fin 1 → Bool) (j : J) : ℂ :=
      ((1 / 4 : ℝ) : ℂ) *
        ((bb84State θ b).ofLp (r₁ 0) * star ((bb84State θ b).ofLp (r₂ 0))) *
        (if b_route = false then
          (bb84State θ b).ofLp (a₁ 0) * star ((bb84State θ b).ofLp (a₂ 0)) *
            (if b₁ 0 = b₂ 0 then 1 else 0)
        else
          (if a₁ 0 = a₂ 0 then 1 else 0) *
            ((bb84State θ b).ofLp (b₁ 0) * star ((bb84State θ b).ofLp (b₂ 0)))) *
        (ch.kraus j (a₂, b₂) r₂ * star (ch.kraus j (a₁, b₁) r₁))
    have hLHS_flat :
        ((1 / 4 : ℝ) : ℂ) *
          ∑ θ : Bool, ∑ b : Bool,
            ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
            ∑ a₂ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
              (if b_route = false then
                (bb84State θ b).ofLp (a₁ 0) * star ((bb84State θ b).ofLp (a₂ 0)) *
                  (if b₁ 0 = b₂ 0 then 1 else 0)
              else
                (if a₁ 0 = a₂ 0 then 1 else 0) *
                  ((bb84State θ b).ofLp (b₁ 0) * star ((bb84State θ b).ofLp (b₂ 0)))) *
              ∑ j : J,
                ∑ r₁ : Fin 1 → Bool,
                  (∑ r₂ : Fin 1 → Bool,
                    ch.kraus j (a₂, b₂) r₂ *
                      ((bb84State θ b).ofLp (r₂ 0) * star ((bb84State θ b).ofLp (r₁ 0)))) *
                  star (ch.kraus j (a₁, b₁) r₁) =
        ∑ θ : Bool, ∑ b : Bool,
        ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
        ∑ a₂ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
        ∑ j : J, ∑ r₁ : Fin 1 → Bool, ∑ r₂ : Fin 1 → Bool,
          F θ b r₁ a₁ b₁ r₂ a₂ b₂ j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r₁ _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      dsimp only [F]
      rw [hbb_real θ b (r₁ 0), hbb_real θ b (r₂ 0)]
      ring
    rw [hLHS_flat]
    -- Reorder `(θ, b, a₁, b₁, a₂, b₂, j, r₁, r₂)` to `(r₁, a₁, b₁, r₂, a₂, b₂, θ, b, j)`.
    have hj_swap : ∀ θ b a₁ b₁ a₂ b₂,
        (∑ j, ∑ r₁, ∑ r₂, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j) =
        ∑ r₁, ∑ r₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j := fun θ b a₁ b₁ a₂ b₂ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    trans (∑ θ, ∑ b, ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, ∑ r₁, ∑ r₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)
    · exact Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => hj_swap θ b a₁ b₁ a₂ b₂
    have hr2_swap : ∀ θ b a₁ b₁,
        (∑ a₂, ∑ b₂, ∑ r₁, ∑ r₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j) =
        ∑ r₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j := fun θ b a₁ b₁ => by
      have s1 : ∀ a₂, (∑ b₂, ∑ r₁, ∑ r₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j) =
          ∑ r₁, ∑ r₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j := fun a₂ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
      trans (∑ a₂, ∑ r₁, ∑ r₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)
      · exact Finset.sum_congr rfl fun a₂ _ => s1 a₂
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    trans (∑ θ, ∑ b, ∑ a₁, ∑ b₁, ∑ r₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)
    · exact Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => hr2_swap θ b a₁ b₁
    have hr1_swap : ∀ θ b,
        (∑ a₁, ∑ b₁, ∑ r₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j) =
        ∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j := fun θ b => by
      trans (∑ a₁, ∑ r₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)
      · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      · exact Finset.sum_comm
    trans (∑ θ, ∑ b, ∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)
    · exact Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun b _ => hr1_swap θ b
    have hpush : ∀ (G : (Fin 1 → Bool) → Bool → Bool → ℂ),
        (∑ θ, ∑ b, ∑ x, G x θ b) = ∑ x, ∑ θ, ∑ b, G x θ b := fun G => by
      trans (∑ θ, ∑ x, ∑ b, G x θ b)
      · exact Finset.sum_congr rfl fun θ _ => Finset.sum_comm
      · exact Finset.sum_comm
    have hb_out :
        (∑ θ, ∑ b, ∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j) =
        ∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ θ, ∑ b, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j := by
      rw [hpush (fun r₁ θ b => ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [hpush (fun a₁ θ b => ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [hpush (fun b₁ θ b => ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [hpush (fun r₂ θ b => ∑ a₂, ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [hpush (fun a₂ θ b => ∑ b₂, ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      exact hpush (fun b₂ θ b => ∑ j, F θ b r₁ a₁ b₁ r₂ a₂ b₂ j)
    exact hb_out
  have hre := congrArg Complex.re hc
  simpa [Complex.re_sum] using hre

/-- Direct evaluation of `bb84RoutingAcceptProb` for a 1-round splitting-only attack with Kraus
operators `K j : Matrix (Bool × Bool) Bool ℂ`. -/
private theorem bb84RoutingAcceptProb_of_kraus {J_0 : Type*} [Fintype J_0]
    (K : J_0 → Matrix (Bool × Bool) Bool ℂ)
    (atk : RoutingNoPEAttack 1 Unit Unit Unit Unit J_0 Unit Unit)
    (hsplit : ∀ j ab q, atk.aliceSplit.kraus j ab q = K j (ab.1.1 0, ab.2.1 0) (q 0))
    (hbob : ∀ x, atk.bobState x = ket ((), ()))
    (hA : ∀ x j a a', (atk.alicePost x).kraus j a a' = if a = a'.1.1 then 1 else 0)
    (hB : ∀ x j b b', (atk.bobPost x).kraus j b b' = if b = b'.1.1 then 1 else 0) :
    bb84RoutingAcceptProb atk =
      (1 / 2 : ℝ) * ∑ j : J_0,
        (bb84RoutingChoiSumOp *
          pureState (WithLp.toLp 2 fun rab : Bool × Bool × Bool => K j rab.2 rab.1)).trace.re := by
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => funext fun i => by fin_cases i; rfl,
      right_inv := fun _ => rfl }
  have hchoi_eq := eprState_of_splitting K atk hsplit hbob hA hB
  rw [bb84RoutingAcceptProb_eq]
  have hsplit_sum :
      (1 / (8 : ℝ) ^ 1) * ∑ x : Fin 1 → Bool, ∑ θ : Fin 1 → Bool, ∑ b : Fin 1 → Bool,
        (bb84RoutingProj 1 θ b x *
          (routingChannel atk x).apply (pureState (bb84TensorState 1 θ b))).trace.re =
      (1 / 2 : ℝ) *
        ((1 / 4 : ℝ) * ∑ θ : Bool, ∑ b : Bool,
          (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) (fun _ => false) *
            (routingChannel atk (fun _ => false)).apply
              (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re +
         (1 / 4 : ℝ) * ∑ θ : Bool, ∑ b : Bool,
          (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) (fun _ => true) *
            (routingChannel atk (fun _ => true)).apply
              (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re) := by
    have hre1 : ∀ x : Fin 1 → Bool,
        (∑ θ : Fin 1 → Bool, ∑ b : Fin 1 → Bool,
          (bb84RoutingProj 1 θ b x *
            (routingChannel atk x).apply (pureState (bb84TensorState 1 θ b))).trace.re) =
        ∑ θ : Bool, ∑ b : Bool,
          (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) x *
            (routingChannel atk x).apply
              (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re := fun x =>
      Fintype.sum_equiv e1 _ _ fun θ => Fintype.sum_equiv e1 _ _ fun b => by
        have hθ : (fun _ : Fin 1 => θ 0) = θ := funext fun i => by fin_cases i; rfl
        have hb : (fun _ : Fin 1 => b 0) = b := funext fun i => by fin_cases i; rfl
        simp only [e1, Equiv.coe_fn_mk, hθ, hb]
    simp_rw [hre1]
    rw [Fintype.sum_equiv e1 _ (fun xb : Bool => ∑ θ : Bool, ∑ b : Bool,
      (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) (fun _ => xb) *
        (routingChannel atk (fun _ => xb)).apply
          (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re) (fun x => by
        have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by fin_cases i; rfl
        simp only [e1, Equiv.coe_fn_mk, hx]),
      Fintype.sum_bool]
    ring
  rw [hsplit_sum, bb84_choi_identity, bb84_choi_identity]
  have hcombine :
      ((Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          bb84ChoiOp (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
        ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => false))).apply
          (pureState (parallelBellState 1))).trace +
       (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          (if p.2.1 0 = q.2.1 0 then 1 else 0) * bb84ChoiOp (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
        ((KrausChannel.id (Fin 1 → Bool)).tensor (routingChannel atk (fun _ => true))).apply
          (pureState (parallelBellState 1))).trace) =
      ∑ j : J_0, (bb84RoutingChoiSumOp *
        pureState (WithLp.toLp 2 fun rab : Bool × Bool × Bool => K j rab.2 rab.1)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hchoi_eq, Matrix.of_apply, bb84RoutingChoiSumOp, pureState_apply]
    have he : ∀ (f : (Bool × Bool × Bool) → (Bool × Bool × Bool) → ℂ),
        (∑ r₁ : Fin 1 → Bool, ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
         ∑ r₂ : Fin 1 → Bool, ∑ a₂ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
          f (r₁ 0, a₁ 0, b₁ 0) (r₂ 0, a₂ 0, b₂ 0)) =
        ∑ r₁ : Bool, ∑ a₁ : Bool, ∑ b₁ : Bool, ∑ r₂ : Bool, ∑ a₂ : Bool, ∑ b₂ : Bool,
          f (r₁, a₁, b₁) (r₂, a₂, b₂) := fun f =>
      Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ =>
        Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ =>
          Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ => rfl
    rw [he (fun p q => (bb84ChoiOp (p.1, p.2.1) (q.1, q.2.1) * (if p.2.2 = q.2.2 then 1 else 0)) *
          (((1 / 2 : ℝ) : ℂ) * ∑ j : J_0, K j (q.2.1, q.2.2) q.1 * star (K j (p.2.1, p.2.2) p.1))),
        he (fun p q => ((if p.2.1 = q.2.1 then 1 else 0) * bb84ChoiOp (p.1, p.2.2) (q.1, q.2.2)) *
          (((1 / 2 : ℝ) : ℂ) * ∑ j : J_0, K j (q.2.1, q.2.2) q.1 * star (K j (p.2.1, p.2.2) p.1)))]
    simp_rw [← Finset.sum_add_distrib]
    let g (r₁ a₁ b₁ r₂ a₂ b₂ : Bool) (j : J_0) : ℂ :=
      ((1 / 2 : ℝ) : ℂ) *
        (bb84ChoiOp (r₁, a₁) (r₂, a₂) * (if b₁ = b₂ then 1 else 0) +
         (if a₁ = a₂ then 1 else 0) * bb84ChoiOp (r₁, b₁) (r₂, b₂)) *
        (K j (a₂, b₂) r₂ * star (K j (a₁, b₁) r₁))
    have hterm : ∀ r₁ a₁ b₁ r₂ a₂ b₂,
        (bb84ChoiOp (r₁, a₁) (r₂, a₂) * (if b₁ = b₂ then 1 else 0) *
          (((1 / 2 : ℝ) : ℂ) * ∑ j : J_0, K j (a₂, b₂) r₂ * star (K j (a₁, b₁) r₁)) +
         (if a₁ = a₂ then 1 else 0) * bb84ChoiOp (r₁, b₁) (r₂, b₂) *
          (((1 / 2 : ℝ) : ℂ) * ∑ j : J_0, K j (a₂, b₂) r₂ * star (K j (a₁, b₁) r₁))) =
        ∑ j : J_0, g r₁ a₁ b₁ r₂ a₂ b₂ j := by
      intro r₁ a₁ b₁ r₂ a₂ b₂
      rw [← add_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [g]; ring
    trans (∑ r₁, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j : J_0, g r₁ a₁ b₁ r₂ a₂ b₂ j)
    · exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun a₁ _ =>
        Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun r₂ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ =>
          hterm r₁ a₁ b₁ r₂ a₂ b₂
    have h6 : ∀ r₁ a₁ b₁ r₂ a₂,
        (∑ b₂, ∑ j, g r₁ a₁ b₁ r₂ a₂ b₂ j) = ∑ j, ∑ b₂, g r₁ a₁ b₁ r₂ a₂ b₂ j :=
      fun _ _ _ _ _ => Finset.sum_comm
    have h5 : ∀ r₁ a₁ b₁ r₂,
        (∑ a₂, ∑ b₂, ∑ j, g r₁ a₁ b₁ r₂ a₂ b₂ j) = ∑ j, ∑ a₂, ∑ b₂, g r₁ a₁ b₁ r₂ a₂ b₂ j :=
      fun r₁ a₁ b₁ r₂ => (Finset.sum_congr rfl fun a₂ _ => h6 r₁ a₁ b₁ r₂ a₂).trans Finset.sum_comm
    have h4 : ∀ r₁ a₁ b₁,
        (∑ r₂, ∑ a₂, ∑ b₂, ∑ j, g r₁ a₁ b₁ r₂ a₂ b₂ j) =
        ∑ j, ∑ r₂, ∑ a₂, ∑ b₂, g r₁ a₁ b₁ r₂ a₂ b₂ j :=
      fun r₁ a₁ b₁ => (Finset.sum_congr rfl fun r₂ _ => h5 r₁ a₁ b₁ r₂).trans Finset.sum_comm
    have h3 : ∀ r₁ a₁,
        (∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, g r₁ a₁ b₁ r₂ a₂ b₂ j) =
        ∑ j, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, g r₁ a₁ b₁ r₂ a₂ b₂ j :=
      fun r₁ a₁ => (Finset.sum_congr rfl fun b₁ _ => h4 r₁ a₁ b₁).trans Finset.sum_comm
    have h2 : ∀ r₁,
        (∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, ∑ j, g r₁ a₁ b₁ r₂ a₂ b₂ j) =
        ∑ j, ∑ a₁, ∑ b₁, ∑ r₂, ∑ a₂, ∑ b₂, g r₁ a₁ b₁ r₂ a₂ b₂ j :=
      fun r₁ => (Finset.sum_congr rfl fun a₁ _ => h3 r₁ a₁).trans Finset.sum_comm
    exact (Finset.sum_congr rfl fun r₁ _ => h2 r₁).trans Finset.sum_comm
  have hre := congrArg Complex.re hcombine
  simp only [Complex.add_re, Complex.re_sum, ↓reduceIte, Bool.true_eq_false] at hre ⊢
  rw [hre]

/-- **Disproof witness (`main.tex:318-322, 366, 368, 605`)**:
the authors' own teleportation attack from `main.tex:368` achieves acceptance probability `5 / 6`
(strictly greater than `3 / 4`) on the literal 1-round BB84 routing protocol. -/
theorem bb84RoutingAcceptProb_teleportationAttack :
    bb84RoutingAcceptProb teleportationRoutingAttack = 5 / 6 := by
  rw [bb84RoutingAcceptProb_of_kraus teleportationKraus teleportationRoutingAttack
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)]
  have hsq12 : (Real.sqrt 12 : ℂ) ^ 2 = 12 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)
  have hne12 : (Real.sqrt 12 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 12)).ne'
  have heval : ∀ mp : Bool × Bool,
      (bb84RoutingChoiSumOp *
        pureState (WithLp.toLp 2 fun rab : Bool × Bool × Bool =>
          teleportationKraus mp rab.2 rab.1)).trace.re = 5 / 12 := by
    rintro ⟨m, p⟩
    have hc :
        (bb84RoutingChoiSumOp *
          pureState (WithLp.toLp 2 fun rab : Bool × Bool × Bool =>
            teleportationKraus (m, p) rab.2 rab.1)).trace = ((5 / 12 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, bb84RoutingChoiSumOp, Matrix.of_apply, bb84ChoiOp_apply,
        pureState_apply, teleportationKraus_explicit]
      cases m <;> cases p <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero, zero_mul,
          mul_zero, add_zero, zero_add, mul_one, one_mul, Complex.star_def,
          Complex.conj_ofReal, star_neg, neg_mul, mul_neg, neg_neg] <;>
        (push_cast; field_simp [hne12]; rw [hsq12]; norm_num)
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re] at hre
    exact hre
  simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul]
  norm_num

/-- **Refutation of `Game 1 = Game 2` (`main.tex:366, 605`)**:
the literal BB84 prepare-and-measure routing protocol (`main.tex:318-322`) and the EPR-purified
Bell-measurement routing protocol (`main.tex:366, 605`) do NOT have the same acceptance
probability: on the authors' own `main.tex:368` teleportation attack, they yield `5/6` vs `3/4`. -/
theorem bb84_ne_epr_routing :
    bb84RoutingAcceptProb teleportationRoutingAttack ≠
      eprRoutingAcceptProb teleportationRoutingAttack := by
  rw [bb84RoutingAcceptProb_teleportationAttack, eprRoutingAcceptProb_teleportationAttack]
  norm_num

/-- **Refutation of `3/4`-soundness for literal BB84 routing (`main.tex:318-322, 364`)**:
in the No-PE model, the literal BB84 prepare-and-measure routing protocol is NOT `3/4`-sound
(the authors' `main.tex:368` attack already achieves `5/6 > 3/4`). -/
theorem bb84Routing_not_three_fourths_sound :
    ¬ IsAlphaSound (fun m : RoutingNoPEModel 1 => bb84RoutingAcceptProb m.attack) (3 / 4) := by
  intro hsound
  let e4 : Fin 4 ≃ Bool × Bool :=
    { toFun := fun i => match i with
        | ⟨0, _⟩ => (false, false) | ⟨1, _⟩ => (false, true)
        | ⟨2, _⟩ => (true, false)  | ⟨3, _⟩ => (true, true)
      invFun := fun mp => match mp with
        | (false, false) => 0 | (false, true) => 1
        | (true, false)  => 2 | (true, true)  => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨m, p⟩ => by cases m <;> cases p <;> rfl }
  let atkFin : RoutingNoPEAttack 1 (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 4) (Fin 1) (Fin 1) :=
    { aliceSplit :=
        { kraus := fun j => Matrix.of fun ab q =>
            teleportationKraus (e4 j) (ab.1.1 0, ab.2.1 0) (q 0)
          sum_conjTranspose_mul := by
            ext q₁ q₂
            have h := congrFun (congrFun
              teleportationRoutingAttack.aliceSplit.sum_conjTranspose_mul q₁) q₂
            simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
              Matrix.one_apply, teleportationRoutingAttack] at h ⊢
            rw [Fintype.sum_equiv e4 _ (fun mp =>
              ∑ x : ((Fin 1 → Bool) × Unit) × ((Fin 1 → Bool) × Unit),
                star (teleportationKraus mp (x.1.1 0, x.2.1 0) (q₁ 0)) *
                  teleportationKraus mp (x.1.1 0, x.2.1 0) (q₂ 0))]
            · exact h
            · intro j
              let eU : Fin 1 ≃ Unit :=
                { toFun := fun _ => (), invFun := fun _ => 0,
                  left_inv := fun i => Subsingleton.elim _ _, right_inv := fun _ => rfl }
              let eS : (((Fin 1 → Bool) × Fin 1) × ((Fin 1 → Bool) × Fin 1)) ≃
                  (((Fin 1 → Bool) × Unit) × ((Fin 1 → Bool) × Unit)) :=
                Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) eU)
                  (Equiv.prodCongr (Equiv.refl _) eU)
              exact Fintype.sum_equiv eS _ _ fun _ => rfl }
      bobState := fun _ => ket ((0 : Fin 1), (0 : Fin 1))
      norm_bobState := fun _ => norm_ket _
      alicePost := fun _ =>
        { kraus := fun _ => Matrix.of fun a a' => if a = a'.1.1 then 1 else 0
          sum_conjTranspose_mul := by
            ext ⟨⟨a₁, e₁⟩, m₁⟩ ⟨⟨a₂, e₂⟩, m₂⟩
            have he : e₁ = e₂ := Subsingleton.elim _ _
            have hm : m₁ = m₂ := Subsingleton.elim _ _
            subst he; subst hm
            simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply,
              conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
            rw [Finset.sum_eq_single a₁]
            · simp
            · intro a _ ha; simp [ha]
            · simp }
      bobPost := fun _ =>
        { kraus := fun _ => Matrix.of fun b b' => if b = b'.1.1 then 1 else 0
          sum_conjTranspose_mul := by
            ext ⟨⟨b₁, e₁⟩, m₁⟩ ⟨⟨b₂, e₂⟩, m₂⟩
            have he : e₁ = e₂ := Subsingleton.elim _ _
            have hm : m₁ = m₂ := Subsingleton.elim _ _
            subst he; subst hm
            simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply,
              conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
            rw [Finset.sum_eq_single b₁]
            · simp
            · intro b _ hb; simp [hb]
            · simp } }
  have hsame : bb84RoutingAcceptProb atkFin = bb84RoutingAcceptProb teleportationRoutingAttack := by
    rw [bb84RoutingAcceptProb_eq, bb84RoutingAcceptProb_eq]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun θ _ =>
      Finset.sum_congr rfl fun b _ => ?_
    congr 3
    ext p q
    rw [KrausChannel.apply_eq, KrausChannel.apply_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Finset.univ_unique, Finset.sum_singleton]
    have hdef : (default : Unit) = () := rfl
    trans (∑ mp : Bool × Bool, ∑ j : Fin 1 → Bool,
        (∑ j_1 : Fin 1 → Bool,
          (routingChannel teleportationRoutingAttack x).kraus
            ((default, default), default, default, mp) p j_1 *
          pureState (bb84TensorState 1 θ b) j_1 j) *
        star ((routingChannel teleportationRoutingAttack x).kraus
          ((default, default), default, default, mp) q j))
    · refine Fintype.sum_equiv e4 _ _ fun j => ?_
      have hk : ∀ (ab : (Fin 1 → Bool) × (Fin 1 → Bool)) (r : Fin 1 → Bool),
          (routingChannel atkFin x).kraus ((default, default), (), (), j) ab r =
            (routingChannel teleportationRoutingAttack x).kraus
              (((), ()), (), (), e4 j) ab r := fun ⟨a, b'⟩ r => by
        have h0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
        rw [h0,
          routingChannel_kraus_of_splitting (0 : Fin 1) 0 0 0 (fun k => teleportationKraus (e4 k))
            atkFin (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl),
          routingChannel_kraus_of_splitting () () () () teleportationKraus
            teleportationRoutingAttack (fun _ _ _ => rfl) (fun _ => rfl)
            (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)]
      simp only [hdef]
      simp_rw [hk]
    · exact Fintype.sum_prod_type _
  have hle := (isAlphaSound_iff.mp hsound) ⟨1, 1, 1, 1, 4, 1, 1, atkFin⟩
  dsimp only at hle
  rw [hsame, bb84RoutingAcceptProb_teleportationAttack] at hle
  norm_num at hle

/-- **Exact spectral upper bound for the 8×8 BB84 routing operator**:
`‖bb84RoutingChoiSumOp‖ ≤ 1 / 2 + 1 / (2 * √2)` via an explicit sum-of-squares decomposition. -/
theorem l2_opNorm_bb84RoutingChoiSumOp_le :
    ‖bb84RoutingChoiSumOp‖ ≤ 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  have hpos : bb84RoutingChoiSumOp.PosSemidef := by
    have hMpos : bb84ChoiOp.PosSemidef := by
      have hsum : (∑ θ : Bool, ∑ b : Bool,
          pureState (bb84State θ b) ⊗ₖ pureState (bb84State θ b)).PosSemidef :=
        Matrix.posSemidef_sum _ fun θ _ => Matrix.posSemidef_sum _ fun b _ =>
          (posSemidef_pureState _).kronecker (posSemidef_pureState _)
      have hsmul : ((1 / 2 : ℝ) : ℂ) • (∑ θ : Bool, ∑ b : Bool,
          pureState (bb84State θ b) ⊗ₖ pureState (bb84State θ b)) = bb84ChoiOp := rfl
      rw [← hsmul]
      exact hsum.smul (by rw [Complex.le_def]; norm_num)
    let eRA : (Bool × Bool × Bool) ≃ ((Bool × Bool) × Bool) :=
      { toFun := fun p => ((p.1, p.2.1), p.2.2)
        invFun := fun q => (q.1.1, q.1.2, q.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eRB : (Bool × Bool × Bool) ≃ ((Bool × Bool) × Bool) :=
      { toFun := fun p => ((p.1, p.2.2), p.2.1)
        invFun := fun q => (q.1.1, q.2, q.1.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hdecomp : bb84RoutingChoiSumOp =
        ((1 / 2 : ℝ) : ℂ) •
          (Matrix.reindex eRA.symm eRA.symm (bb84ChoiOp ⊗ₖ (1 : Matrix Bool Bool ℂ)) +
           Matrix.reindex eRB.symm eRB.symm (bb84ChoiOp ⊗ₖ (1 : Matrix Bool Bool ℂ))) := by
      ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
      simp only [bb84RoutingChoiSumOp, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eRA, eRB, Equiv.coe_fn_mk,
        kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
      ring
    rw [hdecomp]
    exact (((hMpos.kronecker Matrix.PosSemidef.one).submatrix _).add
      ((hMpos.kronecker Matrix.PosSemidef.one).submatrix _)).smul
      (by rw [Complex.le_def]; norm_num)
  refine l2_opNorm_le_of_forall_re_inner_le hpos (by positivity) fun ψ => ?_
  have hblock : ∀ w z u v : ℂ,
      (3 / 4 : ℝ) * ‖w‖ ^ 2 + (1 / 4 : ℝ) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        (1 / 2 : ℝ) * ‖v‖ ^ 2 +
        (1 / 4 : ℝ) * ((star w + star z) * (u + v)).re ≤
      (1 / 2 + 1 / (2 * Real.sqrt 2)) * (‖w‖ ^ 2 + ‖z‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    intro w z u v
    set s : ℝ := Real.sqrt 2
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_gt1 : 1 < s := by nlinarith
    have hnorm_sq : ∀ x : ℂ, ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := fun x => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1 : 0 ≤ ((s + 1) / 4) * ‖((s - 1 : ℝ) : ℂ) * w - ((1 / 2 : ℝ) : ℂ) * (u + v)‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have h2 : 0 ≤ ((s - 1) / 4) * ‖((s + 1 : ℝ) : ℂ) * z - ((1 / 2 : ℝ) : ℂ) * (u + v)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (s / 8) * ‖u - v‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    simp only [hnorm_sq] at h1 h2 h3 ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero] at h1 h2 h3 ⊢
    have hinv : 1 / (2 * s) = s / 4 := by field_simp; linarith
    have hs3 : s ^ 3 = 2 * s := by nlinarith
    rw [hinv]
    have hident :
        (1 / 2 + s / 4) *
            (w.re ^ 2 + w.im ^ 2 + (z.re ^ 2 + z.im ^ 2) + (u.re ^ 2 + u.im ^ 2) +
              (v.re ^ 2 + v.im ^ 2)) -
          (3 / 4 * (w.re ^ 2 + w.im ^ 2) + 1 / 4 * (z.re ^ 2 + z.im ^ 2) +
            1 / 2 * (u.re ^ 2 + u.im ^ 2) + 1 / 2 * (v.re ^ 2 + v.im ^ 2) +
            1 / 4 * ((w.re + z.re) * (u.re + v.re) - (-w.im + -z.im) * (u.im + v.im))) =
        (s + 1) / 4 * (((s - 1) * w.re - 1 / 2 * (u.re + v.re)) ^ 2 +
            ((s - 1) * w.im - 1 / 2 * (u.im + v.im)) ^ 2) +
          (s - 1) / 4 * (((s + 1) * z.re - 1 / 2 * (u.re + v.re)) ^ 2 +
            ((s + 1) * z.im - 1 / 2 * (u.im + v.im)) ^ 2) +
          s / 8 * ((u.re - v.re) ^ 2 + (u.im - v.im) ^ 2) := by
      ring_nf
      rw [hs3, hs_sq]
      ring
    linarith [h1, h2, h3, hident]
  have hquad :
      (inner ℂ ψ (bb84RoutingChoiSumOp.toEuclideanLin ψ)).re =
      ((3 / 4 : ℝ) * ‖ψ.ofLp (false, false, false)‖ ^ 2 +
        (1 / 4 : ℝ) * ‖ψ.ofLp (false, true, true)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖ψ.ofLp (true, false, true)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖ψ.ofLp (true, true, false)‖ ^ 2 +
        (1 / 4 : ℝ) * ((star (ψ.ofLp (false, false, false)) +
          star (ψ.ofLp (false, true, true))) *
          (ψ.ofLp (true, false, true) + ψ.ofLp (true, true, false))).re) +
      ((3 / 4 : ℝ) * ‖ψ.ofLp (true, true, true)‖ ^ 2 +
        (1 / 4 : ℝ) * ‖ψ.ofLp (true, false, false)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖ψ.ofLp (false, false, true)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖ψ.ofLp (false, true, false)‖ ^ 2 +
        (1 / 4 : ℝ) * ((star (ψ.ofLp (true, true, true)) +
          star (ψ.ofLp (true, false, false))) *
          (ψ.ofLp (false, false, true) + ψ.ofLp (false, true, false))).re) := by
    rw [← trace_mul_pureState]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, bb84RoutingChoiSumOp, Matrix.of_apply, bb84ChoiOp_apply, pureState_apply,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul]
    have hnorm_sq : ∀ x : ℂ, ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := fun x => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [hnorm_sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      zero_mul, sub_zero, add_zero]
    ring
  rw [hquad, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hb1 := hblock (ψ.ofLp (false, false, false)) (ψ.ofLp (false, true, true))
    (ψ.ofLp (true, false, true)) (ψ.ofLp (true, true, false))
  have hb2 := hblock (ψ.ofLp (true, true, true)) (ψ.ofLp (true, false, false))
    (ψ.ofLp (false, false, true)) (ψ.ofLp (false, true, false))
  linarith

/-- **Sharp No-PE soundness of literal 1-round BB84 routing (`main.tex:318-322`)**:
every No-PE attack on the literal 1-round BB84 prepare-and-measure routing protocol is accepted
with probability at most `1 / 2 + 1 / (2 * √2)` (tight, strictly larger than `3 / 4`). -/
theorem bb84Routing_single_sound
    {E_A E_B M_BA E_B0 J_0 J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype M_BA] [Fintype E_B0]
    [Fintype J_0] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] [DecidableEq M_BA] [DecidableEq E_B0]
    (atk : RoutingNoPEAttack 1 E_A E_B M_BA E_B0 J_0 J_A J_B) :
    bb84RoutingAcceptProb atk ≤ 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => funext fun i => by fin_cases i; rfl,
      right_inv := fun _ => rfl }
  rw [bb84RoutingAcceptProb_eq]
  have hsplit_sum :
      (1 / (8 : ℝ) ^ 1) * ∑ x : Fin 1 → Bool, ∑ θ : Fin 1 → Bool, ∑ b : Fin 1 → Bool,
        (bb84RoutingProj 1 θ b x *
          (routingChannel atk x).apply (pureState (bb84TensorState 1 θ b))).trace.re =
      (1 / 2 : ℝ) *
        ((1 / 4 : ℝ) * ∑ θ : Bool, ∑ b : Bool,
          (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) (fun _ => false) *
            (routingChannel atk (fun _ => false)).apply
              (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re +
         (1 / 4 : ℝ) * ∑ θ : Bool, ∑ b : Bool,
          (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) (fun _ => true) *
            (routingChannel atk (fun _ => true)).apply
              (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re) := by
    have hre1 : ∀ x : Fin 1 → Bool,
        (∑ θ : Fin 1 → Bool, ∑ b : Fin 1 → Bool,
          (bb84RoutingProj 1 θ b x *
            (routingChannel atk x).apply (pureState (bb84TensorState 1 θ b))).trace.re) =
        ∑ θ : Bool, ∑ b : Bool,
          (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) x *
            (routingChannel atk x).apply
              (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re := fun x =>
      Fintype.sum_equiv e1 _ _ fun θ => Fintype.sum_equiv e1 _ _ fun b => by
        have hθ : (fun _ : Fin 1 => θ 0) = θ := funext fun i => by fin_cases i; rfl
        have hb : (fun _ : Fin 1 => b 0) = b := funext fun i => by fin_cases i; rfl
        simp only [e1, Equiv.coe_fn_mk, hθ, hb]
    simp_rw [hre1]
    rw [Fintype.sum_equiv e1 _ (fun xb : Bool => ∑ θ : Bool, ∑ b : Bool,
      (bb84RoutingProj 1 (fun _ => θ) (fun _ => b) (fun _ => xb) *
        (routingChannel atk (fun _ => xb)).apply
          (pureState (bb84TensorState 1 (fun _ => θ) (fun _ => b)))).trace.re) (fun x => by
        have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by fin_cases i; rfl
        simp only [e1, Equiv.coe_fn_mk, hx]),
      Fintype.sum_bool]
    ring
  rw [hsplit_sum, bb84_choi_identity, bb84_choi_identity]
  simp only [↓reduceIte, Bool.true_eq_false]
  rw [eprRouting_state_eq_toParallelQCG2 atk (fun _ => false),
    eprRouting_state_eq_toParallelQCG2 atk (fun _ => true)]
  let S := toParallelQCG2Strategy atk
  let chA := S.aliceChannel (fun _ => false)
  let chB := S.bobChannel (fun _ => true)
  let σ := (applyParallelChannels chA chB).apply S.rho
  have hσ : IsDensityMatrix σ := KrausChannel.apply_isDensityMatrix _ S.isDensityMatrix_rho
  have hcollapseA :
      (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          bb84ChoiOp (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
        (applyParallelChannels (S.aliceChannel (fun _ => false))
          (S.bobChannel (fun _ => false))).apply S.rho).trace =
      (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          bb84ChoiOp (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
        σ).trace :=
    trace_projRA_applyParallelChannels_congr bb84ChoiOp chA
      (S.bobChannel (fun _ => false)) chB S.rho
  have hcollapseB :
      (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          (if p.2.1 0 = q.2.1 0 then 1 else 0) * bb84ChoiOp (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
        (applyParallelChannels (S.aliceChannel (fun _ => true))
          (S.bobChannel (fun _ => true))).apply S.rho).trace =
      (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
          (if p.2.1 0 = q.2.1 0 then 1 else 0) * bb84ChoiOp (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
        σ).trace :=
    trace_projRB_applyParallelChannels_congr bb84ChoiOp
      (S.aliceChannel (fun _ => true)) chA chB S.rho
  rw [hcollapseA, hcollapseB]
  let e3 : ((Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) ≃ (Bool × Bool × Bool) :=
    Equiv.prodCongr e1 (Equiv.prodCongr e1 e1)
  let σ3 : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℂ := Matrix.reindex e3 e3 σ
  have hσ3 : IsDensityMatrix σ3 := by
    refine ⟨hσ.posSemidef.submatrix _, ?_⟩
    have htr : σ3.trace = σ.trace := Fintype.sum_equiv e3.symm _ _ fun _ => rfl
    rw [htr, hσ.trace_eq_one]
  have heq :
      (1 / 2 : ℝ) *
        ((Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
            bb84ChoiOp (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
          σ).trace.re +
         (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
            (if p.2.1 0 = q.2.1 0 then 1 else 0) * bb84ChoiOp (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
          σ).trace.re) =
      (bb84RoutingChoiSumOp * σ3).trace.re := by
    have hc :
        ((1 / 2 : ℝ) : ℂ) *
          ((Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
              bb84ChoiOp (p.1 0, p.2.1 0) (q.1 0, q.2.1 0) * (if p.2.2 0 = q.2.2 0 then 1 else 0)) *
            σ).trace +
           (Matrix.of (fun (p q : (Fin 1 → Bool) × (Fin 1 → Bool) × (Fin 1 → Bool)) =>
              (if p.2.1 0 = q.2.1 0 then 1 else 0) * bb84ChoiOp (p.1 0, p.2.2 0) (q.1 0, q.2.2 0)) *
            σ).trace) =
        (bb84RoutingChoiSumOp * σ3).trace := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, ← smul_eq_mul, ← Matrix.trace_smul,
        ← Matrix.smul_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv e3 _ _ fun p => ?_
      refine Fintype.sum_equiv e3 _ _ fun q => ?_
      simp only [σ3, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, bb84RoutingChoiSumOp, smul_eq_mul]
      simp only [e3, e1, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_fn_mk]
    have hre := congrArg Complex.re hc
    simpa [Complex.add_re] using hre
  rw [heq]
  exact (re_trace_mul_le_l2_opNorm bb84RoutingChoiSumOp hσ3).trans l2_opNorm_bb84RoutingChoiSumOp_le

/-- Bundled Definition-5 form of the sharp literal BB84 No-PE soundness theorem. -/
theorem isAlphaSound_bb84Routing_single :
    IsAlphaSound (fun m : RoutingNoPEModel 1 => bb84RoutingAcceptProb m.attack)
      (1 / 2 + 1 / (2 * Real.sqrt 2)) :=
  isAlphaSound_iff.mpr fun m => bb84Routing_single_sound m.attack

/-- The 2-Kraus optimal `1 → 2` phase-covariant cloner attaining the exact No-PE optimum
`1 / 2 + 1 / (2 * √2)` on 1-round literal BB84 routing:
- `K_false |0⟩ = ((√2 + 1)|00⟩ + (√2 - 1)|11⟩) / (2√2)`, `K_false |1⟩ = (|01⟩ + |10⟩) / (2√2)`,
- `K_true  |0⟩ = (|01⟩ + |10⟩) / (2√2)`, `K_true  |1⟩ = ((√2 - 1)|00⟩ + (√2 + 1)|11⟩) / (2√2)`. -/
noncomputable def phaseCovariantKraus (j : Bool) : Matrix (Bool × Bool) Bool ℂ :=
  Matrix.of fun ab q =>
    match j, ab.1, ab.2, q with
    | false, false, false, false => ((Real.sqrt 2 + 1) / (2 * Real.sqrt 2) : ℝ)
    | false, true,  true,  false => ((Real.sqrt 2 - 1) / (2 * Real.sqrt 2) : ℝ)
    | false, false, true,  true  => (1 / (2 * Real.sqrt 2) : ℝ)
    | false, true,  false, true  => (1 / (2 * Real.sqrt 2) : ℝ)
    | true,  false, true,  false => (1 / (2 * Real.sqrt 2) : ℝ)
    | true,  true,  false, false => (1 / (2 * Real.sqrt 2) : ℝ)
    | true,  false, false, true  => ((Real.sqrt 2 - 1) / (2 * Real.sqrt 2) : ℝ)
    | true,  true,  true,  true  => ((Real.sqrt 2 + 1) / (2 * Real.sqrt 2) : ℝ)
    | _, _, _, _ => 0

private theorem sum_phaseCovariantKraus :
    ∑ j : Bool, (phaseCovariantKraus j)ᴴ * phaseCovariantKraus j = 1 := by
  ext q₁ q₂
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, phaseCovariantKraus, Matrix.of_apply]
  cases q₁ <;> cases q₂ <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero, zero_mul,
      mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
  · push_cast; field_simp [hne2]; ring_nf; rw [hsq2]; norm_num
  · push_cast; field_simp [hne2]; ring_nf; rw [hsq2]; norm_num

/-- The explicit 1-round No-PE phase-covariant cloning attack on literal BB84 routing. -/
noncomputable def phaseCovariantRoutingAttack :
    RoutingNoPEAttack 1 Unit Unit Unit Unit Bool Unit Unit where
  aliceSplit :=
    { kraus := fun j => Matrix.of fun ab q => phaseCovariantKraus j (ab.1.1 0, ab.2.1 0) (q 0)
      sum_conjTranspose_mul := by
        ext q₁ q₂
        have h := congrFun (congrFun sum_phaseCovariantKraus (q₁ 0)) (q₂ 0)
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton] at h ⊢
        let e1 : (Fin 1 → Bool) ≃ Bool :=
          { toFun := fun f => f 0, invFun := fun b _ => b,
            left_inv := fun f => funext fun i => by fin_cases i; rfl,
            right_inv := fun _ => rfl }
        have hsum : ∀ j : Bool,
            (∑ a : Fin 1 → Bool, ∑ b : Fin 1 → Bool,
              star (phaseCovariantKraus j (a 0, b 0) (q₁ 0)) *
                phaseCovariantKraus j (a 0, b 0) (q₂ 0)) =
            ∑ a : Bool, ∑ b : Bool,
              star (phaseCovariantKraus j (a, b) (q₁ 0)) *
                phaseCovariantKraus j (a, b) (q₂ 0) := fun j =>
          Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e1 _ _ fun _ => rfl
        simp_rw [hsum]
        rw [h]
        have hiff : (q₁ = q₂) ↔ (q₁ 0 = q₂ 0) := by
          constructor
          · intro h; rw [h]
          · intro h; funext i; fin_cases i; exact h
        simp [hiff] }
  bobState _ := ket ((), ())
  norm_bobState _ := norm_ket _
  alicePost _ :=
    { kraus _ := Matrix.of fun a a' => if a = a'.1.1 then 1 else 0
      sum_conjTranspose_mul := by
        ext ⟨⟨a₁, _⟩, _⟩ ⟨⟨a₂, _⟩, _⟩
        simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
          Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a _ ha; simp [ha]
        · simp }
  bobPost _ :=
    { kraus _ := Matrix.of fun b b' => if b = b'.1.1 then 1 else 0
      sum_conjTranspose_mul := by
        ext ⟨⟨b₁, _⟩, _⟩ ⟨⟨b₂, _⟩, _⟩
        simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
          Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hb; simp [hb]
        · simp }

/-- **Optimality of `1 / 2 + 1 / (2 * √2)` for 1-round literal BB84 routing**:
the 2-Kraus phase-covariant cloner attains acceptance probability exactly `1 / 2 + 1 / (2 * √2)`. -/
theorem bb84RoutingAcceptProb_phaseCovariantAttack :
    bb84RoutingAcceptProb phaseCovariantRoutingAttack = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  rw [bb84RoutingAcceptProb_of_kraus phaseCovariantKraus
    phaseCovariantRoutingAttack (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have heval : ∀ j : Bool,
      (bb84RoutingChoiSumOp *
        pureState (WithLp.toLp 2 fun rab : Bool × Bool × Bool =>
          phaseCovariantKraus j rab.2 rab.1)).trace.re = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
    intro j
    have hc :
        (bb84RoutingChoiSumOp *
          pureState (WithLp.toLp 2 fun rab : Bool × Bool × Bool =>
            phaseCovariantKraus j rab.2 rab.1)).trace =
        ((1 / 2 + 1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, bb84RoutingChoiSumOp, Matrix.of_apply, bb84ChoiOp_apply,
        pureState_apply, phaseCovariantKraus]
      cases j <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero, zero_mul,
          mul_zero, add_zero, zero_add, mul_one, one_mul, Complex.star_def,
          Complex.conj_ofReal] <;>
        (push_cast; field_simp [hne2]; ring_nf; rw [hsq2]; ring)
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re] at hre
    exact hre
  simp only [heval, Fintype.sum_bool]
  ring

end Papers.arxiv_2410_22157
