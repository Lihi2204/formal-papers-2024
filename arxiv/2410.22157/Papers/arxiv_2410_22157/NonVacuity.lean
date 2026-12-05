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

public import Papers.arxiv_2410_22157.BB84RoutingSharp
public import Papers.arxiv_2410_22157.RandomOracleQPV
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Witnesses

Unconditional, non-degenerate joint-hypothesis witnesses for every strategy structure, attack
model, and main theorem formalized in `Papers.arxiv_2410_22157`, avoiding trivial subsingleton
or zero-dimension instantiations:

- `nonvacuity_psiQCG`: `k = 3` parties with non-trivial `Bool` auxiliary spaces and Kraus indices.
- `nonvacuity_parallelQCG2`: `n = 2` parallel rounds with non-trivial `Bool` auxiliary spaces.
- `nonvacuity_routingNoPE`: `n = 2` parallel No-PE attack with non-trivial `Bool` registers.
- `nonvacuity_unruh_reprogrammable`: `ℓ = 2, n = 2, q = 2` coherent XOR-oracle instantiation of
  Lemma 13 (`unruh_reprogrammable_oracle_bitstring`).
- `nonvacuity_qromRoutingAttack`: `n = 2, ℓ = 2, q_A = 1, q_B = 1` QROM adversary sharing a
  genuinely entangled Bell pair `Cslib.Quantum.bell` on `Bool × Bool`.
- `nonvacuity_qrom_negligible`: explicit `q n = n ^ 2 + 1`, `ℓ n = n` instantiation of
  `qrom_soundness_negligible`.
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib Cslib.Quantum Cslib.Crypto

/-- Helper: trace out a `Bool` ancilla on `P × Bool → P` with 2-element Kraus index `Bool`. -/
private def traceBoolChannel (P : Type*) [Fintype P] [DecidableEq P] :
    KrausChannel (P × Bool) P Bool where
  kraus j := Matrix.of fun p pe => if pe = (p, j) then 1 else 0
  sum_conjTranspose_mul := by
    ext ⟨p₁, b₁⟩ ⟨p₂, b₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single p₁]
      · by_cases hp : p₁ = p₂ <;> by_cases hb : b₁ = b₂ <;> simp [hp, hb, Ne.symm]
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]
    · simp

/-- Helper: pad a unit vector on `P` with `|false⟩` on `Bool` into `P × Bool`. -/
private noncomputable def padFalseIsometry (P : Type*) [Fintype P] :
    EuclideanSpace ℂ P →ₗᵢ[ℂ] EuclideanSpace ℂ (P × Bool) where
  toFun ψ := WithLp.toLp 2 fun pb => if pb.2 = false then ψ.ofLp pb.1 else 0
  map_add' _ _ := by ext ⟨_, b⟩; cases b <;> simp
  map_smul' _ _ := by ext ⟨_, b⟩; cases b <;> simp
  norm_map' ψ := by
    change ‖(WithLp.toLp 2 fun pb : P × Bool =>
        if pb.2 = false then ψ.ofLp pb.1 else 0 : EuclideanSpace ℂ (P × Bool))‖ = ‖ψ‖
    have hsq : ‖(WithLp.toLp 2 fun pb : P × Bool =>
        if pb.2 = false then ψ.ofLp pb.1 else 0 : EuclideanSpace ℂ (P × Bool))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 fun pb : P × Bool =>
        if pb.2 = false then ψ.ofLp pb.1 else 0 : EuclideanSpace ℂ (P × Bool)), norm_nonneg ψ]

/-- Non-degenerate joint witness for `PsiQCGStrategy` and Theorems 2–3
(`k = 3`, `E_i = J_i = Bool`). -/
theorem nonvacuity_psiQCG :
    ∃ (S : PsiQCGStrategy 3 Bool Bool (fun _ => Bool) (fun _ => Bool)),
      psiQCGWinProb Cslib.Quantum.bell S ≤ (3 + 1 : ℝ) / (2 * 3) := by
  let ψ : EuclideanSpace ℂ (Bool × (Fin 3 → Bool × Bool)) :=
    WithLp.toLp 2 fun rp =>
      if ∀ i : Fin 3, (rp.2 i).2 = false then
        (optimalCloningState 3).ofLp (rp.1, fun i => (rp.2 i).1)
      else 0
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      let eP : (Fin 3 → Bool × Bool) ≃ ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
        { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          invFun := fun ab i => (ab.1 i, ab.2 i)
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hinner : ∀ r : Bool,
          (∑ f : Fin 3 → Bool × Bool, ‖ψ.ofLp (r, f)‖ ^ 2) =
          ∑ z : Fin 3 → Bool, ‖(optimalCloningState 3).ofLp (r, z)‖ ^ 2 := by
        intro r
        rw [Fintype.sum_equiv eP _ (fun ab =>
          if ab.2 = fun _ => false then ‖(optimalCloningState 3).ofLp (r, ab.1)‖ ^ 2 else 0)]
        · rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (fun _ => false)]
          · simp
          · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [hb]
          · simp
        · intro f
          have hiff : (∀ i : Fin 3, (f i).2 = false) ↔ (eP f).2 = fun _ => false := by
            constructor
            · intro h; funext i; exact h i
            · intro h i; exact congrFun h i
          simp only [ψ]
          split_ifs with h1 h2 h3
          · rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h3) h1
          · simp
      simp_rw [hinner]
      have hopt := norm_optimalCloningState (by norm_num : 0 < 3)
      have hopt2 : ‖optimalCloningState 3‖ ^ 2 = 1 := by rw [hopt, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using hopt2
    nlinarith [norm_nonneg ψ]
  let S : PsiQCGStrategy 3 Bool Bool (fun _ => Bool) (fun _ => Bool) :=
    { rho := pureState ψ
      isDensityMatrix_rho := isDensityMatrix_pureState hψ
      channel := fun _ _ => traceBoolChannel Bool }
  refine ⟨S, ?_⟩
  have hle := psiQCG_winProb_le (by norm_num : 0 < 3) Cslib.Quantum.bell S
  rw [l2_opNorm_qcgSumOp_eq (by norm_num : 0 < 3)] at hle
  norm_num at hle ⊢
  exact hle

/-- Non-degenerate joint witness for `ParallelQCG2Strategy` and Theorem 4 (`n = 2`,
`E_A = E_B = J_A = J_B = Bool`). -/
theorem nonvacuity_parallelQCG2 :
    ∃ (S : ParallelQCG2Strategy 2 Bool Bool Bool Bool),
      parallelQCG2WinProb S ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ 2 := by
  let ψ : EuclideanSpace ℂ ((Fin 2 → Bool) × ((Fin 2 → Bool) × Bool) × ((Fin 2 → Bool) × Bool)) :=
    WithLp.toLp 2 fun p =>
      if p.2.1.2 = false ∧ p.2.2.2 = false then
        (parallelProductState 2).ofLp (p.1, p.2.1.1, p.2.2.1)
      else 0
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, ψ, Bool.true_eq_false,
        and_self, and_false, false_and, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_add]
      have h2 : ‖parallelProductState 2‖ ^ 2 = 1 := by rw [norm_parallelProductState 2, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using h2
    nlinarith [norm_nonneg ψ]
  let S : ParallelQCG2Strategy 2 Bool Bool Bool Bool :=
    { rho := pureState ψ
      isDensityMatrix_rho := isDensityMatrix_pureState hψ
      aliceChannel := fun _ => traceBoolChannel (Fin 2 → Bool)
      bobChannel := fun _ => traceBoolChannel (Fin 2 → Bool) }
  exact ⟨S, parallelQCG2_winProb_le S⟩

/-- Non-degenerate joint witness for `RoutingNoPEAttack` and Proposition 7 (`n = 2`, non-trivial
`Bool` auxiliary spaces and `Bool × Bool` post-processing Kraus spaces). -/
theorem nonvacuity_routingNoPE :
    ∃ (atk : RoutingNoPEAttack 2 Bool Bool Bool Bool Bool (Bool × Bool) (Bool × Bool)),
      eprRoutingAcceptProb atk ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ 2 := by
  let splitCh : KrausChannel (Fin 2 → Bool)
      (((Fin 2 → Bool) × Bool) × ((Fin 2 → Bool) × Bool)) Bool :=
    { kraus := fun j => Matrix.of fun ab q =>
        if j = false ∧ ab = ((q, false), (fun _ => false, false)) then 1 else 0
      sum_conjTranspose_mul := by
        ext q₁ q₂
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Fintype.sum_bool, Bool.true_eq_false, false_and, ↓reduceIte,
          star_zero, mul_zero, Finset.sum_const_zero, zero_add, true_and]
        rw [Finset.sum_eq_single ((q₁, false), (fun _ => false, false))]
        · by_cases hq : q₁ = q₂ <;> simp [hq, Ne.symm]
        · intro ab _ hab; simp [hab]
        · simp }
  let postCh : KrausChannel (((Fin 2 → Bool) × Bool) × Bool) (Fin 2 → Bool) (Bool × Bool) :=
    { kraus := fun jm => Matrix.of fun a amb =>
        if amb.1.2 = jm.1 ∧ amb.2 = jm.2 ∧ a = amb.1.1 then 1 else 0
      sum_conjTranspose_mul := by
        ext ⟨⟨a₁, e₁⟩, m₁⟩ ⟨⟨a₂, e₂⟩, m₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single e₁]
        · rw [Finset.sum_eq_single m₁]
          · rw [Finset.sum_eq_single a₁]
            · by_cases ha : a₁ = a₂ <;> by_cases he : e₁ = e₂ <;> by_cases hm : m₁ = m₂ <;>
                simp [ha, he, hm, Ne.symm]
            · intro a _ ha; simp [ha]
            · simp
          · intro m _ hm; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hm]
          · simp
        · intro e _ he
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm he]
        · simp }
  let atk : RoutingNoPEAttack 2 Bool Bool Bool Bool Bool (Bool × Bool) (Bool × Bool) :=
    { aliceSplit := splitCh
      bobState := fun _ => Cslib.Quantum.bell
      norm_bobState := fun _ => norm_bell
      alicePost := fun _ => postCh
      bobPost := fun _ => postCh }
  exact ⟨atk, eprRouting_parallel_sound atk⟩

/-- Non-degenerate joint witness for **Lemma 13** (`unruh_reprogrammable_oracle_bitstring`,
`ℓ = 2, n = 2, q = 2, q₁ = 2`, non-trivial `W = Bool`). -/
theorem nonvacuity_unruh_reprogrammable :
    ∃ (ψ₀ : BitString 2 → ValueState (BitString 2) (BitString 2) Bool)
      (U : BitString 2 → ℕ →
        ValueState (BitString 2) (BitString 2) Bool →ₗᵢ[ℂ]
        ValueState (BitString 2) (BitString 2) Bool)
      (post : (BitString 2 → BitString 2) → BitString 2 → BitString 2 →
        ValueState (BitString 2) (BitString 2) Bool →ₗᵢ[ℂ]
        ValueState (BitString 2) (BitString 2) Bool)
      (acceptProj : (BitString 2 → BitString 2) → BitString 2 → BitString 2 →
        Matrix (BitString 2 × BitString 2 × Bool) (BitString 2 × BitString 2 × Bool) ℂ),
      (∀ r, ‖ψ₀ r‖ = 1) ∧
      (∀ G r y, IsOrthProj (acceptProj G r y)) ∧
      |reprogProbReal addStep 2 ψ₀ U post acceptProj -
        reprogProbReprog addStep 2 ψ₀ U post acceptProj| ≤
        2 * (2 : ℝ) * Real.sqrt (reprogExtractorProb addStep 2 2 ψ₀ U) := by
  let ψ₀ : BitString 2 → ValueState (BitString 2) (BitString 2) Bool :=
    fun r => ket (r, (fun _ => false), false)
  let U : BitString 2 → ℕ →
      ValueState (BitString 2) (BitString 2) Bool →ₗᵢ[ℂ]
      ValueState (BitString 2) (BitString 2) Bool :=
    fun _ _ => LinearIsometry.id
  let post : (BitString 2 → BitString 2) → BitString 2 → BitString 2 →
      ValueState (BitString 2) (BitString 2) Bool →ₗᵢ[ℂ]
      ValueState (BitString 2) (BitString 2) Bool :=
    fun _ _ _ => LinearIsometry.id
  let acceptProj : (BitString 2 → BitString 2) → BitString 2 → BitString 2 →
      Matrix (BitString 2 × BitString 2 × Bool) (BitString 2 × BitString 2 × Bool) ℂ :=
    fun _ r y => pureState (ket (r, y, false))
  have hψ₀ : ∀ r, ‖ψ₀ r‖ = 1 := fun r => norm_ket _
  have hProj : ∀ G r y, IsOrthProj (acceptProj G r y) := fun _ r y =>
    IsOrthProj.pureState_of_norm_eq_one (norm_ket _)
  exact ⟨ψ₀, U, post, acceptProj, hψ₀, hProj,
    unruh_reprogrammable_oracle_bitstring (le_refl 2) ψ₀ hψ₀ U post acceptProj hProj⟩

/-- Helper: isometric embedding `A →ₗᵢ B` induced by an injection `f : A ↪ B`. -/
private noncomputable def embedIsometry {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A ↪ B) : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toFun ψ := WithLp.toLp 2 fun b => ∑ a : A, if f a = b then ψ.ofLp a else 0
  map_add' ψ₁ ψ₂ := by
    ext b
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  map_smul' z ψ := by
    ext b
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  norm_map' ψ := by
    change ‖(WithLp.toLp 2 fun b : B =>
        ∑ a : A, if f a = b then ψ.ofLp a else 0 : EuclideanSpace ℂ B)‖ = ‖ψ‖
    have hsq : ‖(WithLp.toLp 2 fun b : B =>
        ∑ a : A, if f a = b then ψ.ofLp a else 0 : EuclideanSpace ℂ B)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let S : Finset B := Finset.univ.image f
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_image (fun a₁ _ a₂ _ h => f.injective h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; simp [f.injective.ne ha']
        · simp
      · intro b _ hb
        have hzero : (∑ a : A, if f a = b then ψ.ofLp a else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
            simp [hne]
        simp [hzero]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun b : B =>
        ∑ a : A, if f a = b then ψ.ofLp a else 0 : EuclideanSpace ℂ B), norm_nonneg ψ]

/-- Non-degenerate joint witness for **Theorem 8** (`QROMRoutingAttack` and
`qrom_eprRouting_sound`) with `n = 2`, `ℓ = 2`, `q_A = 1`, `q_B = 1`, `q = 2`, sharing a genuinely
entangled Bell pair `Cslib.Quantum.bell` on `Bool × Bool`. -/
theorem nonvacuity_qromRoutingAttack :
    ∃ (atk : QROMRoutingAttack 2 2 1 1 Bool Bool Bool Bool
        (BitString 2 × BitString 2 × Bool) Bool
        (BitString 2 × BitString 2 × Bool) Bool
        ((BitString 2 × BitString 2 × Bool) × (BitString 2 × BitString 2 × Bool))
        (Bool × Bool)),
      qromGame2AcceptProb atk ≤
        2 * (2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 2) + (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ 2 := by
  classical
  let eAliceInit (r₀ : BitString 2) : (BitString 2 × Bool) ↪ (BitString 2 × BitString 2 × Bool) :=
    ⟨fun qb => (r₀, qb.1, qb.2), fun ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h => by
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2⟩
  let eBobInit (r₁ : BitString 2) : Bool ↪ (BitString 2 × BitString 2 × Bool) :=
    ⟨fun b => (r₁, (fun _ => false), b), fun b₁ b₂ h =>
      (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  let ePostA :
      ((BitString 2 × BitString 2 × Bool) × (BitString 2 × BitString 2 × Bool)) ↪
        (BitString 2 × ((BitString 2 × BitString 2 × Bool) × (BitString 2 × BitString 2 × Bool))) :=
    ⟨fun m => ((fun _ => false), m), fun _ _ h => (Prod.mk.inj h).2⟩
  let ePostB : (Bool × Bool) ↪ (BitString 2 × (Bool × Bool)) :=
    ⟨fun m => ((fun _ => false), m), fun _ _ h => (Prod.mk.inj h).2⟩
  let atk : QROMRoutingAttack 2 2 1 1 Bool Bool Bool Bool
      (BitString 2 × BitString 2 × Bool) Bool
      (BitString 2 × BitString 2 × Bool) Bool
      ((BitString 2 × BitString 2 × Bool) × (BitString 2 × BitString 2 × Bool))
      (Bool × Bool) :=
    { initState := Cslib.Quantum.bell
      norm_initState := norm_bell
      aliceInit := fun r₀ => embedIsometry (eAliceInit r₀)
      aliceStep := fun _ _ => LinearIsometry.id
      aliceSplit := fun _ => padFalseIsometry (BitString 2 × BitString 2 × Bool)
      bobInit := fun r₁ => embedIsometry (eBobInit r₁)
      bobStep := fun _ _ => LinearIsometry.id
      bobSplit := fun _ => padFalseIsometry (BitString 2 × BitString 2 × Bool)
      alicePost := fun _ _ _ => embedIsometry ePostA
      bobPost := fun _ _ _ => embedIsometry ePostB }
  exact ⟨atk, qrom_eprRouting_sound (q := 2) (by norm_num) atk⟩

/-- Non-degenerate joint witness for **Theorem 8 negligibility** (`qrom_soundness_negligible`):
`q(n) = n ^ 2 + 1` and `ℓ(n) = n`. -/
theorem nonvacuity_qrom_negligible :
    Negligible (qromSoundnessBound (fun n => n ^ 2 + 1) id) := by
  refine qrom_soundness_negligible ?_ ?_
  · rw [polynomiallyBounded_iff_le]
    refine ⟨2, 2, fun n => ?_⟩
    calc
      n ^ 2 + 1 ≤ n ^ 2 + 2 * n + 1 + (n ^ 2 + 2 * n + 1) := by omega
      _ = 2 * (n + 1) ^ 2 := by ring
  · refine ⟨1, 1, by norm_num, by norm_num, Filter.Eventually.of_forall fun n => ?_⟩
    simp

end Papers.arxiv_2410_22157
