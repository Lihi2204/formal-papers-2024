module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.Defs

/-!
# Folded Boundary Operators, Shift Traces, and Transfer Maps $\mathcal{B}_{n, \tau}$

Formalizes the Section 5 (`sec:discussion`) shift-trace overlap and remainder bound, folded
Bell state `|\circ\rangle`, left/right/corner boundary operators `m_0, m_n, b_\tau`, folded gates,
and folded transfer matrices `\mathcal{B}_{n, 0}` and `\mathcal{B}_{n, \tau}` of
`arXiv:2402.19096v2` (*"Structural Stability Hypothesis of Dual Unitary Quantum Chaos"*).

## Main declarations
- `star_opToState_one_dotProduct_siteShift_pow`, `sum_gcd_shift_trace_le`: shift-trace identity
  `\langle 1 | \Pi_{2t}^{2\tau}\rangle = 2^{2\gcd(t,\tau)}` and corrected remainder bound for
  Eq. `eq:expansionterm`.
- `circVec`, `circTensorVec`: normalized folded Bell state `|\circ\rangle` and tensor powers
  `|\circ\rangle^{\otimes m}` (Eq. `eq:circstate`).
- `leftBoundaryMat`, `rightBoundaryMat`, `foldedTwoQubitGate`, `cornerBoundaryMat`,
  `foldedShiftMat`: boundary channels `m_0, m_n, b_\tau`, folded gate `U \otimes_r U^*`, and
  folded cyclic shift.
- `foldedLayerV0`, `foldedLayerW0`, `foldedTransferBZero`, `foldedLayerVTau`, `foldedLayerWTau`,
  `foldedTransferBTau`, `cellForward`, `cellSpaceTransfer`: folded transfer matrices
  `\mathcal{B}_{n,0}`, `\mathcal{B}_{n,\tau}` and cell transfer maps (Sec. 5).

## Source correspondence
- `arxiv_2.tex` (`arXiv:2402.19096v2`), Sec. 5
  (`sec:discussion`, Eqs. `eq:expansionterm`, `eq:TtoB`, `eq:circstate`).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex
open scoped Kronecker

/-! ### 1. Shift Trace and Remainder Bound (`eq:expansionterm`) -/

/-- Cyclic `k`-step shift on `Fin n` (`i \mapsto (i + k) \bmod n`). -/
def finShift (n : ℕ) [NeZero n] (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.1 + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩

lemma finShift_def (n : ℕ) [NeZero n] (i : Fin n) (k : ℕ) :
    finShift n i k = ⟨(i.1 + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by rfl

@[simp]
lemma finShift_val (n : ℕ) [NeZero n] (i : Fin n) (k : ℕ) :
    (finShift n i k).1 = (i.1 + k) % n := by rfl

@[simp]
lemma finShift_zero (n : ℕ) [NeZero n] (i : Fin n) : finShift n i 0 = i := by
  ext
  simp [Nat.mod_eq_of_lt i.2]

lemma finShift_one (n : ℕ) [NeZero n] (i : Fin n) : finShift n i 1 = i + 1 := by
  ext
  simp [finShift, Fin.val_add]

lemma finShift_add (n : ℕ) [NeZero n] (i : Fin n) (a b : ℕ) :
    finShift n (finShift n i a) b = finShift n i (a + b) := by
  ext
  simp only [finShift]
  rw [Nat.mod_add_mod, add_assoc]

lemma siteShift_pow_apply (n k : ℕ) [NeZero n] (σ τ : Fin n → Fin 2) :
    (siteShift n ^ k) σ τ = if σ = (fun i ↦ τ (finShift n i k)) then 1 else 0 := by
  induction k generalizing σ τ with
  | zero =>
    simp [Matrix.one_apply, finShift_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hrewrite :
        ∑ x : Fin n → Fin 2, (siteShift n ^ k) σ x * siteShift n x τ =
          ∑ x : Fin n → Fin 2,
            (if σ = (fun i ↦ x (finShift n i k)) then 1 else 0) *
              (if x = (fun i ↦ τ (i + 1)) then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ih σ x, siteShift_apply]
    rw [hrewrite]
    have hsum :
        ∑ x : Fin n → Fin 2,
          (if σ = (fun i ↦ x (finShift n i k)) then (1 : ℂ) else 0) *
            (if x = (fun i ↦ τ (i + 1)) then 1 else 0) =
          if σ = (fun i ↦ τ (finShift n i k + 1)) then 1 else 0 := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    have hfun : (fun i ↦ τ (finShift n i k + 1)) = (fun i ↦ τ (finShift n i (k + 1))) := by
      ext1 i
      rw [← finShift_one, finShift_add]
    rw [hfun]

lemma siteShift_conjTranspose_pow_apply (n k : ℕ) [NeZero n] (σ τ : Fin n → Fin 2) :
    ((siteShift n ^ k)ᴴ) σ τ = if τ = (fun i ↦ σ (finShift n i k)) then 1 else 0 := by
  rw [Matrix.conjTranspose_apply, siteShift_pow_apply]
  split_ifs <;> simp

private lemma exists_nat_mul_modEq_gcd (a b : ℕ) (ha : 0 < a) :
    ∃ k : ℕ, (k * b) % a = (Nat.gcd a b) % a := by
  have hbez := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
  have hgcd : ((a : ℤ).gcd (b : ℤ) : ℤ) = (Nat.gcd a b : ℤ) := by
    simp [Int.gcd_natCast_natCast]
  set u := Int.gcdA (a : ℤ) (b : ℤ)
  set v := Int.gcdB (a : ℤ) (b : ℤ)
  set m : ℕ := v.natAbs
  have hv_le : -(m : ℤ) ≤ v := by omega
  have ha1 : (1 : ℤ) ≤ (a : ℤ) := by omega
  have hm : 0 ≤ v + (m : ℤ) * (a : ℤ) := by nlinarith
  set k : ℕ := (v + (m : ℤ) * (a : ℤ)).toNat
  refine ⟨k, ?_⟩
  have hk : (k : ℤ) = v + (m : ℤ) * (a : ℤ) := Int.toNat_of_nonneg hm
  have hmod : ((k * b : ℕ) : ℤ) % (a : ℤ) = ((Nat.gcd a b : ℕ) : ℤ) % (a : ℤ) := by
    rw [Int.natCast_mul, hk]
    have heq : (v + (m : ℤ) * (a : ℤ)) * (b : ℤ) =
        (Nat.gcd a b : ℤ) + ((m : ℤ) * (b : ℤ) - u) * (a : ℤ) := by
      linarith
    rw [heq, Int.add_mul_emod_self_right]
  exact_mod_cast hmod

/-- Overlap of the identity operator state `|1\rangle` with the shifted state
`|\Pi_{2t}^{2\tau}\rangle` from Eq. `eq:expansionterm`:
`\langle 1 | \Pi_{2t}^{2\tau} \rangle = 2^{2 \gcd(t, \tau)}`. -/
theorem star_opToState_one_dotProduct_siteShift_pow (t τ : ℕ) [NeZero t] :
    star (opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)) ⬝ᵥ
        opToState (have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
          siteShift (2 * t) ^ (2 * τ)) =
      (2 : ℂ) ^ (2 * Nat.gcd t τ) := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  rw [star_opToState_dotProduct, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace]
  simp only [Matrix.diag_apply, siteShift_pow_apply]
  have hsum :
      (∑ σ : Fin (2 * t) → Fin 2,
        if σ = (fun i ↦ σ (finShift (2 * t) i (2 * τ))) then (1 : ℂ) else 0) =
      (Finset.card (Finset.univ.filter fun σ : Fin (2 * t) → Fin 2 ↦
        σ = (fun i ↦ σ (finShift (2 * t) i (2 * τ)))) : ℂ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hsum]
  set g : ℕ := 2 * Nat.gcd t τ
  have htpos : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have h2tpos : 0 < 2 * t := by omega
  have hgpos : 0 < g := by
    have hgcd : 0 < Nat.gcd t τ := Nat.gcd_pos_of_pos_left τ htpos
    omega
  have hgdvd2t : g ∣ 2 * t := Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left t τ)
  have hgdvd2tau : g ∣ 2 * τ := Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right t τ)
  have hgle : g ≤ 2 * t := Nat.le_of_dvd h2tpos hgdvd2t
  have hgcd_eq : Nat.gcd (2 * t) (2 * τ) = g := Nat.gcd_mul_left 2 t τ
  obtain ⟨k, hk⟩ := exists_nat_mul_modEq_gcd (2 * t) (2 * τ) h2tpos
  rw [hgcd_eq] at hk
  have hper_iff (σ : Fin (2 * t) → Fin 2) :
      σ = (fun i ↦ σ (finShift (2 * t) i (2 * τ))) ↔
        ∀ i : Fin (2 * t),
          σ i = σ ⟨i.1 % g, lt_of_lt_of_le (Nat.mod_lt _ hgpos) hgle⟩ := by
    constructor
    · intro hσ
      have hstep (m : ℕ) (i : Fin (2 * t)) :
          σ i = σ (finShift (2 * t) i (m * (2 * τ))) := by
        induction m generalizing i with
        | zero => simp [finShift_zero]
        | succ m ih =>
          have h1 : σ i = σ (finShift (2 * t) i (2 * τ)) := congr_fun hσ i
          rw [h1, ih (finShift (2 * t) i (2 * τ)), finShift_add]
          congr 2
          ring
      have hgstep (i : Fin (2 * t)) : σ i = σ (finShift (2 * t) i g) := by
        have hkm := hstep k i
        have hfin : finShift (2 * t) i (k * (2 * τ)) = finShift (2 * t) i g := by
          ext
          simp only [finShift]
          rw [Nat.add_mod, hk, ← Nat.add_mod]
        simpa [hfin] using hkm
      have hgpow (q : ℕ) (r : Fin (2 * t)) (hr : r.1 + q * g < 2 * t) :
          σ ⟨r.1 + q * g, hr⟩ = σ r := by
        induction q with
        | zero => simp
        | succ q ih =>
          have hr' : r.1 + q * g < 2 * t := by
            rw [Nat.add_mul, one_mul] at hr
            omega
          have hadd : finShift (2 * t) ⟨r.1 + q * g, hr'⟩ g = ⟨r.1 + (q + 1) * g, hr⟩ := by
            ext
            simp only [finShift]
            have hlt : r.1 + q * g + g < 2 * t := by
              rw [Nat.add_mul, one_mul] at hr
              omega
            rw [Nat.mod_eq_of_lt hlt]
            ring
          rw [← ih hr', hgstep ⟨r.1 + q * g, hr'⟩, hadd]
      intro i
      have hmod : i.1 = i.1 % g + (i.1 / g) * g := by
        simpa [mul_comm] using (Nat.mod_add_div i.1 g).symm
      have hlt : i.1 % g + (i.1 / g) * g < 2 * t := by omega
      have hi_eq : i = ⟨i.1 % g + (i.1 / g) * g, hlt⟩ := Fin.ext hmod
      have hLHS : σ i = σ ⟨i.1 % g + (i.1 / g) * g, hlt⟩ := congrArg σ hi_eq
      rw [hLHS]
      exact hgpow (i.1 / g) ⟨i.1 % g, lt_of_lt_of_le (Nat.mod_lt _ hgpos) hgle⟩ hlt
    · intro hall
      ext1 i
      rw [hall i, hall (finShift (2 * t) i (2 * τ))]
      have hmod_eq : (finShift (2 * t) i (2 * τ)).1 % g = i.1 % g := by
        simp only [finShift]
        rw [Nat.mod_mod_of_dvd _ hgdvd2t, Nat.add_mod,
          Nat.dvd_iff_mod_eq_zero.mp hgdvd2tau, add_zero, Nat.mod_mod]
      congr 1
      exact Fin.ext hmod_eq.symm
  let e : {σ : Fin (2 * t) → Fin 2 //
      σ ∈ Finset.univ.filter fun σ : Fin (2 * t) → Fin 2 ↦
        σ = (fun i ↦ σ (finShift (2 * t) i (2 * τ)))} ≃ (Fin g → Fin 2) :=
    { toFun := fun σ j ↦ σ.1 ⟨j.1, lt_of_lt_of_le j.2 hgle⟩
      invFun := fun f ↦
        ⟨fun i ↦ f ⟨i.1 % g, Nat.mod_lt _ hgpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hper_iff _).mpr fun i ↦ by congr 1; ext; simp⟩⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        have hσ' := (Finset.mem_filter.mp hσ).2
        exact Subtype.ext (funext fun i ↦ ((hper_iff σ).mp hσ' i).symm)
      right_inv := fun f ↦ by
        ext ⟨j, hj⟩
        simp [Nat.mod_eq_of_lt hj] }
  have hcard :
      Finset.card (Finset.univ.filter fun σ : Fin (2 * t) → Fin 2 ↦
        σ = (fun i ↦ σ (finShift (2 * t) i (2 * τ)))) = 2 ^ g := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  rw [hcard]
  push_cast
  rfl

/-- Corrected remainder bound for Eq. `eq:expansionterm` (line 1217): for every `t ≥ 1`,
`\sum_{\tau=1}^{t-1} 2^{2\gcd(t,\tau)} \le (t - 1) 2^t`.
Note: the paper's stated bound `\le 2^t` fails for all even `t ≥ 4` (e.g., `t = 4` gives
`24 > 16`). -/
theorem sum_gcd_shift_trace_le (t : ℕ) (ht : 0 < t) :
    ∑ τ ∈ Finset.Ico 1 t, (2 : ℝ) ^ (2 * Nat.gcd t τ) ≤ ((t - 1 : ℕ) : ℝ) * (2 : ℝ) ^ t := by
  have hterm : ∀ τ ∈ Finset.Ico 1 t, (2 : ℝ) ^ (2 * Nat.gcd t τ) ≤ (2 : ℝ) ^ t := by
    intro τ hτ
    rw [Finset.mem_Ico] at hτ
    have hdvd : Nat.gcd t τ ∣ t := Nat.gcd_dvd_left t τ
    have hle_tau : Nat.gcd t τ ≤ τ := Nat.gcd_le_right t hτ.1
    have hlt : Nat.gcd t τ < t := lt_of_le_of_lt hle_tau hτ.2
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk1 : k ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · simp at hk; omega
      · simp at hk; omega
    have h2gcd : 2 * Nat.gcd t τ ≤ t := by
      calc 2 * Nat.gcd t τ ≤ k * Nat.gcd t τ := Nat.mul_le_mul_right _ hk2
        _ = t := by rw [mul_comm, ← hk]
    exact pow_le_pow_right₀ (by norm_num) h2gcd
  calc ∑ τ ∈ Finset.Ico 1 t, (2 : ℝ) ^ (2 * Nat.gcd t τ)
      ≤ ∑ _τ ∈ Finset.Ico 1 t, (2 : ℝ) ^ t := Finset.sum_le_sum hterm
    _ = ((t - 1 : ℕ) : ℝ) * (2 : ℝ) ^ t := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-! ### 2. Boundary Matrices and Folded Transfer Maps -/

/-- Normalized maximally entangled Bell state
`|\circ\rangle = \frac{1}{\sqrt{2}} \sum_{k=0}^1 |k, k\rangle`
on two qubits (`Fin 2 × Fin 2 → ℂ`) from Eq. `eq:circstate`. -/
noncomputable def circVec : (Fin 2 × Fin 2) → ℂ :=
  opToState ((1 / Real.sqrt 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

lemma circVec_def :
    circVec = opToState ((1 / Real.sqrt 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

@[simp]
lemma circVec_apply (a b : Fin 2) :
    circVec (a, b) = if a = b then (1 / (Real.sqrt 2 : ℂ)) else 0 := by
  rw [circVec_def, opToState_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs with h <;> simp

lemma star_circVec_dotProduct_circVec : star circVec ⬝ᵥ circVec = 1 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, circVec_apply]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  norm_num [Complex.conj_ofReal]
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, sq, hsq]
  rw [← sq, hinv]
  norm_num

lemma circVec_ne_zero : circVec ≠ 0 := by
  intro h
  have h1 := star_circVec_dotProduct_circVec
  simp [h] at h1

/-- Tensor power `|\circ\rangle^{\otimes m}` on `m` folded wires `(Fin m → Fin 2 × Fin 2) → ℂ`. -/
noncomputable def circTensorVec (m : ℕ) : (Fin m → Fin 2 × Fin 2) → ℂ :=
  fun σ ↦ ∏ i : Fin m, circVec (σ i)

lemma circTensorVec_def (m : ℕ) :
    circTensorVec m = fun σ ↦ ∏ i : Fin m, circVec (σ i) := by rfl

@[simp]
lemma circTensorVec_apply (m : ℕ) (σ : Fin m → Fin 2 × Fin 2) :
    circTensorVec m σ = ∏ i : Fin m, circVec (σ i) := by rfl

lemma star_circTensorVec_dotProduct (m : ℕ) :
    star (circTensorVec m) ⬝ᵥ circTensorVec m = 1 := by
  simp only [dotProduct, Pi.star_apply, circTensorVec_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _i (p : Fin 2 × Fin 2) ↦ star (circVec p) * circVec p)]
  have hdot : (∑ p : Fin 2 × Fin 2, star (circVec p) * circVec p) = 1 :=
    star_circVec_dotProduct_circVec
  rw [hdot]
  simp

lemma circTensorVec_ne_zero (m : ℕ) : circTensorVec m ≠ 0 := by
  intro h
  have h1 := star_circTensorVec_dotProduct m
  simp [h] at h1

/-- Left boundary channel matrix `m_0(U)` from Eq. `eq:TtoB` (line 1341):
`[m_0]_{i j} = \frac{1}{2} \sum_{r,s} U_{s, j_1}^{r, i_1} (U_{s, j_2}^{r, i_2})^*`. -/
noncomputable def leftBoundaryMat (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℂ) * ∑ r : Fin 2, ∑ s : Fin 2, U (r, i.1) (s, j.1) * star (U (r, i.2) (s, j.2))

lemma leftBoundaryMat_def (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    leftBoundaryMat U = Matrix.of fun i j ↦ (1 / 2 : ℂ) *
      ∑ r : Fin 2, ∑ s : Fin 2, U (r, i.1) (s, j.1) * star (U (r, i.2) (s, j.2)) := by rfl

@[simp]
lemma leftBoundaryMat_apply (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (i₁ i₂ j₁ j₂ : Fin 2) :
    leftBoundaryMat U (i₁, i₂) (j₁, j₂) = (1 / 2 : ℂ) *
      ∑ r : Fin 2, ∑ s : Fin 2, U (r, i₁) (s, j₁) * star (U (r, i₂) (s, j₂)) := by rfl

lemma leftBoundaryMat_conjTranspose (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (leftBoundaryMat U)ᴴ = leftBoundaryMat Uᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, leftBoundaryMat_apply, star_mul, star_div₀, star_one,
    star_ofNat, star_add, star_star, Fin.sum_univ_two]
  ring

/-- Right boundary channel matrix `m_n(U)` from Eq. `eq:TtoB` (line 1342):
`[m_n]_{i j} = \frac{1}{2} \sum_{r,s} U_{j_1, s}^{i_1, r} (U_{j_2, s}^{i_2, r})^*`. -/
noncomputable def rightBoundaryMat (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℂ) * ∑ r : Fin 2, ∑ s : Fin 2, U (i.1, r) (j.1, s) * star (U (i.2, r) (j.2, s))

lemma rightBoundaryMat_def (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    rightBoundaryMat U = Matrix.of fun i j ↦ (1 / 2 : ℂ) *
      ∑ r : Fin 2, ∑ s : Fin 2, U (i.1, r) (j.1, s) * star (U (i.2, r) (j.2, s)) := by rfl

@[simp]
lemma rightBoundaryMat_apply (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (i₁ i₂ j₁ j₂ : Fin 2) :
    rightBoundaryMat U (i₁, i₂) (j₁, j₂) = (1 / 2 : ℂ) *
      ∑ r : Fin 2, ∑ s : Fin 2, U (i₁, r) (j₁, s) * star (U (i₂, r) (j₂, s)) := by rfl

lemma rightBoundaryMat_conjTranspose (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (rightBoundaryMat U)ᴴ = rightBoundaryMat Uᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, rightBoundaryMat_apply, star_mul, star_div₀, star_one,
    star_ofNat, star_add, star_star, Fin.sum_univ_two]
  ring

/-- Folded two-qubit gate `U \otimes_r U^*` acting on two folded wires
`((a_1, a_2), (b_1, b_2))`. -/
def foldedTwoQubitGate (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun p q ↦ U (p.1.1, p.2.1) (q.1.1, q.2.1) * star (U (p.1.2, p.2.2) (q.1.2, q.2.2))

lemma foldedTwoQubitGate_def (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedTwoQubitGate U = Matrix.of fun p q ↦
      U (p.1.1, p.2.1) (q.1.1, q.2.1) * star (U (p.1.2, p.2.2) (q.1.2, q.2.2)) := by rfl

@[simp]
lemma foldedTwoQubitGate_apply (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Fin 2) :
    foldedTwoQubitGate U ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (d₁, d₂)) =
      U (a₁, b₁) (c₁, d₁) * star (U (a₂, b₂) (c₂, d₂)) := by rfl

lemma foldedTwoQubitGate_apply_prod (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a b c d : Fin 2 × Fin 2) :
    foldedTwoQubitGate U (a, b) (c, d) =
      U (a.1, b.1) (c.1, d.1) * star (U (a.2, b.2) (c.2, d.2)) := by rfl

lemma foldedTwoQubitGate_conjTranspose (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (foldedTwoQubitGate U)ᴴ = foldedTwoQubitGate Uᴴ := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
  simp [Matrix.conjTranspose_apply, mul_comm]

lemma foldedTwoQubitGate_mul (U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedTwoQubitGate U * foldedTwoQubitGate V = foldedTwoQubitGate (U * V) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, foldedTwoQubitGate_apply,
    star_sum, star_mul]
  simp only [Fin.sum_univ_two]
  ring

lemma foldedTwoQubitGate_one :
    foldedTwoQubitGate (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
  simp only [foldedTwoQubitGate_apply, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

lemma foldedTwoQubitGate_mem_unitaryGroup {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    foldedTwoQubitGate U ∈ Matrix.unitaryGroup ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  change foldedTwoQubitGate U * (foldedTwoQubitGate U)ᴴ = 1
  rw [foldedTwoQubitGate_conjTranspose, foldedTwoQubitGate_mul]
  have h1 : U * Uᴴ = 1 := hU
  rw [h1, foldedTwoQubitGate_one]

/-- Corner boundary matrix `b_\tau(U)` from Eq. 1426:
`[b_\tau]_{((i_1, i_2), (i_3, i_4)), ((j_1, j_2), (j_3, j_4))} =
\frac{1}{2} U_{(i_1, j_4), (j_1, j_3)} U^*_{(i_2, i_4), (j_2, i_3)}`. -/
noncomputable def cornerBoundaryMat (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun p q ↦
    (1 / 2 : ℂ) * U (p.1.1, q.2.2) (q.1.1, q.2.1) * star (U (p.1.2, p.2.2) (q.1.2, p.2.1))

lemma cornerBoundaryMat_def (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    cornerBoundaryMat U = Matrix.of fun p q ↦ (1 / 2 : ℂ) *
      U (p.1.1, q.2.2) (q.1.1, q.2.1) * star (U (p.1.2, p.2.2) (q.1.2, p.2.1)) := by rfl

@[simp]
lemma cornerBoundaryMat_apply (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Fin 2) :
    cornerBoundaryMat U ((i₁, i₂), (i₃, i₄)) ((j₁, j₂), (j₃, j₄)) =
      (1 / 2 : ℂ) * U (i₁, j₄) (j₁, j₃) * star (U (i₂, i₄) (j₂, i₃)) := by rfl

lemma cornerBoundaryMat_apply_prod (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a b c d : Fin 2 × Fin 2) :
    cornerBoundaryMat U (a, b) (c, d) =
      (1 / 2 : ℂ) * U (a.1, d.2) (c.1, d.1) * star (U (a.2, b.2) (c.2, b.1)) := by rfl

/-- Cyclic one-site shift on `\tau` folded wires `Fin \tau → Fin 2 × Fin 2`. -/
def foldedShiftMat (τ : ℕ) [NeZero τ] :
    Matrix (Fin τ → Fin 2 × Fin 2) (Fin τ → Fin 2 × Fin 2) ℂ :=
  Matrix.of fun σ ρ ↦ if σ = (fun i ↦ ρ (i + 1)) then 1 else 0

lemma foldedShiftMat_def (τ : ℕ) [NeZero τ] :
    foldedShiftMat τ = Matrix.of fun σ ρ ↦ if σ = (fun i ↦ ρ (i + 1)) then 1 else 0 := by rfl

@[simp]
lemma foldedShiftMat_apply (τ : ℕ) [NeZero τ] (σ ρ : Fin τ → Fin 2 × Fin 2) :
    foldedShiftMat τ σ ρ = if σ = (fun i ↦ ρ (i + 1)) then 1 else 0 := by rfl

lemma foldedShiftMat_mem_unitaryGroup (τ : ℕ) [NeZero τ] :
    foldedShiftMat τ ∈ Matrix.unitaryGroup (Fin τ → Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext σ ρ
  change ∑ x : Fin τ → Fin 2 × Fin 2,
      star (foldedShiftMat τ x σ) * foldedShiftMat τ x ρ =
    (1 : Matrix _ _ ℂ) σ ρ
  have hsum :
      ∑ x : Fin τ → Fin 2 × Fin 2, star (foldedShiftMat τ x σ) * foldedShiftMat τ x ρ =
        if (fun i ↦ σ (i + 1)) = (fun i ↦ ρ (i + 1)) then 1 else 0 := by
    simp [eq_comm]
  rw [hsum, Matrix.one_apply]
  by_cases h : σ = ρ
  · subst h; simp
  · have hne : (fun i ↦ σ (i + 1)) ≠ (fun i ↦ ρ (i + 1)) := by
      intro heq
      apply h
      ext1 i
      have := congr_fun heq (i - 1)
      simpa [sub_add_cancel] using this
    simp [h, hne]

/-- Upper layer of `\mathcal{B}_{n, 0}` with `m_0(V_0)` and bulk gates `V_1, \dots, V_{n-1}`.
-/
noncomputable def foldedLayerV0 (n : ℕ) (hn : 0 < n)
    (V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * n - 1) → Fin 2 × Fin 2) (Fin (2 * n - 1) → Fin 2 × Fin 2) ℂ :=
  Matrix.of fun σ ρ ↦
    leftBoundaryMat (V ⟨0, hn⟩) (σ ⟨0, by omega⟩) (ρ ⟨0, by omega⟩) *
      ∏ c : Fin (n - 1),
        foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
          (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
          (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩)

lemma foldedLayerV0_def (n : ℕ) (hn : 0 < n)
    (V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedLayerV0 n hn V = Matrix.of fun σ ρ ↦
      leftBoundaryMat (V ⟨0, hn⟩) (σ ⟨0, by omega⟩) (ρ ⟨0, by omega⟩) *
        ∏ c : Fin (n - 1),
          foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
            (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
            (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩) := by rfl

@[simp]
lemma foldedLayerV0_apply (n : ℕ) (hn : 0 < n)
    (V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σ ρ : Fin (2 * n - 1) → Fin 2 × Fin 2) :
    foldedLayerV0 n hn V σ ρ =
      leftBoundaryMat (V ⟨0, hn⟩) (σ ⟨0, by omega⟩) (ρ ⟨0, by omega⟩) *
        ∏ c : Fin (n - 1),
          foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
            (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
            (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩) := by rfl

/-- Lower layer of `\mathcal{B}_{n, 0}` containing bulk gates `W_0, \dots, W_{n-2}` and
`m_n(W_{n-1})`. -/
noncomputable def foldedLayerW0 (n : ℕ) (hn : 0 < n)
    (W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * n - 1) → Fin 2 × Fin 2) (Fin (2 * n - 1) → Fin 2 × Fin 2) ℂ :=
  Matrix.of fun σ ρ ↦
    (∏ c : Fin (n - 1),
      foldedTwoQubitGate (W ⟨c.1, by omega⟩)
        (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)
        (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩)) *
      rightBoundaryMat (W ⟨n - 1, by omega⟩) (σ ⟨2 * n - 2, by omega⟩)
        (ρ ⟨2 * n - 2, by omega⟩)

lemma foldedLayerW0_def (n : ℕ) (hn : 0 < n)
    (W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedLayerW0 n hn W = Matrix.of fun σ ρ ↦
      (∏ c : Fin (n - 1),
        foldedTwoQubitGate (W ⟨c.1, by omega⟩)
          (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)
          (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩)) *
        rightBoundaryMat (W ⟨n - 1, by omega⟩) (σ ⟨2 * n - 2, by omega⟩)
          (ρ ⟨2 * n - 2, by omega⟩) := by rfl

@[simp]
lemma foldedLayerW0_apply (n : ℕ) (hn : 0 < n)
    (W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σ ρ : Fin (2 * n - 1) → Fin 2 × Fin 2) :
    foldedLayerW0 n hn W σ ρ =
      (∏ c : Fin (n - 1),
        foldedTwoQubitGate (W ⟨c.1, by omega⟩)
          (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)
          (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩)) *
        rightBoundaryMat (W ⟨n - 1, by omega⟩) (σ ⟨2 * n - 2, by omega⟩)
          (ρ ⟨2 * n - 2, by omega⟩) := by rfl

/-- Folded transfer matrix `\mathcal{B}_{n, 0}` on `Fin (2 * n - 1) → Fin 2 × Fin 2`
(Eq. 1332). -/
noncomputable def foldedTransferBZero (n : ℕ) (hn : 0 < n)
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * n - 1) → Fin 2 × Fin 2) (Fin (2 * n - 1) → Fin 2 × Fin 2) ℂ :=
  foldedLayerV0 n hn V * foldedLayerW0 n hn W

lemma foldedTransferBZero_def (n : ℕ) (hn : 0 < n)
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedTransferBZero n hn V W = foldedLayerV0 n hn V * foldedLayerW0 n hn W := by rfl

@[simp]
lemma foldedTransferBZero_apply (n : ℕ) (hn : 0 < n)
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σ ρ : Fin (2 * n - 1) → Fin 2 × Fin 2) :
    foldedTransferBZero n hn V W σ ρ =
      ∑ ω : Fin (2 * n - 1) → Fin 2 × Fin 2,
        foldedLayerV0 n hn V σ ω * foldedLayerW0 n hn W ω ρ := by
  rw [foldedTransferBZero_def, Matrix.mul_apply]

/-- Upper layer of `\mathcal{B}_{n, \tau}` with `m_0(V_0)`, bulk gates `V_1, \dots, V_{n-1}`,
and cyclic shift `siteShift` (folded) on the last `\tau` delay wires. -/
noncomputable def foldedLayerVTau (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) ℂ :=
  Matrix.of fun σ ρ ↦
    leftBoundaryMat (V ⟨0, hn⟩) (σ ⟨0, by omega⟩) (ρ ⟨0, by omega⟩) *
      (∏ c : Fin (n - 1),
        foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
          (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
          (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩)) *
      @foldedShiftMat τ ⟨hτ.ne'⟩ (fun d ↦ σ ⟨2 * n - 1 + d.1, by omega⟩)
        (fun d ↦ ρ ⟨2 * n - 1 + d.1, by omega⟩)

lemma foldedLayerVTau_def (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedLayerVTau n τ hn hτ V =
      Matrix.of fun σ ρ ↦
        leftBoundaryMat (V ⟨0, hn⟩) (σ ⟨0, by omega⟩) (ρ ⟨0, by omega⟩) *
          (∏ c : Fin (n - 1),
            foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
              (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
              (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩)) *
          @foldedShiftMat τ ⟨hτ.ne'⟩ (fun d ↦ σ ⟨2 * n - 1 + d.1, by omega⟩)
            (fun d ↦ ρ ⟨2 * n - 1 + d.1, by omega⟩) := by rfl

@[simp]
lemma foldedLayerVTau_apply (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σ ρ : Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) :
    foldedLayerVTau n τ hn hτ V σ ρ =
      leftBoundaryMat (V ⟨0, hn⟩) (σ ⟨0, by omega⟩) (ρ ⟨0, by omega⟩) *
        (∏ c : Fin (n - 1),
          foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
            (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
            (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩)) *
        @foldedShiftMat τ ⟨hτ.ne'⟩ (fun d ↦ σ ⟨2 * n - 1 + d.1, by omega⟩)
          (fun d ↦ ρ ⟨2 * n - 1 + d.1, by omega⟩) := by rfl

/-- Lower layer of `\mathcal{B}_{n, \tau}` with bulk gates `W_0, \dots, W_{n-2}`,
corner boundary `b_\tau(W_{n-1})`, and identity on the remaining `\tau - 1` delay wires. -/
noncomputable def foldedLayerWTau (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) ℂ :=
  Matrix.of fun σ ρ ↦
    (∏ c : Fin (n - 1),
      foldedTwoQubitGate (W ⟨c.1, by omega⟩)
        (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)
        (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩)) *
      cornerBoundaryMat (W ⟨n - 1, by omega⟩)
        (σ ⟨2 * n - 2, by omega⟩, σ ⟨2 * n - 1, by omega⟩)
        (ρ ⟨2 * n - 2, by omega⟩, ρ ⟨2 * n - 1, by omega⟩) *
      (if (fun d : Fin (τ - 1) ↦ σ ⟨2 * n + d.1, by omega⟩) =
          (fun d : Fin (τ - 1) ↦ ρ ⟨2 * n + d.1, by omega⟩) then 1 else 0)

lemma foldedLayerWTau_def (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedLayerWTau n τ hn hτ W = Matrix.of fun σ ρ ↦
      (∏ c : Fin (n - 1),
        foldedTwoQubitGate (W ⟨c.1, by omega⟩)
          (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)
          (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩)) *
        cornerBoundaryMat (W ⟨n - 1, by omega⟩)
          (σ ⟨2 * n - 2, by omega⟩, σ ⟨2 * n - 1, by omega⟩)
          (ρ ⟨2 * n - 2, by omega⟩, ρ ⟨2 * n - 1, by omega⟩) *
        (if (fun d : Fin (τ - 1) ↦ σ ⟨2 * n + d.1, by omega⟩) =
            (fun d : Fin (τ - 1) ↦ ρ ⟨2 * n + d.1, by omega⟩) then 1 else 0) := by rfl

@[simp]
lemma foldedLayerWTau_apply (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σ ρ : Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) :
    foldedLayerWTau n τ hn hτ W σ ρ =
      (∏ c : Fin (n - 1),
        foldedTwoQubitGate (W ⟨c.1, by omega⟩)
          (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)
          (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩)) *
        cornerBoundaryMat (W ⟨n - 1, by omega⟩)
          (σ ⟨2 * n - 2, by omega⟩, σ ⟨2 * n - 1, by omega⟩)
          (ρ ⟨2 * n - 2, by omega⟩, ρ ⟨2 * n - 1, by omega⟩) *
        (if (fun d : Fin (τ - 1) ↦ σ ⟨2 * n + d.1, by omega⟩) =
            (fun d : Fin (τ - 1) ↦ ρ ⟨2 * n + d.1, by omega⟩) then 1 else 0) := by rfl

/-- Folded transfer matrix `\mathcal{B}_{n, \tau}` on `Fin (2 * n - 1 + \tau) → Fin 2 × Fin 2`
(Eq. 1424). -/
noncomputable def foldedTransferBTau (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) ℂ :=
  foldedLayerVTau n τ hn hτ V * foldedLayerWTau n τ hn hτ W

lemma foldedTransferBTau_def (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    foldedTransferBTau n τ hn hτ V W =
      foldedLayerVTau n τ hn hτ V * foldedLayerWTau n τ hn hτ W := by rfl

@[simp]
lemma foldedTransferBTau_apply (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σ ρ : Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) :
    foldedTransferBTau n τ hn hτ V W σ ρ =
      ∑ ω : Fin (2 * n - 1 + τ) → Fin 2 × Fin 2,
        foldedLayerVTau n τ hn hτ V σ ω * foldedLayerWTau n τ hn hτ W ω ρ := by
  rw [foldedTransferBTau_def, Matrix.mul_apply]

/-- Forward single-cell spatial transfer operator
`(\tilde{V}^{\otimes t}) \Pi_{2t} (\tilde{W}^{\otimes t}) \Pi_{2t}^\dagger` on `2t` qubits. -/
def cellForward (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (t : ℕ) [NeZero t] :
    Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) * siteShift (2 * t) *
    evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) * (siteShift (2 * t))ᴴ

lemma cellForward_def (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (t : ℕ) [NeZero t] :
    cellForward V W t =
      have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
      evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) * siteShift (2 * t) *
        evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) * (siteShift (2 * t))ᴴ := by rfl

/-- Doubled single-cell space transfer matrix `cellForward \otimes_r cellForward^*`. -/
def cellSpaceTransfer (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (t : ℕ) [NeZero t] :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  cellForward V W t ⊗ₖ conjMat (cellForward V W t)

lemma cellSpaceTransfer_def (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (t : ℕ) [NeZero t] :
    cellSpaceTransfer V W t = cellForward V W t ⊗ₖ conjMat (cellForward V W t) := by rfl

end Papers.arxiv_2402_19096
