module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.FRouting
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.PauliTwirl

/-!
# Conditional Disclosure of Secrets (CDS), Quantum CDS (CDQS), and Theorem 13

Formalizes Definition 11 (`def:CDS`), Definition 12 (`def:CDQS`), an explicit `(0, 0)`-correct and
secure OTP CDS protocol (non-vacuity of `ppCDSRandomness` and `pcCDSRandomness`), and Theorem 13
(`thm:CDStoCDQS`: classical CDS implies quantum CDQS via quantum one-time pad encryption using
`CslibFrontier.Foundations.Quantum.PauliTwirl`) of `arXiv:2402.18647`, Section 3.3.

## Main definitions

* `Papers.arxiv_2402_18647.CDSProtocol`, `IsCDSCorrect`, `IsCDSSecure`, `cdsRandomness`,
  `ppCDSRandomness`, `pcCDSRandomness`: Definition 11 (`def:CDS`) and its randomness complexity.
* `Papers.arxiv_2402_18647.CDQSProtocol`, `IsCDQSCorrect`, `IsCDQSSecure`: Definition 12
  (`def:CDQS`).
* `Papers.arxiv_2402_18647.cdsToCDQS`: quantum one-time pad lifting of a classical CDS protocol
  for `2n`-bit secrets to a CDQS protocol for `n`-qubit secrets.

## Main results

* `Papers.arxiv_2402_18647.exists_cds_zero_zero`: unconditional non-vacuity of CDS infima.
* `Papers.arxiv_2402_18647.cds_to_cdqs_correct_sharp`, `cds_to_cdqs_correct`,
  `cds_to_cdqs_secure`, and `thm_cds_to_cdqs`: Theorem 13 (`thm:CDStoCDQS`).
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel Cslib.Probability
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Auxiliary PMF and trace-norm helpers -/

section CDSHelpers

theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by
    simpa only [tsum_fintype] using p.tsum_coe
  have h1 := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), ENNReal.toReal_one] at h1
  exact h1

theorem pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (g : α → β) (b : β) :
    ((p.map g) b).toReal = ∑ a : α, if b = g a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  · intro a _
    split_ifs
    · exact p.apply_ne_top a
    · exact ENNReal.zero_ne_top

theorem traceNorm_sum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (A : κ → Matrix ι ι ℂ) :
    (∑ k ∈ s, A k).traceNorm ≤ ∑ k ∈ s, (A k).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : Matrix ι ι ℂ).traceNorm = 0 := (traceNorm_eq_zero_iff 0).mpr rfl
      exact h0.le
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (traceNorm_add_le (A a) (∑ k ∈ s, A k)).trans (add_le_add le_rfl ih)

theorem traceNorm_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (reindex e e A).traceNorm = A.traceNorm := by
  let P : Matrix κ ι ℂ := Matrix.of fun k i => if e i = k then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, conjTranspose_apply, P, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i₁)]
    · by_cases h : i₁ = i₂
      · subst h; simp
      · have he : e i₂ ≠ e i₁ := fun h' => h (e.injective h').symm
        simp [h, he]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hre : reindex e e A = P * A * Pᴴ := by
    ext k₁ k₂
    simp only [reindex_apply, submatrix_apply, Matrix.mul_apply, conjTranspose_apply, P, of_apply]
    rw [Finset.sum_eq_single (e.symm k₂)]
    · rw [Finset.sum_eq_single (e.symm k₁)]
      · simp
      · intro i _ hi
        have hne : e i ≠ k₁ := fun h => hi (e.injective (h.trans (e.apply_symm_apply k₁).symm))
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro j _ hj
      have hne : e j ≠ k₂ := fun h => hj (e.injective (h.trans (e.apply_symm_apply k₂).symm))
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hre, traceNorm_conj_isometry hP]

theorem isDensityMatrix_diagonal_pmf {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α) :
    IsDensityMatrix (diagonal fun a : α => ((p a).toReal : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro a
    exact Complex.nonneg_iff.mpr ⟨by simp [ENNReal.toReal_nonneg], rfl⟩
  · rw [Matrix.trace_diagonal]
    have hsum := pmf_sum_toReal_eq_one p
    exact_mod_cast hsum

theorem isDensityMatrix_correlated_pmf {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α) :
    IsDensityMatrix (∑ r : α, ((p r).toReal : ℂ) • single (r, r) (r, r) (1 : ℂ)) := by
  have heq : (∑ r : α, ((p r).toReal : ℂ) • single (r, r) (r, r) (1 : ℂ)) =
      diagonal fun q : α × α => if q.1 = q.2 then ((p q.1).toReal : ℂ) else 0 := by
    ext ⟨r₁, r₁'⟩ ⟨r₂, r₂'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, single_apply, diagonal_apply]
    rw [Finset.sum_eq_single r₁]
    · by_cases h1 : r₁ = r₁' <;> by_cases h2 : r₁ = r₂ <;> by_cases h3 : r₁ = r₂' <;>
        simp_all [eq_comm]
    · intro r _ hr
      have hne : (r, r) ≠ (r₁, r₁') := fun h => hr (Prod.mk.inj h).1
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [heq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro ⟨r₁, r₂⟩
    by_cases h : r₁ = r₂
    · simp only [h, ↓reduceIte]
      exact Complex.nonneg_iff.mpr ⟨by simp [ENNReal.toReal_nonneg], rfl⟩
    · simp [h]
  · rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    have hcol : ∀ r₁ : α, ∑ r₂ : α, (if r₁ = r₂ then ((p r₁).toReal : ℂ) else 0) =
        ((p r₁).toReal : ℂ) := fun r₁ => by
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro r₂ _ hr₂; simp [Ne.symm hr₂]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hcol]
    exact_mod_cast pmf_sum_toReal_eq_one p

end CDSHelpers

/-! ### Definition 11 (`def:CDS`): Classical Conditional Disclosure of Secrets -/

section CDSDefinition

/-- **Definition 11 (`def:CDS`)**: a classical conditional disclosure of secrets (CDS) protocol
for secret space `S` and inputs `(x, y) ∈ X × Y`, with shared randomness `R` drawn from `rDist`
and deterministic encoding functions `msgA x s r` and `msgB y r`. -/
structure CDSProtocol (X Y S : Type*) where
  /-- Shared randomness alphabet `R`. -/
  R : Type
  /-- Finiteness of the shared randomness alphabet `R`. -/
  [instFintypeR : Fintype R]
  /-- Decidable equality on the shared randomness alphabet `R`. -/
  [instDecEqR : DecidableEq R]
  /-- Nonemptiness of the shared randomness alphabet `R`. -/
  [instNonemptyR : Nonempty R]
  /-- Alice's message alphabet `M₀`. -/
  M₀ : Type
  /-- Finiteness of Alice's message alphabet `M₀`. -/
  [instFintypeM₀ : Fintype M₀]
  /-- Decidable equality on Alice's message alphabet `M₀`. -/
  [instDecEqM₀ : DecidableEq M₀]
  /-- Bob's message alphabet `M₁`. -/
  M₁ : Type
  /-- Finiteness of Bob's message alphabet `M₁`. -/
  [instFintypeM₁ : Fintype M₁]
  /-- Decidable equality on Bob's message alphabet `M₁`. -/
  [instDecEqM₁ : DecidableEq M₁]
  /-- Shared randomness distribution on `R`. -/
  rDist : PMF R
  /-- Alice's message function `m₀(x, s, r)`. -/
  msgA : X → S → R → M₀
  /-- Bob's message function `m₁(y, r)`. -/
  msgB : Y → R → M₁

namespace CDSProtocol

instance fintypeR {X Y S : Type*} (C : CDSProtocol X Y S) : Fintype C.R := C.instFintypeR
instance decEqR {X Y S : Type*} (C : CDSProtocol X Y S) : DecidableEq C.R := C.instDecEqR
instance nonemptyR {X Y S : Type*} (C : CDSProtocol X Y S) : Nonempty C.R := C.instNonemptyR
instance fintypeM₀ {X Y S : Type*} (C : CDSProtocol X Y S) : Fintype C.M₀ := C.instFintypeM₀
instance decEqM₀ {X Y S : Type*} (C : CDSProtocol X Y S) : DecidableEq C.M₀ := C.instDecEqM₀
instance fintypeM₁ {X Y S : Type*} (C : CDSProtocol X Y S) : Fintype C.M₁ := C.instFintypeM₁
instance decEqM₁ {X Y S : Type*} (C : CDSProtocol X Y S) : DecidableEq C.M₁ := C.instDecEqM₁

/-- Induced joint message distribution `P_{M₀ M₁ | x, y, s}` over `M₀ × M₁`. -/
noncomputable def msgDist {X Y S : Type*} (C : CDSProtocol X Y S) (x : X) (y : Y) (s : S) :
    PMF (C.M₀ × C.M₁) :=
  C.rDist.map fun r => (C.msgA x s r, C.msgB y r)

/-- Randomness complexity `log₂ |R|` (bits of shared randomness). -/
@[expose] noncomputable def randomnessCost {X Y S : Type*} (C : CDSProtocol X Y S) : ℝ :=
  Real.logb 2 (Fintype.card C.R : ℝ)

/-- Communication complexity `log₂ (|M₀| * |M₁|)` (total message bits). -/
@[expose] noncomputable def commCost {X Y S : Type*} (C : CDSProtocol X Y S) : ℝ :=
  Real.logb 2 (Fintype.card (C.M₀ × C.M₁) : ℝ)

theorem randomnessCost_nonneg {X Y S : Type*} (C : CDSProtocol X Y S) :
    0 ≤ C.randomnessCost :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast (Fintype.card_pos (α := C.R)))

end CDSProtocol

/-- `ε`-correctness of a classical CDS protocol (Definition 11). -/
@[expose] def IsCDSCorrect {X Y S : Type*} [DecidableEq S]
    (C : CDSProtocol X Y S) (f : X × Y → Bool) (ε : ℝ) : Prop :=
  ∃ D : C.M₀ → X → C.M₁ → Y → S,
    ∀ s x y, f (x, y) = true →
      1 - ε ≤ ∑ r : C.R, if D (C.msgA x s r) x (C.msgB y r) y = s then (C.rDist r).toReal else 0

/-- `δ`-security of a classical CDS protocol in `ℓ¹` distance (`‖Sim - P_{M|xys}‖₁ ≤ δ`,
Definition 11). -/
@[expose] def IsCDSSecure {X Y S : Type*}
    (C : CDSProtocol X Y S) (f : X × Y → Bool) (δ : ℝ) : Prop :=
  ∀ x y, f (x, y) = false →
    ∃ Sim : PMF (C.M₀ × C.M₁), ∀ s : S,
      ∑ m : C.M₀ × C.M₁, |(Sim m).toReal - (C.msgDist x y s m).toReal| ≤ δ

/-- Minimal randomness complexity `CDS̄(f)` of an `(ε, δ)`-CDS protocol hiding a 2-bit secret
`(Fin 1 → Bool) × (Fin 1 → Bool)` (the secret space needed for 1-qubit CDQS via Theorem 13). -/
@[expose] noncomputable def cdsRandomness {X Y : Type*} (f : X × Y → Bool) (ε δ : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ C : CDSProtocol X Y ((Fin 1 → Bool) × (Fin 1 → Bool)),
    IsCDSCorrect C f ε ∧ IsCDSSecure C f δ ∧ c = C.randomnessCost }

/-- Perfectly private CDS randomness complexity `ppCDS̄(f)` (`δ = 0`). -/
@[expose] noncomputable def ppCDSRandomness {X Y : Type*} (f : X × Y → Bool) (ε : ℝ) : ℝ :=
  cdsRandomness f ε 0

/-- Perfectly correct CDS randomness complexity `pcCDS̄(f)` (`ε = 0`). -/
@[expose] noncomputable def pcCDSRandomness {X Y : Type*} (f : X × Y → Bool) (δ : ℝ) : ℝ :=
  cdsRandomness f 0 δ

/-- Explicit `(0, 0)`-correct and secure one-time-pad CDS protocol for any Boolean function
`f : X × Y → Bool` on finite `X` hiding `2n`-bit secrets `(Fin n → Bool) × (Fin n → Bool)`. -/
noncomputable def otpCDSProtocol {X Y : Type} [Fintype X] [DecidableEq X] (n : ℕ)
    (f : X × Y → Bool) : CDSProtocol X Y ((Fin n → Bool) × (Fin n → Bool)) where
  R := X → (Fin n → Bool) × (Fin n → Bool)
  M₀ := (Fin n → Bool) × (Fin n → Bool)
  M₁ := X → Option ((Fin n → Bool) × (Fin n → Bool))
  rDist := PMF.uniformOfFintype _
  msgA x s r := (fun i => xor (s.1 i) ((r x).1 i), fun i => xor (s.2 i) ((r x).2 i))
  msgB y r := fun x' => if f (x', y) then some (r x') else none

theorem isCDSCorrect_otp {X Y : Type} [Fintype X] [DecidableEq X] (n : ℕ) (f : X × Y → Bool) :
    IsCDSCorrect (otpCDSProtocol n f) f 0 := by
  let D : ((Fin n → Bool) × (Fin n → Bool)) → X →
      (X → Option ((Fin n → Bool) × (Fin n → Bool))) → Y →
      ((Fin n → Bool) × (Fin n → Bool)) :=
    fun m₀ x m₁ _ =>
      match m₁ x with
      | some k => (fun i => xor (m₀.1 i) (k.1 i), fun i => xor (m₀.2 i) (k.2 i))
      | none => m₀
  refine ⟨D, fun s x y hxy => ?_⟩
  rw [sub_zero]
  have hdec : ∀ r : (otpCDSProtocol n f).R,
      D ((otpCDSProtocol n f).msgA x s r) x ((otpCDSProtocol n f).msgB y r) y = s := by
    intro r
    change D (fun i => xor (s.1 i) ((r x).1 i), fun i => xor (s.2 i) ((r x).2 i)) x
        (fun x' => if f (x', y) then some (r x') else none) y = s
    dsimp only [D]
    simp only [hxy, ↓reduceIte]
    ext i <;> simp
  simp_rw [hdec]
  simp only [↓reduceIte]
  exact (pmf_sum_toReal_eq_one _).ge

theorem isCDSSecure_otp {X Y : Type} [Fintype X] [DecidableEq X] (n : ℕ) (f : X × Y → Bool) :
    IsCDSSecure (otpCDSProtocol n f) f 0 := by
  intro x y hxy
  let s₀ : (Fin n → Bool) × (Fin n → Bool) := (fun _ => false, fun _ => false)
  refine ⟨(otpCDSProtocol n f).msgDist x y s₀, fun s => ?_⟩
  have hdist_eq : (otpCDSProtocol n f).msgDist x y s = (otpCDSProtocol n f).msgDist x y s₀ := by
    let K := (Fin n → Bool) × (Fin n → Bool)
    let xorp : K → K → K := fun a b =>
      (fun i => xor (a.1 i) (b.1 i), fun i => xor (a.2 i) (b.2 i))
    have hxorp_inv : ∀ a b : K, xorp a (xorp a b) = b := fun a b =>
      Prod.ext
        (funext fun i => by dsimp only [xorp]; cases a.1 i <;> cases b.1 i <;> rfl)
        (funext fun i => by dsimp only [xorp]; cases a.2 i <;> cases b.2 i <;> rfl)
    let σ : (X → K) ≃ (X → K) :=
      { toFun := fun r => Function.update r x (xorp s (r x))
        invFun := fun r => Function.update r x (xorp s (r x))
        left_inv := fun r => by
          funext x'
          by_cases hx' : x' = x
          · subst hx'; simp [hxorp_inv]
          · simp [hx']
        right_inv := fun r => by
          funext x'
          by_cases hx' : x' = x
          · subst hx'; simp [hxorp_inv]
          · simp [hx'] }
    ext m
    let m' : K × (X → Option K) := m
    change (PMF.map (fun r : X → K =>
        ((fun i => xor (s.1 i) ((r x).1 i), fun i => xor (s.2 i) ((r x).2 i)),
          fun x' => if f (x', y) then some (r x') else none))
        (PMF.uniformOfFintype (X → K))) m' =
      (PMF.map (fun r : X → K =>
        ((fun i => xor (s₀.1 i) ((r x).1 i), fun i => xor (s₀.2 i) ((r x).2 i)),
          fun x' => if f (x', y) then some (r x') else none))
        (PMF.uniformOfFintype (X → K))) m'
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    rw [← σ.sum_comp]
    refine sum_congr rfl fun r _ => ?_
    have hA : (fun i => xor (s.1 i) ((σ r x).1 i), fun i => xor (s.2 i) ((σ r x).2 i)) =
        (fun i => xor (s₀.1 i) ((r x).1 i), fun i => xor (s₀.2 i) ((r x).2 i)) := by
      have hσx : σ r x = xorp s (r x) := Function.update_self x _ r
      rw [hσx]
      exact Prod.ext
        (funext fun i => by dsimp only [xorp, s₀]; cases s.1 i <;> cases (r x).1 i <;> rfl)
        (funext fun i => by dsimp only [xorp, s₀]; cases s.2 i <;> cases (r x).2 i <;> rfl)
    have hB : (fun x' => if f (x', y) then some (σ r x') else none) =
        (fun x' => if f (x', y) then some (r x') else none) := by
      funext x'
      by_cases hx' : x' = x
      · subst hx'; simp [hxy]
      · simp [σ, hx']
    rw [hA, hB]
  simp [hdist_eq]

/-- Every Boolean function `f : X × Y → Bool` on finite `X` admits a `(0, 0)`-CDS protocol. -/
theorem exists_cds_zero_zero {X Y : Type} [Finite X] (n : ℕ) (f : X × Y → Bool) :
    ∃ C : CDSProtocol X Y ((Fin n → Bool) × (Fin n → Bool)),
      IsCDSCorrect C f 0 ∧ IsCDSSecure C f 0 := by
  classical
  let : Fintype X := Fintype.ofFinite X
  exact ⟨otpCDSProtocol n f, isCDSCorrect_otp n f, isCDSSecure_otp n f⟩

end CDSDefinition

/-! ### Definition 12 (`def:CDQS`): Conditional Disclosure of Quantum Secrets -/

section CDQSDefinition

/-- **Definition 12 (`def:CDQS`)**: a conditional disclosure of quantum secrets (CDQS) protocol
hiding quantum system `Q` on inputs `(x, y) ∈ X × Y`, with bipartite resource state `ρ_{L R_E}`
(which may be mixed, e.g. classical shared randomness) and local encoding channels
`alice x : Q × L → M₀` and `bob y : R_E → M₁`. -/
structure CDQSProtocol (X Y Q : Type*) [Fintype Q] [DecidableEq Q] where
  /-- Alice's share of the resource state (`L`). -/
  L : Type
  /-- Finiteness of Alice's resource register `L`. -/
  [instFintypeL : Fintype L]
  /-- Decidable equality on Alice's resource register `L`. -/
  [instDecEqL : DecidableEq L]
  /-- Bob's share of the resource state (`R_E`). -/
  R_E : Type
  /-- Finiteness of Bob's resource register `R_E`. -/
  [instFintypeR_E : Fintype R_E]
  /-- Decidable equality on Bob's resource register `R_E`. -/
  [instDecEqR_E : DecidableEq R_E]
  /-- Alice's message register (`M₀`). -/
  M₀ : Type
  /-- Finiteness of Alice's message register `M₀`. -/
  [instFintypeM₀ : Fintype M₀]
  /-- Decidable equality on Alice's message register `M₀`. -/
  [instDecEqM₀ : DecidableEq M₀]
  /-- Bob's message register (`M₁`). -/
  M₁ : Type
  /-- Finiteness of Bob's message register `M₁`. -/
  [instFintypeM₁ : Fintype M₁]
  /-- Decidable equality on Bob's message register `M₁`. -/
  [instDecEqM₁ : DecidableEq M₁]
  /-- Shared bipartite resource density matrix `ρ_{L R_E}`. -/
  resource : Matrix (L × R_E) (L × R_E) ℂ
  resource_dm : IsDensityMatrix resource
  /-- Alice's encoding channel `Q × L → M₀`. -/
  alice : X → QuantumChannel (Q × L) M₀
  /-- Bob's encoding channel `R_E → M₁`. -/
  bob : Y → QuantumChannel R_E M₁

namespace CDQSProtocol

variable {X Y Q : Type*} [Fintype Q] [DecidableEq Q]

instance fintypeL (C : CDQSProtocol X Y Q) : Fintype C.L := C.instFintypeL
instance decEqL (C : CDQSProtocol X Y Q) : DecidableEq C.L := C.instDecEqL
instance fintypeR_E (C : CDQSProtocol X Y Q) : Fintype C.R_E := C.instFintypeR_E
instance decEqR_E (C : CDQSProtocol X Y Q) : DecidableEq C.R_E := C.instDecEqR_E
instance fintypeM₀ (C : CDQSProtocol X Y Q) : Fintype C.M₀ := C.instFintypeM₀
instance decEqM₀ (C : CDQSProtocol X Y Q) : DecidableEq C.M₀ := C.instDecEqM₀
instance fintypeM₁ (C : CDQSProtocol X Y Q) : Fintype C.M₁ := C.instFintypeM₁
instance decEqM₁ (C : CDQSProtocol X Y Q) : DecidableEq C.M₁ := C.instDecEqM₁

/-- Channel appending `C.resource` to `Q`: `ρ_Q ↦ reindex prodAssoc.symm (ρ_Q ⊗ ρ_{L R_E})`. -/
noncomputable def appendResourceChan (C : CDQSProtocol X Y Q) :
    QuantumChannel Q ((Q × C.L) × C.R_E) :=
  (ofEquiv (Equiv.prodAssoc Q C.L C.R_E).symm).comp
    (((constChan Unit C.resource C.resource_dm).idTensor Q).comp
      (ofEquiv (Equiv.prodPUnit Q).symm))

theorem apply_appendResourceChan (C : CDQSProtocol X Y Q) (ρ : Matrix Q Q ℂ) :
    C.appendResourceChan.apply ρ =
      reindex (Equiv.prodAssoc Q C.L C.R_E).symm (Equiv.prodAssoc Q C.L C.R_E).symm
        (ρ ⊗ₖ C.resource) := by
  rw [appendResourceChan, apply_comp, apply_comp, apply_ofEquiv, apply_idTensor_constChan,
    apply_ofEquiv]
  congr 1
  have hptr : Cslib.Quantum.partialTraceRight
      (reindex (Equiv.prodPUnit Q).symm (Equiv.prodPUnit Q).symm ρ) = ρ := by
    ext i j
    simp [Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply]
  rw [hptr]

/-- Combined CDQS encoding channel `N^{x,y}_{Q → M₀ × M₁}` (Definition 12). -/
noncomputable def channel (C : CDQSProtocol X Y Q) (x : X) (y : Y) :
    QuantumChannel Q (C.M₀ × C.M₁) :=
  ((C.alice x).tensor (C.bob y)).comp C.appendResourceChan

theorem apply_channel (C : CDQSProtocol X Y Q) (x : X) (y : Y) (ρ : Matrix Q Q ℂ) :
    (C.channel x y).apply ρ =
      ((C.alice x).tensor (C.bob y)).apply (C.appendResourceChan.apply ρ) := by
  rw [channel, apply_comp]

end CDQSProtocol

/-- `ε`-correctness of a CDQS protocol in diamond norm (Definition 12). -/
@[expose] def IsCDQSCorrect {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : CDQSProtocol X Y Q) (f : X × Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, f (x, y) = true →
    ∃ D : QuantumChannel (C.M₀ × C.M₁) Q,
      diamondNormDiff (D.comp (C.channel x y)) (QuantumChannel.id Q) ≤ ε

/-- `δ`-security of a CDQS protocol in diamond norm against a simulator channel
`S^{x,y}_{∅ → M} ∘ tr_Q = constChan Q σ hσ` (Definition 12). -/
@[expose] def IsCDQSSecure {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : CDQSProtocol X Y Q) (f : X × Y → Bool) (δ : ℝ) : Prop :=
  ∀ x y, f (x, y) = false →
    ∃ (σ : Matrix (C.M₀ × C.M₁) (C.M₀ × C.M₁) ℂ) (hσ : IsDensityMatrix σ),
      diamondNormDiff (constChan Q σ hσ) (C.channel x y) ≤ δ

end CDQSDefinition

/-! ### Theorem 13 (`thm:CDStoCDQS`): Classical CDS implies Quantum CDQS -/

section Theorem13

/-- Pauli twirling on the right factor `Q = Fin n → Bool` of `R × Q`, bridging directly to
`Cslib.Crypto.Protocols.Quantum.OneTimePad.averageCiphertextWith_eq`. -/
private theorem pauliTwirl_right {R : Type*} [Fintype R] [DecidableEq R] (n : ℕ)
    (ρ : Matrix (R × (Fin n → Bool)) (R × (Fin n → Bool)) ℂ) :
    ((Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℂ)⁻¹ •
      ∑ k : (Fin n → Bool) × (Fin n → Bool),
        ((1 : Matrix R R ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
          ((1 : Matrix R R ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) =
      Cslib.Quantum.partialTraceRight ρ ⊗ₖ
        ((2 ^ n : ℂ)⁻¹ • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  let e : (R × (Fin n → Bool)) ≃ ((Fin n → Bool) × R) := Equiv.prodComm R (Fin n → Bool)
  let ρ' : Matrix ((Fin n → Bool) × R) ((Fin n → Bool) × R) ℂ := reindex e e ρ
  have hconj : ∀ a b : Fin n → Bool,
      ((1 : Matrix R R ℂ) ⊗ₖ pauliString a b) * ρ *
        ((1 : Matrix R R ℂ) ⊗ₖ pauliString a b)ᴴ =
      reindex e.symm e.symm
        ((pauliString a b ⊗ₖ (1 : Matrix R R ℂ)) * ρ' *
          (pauliString a b ⊗ₖ (1 : Matrix R R ℂ))ᴴ) := by
    intro a b
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    have hLHS : (((1 : Matrix R R ℂ) ⊗ₖ pauliString a b) * ρ *
        ((1 : Matrix R R ℂ) ⊗ₖ pauliString a b)ᴴ) (r₁, q₁) (r₂, q₂) =
        ∑ q₄ : Fin n → Bool,
          (∑ q₃ : Fin n → Bool, pauliString a b q₁ q₃ * ρ (r₁, q₃) (r₂, q₄)) *
            star (pauliString a b q₂ q₄) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r₂]
      · refine sum_congr rfl fun q₄ _ => ?_
        simp only [↓reduceIte, one_mul]
        congr 1
        rw [Finset.sum_eq_single r₁]
        · simp only [↓reduceIte, one_mul]
        · intro r₃ _ hr₃; refine Finset.sum_eq_zero fun q₃ _ => by simp [Ne.symm hr₃]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro r₄ _ hr₄; refine Finset.sum_eq_zero fun q₄ _ => by simp [Ne.symm hr₄]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hRHS : (reindex e.symm e.symm
        ((pauliString a b ⊗ₖ (1 : Matrix R R ℂ)) * ρ' *
          (pauliString a b ⊗ₖ (1 : Matrix R R ℂ))ᴴ)) (r₁, q₁) (r₂, q₂) =
        ∑ q₄ : Fin n → Bool,
          (∑ q₃ : Fin n → Bool, pauliString a b q₁ q₃ * ρ (r₁, q₃) (r₂, q₄)) *
            star (pauliString a b q₂ q₄) := by
      simp only [reindex_apply, submatrix_apply, Matrix.mul_apply, conjTranspose_apply,
        kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, e, ρ',
        Equiv.prodComm_apply, Equiv.prodComm_symm, Prod.swap_prod_mk]
      refine sum_congr rfl fun q₄ _ => ?_
      rw [Finset.sum_eq_single r₂]
      · simp only [↓reduceIte, mul_one]
        congr 1
        refine sum_congr rfl fun q₃ _ => ?_
        rw [Finset.sum_eq_single r₁]
        · simp
        · intro r₃ _ hr₃; simp [Ne.symm hr₃]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro r₄ _ hr₄; simp [Ne.symm hr₄]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hLHS, hRHS]
  have htw := Cslib.Quantum.sum_pauliTwirl_kronecker_one ρ'
  have hpt : Cslib.Quantum.partialTraceLeft ρ' = Cslib.Quantum.partialTraceRight ρ := by
    ext r₁ r₂
    simp [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
      ρ', e, reindex_apply, submatrix_apply]
  have hcard : (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℂ) =
      (2 ^ n : ℂ) * (2 ^ n : ℂ) := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h2ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n two_ne_zero
  rw [Fintype.sum_prod_type]
  simp_rw [hconj]
  ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
  have htw_ij := congrFun (congrFun htw (q₁, r₁)) (q₂, r₂)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    Fintype.card_fin] at htw_ij
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, reindex_apply, submatrix_apply,
    e, Equiv.symm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, kroneckerMap_apply]
  rw [htw_ij, hpt, hcard]
  field_simp [h2ne]

/-- Quantum one-time pad construction of a CDQS protocol hiding `n` qubits (`Fin n → Bool`) from
a classical CDS protocol hiding `2n` bits (`(Fin n → Bool) × (Fin n → Bool)`), using the exact
same shared randomness `C.R` and classical messages `C.M₀, C.M₁` plus `n` qubits of ciphertext. -/
@[expose] noncomputable def cdsToCDQS {X Y : Type*} {n : ℕ}
    (C : CDSProtocol X Y ((Fin n → Bool) × (Fin n → Bool))) :
    CDQSProtocol X Y (Fin n → Bool) where
  L := C.R
  R_E := C.R
  M₀ := (Fin n → Bool) × C.M₀
  M₁ := C.M₁
  resource := ∑ r : C.R, ((C.rDist r).toReal : ℂ) • single (r, r) (r, r) (1 : ℂ)
  resource_dm := isDensityMatrix_correlated_pmf C.rDist
  alice x :=
    let K := (Fin n → Bool) × (Fin n → Bool)
    let idxE := Fintype.equivFin (K × C.R)
    let cnorm : ℂ := ((Real.sqrt (Fintype.card K))⁻¹ : ℝ)
    { numKraus := Fintype.card (K × C.R)
      kraus := fun i =>
        let kr := idxE.symm i
        Matrix.of fun out inp =>
          if out.2 = C.msgA x kr.1 kr.2 ∧ inp.2 = kr.2 then
            cnorm * pauliString kr.1.1 kr.1.2 out.1 inp.1
          else 0
      tracePreserving := by
        have hsq : cnorm * star cnorm = (Fintype.card K : ℂ)⁻¹ := by
          have h1 : (Real.sqrt (Fintype.card K))⁻¹ * (Real.sqrt (Fintype.card K))⁻¹ =
              (Fintype.card K : ℝ)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          simp only [cnorm, RCLike.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, h1, Complex.ofReal_inv, Complex.ofReal_natCast]
        have hK_ne : (Fintype.card K : ℂ) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := K)).ne'
        rw [← idxE.sum_comp]
        ext ⟨q₁, r₁⟩ ⟨q₂, r₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Equiv.symm_apply_apply,
          of_apply, Matrix.one_apply, Fintype.sum_prod_type]
        have hsum_r : ∀ k : K,
            ∑ r : C.R, ∑ q : Fin n → Bool, ∑ m : C.M₀,
              star (if m = C.msgA x k r ∧ r₁ = r then cnorm * pauliString k.1 k.2 q q₁ else 0) *
              (if m = C.msgA x k r ∧ r₂ = r then cnorm * pauliString k.1 k.2 q q₂ else 0) =
            if r₁ = r₂ then (Fintype.card K : ℂ)⁻¹ * (if q₁ = q₂ then 1 else 0) else 0 := by
          intro k
          rw [Finset.sum_eq_single r₁]
          · by_cases hr : r₁ = r₂
            · subst hr
              simp only [↓reduceIte, and_true]
              have hq : ∀ q : Fin n → Bool,
                  ∑ m : C.M₀,
                    star (if m = C.msgA x k r₁ then cnorm * pauliString k.1 k.2 q q₁ else 0) *
                    (if m = C.msgA x k r₁ then cnorm * pauliString k.1 k.2 q q₂ else 0) =
                  (Fintype.card K : ℂ)⁻¹ *
                    (star (pauliString k.1 k.2 q q₁) * pauliString k.1 k.2 q q₂) := fun q => by
                rw [Finset.sum_eq_single (C.msgA x k r₁)]
                · simp only [↓reduceIte, star_mul']
                  calc
                    star cnorm * star (pauliString k.1 k.2 q q₁) *
                        (cnorm * pauliString k.1 k.2 q q₂)
                      = (cnorm * star cnorm) *
                          (star (pauliString k.1 k.2 q q₁) * pauliString k.1 k.2 q q₂) := by ring
                    _ = _ := by rw [hsq]
                · intro m _ hm; simp [hm]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              simp_rw [hq, ← Finset.mul_sum]
              have hU := Matrix.mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup k.1 k.2)
              have hUq := congrFun (congrFun hU q₁) q₂
              simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
                Matrix.one_apply] at hUq
              rw [hUq]
            · simp only [hr, ↓reduceIte]
              refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
              simp [Ne.symm hr]
          · intro r _ hr
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
            simp [Ne.symm hr]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [hsum_r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        by_cases heq : (q₁, r₁) = (q₂, r₂)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp [hK_ne]
        · simp only [heq, ↓reduceIte]
          by_cases hr : r₁ = r₂
          · subst hr
            have hq : q₁ ≠ q₂ := fun h => heq (Prod.ext h rfl)
            simp [hq]
          · simp [hr] }
  bob y :=
    let idxE := Fintype.equivFin C.R
    { numKraus := Fintype.card C.R
      kraus := fun i => single (C.msgB y (idxE.symm i)) (idxE.symm i) (1 : ℂ)
      tracePreserving := by
        rw [← idxE.sum_comp]
        ext r₁ r₂
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Equiv.symm_apply_apply,
          single_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single (C.msgB y r₁)]
          · by_cases h : r₁ = r₂
            · subst h; simp
            · simp [h]
          · intro m _ hm; simp [Ne.symm hm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r _ hr
          refine Finset.sum_eq_zero fun m _ => ?_
          simp [hr]
        · intro hm; exact (hm (Finset.mem_univ _)).elim }

/-- Exact action of `(((cdsToCDQS C).channel x y).idTensor R)` reindexed to
`(R × Q) × (C.M₀ × C.M₁)`: applies random Pauli OTP `k` and records `(msgA x k r, msgB y r)`. -/
private theorem cdsToCDQS_apply_idTensor {X Y R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (C : CDSProtocol X Y ((Fin n → Bool) × (Fin n → Bool))) (x : X) (y : Y)
    (ρ : Matrix (R × (Fin n → Bool)) (R × (Fin n → Bool)) ℂ) :
    let Q := Fin n → Bool
    let Φ : QuantumChannel Q ((Q × C.M₀) × C.M₁) := (cdsToCDQS C).channel x y
    let eOut : (R × ((Q × C.M₀) × C.M₁)) ≃ ((R × Q) × (C.M₀ × C.M₁)) :=
      { toFun := fun p => ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
        invFun := fun p => (p.1.1, ((p.1.2, p.2.1), p.2.2))
        left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    reindex eOut eOut ((Φ.idTensor R).apply ρ) =
      ∑ k : Q × Q, ∑ r : C.R,
        (((Fintype.card (Q × Q) : ℂ)⁻¹ * ((C.rDist r).toReal : ℂ)) •
          ((((1 : Matrix R R ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
              ((1 : Matrix R R ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) ⊗ₖ
            single (C.msgA x k r, C.msgB y r) (C.msgA x k r, C.msgB y r) (1 : ℂ))) := by
  intro Q Φ eOut
  let K := Q × Q
  have hsq : (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) *
      star (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) = (Fintype.card K : ℂ)⁻¹ := by
    have h1 : (Real.sqrt (Fintype.card K))⁻¹ * (Real.sqrt (Fintype.card K))⁻¹ =
        (Fintype.card K : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, h1, Complex.ofReal_inv, Complex.ofReal_natCast]
  -- Evaluate `Φ.apply M` for any `M : Matrix Q Q ℂ`.
  have hchan : ∀ M : Matrix Q Q ℂ,
      Φ.apply M =
        ∑ k : K, ∑ r : C.R,
          ((Fintype.card K : ℂ)⁻¹ * ((C.rDist r).toReal : ℂ)) •
            (((pauliString k.1 k.2 * M * (pauliString k.1 k.2)ᴴ) ⊗ₖ
                single (C.msgA x k r) (C.msgA x k r) (1 : ℂ)) ⊗ₖ
              single (C.msgB y r) (C.msgB y r) (1 : ℂ)) := by
    intro M
    change ((cdsToCDQS C).channel x y).apply M = _
    rw [CDQSProtocol.apply_channel, CDQSProtocol.apply_appendResourceChan]
    change (((cdsToCDQS C).alice x).tensor ((cdsToCDQS C).bob y)).apply
      (reindex (Equiv.prodAssoc Q C.R C.R).symm (Equiv.prodAssoc Q C.R C.R).symm
        (M ⊗ₖ ∑ r : C.R, ((C.rDist r).toReal : ℂ) • single (r, r) (r, r) (1 : ℂ))) = _
    have hre : reindex (Equiv.prodAssoc Q C.R C.R).symm (Equiv.prodAssoc Q C.R C.R).symm
        (M ⊗ₖ ∑ r : C.R, ((C.rDist r).toReal : ℂ) • single (r, r) (r, r) (1 : ℂ)) =
        ∑ r : C.R, ((C.rDist r).toReal : ℂ) •
          ((M ⊗ₖ single r r (1 : ℂ)) ⊗ₖ single r r (1 : ℂ)) := by
      ext ⟨⟨q₁, l₁⟩, e₁⟩ ⟨⟨q₂, l₂⟩, e₂⟩
      simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
        kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, single_apply,
        Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases h1 : r = l₁ <;> by_cases h2 : r = e₁ <;>
        by_cases h3 : r = l₂ <;> by_cases h4 : r = e₂ <;> simp_all [mul_comm]
    let A_ch : QuantumChannel (Q × C.R) (Q × C.M₀) := (cdsToCDQS C).alice x
    let B_ch : QuantumChannel C.R C.M₁ := (cdsToCDQS C).bob y
    let T := A_ch.tensor B_ch
    change T.apply (reindex (Equiv.prodAssoc Q C.R C.R).symm (Equiv.prodAssoc Q C.R C.R).symm
      (M ⊗ₖ ∑ r : C.R, ((C.rDist r).toReal : ℂ) • single (r, r) (r, r) (1 : ℂ))) = _
    rw [hre, map_sum, Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [map_smul, apply_tensor_kronecker]
    -- Evaluate Alice's channel on `M ⊗ single r r 1`.
    have hA : A_ch.apply (M ⊗ₖ single r r (1 : ℂ)) =
        ∑ k : K, (Fintype.card K : ℂ)⁻¹ •
          ((pauliString k.1 k.2 * M * (pauliString k.1 k.2)ᴴ) ⊗ₖ
            single (C.msgA x k r) (C.msgA x k r) (1 : ℂ)) := by
      rw [QuantumChannel.apply_eq]
      dsimp only [A_ch, cdsToCDQS]
      let idxE := Fintype.equivFin (K × C.R)
      let g : Fin (Fintype.card (K × C.R)) → Matrix (Q × C.M₀) (Q × C.M₀) ℂ := fun a =>
        let kr := idxE.symm a
        let Ka : Matrix (Q × C.M₀) (Q × C.R) ℂ := Matrix.of fun out inp =>
          if out.2 = C.msgA x kr.1 kr.2 ∧ inp.2 = kr.2 then
            (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) * pauliString kr.1.1 kr.1.2 out.1 inp.1
          else 0
        Ka * (M ⊗ₖ single r r (1 : ℂ)) * Kaᴴ
      change Finset.sum Finset.univ g = _
      rw [← idxE.sum_comp]
      ext ⟨q₁, m₁⟩ ⟨q₂, m₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Equiv.symm_apply_apply,
        of_apply, kroneckerMap_apply, single_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single r]
      · have hcol : ∀ q₄ : Q,
            ∑ r₄ : C.R, (∑ q₃ : Q, ∑ r₃ : C.R,
              (if m₁ = C.msgA x k r ∧ r₃ = r then
                  (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) * pauliString k.1 k.2 q₁ q₃ else 0) *
                (M q₃ q₄ * if r = r₃ ∧ r = r₄ then 1 else 0)) *
              star (if m₂ = C.msgA x k r ∧ r₄ = r then
                  (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) * pauliString k.1 k.2 q₂ q₄ else 0) =
            (Fintype.card K : ℂ)⁻¹ *
              ((∑ q₃ : Q, pauliString k.1 k.2 q₁ q₃ * M q₃ q₄) *
                star (pauliString k.1 k.2 q₂ q₄) *
                if C.msgA x k r = m₁ ∧ C.msgA x k r = m₂ then 1 else 0) := fun q₄ => by
          rw [Finset.sum_eq_single r]
          · have hcol3 : ∀ q₃ : Q,
                ∑ r₃ : C.R,
                  (if m₁ = C.msgA x k r ∧ r₃ = r then
                    (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) *
                      pauliString k.1 k.2 q₁ q₃ else 0) *
                  (M q₃ q₄ * if r = r₃ ∧ r = r then 1 else 0) =
                (if m₁ = C.msgA x k r then
                  (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) *
                    pauliString k.1 k.2 q₁ q₃ * M q₃ q₄ else 0) := fun q₃ => by
              rw [Finset.sum_eq_single r]
              · by_cases hm1 : m₁ = C.msgA x k r <;> simp [hm1]
              · intro r₃ _ hr₃; simp [hr₃]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            trans (∑ q₃ : Q, if m₁ = C.msgA x k r then
                  (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) *
                    pauliString k.1 k.2 q₁ q₃ * M q₃ q₄ else 0) *
                star (if m₂ = C.msgA x k r ∧ r = r then
                  (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) *
                    pauliString k.1 k.2 q₂ q₄ else 0)
            · exact congrArg (· * _) (Finset.sum_congr rfl fun q₃ _ => hcol3 q₃)
            by_cases hm1 : m₁ = C.msgA x k r <;> by_cases hm2 : m₂ = C.msgA x k r
            · simp only [hm1, hm2, ↓reduceIte, and_self, mul_one, star_mul', Finset.sum_mul,
                Finset.mul_sum]
              refine sum_congr rfl fun q₃ _ => ?_
              calc
                (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) * pauliString k.1 k.2 q₁ q₃ * M q₃ q₄ *
                    (star (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) *
                      star (pauliString k.1 k.2 q₂ q₄))
                  = ((((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) *
                        star (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ)) *
                      (pauliString k.1 k.2 q₁ q₃ * M q₃ q₄ * star (pauliString k.1 k.2 q₂ q₄)) := by
                        ring
                _ = _ := by rw [hsq]
            · simp [hm1, hm2, Ne.symm hm2]
            · simp [hm1, hm2, Ne.symm hm1]
            · simp [hm1, hm2, Ne.symm hm1]
          · intro r₄ _ hr₄; simp [hr₄]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        trans ∑ q₄ : Q, (Fintype.card K : ℂ)⁻¹ *
            ((∑ q₃ : Q, pauliString k.1 k.2 q₁ q₃ * M q₃ q₄) *
              star (pauliString k.1 k.2 q₂ q₄) *
              if C.msgA x k r = m₁ ∧ C.msgA x k r = m₂ then 1 else 0)
        · exact Finset.sum_congr rfl fun q₄ _ => hcol q₄
        · simp only [← Finset.mul_sum, ← Finset.sum_mul]; rfl
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun q₄ _ => Finset.sum_eq_zero fun r₄ _ => ?_
        by_cases h4 : r₄ = r'
        · subst h4
          have h0 : ∑ q₃ : Q, ∑ r₃ : C.R,
              (if m₁ = C.msgA x k r₄ ∧ r₃ = r₄ then
                (((Real.sqrt (Fintype.card K))⁻¹ : ℝ) : ℂ) * pauliString k.1 k.2 q₁ q₃ else 0) *
              (M q₃ q₄ * if r = r₃ ∧ r = r₄ then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun q₃ _ => Finset.sum_eq_zero fun r₃ _ => by simp [Ne.symm hr']
          rw [h0, zero_mul]
        · simp [h4]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    -- Evaluate Bob's channel on `single r r 1`.
    have hB : B_ch.apply (single r r (1 : ℂ)) =
        single (C.msgB y r) (C.msgB y r) (1 : ℂ) := by
      rw [QuantumChannel.apply_eq]
      dsimp only [B_ch, cdsToCDQS]
      let idxE := Fintype.equivFin C.R
      let g : Fin (Fintype.card C.R) → Matrix C.M₁ C.M₁ ℂ := fun a =>
        single (C.msgB y (idxE.symm a)) (idxE.symm a) (1 : ℂ) * single r r (1 : ℂ) *
          (single (C.msgB y (idxE.symm a)) (idxE.symm a) (1 : ℂ))ᴴ
      change Finset.sum Finset.univ g = _
      rw [← idxE.sum_comp]
      ext m₁ m₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Equiv.symm_apply_apply,
        single_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single r]
          · by_cases h1 : C.msgB y r = m₁ <;> by_cases h2 : C.msgB y r = m₂ <;>
              simp [h1, h2]
          · intro r₃ _ hr₃; simp [Ne.symm hr₃]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r₄ _ hr₄; simp [Ne.symm hr₄]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun r₄ _ => ?_
        have h0 : ∑ r₃ : C.R,
            (if C.msgB y r' = m₁ ∧ r' = r₃ then (1 : ℂ) else 0) *
              (if r = r₃ ∧ r = r₄ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun r₃ _ => by
            by_cases h3 : r' = r₃
            · subst h3; simp [Ne.symm hr']
            · simp [h3]
        rw [h0, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hA, hB]
    ext ⟨⟨q₁, m₀₁⟩, m₁₁⟩ ⟨⟨q₂, m₀₂⟩, m₁₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Finset.sum_mul,
      Finset.mul_sum]
    refine sum_congr rfl fun k _ => by ring
  -- Expand `ρ = ∑ r₁ r₂, single r₁ r₂ 1 ⊗ block` and apply `hchan`.
  have hρ : ρ = ∑ r₁ : R, ∑ r₂ : R,
      single r₁ r₂ (1 : ℂ) ⊗ₖ Matrix.of fun q₁ q₂ => ρ (r₁, q₁) (r₂, q₂) := by
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single r₂]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ ha; simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  ext ⟨⟨r₁, q₁⟩, ⟨m₀₁, m₁₁⟩⟩ ⟨⟨r₂, q₂⟩, ⟨m₀₂, m₁₂⟩⟩
  rw [reindex_apply, submatrix_apply]
  dsimp only [eOut, Equiv.coe_fn_symm_mk]
  conv_lhs => rw [hρ, map_sum, Matrix.sum_apply]
  trans ∑ x_1 : R, ∑ x_2 : R,
      (single x_1 x_2 (1 : ℂ) ⊗ₖ Φ.apply (Matrix.of fun q₁ q₂ => ρ (x_1, q₁) (x_2, q₂)))
        (r₁, ((q₁, m₀₁), m₁₁)) (r₂, ((q₂, m₀₂), m₁₂))
  · refine sum_congr rfl fun a _ => ?_
    rw [map_sum, Matrix.sum_apply]
    exact sum_congr rfl fun b _ => by rw [apply_idTensor_kronecker]
  rw [Finset.sum_eq_single r₁]
  · rw [Finset.sum_eq_single r₂]
    · simp only [kroneckerMap_apply, single_apply, and_self, ↓reduceIte, one_mul, hchan,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
      have hconj_ent :
          (((1 : Matrix R R ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
            ((1 : Matrix R R ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) (r₁, q₁) (r₂, q₂) =
          (pauliString k.1 k.2 * (Matrix.of fun a b => ρ (r₁, a) (r₂, b)) *
            (pauliString k.1 k.2)ᴴ) q₁ q₂ := by
        simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
          of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r₂]
        · simp only [↓reduceIte, one_mul]
          refine sum_congr rfl fun q₄ _ => ?_
          congr 1
          rw [Finset.sum_eq_single r₁]
          · simp
          · intro r₃ _ hr₃; simp [Ne.symm hr₃]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r₄ _ hr₄
          refine Finset.sum_eq_zero fun q₄ _ => ?_
          simp [Ne.symm hr₄]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hconj_ent]
      by_cases h1 : C.msgA x k r = m₀₁
      · by_cases h2 : C.msgA x k r = m₀₂
        · by_cases h3 : C.msgB y r = m₁₁
          · by_cases h4 : C.msgB y r = m₁₂
            · have hm0 : m₀₁ = m₀₂ := h1.symm.trans h2
              have hm1 : m₁₁ = m₁₂ := h3.symm.trans h4
              subst hm0 hm1
              simp only [h1, h3, ↓reduceIte, and_self, mul_one, K]
              ring
            · simp [h4]
          · simp [h3]
        · simp [h2]
      · simp [h1]
    · intro b _ hb; simp [kroneckerMap_apply, hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [kroneckerMap_apply, ha]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Sharp correctness bound in Theorem 13: an `ε`-correct classical CDS hiding `2n` bits yields
a `2ε`-correct CDQS hiding `n` qubits. -/
theorem cds_to_cdqs_correct_sharp {X Y : Type*} {n : ℕ}
    {C : CDSProtocol X Y ((Fin n → Bool) × (Fin n → Bool))} {f : X × Y → Bool} {ε : ℝ}
    (hcorr : IsCDSCorrect C f ε) :
    IsCDQSCorrect (cdsToCDQS C) f (2 * ε) := by
  let Q := Fin n → Bool
  let K := Q × Q
  obtain ⟨D_cl, hD_cl⟩ := hcorr
  intro x y hxy
  -- Quantum decoder `Dec`: measure `(m₀, m₁)` and apply `(pauliString (D_cl m₀ x m₁ y))ᴴ`.
  let idxE := Fintype.equivFin (C.M₀ × C.M₁)
  let Dec : QuantumChannel ((Q × C.M₀) × C.M₁) Q :=
    { numKraus := Fintype.card (C.M₀ × C.M₁)
      kraus := fun i =>
        let m := idxE.symm i
        let k := D_cl m.1 x m.2 y
        Matrix.of fun q inp =>
          if inp.1.2 = m.1 ∧ inp.2 = m.2 then (pauliString k.1 k.2)ᴴ q inp.1.1 else 0
      tracePreserving := by
        rw [← idxE.sum_comp]
        ext ⟨⟨q₁, m₀₁⟩, m₁₁⟩ ⟨⟨q₂, m₀₂⟩, m₁₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Equiv.symm_apply_apply,
          of_apply, Matrix.one_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single m₀₁]
        · rw [Finset.sum_eq_single m₁₁]
          · by_cases hm : m₀₁ = m₀₂ ∧ m₁₁ = m₁₂
            · rcases hm with ⟨rfl, rfl⟩
              simp only [↓reduceIte, and_self]
              let k := D_cl m₀₁ x m₁₁ y
              have hU := Matrix.mem_unitaryGroup_iff.mp (pauliString_mem_unitaryGroup k.1 k.2)
              have hUq := congrFun (congrFun hU q₁) q₂
              simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
                Matrix.one_apply] at hUq
              have hsum_eq : ∑ q : Q,
                  star (star (pauliString k.1 k.2 q₁ q)) * star (pauliString k.1 k.2 q₂ q) =
                  if q₁ = q₂ then 1 else 0 := by
                simpa only [star_star] using hUq
              change (∑ q : Q,
                  star (star (pauliString k.1 k.2 q₁ q)) * star (pauliString k.1 k.2 q₂ q)) = _
              rw [hsum_eq]
              by_cases hq : q₁ = q₂ <;> simp [hq]
            · have hne : ((q₁, m₀₁), m₁₁) ≠ ((q₂, m₀₂), m₁₂) := by
                intro h; exact hm ⟨(Prod.mk.inj (Prod.mk.inj h).1).2, (Prod.mk.inj h).2⟩
              simp only [hne, ↓reduceIte]
              refine Finset.sum_eq_zero fun q _ => ?_
              have hne' : ¬ (m₀₂ = m₀₁ ∧ m₁₂ = m₁₁) := fun h => hm ⟨h.1.symm, h.2.symm⟩
              simp [hne']
          · intro m₁ _ hm₁; refine Finset.sum_eq_zero fun q _ => by simp [Ne.symm hm₁]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro m₀ _ hm₀
          refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun q _ => by simp [Ne.symm hm₀]
        · intro hm; exact (hm (Finset.mem_univ _)).elim }
  refine ⟨Dec, ?_⟩
  rw [diamondNormDiff_le_iff]
  intro ρ hρ_dm
  let Φ : QuantumChannel Q ((Q × C.M₀) × C.M₁) := (cdsToCDQS C).channel x y
  change (((Dec.comp Φ).idTensor Q).apply ρ -
    ((QuantumChannel.id Q).idTensor Q).apply ρ).traceNorm ≤ 2 * ε
  rw [apply_idTensor_comp, apply_idTensor_id]
  -- Express `(Dec.idTensor Q).apply ((((cdsToCDQS C).channel x y).idTensor Q).apply ρ)` explicitly!
  let eOut : (Q × ((Q × C.M₀) × C.M₁)) ≃ ((Q × Q) × (C.M₀ × C.M₁)) :=
    { toFun := fun p => ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
      invFun := fun p => (p.1.1, ((p.1.2, p.2.1), p.2.2))
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hDec_single : ∀ (σ : Matrix (Q × Q) (Q × Q) ℂ) (m : C.M₀ × C.M₁),
      (Dec.idTensor Q).apply (reindex eOut.symm eOut.symm (σ ⊗ₖ single m m (1 : ℂ))) =
        ((1 : Matrix Q Q ℂ) ⊗ₖ (pauliString (D_cl m.1 x m.2 y).1 (D_cl m.1 x m.2 y).2)ᴴ) * σ *
        ((1 : Matrix Q Q ℂ) ⊗ₖ (pauliString (D_cl m.1 x m.2 y).1 (D_cl m.1 x m.2 y).2)ᴴ)ᴴ := by
    intro σ ⟨m₀, m₁⟩
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    let k := D_cl m₀ x m₁ y
    have hLHS : ((Dec.idTensor Q).apply
        (reindex eOut.symm eOut.symm (σ ⊗ₖ single (m₀, m₁) (m₀, m₁) (1 : ℂ))))
        (r₁, q₁) (r₂, q₂) =
        ∑ q₄ : Q,
          (∑ q₃ : Q, star (pauliString k.1 k.2 q₃ q₁) * σ (r₁, q₃) (r₂, q₄)) *
            pauliString k.1 k.2 q₄ q₂ := by
      rw [apply_idTensor_eq]
      dsimp only [Dec]
      let g : Fin (Fintype.card (C.M₀ × C.M₁)) → Matrix (Q × Q) (Q × Q) ℂ := fun i =>
        let m := idxE.symm i
        let km := D_cl m.1 x m.2 y
        let K_i : Matrix Q ((Q × C.M₀) × C.M₁) ℂ := Matrix.of fun q inp =>
          if inp.1.2 = m.1 ∧ inp.2 = m.2 then (pauliString km.1 km.2)ᴴ q inp.1.1 else 0
        ((1 : Matrix Q Q ℂ) ⊗ₖ K_i) *
          reindex eOut.symm eOut.symm (σ ⊗ₖ single (m₀, m₁) (m₀, m₁) (1 : ℂ)) *
          ((1 : Matrix Q Q ℂ) ⊗ₖ K_i)ᴴ
      change (Finset.sum Finset.univ g) (r₁, q₁) (r₂, q₂) = _
      rw [← idxE.sum_comp]
      dsimp only [g]
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Equiv.symm_apply_apply,
        kroneckerMap_apply, Matrix.one_apply, of_apply, reindex_apply, submatrix_apply,
        single_apply, eOut, Equiv.symm_symm, Equiv.coe_fn_mk, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single m₀]
      · rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single r₂]
          · simp only [↓reduceIte, one_mul]
            refine sum_congr rfl fun q₄ _ => ?_
            rw [Finset.sum_eq_single m₀]
            · rw [Finset.sum_eq_single m₁]
              · simp only [↓reduceIte, and_self, star_star]
                congr 1
                rw [Finset.sum_eq_single r₁]
                · simp only [↓reduceIte, one_mul]
                  refine sum_congr rfl fun q₃ _ => ?_
                  rw [Finset.sum_eq_single m₀]
                  · rw [Finset.sum_eq_single m₁]
                    · simp [k]
                    · intro b _ hb; simp [Ne.symm hb]
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
                  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro r₃ _ hr₃
                  refine Finset.sum_eq_zero fun q₃ _ => Finset.sum_eq_zero fun a _ =>
                    Finset.sum_eq_zero fun b _ => by simp [Ne.symm hr₃]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro b _ hb; simp [hb]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro r₄ _ hr₄
            refine Finset.sum_eq_zero fun q₄ _ => Finset.sum_eq_zero fun a _ =>
              Finset.sum_eq_zero fun b _ => by simp [Ne.symm hr₄]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun r₄ _ => Finset.sum_eq_zero fun q₄ _ =>
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hbb : b = b'
          · subst hbb
            rw [Finset.sum_eq_zero, zero_mul]
            intro r₃ _
            refine Finset.sum_eq_zero fun q₃ _ => Finset.sum_eq_zero fun a' _ =>
              Finset.sum_eq_zero fun b'' _ => ?_
            have hne : (m₀, m₁) ≠ (a, b) := fun h => hb' (Prod.mk.inj h).2.symm
            simp [hne]
          · simp [hbb]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun r₄ _ =>
          Finset.sum_eq_zero fun q₄ _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun b _ => ?_
        by_cases haa : a = a'
        · subst haa
          rw [Finset.sum_eq_zero, zero_mul]
          intro r₃ _
          refine Finset.sum_eq_zero fun q₃ _ => Finset.sum_eq_zero fun a'' _ =>
            Finset.sum_eq_zero fun b'' _ => ?_
          have hne : (m₀, m₁) ≠ (a, b) := fun h => ha' (Prod.mk.inj h).1.symm
          simp [hne]
        · simp [haa]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hRHS : (((1 : Matrix Q Q ℂ) ⊗ₖ (pauliString k.1 k.2)ᴴ) * σ *
        ((1 : Matrix Q Q ℂ) ⊗ₖ (pauliString k.1 k.2)ᴴ)ᴴ) (r₁, q₁) (r₂, q₂) =
        ∑ q₄ : Q,
          (∑ q₃ : Q, star (pauliString k.1 k.2 q₃ q₁) * σ (r₁, q₃) (r₂, q₄)) *
            pauliString k.1 k.2 q₄ q₂ := by
      simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r₂]
      · simp only [↓reduceIte, one_mul, star_star]
        refine sum_congr rfl fun q₄ _ => ?_
        congr 1
        rw [Finset.sum_eq_single r₁]
        · simp only [↓reduceIte, one_mul]; rfl
        · intro r₃ _ hr₃; refine Finset.sum_eq_zero fun q₃ _ => by simp [Ne.symm hr₃]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro r₄ _ hr₄; refine Finset.sum_eq_zero fun q₄ _ => by simp [Ne.symm hr₄]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    exact hLHS.trans hRHS.symm
  have hmid : reindex eOut eOut ((Φ.idTensor Q).apply ρ) =
      ∑ k : K, ∑ r : C.R,
        (((Fintype.card K : ℂ)⁻¹ * ((C.rDist r).toReal : ℂ)) •
          ((((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
              ((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) ⊗ₖ
            single (C.msgA x k r, C.msgB y r) (C.msgA x k r, C.msgB y r) (1 : ℂ))) :=
    cdsToCDQS_apply_idTensor C x y ρ
  have hmid' : (Φ.idTensor Q).apply ρ =
      ∑ k : K, ∑ r : C.R,
        (((Fintype.card K : ℂ)⁻¹ * ((C.rDist r).toReal : ℂ)) •
          reindex eOut.symm eOut.symm
            ((((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
                ((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) ⊗ₖ
              single (C.msgA x k r, C.msgB y r) (C.msgA x k r, C.msgB y r) (1 : ℂ))) := by
    have hinv := congrArg (reindex eOut.symm eOut.symm) hmid
    rw [reindex_apply, reindex_apply, submatrix_submatrix] at hinv
    have hcomp : eOut.symm ∘ eOut = _root_.id := funext fun _ => eOut.symm_apply_apply _
    rw [Equiv.symm_symm] at hinv
    simp only [hcomp, submatrix_id_id] at hinv
    rw [hinv]
    ext a b
    simp [reindex_apply, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  let σ_kr : K → C.R → Matrix (Q × Q) (Q × Q) ℂ := fun k r =>
    let k' := D_cl (C.msgA x k r) x (C.msgB y r) y
    ((1 : Matrix Q Q ℂ) ⊗ₖ ((pauliString k'.1 k'.2)ᴴ * pauliString k.1 k.2)) * ρ *
      ((1 : Matrix Q Q ℂ) ⊗ₖ ((pauliString k'.1 k'.2)ᴴ * pauliString k.1 k.2))ᴴ
  have hσ_dm : ∀ k r, IsDensityMatrix (σ_kr k r) := fun k r => by
    let k' := D_cl (C.msgA x k r) x (C.msgB y r) y
    have hU : ((1 : Matrix Q Q ℂ) ⊗ₖ ((pauliString k'.1 k'.2)ᴴ * pauliString k.1 k.2)) ∈
        unitaryGroup (Q × Q) ℂ := by
      have h1 : (pauliString k'.1 k'.2)ᴴ ∈ unitaryGroup Q ℂ := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Unitary.star_mem (pauliString_mem_unitaryGroup k'.1 k'.2)
      have h2 := Submonoid.mul_mem _ h1 (pauliString_mem_unitaryGroup k.1 k.2)
      exact kronecker_mem_unitary (one_mem _) h2
    exact hρ_dm.conj_unitary hU
  have hσ_good : ∀ k r, D_cl (C.msgA x k r) x (C.msgB y r) y = k → σ_kr k r = ρ := by
    intro k r hok
    dsimp only [σ_kr]
    rw [hok]
    have hU := Matrix.mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup k.1 k.2)
    rw [Matrix.star_eq_conjTranspose] at hU
    rw [hU, Matrix.one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hout : (Dec.idTensor Q).apply ((Φ.idTensor Q).apply ρ) =
      ∑ k : K, ∑ r : C.R,
        (((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ) • σ_kr k r := by
    rw [hmid', map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_smul, hDec_single]
    have hcoeff : ((Fintype.card K : ℂ)⁻¹ * ((C.rDist r).toReal : ℂ)) =
        (((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoeff]
    congr 1
    dsimp only [σ_kr]
    have hmul : ∀ (U V : Matrix Q Q ℂ),
        ((1 : Matrix Q Q ℂ) ⊗ₖ U) * (((1 : Matrix Q Q ℂ) ⊗ₖ V) * ρ * ((1 : Matrix Q Q ℂ) ⊗ₖ V)ᴴ) *
          ((1 : Matrix Q Q ℂ) ⊗ₖ U)ᴴ =
        ((1 : Matrix Q Q ℂ) ⊗ₖ (U * V)) * ρ * ((1 : Matrix Q Q ℂ) ⊗ₖ (U * V))ᴴ := fun U V => by
      have h1 : ((1 : Matrix Q Q ℂ) ⊗ₖ U) * ((1 : Matrix Q Q ℂ) ⊗ₖ V) =
          (1 : Matrix Q Q ℂ) ⊗ₖ (U * V) := by rw [← mul_kronecker_mul, Matrix.one_mul]
      have h2 : ((1 : Matrix Q Q ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix Q Q ℂ) ⊗ₖ U)ᴴ =
          ((1 : Matrix Q Q ℂ) ⊗ₖ (U * V))ᴴ := by rw [← conjTranspose_mul, h1]
      calc
        ((1 : Matrix Q Q ℂ) ⊗ₖ U) * (((1 : Matrix Q Q ℂ) ⊗ₖ V) * ρ * ((1 : Matrix Q Q ℂ) ⊗ₖ V)ᴴ) *
            ((1 : Matrix Q Q ℂ) ⊗ₖ U)ᴴ
          = (((1 : Matrix Q Q ℂ) ⊗ₖ U) * ((1 : Matrix Q Q ℂ) ⊗ₖ V)) * ρ *
              (((1 : Matrix Q Q ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix Q Q ℂ) ⊗ₖ U)ᴴ) := by
                simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2]
    exact hmul _ _
  have hsum_weights : (∑ k : K, ∑ r : C.R,
      (((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ)) = 1 := by
    have hK_ne : (Fintype.card K : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have hreal : ∑ k : K, ∑ r : C.R, (Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        pmf_sum_toReal_eq_one, mul_one, mul_inv_cancel₀ hK_ne]
    exact_mod_cast hreal
  have hdiff : (Dec.idTensor Q).apply ((Φ.idTensor Q).apply ρ) - ρ =
      ∑ k : K, ∑ r : C.R,
        (((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ) • (σ_kr k r - ρ) := by
    rw [hout]
    have hρ_sum : ρ = ∑ k : K, ∑ r : C.R,
        (((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ) • ρ := by
      simp_rw [← Finset.sum_smul, hsum_weights, one_smul]
    conv_lhs => rw [hρ_sum]
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun r _ => by rw [smul_sub]
  rw [hdiff]
  have hle1 := traceNorm_sum_le Finset.univ fun k : K =>
    ∑ r : C.R, (((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ) • (σ_kr k r - ρ)
  refine hle1.trans ?_
  have hper_k : ∀ k : K,
      (∑ r : C.R, (((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ) •
        (σ_kr k r - ρ)).traceNorm ≤ (Fintype.card K : ℝ)⁻¹ * (2 * ε) := by
    intro k
    refine (traceNorm_sum_le Finset.univ _).trans ?_
    have hterm_le : ∀ r : C.R,
        ((((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ) • (σ_kr k r - ρ)).traceNorm ≤
        (Fintype.card K : ℝ)⁻¹ *
          (if D_cl (C.msgA x k r) x (C.msgB y r) y = k then 0 else 2 * (C.rDist r).toReal) := by
      intro r
      have hw_nn : 0 ≤ (Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
      have hsm : (((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal : ℝ) : ℂ) • (σ_kr k r - ρ) =
          ((Fintype.card K : ℝ)⁻¹ * (C.rDist r).toReal) • (σ_kr k r - ρ) := by
        ext a b; simp [Matrix.smul_apply, Complex.real_smul]
      rw [hsm, traceNorm_smul_nonneg hw_nn]
      by_cases hok : D_cl (C.msgA x k r) x (C.msgB y r) y = k
      · simp only [hok, ↓reduceIte]
        rw [hσ_good k r hok, sub_self, (traceNorm_eq_zero_iff 0).mpr rfl, mul_zero, mul_zero]
      · simp only [hok, ↓reduceIte]
        have h2 : (σ_kr k r - ρ).traceNorm ≤ 2 := by
          have htri := traceNorm_add_le (σ_kr k r) (-ρ)
          have hneg : (-ρ).traceNorm = ρ.traceNorm := by
            have h2' : ((-ρ)ᴴ * (-ρ)) = ρᴴ * ρ := by simp
            unfold Matrix.traceNorm; rw [h2']
          rw [← sub_eq_add_neg, hneg, traceNorm_of_isDensityMatrix (hσ_dm k r),
            traceNorm_of_isDensityMatrix hρ_dm] at htri
          linarith
        nlinarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card K)))
          (ENNReal.toReal_nonneg (a := C.rDist r))]
    refine (Finset.sum_le_sum fun r _ => hterm_le r).trans ?_
    rw [← Finset.mul_sum]
    have hbad : ∑ r : C.R,
        (if D_cl (C.msgA x k r) x (C.msgB y r) y = k then (0 : ℝ) else 2 * (C.rDist r).toReal) ≤
        2 * ε := by
      have hgood := hD_cl k x y hxy
      have htot := pmf_sum_toReal_eq_one C.rDist
      have hsplit : ∑ r : C.R,
          ((if D_cl (C.msgA x k r) x (C.msgB y r) y = k then (C.rDist r).toReal else 0) +
           (if D_cl (C.msgA x k r) x (C.msgB y r) y = k then 0 else (C.rDist r).toReal)) = 1 := by
        convert htot using 2 with r
        split_ifs <;> ring
      rw [Finset.sum_add_distrib] at hsplit
      have h2eq : ∑ r : C.R,
          (if D_cl (C.msgA x k r) x (C.msgB y r) y = k then (0 : ℝ) else 2 * (C.rDist r).toReal) =
          2 * ∑ r : C.R,
            if D_cl (C.msgA x k r) x (C.msgB y r) y = k then 0 else (C.rDist r).toReal := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [h2eq]
      linarith
    exact mul_le_mul_of_nonneg_left hbad (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (Finset.sum_le_sum fun k _ => hper_k k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hK_ne : (Fintype.card K : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [mul_inv_cancel₀ hK_ne, one_mul]

/-- Theorem 13 correctness bound (`2√ε`) matching `thm:CDStoCDQS` verbatim for all `ε ≥ 0`. -/
theorem cds_to_cdqs_correct {X Y : Type*} {n : ℕ}
    {C : CDSProtocol X Y ((Fin n → Bool) × (Fin n → Bool))} {f : X × Y → Bool} {ε : ℝ}
    (hε : 0 ≤ ε) (hcorr : IsCDSCorrect C f ε) :
    IsCDQSCorrect (cdsToCDQS C) f (2 * Real.sqrt ε) := by
  have hsharp := cds_to_cdqs_correct_sharp hcorr
  intro x y hxy
  obtain ⟨D, hD⟩ := hsharp x y hxy
  refine ⟨D, ?_⟩
  by_cases h1 : ε ≤ 1
  · have hle : ε ≤ Real.sqrt ε := calc
      ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε).symm
      _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · push Not at h1
    have hgt : 1 < Real.sqrt ε := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one h1
    have hle2 := diamondNormDiff_le_two (D.comp ((cdsToCDQS C).channel x y))
      (QuantumChannel.id (Fin n → Bool))
    linarith

/-- Theorem 13 security bound (`δ`-security): a `δ`-secure classical CDS yields a `δ`-secure
CDQS via quantum one-time pad encryption. -/
theorem cds_to_cdqs_secure {X Y : Type*} {n : ℕ}
    {C : CDSProtocol X Y ((Fin n → Bool) × (Fin n → Bool))} {f : X × Y → Bool} {δ : ℝ}
    (hsec : IsCDSSecure C f δ) :
    IsCDQSSecure (cdsToCDQS C) f δ := by
  let Q := Fin n → Bool
  let K := Q × Q
  intro x y hxy
  obtain ⟨Sim, hSim⟩ := hsec x y hxy
  -- Simulator state on `(Q × C.M₀) × C.M₁`: maximally mixed `n`-qubit state tensored with
  -- `diag(Sim)`.
  let eOut : ((Q × C.M₀) × C.M₁) ≃ (Q × (C.M₀ × C.M₁)) :=
    Equiv.prodAssoc Q C.M₀ C.M₁
  let mixQ : Matrix Q Q ℂ := (2 ^ n : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)
  have hmixQ_dm : IsDensityMatrix mixQ := by
    refine ⟨?_, ?_⟩
    · dsimp only [mixQ]
      have hnn : (0 : ℂ) ≤ (2 ^ n : ℂ)⁻¹ := by simp
      exact Matrix.PosSemidef.one.smul hnn
    · simp only [mixQ, Q, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul]
      have hne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n two_ne_zero
      rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ hne]
  let diagSim : Matrix (C.M₀ × C.M₁) (C.M₀ × C.M₁) ℂ :=
    diagonal fun m => ((Sim m).toReal : ℂ)
  let σ : Matrix ((Q × C.M₀) × C.M₁) ((Q × C.M₀) × C.M₁) ℂ :=
    reindex eOut.symm eOut.symm (mixQ ⊗ₖ diagSim)
  have hσ_dm : IsDensityMatrix σ := by
    have hdiag_dm : IsDensityMatrix diagSim := isDensityMatrix_diagonal_pmf Sim
    have hkr_dm : IsDensityMatrix (mixQ ⊗ₖ diagSim) :=
      ⟨hmixQ_dm.posSemidef.kronecker hdiag_dm.posSemidef, by
        rw [Matrix.trace_kronecker, hmixQ_dm.trace_eq_one, hdiag_dm.trace_eq_one, mul_one]⟩
    refine ⟨?_, ?_⟩
    · dsimp only [σ]; rw [reindex_apply]; exact hkr_dm.posSemidef.submatrix _
    · simp only [σ, Matrix.trace, Matrix.diag_apply, reindex_apply, submatrix_apply]
      rw [eOut.symm.symm.sum_comp (fun i => (mixQ ⊗ₖ diagSim) i i)]
      exact hkr_dm.trace_eq_one
  refine ⟨σ, hσ_dm, ?_⟩
  rw [diamondNormDiff_le_iff]
  intro ρ hρ_dm
  let eBig : (Q × ((Q × C.M₀) × C.M₁)) ≃ ((Q × Q) × (C.M₀ × C.M₁)) :=
    { toFun := fun p => ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
      invFun := fun p => (p.1.1, ((p.1.2, p.2.1), p.2.2))
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let Φ : QuantumChannel Q ((Q × C.M₀) × C.M₁) := (cdsToCDQS C).channel x y
  change (((constChan Q σ hσ_dm).idTensor Q).apply ρ - (Φ.idTensor Q).apply ρ).traceNorm ≤ δ
  rw [← traceNorm_reindex eBig]
  have hre_sub : reindex eBig eBig
      (((constChan Q σ hσ_dm).idTensor Q).apply ρ -
        (Φ.idTensor Q).apply ρ) =
      reindex eBig eBig (((constChan Q σ hσ_dm).idTensor Q).apply ρ) -
      reindex eBig eBig ((Φ.idTensor Q).apply ρ) := by
    ext a b; simp [reindex_apply, submatrix_apply]
  rw [hre_sub]
  -- Simplify the simulator term using `pauliTwirl_right`!
  have hsim_re : reindex eBig eBig (((constChan Q σ hσ_dm).idTensor Q).apply ρ) =
      ∑ k : K, (Fintype.card K : ℂ)⁻¹ •
        ((((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
            ((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) ⊗ₖ diagSim) := by
    rw [apply_idTensor_constChan]
    have h1 : reindex eBig eBig (Cslib.Quantum.partialTraceRight ρ ⊗ₖ σ) =
        (Cslib.Quantum.partialTraceRight ρ ⊗ₖ mixQ) ⊗ₖ diagSim := by
      ext ⟨⟨r₁, q₁⟩, m₁⟩ ⟨⟨r₂, q₂⟩, m₂⟩
      simp only [reindex_apply, submatrix_apply, kroneckerMap_apply, σ, eBig, eOut,
        Equiv.symm_symm, Equiv.coe_fn_symm_mk, Equiv.prodAssoc_apply]
      ring
    rw [h1, ← pauliTwirl_right n ρ]
    ext ⟨⟨r₁, q₁⟩, m₁⟩ ⟨⟨r₂, q₂⟩, m₂⟩
    simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun k _ => by ring
  -- Simplify the protocol term by grouping `r` into `msgDist x y k`!
  have hprot_re : reindex eBig eBig ((Φ.idTensor Q).apply ρ) =
      ∑ k : K, (Fintype.card K : ℂ)⁻¹ •
        ((((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
            ((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) ⊗ₖ
          diagonal fun m : C.M₀ × C.M₁ => ((C.msgDist x y k m).toReal : ℂ)) := by
    rw [cdsToCDQS_apply_idTensor C x y ρ]
    refine sum_congr rfl fun k _ => ?_
    ext ⟨⟨r₁, q₁⟩, m₁⟩ ⟨⟨r₂, q₂⟩, m₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
      single_apply, diagonal_apply]
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [↓reduceIte, and_self, CDSProtocol.msgDist, pmf_map_apply_toReal,
        Complex.ofReal_sum,
        Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases hmr : m₁ = (C.msgA x k r, C.msgB y r)
      · rw [hmr]; simp only [↓reduceIte]; ring
      · simp only [hmr, Ne.symm hmr, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · simp only [hm, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : ¬ ((C.msgA x k r, C.msgB y r) = m₁ ∧ (C.msgA x k r, C.msgB y r) = m₂) :=
        fun h => hm (h.1.symm.trans h.2)
      simp [hne]
  rw [hsim_re, hprot_re, ← Finset.sum_sub_distrib]
  refine (traceNorm_sum_le Finset.univ _).trans ?_
  have hper_k : ∀ k : K,
      ((Fintype.card K : ℂ)⁻¹ •
          ((((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
              ((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) ⊗ₖ diagSim) -
        (Fintype.card K : ℂ)⁻¹ •
          ((((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
              ((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ) ⊗ₖ
            diagonal fun m : C.M₀ × C.M₁ => ((C.msgDist x y k m).toReal : ℂ))).traceNorm ≤
      (Fintype.card K : ℝ)⁻¹ * δ := by
    intro k
    let ρk := ((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2) * ρ *
      ((1 : Matrix Q Q ℂ) ⊗ₖ pauliString k.1 k.2)ᴴ
    have hρk_dm : IsDensityMatrix ρk :=
      hρ_dm.conj_unitary (kronecker_mem_unitary (one_mem _) (pauliString_mem_unitaryGroup k.1 k.2))
    let d_k : (C.M₀ × C.M₁) → ℝ := fun m => (Sim m).toReal - (C.msgDist x y k m).toReal
    have hsub_eq : (Fintype.card K : ℂ)⁻¹ • (ρk ⊗ₖ diagSim) -
        (Fintype.card K : ℂ)⁻¹ •
          (ρk ⊗ₖ diagonal fun m => ((C.msgDist x y k m).toReal : ℂ)) =
        ((Fintype.card K : ℝ)⁻¹ : ℝ) • (ρk ⊗ₖ diagonal fun m => (d_k m : ℂ)) := by
      ext ⟨⟨r₁, q₁⟩, m₁⟩ ⟨⟨r₂, q₂⟩, m₂⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast, smul_eq_mul, kroneckerMap_apply, diagSim, diagonal_apply, d_k]
      by_cases hm : m₁ = m₂
      · subst hm; simp only [↓reduceIte, Complex.ofReal_sub]; ring
      · simp [hm]
    rw [hsub_eq, traceNorm_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hdiag_herm : (diagonal fun m => (d_k m : ℂ)).IsHermitian := by
      ext a b
      by_cases h : a = b
      · subst h; simp [conjTranspose_apply]
      · simp [conjTranspose_apply, h, Ne.symm h]
    rw [traceNorm_kronecker_of_posSemidef_isHermitian hρk_dm.posSemidef hdiag_herm,
      hρk_dm.trace_eq_one, Complex.one_re, one_mul, traceNorm_diagonal_real]
    exact mul_le_mul_of_nonneg_left (hSim k) (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (Finset.sum_le_sum fun k _ => hper_k k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hK_ne : (Fintype.card K : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [mul_inv_cancel₀ hK_ne, one_mul]

/-- **Theorem 13 (`thm:CDStoCDQS`)**: an `ε`-correct and `δ`-secure classical CDS protocol hiding
`2n` bits yields a `2√ε`-correct (in fact `2ε`-correct) and `δ`-secure CDQS protocol hiding `n`
qubits, using the same shared randomness `C.R` and classical messages `C.M₀, C.M₁` plus `n` qubits
of ciphertext. -/
theorem thm_cds_to_cdqs {X Y : Type*} {n : ℕ}
    {C : CDSProtocol X Y ((Fin n → Bool) × (Fin n → Bool))} {f : X × Y → Bool} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hcorr : IsCDSCorrect C f ε) (hsec : IsCDSSecure C f δ) :
    IsCDQSCorrect (cdsToCDQS C) f (2 * Real.sqrt ε) ∧ IsCDQSSecure (cdsToCDQS C) f δ :=
  ⟨cds_to_cdqs_correct hε hcorr, cds_to_cdqs_secure hsec⟩

end Theorem13

end Papers.arxiv_2402_18647
